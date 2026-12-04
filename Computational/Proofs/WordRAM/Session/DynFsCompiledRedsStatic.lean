/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic  -- proof-setup: allow-public-import SessStaticOK and SessStaticOK2 appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem types
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsSaltWire
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizePhase
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SimDynCodeSums
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Static code-size caps for `dynFsCompiledReds` (#22, `fs` 9 / 9 fields)

**Not trusted.** Proves `SessStaticOK` (for the 5 single-stage reductions `pubRed`, `slotSaltRed`,
`lSaltRed`, `slotWireRed`, `lWireRed`) and `SessStaticOK2` (for the 4 two-stage hybrid reductions
`prgRedZero`, `multiRed`, `prgRedAuth`, `multiRedAuth`) across all 9 fields of
`DynIdsTransducers.dynFsCompiledReds`, under the headline-dischargeable session premises
`RAMWordWindow w`, `ℓ < 10 ^ 6`, `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, and
`ptBitsOf Pt ≤ 512`, plus closed Regime A (`w = 64`) and Regime B (`w = 192`) witnesses.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (lIds)
open CryptoVerification.E2E (idsOf ratchetCostBudgetN toU8 vecU8)
open CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SlotG WireG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (GRedBounded GTwoStageBounded fsRatchetCostBudget
  ratchetCostBudget ratchetFsAdapterBudget)
open MainSecurity (BitCodec OracleRAMTransducer RAMCond RAMInstr RAMWidthOK RAMWordWindow
  TwoStageRAMTransducer natToBits ramProgramBits ramTime ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicPureOp B BV256 Comp CostedReduction Expr FSAEADTag
  GameCodec IdKey Iface OTCCATag Ops PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 Var atomicFsOps
  atomicPureOps atomicSig bits coinOnlyBaseIface derivedMsgKeysT fig8HdrT fig8PubAdT fsRecvStT fsRrT
  fsSendStT fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec liftRen lctT lpubT
  reductionSizeBudget saltPrfTargetIface slotAdT slotOtccaCodec slotOtccaTargetIface
  wireOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsLSaltRedAtomic_bounds
  fsLWireRedAtomic_bounds fsMultiRedAtomic_bounds fsMultiRedAuthAtomic_bounds
  fsPrgRedAuthAtomic_bounds fsPrgRedZeroAtomic_bounds fsPubRedAtomic_bounds
  fsSlotSaltRedAtomic_bounds fsSlotWireRedAtomic_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsCostedRedsInst
  fsPubRedAtomic
  hybOpMacro lSaltMacroBundle lWireMacroBundle multiMacroBundle prgZeroMacroBundle pubMacroBundle
  slotSwMacroBundle swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr eqFig8PubAdExpr eqLpubExpr eqSlotAdExpr eqWireSaltCtExpr
  eqWireSignalHdrExpr idKeyLitExpr lHeaderExpr lIdsExpr lPubOfExpr optBytesEqExpr optPtEqExpr
  pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed guardQ
  inlRed inlRed2 liftC liftE liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl
  symTbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compLitW_le compNodes exprLitW
  exprNodes fmax wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW
  compSize_le_two_dslCompSize compileComp_genW_op dslCompSize dslExprSize exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_finLoad sp_pairLoad sp_serPre
  sp_stStore)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC bits_le_of_lt_two_pow
  compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF_extWOp_K compLitK compMFOpB
  compMFTbl compMFTbl_bnd_K compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdLoadCode finGlue preLoadCode resGlue
  splitCode store3Code)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW SampCode
  SampL SampR SampW asmExtCodeC asmExtLC asmExtRC asmExtWC concreteCompMapCfmCode
  concreteCompMapCfmCode_L concreteCompMapCfmCode_R concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extL withInlineE_extR
  withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.Interface (Slots numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_inlR
  compOps_liftC compOps_renameM exprOps_renameM queriesIn_inlR queriesIn_liftC red2Ops_inlRed2
  red2Ops_liftRed2 redOps_inlRed redOps_liftRed)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navStep navSteps rC rD rI rN rONE
  rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (finLoadCode pairLoadCode regC regLen regOut regSt
  regT regX serPreCode stStoreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampI reSampR
  reSampR2)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Native.Code (blobLen loopC putBit putBit_length rdBit
  rdBit_length wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode nwSerCode_length nwSerPost nwSerPre
  wrConstSeq wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm
  sessCodTy slotOtccaCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode sLayPtDesCode_length
  sLayPtDesLen)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer fsaeadChalPrefix fsaeadPubChalSer
  otccaChalPrefix prefixedFlatSer regQ_ge13 saltPrfChalSer sessDomSer sessDomTy sessOpFlat
  sessOpTagBits sessOpTagBits_eq slotOtccaChalSer tyFlat)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ratchetCostBudgetN_mono)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsLSaltRed_fsPreSmall
  dynFsLWireRed_fsPreSmall dynFsPubRed_fsPreSmall dynFsSlotSaltRed_fsPreSmall
  dynFsSlotWireRed_fsPreSmall fsEMF0_extL fsEMF0_extR7 fsEMF0_extWOp_K fsEMF_extL fsEMF_extWOp_K
  fsLiftRest1_reSampR_small_and_ops fsOpW_K fsPadSmallTag fsPreSmall)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynExtOps
  dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed2 instDynComp instDynExpr
  instDynRed instDynRed2 prependIdsRed pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt
  dynFsLSaltRedExt_inst_fs dynFsLWireRed dynFsLWireRedExt dynFsLWireRedExt_inst_fs dynFsMultiRed
  dynFsMultiRedAuth dynFsMultiRedAuthExt dynFsMultiRedAuthExt_inst_fs dynFsMultiRedExt
  dynFsMultiRedExt_inst_fs dynFsPrgRedAuth dynFsPrgRedAuthExt dynFsPrgRedAuthExt_inst_fs
  dynFsPrgRedZero dynFsPrgRedZeroExt dynFsPrgRedZeroExt_inst_fs dynFsSlotSaltRed
  dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs dynFsSlotWireRed dynFsSlotWireRedExt
  dynFsSlotWireRedExt_inst_fs red2Ops_elimDynRed2_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds
  dynFsPubCC dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (SessStaticOK SessStaticOK2)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compNodes_inlR compNodes_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (exprNodes_elimDynExpr_le pureOpEmbFs)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (sLayPtDesCodeCap_length)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode
  flatSerLen flatSer_len_eq handlePCN_caps initPCN_caps nativeRC_pcCaps navCode_length navLen
  navStepsLen prefixedFlatSer_len_eq primW_codeQueryN sLayPtCapLen sLayPtDesLenCap_eq
  sLayPtDesLen_eq sLayPtPlainLen sp_flatSer sp_phaseDesCode sp_prefixedFlatSer sp_sLayPtDesCode
  sp_sLayPtDesCodeCap)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsLiftRest1
  fsLiftRest2 fsPadIface fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob
  copyBitsFromBlob_length fin2PCN fsCoinQC fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubXMax fsRatchet2StageRC fsRatchetPreBitTSer
  fsSlotAnsCap fsWireAnsCap fsaeadPubQC nativeRC2 prePCN resPCN saltPrfQC slotOtccaQC
  wireByte66Step wireByte66Step_length wireBytesVec66SerCode wireOtccaChalSerCode
  wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_L fsAdvSampCode_R
  fsAdvSampCode_W fsCoinSampCode fsCoinSampCode_L fsCoinSampCode_R fsCoinSampCode_W fsEMF fsEMF0
  red2Ops_compilePureTwoStageRed sumInl_extR)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI assoc6Code assocSumCode
  assocSumInlArm assocSumInlInrArm assocSumInrArm flatNSer fsCrOptTSer fsPubRTSer fsRatchetQL
  fsRatchetQL_adm fsRatchetRTSer fsRecvStTSer noWriteReg nwTSerCode nwTSerCode_length ofNSerI
  phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode phaseDesCode_length
  phaseDesLen singlePhaseCodecCode slotRTSer sumL6 tserList tserListPre tserListStep tserOpt
  tserPrefixed tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR saltPrfTargetIfaceR slotOtccaTargetIfaceR
  wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps (fsCodeCapOpB pureCodeCapB)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_le_four_size compLitW_liftC_le
  compLitW_reSampC compLitW_renameM exprLitW_inlOps exprLitW_inrOps opQTbl_sum_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.SimDynCodeSums (compNodes_guardQ_le_local
  compNodes_liftC_renameM compNodes_liftE_op_le opQTbl_sum_post_nodes_le4)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size compNodes_liftC_le
  exprNodes_inlOps exprNodes_inrOps exprNodes_renameM)

/-! ## §1. Cost-light `ExtR` for `fsEMF` (`ExtL`/`ExtWOp` reused from `BankedSessionSpecsS2Adv1Base`) -/

section ExtCodeCaps

private theorem fsEMF_sigParse_extR {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) :
    ExtR 7 (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) :=
  sumInl_extR
    (withInlineE_extR _ _ (loopBase_extR' ℓ Pt)
      (TblBnd.orElse
        ((compMFTbl_bnd_K ℓ Pt w hw64 (N := w) (by omega) le_rfl).mono
          (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225) (fun _ => le_rfl))
        ((atomicSignalMsgParseTbl_bnd ℓ Pt w hw64 le_rfl (compSz ℓ Pt w)
          (fun _ => le_rfl) (fun _ => le_rfl)).mono
          (fun _ _ => le_rfl) le_rfl (by decide : 922 ≤ 4225) (fun _ => Nat.zero_le _))) le_rfl)

end ExtCodeCaps

/-! ## §2. `SmallP N` helpers and clamped `QueryW` / `QueryL` / `QueryR` for all 5 FS `QueryCode`s -/

section QueryCaps

private theorem sp_iteC {N o lE lT : Nat} {cnd : RAMCond numRegs}
    {E T : Nat → List (RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N)
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  refine ⟨by simp [SmallF]; omega, ?_⟩
  rw [smallP_append]
  exact ⟨hE, by simp [SmallF]; omega, hT⟩

private theorem sp_loopC {N o lB : Nat} {cnd : RAMCond numRegs}
    {B : Nat → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N)
    (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) := by
  unfold loopC
  rw [hBl]
  simp only [SmallP, SmallF, smallP_append, and_true]
  exact ⟨by omega, hB, by omega⟩

private theorem sp_navSteps (N : Nat) : ∀ π : List Bool, SmallP N (navSteps π)
  | [] => trivial
  | false :: π => by
      change SmallP N (navStep false ++ navSteps π)
      rw [smallP_append]
      exact ⟨by simp [navStep, SmallP, SmallF], sp_navSteps N π⟩
  | true :: π => by
      change SmallP N (navStep true ++ navSteps π)
      rw [smallP_append]
      exact ⟨by simp [navStep, SmallP, SmallF], sp_navSteps N π⟩

private theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) :=
  ⟨trivial, sp_navSteps N π⟩

private theorem sp_rdBit (N : Nat) (rb rc : Fin numRegs) : SmallP N (rdBit rb rc) := by
  simp [rdBit, SmallP, SmallF]

private theorem sp_putBit {N o : Nat} (rb rk : Fin numRegs) (e : Bool)
    (ho : o + ((if e then 1 else 0) + 11) ≤ N) : SmallP N (putBit rb rk e o) := by
  cases e <;>
    { simp [putBit, iteC, SmallP, SmallF] at ho ⊢
      omega }

private theorem sp_wrConst {N o : Nat} (lenR : Fin numRegs) (b : Bool) (ho : o + 12 ≤ N) :
    SmallP N (wrConst lenR b o) :=
  ⟨trivial, sp_putBit rC lenR false (by simpa using ho)⟩

private theorem sp_wrConstSeq {N : Nat} (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 12 * bs.length ≤ N → SmallP N (wrConstSeq lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho
      simp only [wrConstSeq, smallP_append]
      exact ⟨sp_wrConst lenR b (by omega), sp_wrConstSeq lenR bs (o + 12) (by omega)⟩

private theorem sp_nwSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N)
    (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwSerCode S0 src o) := by
  unfold nwSerCode
  simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]
  omega

private theorem sp_nwTSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : TSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N)
    (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwTSerCode S0 src o) := by
  unfold nwTSerCode
  simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]
  omega

private theorem sp_copyBitsFromBlob {N : Nat} (lenR : Fin numRegs) :
    ∀ (k o : Nat), o + 19 * k ≤ N → SmallP N (copyBitsFromBlob lenR k o)
  | 0, _, _ => trivial
  | k + 1, o, ho => by
      simp only [copyBitsFromBlob, smallP_append]
      exact ⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega),
        sp_copyBitsFromBlob lenR k (o + 19) (by omega)⟩

private theorem sp_wireByte66Step {N : Nat} (lenR : Fin numRegs) (o : Nat)
    (ho : o + 255 ≤ N) : SmallP N (wireByte66Step lenR o) := by
  unfold wireByte66Step
  simp only [smallP_append]
  refine ⟨⟨by simp [blobLen, SmallP, SmallF], by simp [SmallP, SmallF]⟩, ?_,
    by simp [SmallP, SmallF]⟩
  refine sp_iteC (lE := 96) (lT := 153)
    (by simp [wrConstSeq_length]) (by simp [copyBitsFromBlob_length]) (by omega)
    (sp_wrConstSeq lenR (List.replicate 8 false) _ (by simp; omega)) ?_
  exact ⟨by simp [SmallF], sp_copyBitsFromBlob lenR 8 _ (by omega)⟩

private theorem sp_wireBytesVec66SerCode {N : Nat} (h66 : 66 ≤ N)
    (π : List Bool) (lenR : Fin numRegs) (o : Nat)
    (ho : o + ((navCode π).length + 261) ≤ N) :
    SmallP N (wireBytesVec66SerCode π lenR o) := by
  unfold wireBytesVec66SerCode
  simp only [smallP_append]
  refine ⟨sp_navCode N π, ⟨trivial, trivial, Nat.zero_le N, h66, trivial⟩, ?_⟩
  have ho1 : (o + (navCode π).length + 4) + (255 + 2) ≤ N := by linarith
  have ho2 : (o + (navCode π).length + 4 + 1) + 255 ≤ N := by linarith
  exact sp_loopC (cnd := .eq rI rZ) (o := o + (navCode π).length + 4) (B := wireByte66Step lenR)
    (lB := 255) (wireByte66Step_length lenR _) ho1 (sp_wireByte66Step lenR _ ho2)

private theorem sp_wireOtccaChalSerCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (h66 : 66 ≤ N) (hwN : w ≤ N) (g₀ : OTCCATag) (o : Nat)
    (ho : o + wireOtccaChalSerLen ℓ Pt w g₀ ≤ N) :
    SmallP N (wireOtccaChalSerCode ℓ Pt w g₀ o) := by
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  cases g₀ with
  | enc =>
      unfold wireOtccaChalSerCode
      unfold wireOtccaChalSerLen at ho
      dsimp only [List.length_cons, List.length_nil] at ho ⊢
      erw [flatSer_len_eq] at ho
      simp only [smallP_append]
      refine ⟨by simp only [nwSerPre, SmallP, SmallF, and_true, true_and]; omega,
        sp_wrConstSeq regQ [true, false] (o + 5) (by dsimp only [List.length_cons, List.length_nil]; omega),
        sp_wireBytesVec66SerCode h66 [false] regQ _ (by rw [hnav]; omega),
        sp_flatSer regQ_ge13 (.prod wireSignalHdrT PlainT) rfl [true] _
          (by erw [flatSer_len_eq]; omega),
        by simp only [nwSerPost, SmallP, SmallF, and_self]⟩
  | dec =>
      unfold wireOtccaChalSerCode
      unfold wireOtccaChalSerLen at ho
      dsimp only [List.length_cons, List.length_nil] at ho ⊢
      erw [flatSer_len_eq] at ho
      simp only [smallP_append]
      refine ⟨by simp only [nwSerPre, SmallP, SmallF, and_true, true_and]; omega,
        sp_wrConstSeq regQ [true, true] (o + 5) (by dsimp only [List.length_cons, List.length_nil]; omega),
        sp_wireBytesVec66SerCode h66 [false] regQ _ (by rw [hnav]; omega),
        sp_flatSer regQ_ge13 (.prod (B 32) U64) rfl [true] _
          (by erw [flatSer_len_eq]; omega),
        by simp only [nwSerPost, SmallP, SmallF, and_self]⟩

private theorem flatMap_two_len : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
        flatMap_two_len bs]
      omega

private theorem natToBits_len_le : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k
  | _, 0, _ => by simp [natToBits]
  | 0, n + 1, h => by omega
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (natToBits_len_le k ((n + 1) / 2) hdiv)

private theorem encode_nat_len_le {n k : ℕ} (h : n < 2 ^ k) :
    (BitCodec.encode n).length ≤ 2 * k + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, flatMap_two_len]
  have := natToBits_len_le k n h
  simp only [List.length_cons, List.length_nil]
  omega

private theorem findIdx_go_le {α : Type} (p : α → Bool) :
    ∀ (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length
  | [], acc => by simp [List.findIdx.go]
  | _ :: l, acc => by
      simp only [List.findIdx.go, List.length_cons]
      split
      · omega
      · have := findIdx_go_le p l (acc + 1); omega

private theorem idxOf_le_length {α : Type} [BEq α] (a : α) (l : List α) :
    l.idxOf a ≤ l.length := by
  simpa [List.idxOf, List.findIdx] using findIdx_go_le (· == a) l 0

private def fsSmallOp : SessOp → Bool
  | .sym (.hmacSha256Op w_tag) => decide (w_tag.1 < 2 ^ 32)
  | _ => true

private theorem fsSessOpTagBits_len_le (o : SessOp) (hs : fsSmallOp o = true) :
    (sessOpTagBits o).length ≤ 76 := by
  rw [sessOpTagBits_eq]
  rcases o with o | o | o | _ | _ | o | _
  · have h0 : (BitCodec.encode (0 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : symOpList.idxOf o + 1 < 2 ^ 4 := by
      have := idxOf_le_length o symOpList
      have hL : symOpList.length = 10 := rfl
      omega
    have hi : (BitCodec.encode (symOpList.idxOf o + 1)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    cases o with
    | hmacSha256Op w_tag =>
        have hw : w_tag.1 < 2 ^ 32 := of_decide_eq_true hs
        have hz : (BitCodec.encode (0 : Nat)).length ≤ 2 := encode_nat_len_le (k := 0) (by decide)
        have hwB : (BitCodec.encode (w_tag : Nat)).length ≤ 66 := encode_nat_len_le (k := 32) hw
        change (BitCodec.encode (0 : Nat) ++
          (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w_tag : Nat))).length ≤ 76
        rw [List.length_append, List.length_append]
        omega
    | _ =>
        change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (_ + 1)).length ≤ 76
        rw [List.length_append]
        omega
  · have h1 : (BitCodec.encode (1 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : grpOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o grpOpList
      have hL : grpOpList.length = 8 := rfl
      omega
    have hi : (BitCodec.encode (grpOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (grpOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · have h2 : (BitCodec.encode (2 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : spqrOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o spqrOpList
      have hL : spqrOpList.length = 12 := rfl
      omega
    have hi : (BitCodec.encode (spqrOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (spqrOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · exact (encode_nat_len_le (n := 3) (k := 3) (by decide)).trans (by omega)
  · exact (encode_nat_len_le (n := 4) (k := 3) (by decide)).trans (by omega)
  · have h5 : (BitCodec.encode (5 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : curveOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o curveOpList
      have hL : curveOpList.length = 2 := rfl
      omega
    have hi : (BitCodec.encode (curveOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (5 : Nat) ++ BitCodec.encode (curveOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · exact (encode_nat_len_le (n := 6) (k := 3) (by decide)).trans (by omega)

/-- Tag predicate on `fsCoinPadIfaceR` bounding parametric `.hmacSha256Op w` tags to `w.1 < 2 ^ 32`. -/
private def fsSmallCoinTag {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto}
    {encT : Pt → PublicKey} {hw0 : 0 < w} :
    (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag → Bool
  | .inl (.inl ⟨.inr (.inr (.hmacSha256Op w_tag)), _⟩) => decide (w_tag.1 < 2 ^ 32)
  | _ => true

private theorem primW_fsCovPrimCode {ℓ w n N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcap : ∀ sOp, fsPrimAnsCap ℓ n sOp ≤ N) (pre : List Bool)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    PrimW N (fsCovPrimCode ℓ Pt w hw0 n pre o).1 (fsCovPrimCode ℓ Pt w hw0 n pre o).2.1 1 := by
  rcases o with ⟨p | (⟨⟩ | symOp), h⟩
  · exact nomatch h
  · dsimp only [fsCovPrimCode]
    exact primW_codeQueryN
      (fun o' ho' => ⟨nwSerCode_length _ regX o',
        sp_nwSerCode _ regX o' (by omega) hwN ho' (by
          dsimp only [sessDomSer] at ho' ⊢
          exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega))⟩)
      (fun _ ho' => sp_pqLenGuardBlk (hcap .ptEnc) ho')
      (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
        sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)
  · dsimp only [fsCovPrimCode]
    exact primW_codeQueryN
      (fun o' ho' => ⟨nwSerCode_length _ regX o',
        sp_nwSerCode _ regX o' (by omega) hwN ho' (by
          dsimp only [sessDomSer] at ho' ⊢
          exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega))⟩)
      (fun _ ho' => sp_pqLenGuardBlk (hcap (.sym symOp)) ho')
      (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
        sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)

private theorem len_fsCovPrimCode_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (hw0 : 0 < w) (pre : List Bool) (hpre : pre.length ≤ 1)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true })
    (hs : match o.1 with
      | .inr (.inr (.hmacSha256Op w_tag)) => decide (w_tag.1 < 2 ^ 32) = true
      | _ => True) :
    (fsCovPrimCode ℓ Pt w hw0 n pre o).2.1 + 6 ≤ 4225 := by
  rcases o with ⟨p | (⟨⟩ | symOp), h⟩
  · exact nomatch h
  · have htag := fsSessOpTagBits_len_le .ptEnc rfl
    unfold fsCovPrimCode sessDomSer
    dsimp only
    erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
    rw [List.length_append]
    simp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]
    omega
  · have hsmall : fsSmallOp (.sym symOp) = true := by
      cases symOp with
      | hmacSha256Op w_tag => exact hs
      | _ => rfl
    have htag := fsSessOpTagBits_len_le (.sym symOp) hsmall
    cases symOp <;>
      (unfold fsCovPrimCode sessDomSer
       dsimp only
       erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
       rw [List.length_append]
       simp only [List.nil_append, List.cons_append, sLayPtPlainLen, aSortDesLen, flatSerLen,
         navLen, navStepsLen]
       omega)

/-- Bundled `QueryW (2 ^ 192)`, `QueryL 4225`, and `QueryR 32` caps on a clamped FS `QueryCode`. -/
private structure FsQCCaps {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (U : I.Tag → Bool) (qc : QueryCode I) : Prop where
  qW : QueryW (2 ^ 192) (clampQueryCode U qc)
  qL : QueryL 4225 (clampQueryCode U qc)
  qR_c : QueryR 32 (clampQueryCode U qc)

private theorem fs_hWidth_caps {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    fsFB ℓ n ≤ 2 ^ 192 ∧
    fsHB ℓ n ≤ 2 ^ 192 ∧
    (∀ sOp, fsPrimAnsCap ℓ n sOp ≤ 2 ^ 192) ∧
    (∀ g₀, fsSlotAnsCap ℓ g₀ ≤ 2 ^ 192) ∧
    (∀ g₀, fsPubAnsCap ℓ q g₀ ≤ 2 ^ 192) ∧
    (∀ g₀, fsWireAnsCap ℓ n g₀ ≤ 2 ^ 192) ∧
    fsQ q + maxForwardJumps + 2 < 2 ^ 192 ∧
    bits (fsRatchetCostBudget (fsQ q) 0) ≤ 192 := by
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h1024 : 1 ≤ 1024 * w := by have := hWin.1; omega
  have hSlotLt : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h1024) h48
  have hSlot192 : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 2 ^ 192 :=
    (lt_of_lt_of_le hSlotLt hw2).le
  have hTlt : 2 * sessionRAMTimeMax ℓ qep q n < 2 ^ w := lt_two_pow_of_ramWidthOK hW
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hrcb_mono : ratchetCostBudgetN (fsQ q) 0 ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetN_mono hfsQ_le (Nat.zero_le _)
  have hrcb_time : ratchetCostBudget (fsQ q) 0 ≤ sessionRAMTimeMax ℓ qep q n := by
    have h1 : ratchetCostBudget (fsQ q) 0 = ratchetCostBudgetN (fsQ q) 0 := rfl
    have hK : ramTimeK = 65536 := rfl
    rw [h1]; simp only [sessionRAMTimeMax, ramTime, hK]; omega
  have hbits0 : bits 0 = 1 := rfl
  have hmfj : maxForwardJumps = 25000 := rfl
  have hpubCr_le : 2 ^ 25 * (fsQ q + 1) ≤ ratchetCostBudget (fsQ q) 0 := by
    unfold ratchetCostBudget; rw [hbits0, hmfj]
    have hsq : fsQ q + 1 ≤ (fsQ q + 1) ^ 2 := by nlinarith
    nlinarith
  have hrcb_lt : ratchetCostBudget (fsQ q) 0 < 2 ^ w := by omega
  have hrcb_192 : ratchetCostBudget (fsQ q) 0 ≤ 2 ^ 192 := (lt_of_lt_of_le hrcb_lt hw2).le
  refine ⟨by dsimp only [fsFB]; omega, by dsimp only [fsHB, fsFB]; omega,
    fun sOp => ?_, fun g₀ => ?_, fun g₀ => ?_, fun g₀ => ?_, by omega,
    (bits_le_of_lt_two_pow (pos_of_ramWordWindow hWin)
      (lt_of_le_of_lt (Nat.min_le_left _ _) hrcb_lt)).trans hWin.2⟩
  · rcases sOp with symOp | _ | _ | _ | _ | _ | _
    · cases symOp <;> (dsimp only [fsPrimAnsCap]; omega)
    all_goals (dsimp only [fsPrimAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsSlotAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsPubAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsWireAnsCap]; omega)

private theorem fsAdvQC_caps_gen {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (fsPadIface ℓ Pt C encT W I))
    (hPrimCode : ∀ o, qc.gQ (.inl (.inl o)) = (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 ∧
      qc.lQ (.inl (.inl o)) = (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 ∧
      qc.rQ (.inl (.inl o)) = 1)
    (hGameW : ∀ g₀ : I.Tag, PrimW (2 ^ 192) (qc.gQ (.inl (.inr (.inr g₀))))
      (qc.lQ (.inl (.inr (.inr g₀)))) (qc.rQ (.inl (.inr (.inr g₀)))))
    (hGameL : ∀ g₀ : I.Tag, qc.lQ (.inl (.inr (.inr g₀))) + 6 ≤ 4225)
    (hGameR : ∀ g₀ : I.Tag, qc.rQ (.inl (.inr (.inr g₀))) + 2 ≤ 32)
    (hRestR : ∀ r, qc.rQ (.inr r) + 2 ≤ 32) :
    FsQCCaps fsPadSmallTag qc := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, hPrim, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  have hR : QueryR 32 qc := ⟨fun g => by
    rcases g with (o | (s | g₀)) | r
    · obtain ⟨_, _, hr⟩ := hPrimCode o; rw [hr]; show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · exact hGameR g₀
    · exact hRestR r⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨hR.req_le⟩⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · obtain ⟨hc, hl, hr⟩ := hPrimCode o
        rw [hc, hl, hr]
        exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [false] o
      · exact nomatch s.2
      · exact hGameW g₀
      · exact Bool.noConfusion hs
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · obtain ⟨_, hl, _⟩ := hPrimCode o
        rw [hl]
        refine len_fsCovPrimCode_le hw0 [false] (by decide) o ?_
        rcases o with ⟨p | (⟨⟩ | symOp), ho⟩
        · exact nomatch ho
        · trivial
        · cases symOp with
          | hmacSha256Op _ => exact hs
          | _ => trivial
      · exact nomatch s.2
      · exact hGameL g₀
      · exact Bool.noConfusion hs
    · show 0 + 6 ≤ 4225; omega

private theorem fsaeadPubQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsPadSmallTag (fsaeadPubQC ℓ Pt C encT w hw0 n q) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  have hcap58 : 2 ^ 58 - 1 ≤ 2 ^ 192 := by norm_num
  obtain ⟨_, _, _, _, hPub, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine fsAdvQC_caps_gen C encT hw0 hWin hℓ hW hPt (fsaeadPubQC ℓ Pt C encT w hw0 n q)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun g₀ => by
      dsimp only [fsaeadPubQC]
      exact primW_codeQueryN
        (fun o' ho' => ⟨nwSerCode_length _ regX o',
          sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by
            cases g₀ <;>
              (dsimp only [fsaeadPubChalSer] at ho' ⊢
               exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega)))⟩)
        (fun _ ho' => sp_pqLenGuardBlk (hPub g₀) ho')
        (fun o' ho' => ⟨sLayPtDesCodeCap_length w hw0 (2 ^ 58 - 1) _ _ o',
          sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcap58 _ _ o' ho'⟩))
    (fun g₀ => by
      cases g₀ <;>
        (unfold fsaeadPubQC fsaeadPubChalSer; dsimp only
         erw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
         unfold fsaeadChalPrefix
         try unfold fsaeadPubTargetIface fig8PubAdT fig8HdrT PtT lctT fsSendStT fsRecvStT fsRrT lpubT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
         dsimp only
         simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil,
           sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen]
         omega))
    (fun _ => by show 1 + 2 ≤ 32; omega) (fun _ => by show 1 + 2 ≤ 32; omega)

private theorem slotOtccaQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsPadSmallTag (slotOtccaQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, _, hSlot, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine fsAdvQC_caps_gen C encT hw0 hWin hℓ hW hPt (slotOtccaQC ℓ Pt C encT w hw0 n)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun g₀ => by
      dsimp only [slotOtccaQC]
      exact primW_codeQueryN
        (fun o' ho' => ⟨nwSerCode_length _ regX o',
          sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by
            cases g₀ <;>
              (dsimp only [slotOtccaChalSer] at ho' ⊢
               exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega)))⟩)
        (fun _ ho' => sp_pqLenGuardBlk (hSlot g₀) ho')
        (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
          sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩))
    (fun g₀ => by
      cases g₀ <;>
        (unfold slotOtccaQC slotOtccaChalSer; dsimp only
         erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
         unfold otccaChalPrefix
         try unfold slotOtccaTargetIface slotAdT fig8PubAdT fig8HdrT PtT lpubT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
         dsimp only
         simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil,
           sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]
         omega))
    (fun _ => by show 1 + 2 ≤ 32; omega) (fun _ => by show 1 + 2 ≤ 32; omega)

private theorem saltPrfQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsPadSmallTag (saltPrfQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have h2048 : 2048 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  refine fsAdvQC_caps_gen C encT hw0 hWin hℓ hW hPt (saltPrfQC ℓ Pt C encT w hw0 n)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ => by
      dsimp only [saltPrfQC]
      exact primW_codeQueryN
        (fun o' ho' => ⟨nwSerCode_length _ regX o',
          sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by
            dsimp only [saltPrfChalSer] at ho' ⊢
            exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega))⟩)
        (fun _ ho' => sp_pqLenGuardBlk h2048 ho')
        (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
          sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩))
    (fun g₀ => by
      cases g₀
      unfold saltPrfQC saltPrfChalSer; dsimp only
      erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
      try unfold saltPrfTargetIface derivedMsgKeysT BV256 B
      simp only [List.length_cons, List.length_nil, sLayPtPlainLen, aSortDesLen, flatSerLen,
        navLen, navStepsLen]
      omega)
    (fun _ => by show 1 + 2 ≤ 32; omega) (fun _ => by show 1 + 2 ≤ 32; omega)

private theorem wireOtccaQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsPadSmallTag (wireOtccaQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have h66 : (66 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, _, _, _, hWire, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine fsAdvQC_caps_gen C encT hw0 hWin hℓ hW hPt (wireOtccaQC ℓ Pt C encT w hw0 n)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun g₀ => by
      dsimp only [wireOtccaQC]
      exact primW_codeQueryN
        (fun o' ho' => ⟨wireOtccaChalSerCode_length ℓ Pt w g₀ o',
          sp_wireOtccaChalSerCode h66 hwN g₀ o' ho'⟩)
        (fun _ ho' => sp_pqLenGuardBlk (hWire g₀) ho')
        (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
          sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩))
    (fun g₀ => by
      cases g₀ <;>
        (unfold wireOtccaQC wireOtccaChalSerLen; dsimp only
         erw [flatSer_len_eq, sLayPtDesLen_eq]
         try unfold wireOtccaTargetIface wireSignalHdrT PlainT BV256 B U64 U32
         simp only [List.nil_append, List.cons_append, sLayPtPlainLen, aSortDesLen, flatSerLen,
           navLen, navStepsLen]
         omega))
    (fun _ => by show 1 + 2 ≤ 32; omega) (fun _ => by show 1 + 2 ≤ 32; omega)

private theorem fsCoinQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsSmallCoinTag (fsCoinQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, hPrim, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  have hR : QueryR 32 (fsCoinQC ℓ Pt C encT w hw0 n) := ⟨fun g => by
    rcases g with (o | (s | g₀)) | r
    · show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · exact nomatch g₀
    · show 1 + 2 ≤ 32; omega⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨hR.req_le⟩⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [] o
      · exact nomatch s.2
      · exact nomatch g₀
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · refine len_fsCovPrimCode_le hw0 [] (by decide) o ?_
        rcases o with ⟨p | (⟨⟩ | symOp), ho⟩
        · exact nomatch ho
        · trivial
        · cases symOp with
          | hmacSha256Op _ => exact hs
          | _ => trivial
      · exact nomatch s.2
      · exact nomatch g₀
      · show 0 + 6 ≤ 4225; omega
    · omega

end QueryCaps

/-! ## §3. 1-stage (`dynFsPubCC`, `dynFsSlotCC`) & 2-stage (`fsRatchet2StageRC`) phase codec caps -/

section PhaseCodecCaps

private theorem sp_tserPrefixed {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : TSerI w enc lenR t π) (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserPrefixed h13 pre A).len ≤ N) :
    SmallP N ((tserPrefixed h13 pre A).code o) := by
  simp only [tserPrefixed] at ho ⊢
  rw [smallP_append]
  exact ⟨sp_wrConstSeq lenR pre o (by omega), hA _ (by omega)⟩

private theorem sp_tserProd {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserProd h13 A B).len ≤ N) :
    SmallP N ((tserProd h13 A B).code o) := by
  simp only [tserProd] at ho ⊢
  rw [smallP_append]
  exact ⟨hA o (by omega), hB (o + A.len) (by omega)⟩

private theorem sp_tserOpt {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [false]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserOpt h13 A).len ≤ N) :
    SmallP N ((tserOpt h13 A).code o) := by
  simp only [tserOpt] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, ?_⟩
  refine sp_iteC (lE := 12 + A.len) (lT := 12)
    (by simp [wrConst_length, A.code_length]) (wrConst_length _ _ _) (by omega) ?_
    (sp_wrConst lenR false (by omega))
  rw [smallP_append]
  exact ⟨sp_wrConst lenR true (by omega), hA _ (by omega)⟩

private theorem sp_tserList {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false])
    (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true)
    (π : List Bool) (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserList A hA_noRI π).len ≤ N) :
    SmallP N ((tserList A hA_noRI π).code o) := by
  simp only [tserList] at ho ⊢
  simp only [smallP_append]
  refine ⟨sp_navCode N π, by simp [tserListPre, SmallP, SmallF], ?_,
    sp_wrConst regQ false (by omega)⟩
  refine sp_loopC (lB := 12 + A.len + 3)
    (by simp [tserListStep, wrConst_length, A.code_length]; omega) (by omega) ?_
  unfold tserListStep
  simp only [smallP_append]
  exact ⟨sp_wrConst regQ true (by omega), hA _ (by omega), by simp [SmallP, SmallF]⟩

private theorem sp_tserUntaggedSum {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [true])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserUntaggedSum h13 A B).len ≤ N) :
    SmallP N ((tserUntaggedSum h13 A B).code o) := by
  simp only [tserUntaggedSum] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, trivial, ?_⟩
  exact sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega)
    (hB _ (by omega)) (hA _ (by omega))

private theorem sp_flatNSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) (o : Nat)
    (ho : o + (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len ≤ N) :
    SmallP N ((flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).code o) :=
  sp_flatSer regQ_ge13 t ht π o ho

private theorem sp_fsRecvStTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserProd regQ_ge13 _ _
    (sp_flatNSer BV256 rfl _)
    (sp_tserProd regQ_ge13 _ _
      (sp_flatNSer .nat rfl _)
      (sp_tserList _ _ _ (sp_flatNSer (.prod .nat BV256) rfl [false])))
    o ho

private theorem sp_fsCrOptTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserOpt regQ_ge13 _
    (sp_tserProd regQ_ge13 _ _ (sp_flatNSer fsSendStT rfl _) (sp_fsRecvStTSer _)) o ho

private theorem sp_slotRTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (o : Nat) (ho : o + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ N) :
    SmallP N ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_flatNSer (.opt wireSaltCtT) rfl [true])
    (sp_flatNSer (.opt PlainT) rfl [true]) o ho

private theorem sp_fsPubRTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_flatNSer (.opt lctT) rfl _)
    (sp_tserUntaggedSum regQ_ge13 _ _
      (sp_flatNSer (.opt fsSendStT) rfl _)
      (sp_tserUntaggedSum regQ_ge13 _ _
        (sp_fsCrOptTSer _)
        (sp_flatNSer (.opt (fsRrT (.prod lpubT PlainT))) rfl _)))
    o ho

private theorem sp_fsRatchetRTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_flatNSer (.opt lctT) rfl _)
    (sp_tserUntaggedSum regQ_ge13 _ _
      (sp_flatNSer (.opt fsSendStT) rfl _)
      (sp_tserUntaggedSum regQ_ge13 _ _
        (sp_fsCrOptTSer _)
        (sp_flatNSer (.opt (fsRrT PlainT)) rfl _)))
    o ho

private theorem sp_fsRatchetPreBitTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (o : Nat) (ho : o + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ N) :
    SmallP N ((fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_tserPrefixed regQ_ge13 [false] _ (sp_fsRatchetRTSer [true]))
    (sp_tserPrefixed regQ_ge13 [true] _ (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [true])) o ho

private theorem sp_assocSumCode_local {N o : Nat} (h1 : 1 ≤ N) (ho : o + 26 ≤ N) :
    SmallP N (assocSumCode o) := by
  unfold assocSumCode
  rw [smallP_append]
  refine ⟨⟨h1, Nat.zero_le N, trivial, trivial⟩, ?_⟩
  refine sp_iteC (lE := 5) (lT := 16) rfl
    (by simp only [assocSumInlArm, assocSumInlInrArm, iteC, List.length_append, List.length_cons,
      List.length_nil])
    (by omega) (by simp only [assocSumInrArm, SmallP, SmallF, and_self]) ?_
  unfold assocSumInlArm
  rw [smallP_append]
  refine ⟨by simp only [SmallP, SmallF, and_self], ?_⟩
  exact sp_iteC (E := fun _ => assocSumInlInrArm) (T := fun _ => ([] : List (RAMInstr numRegs)))
    (lE := 11) (lT := 0) rfl rfl (by omega)
    (by simp only [assocSumInlInrArm, SmallP, SmallF, and_self]) trivial

private theorem sp_assoc6Code_local {N o : Nat} (h1 : 1 ≤ N) (ho : o + 104 ≤ N) :
    SmallP N (assoc6Code o) := by
  unfold assoc6Code
  simp only [smallP_append]
  exact ⟨sp_assocSumCode_local h1 (by omega), sp_assocSumCode_local h1 (by omega),
    sp_assocSumCode_local h1 (by omega), sp_assocSumCode_local h1 (by omega)⟩

private theorem sp_phaseDesAssoc6Code {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t0 t1 t2 t3 t4 t5 : Ty (atomicSig ℓ Pt))
    (hnt : (sumL6 t0 t1 t2 t3 t4 t5).NoTbl)
    (o : Nat) (ho : o + phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 t0 t1 t2 t3 t4 t5 hnt ≤ N) :
    SmallP N (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 t0 t1 t2 t3 t4 t5 hnt o) := by
  unfold phaseDesAssoc6Code
  simp only [phaseDesAssoc6Len] at ho
  simp only [smallP_append]
  exact ⟨by simp [desPrologue, SmallP, SmallF]; omega,
    by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hnt (o + 4) (by omega),
    sp_assoc6Code_local (by omega) (by omega)⟩

@[simp] private theorem flatNSer_len {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len = flatSerLen t π :=
  flatSer_len_eq regQ_ge13 t ht π

private theorem dynOneStage_des_cases {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (qDes : Nat → List (RAMInstr numRegs)) (qDesLen : Nat)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
    (t : Ty (atomicSig ℓ Pt)) :
    let cc := dynOneStageGameCodecCode w hw0 qDes qDesLen hqD rSer tD tS
    (t = .unit ∧ cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) ∨
    (t = .bool ∧ cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) ∨
    (t = dynInTy .unit ∧
      cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit)
        ⟨⟨trivial, trivial⟩, trivial⟩) ∨
    (cc.des t = qDes ∧ cc.desLen t = qDesLen) := by
  intro cc
  cases t with
  | unit => exact Or.inl ⟨rfl, rfl, rfl⟩
  | bool => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | prod a b =>
      cases a with
      | prod a1 a2 =>
          cases a1 with
          | base s1 =>
              cases s1 with
              | idKey =>
                  cases a2 with
                  | base s2 =>
                      cases s2 with
                      | idKey =>
                          cases b with
                          | unit => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                          | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                      | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                  | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem dynFsPubCC_small {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFsPubCC ℓ Pt w hw0 n q) N := by
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · rcases dynOneStage_des_cases hw0 _ _ _ _ t with
        ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩
    · dsimp only [dynFsPubCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
    · dsimp only [dynFsPubCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
    · dsimp only [dynFsPubCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
    · dsimp only [dynFsPubCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _ o ho
  · cases t with
    | unit =>
        dsimp only [dynFsPubCC, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by omega))
    | bool =>
        dsimp only [dynFsPubCC, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [] (o + 5) (by omega))
    | _ =>
        dsimp only [dynFsPubCC, dynOneStageGameCodecCode] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_fsPubRTSer [] (o + 5) (by omega))

private theorem dynFsSlotCC_small {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFsSlotCC ℓ Pt w hw0 n q) N := by
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · rcases dynOneStage_des_cases hw0 _ _ _ _ t with
        ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩
    · dsimp only [dynFsSlotCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
    · dsimp only [dynFsSlotCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
    · dsimp only [dynFsSlotCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
    · dsimp only [dynFsSlotCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (slotOtccaCodec ℓ Pt).Q _ o ho
  · cases t with
    | unit =>
        dsimp only [dynFsSlotCC, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by omega))
    | bool =>
        dsimp only [dynFsSlotCC, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [] (o + 5) (by omega))
    | _ =>
        dsimp only [dynFsSlotCC, dynOneStageGameCodecCode] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_slotRTSer (o + 5) (by omega))

private theorem dynFsPubCC_desLen_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFsPubCC ℓ Pt w hw0 n q).desLen t ≤ 3600 := by
  rcases dynOneStage_des_cases hw0 _ _ _ _ t with
      ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · dsimp only [dynFsPubCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  · dsimp only [dynFsPubCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  · dsimp only [dynFsPubCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]
    try unfold dynInTy IdsT IdKey
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega
  · dsimp only [dynFsPubCC] at hl ⊢; rw [hl]
    unfold phaseDesAssoc6Len; erw [sLayPtDesLen_eq]
    try unfold sumL6 fig8HdrT PtT lpubT lctT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega

private theorem dynFsSlotCC_desLen_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFsSlotCC ℓ Pt w hw0 n q).desLen t ≤ 3600 := by
  rcases dynOneStage_des_cases hw0 _ _ _ _ t with
      ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · dsimp only [dynFsSlotCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  · dsimp only [dynFsSlotCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  · dsimp only [dynFsSlotCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]
    try unfold dynInTy IdsT IdKey
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega
  · dsimp only [dynFsSlotCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]
    try unfold slotOtccaCodec slotAdT fig8PubAdT fig8HdrT PtT lpubT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega

private theorem fsCrOptTSer_ttt_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w ((([] ++ [true]) ++ [true]) ++ [true])).len ≤ 400 := by
  dsimp only [fsCrOptTSer, fsRecvStTSer, tserOpt, tserProd, tserList]
  erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]
  try unfold fsSendStT BV256 B U64 U32
  simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
  omega

private theorem fsPubRTSer_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).len ≤ 1900 := by
  have hCr := fsCrOptTSer_ttt_len_le (ℓ := ℓ) (Pt := Pt) (w := w)
  simp only [List.cons_append, List.nil_append] at hCr
  have h1 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt lctT) rfl ([] ++ [true])
  have h2 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt fsSendStT) rfl
    (([] ++ [true]) ++ [true])
  have h3 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt (fsRrT (.prod lpubT PlainT))) rfl
    ((([] ++ [true]) ++ [true]) ++ [true])
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI]
  rw [h1, h2, h3]
  try unfold fsRrT lpubT PlainT fsSendStT BV256 B lctT wireSaltCtT wireSignalHdrT U64 U32
  simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
  omega

private theorem slotRTSer_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    (slotRTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ 1900 := by
  dsimp only [slotRTSer, tserUntaggedSum, ofNSerI]
  erw [flatNSer_len]; erw [flatNSer_len]
  try unfold wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
  simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
  omega

private theorem dynFsPubCC_serLen_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFsPubCC ℓ Pt w hw0 n q).serLen t ≤ 2000 := by
  cases t with
  | unit =>
      dsimp only [dynFsPubCC, dynOneStageGameCodecCode, ofNSerI, flatNSer]
      erw [flatSer_len_eq]; dsimp only [flatSerLen]; omega
  | bool =>
      dsimp only [dynFsPubCC, dynOneStageGameCodecCode, ofNSerI, flatNSer]
      erw [flatSer_len_eq]; dsimp only [flatSerLen, navLen, navStepsLen]; omega
  | _ =>
      have := fsPubRTSer_len_le (ℓ := ℓ) (Pt := Pt) (w := w)
      dsimp only [dynFsPubCC, dynOneStageGameCodecCode]
      omega

private theorem dynFsSlotCC_serLen_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFsSlotCC ℓ Pt w hw0 n q).serLen t ≤ 2000 := by
  cases t with
  | unit =>
      dsimp only [dynFsSlotCC, dynOneStageGameCodecCode, ofNSerI, flatNSer]
      erw [flatSer_len_eq]; dsimp only [flatSerLen]; omega
  | bool =>
      dsimp only [dynFsSlotCC, dynOneStageGameCodecCode, ofNSerI, flatNSer]
      erw [flatSer_len_eq]; dsimp only [flatSerLen, navLen, navStepsLen]; omega
  | _ =>
      have := slotRTSer_len_le (ℓ := ℓ) (Pt := Pt) (w := w)
      dsimp only [dynFsSlotCC, dynOneStageGameCodecCode]
      omega

private theorem fsRatchetRTSer_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (hπ : π.length ≤ 1) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ 1900 := by
  rcases π with _ | ⟨b, _ | _⟩
  · dsimp only [fsRatchetRTSer, fsCrOptTSer, fsRecvStTSer, tserUntaggedSum, ofNSerI, tserOpt,
      tserProd, tserList]
    erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]
    try unfold fsRrT PlainT fsSendStT BV256 B lctT wireSaltCtT wireSignalHdrT U64 U32
    simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
    omega
  · cases b <;>
      (dsimp only [fsRatchetRTSer, fsCrOptTSer, fsRecvStTSer, tserUntaggedSum, ofNSerI, tserOpt,
         tserProd, tserList]
       erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]
       try unfold fsRrT PlainT fsSendStT BV256 B lctT wireSaltCtT wireSignalHdrT U64 U32
       simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
       omega)
  · simp only [List.length_cons] at hπ; omega

private theorem sp_cdLoadCode {N dst : Nat} (hdst : dst ≤ N) : SmallP N (cdLoadCode dst) := by
  unfold cdLoadCode
  rw [smallP_append]
  exact ⟨by simp [SmallP, SmallF], sp_finLoad hdst⟩

private theorem sp_store3Code {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N)
    (rA rB rC' : Fin numRegs) : SmallP N (store3Code FB rA rB rC') := by
  simp only [store3Code, SmallP, SmallF, true_and, and_true]
  exact ⟨hFB, h1⟩

private theorem sp_splitCode {N : Nat} (h1 : 1 ≤ N) (src : Fin numRegs) :
    SmallP N (splitCode src) :=
  ⟨h1, trivial, trivial, trivial, trivial⟩

private theorem sp_resGlue {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (resGlue FB) :=
  smallP_append.mpr ⟨sp_splitCode h1 regSt, sp_store3Code hFB h1 regC regT regX⟩

private theorem sp_finGlue {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (finGlue FB) :=
  smallP_append.mpr ⟨sp_splitCode h1 regX, sp_store3Code hFB h1 regSt regT regC⟩

private theorem sp_preLoadCode {N dst : Nat} (hdst : dst ≤ N) (h1 : 1 ≤ N) :
    SmallP N (preLoadCode dst) := by
  simp only [preLoadCode, SmallP, SmallF, true_and, and_true]
  exact ⟨hdst, h1⟩

private theorem prePCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S}
    (hc : CodecSmall cc N) {FB dst room xMax lB : Nat} {Qt Rt Ct : Ty S}
    (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct) ≤ N) :
    PCCaps N (cc.desLen Qt + cc.serLen (.sum Rt Ct) + 22)
      (prePCN cc FB dst room xMax lB Qt Rt Ct) := by
  have hpre : SmallP N (prePCN cc FB dst room xMax lB Qt Rt Ct).pre :=
    smallP_append.mpr ⟨hc.1 Qt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (prePCN cc FB dst room xMax lB Qt Rt Ct).suf :=
    smallP_append.mpr ⟨sp_preLoadCode hdst (by omega),
      smallP_append.mpr ⟨sp_serPre, hc.2 (.sum Rt Ct) _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [prePCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      preLoadCode, serPreCode, List.length_cons, List.length_nil]
    omega
  · simp only [prePCN, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem cdPCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S}
    (hc : CodecSmall cc N) {FB dst room xMax lB : Nat} {Bt Ot : Ty S}
    (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Bt + 5 + lB + 4 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen Bt + cc.serLen Ot + 11) (cdPCN cc FB dst room xMax lB Bt Ot) := by
  have hpre : SmallP N (cdPCN cc FB dst room xMax lB Bt Ot).pre :=
    smallP_append.mpr ⟨hc.1 Bt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (cdPCN cc FB dst room xMax lB Bt Ot).suf :=
    smallP_append.mpr ⟨sp_cdLoadCode hdst,
      smallP_append.mpr ⟨sp_serPre, hc.2 Ot _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [cdPCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode, cdLoadCode,
      finLoadCode, serPreCode, List.length_cons, List.length_nil]
    omega
  · simp only [cdPCN, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem resPCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S}
    (hc : CodecSmall cc N) {FB dst room xMax lB : Nat} {Yt Rt : Ty S}
    (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Yt + 11 + lB + 7 + 2 + cc.serLen Rt ≤ N) :
    PCCaps N (cc.desLen Yt + cc.serLen Rt + 20) (resPCN cc FB dst room xMax lB Yt Rt) := by
  have hpre : SmallP N (resPCN cc FB dst room xMax lB Yt Rt).pre :=
    smallP_append.mpr ⟨hc.1 Yt 0 (by omega), sp_resGlue hFB (by omega)⟩
  have hsuf : SmallP N (resPCN cc FB dst room xMax lB Yt Rt).suf :=
    smallP_append.mpr ⟨sp_pairLoad hdst (by omega),
      smallP_append.mpr ⟨sp_serPre, hc.2 Rt _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [resPCN, List.length_append, cc.des_length, cc.ser_length, resGlue, splitCode,
      store3Code, pairLoadCode, serPreCode, List.length_cons, List.length_nil]
    omega
  · simp only [resPCN, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem fin2PCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S}
    (hc : CodecSmall cc N) {FB dst room xMax lB : Nat} {Bt Yt Ot : Ty S}
    (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen (.prod Bt Yt) + cc.serLen Ot + 16)
      (fin2PCN cc FB dst room xMax lB Bt Yt Ot) := by
  have hpre : SmallP N (fin2PCN cc FB dst room xMax lB Bt Yt Ot).pre :=
    smallP_append.mpr ⟨hc.1 (.prod Bt Yt) 0 (by omega), sp_finGlue hFB (by omega)⟩
  have hsuf : SmallP N (fin2PCN cc FB dst room xMax lB Bt Yt Ot).suf :=
    smallP_append.mpr ⟨sp_finLoad hdst,
      smallP_append.mpr ⟨sp_serPre, hc.2 Ot _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [fin2PCN, List.length_append, cc.des_length, cc.ser_length, finGlue, splitCode,
      store3Code, finLoadCode, serPreCode, List.length_cons, List.length_nil]
    omega
  · simp only [fin2PCN, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem fsRatchet2StageRC_pcCaps {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (hrInLen : sLayPtPlainLen rIn ≤ 3500)
    (hw0 : 0 < w) (hN15 : 15 ≤ N) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hFB : fsFB ℓ n ≤ N) (hHB : fsHB ℓ n ≤ N) (hdst : fsDst ≤ N)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hLI : 5700 + compLen E EC R.init ≤ N)
    (hLP : 5700 + compLen E EC R.handlePre ≤ N)
    (hLC : 5700 + compLen E EC R.chDone ≤ N)
    (hLR : 5700 + compLen E EC R.resume ≤ N)
    (hLO : 5700 + compLen E EC R.handlePost ≤ N)
    (hLF : 5700 + compLen E EC R.finish ≤ N) :
    let rc := fsRatchet2StageRC rIn hrIn w hw0 n q E EC R
    PCCaps N 5700 rc.init ∧ PCCaps N 5700 rc.pre ∧ PCCaps N 5700 rc.cd ∧
      PCCaps N 5700 rc.res ∧ PCCaps N 5700 rc.post ∧ PCCaps N 5700 rc.fin := by
  intro rc
  have hsUnitLen : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len = 0 := by
    dsimp only [ofNSerI, flatNSer]; erw [flatSer_len_eq]; rfl
  have hsBoolLen : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])).len = 13 := by
    dsimp only [ofNSerI, flatNSer]; erw [flatSer_len_eq]; rfl
  have hsRLen0 : (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).len ≤ 1900 :=
    fsRatchetRTSer_len_le [] (by decide)
  have hsRLen1 : (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).len ≤ 1900 :=
    fsRatchetRTSer_len_le [true] (by decide)
  have hsPreLen : (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ 1950 := by
    dsimp only [fsRatchetPreBitTSer, tserUntaggedSum, tserPrefixed, ofNSerI]
    erw [flatNSer_len]
    simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.length_cons, List.length_nil]
    omega
  have hDesIn : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn ≤ 3600 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; omega
  have hDesQ : phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
      (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))) ≤ 3600 := by
    unfold phaseDesAssoc6Len; erw [sLayPtDesLen_eq]
    try unfold sumL6 fig8PubAdT fig8HdrT PtT lpubT lctT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega
  have hDesB : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ≤ 50 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hDesU : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ≤ 50 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hDesBU : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩ ≤ 100 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hcI : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn)
      (nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])) regX)
      (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len + 5)
      (nwTSerCode_length _ regX) (2 ^ 20) (2 ^ 16)) N :=
    ⟨fun _ o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN rIn hrIn o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by dsimp only [singlePhaseCodecCode, ofNSerI] at ho; omega))⟩
  have hcP : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
        (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))))
      (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
        (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))))
      (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ _)
      (nwTSerCode (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w) regX)
      (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len + 5)
      (nwTSerCode_length _ regX) (fsOtherTD ℓ n) (fsOtherTS ℓ q)) N :=
    ⟨fun _ o ho => sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _ o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_fsRatchetPreBitTSer (o + 5) (by dsimp only [singlePhaseCodecCode] at ho; omega))⟩
  have hcC : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
      (nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])) regX)
      (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len + 5)
      (nwTSerCode_length _ regX) (2 ^ 20) (2 ^ 16)) N :=
    ⟨fun _ o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by dsimp only [singlePhaseCodecCode, ofNSerI] at ho; omega))⟩
  have hcR : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
      (nwTSerCode (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []) regX)
      (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).len + 5)
      (nwTSerCode_length _ regX) (2 ^ 20) (fsOtherTS ℓ q)) N :=
    ⟨fun _ o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_fsRatchetRTSer [] (o + 5) (by dsimp only [singlePhaseCodecCode] at ho; omega))⟩
  have hcO : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
        (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))))
      (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
        (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))))
      (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ _)
      (nwTSerCode (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []) regX)
      (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).len + 5)
      (nwTSerCode_length _ regX) (fsOtherTD ℓ n) (fsOtherTS ℓ q)) N :=
    ⟨fun _ o ho => sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _ o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_fsRatchetRTSer [] (o + 5) (by dsimp only [singlePhaseCodecCode] at ho; omega))⟩
  have hcF : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit)
        ⟨trivial, trivial⟩)
      (nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])) regX)
      (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])).len + 5)
      (nwTSerCode_length _ regX) (2 ^ 20) (2 ^ 16)) N :=
    ⟨fun _ o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN (.prod .bool .unit) ⟨trivial, trivial⟩ o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [] (o + 5) (by dsimp only [singlePhaseCodecCode, ofNSerI] at ho; omega))⟩
  dsimp only [rc, fsRatchet2StageRC, nativeRC2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (initPCN_caps hN15 hcI hFB hHB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono
      (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (prePCN_caps hN15 hcP hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono
      (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (cdPCN_caps hN15 hcC hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono
      (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (resPCN_caps hN15 hcR hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono
      (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (handlePCN_caps hN15 hcO hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono
      (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (fin2PCN_caps hN15 hcF hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono
      (by dsimp only [singlePhaseCodecCode]; omega)

end PhaseCodecCaps

/-! ## §4. `RedOps`/`Red2Ops`, `RedQueriesIn`/`RedQueriesIn2`, `compNodes`, & `compLitW` across all 9 FS reductions -/

section FsReductionBounds

private theorem pureCodeCapB_cost_le_local {ℓ : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6)
    {p : AtomicPureOp} (hp : pureCodeCapB p = true) :
    (atomicPureOps ℓ Pt).cost p ≤ 74500 := by
  have hℓ' : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  cases p with
  | pbytesLit w v | bytesLit w v =>
      simp only [pureCodeCapB, decide_eq_true_eq, compLitK] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesCat m n | pbytesEq m n | bytesCat m n | bytesEq m n | bytesLtOp m n =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesCons _ w | pbytesTake w | pbytesDrop w
  | bytesCons _ w | bytesTake w | bytesDrop w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesToBytes w | bytesToPbytes w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesWiden w d | bytesWiden w d =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesTakeK w k | bytesTakeK w k =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesLen w | bytesLen w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      have hb : bits (w : ℕ) ≤ 8 := bits_le_of_lt_two_pow (by decide) (by omega)
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | spqrStateSplit | encodeSessionRecord =>
      simp [pureCodeCapB, compMFOpB] at hp
  | _ =>
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega

section CapMacroOps

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private abbrev fsCapPred : (atomicFsOps ℓ Pt C encT).Op → Prop :=
  fun o => fsCodeCapOpB o = true

private theorem fs_pkLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show pureCodeCapB (.pbytesLit 32 _) = true
  simp [pureCodeCapB, compLitK, vecU8, toU8, pk.bytes.toList_length]

private theorem fs_idKeyLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show pureCodeCapB (.pbytesLit 32 _) = true
  simp [pureCodeCapB, compLitK, vecU8, toU8, ik.publicKey.bytes.toList_length]

private theorem fs_optBytesEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fs_optPtEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base .pt)))
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (optPtEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩,
    ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩⟩⟩

private theorem fs_eqLpub_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT)
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqLpubExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fs_optBytesEq_cap _ _ trivial trivial⟩

private theorem fs_eqFig8PubAd_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ fig8PubAdT)
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, fs_optPtEq_cap _ _ trivial trivial,
    fs_eqLpub_cap _ _ trivial trivial⟩

private theorem fs_eqWireSaltCt_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqWireSaltCtExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

private theorem fs_chainGen_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFsOps ℓ Pt C encT) Γ BV256) (hck : ExprOps fsCapPred ck) :
    ExprOps fsCapPred (chainGenExpr ℓ Pt C encT ck) := by
  dsimp only [chainGenExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  refine ⟨hck, ⟨rfl, trivial, ?_, trivial⟩, ⟨rfl, trivial, ?_, trivial⟩⟩
  · show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK]
  · show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK]

private theorem fs_lHeader_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT) (ha : ExprOps fsCapPred aE) :
    ExprOps fsCapPred (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩
  repeat' first
    | exact fs_pkLit_cap _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_eqWireSignalHdr_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT)
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fs_optBytesEq_cap _ _ trivial trivial⟩

private theorem fs_aeadKEnc_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  repeat' first
    | exact fs_pkLit_cap _
    | exact fs_idKeyLit_cap _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_aeadKDec_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  have hlit8 : pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true := by
    simp [pureCodeCapB, compLitK]
  repeat' first
    | exact fs_idKeyLit_cap _
    | exact fs_eqWireSignalHdr_cap _ _ trivial (fs_lHeader_cap _ trivial)
    | exact hlit8
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_aeadREnc_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (fs_aeadKEnc_cap idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_aeadRDec_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (fs_aeadKDec_cap idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_signalEncodeSerOnly_cap :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
  dsimp only [signalEncodeSerOnlyExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact fs_idKeyLit_cap _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_sampleIdeal_cap {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      CompOps fsCapPred (sampU (Γ := Γ) b)) :
    CompOps fsCapPred (sampleIdealComp ℓ Pt C encT sampU) := by
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp,
    saltOfSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, CompOps, ExprOps]
  repeat' first
    | exact hU _
    | exact fs_lHeader_cap _ trivial
    | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2 fs_signalEncodeSerOnly_cap
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_hybOpMacro_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact fs_chainGen_cap _ trivial
  · exact fs_aeadREnc_cap idOf
  · exact fs_aeadRDec_cap idOf
  · trivial
  · exact fs_eqFig8PubAd_cap _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_eqWireSaltCt_cap _ _ trivial trivial
  · trivial

private theorem redOps_guardTwoStageRed_cap {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {P : O.Op → Prop}
    (cond : Prop) [Decidable cond]
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dCh : Expr O [] ch) (dOut : Expr O [] out)
    (hR : Red2Ops P R)
    (h1 : ExprOps P dAIn) (h2 : ExprOps P dR) (h3 : ExprOps P dCh) (h4 : ExprOps P dOut) :
    Red2Ops P (guardTwoStageRed cond R dAIn dR dCh dOut) := by
  unfold guardTwoStageRed
  split_ifs
  · exact hR
  · exact ⟨⟨(exprOps_renameM dAIn _).2 h1, trivial⟩,
      ⟨(exprOps_renameM dR _).2 h2, trivial⟩,
      (exprOps_renameM dCh _).2 h3,
      ⟨(exprOps_renameM dR _).2 h2, trivial⟩,
      ⟨(exprOps_renameM dR _).2 h2, trivial⟩,
      (exprOps_renameM dOut _).2 h4⟩

private theorem dynFs_mkPure_cap (p : AtomicPureOp)
    (hp : p = .idKeySerialize ∨ p = .bytesCat 33 33) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      ((pureOpLiftFs ℓ Pt C encT).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩

private theorem dynFs_unmk_cap {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (a : Expr (atomicFsOps ℓ Pt C encT) Γ (p.dom ℓ Pt))
    (h : ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      ((pureOpLiftFs ℓ Pt C encT).mkPure p a)) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) a :=
  h.2

private theorem dynFsPrgRedZero_capOps [DecidableEq Pt] (qR m : ℕ) :
    Red2Ops (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (dynFsPrgRedZero (Pt := Pt) ℓ C encT qR m) := by
  refine red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) dynFs_mkPure_cap dynFs_unmk_cap
    defaultIdKey defaultIdKey ?_
  rw [dynFsPrgRedZeroExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR m]
  dsimp only [fsCostedRedsInst]
  refine redOps_guardTwoStageRed_cap _ _ _ _ _ _ ?_ trivial trivial trivial trivial
  exact red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (fs_hybOpMacro_cap _)
    (fun s => by
      rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
      · exact nomatch ‹_›
      · dsimp only [prgZeroMacroBundle, multiMacroBundle, slotSwMacroBundle, lSaltMacroBundle]; exact fs_sampleIdeal_cap _ (fun _ => trivial)
      all_goals trivial)
    (fun g => nomatch g)

private theorem dynFsMultiRed_capOps [DecidableEq Pt] (qR : ℕ) (la : Bool) :
    Red2Ops (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (dynFsMultiRed (Pt := Pt) ℓ C encT qR la) := by
  refine red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) dynFs_mkPure_cap dynFs_unmk_cap
    defaultIdKey defaultIdKey ?_
  rw [dynFsMultiRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR la]
  dsimp only [fsCostedRedsInst]
  refine redOps_guardTwoStageRed_cap _ _ _ _ _ _ ?_ trivial trivial trivial trivial
  exact red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (fs_hybOpMacro_cap _)
    (fun s => by
      rcases s with ⟨⟩ | (_ | _ | (_ | _))
      · dsimp only [prgZeroMacroBundle, multiMacroBundle, slotSwMacroBundle, lSaltMacroBundle]; exact fs_sampleIdeal_cap _ (fun _ => trivial)
      all_goals trivial)
    (fun g => by cases g <;> trivial)

private theorem dynFsPrgRedAuth_capOps [DecidableEq Pt] (qR m : ℕ) :
    Red2Ops (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (dynFsPrgRedAuth (Pt := Pt) ℓ C encT qR m) := by
  refine red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) dynFs_mkPure_cap dynFs_unmk_cap
    defaultIdKey defaultIdKey ?_
  rw [dynFsPrgRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR m]
  dsimp only [fsCostedRedsInst]
  refine redOps_guardTwoStageRed_cap _ _ _ _ _ _ ?_ trivial trivial trivial trivial
  exact red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (fs_hybOpMacro_cap _)
    (fun s => by
      rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
      · exact nomatch ‹_›
      · dsimp only [prgZeroMacroBundle, multiMacroBundle, slotSwMacroBundle, lSaltMacroBundle]; exact fs_sampleIdeal_cap _ (fun _ => trivial)
      all_goals trivial)
    (fun g => nomatch g)

private theorem dynFsMultiRedAuth_capOps [DecidableEq Pt] (qR : ℕ) (la : Bool) :
    Red2Ops (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (dynFsMultiRedAuth (Pt := Pt) ℓ C encT qR la) := by
  refine red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) dynFs_mkPure_cap dynFs_unmk_cap
    defaultIdKey defaultIdKey ?_
  rw [dynFsMultiRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR la]
  dsimp only [fsCostedRedsInst]
  refine redOps_guardTwoStageRed_cap _ _ _ _ _ _ ?_ trivial trivial trivial trivial
  exact red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (fs_hybOpMacro_cap _)
    (fun s => by
      rcases s with ⟨⟩ | (_ | _ | (_ | _))
      · dsimp only [prgZeroMacroBundle, multiMacroBundle, slotSwMacroBundle, lSaltMacroBundle]; exact fs_sampleIdeal_cap _ (fun _ => trivial)
      all_goals trivial)
    (fun g => by cases g <;> trivial)

end CapMacroOps

/-! ### Lifted `fsOpW_K ≤ 160000` and `QueriesIn` transfers -/

private theorem queriesIn_reSampC_top {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {U : (reSampI I f).Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      QueriesIn (I := reSampI I f) U (reSampC f c)
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k => ⟨queriesIn_reSampC_top f hU c, queriesIn_reSampC_top f hU k⟩
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      ⟨queriesIn_reSampC_top f hU c, queriesIn_reSampC_top f hU d⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_reSampC_top f hU b

private theorem fsTbl_tblPostOps {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {P : (atomicFsOps ℓ Pt C encT).Op → Prop} :
    TblPostOps P (fsTbl ℓ Pt pe C encT) := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

private theorem liftFs_opWK_and_queries {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {J : Iface (atomicSig ℓ Pt) T} (f : SampFn J)
    (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (rest : RestQ (atomicSig ℓ Pt) T')
    (U : (Iface.addRest (withOpQ (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) rest).Tag → Bool)
    (hU_orig : ∀ g, U (.inl (.inr (.inr g))) = true)
    (hU_op : ∀ o, fsCodeCapOpB o = true →
      ∀ (h : (fsTbl ℓ Pt pe C encT o).isSome = true), U (.inl (.inl ⟨o, h⟩)) = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t)
    (hc : CompOps (fun o => fsCodeCapOpB o = true) c) :
    let cL := Comp.inlR _ rest
      (liftC (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) (reSampC f c))
    CompOps (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) cL ∧
    QueriesIn (I := Iface.addRest (withOpQ (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) rest)
      (fun g => U g = true) cL := by
  intro cL
  have hReOps : CompOps (fun o => fsCodeCapOpB o = true) (reSampC f c) :=
    (compOps_reSampC f _ c).2 hc
  refine ⟨?_, ?_⟩
  · refine (compOps_inlR _ _ _).2 (compOps_liftC (fsTbl_tblPostOps _) _ ?_)
    refine CompOps.mono (fun o ho => ?_) _ hReOps
    rcases o with p | (⟨⟩ | symOp)
    · refine Or.inr ?_
      have hp := pureCodeCapB_cost_le_local (Pt := Pt) hℓ ho
      change 6922 + 2 * (atomicPureOps ℓ Pt).cost p ≤ 160000
      omega
    · exact Or.inl rfl
    · cases symOp <;> exact Or.inl rfl
  · refine (queriesIn_inlR _ _ _).2
      (queriesIn_liftC (fun _ h => nomatch h) _ ?_ (queriesIn_reSampC_top f hU_orig c))
    exact CompOps.mono (fun o ho h => hU_op o ho h) _ hReOps

private theorem liftAdv2_opWK_and_queries {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hℓ : ℓ < 10 ^ 6)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn J) {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) J G Cd rIn .unit .bool .unit .unit .bool)
    (hOps : Red2Ops (fun o => fsCodeCapOpB o = true) R) :
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT W (reSampI J f)) G Cd rIn .unit .bool .unit .unit .bool :=
      fsLiftRest2 ℓ Pt C encT W (reSampI J f) (reSampR2 f R)
    Red2Ops (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) RL ∧
    RedQueriesIn2 (I := fsPadIface ℓ Pt C encT W (reSampI J f))
      (fun g => fsPadSmallTag g = true) RL := by
  intro RL
  have h1 := fun {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t) hc =>
    liftFs_opWK_and_queries hℓ f (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (TEmbed.primL (sessPrimSpec ℓ Pt) W) (padRestL ℓ Pt W fsCov) fsPadSmallTag
      (fun _ => rfl)
      (fun o ho h => by
        rcases o with p | (⟨⟩ | symOp)
        · exact nomatch h
        · rfl
        · cases symOp with | hmacSha256Op _ => exact ho | _ => rfl)
      c hc
  rcases R with ⟨_, _, cI, cP, cC, cR, cO, cF⟩
  obtain ⟨oI, qI⟩ := h1 cI hOps.1
  obtain ⟨oP, qP⟩ := h1 cP hOps.2.1
  obtain ⟨oC, qC⟩ := h1 cC hOps.2.2.1
  obtain ⟨oR, qR⟩ := h1 cR hOps.2.2.2.1
  obtain ⟨oO, qO⟩ := h1 cO hOps.2.2.2.2.1
  obtain ⟨oF, qF⟩ := h1 cF hOps.2.2.2.2.2
  exact ⟨⟨oI, oP, oC, oR, oO, oF⟩, ⟨qI, qP, qC, qR, qO, qF⟩⟩

private theorem liftCoin2_opWK_and_queries {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hℓ : ℓ < 10 ^ 6) (hw0 : 0 < w)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) G Cd
      rIn .unit .bool .unit .unit .bool)
    (hOps : Red2Ops (fun o => fsCodeCapOpB o = true) R) :
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT)
      (fsCoinPadIfaceR ℓ Pt C encT w hw0) G Cd rIn .unit .bool .unit .unit .bool :=
      fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R)
    Red2Ops (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) RL ∧
    RedQueriesIn2 (I := fsCoinPadIfaceR ℓ Pt C encT w hw0)
      (fun g => fsSmallCoinTag g = true) RL := by
  intro RL
  have h1 := fun {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) hc =>
    liftFs_opWK_and_queries hℓ (fsSampFn ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
      (primEmbR (sessPrimSpec ℓ Pt)) (padRestC ℓ Pt fsCov) (fsSmallCoinTag (hw0 := hw0))
      (fun _ => rfl)
      (fun o ho h => by
        rcases o with p | (⟨⟩ | symOp)
        · exact nomatch h
        · rfl
        · cases symOp with | hmacSha256Op _ => exact ho | _ => rfl)
      c hc
  rcases R with ⟨_, _, cI, cP, cC, cR, cO, cF⟩
  obtain ⟨oI, qI⟩ := h1 cI hOps.1
  obtain ⟨oP, qP⟩ := h1 cP hOps.2.1
  obtain ⟨oC, qC⟩ := h1 cC hOps.2.2.1
  obtain ⟨oR, qR⟩ := h1 cR hOps.2.2.2.1
  obtain ⟨oO, qO⟩ := h1 cO hOps.2.2.2.2.1
  obtain ⟨oF, qF⟩ := h1 cF hOps.2.2.2.2.2
  exact ⟨⟨oI, oP, oC, oR, oO, oF⟩, ⟨qI, qP, qC, qR, qO, qF⟩⟩

/-! ### `compNodes` and `compLitW` across `reSampR2` + `fsLiftRest2` / `fsLiftCoin2R` -/

private theorem compLitW_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (rest : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compLitW (Comp.inlR I rest c) = compLitW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      dsimp only [Comp.inlR, compLitW]; rw [compLitW_inlR_eq rest c, compLitW_inlR_eq rest k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [Comp.inlR, compLitW]; rw [compLitW_inlR_eq rest c, compLitW_inlR_eq rest d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [Comp.inlR, compLitW]; rw [compLitW_inlR_eq rest b]

private theorem fsTbl_post_litW_zero {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTbl ℓ Pt pe C encT o).isSome = true),
      exprLitW (((fsTbl ℓ Pt pe C encT o).get h).post) = 0 :=
  opQTbl_sum_post_litW_zero _ _ (fun _ h => nomatch h)
    (opQTbl_sum_post_litW_zero _ _ (fun o _ => by cases o; rfl) (fun o _ => by cases o <;> rfl))

private theorem fsTbl_post_nodes_le4 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTbl ℓ Pt pe C encT o).isSome = true),
      exprNodes (((fsTbl ℓ Pt pe C encT o).get h).post) ≤ 4 :=
  opQTbl_sum_post_nodes_le4 _ _ (fun _ h => nomatch h)
    (opQTbl_sum_post_nodes_le4 _ _
      (fun o _ => by cases o; dsimp only [ptEncTbl, Option.get, exprNodes]; omega)
      (fun _ _ => by dsimp only [symTbl, Option.get, exprNodes]; omega))

private theorem one_le_exprNodes_fs {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ exprNodes e := by
  cases e <;> simp only [exprNodes] <;> omega

private theorem exprNodes_mkPureFs {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (p.dom ℓ Pt)) :
    exprNodes ((pureOpLiftFs ℓ Pt C encT).mkPure p e) = 1 + exprNodes e := rfl

private theorem exprLitW_mkPureFs {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (p.dom ℓ Pt)) :
    exprLitW ((pureOpLiftFs ℓ Pt C encT).mkPure p e) = exprLitW e := rfl

private theorem exprLitW_elimDynExpr_fs_eq {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      exprLitW (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e) =
        exprLitW (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op (Sum.inl _) a => by
      simp only [elimDynExpr, instDynExpr, exprLitW, exprLitW_elimDynExpr_fs_eq idA idB a]
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      dsimp only [dynExtOps] at a
      have iha := exprLitW_elimDynExpr_fs_eq idA idB a
      cases isB <;> {
        dsimp only [elimDynExpr, instDynExpr]
        generalize elimDynExpr (pureOpLiftFs ℓ Pt C encT) a = ea,
          instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a = ia at iha ⊢
        rw [exprLitW_mkPureFs, exprLitW_mkPureFs (.pbytesLit 32 _)]
        simp only [Bool.false_eq_true, ↓reduceIte, exprLitW]; omega }
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      dsimp only [dynExtOps] at a
      have iha := exprLitW_elimDynExpr_fs_eq idA idB a
      cases odd <;> {
        dsimp only [elimDynExpr, instDynExpr]
        generalize elimDynExpr (pureOpLiftFs ℓ Pt C encT) a = ea,
          instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a = ia at iha ⊢
        rw [exprLitW_mkPureFs (.bytesLit 66 _)]
        simp only [Bool.false_eq_true, ↓reduceIte, pureOpLiftFs, exprLitW]; omega }
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      simp only [elimDynExpr, instDynExpr, exprLitW, exprLitW_elimDynExpr_fs_eq idA idB a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      simp only [elimDynExpr, instDynExpr, exprLitW, exprLitW_elimDynExpr_fs_eq idA idB a,
        exprLitW_elimDynExpr_fs_eq idA idB b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      simp only [elimDynExpr, instDynExpr, exprLitW, exprLitW_elimDynExpr_fs_eq idA idB a,
        exprLitW_elimDynExpr_fs_eq idA idB b, exprLitW_elimDynExpr_fs_eq idA idB c]

private theorem compLitW_elimDynComp_fs_eq {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t),
      compLitW (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) =
        compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLitW_elimDynExpr_fs_eq idA idB e
  | _, _, .bind c k => by
      simp only [elimDynComp, instDynComp, compLitW, compLitW_elimDynComp_fs_eq idA idB c,
        compLitW_elimDynComp_fs_eq idA idB k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_fs_eq idA idB b,
        compLitW_elimDynComp_fs_eq idA idB c, compLitW_elimDynComp_fs_eq idA idB d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_fs_eq idA idB e,
        compLitW_elimDynComp_fs_eq idA idB b]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_fs_eq idA idB l,
        compLitW_elimDynComp_fs_eq idA idB p, exprLitW_elimDynExpr_fs_eq idA idB mk]
  | _, _, .foldM _ l z f => by
      simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_fs_eq idA idB l,
        exprLitW_elimDynExpr_fs_eq idA idB z, compLitW_elimDynComp_fs_eq idA idB f]

private theorem compNodes_liftE_elimDynExpr_fs_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto}
    {encT : Pt → PublicKey} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      compNodes
        (liftE I Emb (fsTbl ℓ Pt pe C encT) (noStbl I)
          (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e)) ≤
        16 * exprNodes (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [elimDynExpr, instDynExpr, liftE, compNodes, exprNodes]
  | _, _, .op (Sum.inl o) a => by
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a
      have hexa := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a
      change _ ≤ 16 * (1 + exprNodes (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a))
      dsimp only [elimDynExpr]
      refine (compNodes_liftE_op_le I Emb (fsTbl ℓ Pt pe C encT) (noStbl I)
        (fsTbl_post_nodes_le4 pe) o _).trans ?_
      exact Nat.max_le.mpr
        ⟨(Nat.add_le_add_left hexa 2).trans (by omega),
         (Nat.add_le_add_right iha 9).trans (by omega)⟩
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      dsimp only [dynExtOps] at a
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a
      have hexa := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a
      cases isB <;> {
        dsimp only [elimDynExpr, instDynExpr]
        generalize elimDynExpr (pureOpLiftFs ℓ Pt C encT) a = ea,
          instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a = ia at iha hexa ⊢
        rw [exprNodes_mkPureFs, exprNodes_mkPureFs (.pbytesLit 32 _)]
        simp only [Bool.false_eq_true, ↓reduceIte, liftE]
        refine (compNodes_guardQ_le_local _ _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
        · dsimp only [exprNodes]; omega
        · simp only [compNodes, guardQ, qFree, ↓reduceIte, exprNodes]; omega }
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      dsimp only [dynExtOps] at a
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a
      have hexa := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a
      have h1ia := one_le_exprNodes_fs (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a)
      cases odd <;> {
        dsimp only [elimDynExpr, instDynExpr]
        generalize elimDynExpr (pureOpLiftFs ℓ Pt C encT) a = ea,
          instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a = ia at iha hexa h1ia ⊢
        rw [exprNodes_mkPureFs (.bytesLit 66 _)]
        simp only [Bool.false_eq_true, ↓reduceIte, pureOpLiftFs, liftE]
        refine (compNodes_guardQ_le_local _ _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
        · dsimp only [exprNodes]; omega
        · dsimp only [compNodes]
          generalize compNodes (liftE I Emb (fsTbl ℓ Pt pe C encT) (noStbl I) ea) = clea at iha ⊢
          simp only [guardQ, qFree, fsTbl, OpQTbl.none', OpQTbl.sum, Option.map,
            Option.isSome, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Bool.not_false,
            Bool.and_self, compNodes, exprNodes]
          omega }
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a
      have hexa := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a
      dsimp only [elimDynExpr, instDynExpr, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_
      simp [compNodes, exprNodes]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => by
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a
      have ihb := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB b
      have hexa := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a
      have hexb := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB b
      dsimp only [elimDynExpr, instDynExpr, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_
      simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a
      have ihb := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB b
      have ihc := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB c
      have hexa := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a
      have hexb := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB b
      have hexc := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB c
      dsimp only [elimDynExpr, instDynExpr, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_
      simp [Comp.wk1, Comp.wk2, compNodes_renameM, compNodes, exprNodes]; omega

private theorem compNodes_liftC_elimDynComp_fs_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto}
    {encT : Pt → PublicKey} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t),
      compNodes
        (liftC I Emb (fsTbl ℓ Pt pe C encT) (noStbl I)
          (elimDynComp (pureOpLiftFs ℓ Pt C encT) c)) ≤
        32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)
  | _, _, .ret e => by
      have he := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB e
      simp only [elimDynComp, instDynComp, liftC, compNodes]; omega
  | _, _, .bind c k => by
      have ihc := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB c
      have ihk := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB k
      simp only [elimDynComp, instDynComp, liftC, compNodes]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB b
      have hexb := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB b
      have ihc := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB c
      have ihd := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB d
      dsimp only [elimDynComp, instDynComp]; unfold liftC
      split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .sample s e => by
      have he := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB e
      have hexe := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB e
      let e' := elimDynExpr (pureOpLiftFs ℓ Pt C encT) e
      let tbl := fsTbl ℓ Pt pe C encT
      change compNodes (liftC I Emb tbl (noStbl I) (.sample s e')) ≤
        32 * (1 + exprNodes (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e))
      simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
      by_cases hq : qFree tbl e' = true
      · simp only [hq, ↓reduceIte, compNodes]; dsimp only [withOpQ, Sum.elim, e']; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        change 1 + compNodes (liftE I Emb tbl (noStbl I) e') + (1 + 1) ≤ _
        dsimp only [tbl, e']; omega
  | _, _, .query g e => by
      have he := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB e
      have hexe := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB e
      let e' := elimDynExpr (pureOpLiftFs ℓ Pt C encT) e
      let tbl := fsTbl ℓ Pt pe C encT
      change compNodes (liftC I Emb tbl (noStbl I) (.query g e')) ≤
        32 * (1 + exprNodes (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e))
      simp only [liftC]
      by_cases hq : qFree tbl e' = true
      · simp only [hq, ↓reduceIte, compNodes]; dsimp only [withOpQ, Sum.elim, e']; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        change 1 + compNodes (liftE I Emb tbl (noStbl I) e') + (1 + 1) ≤ _
        dsimp only [tbl, e']; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB e
      have hexe := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB e
      have ihb := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB b
      dsimp only [elimDynComp, instDynComp]; unfold liftC
      split_ifs <;> simp [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB l
      have hexl := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB l
      have hmk := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB mk
      have hexmk := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB mk
      have ihp := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB p
      dsimp only [elimDynComp, instDynComp]; unfold liftC
      split_ifs <;> simp [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .foldM _ l z fn => by
      have hl := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB l
      have hexl := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB l
      have hz := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB z
      have hexz := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB z
      have ihf := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB fn
      dsimp only [elimDynComp, instDynComp]; unfold liftC
      split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega

private theorem size_le_fig8SrcNodes_of_2stage {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out}
    (hs : R.size ≤ fig8SrcNodes) :
    compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
      compNodes R.resume + compNodes R.handlePost + compNodes R.finish ≤ fig8SrcNodes ∧
    compLitW R.init + compLitW R.handlePre + compLitW R.chDone +
      compLitW R.resume + compLitW R.handlePost + compLitW R.finish ≤ 4 * fig8SrcNodes := by
  simp only [TwoStageCostedReduction.size] at hs
  have := compNodes_le_size R.init; have := compNodes_le_size R.handlePre
  have := compNodes_le_size R.chDone; have := compNodes_le_size R.resume
  have := compNodes_le_size R.handlePost; have := compNodes_le_size R.finish
  have := compLitW_le_four_size R.init; have := compLitW_le_four_size R.handlePre
  have := compLitW_le_four_size R.chDone; have := compLitW_le_four_size R.resume
  have := compLitW_le_four_size R.handlePost; have := compLitW_le_four_size R.finish
  exact ⟨by omega, by omega⟩

private theorem compNodes_liftE_reSampI_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {J : Iface S T} (f : SampFn J)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compNodes (liftE (reSampI J f) Emb tbl (noStbl (reSampI J f)) e) =
        compNodes (liftE J Emb tbl (noStbl J) e)
  | _, _, .op o a => by
      have iha := compNodes_liftE_reSampI_eq f Emb tbl a
      simp only [liftE]
      by_cases h : (tbl o).isSome = true
      · simp only [h, ↓reduceDIte, compNodes, iha]; rfl
      · simp only [h, Bool.false_eq_true, ↓reduceDIte, guardQ]
        split_ifs <;> simp only [compNodes, iha]
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have iha := compNodes_liftE_reSampI_eq f Emb tbl a
      simp only [liftE, guardQ]; split_ifs <;> simp only [compNodes, iha]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have iha := compNodes_liftE_reSampI_eq f Emb tbl a
      have ihb := compNodes_liftE_reSampI_eq f Emb tbl b
      simp only [liftE, guardQ]
      split_ifs <;> simp only [compNodes, Comp.wk1, compNodes_renameM, iha, ihb]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := compNodes_liftE_reSampI_eq f Emb tbl a
      have ihb := compNodes_liftE_reSampI_eq f Emb tbl b
      have ihc := compNodes_liftE_reSampI_eq f Emb tbl c
      simp only [liftE, guardQ]
      split_ifs <;> simp only [compNodes, Comp.wk1, Comp.wk2, compNodes_renameM, iha, ihb, ihc]

private theorem compNodes_liftC_reSampI_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {J : Iface S T} (f : SampFn J)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t),
      compNodes (liftC (reSampI J f) Emb tbl (noStbl (reSampI J f)) (reSampC f c)) =
        compNodes (liftC J Emb tbl (noStbl J) c)
  | _, _, .ret e => compNodes_liftE_reSampI_eq f Emb tbl e
  | _, _, .bind c k => by
      dsimp only [reSampC, liftC, compNodes]
      rw [compNodes_liftC_reSampI_eq f Emb tbl c, compNodes_liftC_reSampI_eq f Emb tbl k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := compNodes_liftE_reSampI_eq f Emb tbl b
      have ih1 := compNodes_liftC_reSampI_eq f Emb tbl c
      have ih2 := compNodes_liftC_reSampI_eq f Emb tbl d
      dsimp only [reSampC, liftC]
      split_ifs <;> simp only [Comp.wk1, compNodes_renameM, compNodes, hb, ih1, ih2]
  | _, _, .sample s e => by
      have he : compNodes (liftE (reSampI J f) Emb tbl (noStbl (reSampI J f))
          (e : Expr O _ ((reSampI J f).smp.sDom s))) =
        compNodes (liftE J Emb tbl (noStbl J) e) := compNodes_liftE_reSampI_eq f Emb tbl e
      have hq_eq : @qFree S O _ _ tbl _ ((reSampI J f).smp.sDom s) e = qFree tbl e := rfl
      simp only [reSampC, liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq_eq]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, compNodes]; rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]
        exact congrArg (fun k => 1 + k + (1 + 1)) he
  | _, _, .query g e => by
      have he : compNodes (liftE (reSampI J f) Emb tbl (noStbl (reSampI J f))
          (e : Expr O _ ((reSampI J f).dom g))) =
        compNodes (liftE J Emb tbl (noStbl J) e) := compNodes_liftE_reSampI_eq f Emb tbl e
      have hq_eq : @qFree S O _ _ tbl _ ((reSampI J f).dom g) e = qFree tbl e := rfl
      dsimp only [reSampC, liftC]; rw [hq_eq]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, compNodes]; rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]
        exact congrArg (fun k => 1 + k + (1 + 1)) he
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := compNodes_liftE_reSampI_eq f Emb tbl e
      have ih := compNodes_liftC_reSampI_eq f Emb tbl b
      dsimp only [reSampC, liftC]
      split_ifs <;> simp only [compNodes_renameM, compNodes, he, ih]
  | _, _, .consumeFirstM _ l p mk => by
      have hl := compNodes_liftE_reSampI_eq f Emb tbl l
      have ih := compNodes_liftC_reSampI_eq f Emb tbl p
      have hmk := compNodes_liftE_reSampI_eq f Emb tbl mk
      dsimp only [reSampC, liftC]
      split_ifs <;> simp only [compNodes_renameM, compNodes, hl, ih, hmk]
  | _, _, .foldM _ l z fn => by
      have hl := compNodes_liftE_reSampI_eq f Emb tbl l
      have hz := compNodes_liftE_reSampI_eq f Emb tbl z
      have ih := compNodes_liftC_reSampI_eq f Emb tbl fn
      dsimp only [reSampC, liftC]
      split_ifs <;> simp only [Comp.wk1, compNodes_renameM, compNodes, hl, hz, ih]

private theorem elimDynRed2_fs_lifted_sums {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {J : Iface (atomicSig ℓ Pt) T} (f : SampFn J)
    (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (rest : RestQ (atomicSig ℓ Pt) T')
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}
    {R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd
      rIn .unit .bool .unit .unit .bool}
    (hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤
      fig8SrcNodes) :
    let RL := liftRestRed2 (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) rest
      (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    compNodes RL.init + compNodes RL.handlePre + compNodes RL.chDone +
      compNodes RL.resume + compNodes RL.handlePost + compNodes RL.finish ≤ 562037024 ∧
    compLitW RL.init + compLitW RL.handlePre + compLitW RL.chDone +
      compLitW RL.resume + compLitW RL.handlePost + compLitW RL.finish ≤ 210763776 := by
  intro RL
  obtain ⟨hn, hl⟩ := size_le_fig8SrcNodes_of_2stage hs
  dsimp only [instDynRed2] at hn hl
  have hSrc : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hReN : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t),
      compNodes (liftC (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) (reSampC f c)) =
      compNodes (liftC J Emb (fsTbl ℓ Pt pe C encT) (noStbl J) c) :=
    fun c => compNodes_liftC_reSampI_eq f Emb (fsTbl ℓ Pt pe C encT) c
  have cI := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.init
  have cP := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.handlePre
  have cC := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.chDone
  have cR := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.resume
  have cO := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.handlePost
  have cF := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.finish
  have hNI : compNodes RL.init ≤ 19 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]
    rw [compNodes_liftC_renameM]; omega
  have hNP : compNodes RL.handlePre ≤ 42 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePre) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v4]
    rw [compNodes_liftC_renameM]; omega
  have hNC : compNodes RL.chDone ≤ 12 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.chDone) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2]
    rw [compNodes_liftC_renameM]; omega
  have hNR : compNodes RL.resume ≤ 25 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.resume) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v3, Expr.v4]
    rw [compNodes_liftC_renameM]; omega
  have hNO : compNodes RL.handlePost ≤ 22 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePost) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]
    rw [compNodes_liftC_renameM]; omega
  have hNF : compNodes RL.finish ≤ 15 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v3]
    rw [compNodes_liftC_renameM]; omega
  have hLit : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t),
      compLitW (Comp.inlR _ rest (liftC (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) (reSampC f c))) ≤
        3 * compLitW c := fun c => by
    rw [compLitW_inlR_eq]
    exact (compLitW_liftC_le _ _ _ _ (fsTbl_post_litW_zero pe) _).trans (by rw [compLitW_reSampC])
  have hLI : compLitW RL.init ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).init).trans (by
      dsimp only [elimDynRed2]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLP : compLitW RL.handlePre ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePre) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePre).trans (by
      dsimp only [elimDynRed2]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v2, Expr.v4, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLC : compLitW RL.chDone ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.chDone) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).chDone).trans (by
      dsimp only [elimDynRed2]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v2, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLR : compLitW RL.resume ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.resume) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).resume).trans (by
      dsimp only [elimDynRed2]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v3, Expr.v4, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLO : compLitW RL.handlePost ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePost) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePost).trans (by
      dsimp only [elimDynRed2]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v2, Expr.v3, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLF : compLitW RL.finish ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).finish).trans (by
      dsimp only [elimDynRed2]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v3, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  exact ⟨by omega, by omega⟩

private theorem size_le_fig8SrcNodes_of_1stage {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hs : R.size ≤ fig8SrcNodes) :
    compNodes R.init + compNodes R.handle + compNodes R.finish ≤ fig8SrcNodes ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 4 * fig8SrcNodes := by
  simp only [CostedReduction.size] at hs
  have := compNodes_le_size R.init; have := compNodes_le_size R.handle
  have := compNodes_le_size R.finish
  have := compLitW_le_four_size R.init; have := compLitW_le_four_size R.handle
  have := compLitW_le_four_size R.finish
  exact ⟨by omega, by omega⟩

private theorem compNodes_reSampC_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes (reSampC f c) = compNodes c := by
  induction c <;> simp only [reSampC, compNodes, *] <;> rfl

private theorem elimDynRed_fs_lifted_sums {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn J)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd .unit .unit .bool .bool}
    (hs : (instDynRed (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤
      fig8SrcNodes) :
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
    compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := by
  intro RL
  obtain ⟨hn, hl⟩ := size_le_fig8SrcNodes_of_1stage hs
  dsimp only [instDynRed] at hn hl
  have hSrc : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) W
  have hReN : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t),
      compNodes (liftC (reSampI J f) Emb (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) (reSampC f c)) =
      compNodes (liftC J Emb (fsTbl ℓ Pt pe C encT) (noStbl J) c) :=
    fun c => compNodes_liftC_reSampI_eq f Emb (fsTblAdv ℓ Pt C encT W) c
  have cI := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.init
  have cH := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.handle
  have cF := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.finish
  have hNI : compNodes RL.init ≤ 19 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init) := by
    dsimp only [RL, fsLiftRest1, liftRestRed, inlRed, liftRed, reSampR, elimDynRed]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]
    rw [compNodes_liftC_renameM]; omega
  have hNH : compNodes RL.handle ≤ 22 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handle) := by
    dsimp only [RL, fsLiftRest1, liftRestRed, inlRed, liftRed, reSampR, elimDynRed]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]
    rw [compNodes_liftC_renameM]; omega
  have hNF : compNodes RL.finish ≤ 12 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish) := by
    dsimp only [RL, fsLiftRest1, liftRestRed, inlRed, liftRed, reSampR, elimDynRed]
    rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2]
    rw [compNodes_liftC_renameM]; omega
  have hLit : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t),
      compLitW (Comp.inlR _ (padRestL ℓ Pt W fsCov)
        (liftC (reSampI J f) Emb (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) (reSampC f c))) ≤
        3 * compLitW c := fun c => by
    rw [compLitW_inlR_eq]
    exact (compLitW_liftC_le _ _ _ _ (fsTbl_post_litW_zero pe) _).trans (by rw [compLitW_reSampC])
  have hLI : compLitW RL.init ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init) :=
    (hLit (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext).init).trans (by
      dsimp only [elimDynRed]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLH : compLitW RL.handle ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handle) :=
    (hLit (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext).handle).trans (by
      dsimp only [elimDynRed]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v2, Expr.v3, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLF : compLitW RL.finish ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish) :=
    (hLit (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext).finish).trans (by
      dsimp only [elimDynRed]
      simp only [compLitW, exprLitW, Expr.v0, Expr.v2, compLitW_renameM,
        compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  exact ⟨by omega, by omega⟩

private theorem fs_adapt_bits_le {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    bits (ratchetFsAdapterBudget (fsQ q) 0) ≤ 192 := by
  have hTlt : 2 * sessionRAMTimeMax ℓ qep q n < 2 ^ w := lt_two_pow_of_ramWidthOK hW
  have hrcb_mono : ratchetCostBudgetN (fsQ q) 0 ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetN_mono (Nat.min_le_right _ _) (Nat.zero_le _)
  have hrcb_time : ratchetCostBudget (fsQ q) 0 ≤ sessionRAMTimeMax ℓ qep q n := by
    have h1 : ratchetCostBudget (fsQ q) 0 = ratchetCostBudgetN (fsQ q) 0 := rfl
    have hK : ramTimeK = 65536 := rfl
    rw [h1]; simp only [sessionRAMTimeMax, ramTime, hK]; omega
  have hAdaptLe : ratchetFsAdapterBudget (fsQ q) 0 ≤ ratchetCostBudget (fsQ q) 0 := by
    unfold ratchetFsAdapterBudget ratchetCostBudget
    have hbits0 : bits 0 = 1 := rfl
    have hmfj : maxForwardJumps = 25000 := rfl
    rw [hbits0, hmfj]
    have hsq : fsQ q + 1 ≤ (fsQ q + 1) ^ 2 := by nlinarith
    nlinarith
  exact (bits_le_of_lt_two_pow (pos_of_ramWordWindow hWin) (by omega)).trans hWin.2

private theorem dynFsPubRed_lifted_sums {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let f := fsSampFn ℓ Pt w hw0
    let RL := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (reSampR f (dynFsPubRed (Pt := Pt) ℓ C encT))
    compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := by
  intro f RL
  have hAdaptBits := fs_adapt_bits_le hWin hW (ℓ := ℓ) (qep := qep) (q := q) (n := n)
  have hB := fsPubRedAtomic_bounds (Pt := Pt) C ℓ encT hℓ (fsQ q) 0
  let Rbase :=
    if ℓ < 10 ^ 6 then fsPubRedAtomic (Pt := Pt) C ℓ encT
    else ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩
  have hs0 : Rbase.size ≤ fig8SrcNodes := by
    dsimp only [Rbase]; simp only [hℓ, ↓reduceIte]
    have hs1 := hB.2.1
    dsimp only [reductionSizeBudget, fig8SrcNodes] at hs1 ⊢
    omega
  obtain ⟨hn0, hl0⟩ := size_le_fig8SrcNodes_of_1stage hs0
  have hSrc : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hN : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) Γ t),
      compNodes (Comp.inlR _ (padRestL ℓ Pt (FsPubG Pt ℓ) fsCov)
        (liftC (fsaeadPubTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIfaceR ℓ Pt w hw0)) (reSampC f c))) ≤
        32 * compNodes c := fun c => by
    rw [compNodes_inlR]
    refine (compNodes_liftC_le _ _ _ _ (fsTbl_post_nodes_le4 _) _).trans ?_
    rw [compNodes_reSampC_local]
  have hL : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) Γ t),
      compLitW (Comp.inlR _ (padRestL ℓ Pt (FsPubG Pt ℓ) fsCov)
        (liftC (fsaeadPubTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIfaceR ℓ Pt w hw0)) (reSampC f c))) ≤
        3 * compLitW c := fun c => by
    rw [compLitW_inlR_eq]
    refine (compLitW_liftC_le _ _ _ _ (fsTbl_post_litW_zero _) _).trans ?_
    rw [compLitW_reSampC]
  have hNI : compNodes RL.init ≤ 32 * (5 + compNodes Rbase.init) :=
    (hN (dynFsPubRed (Pt := Pt) ℓ C encT).init).trans (by
      dsimp only [dynFsPubRed, prependIdsRed, Rbase]
      simp only [compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega)
  have hNH : compNodes RL.handle ≤ 32 * compNodes Rbase.handle :=
    hN (dynFsPubRed (Pt := Pt) ℓ C encT).handle
  have hNF : compNodes RL.finish ≤ 32 * compNodes Rbase.finish :=
    hN (dynFsPubRed (Pt := Pt) ℓ C encT).finish
  have hLI : compLitW RL.init ≤ 3 * compLitW Rbase.init :=
    (hL (dynFsPubRed (Pt := Pt) ℓ C encT).init).trans (by
      dsimp only [dynFsPubRed, prependIdsRed, Rbase]
      simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega)
  have hLH : compLitW RL.handle ≤ 3 * compLitW Rbase.handle :=
    hL (dynFsPubRed (Pt := Pt) ℓ C encT).handle
  have hLF : compLitW RL.finish ≤ 3 * compLitW Rbase.finish :=
    hL (dynFsPubRed (Pt := Pt) ℓ C encT).finish
  exact ⟨by omega, by omega⟩

end FsReductionBounds

/-! ## §5. Master 1-stage / 2-stage static-cap closers, `dynFsCompiledReds_static`, & Regime A/B -/

section MasterClosers

private theorem if_true_eq {α : Type} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private theorem if_false_eq {α : Type} {p : Prop} [Decidable p] (hnp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  simp [hnp]

private theorem exprOpW_le_nodes_of_ops {S : Sig} {O : Ops S} {opW : O.Op → ℕ} {Wop : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => opW o ≤ Wop) e → exprOpW opW e ≤ Wop * exprNodes e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => by simp [exprOpW]
  | _, _, .op o a, h => by
      have ho := h.1
      have iha := exprOpW_le_nodes_of_ops a h.2
      simp only [exprOpW, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .mulK _ a, ha | _, _, .divK _ a, ha | _, _, .modK _ a, ha | _, _, .not a, ha
  | _, _, .fst a, ha | _, _, .snd a, ha | _, _, .inl a, ha | _, _, .inr a, ha | _, _, .some a, ha
  | _, _, .len a, ha | _, _, .tconst a, ha => by
      have iha := exprOpW_le_nodes_of_ops a ha
      simp only [exprOpW, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h
  | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h => by
      have iha := exprOpW_le_nodes_of_ops a h.1
      have ihb := exprOpW_le_nodes_of_ops b h.2
      simp only [exprOpW, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h
  | _, _, .caseSum a b c, h | _, _, .foldrB _ a b c, h
  | _, _, .tset a b c, h => by
      have iha := exprOpW_le_nodes_of_ops a h.1
      have ihb := exprOpW_le_nodes_of_ops b h.2.1
      have ihc := exprOpW_le_nodes_of_ops c h.2.2
      simp only [exprOpW, exprNodes, Nat.mul_add, Nat.mul_one]; omega

private theorem compOpW_le_nodes_of_ops {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {opW : O.Op → ℕ} {Wop : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      CompOps (fun o => opW o ≤ Wop) cm → compOpW opW cm ≤ Wop * compNodes cm
  | _, _, .ret e, he | _, _, .sample _ e, he | _, _, .query _ e, he => by
      have ihe := exprOpW_le_nodes_of_ops e he
      simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .bind c k, h => by
      have ihc := compOpW_le_nodes_of_ops c h.1
      have ihk := compOpW_le_nodes_of_ops k h.2
      simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
      have ihb := exprOpW_le_nodes_of_ops b h.1
      have ihc := compOpW_le_nodes_of_ops c h.2.1
      have ihd := compOpW_le_nodes_of_ops d h.2.2
      simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h
  | _, _, .anyM _ e body, h | _, _, .mapM _ e body, h => by
      have ihe := exprOpW_le_nodes_of_ops e h.1
      have ihb := compOpW_le_nodes_of_ops body h.2
      simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .consumeFirstM _ l p mk, h => by
      have ihl := exprOpW_le_nodes_of_ops l h.1
      have ihp := compOpW_le_nodes_of_ops p h.2.1
      have ihmk := exprOpW_le_nodes_of_ops mk h.2.2
      simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .foldM _ l z f, h => by
      have ihl := exprOpW_le_nodes_of_ops l h.1
      have ihz := exprOpW_le_nodes_of_ops z h.2.1
      have ihf := compOpW_le_nodes_of_ops f h.2.2
      simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega

private theorem compilePhase_caps_nodes_op {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w C : ℕ} {opW : O.Op → ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length ≤ pc.pre.length + pc.suf.length + C * compNodes cm + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + compLitW cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho
    hd hl
  have h4 := compLen_le_nodes E EC hC52 hEL hECL cm
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := pc.ptr.isLt
    have hq : pc.len.val < 16 := pc.len.isLt
    unfold wideBits
    exact ite_eq_left (by simp only [fmax]; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨by rw [compilePhase_length]; omega, ?_⟩
  simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]
  omega

private theorem compileComp_asm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (U : I.Tag → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn (fun g => U g = true) cm →
      compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm =
        compLen E (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) cm ∧
      compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm =
        compileComp w E (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ => ⟨rfl, rfl⟩
  | _, _, .query g _, hU => by
      have hU' : U g = true := hU
      dsimp only [compLen, compileComp.compLen, compileComp, asmExtCodeC, mkExtCodeC, clampQueryCode]
      rw [if_true_eq hU', if_true_eq hU']
      exact ⟨rfl, rfl⟩
  | _, _, .bind c k, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_asm_clamp_eq w E sc qc U k h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2],
        by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_asm_clamp_eq w E sc qc U d h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2]; rfl,
        by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]; rfl⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U b h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1]; rfl,
        by dsimp only [compileComp]; rw [hl1, hc1]; rfl⟩

/-- Generic 2-stage `SessStaticOK2` closer on an assembled `ExtCodeC` (`multiRed`, `multiRedAuth`,
`prgRedZero`, `prgRedAuth`). -/
private theorem compileFs2Stage_static_gen {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (hrInLen : sLayPtPlainLen rIn ≤ 3500)
    (sc : SampCode I) (hscW : SampW (2 ^ 192) sc) (hscL : SampL 4225 sc) (hscR : SampR 32 sc)
    (qc : QueryCode I) (U : I.Tag → Bool) (hQC : FsQCCaps U qc)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hOpWK : Red2Ops (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) RL)
    (hQueries : RedQueriesIn2 (fun g => U g = true) RL)
    (hSums :
      compNodes RL.init + compNodes RL.handlePre + compNodes RL.chDone +
        compNodes RL.resume + compNodes RL.handlePost + compNodes RL.finish ≤ 562037024 ∧
      compLitW RL.init + compLitW RL.handlePre + compLitW RL.chDone +
        compLitW RL.resume + compLitW RL.handlePost + compLitW RL.finish ≤ 210763776) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := fsRatchet2StageRC rIn hrIn w hw0 n q E EC RL
    SessStaticOK2 (compileRed2B 35 w E EC RL rc) := by
  intro E EC rc
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hPtN : ptBitsOf Pt ≤ N := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ N := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by dsimp only [N]; norm_num)
  obtain ⟨hFB, hHB, _, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  let qcC := clampQueryCode U qc
  let EC_c : ExtCodeC (atomicFsOps ℓ Pt C encT) _ := asmExtCodeC sc qcC concreteCompMapCfmCode
  obtain ⟨hLI_eq, hCI_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.init hQueries.init
  obtain ⟨hLP_eq, hCP_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.handlePre hQueries.handlePre
  obtain ⟨hLC_eq, hCC_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.chDone hQueries.chDone
  obtain ⟨hLR_eq, hCR_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.resume hQueries.resume
  obtain ⟨hLO_eq, hCO_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.handlePost hQueries.handlePost
  obtain ⟨hLF_eq, hCF_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.finish hQueries.finish
  have hTeq : compileRed2B 35 w E EC RL rc = compileRed2B 35 w E EC_c RL rc := by
    dsimp only [compileRed2B, compilePhase]
    rw [hCI_eq, hCP_eq, hCC_eq, hCR_eq, hCO_eq, hCF_eq]
  rw [hTeq]
  have hER7 := fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hER32 : ExtR 32 E :=
    ⟨fun K a b => (hER7.findB K a b).trans (by omega),
     fun K a b => (hER7.anyB K a b).trans (by omega),
     fun K a b => (hER7.mapB K a b).trans (by omega),
     fun K a b c => (hER7.foldrB K a b c).trans (by omega),
     fun o a => (hER7.op o a).trans (by omega)⟩
  have hEL := fsEMF_extL hw64 (C_L := 4225) le_rfl C encT (ℓ := ℓ) (Pt := Pt)
  have hEW := fsEMF_extWOp_K hw64 hN15 hwN C encT (ℓ := ℓ) (Pt := Pt)
  have hECW : ExtWC N EC_c :=
    asmExtWC sc qcC concreteCompMapCfmCode hN15 hscW hQC.qW (concreteCompMapCfmCode_W hN15)
  have hECL : ExtLC 4225 EC_c :=
    asmExtLC sc qcC concreteCompMapCfmCode (by decide) hscL hQC.qL
      (concreteCompMapCfmCode_L (by decide))
  have hECR : ExtRC 32 EC_c :=
    asmExtRC sc qcC concreteCompMapCfmCode (by decide) hscR hQC.qR_c
      (concreteCompMapCfmCode_R (by decide))
  obtain ⟨hnSum, hlSum⟩ := hSums
  have hNbig1 : 4 + 32 * 562037024 ≤ N := by dsimp only [N]; norm_num
  have hNbig2 : 5700 + 4225 * 562037024 ≤ N := by dsimp only [N]; norm_num
  have hLenBnd : ∀ {Γ t} (cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t),
      compLen E EC_c cm ≤ 4225 * compNodes cm := compLen_le_nodes E EC_c (by decide) hEL hECL
  have hpc2 := fsRatchet2StageRC_pcCaps (q := q) rIn hrIn hrInLen hw0 hN15 hwN
    hN512 hPtN hℓN hFB hHB (by change 4 ≤ 2 ^ 192; norm_num) E EC RL
    (by rw [hLI_eq]; have := hLenBnd RL.init; dsimp only [EC_c, qcC] at this; omega)
    (by rw [hLP_eq]; have := hLenBnd RL.handlePre; dsimp only [EC_c, qcC] at this; omega)
    (by rw [hLC_eq]; have := hLenBnd RL.chDone; dsimp only [EC_c, qcC] at this; omega)
    (by rw [hLR_eq]; have := hLenBnd RL.resume; dsimp only [EC_c, qcC] at this; omega)
    (by rw [hLO_eq]; have := hLenBnd RL.handlePost; dsimp only [EC_c, qcC] at this; omega)
    (by rw [hLF_eq]; have := hLenBnd RL.finish; dsimp only [EC_c, qcC] at this; omega)
  obtain ⟨pI, pP, pC, pR, pO, pF⟩ := hpc2
  have h42_193 : 2 ^ 42 + 16 + 2 ^ 192 < 2 ^ 193 := by norm_num
  have hPhase : ∀ {Γ t} (pc : PhaseCode) (cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t),
      PCCaps N 5700 pc → pc.dst = 4 → compNodes cm ≤ 562037024 →
      CompOps (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) cm →
      (compilePhase w E EC_c pc cm).length ≤ 5700 + 4225 * compNodes cm + 1 ∧
      ramProgramBits (compilePhase w E EC_c pc cm) ≤
        28 * (5700 + 4225 * compNodes cm + 3) * 193 + 5 * (compLitW cm + 160000 * compNodes cm) := by
    intro Γ t pc cm hpc hdst hnc hOp
    have hLen := hLenBnd cm
    have hReq := compReq_le_nodes E EC_c (by decide) hER32 hECR cm
    obtain ⟨c1, c2⟩ := compilePhase_caps_nodes_op E EC_c hN15 hwN (by decide) hEW hECW hEL hECL
      pc cm hpc.2.2 (by rw [hdst]; omega) (by have := hpc.1; omega)
    have hplen : (compilePhase w E EC_c pc cm).length ≤ 5700 + 4225 * compNodes cm + 1 := by
      have := hpc.1; omega
    have hWop := compOpW_le_nodes_of_ops cm hOp
    have hbits : bits ((5700 + 4225 * compNodes cm + 1) + numRegs + N) ≤ 193 :=
      bits_le_of_lt_two_pow (by decide) (by
        have : 5701 + 4225 * 562037024 ≤ 2 ^ 42 := by norm_num
        dsimp only [numRegs, N]; omega)
    have hb := ramProgramBits_le_caps hplen
      (show wideSum N (compilePhase w E EC_c pc cm) ≤ compLitW cm + compOpW (fsOpW_K ℓ Pt) cm by
        have := hpc.2.1; omega)
    have hm := Nat.mul_le_mul_left (28 * ((5700 + 4225 * compNodes cm + 1) + 2)) hbits
    exact ⟨hplen, hb.trans (Nat.add_le_add hm
      (Nat.mul_le_mul_left 5 (Nat.add_le_add_left hWop _)))⟩
  have hdst : rc.init.dst = 4 ∧ rc.pre.dst = 4 ∧ rc.cd.dst = 4 ∧
      rc.res.dst = 4 ∧ rc.post.dst = 4 ∧ rc.fin.dst = 4 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hn6 : compNodes RL.init ≤ 562037024 ∧ compNodes RL.handlePre ≤ 562037024 ∧
      compNodes RL.chDone ≤ 562037024 ∧ compNodes RL.resume ≤ 562037024 ∧
      compNodes RL.handlePost ≤ 562037024 ∧ compNodes RL.finish ≤ 562037024 :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨lI, bI⟩ := hPhase rc.init RL.init pI hdst.1 hn6.1 hOpWK.1
  obtain ⟨lP, bP⟩ := hPhase rc.pre RL.handlePre pP hdst.2.1 hn6.2.1 hOpWK.2.1
  obtain ⟨lC, bC⟩ := hPhase rc.cd RL.chDone pC hdst.2.2.1 hn6.2.2.1 hOpWK.2.2.1
  obtain ⟨lR, bR⟩ := hPhase rc.res RL.resume pR hdst.2.2.2.1 hn6.2.2.2.1 hOpWK.2.2.2.1
  obtain ⟨lO, bO⟩ := hPhase rc.post RL.handlePost pO hdst.2.2.2.2.1 hn6.2.2.2.2.1 hOpWK.2.2.2.2.1
  obtain ⟨lF, bF⟩ := hPhase rc.fin RL.finish pF hdst.2.2.2.2.2 hn6.2.2.2.2.2 hOpWK.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · dsimp only [compileRed2B, mkTwoStage]
    have hDescCap :
        28 * (6 * 5703 + 4225 * 562037024) * 193 +
          5 * (210763776 + 160000 * 562037024) ≤ 2 ^ 55 := by norm_num
    linarith only [bI, bP, bC, bR, bO, bF, hnSum, hlSum, hDescCap]
  · dsimp only [compileRed2B, mkTwoStage]
    have hProgCap : 6 * 5701 + 4225 * 562037024 ≤ 2 ^ 42 := by norm_num
    linarith only [lI, lP, lC, lR, lO, lF, hnSum, hProgCap]

private theorem compileFsCoin2_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (hscW : SampW (2 ^ 192) (fsCoinSampCode ℓ Pt C encT w hw0))
    (hscL : SampL 4225 (fsCoinSampCode ℓ Pt C encT w hw0))
    (hscR : SampR 32 (fsCoinSampCode ℓ Pt C encT w hw0))
    (hQC : FsQCCaps fsSmallCoinTag (fsCoinQC ℓ Pt C encT w hw0 n))
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (coinOnlyBaseIface ℓ Pt) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hOps : Red2Ops (fun o => fsCodeCapOpB o = true)
      (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤
      fig8SrcNodes) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT)
      (fsCoinPadIfaceR ℓ Pt C encT w hw0) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool :=
      fsLiftCoin2R ℓ Pt C encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let rc := fsRatchet2StageRC (dynInTy (.prod BV256 BV256))
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw0 n q E EC RL
    SessStaticOK2 (compileRed2B 35 w E EC RL rc) := by
  intro E EC RL rc
  have hInBV : sLayPtPlainLen (dynInTy (BV256 (ℓ := ℓ) (Pt := Pt) |>.prod BV256)) ≤ 3500 := by
    dsimp only [dynInTy, IdsT, IdKey, BV256, sLayPtPlainLen, aSortDesLen]; omega
  obtain ⟨hOpWK, hQIn⟩ := liftCoin2_opWK_and_queries hℓ hw0
    (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext) hOps
  have hSums := elimDynRed2_fs_lifted_sums (fsSampFn ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
    (primEmbR (sessPrimSpec ℓ Pt)) (padRestC ℓ Pt fsCov) hs
  exact compileFs2Stage_static_gen C encT hw0 hWin hℓ hW hPt
    (dynInTy (.prod BV256 BV256)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ hInBV
    (fsCoinSampCode ℓ Pt C encT w hw0) hscW hscL hscR
    (fsCoinQC ℓ Pt C encT w hw0 n) fsSmallCoinTag hQC RL hOpWK hQIn hSums

private theorem sLayPtPlainLen_dynInTy_unit {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    sLayPtPlainLen (dynInTy (.unit : Ty (atomicSig ℓ Pt))) ≤ 3500 := by
  dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega

private theorem compileFsAdv2_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ιW : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f)))
    (hQC : FsQCCaps fsPadSmallTag qc)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      J (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      .unit .unit .bool .unit .unit .bool)
    (hOps : Red2Ops (fun o => fsCodeCapOpB o = true)
      (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤
      fig8SrcNodes) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT W (reSampI J f))
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .unit .unit .bool :=
      fsLiftRest2 ℓ Pt C encT W (reSampI J f)
        (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let rc := fsRatchet2StageRC (dynInTy .unit)
      ⟨⟨trivial, trivial⟩, trivial⟩ w hw0 n q E EC RL
    SessStaticOK2 (compileRed2B 35 w E EC RL rc) :=
  let hcap : wordCap w ≤ 2 ^ 192 := by
    dsimp only [wordCap]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  let hscW : SampW (2 ^ 192) (fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ) :=
    fsAdvSampCode_W ℓ Pt C encT W (J := reSampI J f) hw0 (by norm_num) hcap (by norm_num) hJ
  let hscL : SampL 4225 (fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ) :=
    fsAdvSampCode_L ℓ Pt C encT W (J := reSampI J f) (by have := hWin.1; omega) (by decide) hJ
  let hscR : SampR 32 (fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ) :=
    fsAdvSampCode_R ℓ Pt C encT W (J := reSampI J f) hw0 (C_R := 32) (by decide) hJ
  let hOpQ := liftAdv2_opWK_and_queries hℓ W f
    (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext) hOps
  compileFs2Stage_static_gen C encT hw0 hWin hℓ hW hPt
    (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ sLayPtPlainLen_dynInTy_unit
    (fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ) hscW hscL hscR
    qc fsPadSmallTag hQC
    (fsLiftRest2 ℓ Pt C encT W (reSampI J f)
      (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext)))
    hOpQ.1 hOpQ.2
    (elimDynRed2_fs_lifted_sums f (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (TEmbed.primL (sessPrimSpec ℓ Pt) W) (padRestL ℓ Pt W fsCov) hs)

/-- Generic 1-stage `SessStaticOK` closer using `BankedSessionSpecsS2Adv1Base.fsPreSmall`. -/
private theorem compileFsAdv1_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (_hPt : ptBitsOf Pt ≤ 512)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (hER : ExtR 7 E) (hEL : ExtL 4225 E) (hEW : ExtWOp (2 ^ 192) (fsOpW_K ℓ Pt) E)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f)))
    (hQC : FsQCCaps fsPadSmallTag qc)
    (cc : CodecCode (atomicSig ℓ Pt)) (hccS : CodecSmall cc (2 ^ 192))
    (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000)
    (xM : ℕ)
    (R₀ : CostedReduction (atomicFsOps ℓ Pt C encT) J G Cd (dynInTy .unit) .unit .bool .bool)
    (hPre : RedOps fsPreSmall R₀)
    (hSums :
      let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)
      compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776) :
    let RL : CostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT W (reSampI J f)) G Cd (dynInTy .unit) .unit .bool .bool :=
      fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM
    SessStaticOK (compileRedB 35 w E EC RL rc) := by
  intro RL sc EC rc
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  obtain ⟨hFB, hHB, _, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  obtain ⟨hSmall, hOps⟩ := fsLiftRest1_reSampR_small_and_ops f R₀ hPre
  let qcC := clampQueryCode fsPadSmallTag qc
  let EC_c : ExtCodeC (atomicFsOps ℓ Pt C encT) _ := asmExtCodeC sc qcC concreteCompMapCfmCode
  obtain ⟨hLI_eq, hCI_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsPadSmallTag RL.init hSmall.init
  obtain ⟨hLH_eq, hCH_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsPadSmallTag RL.handle hSmall.handle
  obtain ⟨hLF_eq, hCF_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsPadSmallTag RL.finish hSmall.finish
  have hTeq : compileRedB 35 w E EC RL rc = compileRedB 35 w E EC_c RL rc := by
    dsimp only [compileRedB, compilePhase]; rw [hCI_eq, hCH_eq, hCF_eq]
  rw [hTeq]
  have hECW : ExtWC N EC_c :=
    asmExtWC sc qcC concreteCompMapCfmCode hN15
      (fsAdvSampCode_W ℓ Pt C encT W hw0 (by omega) hcap hN512 hJ)
      hQC.qW (concreteCompMapCfmCode_W hN15)
  have hECL : ExtLC 4225 EC_c :=
    asmExtLC sc qcC concreteCompMapCfmCode (by decide)
      (fsAdvSampCode_L ℓ Pt C encT W (by omega) (by decide) hJ)
      hQC.qL (concreteCompMapCfmCode_L (by decide))
  have hECR : ExtRC 32 EC_c :=
    asmExtRC sc qcC concreteCompMapCfmCode (by decide)
      (fsAdvSampCode_R ℓ Pt C encT W hw0 (by decide) hJ)
      hQC.qR_c (concreteCompMapCfmCode_R (by decide))
  have hER32 : ExtR 32 E :=
    ⟨fun K a b => (hER.findB K a b).trans (by omega),
     fun K a b => (hER.anyB K a b).trans (by omega),
     fun K a b => (hER.mapB K a b).trans (by omega),
     fun K a b c => (hER.foldrB K a b c).trans (by omega),
     fun o a => (hER.op o a).trans (by omega)⟩
  have hLenI : compLen E EC_c RL.init ≤ 4225 * compNodes RL.init :=
    compLen_le_nodes E EC_c (by decide) hEL hECL RL.init
  have hLenH : compLen E EC_c RL.handle ≤ 4225 * compNodes RL.handle :=
    compLen_le_nodes E EC_c (by decide) hEL hECL RL.handle
  have hLenF : compLen E EC_c RL.finish ≤ 4225 * compNodes RL.finish :=
    compLen_le_nodes E EC_c (by decide) hEL hECL RL.finish
  have hReqI : compReq E EC_c RL.init ≤ 32 * compNodes RL.init :=
    compReq_le_nodes E EC_c (by decide) hER32 hECR RL.init
  have hReqH : compReq E EC_c RL.handle ≤ 32 * compNodes RL.handle :=
    compReq_le_nodes E EC_c (by decide) hER32 hECR RL.handle
  have hReqF : compReq E EC_c RL.finish ≤ 32 * compNodes RL.finish :=
    compReq_le_nodes E EC_c (by decide) hER32 hECR RL.finish
  have hSums' : compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := hSums
  obtain ⟨hnSum, hlSum⟩ := hSums'
  have hpcCaps := nativeRC_pcCaps (cP := 5700)
    (dst := fsDst) (xI := xM) (xS := xM) (xF := xM)
    hN15 E EC RL cc hccS hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; rw [hLI_eq]
        dsimp only [EC_c, qcC] at hLenI
        have : 1 + 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; rw [hLH_eq]
        dsimp only [EC_c, qcC] at hLenH
        have : 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLF_eq]
        dsimp only [EC_c, qcC] at hLenF
        have : 3600 + 5 + 4225 * 562037024 + 3 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
  obtain ⟨hi1, hi2, hi3⟩ := hpcCaps rc.init (by simp [rc, fsDst])
  obtain ⟨hs1, hs2, hs3⟩ := hpcCaps rc.step (by simp [rc, fsDst])
  obtain ⟨hf1, hf2, hf3⟩ := hpcCaps rc.fin (by simp [rc, fsDst])
  have hdstI : rc.init.dst = 4 := rfl
  have hdstS : rc.step.dst = 4 := rfl
  have hdstF : rc.fin.dst = 4 := rfl
  have hNbig1 : 4 + 32 * 562037024 ≤ N := by dsimp only [N]; norm_num
  have hNbig2 : 5700 + 4225 * 562037024 ≤ N := by dsimp only [N]; norm_num
  obtain ⟨ci1, ci2⟩ := compilePhase_caps_nodes_op E EC_c hN15 hwN (by decide) hEW hECW hEL hECL
    rc.init RL.init hi3 (by rw [hdstI]; omega) (by omega)
  obtain ⟨cs1, cs2⟩ := compilePhase_caps_nodes_op E EC_c hN15 hwN (by decide) hEW hECW hEL hECL
    rc.step RL.handle hs3 (by rw [hdstS]; omega) (by omega)
  obtain ⟨cf1, cf2⟩ := compilePhase_caps_nodes_op E EC_c hN15 hwN (by decide) hEW hECW hEL hECL
    rc.fin RL.finish hf3 (by rw [hdstF]; omega) (by omega)
  let L_i := 5700 + 4225 * compNodes RL.init + 1
  let L_s := 5700 + 4225 * compNodes RL.handle + 1
  let L_f := 5700 + 4225 * compNodes RL.finish + 1
  have hpI_len : (compilePhase w E EC_c rc.init RL.init).length ≤ L_i := by dsimp only [L_i]; omega
  have hpS_len : (compilePhase w E EC_c rc.step RL.handle).length ≤ L_s := by dsimp only [L_s]; omega
  have hpF_len : (compilePhase w E EC_c rc.fin RL.finish).length ≤ L_f := by dsimp only [L_f]; omega
  have hProgSum : L_i + L_s + L_f ≤ 2 ^ 42 := by
    dsimp only [L_i, L_s, L_f]
    have : 3 * 5701 + 4225 * 562037024 ≤ 2 ^ 42 := by norm_num
    omega
  have hWI := compOpW_le_nodes_of_ops RL.init hOps.1
  have hWS := compOpW_le_nodes_of_ops RL.handle hOps.2.1
  have hWF := compOpW_le_nodes_of_ops RL.finish hOps.2.2
  have hbI := ramProgramBits_le_caps hpI_len
    (show wideSum N (compilePhase w E EC_c rc.init RL.init) ≤
      compLitW RL.init + compOpW (fsOpW_K ℓ Pt) RL.init by omega)
  have hbS := ramProgramBits_le_caps hpS_len
    (show wideSum N (compilePhase w E EC_c rc.step RL.handle) ≤
      compLitW RL.handle + compOpW (fsOpW_K ℓ Pt) RL.handle by omega)
  have hbF := ramProgramBits_le_caps hpF_len
    (show wideSum N (compilePhase w E EC_c rc.fin RL.finish) ≤
      compLitW RL.finish + compOpW (fsOpW_K ℓ Pt) RL.finish by omega)
  have h42_193 : 2 ^ 42 + 16 + 2 ^ 192 < 2 ^ 193 := by norm_num
  have hbitsI : bits (L_i + numRegs + N) ≤ 193 :=
    bits_le_of_lt_two_pow (by decide) (by dsimp only [numRegs, N]; omega)
  have hbitsS : bits (L_s + numRegs + N) ≤ 193 :=
    bits_le_of_lt_two_pow (by decide) (by dsimp only [numRegs, N]; omega)
  have hbitsF : bits (L_f + numRegs + N) ≤ 193 :=
    bits_le_of_lt_two_pow (by decide) (by dsimp only [numRegs, N]; omega)
  have hmI := Nat.mul_le_mul_left (28 * (L_i + 2)) hbitsI
  have hmS := Nat.mul_le_mul_left (28 * (L_s + 2)) hbitsS
  have hmF := Nat.mul_le_mul_left (28 * (L_f + 2)) hbitsF
  refine ⟨?_, ?_⟩
  · dsimp only [compileRedB, mkTransducer]
    have hDescCap :
        28 * (3 * 5701 + 4225 * 562037024 + 6) * 193 +
          5 * (210763776 + 140000 * 562037024) ≤ 2 ^ 55 := by norm_num
    dsimp only [L_i, L_s, L_f] at hmI hmS hmF hbI hbS hbF
    linarith
  · dsimp only [compileRedB, mkTransducer]
    omega

private theorem compileFsAdv1Dyn_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (hER : ExtR 7 E) (hEL : ExtL 4225 E) (hEW : ExtWOp (2 ^ 192) (fsOpW_K ℓ Pt) E)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f)))
    (hQC : FsQCCaps fsPadSmallTag qc)
    (cc : CodecCode (atomicSig ℓ Pt)) (hccS : CodecSmall cc (2 ^ 192))
    (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000)
    (xM : ℕ)
    (R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd .unit .unit .bool .bool)
    (hPre : RedOps fsPreSmall (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
    (hs : (instDynRed (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤
      fig8SrcNodes) :
    let RL : CostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT W (reSampI J f)) G Cd (dynInTy .unit) .unit .bool .bool :=
      fsLiftRest1 ℓ Pt C encT W (reSampI J f)
        (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM
    SessStaticOK (compileRedB 35 w E EC RL rc) :=
  compileFsAdv1_static C encT hw0 hWin hℓ hW hPt W f hJ E hER hEL hEW qc hQC cc hccS
    hDesLe hSerLe xM (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext) hPre
    (elimDynRed_fs_lifted_sums W f hs)

/-- **All 9 / 9 `fs` static code-size caps (`SessStaticOK` / `SessStaticOK2`)** of
`dynFsCompiledReds`, under the headline-dischargeable session premises `RAMWordWindow w`,
`ℓ < 10 ^ 6`, `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, and `ptBitsOf Pt ≤ 512`. -/
theorem dynFsCompiledReds_static {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    SessStaticOK F.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (F.prgRedZero m)) ∧
    (∀ la : Bool, SessStaticOK2 (F.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK (F.slotSaltRed m)) ∧
    SessStaticOK F.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK (F.slotWireRed m)) ∧
    SessStaticOK F.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (F.prgRedAuth m)) ∧
    (∀ la : Bool, SessStaticOK2 (F.multiRedAuth la)) := by
  intro F
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hPtN : ptBitsOf Pt ≤ N := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ N := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by dsimp only [N]; norm_num)
  obtain ⟨_, _, _, _, _, _, _, hBitsRCB⟩ := fs_hWidth_caps hWin hℓ hW
  have hAdaptBits := fs_adapt_bits_le hWin hW (ℓ := ℓ) (qep := qep) (q := q) (n := n)
  have hER_full := fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEL_full := fsEMF_extL hw64 (C_L := 4225) le_rfl C encT (ℓ := ℓ) (Pt := Pt)
  have hEW_full := fsEMF_extWOp_K hw64 hN15 hwN C encT (ℓ := ℓ) (Pt := Pt)
  have hER_wire := fsEMF0_extR7 hw64 C encT (ℓ := ℓ) (Pt := Pt)
  have hEL_wire := fsEMF0_extL hw64 (C_L := 4225) le_rfl C encT (ℓ := ℓ) (Pt := Pt)
  have hEW_wire := fsEMF0_extWOp_K hw64 hN15 hwN C encT (ℓ := ℓ) (Pt := Pt)
  have hcap : wordCap w ≤ 2 ^ 192 := by
    dsimp only [wordCap]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  have hQCPub := fsaeadPubQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hQCSlot := slotOtccaQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hQCSalt := saltPrfQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hQCWire := wireOtccaQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hQCCoin := fsCoinQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hccPubS := dynFsPubCC_small hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  have hccSlotS := dynFsSlotCC_small hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  have hscCoinW := fsCoinSampCode_W ℓ Pt C encT hw0 (by norm_num) hcap (by norm_num)
  have hscCoinL : SampL 4225 (fsCoinSampCode ℓ Pt C encT w hw0) :=
    fsCoinSampCode_L ℓ Pt C encT (hw0 := hw0) (by have := hWin.1; omega) (by decide)
  have hscCoinR := fsCoinSampCode_R ℓ Pt C encT hw0 (C_R := 32) (by decide)
  refine ⟨?_, fun m _ => ?_, fun la => ?_, fun m _ => ?_, ?_, fun m _ => ?_, ?_,
    fun m _ => ?_, fun la => ?_⟩
  · -- 1. pubRed
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile,
      fsaeadPubTargetIfaceR]
    exact compileFsAdv1_static C encT hw0 hWin hℓ hW hPt (FsPubG Pt ℓ)
      (J := fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) hER_full hEL_full hEW_full
      (fsaeadPubQC ℓ Pt C encT w hw0 n q) hQCPub
      (dynFsPubCC ℓ Pt w hw0 n q) hccPubS
      (dynFsPubCC_desLen_le hw0) (dynFsPubCC_serLen_le hw0) (fsPubXMax ℓ n q)
      (dynFsPubRed (Pt := Pt) ℓ C encT) (dynFsPubRed_fsPreSmall (Pt := Pt) C encT)
      (dynFsPubRed_lifted_sums C encT hw0 hWin hℓ hW)
  · -- 2. prgRedZero m
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsCoin2CodeR.compile, dynFsPrgRedZero]
    have hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m)).size ≤ fig8SrcNodes := by
      rw [dynFsPrgRedZeroExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m]
      dsimp only [fsCostedRedsInst, guardTwoStageRed]
      by_cases hc : ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)
      · simp only [hc, and_self, ↓reduceIte]
        have hb := (fsPrgRedZeroAtomic_bounds (Pt := Pt) C ℓ encT
          (idsOf defaultIdKey defaultIdKey) hc.1 (fsQ q) 0 m hc.2).2.1
        exact hb.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
      · simp only [hc, ↓reduceIte]
        dsimp only [dummyTwoStageRed, TwoStageCostedReduction.size, Comp.size, Expr.wkClosed,
          Expr.renameM, Expr.size, fig8SrcNodes]
        norm_num
    exact compileFsCoin2_static C encT hw0 hWin hℓ hW hPt
      hscCoinW hscCoinL hscCoinR hQCCoin
      (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m)
      (dynFsPrgRedZero_capOps (Pt := Pt) (ℓ := ℓ) (C := C) (encT := encT) (fsQ q) m) hs
  · -- 3. multiRed la
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile,
      slotOtccaTargetIfaceR, dynFsMultiRed]
    have hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la)).size ≤ fig8SrcNodes := by
      rw [dynFsMultiRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) la]
      dsimp only [fsCostedRedsInst, guardTwoStageRed]
      simp only [hℓ, ↓reduceIte]
      have hb := (fsMultiRedAtomic_bounds (Pt := Pt) C ℓ encT
        (idsOf defaultIdKey defaultIdKey) hℓ (fsQ q) 0 la).2.1
      exact hb.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
    exact compileFsAdv2_static C encT hw0 hWin hℓ hW hPt (SlotG Pt ℓ)
      (J := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (slotOtccaQC ℓ Pt C encT w hw0 n) hQCSlot
      (dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la)
      (dynFsMultiRed_capOps (Pt := Pt) (ℓ := ℓ) (C := C) (encT := encT) (fsQ q) la) hs
  · -- 4. slotSaltRed m
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile,
      slotOtccaTargetIfaceR, dynFsSlotSaltRed]
    have hs : (instDynRed (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m)).size ≤ fig8SrcNodes := by
      rw [dynFsSlotSaltRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m]
      dsimp only [fsCostedRedsInst]
      by_cases hc : ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)
      · rw [if_true_eq hc]
        have hb := (fsSlotSaltRedAtomic_bounds (Pt := Pt) C ℓ encT
          (idsOf defaultIdKey defaultIdKey) hc.1 (fsQ q) 0 m hc.2).2.1
        exact hb.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
      · rw [if_false_eq hc]
        dsimp only [fsCostedRedsBoundedWitness, CostedReduction.size, Comp.size, Expr.size,
          fig8SrcNodes]
        norm_num
    exact compileFsAdv1Dyn_static C encT hw0 hWin hℓ hW hPt (SlotG Pt ℓ)
      (J := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) hER_full hEL_full hEW_full
      (slotOtccaQC ℓ Pt C encT w hw0 n) hQCSlot
      (dynFsSlotCC ℓ Pt w hw0 n q) hccSlotS
      (dynFsSlotCC_desLen_le hw0) (dynFsSlotCC_serLen_le hw0) (fsOtherXMax ℓ n q)
      (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m)
      (dynFsSlotSaltRed_fsPreSmall (Pt := Pt) C encT) hs
  · -- 5. lSaltRed
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile,
      saltPrfTargetIfaceR, dynFsLSaltRed]
    have hs : (instDynRed (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (dynFsLSaltRedExt (Pt := Pt) ℓ C encT)).size ≤ fig8SrcNodes := by
      rw [dynFsLSaltRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q)]
      dsimp only [fsCostedRedsInst]
      rw [if_true_eq hℓ]
      have hb := (fsLSaltRedAtomic_bounds (Pt := Pt) C ℓ encT
        (idsOf defaultIdKey defaultIdKey) hℓ (fsQ q) 0).2.1
      exact hb.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
    exact compileFsAdv1Dyn_static C encT hw0 hWin hℓ hW hPt SaltPrfG
      (J := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) hER_full hEL_full hEW_full
      (saltPrfQC ℓ Pt C encT w hw0 n) hQCSalt
      (dynFsSlotCC ℓ Pt w hw0 n q) hccSlotS
      (dynFsSlotCC_desLen_le hw0) (dynFsSlotCC_serLen_le hw0) (fsOtherXMax ℓ n q)
      (dynFsLSaltRedExt (Pt := Pt) ℓ C encT)
      (dynFsLSaltRed_fsPreSmall (Pt := Pt) C encT) hs
  · -- 6. slotWireRed m
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile,
      slotOtccaTargetIfaceR, dynFsSlotWireRed]
    have hs : (instDynRed (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m)).size ≤ fig8SrcNodes := by
      rw [dynFsSlotWireRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m]
      dsimp only [fsCostedRedsInst]
      by_cases hc : ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)
      · rw [if_true_eq hc]
        have hb := (fsSlotWireRedAtomic_bounds (Pt := Pt) C ℓ encT
          (idsOf defaultIdKey defaultIdKey) hc.1 (fsQ q) 0 m hc.2).2.1
        exact hb.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
      · rw [if_false_eq hc]
        dsimp only [fsCostedRedsBoundedWitness, CostedReduction.size, Comp.size, Expr.size,
          fig8SrcNodes]
        norm_num
    exact compileFsAdv1Dyn_static C encT hw0 hWin hℓ hW hPt (SlotG Pt ℓ)
      (J := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) hER_full hEL_full hEW_full
      (slotOtccaQC ℓ Pt C encT w hw0 n) hQCSlot
      (dynFsSlotCC ℓ Pt w hw0 n q) hccSlotS
      (dynFsSlotCC_desLen_le hw0) (dynFsSlotCC_serLen_le hw0) (fsOtherXMax ℓ n q)
      (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m)
      (dynFsSlotWireRed_fsPreSmall (Pt := Pt) C encT) hs
  · -- 7. lWireRed (`E_wire = fsEMF0`)
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile,
      wireOtccaTargetIfaceR, dynFsLWireRed]
    have hs : (instDynRed (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q))).size ≤ fig8SrcNodes := by
      rw [dynFsLWireRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q)]
      dsimp only [fsCostedRedsInst]
      rw [if_true_eq hℓ]
      have hb := (fsLWireRedAtomic_bounds (Pt := Pt) C ℓ encT
        (idsOf defaultIdKey defaultIdKey) hℓ (fsQ q) 0).2.1
      exact hb.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
    exact compileFsAdv1Dyn_static C encT hw0 hWin hℓ hW hPt (WireG ℓ)
      (J := wireOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF0 ℓ Pt C encT w) hER_wire hEL_wire hEW_wire
      (wireOtccaQC ℓ Pt C encT w hw0 n) hQCWire
      (dynFsSlotCC ℓ Pt w hw0 n q) hccSlotS
      (dynFsSlotCC_desLen_le hw0) (dynFsSlotCC_serLen_le hw0) (fsOtherXMax ℓ n q)
      (dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q))
      (dynFsLWireRed_fsPreSmall (Pt := Pt) C encT) hs
  · -- 8. prgRedAuth m
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsCoin2CodeR.compile, dynFsPrgRedAuth]
    have hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m)).size ≤ fig8SrcNodes := by
      rw [dynFsPrgRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m]
      dsimp only [fsCostedRedsInst, guardTwoStageRed]
      by_cases hc : ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)
      · simp only [hc, and_self, ↓reduceIte]
        have hb := (fsPrgRedAuthAtomic_bounds (Pt := Pt) C ℓ encT
          (idsOf defaultIdKey defaultIdKey) hc.1 (fsQ q) 0 m hc.2).2.1
        exact hb.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
      · simp only [hc, ↓reduceIte]
        dsimp only [dummyTwoStageRed, TwoStageCostedReduction.size, Comp.size, Expr.wkClosed,
          Expr.renameM, Expr.size, fig8SrcNodes]
        norm_num
    exact compileFsCoin2_static C encT hw0 hWin hℓ hW hPt
      hscCoinW hscCoinL hscCoinR hQCCoin
      (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m)
      (dynFsPrgRedAuth_capOps (Pt := Pt) (ℓ := ℓ) (C := C) (encT := encT) (fsQ q) m) hs
  · -- 9. multiRedAuth la
    dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile,
      slotOtccaTargetIfaceR, dynFsMultiRedAuth]
    have hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la)).size ≤ fig8SrcNodes := by
      rw [dynFsMultiRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) la]
      dsimp only [fsCostedRedsInst, guardTwoStageRed]
      simp only [hℓ, ↓reduceIte]
      have hb := (fsMultiRedAuthAtomic_bounds (Pt := Pt) C ℓ encT
        (idsOf defaultIdKey defaultIdKey) hℓ (fsQ q) 0 la).2.1
      exact hb.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
    exact compileFsAdv2_static C encT hw0 hWin hℓ hW hPt (SlotG Pt ℓ)
      (J := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (slotOtccaQC ℓ Pt C encT w hw0 n) hQCSlot
      (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la)
      (dynFsMultiRedAuth_capOps (Pt := Pt) (ℓ := ℓ) (C := C) (encT := encT) (fsQ q) la) hs


end MasterClosers

end Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
