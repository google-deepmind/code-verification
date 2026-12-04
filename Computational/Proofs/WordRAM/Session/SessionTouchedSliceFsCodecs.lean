/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSliceInst

/-!
# SessionTouchedSliceFsCodecs — clamped/flat sLayPt deserializers and wireOtccaChalSerCode_serFOKT

**Not trusted.** Split sub-module of `SessionTouchedSliceFs` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (idsOf)
open CryptoVerification.E2E.Abstract (SaltPrfGA SessPrimBundle WireGA saltPrfAnsBudget
  sessPrimAnsBudget sessionIOBound sessionTimeH sessionWireMin wireAnsBudget)
open CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SlotG WireG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum packBits ramRunPhase wordBits wordsFor writeWords)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec
  Iface OTCCATag Ops PlainT Sig TwoStageCostedReduction Ty U64 atomicFsOps atomicPureOps atomicSig
  derivedMsgKeysT fitBytesN fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec lctT lpubT
  saltPrfTargetIface slotAdT slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface wireSaltCtT
  wireSignalHdrOfV wireSignalHdrT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padPrimBij padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data queryCfg queryIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.Codec (DesFPost DesFPre SerFPre desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compileComp compLen
  compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid pre_of_mid)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast codeLet
  compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKGAt WordsAt)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyK fits_bind)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred BlobAt EnvFitsW FrameDiscipline Repr
  Slots ValFitsW cellPtr gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desOptArmP
  desOptArmP_facts desProdP1 desProdP1_facts desProdP1_safe desProdP2 desProdP2_facts
  desProdP2_safe desRestoreR desRestoreR_safe desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn fits_mono navCode navCode_data
  navCode_safe navFrom navFrom_append navIn_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_mem
  set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK
  pairLoadCode pairLoadCode_exec regC regLen regOut regSt regT regX serPreCode serPreCode_exec)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Safe SafeAll exec execs
  execs_pc loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPre envHead envHead_cons framePre_head qEnc
  qSeg1 qSeg1_exec qSeg1_length qSeg1_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  unpackWords_writeWords_packBits unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN qSeg3N qSeg3N_exec
  qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fsPubG_domain
  lawful_primAdd_domain lawful_saltPrfG_domain lawful_sessPrimDomain lawful_slotG_domain
  lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append
  bitsAt_zero_iff)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono)
open Computational.Proofs.WordRAM.Native.BitsWr (WrInv fits_of_le_w lenR_ne loopC_parts
  packBits_length_mono rdBitN_data rdBitN_safe wordsFor_lt wrConstOK wrInv_init)
open Computational.Proofs.WordRAM.Native.BitsWrAux (writeWords_self writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.Code (BitsAt blobLen loopC loopC_length putBit
  putBit_length rdBit rdFix rdFix_length rdNat rdNat_length wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.Des (ndes rdAll)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs bitsAt_norm div_le_wordsFor div_split
  nwCode nwP nwP_facts nwP_length nwP_safe)
open Computational.Proofs.WordRAM.Native.DesI (NDesI NDesPost NDesPre NScratch bitsAt_frame
  fixBits_one_bool layEnc_nat nscr_ne rdPre_of)
open Computational.Proofs.WordRAM.Native.DesList (encPre encPre_take_succ flag_read layEncList_head
  layEncList_split loopT_tBL nhp nhp_ge nhp_ge_idx nhp_le nhp_length nhp_mono nhp_succ nhp_zero
  nlAlloc nlB1 nlB1_facts nlB1_safe nlB2 nlB2_facts nlB2_safe nlPre nlPre_facts nlPre_safe nprev
  nprev_bounds tBL)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre WrPost WrPre)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nserPre_after_nav
  nserPre_after_post nserPrefixed nwSerCode nwSerCode_length nwSerPost nwSerPost_facts
  nwSerPost_length nwSerPost_safe nwSerPre nwSerPre_facts nwSerPre_length nwSerPre_safe
  serKeepN_regFp_regQ serKeepN_regOut_regQ serKeepN_regSt_regQ wrConstSeq wrConstSeq_length
  wrPre_after_post wrPre_goto wrPre_mono)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm
  sessCodIn sessCodLay_layEnc sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr
  slotOtccaCod_adm sLay_wireSignalHdr_layEnc wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_bits flatSer_time_le
  flatTimeConst fsaeadPubChalSer fsaeadPubChalSer_bits_inr layNoNatTag lawful_wireBij_domCodec
  length_lt_layEncList mem_layEnc_le_layEncList ptEncDomSer regQ_ge13 sEnc_eq_aEnc saltPrfChalSer
  saltPrfChalSer_bits_inr sessDomSer_bits_add sessDomSer_bits_coin slotOtccaChalSer
  slotOtccaChalSer_bits_inr symOpDomSer tyFlat tyFlat_noTbl valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched BlockTouched GenOKT
  GenOKT.toGenOK InstrTouchedBelow InstrsTouchedBelow TouchedBelow blockExitsTouched_seq_of_left
  instrsTouchedBelow_append isSimpleAll simple_blockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (CompMapCfmOKHT SampCodeOKHT
  CompOKGHT_bind concreteCompMapCfmCode_okHT copyFin_instrsTouchedBelow copyFin_isSimpleAll
  genCHT_bind genCHT_caseOpt genCHT_caseSum genCHT_consumeFirstM genCHT_foldM genCHT_ite
  genCHT_iter genCHT_mapM genCHT_prim genCHT_sample)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn genCHT_anyM genCHT_findM)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesFOKT DesOKT DetBT SerFOKT
  detBT_ite_false detBT_ite_true detBT_loop detBT_loopK detBT_point detBT_seq detBT_straight
  detBT_vac navCode_instrsTouchedBelow navCode_isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT NDesIT NSerIT arm_coreQ_BT
  blockTouched_after_navSer ndes_desFOKNT ndes_t nserPrefixed_t
  nwSer_serFOKT nwSer_serFOKT_of rdBit_instrsTouchedBelow_rN rdFix_blockTouched rdNat_blockTouched
  tag_read_BT wrBit_detBT wrConst_blockTouched wrConstSeq_detBT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT SerNatOKPT.toSerNatOKP
  cdPCN_touched_where fin2PCN_touched_where finishPCN_touched_where handlePCN_touched_where
  initPCN_touched_where prePCN_touched_where resPCN_touched_where)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (AGuardTagHT PrimOKCHT.toOn PrimOKCOnHT
  QueryCodeOKArgOnHT codeQueryN_haltTouched_at fsaeadPubChalSer_t lenGuardTagOK_HT ptEncDomSer_t
  queryAfterHead_exitsHT saltPrfChalSer_t sessFlatSer_t slotOtccaChalSer_t symOpDomSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompHaltTouchedWhere CompOKGHT CompOKGHT_ret ExtOKCHaltOn
  GenCHaltTouchedWhere GenOKCHT GenOKCHT.of_genOKC GenOKCHT.toGenOKC PrimOKCHT QueryCodeOKOnHT
  blockExitsHaltTouchedWhere_of_det blockExitsHaltTouchedWhere_seq blockHaltTouchedWhere_seq
  simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedR_ops
  dynFsLWireRed dynFsLWireRedR_ops0 dynFsLWireRedR_safeAt dynFsMultiRed dynFsMultiRedAuth
  dynFsMultiRedAuthR_ops dynFsMultiRedR_ops dynFsPrgRedAuth dynFsPrgRedAuthR_ops dynFsPrgRedZero
  dynFsPrgRedZeroR_ops dynFsSlotSaltRed dynFsSlotSaltRedR_ops dynFsSlotWireRed
  dynFsSlotWireRedR_ops)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsPubCC
  dynFsPubRedR_ops dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (NDesCap clampNat clampNat_eq_self
  clampRegCode layEnc_clampNat_length_le natLeavesLt_clampNat ndesListCap ndesNatCap ndesOptCap
  ndesProdCap ndesSumCap sLayPtCap sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap
  sLayPt_desFOKN_clamp sLayPt_ndes_clamp_ok valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsLiftRest1 fsLiftRest2 fsPadIface
  fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob copyBitsFromBlob_length
  fin2PCN fsCoinQC fsCompileCodeInst fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax
  fsPrimAnsCap fsPubAnsCap fsPubCC fsPubTD fsPubTS fsPubXMax fsRatchet2StageRC fsRatchetPreBitTSer
  fsRatchetPreBitTSer_bits_inl fsRatchetPreBitTSer_bits_inr fsSlotAnsCap fsSlotCC fsWireAnsCap
  fsaeadPubQC nativeRC2 prePCN resPCN saltPrfQC serNatOKP_of_nwTSerCode slotOtccaQC wireByte66Step
  wireByte66Step_length wireBytesVec66SerCode wireBytesVec66SerCode_length wireOtccaChalSerCode
  wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (BindQueryVar0 CompSafeAt ExtCode.sumInl
  PrimOKC.toOn PrimOKCOn QueryCodeOKAt fsAdvSampCode fsCoinSampCode fsEMF fsEMF0 fsOpB fsOpB0
  genC_bind_queryOn genC_queryOn lSaltRedR_ops lWireAd66 lWireAd66_decode_encode lWireRedR_ops0
  lWireRedR_safeAt multiRedAuthR_ops multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops pubRedR_ops
  slotSaltRedR_ops slotWireRedR_ops)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI TWrPost assoc6Code assoc6Val
  assoc6Val_fsPubQLOfQ assoc6Val_fsRatchetQLOfQ assocSumCode assocSumCode_length assocSumVal
  det_keep_reg encodeListBits flatNSer flatNSer_bits fsCrOptTSer fsPubQL fsPubQLOfQ fsPubQL_adm
  fsPubQL_layEnc fsPubRTSer fsPubRTSer_bits_arm0 fsPubRTSer_bits_arm1 fsPubRTSer_bits_arm2
  fsPubRTSer_bits_arm3 fsRatchetPreTSer fsRatchetQL fsRatchetQLOfQ fsRatchetQL_adm
  fsRatchetQL_layEnc fsRatchetRTSer fsRatchetRTSer_bits_arm0 fsRatchetRTSer_bits_arm1
  fsRatchetRTSer_bits_arm2 fsRatchetRTSer_bits_arm3 fsRecvStTSer listTimeSum noWriteReg nwTSerCode
  nwTSer_serFOK nwTSerCode_length ofNSerI oneStageGameCodecCode phaseDesAssoc6Code
  phaseDesAssoc6Code_desOK phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode
  phaseDesCode_desOK phaseDesCode_length phaseDesLen singlePhaseCodecCode slotQ_adm slotQ_layEnc
  slotRTSer slotRTSer_bits_inl slotRTSer_bits_inr sumL6 sumR6 tserList tserListPre tserListStep
  tserOpt tserPrefixed tserProd tserUntaggedSum tserWordTagSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinBijR fsCoinPadIfaceR fsLiftCoin2R fsSampFn
  fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR
  slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser
  blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser
  blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser
  blockAt_rc2_res_des blockAt_rc2_res_ser coinDomCodecR coinPairCodecR coinWireAnsA desSerOKG_cdN
  desSerOKG_fin2N desSerOKG_preN desSerOKG_resN flatDesConst fsCoinPadA fsCoinQC_ok fsCovPrimAns
  fsPubG_sigma_split fsPubPadA fsSaltPadA fsSlotPadA fsWirePadA fsaeadPubQC_ok fsaeadPub_ans_layEnc
  nserProd66 padDomCodec padPairCodec padWireAnsA redQueriesIn2_liftRestRed2_isLeft
  redQueriesIn_liftRestRed_isLeft sLayPt_desFOKN_flat saltPrfG_sigma_split saltPrfQC_ok
  saltPrf_ans_layEnc slotG_sigma_split slotOtccaQC_ok slotOtcca_ans_layEnc wireBytesVec66_det
  wireG_sigma_split wireOtccaChalNSer wireOtccaChalNSer_bits wireOtccaChalSerCode_serFOK
  wireOtccaChalTSer wireOtccaQC_okAt wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsPubAnsCap
  fits_fsSlotAnsCap fits_fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij saltPrfWireBij
  slotOtccaWireBij wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (Inv1SessT Inv2SessT InvPSessT InvSessT compileComp_fsEMF97_okHT compileExpr_fsEMF0_okT fsAdvSampCode_ok35HT fsCoinSampCode_ok35HT nativeRC2_cd_touched_lt nativeRC2_fin_touched_lt nativeRC2_init_touched_lt nativeRC2_post_touched_lt nativeRC2_pre_touched_lt nativeRC2_res_touched_lt nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt sessionBankSize sessionRAMTimeMax_four_mul_lt_bankSize sessionTouched_witness_regimeA_w64)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desFOKT_assocSum
  desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT detBT_loop_sum detBT_straightN)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP SerNatPost SerNatPre
  blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des
  blockAt_stepN_ser desSerOKG_finishN desSerOKG_handleN desSerOK_initN nativeRC regLen_eq_regQ)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj sLiftOfQ_toQ_inr sLiftOfQ_toQ_ptag)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Clamped & Flat `sLayPt` Deserializers (`DesFOKNT`) and `wireOtccaChalSerCode_serFOKT` -/

section ClampedAndWireCodecs

/-- **Clamped `DesFOKNT` wrapper** around `sLayPtDesCodeCap` (delegated to
`SessionTouchedSlices34Clamp.sLayPt_desFOKNT_clamp`). -/
theorem sLayPt_desFOKNT_clamp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayPtDesCodeCap w hw capNat t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLenCap w hw capNat t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t
      (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y ∧
        Fits w bs.length ∧
        v = clampNat capNat t (adm_noTbl t ha) y) :=
  Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp.sLayPt_desFOKNT_clamp
    hw hcapNat hPt t ha M p o hb hc

/-- Monotone `tD` weakening on `DesFOKNT`. -/
theorem desFOKNT_mono_tD {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : ℕ} {inp off inLen dstR : Fin numRegs}
    {Keep : Fin numRegs → Prop} {t : Ty S} {tD tD' : ℕ → ℕ}
    {In : List Bool → t.denote → Prop}
    (h : DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In)
    (hle : ∀ bs v, In bs v → tD bs.length ≤ tD' bs.length) :
    DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD' In := by
  refine ⟨fun pre bs v hv => ?_, fun pre bs v hv => ?_⟩
  · obtain ⟨g, hg⟩ := h.1 pre bs v hv
    have hm := hle bs v hv
    exact ⟨g, block_mono hg
      (fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, fits_mono h7 (by omega)⟩)
      (fun _ _ _ _ _ ⟨r, a, b, m, q, k⟩ => ⟨r, a, b.trans (Nat.add_le_add_left hm _), m, q, k⟩) hm⟩
  · have hm := hle bs v hv
    exact (h.2 pre bs v hv).mono
      (fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, fits_mono h7 (by omega)⟩)
      (fun _ _ _ => by omega)

/-- **Flat `DesFOKNT` wrapper** around `sLayPtDesCode`: upgrades `FsSimBase.sLayPt_desFOKN_flat`
via `Native.ndes_desFOKNT` (`≤ 66 * bs.length + flatDesConst t + w + 16`). -/
theorem sLayPt_desFOKNT_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hfl : tyFlat t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (Keep : Fin numRegs → Prop)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ regX)
    (tD : ℕ → ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      66 * bs.length + flatDesConst t + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX Keep t tD In := by
  refine ⟨sLayPt_desFOKN_flat hw hPt t ha hfl M p o hb Keep hKeep tD In hIn hc, ?_⟩
  exact (ndes_desFOKNT (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p
    o hb regC regQ regT regX Keep tD In nwRegs_regC_regQ regX_ne_regHp hKeep
    (fun bs v hv => by
      obtain ⟨hbs, hvf, hbd⟩ := hIn bs v hv
      have hcost := Computational.Proofs.WordRAM.Session.FsSimBase.sLayPt_flat_cost (ℓ := ℓ)
        (Pt := Pt) hw t (adm_noTbl t ha) hfl v
      rw [← hbs] at hcost
      exact ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf, by omega⟩)
    hc).2

private theorem encode_list_cons {α : Type} [BitCodec α] (b : α) (tl : List α) :
    BitCodec.encode (b :: tl) = true :: (BitCodec.encode b ++ BitCodec.encode tl) := by
  simp [BitCodec.encode, _root_.MainSecurity.instBitCodecList.encodeList]

private theorem list_bv8_encode_length (ad : List (BitVec 8)) :
    (BitCodec.encode ad).length = 9 * ad.length + 1 := by
  induction ad with
  | nil => rfl
  | cons b tl ih =>
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      rw [encode_list_cons, List.length_cons, List.length_append, hb, ih]
      simp only [List.length_cons]; omega

private theorem list_bv8_encode_slice? :
    ∀ (ad : List (BitVec 8)) (j : ℕ) (_hj : j < ad.length) (t : ℕ) (_ht : t < 8),
      (BitCodec.encode ad)[9 * j + 1 + t]? = (BitCodec.encode ad[j])[t]?
  | [], _, hj, _, _ => nomatch hj
  | b :: tl, 0, _, t, ht => by
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      rw [encode_list_cons, show 9 * 0 + 1 + t = t + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega)]
      rfl
  | b :: tl, j + 1, hj, t, ht => by
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      have hj' : j < tl.length := by simp at hj; omega
      rw [encode_list_cons, show 9 * (j + 1) + 1 + t = (8 + (9 * j + 1 + t)) + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
      simp only [hb, Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact list_bv8_encode_slice? tl j hj' t ht

private theorem list_bv8_encode_slice (ad : List (BitVec 8)) (j : ℕ) (hj : j < ad.length)
    (t : ℕ) (ht : t < 8) :
    (BitCodec.encode ad)[9 * j + 1 + t]'(by rw [list_bv8_encode_length]; omega) =
      (BitCodec.encode ad[j])[t]'(by rw [encode_bitVec_length]; exact ht) := by
  have h := list_bv8_encode_slice? ad j hj t ht
  rw [List.getElem?_eq_getElem (by rw [list_bv8_encode_length]; omega),
      List.getElem?_eq_getElem (by rw [encode_bitVec_length]; exact ht)] at h
  exact Option.some.inj h

private def fit66Chunk (ad : List (BitVec 8)) (j : ℕ) : List Bool :=
  if h : j < ad.length then BitCodec.encode ad[j] else List.replicate 8 false

private theorem blob_len' {w : ℕ} {lenR : Fin numRegs} {m0 : ℕ → ℕ} {r0 : Fin numRegs → ℕ}
    {acc bs new : List Bool} {hb hp x k : ℕ} {c : RAMCfg numRegs}
    (h13 : 13 ≤ lenR.val) (hW : WrInv w lenR m0 r0 acc new k c)
    (hBl : BlobAt w m0 hb hp x bs) (hpC : hp ≤ r0 rC)
    (hFx : Fits w x) (hN : c.data.regs rN = x + 1) :
    SafeAll w blobLen c ∧ WrInv w lenR m0 r0 acc new k (execs blobLen c) ∧
    (execs blobLen c).data.regs rD = bs.length ∧
    ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := by
  have hBl3 := hBl.2.2.1
  have hx : c.data.mem x = bs.length := by
    rw [hW.mem, writeWords_below _ _ _ (by omega)]; exact hBl.1
  have hr : ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := fun i hi => by
    simp [blobLen, exec, hi]
  refine ⟨?_, hW.congr h13 (by simp [blobLen, exec]) (fun i _ _ _ h4 _ _ => hr i h4), ?_, hr⟩
  · simp only [blobLen, SafeAll, Safe, RAMBinOp.eval, hN, hW.pre.one, Nat.add_sub_cancel, and_true]
    exact hFx
  · simp [blobLen, exec, RAMBinOp.eval, hN, hW.pre.one, hx]

/-- `BlockTouched` for unrolled `copyBitsFromBlob lenR n`. -/
private theorem copyBitsFromBlob_detBT_uniform {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : ℕ → ℕ) (r0 : Fin numRegs → ℕ) (hb hp x : ℕ) (bs : List Bool)
    (hBl : BlobAt w m0 hb hp x bs) (hpC : hp ≤ r0 rC) (hF : Fits w (x + 595))
    (acc : List Bool) (B₀ : ℕ) :
    ∀ (n oS : ℕ), BlockAt p oS (copyBitsFromBlob lenR n oS) →
      ∀ (sb : ℕ) (_hsb : sb + n ≤ bs.length) (_hsb594 : sb + n ≤ 594)
        (chunk : List Bool) (_hcL : chunk.length = n)
        (_hch : ∀ t (ht : t < n), bs[sb + t]'(by omega) = chunk[t]'(by omega))
        (new : List Bool) (rem iVal : ℕ)
        (_hCeil : r0 rC + wordsFor w (acc.length + new.length + n) ≤ B₀),
        ∃ gN, DetBT (spec := spec) w M p oS (19 * n)
          (fun c => WrInv w lenR m0 r0 acc new (n + rem) c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
          gN
          (fun _ c' => WrInv w lenR m0 r0 acc (new ++ chunk) rem c' ∧
            c'.data.regs rN = x + 1 ∧ c'.data.regs rSB = sb + n ∧ c'.data.regs rI = iVal)
          (19 * n) (fun _ => B₀)
  | 0, oS, hb0, sb, _, _, chunk, hcL, _, new, rem, iVal, _ => by
      rcases chunk with _ | ⟨_, _⟩
      · refine ⟨id, ?_⟩
        have h0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p) [] oS 0
          (Pre := fun c => WrInv w lenR m0 r0 acc new rem c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
          (B := fun _ => B₀) hb0 (fun _ _ => trivial) (fun _ _ => trivial) rfl
        exact h0.mono (fun _ h => by simpa using h)
          (fun _ _ ⟨hW, hN, hSB, hI⟩ _ => ⟨by simpa using hW, hN, by simpa using hSB, hI⟩)
          (fun _ _ _ => le_rfl) le_rfl
      · exact nomatch hcL
  | m + 1, oS, hbS, sb, hsb, hsb594, chunk, hcL, hch, new, rem, iVal, hCeil => by
      rcases chunk with _ | ⟨b0, tl⟩
      · exact nomatch hcL
      · have htlL : tl.length = m := by simp at hcL; omega
        have hsb0 : sb < bs.length := by omega
        have hb0_eq : bs[sb]'hsb0 = b0 := by simpa using hch 0 (by omega)
        have hbS' : BlockAt p oS ((rdBit rN rSB ++ putBit rC lenR false (oS + 8)) ++
            copyBitsFromBlob lenR m (oS + 19)) := by
          simpa [copyBitsFromBlob, List.append_assoc] using hbS
        obtain ⟨hb1, hbRest⟩ := blockAt_app hbS'
          (by simp [rdBit, putBit_length] : (rdBit rN rSB ++ putBit rC lenR false (oS + 8)).length = 19)
        obtain ⟨hbRd, hbPut⟩ := blockAt_app hb1 (rfl : (rdBit rN rSB).length = 8)
        obtain ⟨gP, hP⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (oS + 8)
          hbPut
        have hP' := DetBT.len_eq hP (by simp [putBit_length] : _ = 11)
        have hRdF : ∀ c, WrInv w lenR m0 r0 acc new (m + 1 + rem) c →
            c.data.regs rN = x + 1 → c.data.regs rSB = sb → c.data.regs rI = iVal →
            SafeAll w (rdBit rN rSB) c ∧
            InstrsTouchedBelow B₀ (rdBit rN rSB) c ∧
            WrInv w lenR m0 r0 acc new ((m + rem) + 1) (execs (rdBit rN rSB) c) ∧
            (execs (rdBit rN rSB) c).data.regs rT = (if b0 then 1 else 0) ∧
            (execs (rdBit rN rSB) c).data.regs rN = x + 1 ∧
            (execs (rdBit rN rSB) c).data.regs rSB = sb + 1 ∧
            (execs (rdBit rN rSB) c).data.regs rI = iVal := by
          intro c hW hN hSB hI
          obtain ⟨hM, hT, hSB', hR⟩ := rdBitN_data c hW.pre.one hW.pre.wr
          have hbits := (bitsAt_zero_iff hw m0 (x + 1) bs).mpr hBl.2.2.2
          have e1 := hbits sb hsb0
          simp only [Nat.zero_add] at e1
          have hlt := wordsFor_lt hw hsb0
          have hBl3 := hBl.2.2.1
          have hmem : c.data.mem (x + 1 + sb / w) = m0 (x + 1 + sb / w) := by
            rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
          have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit
              (c.data.regs rSB % w) = b0 := by
            rw [hN, hSB, hmem, e1, hb0_eq]
          exact ⟨rdBitN_safe c hw hW.pre.one hW.pre.wr
              (by rw [hN, hSB]; exact fits_mono hF (by omega)),
            rdBit_instrsTouchedBelow_rN hW.pre.wr (by rw [hN, hSB]; omega),
            (hW.congr h13 hM (fun i a b1 _ _ _ d => hR i a b1 d)).mono (by omega),
            by rw [hT, e2],
            by rw [hR rN (by decide) (by decide) (by decide), hN],
            by rw [hSB', hSB],
            by rw [hR rI (by decide) (by decide) (by decide), hI]⟩
        have h1 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) oS 8
          (Pre := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
          (B := fun _ => B₀) hbRd
          (fun c ⟨hW, hN, hSB, hI⟩ => (hRdF c hW hN hSB hI).1)
          (fun c ⟨hW, hN, hSB, hI⟩ => (hRdF c hW hN hSB hI).2.1) rfl
        have h1' : DetBT (spec := spec) w M p oS 8
            (fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧
              c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
            (execs (rdBit rN rSB)) (fun c c' => c' = execs (rdBit rN rSB) c) 8 (fun _ => B₀) :=
          h1.mono (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
        have h12 := detBT_seq h1' hP'
          (fun c _ ⟨hW, hN, hSB, hI⟩ rfl => by
            obtain ⟨-, -, hW1, hT1, -⟩ := hRdF c hW hN hSB hI
            exact ⟨m0, r0, acc, new, m + rem, b0, hW1, hT1⟩)
          (fun _ _ _ => le_rfl)
          (fun c _ ⟨hW, hN, hSB, hI⟩ rfl => by
            obtain ⟨-, -, hW1, -⟩ := hRdF c hW hN hSB hI
            have hrC := hW1.frame rC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (lenR_ne h13 (by decide)).symm
            rw [hrC, hW1.pre.len, List.length_append]
            have hwf : wordsFor w ((acc.length + new.length) + 1) ≤
                wordsFor w (acc.length + new.length + (m + 1)) :=
              wordsFor_mono (by omega)
            omega)
        obtain ⟨gM, hgM⟩ := copyBitsFromBlob_detBT_uniform (spec := spec) (M := M) (p := p)
          hw lenR h13 m0 r0 hb hp x bs hBl hpC hF
          acc B₀ m (oS + 19) hbRest (sb + 1) (by omega) (by omega) tl htlL
          (fun t ht => by
            have := hch (t + 1) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 t] using this)
          (new ++ [b0]) rem iVal
          (by
            have heq : acc.length + (new ++ [b0]).length + m = acc.length + new.length + (m + 1) := by
              simp only [List.length_append, List.length_singleton]; omega
            rw [heq]; exact hCeil)
        have hdAll := detBT_seq (DetBT.len_eq h12 (by omega : 8 + 11 = 19)) hgM
          (fun c _ ⟨hW, hN, hSB, hI⟩ ⟨rfl, hq2⟩ => by
            obtain ⟨-, -, hW1, hT1, hN1, hSB1, hI1⟩ := hRdF c hW hN hSB hI
            obtain ⟨hW2, hR2⟩ := hq2 m0 r0 acc new (m + rem) b0 hW1 hT1
            exact ⟨hW2,
              (hR2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hN1,
              (hR2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hSB1,
              (hR2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hI1⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, DetBT.len_eq (hdAll.mono (fun _ h => h)
          (fun _ _ _ ⟨_, hWM, hNM, hSBM, hIM⟩ =>
            ⟨hWM.new_eq (by simp [List.append_assoc]), hNM, by omega, hIM⟩)
          (fun _ _ _ => le_rfl) (by omega)) (by omega)⟩

private def Wire66InvFS (w : ℕ) (lenR : Fin numRegs) (m0 : ℕ → ℕ) (r0 : Fin numRegs → ℕ)
    (acc : List Bool) (ad : List (BitVec 8)) (x k : ℕ) (c : RAMCfg numRegs) : Prop :=
  let j := 66 - k
  k ≤ 66 ∧
  c.data.regs rI = k ∧
  c.data.regs rN = x + 1 ∧
  c.data.regs rSB = 9 * min j ad.length ∧
  WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 * k) c

private theorem fit66Prefix_length (ad : List (BitVec 8)) :
    ∀ j, ((List.range j).flatMap (fit66Chunk ad)).length = 8 * j
  | 0 => rfl
  | j + 1 => by
      have hch : (fit66Chunk ad j).length = 8 := by
        unfold fit66Chunk; split_ifs with h
        · exact encode_bitVec_length ad[j]
        · simp
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        fit66Prefix_length ad j, hch]; ring

/-- `BlockTouched` for `wireBytesVec66SerCode π lenR` (`528` bits emitted). -/
theorem wireBytesVec66_blockTouched {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H R : ℕ)
    (ad : (B 66).denote) (acc : List Bool) (m : ℕ) (hm : 593 ≤ m)
    (hc : BlockAt p o (wireBytesVec66SerCode π lenR o)) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + 261)
      (NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + 528)) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc (rfl : (navCode π).length = (navCode π).length)
  have hrest' : BlockAt p (o + (navCode π).length)
      ([RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66] ++
        loopC (.eq rI rZ) (o + (navCode π).length + 4) (wireByte66Step lenR)) := by
    simpa [wireBytesVec66SerCode, List.append_assoc] using hrest
  obtain ⟨hPro, hLoop⟩ := blockAt_app hrest'
    (rfl : ([RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66]).length = 4)
  obtain ⟨hbr, hjmp, hBody⟩ := loopC_parts hLoop
  set oB := (o + (navCode π).length) + 4 + 1
  have h0 : BlockAt p oB ((blobLen ++ [.bin .add rX rSB rONE]) ++
      (iteC (.lt rX rD) (oB + 3)
        (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
        (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1)) ++
       [.bin .sub rI rI rONE])) := by
    simpa [wireByte66Step, oB, List.append_assoc] using hBody
  obtain ⟨hHead, hRest1⟩ := blockAt_app h0
    (rfl : (blobLen ++ [RAMInstr.bin .add rX rSB rONE]).length = 3)
  obtain ⟨hBlB, hAddX⟩ := blockAt_app hHead (rfl : blobLen.length = 2)
  have hIteLen : (iteC (.lt rX rD) (oB + 3)
      (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
      (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1))).length = 251 := by
    simp [iteC, wrConstSeq_length, copyBitsFromBlob_length]
  obtain ⟨hIte, hSubI⟩ := blockAt_app hRest1 hIteLen
  change BlockAt p (oB + 3) (iteC (.lt rX rD) (oB + 3)
      (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
      (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1))) at hIte
  obtain ⟨hbrI, hjmpI, hElse, hThen⟩ := iteC_parts (p := p) hIte
  have hELen : (wrConstSeq lenR (List.replicate 8 false) (oB + 3 + 1)).length = 96 := by
    simp [wrConstSeq_length]
  rw [hELen] at hbrI hjmpI hThen
  have hTLen : (RAMInstr.bin .add rSB rSB rONE ::
      copyBitsFromBlob lenR 8 (oB + 3 + 96 + 2 + 1)).length = 153 := by
    simp [copyBitsFromBlob_length]
  rw [hTLen] at hjmpI
  obtain ⟨hAddSB, hCopy8⟩ := blockAt_app
    (show BlockAt p (oB + 3 + 96 + 2) ([RAMInstr.bin .add rSB rSB rONE] ++
      copyBitsFromBlob lenR 8 (oB + 3 + 96 + 2 + 1)) from hThen)
    (rfl : ([RAMInstr.bin .add rSB rSB rONE]).length = 1)
  have hRestEx : ∃ g, DetBT (spec := spec) w M p (o + (navCode π).length) 261
      (fun c => NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      g (fun _ _ => True) 13337
      (fun c => c.data.regs rC + wordsFor w (acc.length + 528)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hNP0, hX0⟩ => ?_)
    have hNP : NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc 593 c0 := hNP0.mono hm
    set m0 := c0.data.mem
    set r0 := c0.data.regs
    set x := c0.data.regs rX
    set B₀ := r0 rC + wordsFor w (acc.length + 528) with hB₀
    have hx_eq : x = r0 rX := rfl
    have hrC0 : c0.data.regs rC = r0 rC := rfl
    obtain ⟨_, _, hBl0⟩ := hNP.repr
    rw [← hX0] at hBl0
    have hae : aEnc ℓ Pt (.bytes 66) ad = BitCodec.encode ad := rfl
    rw [hae] at hBl0
    have hpC : H ≤ r0 rC := hNP.hpLeC
    have hEncLen : (BitCodec.encode ad).length = 9 * ad.length + 1 := list_bv8_encode_length ad
    have hwf1 : 1 ≤ wordsFor w (BitCodec.encode ad).length := by
      have h0lt : 0 < (BitCodec.encode ad).length := by rw [hEncLen]; omega
      have hlt := wordsFor_lt hw h0lt
      rw [Nat.zero_div] at hlt; omega
    have hF : Fits w (x + 595) :=
      fits_mono hNP.wrPre.fit (by have := hBl0.2.2.1; have := hpC; omega)
    have zeroLoopBT : ∀ (n oZ : ℕ), BlockAt p oZ (wrConstSeq lenR (List.replicate n false) oZ) →
        ∀ (new : List Bool) (rem iVal sbVal : ℕ)
          (_hCeilZ : r0 rC + wordsFor w (acc.length + new.length + n) ≤ B₀),
          ∃ gZ, DetBT (spec := spec) w M p oZ (12 * n)
            (fun c => WrInv w lenR m0 r0 acc new (n + rem) c ∧
              c.data.regs rN = x + 1 ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
            gZ
            (fun _ c' => WrInv w lenR m0 r0 acc (new ++ List.replicate n false) rem c' ∧
              c'.data.regs rN = x + 1 ∧ c'.data.regs rSB = sbVal ∧ c'.data.regs rI = iVal)
            (12 * n) (fun _ => B₀) := by
      intro n
      induction n with
      | zero =>
          intro oZ hb0 new rem iVal sbVal _
          refine ⟨id, ?_⟩
          have h0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p) [] oZ 0
            (Pre := fun c => WrInv w lenR m0 r0 acc new rem c ∧
              c.data.regs rN = x + 1 ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
            (B := fun _ => B₀) hb0 (fun _ _ => trivial) (fun _ _ => trivial) rfl
          exact h0.mono (fun _ h => by simpa using h)
            (fun _ _ ⟨hW, hN, hSB, hI⟩ _ => ⟨by simpa using hW, hN, hSB, hI⟩)
            (fun _ _ _ => le_rfl) le_rfl
      | succ m ih =>
          intro oZ hbZ new rem iVal sbVal hCeilZ
          have hbZ' : BlockAt p oZ (([RAMInstr.copy rT rZ] ++ putBit rC lenR false (oZ + 1)) ++
              wrConstSeq lenR (List.replicate m false) (oZ + 12)) := by
            dsimp only [List.replicate, wrConstSeq, wrConst] at hbZ
            simpa only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
              List.append_assoc] using hbZ
          obtain ⟨hb1, hbRest⟩ := blockAt_app hbZ'
            (by simp [putBit_length] :
              ([RAMInstr.copy rT rZ] ++ putBit rC lenR false (oZ + 1)).length = 12)
          obtain ⟨hbCp, hbPut⟩ := blockAt_app hb1 (rfl : ([RAMInstr.copy rT rZ]).length = 1)
          obtain ⟨gP, hP⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (oZ + 1)
            hbPut
          have hP' := DetBT.len_eq hP (by simp [putBit_length] : _ = 11)
          have hCp0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
            [RAMInstr.copy rT rZ] oZ 1
            (Pre := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧
              c.data.regs rN = x + 1 ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
            (B := fun _ => B₀) hbCp
            (fun _ _ => by simp [SafeAll, Safe])
            (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
          have hCp : DetBT (spec := spec) w M p oZ 1
              (fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧
                c.data.regs rN = x + 1 ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
              (execs [RAMInstr.copy rT rZ])
              (fun c c' => c' = execs [RAMInstr.copy rT rZ] c) 1 (fun _ => B₀) :=
            hCp0.mono (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
          have h12 := detBT_seq hCp hP'
            (fun c _ ⟨hW, _, _, _⟩ _ =>
              ⟨m0, r0, acc, new, m + rem, false,
                (WrInv.set (c' := execs [RAMInstr.copy rT rZ] c) h13 hW rT
                  (Or.inr (Or.inl rfl)) (c.data.regs rZ) rfl).mono (by omega),
                by simp [exec, RAMData.set, hW.pre.zero]⟩)
            (fun _ _ _ => le_rfl)
            (fun c _ ⟨hW, _, _, _⟩ _ => by
              have hW1 := (WrInv.set (c' := execs [RAMInstr.copy rT rZ] c) h13 hW rT
                (Or.inr (Or.inl rfl)) (c.data.regs rZ) rfl).mono (k' := (m + rem) + 1) (by omega)
              have hrC := hW1.frame rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (lenR_ne h13 (by decide)).symm
              rw [hrC, hW1.pre.len, List.length_append]
              have hwf : wordsFor w ((acc.length + new.length) + 1) ≤
                  wordsFor w (acc.length + new.length + (m + 1)) :=
                wordsFor_mono (by omega)
              omega)
          obtain ⟨gM, hgM⟩ := ih (oZ + 12) hbRest (new ++ [false]) rem iVal sbVal (by
            have heq : acc.length + (new ++ [false]).length + m =
                acc.length + new.length + (m + 1) := by
              simp only [List.length_append, List.length_singleton]; omega
            rw [heq]; exact hCeilZ)
          have hdAll := detBT_seq (DetBT.len_eq h12 (by omega : 1 + 11 = 12)) hgM
            (fun c _ ⟨hW, hN, hSB, hI⟩ ⟨_, hq2⟩ => by
              have hW1 := (WrInv.set (c' := execs [RAMInstr.copy rT rZ] c) h13 hW rT
                (Or.inr (Or.inl rfl)) (c.data.regs rZ) rfl).mono (k' := (m + rem) + 1) (by omega)
              have hT1 : (execs [RAMInstr.copy rT rZ] c).data.regs rT = 0 := by
                simp [exec, RAMData.set, hW.pre.zero]
              obtain ⟨hW2, hR2⟩ := hq2 m0 r0 acc new (m + rem) false hW1 hT1
              exact ⟨hW2,
                (hR2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hN,
                (hR2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hSB,
                (hR2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hI⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          refine ⟨_, DetBT.len_eq (hdAll.mono (fun _ h => h)
            (fun _ _ _ ⟨_, hWM, hNM, hSBM, hIM⟩ => ?_)
            (fun _ _ _ => le_rfl) (by omega)) (by omega)⟩
          have hrep : [false] ++ List.replicate m false = List.replicate (m + 1) false := rfl
          exact ⟨hWM.new_eq (by rw [List.append_assoc, hrep]), hNM, hSBM, hIM⟩
    have hBodyBT : ∀ k, ∃ gBk, DetBT (spec := spec) w M p oB (wireByte66Step lenR oB).length
        (Wire66InvFS w lenR m0 r0 acc ad x (k + 1)) gBk
        (fun _ c' => Wire66InvFS w lenR m0 r0 acc ad x k c') 200 (fun _ => B₀) := by
      intro k
      by_cases hk : k + 1 ≤ 66
      swap
      · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p)
          oB (wireByte66Step lenR oB).length 200 id (fun _ _ => False) (fun _ => B₀)).mono
          (fun _ h => hk h.1) (fun _ _ h _ => (hk h.1).elim) (fun _ _ h => (hk h.1).elim) le_rfl⟩
      set j := 66 - (k + 1)
      have hj66 : 66 - k = j + 1 := by omega
      have hj65 : j ≤ 65 := by omega
      have hPreLen : ((List.range j).flatMap (fit66Chunk ad)).length = 8 * j := fit66Prefix_length ad j
      have hPreStep : ∀ c, Wire66InvFS w lenR m0 r0 acc ad x (k + 1) c →
          SafeAll w blobLen c ∧ InstrsTouchedBelow B₀ blobLen c ∧
          SafeAll w [RAMInstr.bin .add rX rSB rONE] (execs blobLen c) ∧
          let c2 := execs [RAMInstr.bin .add rX rSB rONE] (execs blobLen c)
          WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 * (k + 1)) c2 ∧
          c2.data.regs rI = k + 1 ∧ c2.data.regs rN = x + 1 ∧
          c2.data.regs rSB = 9 * min j ad.length ∧
          c2.data.regs rD = 9 * ad.length + 1 ∧
          c2.data.regs rX = 9 * min j ad.length + 1 := by
        intro c ⟨_, hI, hN, hSB, hW⟩
        have hbl := blob_len' h13 hW (hx_eq ▸ hBl0) hpC (fits_mono hF (by omega)) (hx_eq ▸ hN)
        have hSB1 : (execs blobLen c).data.regs rSB = 9 * min j ad.length := by
          rw [hbl.2.2.2 rSB (by decide), hSB]
        have hONE1 : (execs blobLen c).data.regs rONE = 1 := hbl.2.1.pre.one
        have hle : 9 * min j ad.length + 1 ≤ 586 := by have := Nat.min_le_left j ad.length; omega
        have hsafeX : SafeAll w [RAMInstr.bin .add rX rSB rONE] (execs blobLen c) := by
          have hfX : Fits w ((execs blobLen c).data.regs rSB + (execs blobLen c).data.regs rONE) := by
            rw [hSB1, hONE1]; exact fits_mono hF (by omega)
          simp [SafeAll, Safe, RAMBinOp.eval, hfX]
        have htchBl : InstrsTouchedBelow B₀ blobLen c := by
          have hxH : x < H := by have := hBl0.2.2.1; omega
          simp +decide [blobLen, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, hN, hW.pre.one]
          simp only [hB₀]; have := hpC; omega
        let c2 := execs [RAMInstr.bin .add rX rSB rONE] (execs blobLen c)
        have hW2 := WrInv.set (c' := c2) h13 hbl.2.1 rX (Or.inl rfl) _ rfl
        refine ⟨hbl.1, htchBl, hsafeX, hW2,
          by simp [exec, RAMData.set, hbl.2.2.2 rI (by decide), hI],
          by simp [exec, RAMData.set, hbl.2.2.2 rN (by decide), hN],
          by simp [exec, RAMData.set, hSB1],
          by simp [exec, RAMData.set, hbl.2.2.1, hEncLen],
          by simp [exec, RAMData.set, RAMBinOp.eval, hSB1, hONE1]⟩
      have hHead1 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p) blobLen oB 2
        (Pre := Wire66InvFS w lenR m0 r0 acc ad x (k + 1)) (B := fun _ => B₀) hBlB
        (fun c hc' => (hPreStep c hc').1) (fun c hc' => (hPreStep c hc').2.1) rfl
      have hHead1' : DetBT (spec := spec) w M p oB 2
          (Wire66InvFS w lenR m0 r0 acc ad x (k + 1)) (execs blobLen)
          (fun c c1 => Wire66InvFS w lenR m0 r0 acc ad x (k + 1) c ∧ c1 = execs blobLen c)
          2 (fun _ => B₀) :=
        hHead1.mono (fun _ h => h) (fun _ _ h _ => ⟨h, rfl⟩) (fun _ _ _ => le_rfl) le_rfl
      have hHead2 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .add rX rSB rONE] (oB + 2) 1
        (Pre := fun c1 => ∃ d0, Wire66InvFS w lenR m0 r0 acc ad x (k + 1) d0 ∧ c1 = execs blobLen d0)
        (B := fun _ => B₀) hAddX
        (fun _ ⟨d0, hd0, e1⟩ => e1 ▸ (hPreStep d0 hd0).2.2.1)
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
      have hHead2' : DetBT (spec := spec) w M p (oB + 2) 1
          (fun c1 => ∃ d0, Wire66InvFS w lenR m0 r0 acc ad x (k + 1) d0 ∧ c1 = execs blobLen d0)
          (execs [RAMInstr.bin .add rX rSB rONE])
          (fun c1 c2 => c2 = execs [RAMInstr.bin .add rX rSB rONE] c1) 1 (fun _ => B₀) :=
        hHead2.mono (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
      have hHead12 := DetBT.len_eq
        (detBT_seq hHead1' hHead2' (fun c _ _ ⟨hc', e1⟩ => ⟨c, hc', e1⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
        (by omega : 2 + 1 = 3)
      let MidPre : RAMCfg numRegs → Prop := fun c2 =>
        WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 + 8 * k) c2 ∧
        c2.data.regs rI = k + 1 ∧ c2.data.regs rN = x + 1 ∧
        c2.data.regs rSB = 9 * min j ad.length ∧
        c2.data.regs rD = 9 * ad.length + 1 ∧ c2.data.regs rX = 9 * min j ad.length + 1
      let MidPost : RAMCfg numRegs → Prop := fun c3 =>
        WrInv w lenR m0 r0 acc ((List.range (j + 1)).flatMap (fit66Chunk ad)) (8 * k) c3 ∧
        c3.data.regs rI = k + 1 ∧ c3.data.regs rN = x + 1 ∧
        c3.data.regs rSB = 9 * min (j + 1) ad.length
      have hBranch : ∃ gIte, DetBT (spec := spec) w M p (oB + 3) 251 MidPre gIte
          (fun _ c3 => MidPost c3) 160 (fun _ => B₀) := by
        by_cases hja : j < ad.length
        · have hmin0 : min j ad.length = j := Nat.min_eq_left (by omega)
          have hmin1 : min (j + 1) ad.length = j + 1 := Nat.min_eq_left (by omega)
          have hch_eq : fit66Chunk ad j = BitCodec.encode ad[j] := by simp [fit66Chunk, hja]
          have hAddSB0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
            [RAMInstr.bin .add rSB rSB rONE] (oB + 3 + 96 + 2) 1
            (Pre := MidPre) (B := fun _ => B₀) hAddSB
            (fun d ⟨hW, _, _, hSB, _, _⟩ => by
              have hfSB : Fits w (d.data.regs rSB + d.data.regs rONE) := by
                rw [hSB, hmin0, hW.pre.one]; exact fits_mono hF (by omega)
              simp [SafeAll, Safe, RAMBinOp.eval, hfSB])
            (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
          have hAddSB' : DetBT (spec := spec) w M p (oB + 3 + 96 + 2) 1 MidPre
              (execs [RAMInstr.bin .add rSB rSB rONE])
              (fun d d' => d' = execs [RAMInstr.bin .add rSB rSB rONE] d) 1 (fun _ => B₀) :=
            hAddSB0.mono (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
          obtain ⟨gC, hgC⟩ := copyBitsFromBlob_detBT_uniform (spec := spec) (M := M) (p := p)
            hw lenR h13 m0 r0 hb H x (BitCodec.encode ad) (hx_eq ▸ hBl0) hpC (hx_eq ▸ hF) acc B₀ 8
            (oB + 3 + 96 + 2 + 1) hCopy8 (9 * j + 1) (by rw [hEncLen]; omega) (by omega)
            (BitCodec.encode ad[j]) (encode_bitVec_length ad[j])
            (fun t ht => list_bv8_encode_slice ad j hja t ht)
            ((List.range j).flatMap (fit66Chunk ad)) (8 * k) (k + 1)
            (by rw [hPreLen]; simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
          have hThenD := DetBT.len_eq
            (detBT_seq hAddSB' hgC
              (fun d d' ⟨hW, hI, hN, hSB, _, _⟩ hd' => hd' ▸
                ⟨WrInv.set (c' := execs [RAMInstr.bin .add rSB rSB rONE] d) h13 hW rSB
                   (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                   (d.data.regs rSB + d.data.regs rONE) rfl,
                 by simp [exec, RAMData.set, hN, hx_eq],
                 by simp [exec, RAMData.set, RAMBinOp.eval, hSB, hmin0, hW.pre.one],
                 by simp [exec, RAMData.set, hI]⟩)
              (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
            (by omega : 1 + 19 * 8 = 153)
          have hIteT := DetBT.len_eq
            (detBT_ite_true (.lt rX rD) (le := 96) (Pre := MidPre) (B := fun _ => B₀)
              hbrI hjmpI hThenD
              (fun d _ ⟨_, _, _, _, hD, hX⟩ => by simp [condHolds, hX, hD, hmin0]; omega)
              (fun d _ ⟨hW, hI, hN, hSB, hD, hX⟩ =>
                ⟨⟨wrPre_goto _ hW.pre, hW.mem, hW.frame⟩, hI, hN, hSB, hD, hX⟩)
              (fun _ _ _ => le_rfl))
            (by omega : 96 + 2 + 153 = 251)
          refine ⟨_, hIteT.mono (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by omega)⟩
          rintro _ _ _ ⟨_, hWC, hNC, hSBC, hIC⟩
          refine ⟨?_, hIC, ?_, ?_⟩
          · refine hWC.new_eq ?_
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hch_eq]
          · simpa [hx_eq] using hNC
          · rw [hmin1]; omega
        · have hmin0 : min j ad.length = ad.length := Nat.min_eq_right (by omega)
          have hmin1 : min (j + 1) ad.length = ad.length := Nat.min_eq_right (by omega)
          have hch_eq : fit66Chunk ad j = List.replicate 8 false := by simp [fit66Chunk, hja]
          obtain ⟨gZ, hgZ0⟩ := zeroLoopBT 8 (oB + 3 + 1) hElse
            ((List.range j).flatMap (fit66Chunk ad)) (8 * k) (k + 1) (9 * ad.length)
            (by rw [hPreLen]; simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
          have hgZ : DetBT (spec := spec) w M p (oB + 3 + 1) 96
              (fun d => WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 + 8 * k) d ∧
                d.data.regs rN = x + 1 ∧ d.data.regs rSB = 9 * ad.length ∧ d.data.regs rI = k + 1)
              gZ
              (fun _ d' => WrInv w lenR m0 r0 acc
                  ((List.range j).flatMap (fit66Chunk ad) ++ List.replicate 8 false) (8 * k) d' ∧
                d'.data.regs rN = x + 1 ∧ d'.data.regs rSB = 9 * ad.length ∧ d'.data.regs rI = k + 1)
              96 (fun _ => B₀) :=
            DetBT.len_eq hgZ0 (by decide : 12 * 8 = 96)
          have hIteF := DetBT.len_eq
            (detBT_ite_false (.lt rX rD) (lt := 153) (Pre := MidPre) (B := fun _ => B₀)
              hbrI hjmpI hgZ
              (fun d _ ⟨_, _, _, _, hD, hX⟩ => by simp [condHolds, hX, hD, hmin0])
              (fun d _ ⟨hW, hI, hN, hSB, _, _⟩ =>
                ⟨⟨wrPre_goto _ hW.pre, hW.mem, hW.frame⟩, hN, by simpa [hmin0] using hSB, hI⟩)
              (fun _ _ _ => le_rfl))
            (by omega : 96 + 2 + 153 = 251)
          refine ⟨_, hIteF.mono (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by omega)⟩
          rintro _ _ _ ⟨hWC, hNC, hSBC, hIC⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine (WrInv.mk (wrPre_goto _ hWC.pre) hWC.mem hWC.frame).new_eq ?_
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hch_eq]
          · simpa [goto_data] using hIC
          · simpa [goto_data] using hNC
          · simpa [goto_data, hmin1] using hSBC
      obtain ⟨gIte, hBranch'⟩ := hBranch
      have hSubI' : BlockAt p (oB + 3 + 251) [RAMInstr.bin .sub rI rI rONE] :=
        blockAt_cast _ hSubI (by simp [blobLen])
      have hSub0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .sub rI rI rONE] (oB + 3 + 251) 1 (Pre := MidPost) (B := fun _ => B₀)
        hSubI'
        (fun c3 ⟨hW, hI, _, _⟩ => by
          have hfI : Fits w k := fits_mono hF (by omega)
          simp [SafeAll, Safe, RAMBinOp.eval, hI, hW.pre.one, hfI])
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
      have hSubD : DetBT (spec := spec) w M p (oB + 3 + 251) 1 MidPost
          (execs [RAMInstr.bin .sub rI rI rONE])
          (fun c3 c4 => c4 = execs [RAMInstr.bin .sub rI rI rONE] c3) 1 (fun _ => B₀) :=
        hSub0.mono (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
      have h12 := detBT_seq hHead12 hBranch'
        (fun c _ _ ⟨⟨hc', _⟩, _⟩ => by
          obtain ⟨_, _, _, hW2, hI2, hN2, hSB2, hD2, hX2⟩ := hPreStep c hc'
          exact ⟨hW2.mono (by omega), hI2, hN2, hSB2, hD2, hX2⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have h123 := detBT_seq (DetBT.len_eq h12 (by omega : 3 + 251 = 254)) hSubD
        (fun _ _ _ ⟨_, hM⟩ => hM)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      refine ⟨_, DetBT.len_eq (h123.mono (fun _ h => h)
        (fun c _ _ ⟨⟨_, hW3, hI3, hN3, hSB3⟩, _⟩ => ?_)
        (fun _ _ _ => le_rfl) (by omega))
        (by simp [wireByte66Step_length])⟩
      set c3 := gIte (execs [RAMInstr.bin .add rX rSB rONE] (execs blobLen c))
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · show (execs [RAMInstr.bin .sub rI rI rONE] c3).data.regs rI = k
        simp only [execs, exec, RAMData.set, Function.update_self, RAMBinOp.eval, hI3, hW3.pre.one]
        omega
      · show (execs [RAMInstr.bin .sub rI rI rONE] c3).data.regs rN = x + 1
        simp only [execs, exec, RAMData.set]; rw [Function.update_of_ne (by decide)]; exact hN3
      · show (execs [RAMInstr.bin .sub rI rI rONE] c3).data.regs rSB = 9 * min (66 - k) ad.length
        simp only [execs, exec, RAMData.set]; rw [Function.update_of_ne (by decide), hj66]; exact hSB3
      · rw [hj66]
        exact WrInv.set (c' := execs [RAMInstr.bin .sub rI rI rONE] c3) h13 hW3 rI
          (Or.inr (Or.inr (Or.inl rfl))) _ rfl
    obtain ⟨_, hL⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 200)
      (.eq rI rZ) (Wire66InvFS w lenR m0 r0 acc ad x) (fun c => c.data.regs rI) B₀ hbr hjmp
      (fun _ _ pc' ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, h3, h4, ⟨wrPre_goto pc' h5.pre, h5.mem, h5.frame⟩⟩)
      (fun _ _ ⟨_, hI0, _, _, h5⟩ => by simp [condHolds, hI0, h5.pre.zero])
      (fun _ _ _ ⟨_, hIS, _, _, h5⟩ => by simp [condHolds, hIS, h5.pre.zero])
      (fun _ _ h => h.2.1)
      hBodyBT 66
    have hA0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66]
      (o + (navCode π).length) 4 (Pre := fun c => c = c0) (B := fun _ => B₀) hPro
      (fun c ec => by
        subst c
        have hf66 : Fits w 66 := fits_mono hNP.wrPre.fit (by omega)
        have hf0 : Fits w 0 := fits_of_le_w (Nat.zero_le w)
        have hfx1 : Fits w (c0.data.regs rX + 1) := fits_mono hF (by omega)
        simp [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, hNP.wrPre.one, hfx1, hf0, hf66])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
    have hA : DetBT (spec := spec) w M p (o + (navCode π).length) 4
        (fun c => c = c0)
        (execs [RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66])
        (fun _ c' => c' = execs
          [RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66] c0)
        4 (fun _ => B₀) :=
      hA0.mono (fun _ e => e) (fun d _ ed _ => by subst d; rfl) (fun _ _ _ => le_rfl) le_rfl
    have hAL := detBT_seq hA hL
      (fun d _ ed _ => by
        subst d
        refine ⟨le_rfl, by simp [exec, RAMData.set],
          by simp [exec, RAMData.set, RAMBinOp.eval, hNP.wrPre.one, x],
          by simp [exec, RAMData.set], ?_⟩
        refine (wrInv_init (wrPre_mono hNP.wrPre (by omega : 8 * 66 ≤ 593))).congr h13
          (by simp [exec, RAMData.set]) (fun i _ _ h3 _ h5 h6 => ?_)
        simp [exec, RAMData.set, h3, h5, h6])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hlt66 : loopT (fun _ => 200) 66 = 13333 := by decide
    exact ⟨_, DetBT.len_eq (hAL.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (by rw [hlt66]))
      (by rw [wireByte66Step_length])⟩
  obtain ⟨_, hRestEx'⟩ := hRestEx
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc m) (Q' := fun _ _ => True)
    (fun _ hc' => navCode_safe w H hc'.fitsH π _ hc'.wrPre.one (hc'.root ▸ hc'.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + 528)) hnav
    (navCode_isSimpleAll π)
    (fun _ _ hc' => navCode_instrsTouchedBelow π hc'.wrPre.one (hc'.root ▸ hc'.navIn)
      (le_trans hc'.hpLeC (Nat.le_add_right _ _)))
  exact (blockExitsTouched_seq_of_left hSA hTA hRestEx'.toBlockExitsTouched
    (fun _ _ _ => le_rfl)
    (fun c _ _ hc' _ ⟨e1, _⟩ => by
      subst e1
      have hd := navCode_data π c hc'.wrPre.one
      exact ⟨nserPre_after_nav h13 hc', by simp [hd]⟩)).toBlockTouched

/-- `NSerIT` for `FsSimBase.nserProd66`. -/
theorem nserProd66_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {u : Ty (atomicSig ℓ Pt)}
    (S2 : NSerI w sEnc lenR u [true]) (hS2 : NSerIT S2)
    (hB65 : ∀ y : u.denote, 65 ≤ (S2.bits y).length) :
    NSerIT (nserProd66 hw h13 S2 hB65) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wireBytesVec66SerCode_length [false] lenR o)
  have hlen66 : (BitCodec.encode (fitBytesN 66 v.1)).length = 528 :=
    vector_bv8_length (fitBytesN 66 v.1)
  have h65 := hB65 v.2
  obtain ⟨g1, h1_det⟩ := wireBytesVec66_det (ℓ := ℓ) (Pt := Pt) (spec := spec) hw h13
    [false] M p o hb H R v.1 acc hb1
  have h1_bt := wireBytesVec66_blockTouched (ℓ := ℓ) (Pt := Pt) (spec := spec) hw h13 [false] M p
    o hb H R v.1 acc 593 le_rfl hb1
  have h1 := DetBT.of_detB_blockTouched h1_det h1_bt
  rw [← sEnc_eq_aEnc] at h1
  have h1' := h1.mono
    (Pre' := NSerPre w sEnc lenR hb H R (.prod (B 66) u) v [] acc
      (BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w
      (acc.length + (BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      refine ⟨wrPre_mono hc'.wrPre (by simp only [List.length_append, hlen66]; omega),
        hc'.root, hc'.hpLeC,
        navIn_append _ _ _ ([] : List Bool) false hc'.navIn (by simp; omega), ?_⟩
      simpa [navFrom] using hr1)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append, hlen66]; omega)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hS2.detBT (spec := spec) M p
    (o + ((navCode ([false] : List Bool)).length + 261)) hb H R v.2
    (acc ++ BitCodec.encode (fitBytesN 66 v.1)) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2).length =
          (BitCodec.encode (fitBytesN 66 v.1)).length + (S2.bits v.2).length :=
        List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ ([] : List Bool) true hc'.navIn (by simp; omega))
        (by simpa [navFrom] using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append]; omega)) _)
  exact h12.toBlockTouched

/-- `NSerIT` for `FsSimBase.wireOtccaChalNSer`. -/
theorem wireOtccaChalNSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    (g₀ : OTCCATag) : NSerIT (wireOtccaChalNSer ℓ Pt hw g₀) := by
  cases g₀
  · exact nserPrefixed_t regQ_ge13 [true, false]
      (nserProd66_t hw regQ_ge13 _ (sessFlatSer_t regQ_ge13 _ _ [true]) _)
  · exact nserPrefixed_t regQ_ge13 [true, true]
      (nserProd66_t hw regQ_ge13 _ (sessFlatSer_t regQ_ge13 _ _ [true]) _)

/-- **Closed `SerFOKT` for `wireOtccaChalSerCode`** within `48 * qLen + 2 ^ 15` steps! -/
theorem wireOtccaChalSerCode_serFOKT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (g₀ : OTCCATag) (o hb : ℕ) (hc : BlockAt p o (wireOtccaChalSerCode ℓ Pt w g₀ o)) :
    SerFOKT (spec := spec) w M (aEnc ℓ Pt) p o (wireOtccaChalSerLen ℓ Pt w g₀) hb regX regC regQ
      (SerKeepN regQ) ((wireOtccaTargetIface ℓ Pt).dom g₀) (wireOtccaChalTSer ℓ w Pt g₀)
      (fun n ws x =>
        ws = packBits w (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)) ∧
        n = (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length) := by
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  have hcode : nwSerCode (wireOtccaChalNSer ℓ Pt hw g₀) regX o = wireOtccaChalSerCode ℓ Pt w g₀ o := by
    cases g₀ <;>
      (dsimp only [nwSerCode, wireOtccaChalNSer, wireOtccaChalSerCode, nserPrefixed, nserProd66]
       simp only [List.append_assoc, Nat.add_assoc, List.length_cons, List.length_nil, hnav])
  have hlen : 5 + (wireOtccaChalNSer ℓ Pt hw g₀).len + 5 = wireOtccaChalSerLen ℓ Pt w g₀ := by
    cases g₀ <;>
      (dsimp only [wireOtccaChalNSer, wireOtccaChalSerLen, nserPrefixed, nserProd66]
       rw [hnav]; simp only [List.length_cons, List.length_nil]; omega)
  rw [← hcode] at hc
  rw [← hlen, ← sEnc_eq_aEnc]
  exact nwSer_serFOKT_of (spec := spec) hw regQ_ge13 (wireOtccaChalNSer ℓ Pt hw g₀)
    (wireOtccaChalNSer_t hw g₀) M p o hb regX
    (fun _ h => h)
    (fun x => by
      cases g₀
      · rcases x with ⟨ad, hm⟩
        have htl := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (.prod wireSignalHdrT PlainT) (by rfl) [true] hm
        have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.prod wireSignalHdrT PlainT) [true] ≤
            4096 := by
          dsimp only [flatTimeConst, wireSignalHdrT, PlainT, ReductionDsl.PK, ReductionDsl.U32]
          decide
        dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66, wireOtccaChalTSer]
        simp only [List.length_cons, List.length_nil, hnav] at htl ⊢; omega
      · rcases x with ⟨ad, wc⟩
        have htl := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (.prod (B 32) U64) (by rfl) [true] wc
        have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.prod (B 32) U64) [true] ≤ 4096 := by
          dsimp only [flatTimeConst, B, U64]; decide
        dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66, wireOtccaChalTSer]
        simp only [List.length_cons, List.length_nil, hnav] at htl ⊢; omega)
    (fun x => by rw [wireOtccaChalNSer_bits]; exact ⟨rfl, rfl⟩)
    hc

end ClampedAndWireCodecs

end Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs
