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
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs  -- proof-setup: allow-public-import shared sibling definitions and theorems

/-!
# SessionTouchedSliceFsExt — Fs QueryCodeOKOnHT, ExtOKCHaltOn, and GenOKCHT

**Not trusted.** Split sub-module of `SessionTouchedSliceFs` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt

open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs (sLayPt_desFOKNT_clamp
  desFOKNT_mono_tD sLayPt_desFOKNT_flat wireBytesVec66_blockTouched nserProd66_t
  wireOtccaChalNSer_t wireOtccaChalSerCode_serFOKT)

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

/-! ## §2. Closed Concrete `QueryCodeOKOnHT`, `ExtOKCHaltOn`, & `GenOKCHT` Across All `Fs` Tables -/

section FsQueryCodesAndExtOK

theorem keep_fp_st_ok (i : Fin numRegs) (hi : i = regFp ∨ i = regSt) :
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rcases hi with rfl | rfl <;> decide

private theorem sessCod_flatDesConst_le {ℓ : ℕ} {Pt : Type} (sOp : SessOp) :
    flatDesConst (sessCodTy ℓ Pt sOp) ≤ 1024 := by
  rcases sOp with o | o | o | _ | _ | o | _
  · cases o <;>
      (dsimp only [sessCodTy, _root_.ReductionDsl.AtomicSymOp.cod, flatDesConst, B, BV256, U64,
        PlainT, _root_.ReductionDsl.U32, _root_.ReductionDsl.PK, _root_.ReductionDsl.IdKey,
        _root_.ReductionDsl.PtT]
       omega)
  · cases o <;>
      (dsimp only [sessCodTy, _root_.ReductionDsl.AtomicGroupOp.cod, flatDesConst, B, BV256, U64,
        PlainT, _root_.ReductionDsl.U32, _root_.ReductionDsl.PK, _root_.ReductionDsl.IdKey,
        _root_.ReductionDsl.PtT]
       omega)
  · cases o <;>
      (dsimp only [sessCodTy, _root_.ReductionDsl.AtomicSpqrKemOp.cod, flatDesConst, B, BV256, U64,
        PlainT, _root_.ReductionDsl.U32, _root_.ReductionDsl.PK, _root_.ReductionDsl.IdKey,
        _root_.ReductionDsl.PtT, _root_.ReductionDsl.BV512, _root_.ReductionDsl.U8]
       omega)
  all_goals
    dsimp only [sessCodTy, flatDesConst, _root_.ReductionDsl.PK, _root_.ReductionDsl.PtT]
    omega

private theorem primAdd_pair_split {ℓ : ℕ} {Pt ιW : Type} [BitCodec Pt] {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (q : (sessPrimSpec ℓ Pt + W).Domain) (a : (sessPrimSpec ℓ Pt + W).Range q) :
    BitCodec.encode
      (⟨q, a⟩ : Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q') =
      BitCodec.encode q ++ primAddAnsBits q a := by
  cases q with
  | inl p => exact sessPrimAdd_encode_inl p a
  | inr wq => exact sessPrimAdd_encode_inr wq a _ (hSplitW wq a)

private theorem padWire_pair_split {ℓ : ℕ} {Pt ιW : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W J)
    (g : (fsPadIface ℓ Pt C encT W J).Tag)
    (x : ((fsPadIface ℓ Pt C encT W J).dom g).denote)
    (y : ((fsPadIface ℓ Pt C encT W J).cod g).denote) :
    let B := fsPadSurj ℓ Pt C encT W J hI
    B.pairCodec.encode ⟨⟨g, x⟩, y⟩ =
      B.domCodec.encode ⟨g, x⟩ ++ primAddAnsBits (B.toQ g x) (B.ansFwd g x y) := by
  intro B
  exact primAdd_pair_split hSplitW (B.toQ g x) (B.ansFwd g x y)

private theorem pqLenGuardBlk_pad_aGuardTagHT {ℓ w cap : ℕ} {Pt ιW : Type} [BitCodec Pt]
    [Zero Pt] {C : Crypto} {encT : Pt → PublicKey} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} {M : RAMMacros}
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireSurj W J)
    {A : AnsPred (fsPadIface ℓ Pt C encT W J)}
    (P : ∀ q : (wireSpec (fsPadIface ℓ Pt C encT W J)).Domain,
      (wireSpec (fsPadIface ℓ Pt C encT W J)).Range q → Prop)
    (g : (fsPadIface ℓ Pt C encT W J).Tag)
    (hAg : ∀ x y, A g x y ↔ padWireAnsA hI cap g x y)
    (hcap : Fits w cap) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (pqLenGuardBlk cap o))
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    let _ := padDomCodec ℓ Pt C encT W J hI
    let _ := padPairCodec ℓ Pt C encT W J hI
    AGuardTagHT P w M A g p o 5 regQ regC regT (fun _ => 4) := by
  intro _ _
  let B := fsPadSurj ℓ Pt C encT W J hI
  exact (lenGuardTagOK_HT (I := fsPadIface ℓ Pt C encT W J) P
    (fun g' x' y' => (primAddAnsBits (B.toQ g' x') (B.ansFwd g' x' y')).length)
    (fun _ _ _ => Iff.rfl)
    (fun g' x' y' => by
      have hsp := padWire_pair_split hSplitW hI g' x' y'
      change (B.pairCodec.encode ⟨⟨g', x'⟩, y'⟩).length =
        (B.domCodec.encode ⟨g', x'⟩).length + _
      rw [hsp, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun x y hPxy => (hAg x y).mp (hPA x y hPxy))).iff_tag (fun x y => (hAg x y).symm)

private theorem pqLenGuardBlk_coin_aGuardTagHT {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] {C : Crypto} {encT : Pt → PublicKey} {M : RAMMacros} (hw0 : 0 < w)
    {A : AnsPred (fsCoinPadIfaceR ℓ Pt C encT w hw0)}
    (P : ∀ q : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
      (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q → Prop)
    (g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag)
    (hAg : ∀ x y, A g x y ↔ coinWireAnsA hw0 cap g x y)
    (hcap : Fits w cap) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (pqLenGuardBlk cap o))
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    AGuardTagHT P w M A g p o 5 regQ regC regT (fun _ => 4) := by
  intro _ _
  exact (lenGuardTagOK_HT (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) P
    (fun g' x' y' =>
      let B := fsCoinBijR ℓ Pt C encT w hw0
      ((instBitCodecSessCod ℓ Pt (B.toQ g' x').1).encode (B.ansFwd g' x' y')).length)
    (fun _ _ _ => Iff.rfl)
    (fun g' x' y' => by
      let B := fsCoinBijR ℓ Pt C encT w hw0
      have hsp : BitCodec.encode (⟨B.toQ g' x', B.ansFwd g' x' y'⟩ :
          Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) =
        BitCodec.encode (B.toQ g' x') ++
          (instBitCodecSessCod ℓ Pt (B.toQ g' x').1).encode (B.ansFwd g' x' y') := rfl
      change (BitCodec.encode (⟨B.toQ g' x', B.ansFwd g' x' y'⟩ :
          Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q)).length =
        (BitCodec.encode (B.toQ g' x')).length + _
      rw [hsp, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun x y hPxy => (hAg x y).mp (hPA x y hPxy))).iff_tag (fun x y => (hAg x y).symm)

/-- Abstract `BlockHaltTouchedWhere` wrapper around `Queries.codeQueryN_haltTouched_at` that splits
`BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o)` over abstract `lS lG lD : Nat` so
giant concrete serializer ASTs (`S0.len`) are never unfolded during offset arithmetic. -/
private theorem blockHaltTouched_codeQueryN {S : Sig} {O : Ops S} {ι : Type}
    {G : OracleSpec ι} {I : Iface S G}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : Nat} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : Nat)
    (hS : ∀ o', BlockAt p o' (serC o') →
      SerFOKT (spec := wireSpec I) w M enc p o' lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧
      n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ o', BlockAt p o' (guardC o') →
      AGuardTagHT P w M A g p o' lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ o', BlockAt p o' (desC o') →
      DesFOKNT (spec := wireSpec I) w M enc p o' lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A g x y → ∃ bs, In bs y ∧
      Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A g x y → (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x y).length ≤ L x)
    (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD (L x) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := by
    have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
    exact blockAt_cast _ hb'.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + (lG + 4))) := by
    have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
    exact blockAt_cast _ hb'.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
  exact codeQueryN_haltTouched_at P hw g hlS hlG hlD hKS2 hKD hroom hblk x ρ' Y
    (hS _ hBS) hOutX (hG _ hBG) (hD _ hBD) hsplitN hL hmD hY

/-- Closed `PrimOKCHT P` for `.inl (.inl o)` (`fsTbl` primitive call) on any `fsPadIface`. -/
theorem fsCovPrimCode_okHT_adv {ℓ w n : ℕ} {Pt ιW : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireSurj W J)
    (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hWL : LawfulBitCodec W.Domain)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    {A : AnsPred (fsPadIface ℓ Pt C encT W J)}
    (hA : ∀ o x y, A (.inl (.inl o)) x y ↔ fsCovPrimAns ℓ Pt n o y)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op //
      (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true }) :
    let _ := padDomCodec ℓ Pt C encT W J hI
    let _ := padPairCodec ℓ Pt C encT W J hI
    PrimOKC (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A
      (fsCovPrimCode ℓ Pt w hw0 n [false] o).1
      (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
      (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT W J) (.inl (.inl o)) (.var .zero))
      (fun x => 35 * (fsPadIface ℓ Pt C encT W J).qCost (.inl (.inl o)) +
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) →
    ∀ (P : ∀ q : (wireSpec (fsPadIface ℓ Pt C encT W J)).Domain,
        (wireSpec (fsPadIface ℓ Pt C encT W J)).Range q → Prop),
      (∀ x y, P ⟨.inl (.inl o), x⟩ y → A (.inl (.inl o)) x y) →
      PrimOKCHT (O := atomicFsOps ℓ Pt C encT) P w RAMMacros.none (aEnc ℓ Pt) A
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).1
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
        (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT W J) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * (fsPadIface ℓ Pt C encT W J).qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) := by
  intro _ _ hok P hPA
  refine PrimOKCHT.of_primOKC hok (fun Δ => ?_)
  let B := fsPadSurj ℓ Pt C encT W J hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain :=
    lawful_primAdd_domain ℓ Pt W hPtL hWL
  rcases o with ⟨op, ho⟩
  rcases op with _ | (ptOp | symOp)
  · exact nomatch ho
  · cases ptOp
    let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true } :=
      ⟨.inr (.inl .ptEncPk), ho⟩
    let gTag : (fsPadIface ℓ Pt C encT W J).Tag := .inl (.inl o')
    let S0 := ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]
    let cap := fsPrimAnsCap ℓ n .ptEnc
    let tCod := sessCodTy ℓ Pt .ptEnc
    let hnt := adm_noTbl tCod rfl
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := rfl
    have hfc : flatDesConst tCod ≤ 1024 := sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) .ptEnc
    have hbits : ∀ x, S0.bits x = BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_add W w regQ_ge13 .ptEnc rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT W J).Tag, ((fsPadIface ℓ Pt C encT W J).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT W J).Tag,
          ((fsPadIface ℓ Pt C encT W J).dom g).denote)) = some (⟨gTag, x⟩, []) := fun x => by
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + W).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []; simp only [List.append_nil] at hd; rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_ptag (padPrimBij ℓ Pt W (fsCovAdv ℓ Pt C encT W) J) hI (.inl o') x
    refine ⟨fun ρ => 35 * (fsPadIface ℓ Pt C encT W J).qCost gTag +
        (fsCovPrimCode ℓ Pt w hw0 n [false] o').2.2.2 (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => ?_⟩
    cases ρ with
    | cons x ρ' =>
      dsimp only
      dsimp only [fsCovPrimCode, o', gTag] at hblk ⊢
      exact blockHaltTouched_codeQueryN (KeepD := (· = regFp)) P hw0 gTag (nwSerCode_length S0 regX)
        (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw0 tCod hnt) serKeepN_regFp_regQ rfl
        hroom hblk x ρ' _
        (fun o'' hBS =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (ptEncDomSer_t w regQ_ge13 [false]) RAMMacros.none p
            o'' hb regX hBS)
        (fun n0 ws ⟨hws, hn0⟩ => by
          rw [hbits x] at hws hn0
          obtain ⟨k, -, he⟩ := packBits_spec hw0 (BitCodec.encode (B.toQ gTag x))
          refine ⟨congrArg List.length hws, hn0, [], ?_⟩
          rw [hws, hn0, he, List.take_left]; exact hdec x)
        (fun o'' hBG =>
          pqLenGuardBlk_pad_aGuardTagHT hSplitW hI P gTag (fun x' y' => (hA o' x' y').trans Iff.rfl)
            (hcap .ptEnc) hBG hPA)
        (fun o'' hBD =>
          sLayPt_desFOKNT_flat hw0 hPt tCod rfl rfl RAMMacros.none p o'' hb (· = regFp)
            (fun i hi => keep_fp_st_ok i (Or.inl hi))
            (fun _ => 66 * cap + 2 ^ 16)
            (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
            (fun bs v ⟨hbs, hle⟩ =>
              ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap .ptEnc) (hbs ▸ hle)), by omega⟩)
            hBD)
        (fun y hy => by
          have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
              (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) :=
            (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc .ptEnc y)
          exact ⟨(instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y),
            ⟨hlay.symm, (hA o' x y).mp hy⟩, sessPrimAdd_encode_inl (W := W) ⟨.ptEnc, x⟩ y⟩)
        (L := fun z => (S0.bits z).length + cap) (tG := fun _ => 4)
        (fun y hy => by
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) := hbits x
          have hsp : BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q') =
            BitCodec.encode (B.toQ gTag x) ++
              (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) :=
            sessPrimAdd_encode_inl (W := W) ⟨.ptEnc, x⟩ y
          change (BitCodec.encode (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
              Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q')).length ≤
            (S0.bits x).length + cap
          rw [hsp, List.length_append, ← hb_eq]
          exact Nat.add_le_add_left ((hA o' x y).mp hy) _)
        (fun _ _ _ => le_rfl)
        (Nat.le_add_left _ _)
  · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true } :=
      ⟨.inr (.inr symOp), ho⟩
    let gTag : (fsPadIface ℓ Pt C encT W J).Tag := .inl (.inl o')
    let S0 := symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp
    let cap := fsPrimAnsCap ℓ n (.sym symOp)
    let tCod := sessCodTy ℓ Pt (.sym symOp)
    have hadm : adm ℓ Pt tCod = true := by cases symOp <;> rfl
    have hfl : tyFlat tCod = true := by cases symOp <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases symOp <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) (.sym symOp)
    have hbits : ∀ x, S0.bits x = BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_add W w regQ_ge13 (.sym symOp) rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT W J).Tag, ((fsPadIface ℓ Pt C encT W J).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT W J).Tag,
          ((fsPadIface ℓ Pt C encT W J).dom g).denote)) = some (⟨gTag, x⟩, []) := fun x => by
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + W).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []; simp only [List.append_nil] at hd; rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_ptag (padPrimBij ℓ Pt W (fsCovAdv ℓ Pt C encT W) J) hI (.inl o') x
    refine ⟨fun ρ => 35 * (fsPadIface ℓ Pt C encT W J).qCost gTag +
        (fsCovPrimCode ℓ Pt w hw0 n [false] o').2.2.2 (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => ?_⟩
    cases ρ with
    | cons x ρ' =>
      dsimp only
      dsimp only [fsCovPrimCode, o', gTag] at hblk ⊢
      exact blockHaltTouched_codeQueryN (KeepD := (· = regFp)) P hw0 gTag (nwSerCode_length S0 regX)
        (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw0 tCod hnt) serKeepN_regFp_regQ rfl
        hroom hblk x ρ' _
        (fun o'' hBS =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (symOpDomSer_t w regQ_ge13 [false] symOp) RAMMacros.none p
            o'' hb regX hBS)
        (fun n0 ws ⟨hws, hn0⟩ => by
          rw [hbits x] at hws hn0
          obtain ⟨k, -, he⟩ := packBits_spec hw0 (BitCodec.encode (B.toQ gTag x))
          refine ⟨congrArg List.length hws, hn0, [], ?_⟩
          rw [hws, hn0, he, List.take_left]; exact hdec x)
        (fun o'' hBG =>
          pqLenGuardBlk_pad_aGuardTagHT hSplitW hI P gTag
            (fun x' y' => (hA o' x' y').trans (by cases symOp <;> exact Iff.rfl))
            (hcap (.sym symOp)) hBG hPA)
        (fun o'' hBD =>
          sLayPt_desFOKNT_flat hw0 hPt tCod hadm hfl RAMMacros.none p o'' hb (· = regFp)
            (fun i hi => keep_fp_st_ok i (Or.inl hi))
            (fun _ => 66 * cap + 2 ^ 16)
            (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
            (fun bs v ⟨hbs, hle⟩ =>
              ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap (.sym symOp)) (hbs ▸ hle)),
               by omega⟩)
            hBD)
        (fun y hy => by
          have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
              (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) :=
            (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc (.sym symOp) y)
          have hsp : BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q') =
            BitCodec.encode (B.toQ gTag x) ++
              (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
            cases symOp <;> exact sessPrimAdd_encode_inl (W := W) _ _
          exact ⟨(instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y),
            ⟨hlay.symm, (hA o' x y).mp hy⟩, hsp⟩)
        (L := fun z => (S0.bits z).length + cap) (tG := fun _ => 4)
        (fun y hy => by
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) := hbits x
          have hsp : BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q') =
            BitCodec.encode (B.toQ gTag x) ++
              (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
            cases symOp <;> exact sessPrimAdd_encode_inl (W := W) _ _
          have hy0 : ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
              (sessCodIn ℓ Pt (.sym symOp) y)).length ≤ cap := by
            have := (hA o' x y).mp hy; cases symOp <;> exact this
          change (BitCodec.encode (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
              Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q')).length ≤
            (S0.bits x).length + cap
          rw [hsp, List.length_append, ← hb_eq]
          exact Nat.add_le_add_left hy0 _)
        (fun _ _ _ => le_rfl)
        (Nat.le_add_left _ _)

/-- Closed `PrimOKCHT P` for `.inl (.inl o)` (`fsTbl` primitive call) on `fsCoinPadIfaceR`. -/
theorem fsCovPrimCode_okHT_coin {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (o : { o : (atomicFsOps ℓ Pt C encT).Op //
      (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true }) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    PrimOKC (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
      (fsCoinPadA ℓ Pt C encT w hw0 n)
      (fsCovPrimCode ℓ Pt w hw0 n [] o).1
      (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 1
      (fun _ => Comp.query (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) (.inl (.inl o)) (.var .zero))
      (fun x => 35 * (fsCoinPadIfaceR ℓ Pt C encT w hw0).qCost (.inl (.inl o)) +
        (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) →
    ∀ (P : ∀ q : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
        (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q → Prop),
      (∀ x y, P ⟨.inl (.inl o), x⟩ y → fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y) →
      PrimOKCHT (O := atomicFsOps ℓ Pt C encT) P w RAMMacros.none (aEnc ℓ Pt)
        (fsCoinPadA ℓ Pt C encT w hw0 n)
        (fsCovPrimCode ℓ Pt w hw0 n [] o).1
        (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 1
        (fun _ => Comp.query (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * (fsCoinPadIfaceR ℓ Pt C encT w hw0).qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) := by
  intro _ _ hok P hPA
  refine PrimOKCHT.of_primOKC hok (fun Δ => ?_)
  let B := fsCoinBijR ℓ Pt C encT w hw0
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt).Domain := lawful_sessPrimDomain ℓ Pt hPtL
  rcases o with ⟨op, ho⟩
  rcases op with _ | (ptOp | symOp)
  · exact nomatch ho
  · cases ptOp
    let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
      ⟨.inr (.inl .ptEncPk), ho⟩
    let gTag : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag := .inl (.inl o')
    let S0 := ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []
    let cap := fsPrimAnsCap ℓ n .ptEnc
    let tCod := sessCodTy ℓ Pt .ptEnc
    let hnt := adm_noTbl tCod rfl
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := rfl
    have hfc : flatDesConst tCod ≤ 1024 := sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) .ptEnc
    have hbits : ∀ x, S0.bits x = BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_coin w regQ_ge13 .ptEnc rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)) = some (⟨gTag, x⟩, []) :=
      fun x => by simpa using lawful_wireBij_domCodec B hDomL ⟨gTag, x⟩ []
    refine ⟨fun ρ => 35 * (fsCoinPadIfaceR ℓ Pt C encT w hw0).qCost gTag +
        (fsCovPrimCode ℓ Pt w hw0 n [] o').2.2.2 (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => ?_⟩
    cases ρ with
    | cons x ρ' =>
      dsimp only
      dsimp only [fsCovPrimCode, o', gTag] at hblk ⊢
      exact blockHaltTouched_codeQueryN (KeepD := (· = regFp)) P hw0 gTag (nwSerCode_length S0 regX)
        (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw0 tCod hnt) serKeepN_regFp_regQ rfl
        hroom hblk x ρ' _
        (fun o'' hBS =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (ptEncDomSer_t w regQ_ge13 []) RAMMacros.none p
            o'' hb regX hBS)
        (fun n0 ws ⟨hws, hn0⟩ => by
          rw [hbits x] at hws hn0
          obtain ⟨k, -, he⟩ := packBits_spec hw0 (BitCodec.encode (B.toQ gTag x))
          refine ⟨congrArg List.length hws, hn0, [], ?_⟩
          rw [hws, hn0, he, List.take_left]; exact hdec x)
        (fun o'' hBG =>
          pqLenGuardBlk_coin_aGuardTagHT hw0 P gTag (fun _ _ => Iff.rfl) (hcap .ptEnc) hBG hPA)
        (fun o'' hBD =>
          sLayPt_desFOKNT_flat hw0 hPt tCod rfl rfl RAMMacros.none p o'' hb (· = regFp)
            (fun i hi => keep_fp_st_ok i (Or.inl hi))
            (fun _ => 66 * cap + 2 ^ 16)
            (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
            (fun bs v ⟨hbs, hle⟩ =>
              ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap .ptEnc) (hbs ▸ hle)), by omega⟩)
            hBD)
        (fun y hy => by
          have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
              (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) :=
            (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc .ptEnc y)
          exact ⟨(instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y),
            ⟨hlay.symm, hy⟩, rfl⟩)
        (L := fun z => (S0.bits z).length + cap) (tG := fun _ => 4)
        (fun y hy => by
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) := hbits x
          change (BitCodec.encode (B.toQ gTag x) ++
              (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y)).length ≤
            (S0.bits x).length + cap
          rw [List.length_append, ← hb_eq]; exact Nat.add_le_add_left hy _)
        (fun _ _ _ => le_rfl)
        (Nat.le_add_left _ _)
  · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
      ⟨.inr (.inr symOp), ho⟩
    let gTag : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag := .inl (.inl o')
    let S0 := symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp
    let cap := fsPrimAnsCap ℓ n (.sym symOp)
    let tCod := sessCodTy ℓ Pt (.sym symOp)
    have hadm : adm ℓ Pt tCod = true := by cases symOp <;> rfl
    have hfl : tyFlat tCod = true := by cases symOp <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases symOp <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) (.sym symOp)
    have hbits : ∀ x, S0.bits x = BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_coin w regQ_ge13 (.sym symOp) rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)) = some (⟨gTag, x⟩, []) :=
      fun x => by simpa using lawful_wireBij_domCodec B hDomL ⟨gTag, x⟩ []
    refine ⟨fun ρ => 35 * (fsCoinPadIfaceR ℓ Pt C encT w hw0).qCost gTag +
        (fsCovPrimCode ℓ Pt w hw0 n [] o').2.2.2 (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => ?_⟩
    cases ρ with
    | cons x ρ' =>
      dsimp only
      dsimp only [fsCovPrimCode, o', gTag] at hblk ⊢
      exact blockHaltTouched_codeQueryN (KeepD := (· = regFp)) P hw0 gTag (nwSerCode_length S0 regX)
        (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw0 tCod hnt) serKeepN_regFp_regQ rfl
        hroom hblk x ρ' _
        (fun o'' hBS =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (symOpDomSer_t w regQ_ge13 [] symOp) RAMMacros.none p
            o'' hb regX hBS)
        (fun n0 ws ⟨hws, hn0⟩ => by
          rw [hbits x] at hws hn0
          obtain ⟨k, -, he⟩ := packBits_spec hw0 (BitCodec.encode (B.toQ gTag x))
          refine ⟨congrArg List.length hws, hn0, [], ?_⟩
          rw [hws, hn0, he, List.take_left]; exact hdec x)
        (fun o'' hBG =>
          pqLenGuardBlk_coin_aGuardTagHT hw0 P gTag
            (fun _ _ => by cases symOp <;> exact Iff.rfl) (hcap (.sym symOp)) hBG hPA)
        (fun o'' hBD =>
          sLayPt_desFOKNT_flat hw0 hPt tCod hadm hfl RAMMacros.none p o'' hb (· = regFp)
            (fun i hi => keep_fp_st_ok i (Or.inl hi))
            (fun _ => 66 * cap + 2 ^ 16)
            (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
            (fun bs v ⟨hbs, hle⟩ =>
              ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap (.sym symOp)) (hbs ▸ hle)),
               by omega⟩)
            hBD)
        (fun y hy => by
          have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
              (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) :=
            (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc (.sym symOp) y)
          refine ⟨(instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y),
            ⟨hlay.symm, hy⟩, ?_⟩
          cases symOp <;> rfl)
        (L := fun z => (S0.bits z).length + cap) (tG := fun _ => 4)
        (fun y hy => by
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) := hbits x
          have hy0 : ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
              (sessCodIn ℓ Pt (.sym symOp) y)).length ≤ cap := by
            cases symOp <;> exact hy
          change (BitCodec.encode (B.toQ gTag x) ++
              (instBitCodecSessCod ℓ Pt (.sym symOp)).encode
                (sessCodIn ℓ Pt (.sym symOp) y)).length ≤
            (S0.bits x).length + cap
          rw [List.length_append, ← hb_eq]
          exact Nat.add_le_add_left hy0 _)
        (fun _ _ _ => le_rfl)
        (Nat.le_add_left _ _)

/-- Clamped-answer variant of `Queries.queryTailN_exitsHT`: `desC` may decode `bs` into `cl a`
rather than `a`, since `storeSlot` and the touched ceiling depend only on `regHp` and `regFp`
preservation, never on `Repr ... (cl a)` vs `Repr ... a`. -/
private theorem queryTailN_clamp_exitsHT {S : Sig} {ι : Type} {G : OracleSpec ι} {I : Iface S G}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : Nat} {tG tD : Nat → Nat}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a a' : (I.cod g).denote)
    (hP : P ⟨g, x⟩ a) (hA : A₀ g x a)
    (hG : AGuardTagHT P w M A₀ g p oG lG regQ regC regT tG)
    (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (bs : List Bool) (hIn : In bs a')
    (hsplit : Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a = qEnc I g x ++ bs) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oG (lG + 4 + lD + 3)
      (TailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) (qEnc I g x) hb dst
        (tD bs.length))
      (fun qc => qc.data.regs regC +
        (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + tD bs.length) := by
  let aEncI := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a
  obtain ⟨gG, hGB⟩ := hG.1 x a (spec := wireSpec I)
  have hGS := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun _ _ => by simp [hA]))
    (Pre' := TailPre w aEncI (qEnc I g x) hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧
      TailPre w aEncI (qEnc I g x) hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have hGT : BlockHaltTouchedWhere (spec := wireSpec I) P w M p oG lG
      (TailPre w aEncI (qEnc I g x) hb dst (tD bs.length)) (fun _ => 0) :=
    (((hG.2 x a hP).1 hA).mono (fun _ _ hc => ⟨hc.1, hc.2.1⟩)
      (fun _ _ _ => le_rfl)).toBlockHaltTouchedWhere
  have hS3_spec := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have hS3_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) qSeg3N (Pre := fun _ => True) (B := fun _ => 0) hS3 rfl
    (fun _ _ _ => by simp [qSeg3N, InstrsTouchedBelow, InstrTouchedBelow])
  have haE : aEncI = qEnc I g x ++ bs := hsplit
  have hlen : aEncI.length = (qEnc I g x).length + bs.length := by
    rw [haE, List.length_append]
  have hPk : (packBits w aEncI).length ≤ aEncI.length := packBits_length_le hw _
  have h12_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hGS hS3_spec
    (fun _ _ _ _ h => by
      obtain ⟨⟨-, _, _, _, hC, hT, _⟩, ⟨hTl, _, _⟩, _, _, _, _, _, hFit⟩ := h
      exact qSeg3N_safe _ (by omega) (fits_mono hFit (by omega)))
  have h12_tch := blockExitsHaltTouchedWhere_seq hGS hGT hS3_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ _ => ⟨trivial, le_rfl⟩)
  obtain ⟨gD, hDB⟩ := hD.1 (qEnc I g x) bs a' hIn
  have hDT := blockExitsHaltTouchedWhere_of_det (P := P) hDB (hD.2 (qEnc I g x) bs a' hIn)
    (fun _ _ hc => hc)
  have h123_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12_spec hDB
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨-, hm, _, _, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, hC0, hb0, _, _, hFit⟩, -, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      refine ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
        by rw [hM3, hC3, hm, hC, ← haE]; exact hW,
        by rw [hC3, hHp3, hC, hT, hTl, ← haE]; omega, hb0,
        by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩)
  have h123_tch := blockExitsHaltTouchedWhere_seq h12_spec h12_tch.toBlockHaltTouchedWhere hDT
    (fun _ _ h => h) (fun _ _ _ => Nat.zero_le _)
    (fun c c₂ _ _ _ _ h => by
      obtain ⟨⟨⟨-, hm, _, _, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, hC0, hb0, _, _, hFit⟩, rfl, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      exact ⟨⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
        by rw [hM3, hC3, hm, hC, ← haE]; exact hW,
        by rw [hC3, hHp3, hC, hT, hTl, ← haE]; omega, hb0,
        by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩,
        by rw [hHp3, hC, hT, hTl]⟩)
  have hS4_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (storeSlot regX regD dst)
    (Pre := fun c₃ => c₃.data.regs regFp + dst < c₃.data.regs regHp)
    (B := fun c₃ => c₃.data.regs regHp) hS4 rfl
    (fun _ _ hlt => by
      simp [storeSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
        Function.update, regD, regFp, regHp] at hlt ⊢; omega)
  have h1234 := blockExitsHaltTouchedWhere_seq h123_spec h123_tch.toBlockHaltTouchedWhere hS4_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₃ _ _ _ _ h => by
      obtain ⟨⟨⟨⟨-, _, hfp, _, hC, hT, _⟩, ⟨hTl, _, _⟩, _, _, _, hhp, hfd, _⟩, _, -⟩,
        rfl, _, hle, hle', _, _, hK⟩ := h
      obtain ⟨hHp3, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
        rw [hK _ hKfp, hFp3, hfp]
      exact ⟨by rw [hfp3]; rw [hHp3, hC, hT] at hle; omega,
        by rw [hHp3, hC, hT, hTl] at hle'; exact hle'⟩)
  simpa [qSeg3N, storeSlot, Nat.add_assoc] using h1234

open Classical in
/-- Clamped-answer variant of `blockHaltTouched_codeQueryN`, splitting `codeQueryN` over abstract
`lS lG lD : Nat` so concrete `S0.len` ASTs are never unfolded during offset arithmetic. -/
private theorem blockHaltTouched_codeQueryN_clamp {S : Sig} {O : Ops S} {ι : Type}
    {G : OracleSpec ι} {I : Iface S G}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (cl : (I.cod g).denote → (I.cod g).denote)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : Nat} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : Nat)
    (hS : ∀ o', BlockAt p o' (serC o') →
      SerFOKT (spec := wireSpec I) w M enc p o' lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧
      n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ o', BlockAt p o' (guardC o') →
      AGuardTagHT P w M A₀ g p o' lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ o', BlockAt p o' (desC o') →
      DesFOKNT (spec := wireSpec I) w M enc p o' lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A₀ g x y → ∃ bs, In bs (cl y) ∧
      Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A₀ g x y → (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x y).length ≤ L x)
    (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD (L x) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  simp only [codeQueryN] at hblk
  rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
    hblk.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + (lG + 4))) :=
    blockAt_cast _ hblk.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hSer := hS _ hBS
  have hG' := hG _ hBG
  have hD' := hD _ hBD
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by
    simpa using hBQ 0 (by simp)
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A₀ g x a → In bs (cl a) ∧
      Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a = qEnc I g x ++ bs := fun a =>
    if ha : A₀ g x a then let ⟨bs, h⟩ := hsplitN a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have hbsL : ∀ a, A₀ g x a → (bsf a).length ≤ L x := fun a ha => by
    have h1 := congrArg List.length (hbsf a ha).2
    have h2 := hL a ha; simp only [List.length_append] at h1; omega
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hSer.1 x
  have hH_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq (block_mono hH1
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, _, hwin, hbhp, hfit, -⟩ := hc
        dsimp only [List.headD] at hk ⊢
        exact qSeg1_safe _ c (fits_mono hfit (by omega)))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, -⟩ := framePre_head hc
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact fits_mono hfit (by omega)⟩)
  have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (qSeg1 (offs.headD 0))
    (Pre := FramePre w enc (.cons x ρ') offs hb dst room Y)
    (B := fun c => c.data.regs regHp + Y) hB1 rfl
    (fun c _ hc => by
      obtain ⟨-, hk⟩ := framePre_head hc
      obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
      dsimp only [List.headD] at hk ⊢
      simp [qSeg1, loadSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
        RAMBinOp.eval, Function.update, regD, regFp, regHp] at hk hwin hbhp ⊢; omega)
  have hBS_tch := blockExitsHaltTouchedWhere_of_det (P := P) hSB (hSer.2 x) (fun _ _ h => h)
  have hH_tch := blockExitsHaltTouchedWhere_seq
    (block_mono hH1
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, _, hwin, hbhp, hfit, -⟩ := hc
        dsimp only [List.headD] at hk ⊢
        exact qSeg1_safe _ c (fits_mono hfit (by omega)))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl)
    hB1_tch.toBlockHaltTouchedWhere hBS_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₁ _ hc _ _ ⟨e1, _⟩ => by
      subst c₁
      obtain ⟨hR, -⟩ := framePre_head hc
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact fits_mono hfit (by omega)⟩,
        by rw [hC]; omega⟩)
  let PreQ : RAMCfg numRegs → Prop := fun c =>
    (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
      c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
    c.data.regs regQ = (qEnc I g x).length ∧
    c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
    (packBits w (qEnc I g x)).length ≤ tS x ∧
    0 < hb ∧ hb ≤ c.data.regs regHp ∧
    c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y)
  have hTail : ∀ a, P ⟨g, x⟩ a → A₀ g x a →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (4 + lS) + 1)
        (lG + 4 + lD + 3)
        (TailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) (qEnc I g x) hb dst
          (tD (bsf a).length))
        (fun qc => qc.data.regs regC +
          (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + tD (bsf a).length) :=
    fun a hPa ha => queryTailN_clamp_exitsHT hw g x a (cl a) hPa ha hG' hB3 hKD hD' hB4 (bsf a)
      (hbsf a ha).1 (hbsf a ha).2
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQH := queryAfterHead_exitsHT (PreQ := PreQ) (B := fun c => c.data.regs regHp + Y) x
    (by omega) hIQ
    (fun c ⟨_, hQ, _, hle, _, _, _, hF⟩ => by
      rw [hQ, ← packBits_length hw]
      exact fits_mono hF (by omega))
    (fun c ⟨⟨_, ws, hO, hm⟩, hQ, _⟩ => by
      obtain ⟨hwsl, _, rest, hdec⟩ := hOutX _ _ hO
      have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
        rw [hQ, ← packBits_length hw, hwsl]
      refine ⟨rest, ?_⟩
      unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec)
    (fun _ hc => hc.2.1)
    hG' hTail
    (fun c a _ ⟨_, hQ, hC, hle, _⟩ _ ha => by
      have h1 := hL a ha
      have h2 := packBits_length_le hw (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
      rw [hQ, ← packBits_length hw, hC]
      exact ⟨by omega, by omega⟩)
    (fun c a _ ⟨_, hQ, hC, hle, h0, hbhp, hfd, hF⟩ _ ha => by
      have h1 := hL a ha
      have h2 := packBits_length_le hw (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
      have h3 := hmD (hbsL a ha)
      refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]
        exact fits_mono hF
          (show c.data.regs regC +
            (packBits w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)).length ≤ _ by
            omega)
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
      · rw [hne c a regHp (by decide)]; exact hbhp
      · rw [hne c a regFp (by decide)]; exact hfd
      · rw [hne c a regC (by decide)]
        exact fits_mono hF
          (show c.data.regs regC +
            (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + tD (bsf a).length ≤ _
            by omega)
      · rw [hne c a regC (by decide)]; omega)
  let PreAll : RAMCfg numRegs → Prop := fun c =>
    FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
      compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
  have hAll := blockExitsHaltTouchedWhere_seq
    (PreA := PreAll)
    hH_spec
    (hH_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
    hQH
    (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
    (fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => by
      subst c₂
      obtain ⟨-, hk⟩ := framePre_head hFP
      obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
      obtain ⟨hwslen, hn, -⟩ := hOutX _ _ hO
      have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKS2, hFp1]
      have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
        rw [hhp, hHp1]
      exact ⟨⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn,
        by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
        by rw [hhp']; exact hbhp, by rw [hfp]; omega, by rw [hhp']; exact hfit⟩,
        by rw [hhp']⟩)
  rw [show lS + lG + lD + 12 = (4 + lS) + (1 + (lG + 4 + lD + 3)) by omega]
  exact hAll.toBlockHaltTouchedWhere

/-- **Closed `QueryCodeOKOnHT` for `fsaeadPubQC`** (`pubRed` / `dynFsPubRed`). -/
theorem fsaeadPubQC_okOnHT {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0))).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inl o)) x y)
      (_hPub : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀)
            (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) y).length ≤
          fsPubAnsCap ℓ q g₀),
      QueryCodeOKOnHT (O := atomicFsOps ℓ Pt C encT) P w RAMMacros.none (aEnc ℓ Pt)
        (fsPubPadA ℓ Pt C encT w hw0 n q) 35 (fun g => g.isLeft = true)
        (fsaeadPubQC ℓ Pt C encT w hw0 n q) := by
  intro _ _ P hPA hPub
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0
  let B := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (FsPubG Pt ℓ) hPtL (lawful_fsPubG_domain Pt ℓ hPtL)
  have hok0 := fsaeadPubQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapPub
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_okHT_adv fsPubG_sigma_split hI hw0 hw192 hPtL
      (lawful_fsPubG_domain Pt ℓ hPtL) hPt hcapP (fun _ _ _ => Iff.rfl) o (hok0 (.inl (.inl o)) hU)
      P (hPA o)
  · exact nomatch hs
  · let gTag : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
        (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    refine PrimOKCHT.of_primOKC (hok0 gTag hU) (fun Δ => ?_)
    let S0 := fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let cap := fsPubAnsCap ℓ q g₀
    let tCod := (fsaeadPubTargetIface ℓ Pt).cod g₀
    let hadm := fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀
    let hnt := adm_noTbl tCod hadm
    have hcap58 : Fits w (2 ^ 58 - 1) :=
      lt_of_lt_of_le (by decide : 2 ^ 58 - 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).dom g).denote)) =
        some (⟨gTag, x⟩, []) := fun x => by
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []; simp only [List.append_nil] at hd; rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_inr
        (padPrimBij ℓ Pt (FsPubG Pt ℓ) (fsCovAdv ℓ Pt C encT (FsPubG Pt ℓ))
          (fsaeadPubTargetIfaceR ℓ Pt w hw0))
        hI g₀ x ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀ x)
    have hA₀_iff : ∀ x y, padWireAnsA hI cap gTag x y ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap := fun x y => by
      change ((OracleRangeCodec.codec (G := FsPubG Pt ℓ)
          ((fsaeadPubWireBij ℓ Pt).toQ g₀ x)).encode
          ((fsaeadPubWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ cap ↔ _
      rw [← fsaeadPub_ans_layEnc g₀ x y]
    refine ⟨fun ρ => 35 * (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
        (fsaeadPubTargetIfaceR ℓ Pt w hw0)).qCost gTag +
        (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ gTag (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => ?_⟩
    cases ρ with
    | cons x ρ' =>
      simp only [envHead_cons]
      dsimp only [fsaeadPubQC, gTag] at hblk ⊢
      exact blockHaltTouched_codeQueryN_clamp
        (O := atomicFsOps ℓ Pt C encT)
        (I := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0))
        (A := fsPubPadA ℓ Pt C encT w hw0 n q)
        (A₀ := padWireAnsA hI cap) (KeepD := (· = regFp)) P hw0 gTag
        (clampNat (2 ^ 58 - 1) tCod hnt)
        (nwSerCode_length S0 regX)
        (pqLenGuardBlk_length cap) (sLayPtDesCodeCap_length w hw0 (2 ^ 58 - 1) tCod hnt)
        serKeepN_regFp_regQ rfl hroom hblk x ρ' _
        (fun o'' hBS =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (fsaeadPubChalSer_t w regQ_ge13 [true] g₀) RAMMacros.none p
            o'' hb regX hBS)
        (fun n0 ws ⟨hws, hn0⟩ => by
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
            fsaeadPubChalSer_bits_inr w regQ_ge13 g₀ x
          rw [hb_eq] at hws hn0
          obtain ⟨k, -, he⟩ := packBits_spec hw0 (BitCodec.encode (B.toQ gTag x))
          refine ⟨congrArg List.length hws, hn0, [], ?_⟩
          rw [hws, hn0, he, List.take_left]; exact hdec x)
        (fun o'' hBG =>
          pqLenGuardBlk_pad_aGuardTagHT fsPubG_sigma_split hI P gTag (fun _ _ => Iff.rfl)
            (hcapPub g₀) hBG (fun x' y' hp => (hA₀_iff x' y').mpr (hPub g₀ x' y' hp)))
        (fun o'' hBD => by
          have h0 := sLayPt_desFOKNT_clamp (spec := wireSpec
              (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)))
              hw0 hcap58 hPt tCod hadm RAMMacros.none p o'' hb hBD
          let InCap : List Bool → tCod.denote → Prop := fun bs v =>
            bs.length ≤ cap ∧ ∃ y,
              bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y ∧ Fits w bs.length ∧
              v = clampNat (2 ^ 58 - 1) tCod hnt y
          have h0Cap : DesFOKNT (spec := wireSpec
              (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)))
              w RAMMacros.none (aEnc ℓ Pt) p o'' (sLayPtDesLenCap w hw0 (2 ^ 58 - 1) tCod hnt) hb
              regC regQ regT regX (· = regFp) tCod (ndesTD (sLayPt ℓ Pt tCod hnt) w) InCap :=
            ⟨fun pre bs v ⟨_, hy⟩ => h0.1 pre bs v hy,
             fun pre bs v ⟨_, hy⟩ => h0.2 pre bs v hy⟩
          exact desFOKNT_mono_tD (tD' := fun _ => ndesTD (sLayPt ℓ Pt tCod hnt) w cap) h0Cap
            (fun bs _ ⟨hle, _⟩ => ndesTD_mono (sLayPt ℓ Pt tCod hnt) w hle))
        (fun y hy₀ => by
          have hle := (hA₀_iff x y).mp hy₀
          have hlay := fsaeadPub_ans_layEnc g₀ x y
          have hsp := primAdd_pair_split fsPubG_sigma_split (B.toQ gTag x) (B.ansFwd gTag x y)
          refine ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y,
            ⟨hle, y, rfl, fits_mono (hcapPub g₀) hle, rfl⟩, ?_⟩
          change BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain,
                  (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Range q') =
            BitCodec.encode (B.toQ gTag x) ++ _
          rw [hsp]; congr 1; exact hlay.symm)
        (L := fun z => (S0.bits z).length + cap) (tG := fun _ => 4)
        (fun y hy₀ => by
          have hsp := primAdd_pair_split fsPubG_sigma_split (B.toQ gTag x) (B.ansFwd gTag x y)
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
            fsaeadPubChalSer_bits_inr w regQ_ge13 g₀ x
          change (BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain,
                  (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Range q')).length ≤
            (S0.bits x).length + cap
          rw [hsp, List.length_append, ← hb_eq]
          exact Nat.add_le_add_left hy₀ _)
        (fun _ _ _ => le_rfl)
        (Nat.le_add_left _ _)
  · exact Bool.noConfusion hU

/-- **Closed `QueryCodeOKOnHT` for `slotOtccaQC`** (`slotSaltRed`, `slotWireRed`, `multiRed`,
`multiRedAuth` + dynamic counterparts). -/
theorem slotOtccaQC_okOnHT {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0))).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y)
      (_hSlot : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y),
      QueryCodeOKOnHT (O := atomicFsOps ℓ Pt C encT) P w RAMMacros.none (aEnc ℓ Pt)
        (fsSlotPadA ℓ Pt C encT w hw0 n) 35 (fun g => g.isLeft = true)
        (slotOtccaQC ℓ Pt C encT w hw0 n) := by
  intro _ _ P hPA hSlot
  let hI := slotOtccaWireSurjR ℓ Pt w hw0
  let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (SlotG Pt ℓ) hPtL (lawful_slotG_domain Pt ℓ hPtL)
  have hok0 := slotOtccaQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapS
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_okHT_adv slotG_sigma_split hI hw0 hw192 hPtL
      (lawful_slotG_domain Pt ℓ hPtL) hPt hcapP (fun _ _ _ => Iff.rfl) o (hok0 (.inl (.inl o)) hU)
      P (hPA o)
  · exact nomatch hs
  · let gTag : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    refine PrimOKCHT.of_primOKC (hok0 gTag hU) (fun Δ => ?_)
    let S0 := slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let cap := fsSlotAnsCap ℓ g₀
    let tCod := (slotOtccaTargetIface ℓ Pt).cod g₀
    let hadm := slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀
    have hfl : tyFlat tCod = true := by cases g₀ <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases g₀ <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := by
      cases g₀ <;>
        (dsimp only [tCod, slotOtccaTargetIface, flatDesConst, PlainT, B, U64, wireSaltCtT]; omega)
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote)) =
        some (⟨gTag, x⟩, []) := fun x => by
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []; simp only [List.append_nil] at hd; rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_inr
        (padPrimBij ℓ Pt (SlotG Pt ℓ) (fsCovAdv ℓ Pt C encT (SlotG Pt ℓ))
          (slotOtccaTargetIfaceR ℓ Pt w hw0))
        hI g₀ x ((slotOtccaWireBij ℓ Pt).ofQ_toQ g₀ x)
    have hAg : ∀ x y, fsSlotPadA ℓ Pt C encT w hw0 n gTag x y ↔
        padWireAnsA hI cap gTag x y := fun x y => by
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap ↔
        ((OracleRangeCodec.codec (G := SlotG Pt ℓ)
          ((slotOtccaWireBij ℓ Pt).toQ g₀ x)).encode
          ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ cap
      rw [slotOtcca_ans_layEnc g₀ x y]
    refine ⟨fun ρ => 35 * (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0)).qCost gTag +
        (slotOtccaQC ℓ Pt C encT w hw0 n).XQ gTag (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => ?_⟩
    cases ρ with
    | cons x ρ' =>
      simp only [envHead_cons]
      dsimp only [slotOtccaQC, gTag] at hblk ⊢
      exact blockHaltTouched_codeQueryN (KeepD := (· = regFp)) P hw0 gTag (nwSerCode_length S0 regX)
        (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw0 tCod hnt) serKeepN_regFp_regQ rfl
        hroom hblk x ρ' _
        (fun o'' hBS =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (slotOtccaChalSer_t w regQ_ge13 [true] g₀) RAMMacros.none p
            o'' hb regX hBS)
        (fun n0 ws ⟨hws, hn0⟩ => by
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
            slotOtccaChalSer_bits_inr w regQ_ge13 g₀ x
          rw [hb_eq] at hws hn0
          obtain ⟨k, -, he⟩ := packBits_spec hw0 (BitCodec.encode (B.toQ gTag x))
          refine ⟨congrArg List.length hws, hn0, [], ?_⟩
          rw [hws, hn0, he, List.take_left]; exact hdec x)
        (fun o'' hBG =>
          pqLenGuardBlk_pad_aGuardTagHT slotG_sigma_split hI P gTag hAg (hcapS g₀) hBG (hSlot g₀))
        (fun o'' hBD =>
          sLayPt_desFOKNT_flat hw0 hPt tCod hadm hfl RAMMacros.none p o'' hb (· = regFp)
            (fun i hi => keep_fp_st_ok i (Or.inl hi))
            (fun _ => 66 * cap + 2 ^ 16)
            (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
            (fun bs v ⟨hbs, hle⟩ =>
              ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcapS g₀) (hbs ▸ hle)), by omega⟩)
            hBD)
        (fun y hy => by
          have hlay := slotOtcca_ans_layEnc g₀ x y
          have hsp := primAdd_pair_split slotG_sigma_split (B.toQ gTag x) (B.ansFwd gTag x y)
          refine ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y, ⟨rfl, hy⟩, ?_⟩
          change BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain,
                  (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Range q') =
            BitCodec.encode (B.toQ gTag x) ++ _
          rw [hsp]; congr 1; exact hlay.symm)
        (L := fun z => (S0.bits z).length + cap) (tG := fun _ => 4)
        (fun y hy => by
          have hy₀ := (hAg x y).mp hy
          have hsp := primAdd_pair_split slotG_sigma_split (B.toQ gTag x) (B.ansFwd gTag x y)
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
            slotOtccaChalSer_bits_inr w regQ_ge13 g₀ x
          change (BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain,
                  (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Range q')).length ≤
            (S0.bits x).length + cap
          rw [hsp, List.length_append, ← hb_eq]
          exact Nat.add_le_add_left hy₀ _)
        (fun _ _ _ => le_rfl)
        (Nat.le_add_left _ _)
  · exact Bool.noConfusion hU

/-- **Closed `QueryCodeOKOnHT` for `saltPrfQC`** (`lSaltRed` / `dynFsLSaltRed`). -/
theorem saltPrfQC_okOnHT {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0))).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y)
      (_hSalt : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y),
      QueryCodeOKOnHT (O := atomicFsOps ℓ Pt C encT) P w RAMMacros.none (aEnc ℓ Pt)
        (fsSaltPadA ℓ Pt C encT w hw0 n) 35 (fun g => g.isLeft = true)
        (saltPrfQC ℓ Pt C encT w hw0 n) := by
  intro _ _ P hPA hSalt
  let hI := saltPrfWireSurjR ℓ Pt w hw0
  let B := fsPadSurj ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + SaltPrfG).Domain :=
    lawful_primAdd_domain ℓ Pt SaltPrfG hPtL lawful_saltPrfG_domain
  have h2048 : Fits w 2048 :=
    lt_of_lt_of_le (by decide : 2048 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
  have hok0 := saltPrfQC_ok C encT hw0 hw hw192 hPtL hPt hcapP
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_okHT_adv saltPrfG_sigma_split hI hw0 hw192 hPtL lawful_saltPrfG_domain
      hPt hcapP (fun _ _ _ => Iff.rfl) o (hok0 (.inl (.inl o)) hU) P (hPA o)
  · exact nomatch hs
  · cases g₀
    let gTag : (fsPadIface ℓ Pt C encT SaltPrfG
        (saltPrfTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr ()))
    refine PrimOKCHT.of_primOKC (hok0 gTag hU) (fun Δ => ?_)
    let S0 := saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]
    let tCod := (saltPrfTargetIface ℓ Pt).cod ()
    let hadm := saltPrfCod_adm (ℓ := ℓ) (Pt := Pt)
    let hnt := adm_noTbl tCod hadm
    have hfc : flatDesConst tCod ≤ 1024 := by
      dsimp only [tCod, saltPrfTargetIface, derivedMsgKeysT, flatDesConst, B, BV256]; omega
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)).dom g).denote)) =
        some (⟨gTag, x⟩, []) := fun x => by
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + SaltPrfG).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []; simp only [List.append_nil] at hd; rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_inr
        (padPrimBij ℓ Pt SaltPrfG (fsCovAdv ℓ Pt C encT SaltPrfG)
          (saltPrfTargetIfaceR ℓ Pt w hw0))
        hI () x ((saltPrfWireBij ℓ Pt).ofQ_toQ () x)
    have hAg : ∀ x y, fsSaltPadA ℓ Pt C encT w hw0 n gTag x y ↔
        padWireAnsA hI 2048 gTag x y := fun x y => by
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ 2048 ↔
        ((OracleRangeCodec.codec (G := SaltPrfG)
          ((saltPrfWireBij ℓ Pt).toQ () x)).encode
          ((saltPrfWireBij ℓ Pt).ansFwd () x y)).length ≤ 2048
      rw [saltPrf_ans_layEnc () x y]
    refine ⟨fun ρ => 35 * (fsPadIface ℓ Pt C encT SaltPrfG
        (saltPrfTargetIfaceR ℓ Pt w hw0)).qCost gTag +
        (saltPrfQC ℓ Pt C encT w hw0 n).XQ gTag (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => ?_⟩
    cases ρ with
    | cons x ρ' =>
      simp only [envHead_cons]
      dsimp only [saltPrfQC, gTag] at hblk ⊢
      exact blockHaltTouched_codeQueryN (KeepD := (· = regFp)) P hw0 gTag (nwSerCode_length S0 regX)
        (pqLenGuardBlk_length 2048) (sLayPtDesCode_length w hw0 tCod hnt) serKeepN_regFp_regQ rfl
        hroom hblk x ρ' _
        (fun o'' hBS =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (saltPrfChalSer_t w regQ_ge13 [true]) RAMMacros.none p
            o'' hb regX hBS)
        (fun n0 ws ⟨hws, hn0⟩ => by
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
            saltPrfChalSer_bits_inr w regQ_ge13 x
          rw [hb_eq] at hws hn0
          obtain ⟨k, -, he⟩ := packBits_spec hw0 (BitCodec.encode (B.toQ gTag x))
          refine ⟨congrArg List.length hws, hn0, [], ?_⟩
          rw [hws, hn0, he, List.take_left]; exact hdec x)
        (fun o'' hBG =>
          pqLenGuardBlk_pad_aGuardTagHT saltPrfG_sigma_split hI P gTag hAg h2048 hBG (hSalt ()))
        (fun o'' hBD =>
          sLayPt_desFOKNT_flat hw0 hPt tCod hadm rfl RAMMacros.none p o'' hb (· = regFp)
            (fun i hi => keep_fp_st_ok i (Or.inl hi))
            (fun _ => 66 * 2048 + 2 ^ 16)
            (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ 2048)
            (fun bs v ⟨hbs, hle⟩ =>
              ⟨hbs, valFitsW_of_layNoNatTag _ rfl v (fits_mono h2048 (hbs ▸ hle)), by omega⟩)
            hBD)
        (fun y hy => by
          have hlay := saltPrf_ans_layEnc () x y
          have hsp := primAdd_pair_split saltPrfG_sigma_split (B.toQ gTag x) (B.ansFwd gTag x y)
          refine ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y, ⟨rfl, hy⟩, ?_⟩
          change BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + SaltPrfG).Domain,
                  (sessPrimSpec ℓ Pt + SaltPrfG).Range q') =
            BitCodec.encode (B.toQ gTag x) ++ _
          rw [hsp]; congr 1; exact hlay.symm)
        (L := fun z => (S0.bits z).length + 2048) (tG := fun _ => 4)
        (fun y hy => by
          have hy₀ := (hAg x y).mp hy
          have hsp := primAdd_pair_split saltPrfG_sigma_split (B.toQ gTag x) (B.ansFwd gTag x y)
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
            saltPrfChalSer_bits_inr w regQ_ge13 x
          change (BitCodec.encode
              (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
                Σ q' : (sessPrimSpec ℓ Pt + SaltPrfG).Domain,
                  (sessPrimSpec ℓ Pt + SaltPrfG).Range q')).length ≤
            (S0.bits x).length + 2048
          rw [hsp, List.length_append, ← hb_eq]
          exact Nat.add_le_add_left hy₀ _)
        (fun _ _ _ => le_rfl)
        (Nat.le_add_left _ _)
  · exact Bool.noConfusion hU

/-- **Closed `QueryCodeOKOnHT` for `fsCoinQC`** (`prgRedZero`, `prgRedAuth` + dynamic counterparts). -/
theorem fsCoinQC_okOnHT {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    ∀ (P : ∀ q' : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
        (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y),
      QueryCodeOKOnHT (O := atomicFsOps ℓ Pt C encT) P w RAMMacros.none (aEnc ℓ Pt)
        (fsCoinPadA ℓ Pt C encT w hw0 n) 35 (fun g => g.isLeft = true)
        (fsCoinQC ℓ Pt C encT w hw0 n) := by
  intro _ _ P hPA
  have hok0 := fsCoinQC_ok C encT hw0 hw hw192 hPtL hPt hcapP
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_okHT_coin hw0 hw192 hPtL hPt hcapP o (hok0 (.inl (.inl o)) hU) P (hPA o)
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU

/-! ### 2.2 Closed `ExtOKCHaltOn`, `wireOtccaQC_okArgOnHT`, `asmCompileComp_okOn_at_HT`, & `GenOKCHT` Across All 9 Static + 9 Dynamic `Fs` Reductions -/

/-- Closed `ExtOKCHaltOn` at `B = 35` for `pubRed` / `dynFsPubRed`'s `ExtCodeC`. -/
theorem fsaeadPubEC_extOKCHaltOn {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀))
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) :
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0))).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inl o)) x y)
      (_hPub : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀)
            (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) y).length ≤
          fsPubAnsCap ℓ q g₀),
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt)
        (fsPubPadA ℓ Pt C encT w hw0 n q) 35 E
        (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0)
          (fsaeadPubQC ℓ Pt C encT w hw0 n q) concreteCompMapCfmCode) := by
  intro _ _ P hPA hPub
  exact asmExtOKCHaltOn P (fun g => g.isLeft = true) _ _ _ (by decide)
    (fsAdvSampCode_ok35HT (FsPubG Pt ℓ) hw RAMMacros.none P _)
    (fsaeadPubQC_okOnHT C encT hw0 hw hw192 hPtL hPt hcapP hcapPub P hPA hPub)
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

/-- Closed `ExtOKCHaltOn` at `B = 35` for `slotSaltRed`, `slotWireRed`, `multiRed`, `multiRedAuth`
(+ dynamic counterparts). -/
theorem slotOtccaEC_extOKCHaltOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀))
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0))).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y)
      (_hSlot : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y),
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt)
        (fsSlotPadA ℓ Pt C encT w hw0 n) 35 E
        (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
          (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode) := by
  intro _ _ P hPA hSlot
  exact asmExtOKCHaltOn P (fun g => g.isLeft = true) _ _ _ (by decide)
    (fsAdvSampCode_ok35HT (SlotG Pt ℓ) hw RAMMacros.none P _)
    (slotOtccaQC_okOnHT C encT hw0 hw hw192 hPtL hPt hcapP hcapS P hPA hSlot)
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

/-- Closed `ExtOKCHaltOn` at `B = 35` for `lSaltRed` / `dynFsLSaltRed`'s `ExtCodeC`. -/
theorem saltPrfEC_extOKCHaltOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) :
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0))).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y)
      (_hSalt : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y),
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt)
        (fsSaltPadA ℓ Pt C encT w hw0 n) 35 E
        (asmExtCodeC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0)
          (saltPrfQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode) := by
  intro _ _ P hPA hSalt
  exact asmExtOKCHaltOn P (fun g => g.isLeft = true) _ _ _ (by decide)
    (fsAdvSampCode_ok35HT SaltPrfG hw RAMMacros.none P _)
    (saltPrfQC_okOnHT C encT hw0 hw hw192 hPtL hPt hcapP P hPA hSalt)
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

/-- Closed `ExtOKCHaltOn` at `B = 35` for `prgRedZero`, `prgRedAuth` (+ dynamic counterparts). -/
theorem fsCoinEC_extOKCHaltOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    ∀ (P : ∀ q' : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
        (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y),
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt)
        (fsCoinPadA ℓ Pt C encT w hw0 n) 35 E
        (asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw0)
          (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode) := by
  intro _ _ P hPA
  exact asmExtOKCHaltOn P (fun g => g.isLeft = true) _ _ _ (by decide)
    (fsCoinSampCode_ok35HT hw RAMMacros.none P _)
    (fsCoinQC_okOnHT C encT hw0 hw hw192 hPtL hPt hcapP P hPA)
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

private theorem compOKGAt_mono_time {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {p : RAMProgram numRegs} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time time' : Env Γ → Nat} {ρ : Env Γ} {hb : Nat}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (h : CompOKGAt w M enc A p o len cm offs dst room time ρ hb F) (ht : time ρ ≤ time' ρ) :
    CompOKGAt w M enc A p o len cm offs dst room time' ρ hb F :=
  ⟨h.1, h.2.mono (fun _ hc => ⟨FramePre.mono_head hc.1 ht, hc.2⟩)
    (fun _ _ _ _ ⟨hd, hv⟩ => ⟨(Mid.ofDisc hd).discipline ht hd.2.2.2.1, hv⟩) ht⟩

private theorem primOKCOnHT_of_primOKCOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → Nat}
    (hOK : PrimOKCOn w M enc A g len req Qx cmP Y)
    (hT : ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
      ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
        BlockAt p o (g offs dst o) → ∀ (x : d.denote), Qx x → ∀ (ρ : Env Δ) (hb : Nat),
          BlockHaltTouchedWhere (spec := wireSpec I) P w M p o len
            (fun c => FramePre w enc (.cons x ρ) offs hb dst room (time (.cons x ρ)) c ∧
              compFitsW w enc A (cmP Δ) (.cons x ρ))
            (fun c => c.data.regs regHp + time (.cons x ρ))) :
    PrimOKCOnHT P Qx w M enc A g len req cmP Y := by
  refine ⟨hOK.1, fun Δ => ?_⟩
  obtain ⟨t₁, hb₁, ok₁⟩ := hOK.2 Δ
  obtain ⟨t₂, hb₂, ok₂⟩ := hT Δ
  refine ⟨fun ρ => max (t₁ ρ) (t₂ ρ), fun x ρ => max_le (hb₁ x ρ) (hb₂ x ρ),
    fun p offs dst room o hr hblk x hx ρ hb => ?_⟩
  obtain ⟨F, hF⟩ := ok₁ p offs dst room o hr hblk x ρ hx hb
  exact ⟨⟨F, compOKGAt_mono_time hF (le_max_left _ _)⟩,
    (ok₂ p offs dst room o hr hblk x hx ρ hb).mono
      (fun _ _ hc => ⟨FramePre.mono_head hc.1 (le_max_right _ _), hc.2⟩)
      (fun _ _ _ => Nat.add_le_add_left (le_max_right _ _) _)⟩

private theorem primOKCOnHT_toPrimOKCOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → Nat}
    (h : PrimOKCOnHT P Qx w M enc A g len req cmP Y) :
    PrimOKCOn w M enc A g len req Qx cmP Y :=
  ⟨h.1, fun Δ =>
    let ⟨time, ht, hok⟩ := h.2 Δ
    ⟨time, ht, fun p offs dst room o hr hblk x ρ hx hb =>
      (hok p offs dst room o hr hblk x hx ρ hb).1⟩⟩

/-- **Closed `QueryCodeOKArgOnHT` for `wireOtccaQC`** (`lWireRed` / `dynFsLWireRed`). -/
theorem wireOtccaQC_okArgOnHT {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapW : ∀ g₀, Fits w (fsWireAnsCap ℓ n g₀)) :
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT (WireG ℓ)
          (wireOtccaTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec (fsPadIface ℓ Pt C encT (WireG ℓ)
          (wireOtccaTargetIfaceR ℓ Pt w hw0))).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y →
        fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y)
      (_hWire : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y),
      QueryCodeOKArgOnHT (O := atomicFsOps ℓ Pt C encT) P w RAMMacros.none (aEnc ℓ Pt)
        (fsWirePadA ℓ Pt C encT w hw0 n) 35
        (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x)
        (wireOtccaQC ℓ Pt C encT w hw0 n) := by
  intro _ _ P hPA hWire
  let hI := wireOtccaSurjR ℓ Pt w hw0
  let Spad := fsPadSurj ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + WireG ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (WireG ℓ) hPtL (lawful_wireG_domain ℓ)
  have hok0 := wireOtccaQC_okAt C encT hw0 hw hw192 hPtL hPt hcapP hcapW
  rintro ((o | ⟨_, hs⟩ | g₀) | r)
  · have hcov : PrimOKC (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
        (fsWirePadA ℓ Pt C encT w hw0 n)
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).1
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
        (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT (WireG ℓ)
          (wireOtccaTargetIfaceR ℓ Pt w hw0)) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * (fsPadIface ℓ Pt C encT (WireG ℓ)
          (wireOtccaTargetIfaceR ℓ Pt w hw0)).qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) :=
      ⟨(hok0 (.inl (.inl o))).1, fun Δ =>
        let ⟨t0, ht0, h0⟩ := (hok0 (.inl (.inl o))).2 Δ
        ⟨t0, ht0, fun p offs dst room o1 hr hblk ρ hb => by
          cases ρ with
          | cons x ρ' => exact h0 p offs dst room o1 hr hblk x ρ' ⟨rfl, trivial⟩ hb⟩⟩
    exact PrimOKCHT.toOn (fsCovPrimCode_okHT_adv wireG_sigma_split hI hw0 hw192 hPtL
      (lawful_wireG_domain ℓ) hPt hcapP (fun _ _ _ => Iff.rfl) o hcov P (hPA o))
  · exact nomatch hs
  · let gTag : (fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    refine primOKCOnHT_of_primOKCOn (hok0 gTag) (fun Δ => ?_)
    let cap := fsWireAnsCap ℓ n g₀
    let tCod := (wireOtccaTargetIface ℓ Pt).cod g₀
    let hadm := wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀
    have hfl : tyFlat tCod = true := by cases g₀ <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases g₀ <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := by
      cases g₀ <;>
        (dsimp only [tCod, wireOtccaTargetIface, wireSignalHdrT, flatDesConst, PlainT, B, U64,
          _root_.ReductionDsl.PK, _root_.ReductionDsl.U32]; omega)
    have hAg : ∀ x y, fsWirePadA ℓ Pt C encT w hw0 n gTag x y ↔
        padWireAnsA hI cap gTag x y := fun x y => by
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap ↔
        ((OracleRangeCodec.codec (G := WireG ℓ)
          ((wireOtccaSurj ℓ Pt).toQ g₀ x)).encode
          ((wireOtccaSurj ℓ Pt).ansFwd g₀ x y)).length ≤ cap
      rw [wireOtcca_ans_layEnc g₀ x y]
    have hEncLen : ∀ x : ((wireOtccaTargetIface ℓ Pt).dom g₀).denote,
        (BitCodec.encode (Spad.toQ gTag x)).length =
          2 + 528 +
            match g₀, x with
            | .enc, (_, hm) =>
                ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
                  (.prod wireSignalHdrT PlainT) (by rfl) [true]).bits hm).length
            | .dec, (_, wc) =>
                ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
                  (.prod (B 32) U64) (by rfl) [true]).bits wc).length := fun x => by
      change (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length = _
      rw [← wireOtccaChalNSer_bits ℓ Pt hw0 g₀ x]
      cases g₀ <;> rcases x with ⟨ad, rest⟩ <;>
        (dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66]
         simp only [List.length_append, List.length_cons, List.length_nil, vector_bv8_length]
         omega)
    refine ⟨fun ρ => 35 * (fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w hw0)).qCost gTag +
        (wireOtccaQC ℓ Pt C encT w hw0 n).XQ gTag (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk x ⟨_, hgx⟩ ρ' hb => ?_⟩
    dsimp only [envHead_cons, wireOtccaQC, gTag] at hblk ⊢
    exact blockHaltTouched_codeQueryN (KeepD := (· = regFp)) P hw0 gTag
      (wireOtccaChalSerCode_length ℓ Pt w g₀) (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt) serKeepN_regFp_regQ rfl hroom hblk x ρ' _
      (fun o'' hBS => wireOtccaChalSerCode_serFOKT hw0 RAMMacros.none p g₀ o'' hb hBS)
      (fun n0 ws ⟨hws, hn0⟩ => by
        obtain ⟨k, -, he⟩ := packBits_spec hw0
          (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) : (sessPrimSpec ℓ Pt + WireG ℓ).Domain))
        refine ⟨congrArg List.length hws, hn0, [], ?_⟩
        rw [hws, hn0, he, List.take_left]
        exact lWireAd66_decode_encode (C := C) (encT := encT) hDomL gTag x hgx)
      (fun o'' hBG =>
        pqLenGuardBlk_pad_aGuardTagHT wireG_sigma_split hI P gTag hAg (hcapW g₀) hBG (hWire g₀))
      (fun o'' hBD =>
        sLayPt_desFOKNT_flat hw0 hPt tCod hadm hfl RAMMacros.none p o'' hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcapW g₀) (hbs ▸ hle)), by omega⟩)
          hBD)
      (fun y hy => by
        have hlay := wireOtcca_ans_layEnc g₀ x y
        have hsp := primAdd_pair_split wireG_sigma_split (Spad.toQ gTag x) (Spad.ansFwd gTag x y)
        refine ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y, ⟨rfl, hy⟩, ?_⟩
        change BitCodec.encode
            (⟨Spad.toQ gTag x, Spad.ansFwd gTag x y⟩ :
              Σ q' : (sessPrimSpec ℓ Pt + WireG ℓ).Domain,
                (sessPrimSpec ℓ Pt + WireG ℓ).Range q') =
          BitCodec.encode (Spad.toQ gTag x) ++ _
        rw [hsp]; congr 1; exact hlay.symm)
      (L := fun z => (BitCodec.encode (Spad.toQ gTag z)).length + cap) (tG := fun _ => 4)
      (fun y hy => by
        have hy₀ := (hAg x y).mp hy
        have hsp := primAdd_pair_split wireG_sigma_split (Spad.toQ gTag x) (Spad.ansFwd gTag x y)
        change (BitCodec.encode
            (⟨Spad.toQ gTag x, Spad.ansFwd gTag x y⟩ :
              Σ q' : (sessPrimSpec ℓ Pt + WireG ℓ).Domain,
                (sessPrimSpec ℓ Pt + WireG ℓ).Range q')).length ≤
          (BitCodec.encode (Spad.toQ gTag x)).length + cap
        rw [hsp, List.length_append]
        exact Nat.add_le_add_left hy₀ _)
      (fun _ _ _ => le_rfl)
      (by
        have hEL := hEncLen x
        cases g₀ <;> rcases x with ⟨ad, rest⟩ <;>
          (dsimp only [wireOtccaChalTSer, cap] at hEL ⊢; omega))
  · exact ⟨fun _ _ _ => rfl, fun _ =>
      ⟨fun _ => 0, fun _ _ => Nat.zero_le _,
       fun _ _ _ _ _ _ _ _ hx => Bool.noConfusion hx.1⟩⟩

private theorem compHaltTouchedWhere_bind_gsupp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t u : Ty S}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o lc lk : Nat)
    (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : CompOKGHT P w M enc A p o lc c offs (dst + 1) (room - 1) tc)
    (hk : ∀ (ρ : Env Γ) (x : t.denote), x ∈ gsupp I A (wireEval c ρ) → ∀ (hb : Nat),
      (∃ F, CompOKGAt w M enc A p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk
        (.cons x ρ) hb F) ∧
      BlockHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc) lk
        (fun c' => FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
          (tk (.cons x ρ)) c' ∧ compFitsW w enc A k (.cons x ρ))
        (fun c' => c'.data.regs regHp + tk (.cons x ρ)))
    (hfin : BlockAt p (o + lc + lk) (copyFin (dst + 2) dst)) :
    CompHaltTouchedWhere P w M enc A p o (lc + lk + 6) (Comp.bind c k) offs dst room
      (fun ρ => tc ρ + tK ρ + 6) := by
  intro ρ hb
  obtain ⟨Fc, -, hJc⟩ := hc.1 ρ hb
  let PreK := fun c₁ : RAMCfg numRegs =>
    ∃ x ∈ gsupp I A (wireEval c ρ),
      FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ ∧
      compFitsW w enc A k (.cons x ρ) ∧
      c₁.data.regs regFp + (dst + 2) < hb ∧ hb ≤ c₁.data.regs regHp
  have hFinEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + lc) + lk) 6
      (fun c₂ => c₂.data.regs regFp + (dst + 2) < c₂.data.regs regHp + 6)
      (fun c₂ => c₂.data.regs regHp + 6) := by
    have hblkF : BlockAt p ((o + lc) + lk) (copyFin (dst + 2) dst) := by
      simpa [Nat.add_assoc] using hfin
    simpa [copyFin_length] using
      simple_blockExitsHaltTouchedWhere (P := P) (copyFin (dst + 2) dst) hblkF
        (copyFin_isSimpleAll _ _)
        (fun c₂ _ hlt => copyFin_instrsTouchedBelow (dst + 2) dst hlt (by omega))
  have hKF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc) (lk + 6) PreK
      (fun c₁ => c₁.data.regs regHp + (tK ρ + 6)) := by
    intro Td c₁ res hpc₁ ⟨x, hx, hP₁, hfit₁, hfp_hb, hbh₁⟩ hres
    obtain ⟨⟨Fk, -, hJk⟩, hTk⟩ := hk ρ x hx hb
    have hEx_x : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc) (lk + 6)
        (fun c' => FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
          (tk (.cons x ρ)) c' ∧ compFitsW w enc A k (.cons x ρ))
        (fun c' => c'.data.regs regHp + (tK ρ + 6)) :=
      blockExitsHaltTouchedWhere_seq hJk.toBlockSpec hTk hFinEx
        (fun _ _ h => h)
        (fun _ _ _ => by have := htk ρ x hx; omega)
        (fun c' c₂ _ ⟨hPk, _⟩ _ _ ⟨_, _, hdk, _⟩ => by
          have hfp_eq : c₂.data.regs regFp = c'.data.regs regFp := hdk.1
          have hhp_le : c'.data.regs regHp ≤ c₂.data.regs regHp := hdk.2.1
          have hhp_ub : c₂.data.regs regHp ≤ c'.data.regs regHp + tk (.cons x ρ) := hdk.2.2.1
          have hwin : c'.data.regs regFp + (dst + 2) + (room - 2) ≤ hb := hPk.2.2.2.1
          have hbh' : hb ≤ c'.data.regs regHp := hPk.2.2.2.2.1
          have ht_le := htk ρ x hx
          exact ⟨by omega, by omega⟩)
    exact hEx_x Td c₁ res hpc₁ ⟨hP₁, hfit₁⟩ hres
  have hAll := blockHaltTouchedWhere_seq
    (PreA := fun c₀ => FramePre w enc ρ offs hb dst room (tc ρ + tK ρ + 6) c₀ ∧
      compFitsW w enc A (Comp.bind c k) ρ)
    (B := fun c₀ => c₀.data.regs regHp + (tc ρ + tK ρ + 6))
    hJc.toBlockSpec
    ((hc.2 ρ hb).mono
      (fun c₀ _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
        (fits_bind.1 h.2).1⟩)
      (fun _ _ _ => le_rfl))
    hKF
    (fun c₀ _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (fits_bind.1 h.2).1⟩)
    (fun _ _ _ => by omega)
    (fun c₀ c₁ _ ⟨hP₀, hfit₀⟩ _ _ ⟨a, _, hdc, hga⟩ => by
      have hv := (fits_bind.1 hfit₀).2 a hga
      have htka := htk ρ a hga
      have hP₁ := bind_keyK (tB := tk (.cons a ρ)) hroom (by omega) hP₀ hdc hv.1
      have hhp_ub : c₁.data.regs regHp ≤ c₀.data.regs regHp + tc ρ := hdc.2.2.1
      exact ⟨⟨a, hga, hP₁, hv.2, by have := hP₁.2.2.2.1; omega, hP₁.2.2.2.2.1⟩,
        by omega⟩)
  simpa [Nat.add_assoc] using hAll

private theorem genCHT_queryOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Qx : (I.dom g).denote → Prop} (he_Q : ∀ ρ : Env Γ, Qx (e.eval ρ))
    {ge : Gen} {le re : Nat} {Xe : Env Γ → Nat} {gQ : Gen} {lQ rQ : Nat}
    {XQ : (I.dom g).denote → Nat}
    (hP : PrimOKCOnHT (O := O) P Qx w M enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hE : GenOKT w M enc B ge le re Xe e) :
    GenOKCHT P w M enc A B (codePrim ge le gQ) (le + lQ + 6) (max 3 (max (re + 1) (rQ + 2)))
      (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) := by
  refine GenOKCHT.of_genOKC (genC_queryOn g e he_Q (primOKCOnHT_toPrimOKCOn hP) hE.toGenOK) ?_
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6, fun ρ => ?_, ?_⟩
  · have h1 := hbE ρ; have h2 := hbP (e.eval ρ) ρ
    dsimp only at h2
    simp only [Comp.cost, Nat.mul_add]; omega
  intro p offs dst room o hr hblk ρ hb
  simp only [codePrim] at hblk
  have hE' := hblk.left.left
  have hP' := blockAt_cast (o + le) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + le + lQ) hblk.right
    (by simp only [List.length_append, hlE, hlP]; omega)
  have hBind := compHaltTouchedWhere_bind_gsupp P (Comp.ret e) (Comp.query g (.var .zero))
    offs dst room o le lQ tE tP (fun ρ' => tP (.cons (e.eval ρ') ρ')) (by omega)
    (fun ρ' x hx => by rw [eq_of_mem_gsupp_ret hx])
    (CompOKGHT_ret P e (okE p offs (dst + 1) (room - 1) o (by omega) hE'))
    (fun ρ' x hx hb' => by
      obtain rfl := eq_of_mem_gsupp_ret hx
      exact okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + le) (by omega) hP' _ (he_Q ρ') ρ' hb')
    hfin ρ hb
  refine hBind.mono (fun c₀ _ ⟨hFP, hfit⟩ => ⟨hFP, ?_⟩) (fun _ _ _ => le_rfl)
  obtain ⟨hx, hs⟩ := hfit
  refine fits_bind.2 ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc e ρ hFP.2.2.2.2.2.2 hx,
    trivial, hs⟩

private theorem genCHT_bind_queryOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) {Γ : List (Ty S)} (g : I.Tag)
    (c : Comp O I Γ (I.dom g)) {Qx : (I.dom g).denote → Prop}
    (hc_Q : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → Qx x)
    {gc gQ : Gen} {lc rc lQ rQ : Nat} {Xc X : Env Γ → Nat}
    {Xk : Env (I.dom g :: Γ) → Nat} {XQ : (I.dom g).denote → Nat}
    (hC : GenOKCHT P w M enc A B gc lc rc Xc c)
    (hP : PrimOKCOnHT (O := O) P Qx w M enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hB6 : 6 ≤ B)
    (hXk : ∀ ρ : Env (I.dom g :: Γ), XQ (ρ.get .zero) + 6 ≤ Xk ρ)
    (hX : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ) :
    GenOKCHT P w M enc A B
      (codeLet gc
        (codePrim (compileExpr w E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
          (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g))) gQ)
        lc (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6))
      (lc + (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6) + 6)
      (max 3 (max (rc + 1)
        (max 3 (max (exprReq E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + 1) (rQ + 2)) + 2)))
      X (Comp.bind c (Comp.query g (.var .zero))) := by
  have hOK := genC_bind_queryOn E g c hc_Q hC.toGenOKC (primOKCOnHT_toPrimOKCOn hP) hB6 hXk hX
  refine GenOKCHT.of_genOKC hOK ?_
  have hE0 : GenOKT w M enc B (compileExpr w E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
      (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
      (exprReq E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
      (fun _ => 0) (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) :=
    Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables.genT_var .zero (by omega)
  obtain ⟨hlE, tE, hbE, okE⟩ := hE0
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ (I.dom g :: Γ)
  let lk := exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6
  let tk : Env (I.dom g :: Γ) → Nat := fun ρ' => tE ρ' + tP (.cons (ρ'.get .zero) ρ') + 6
  let tK : Env Γ → Nat := fun ρ => B * (Comp.query g (.var .zero : Expr O (I.dom g :: Γ) _)).cost +
    (X ρ - Xc ρ)
  have htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ := by
    intro ρ x hx
    have h1 := hbE (.cons x ρ); have h2 := hbP x (.cons x ρ)
    have h3 := hXk (.cons x ρ); have h4 := (hX ρ).2 x hx
    dsimp only [tk, tK] at h1 h2 h3 ⊢
    have hgx : (Env.cons x ρ).get .zero = x := rfl
    rw [hgx] at h3 ⊢
    simp only [Comp.cost, Expr.cost, Nat.mul_add, Nat.mul_one] at h1 ⊢
    omega
  refine ⟨fun ρ => tC ρ + tK ρ + 6, fun ρ => ?_, ?_⟩
  · have hc0 := hbC ρ; have hx0 := (hX ρ).1
    dsimp only [tK] at hc0 ⊢; simp only [Comp.cost, Expr.cost, Nat.mul_add, Nat.mul_one] at hc0 ⊢
    omega
  intro p offs dst room o hr hblk
  simp only [codeLet] at hblk
  have hC' := hblk.left.left
  have hK' := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have hfin := blockAt_cast (o + lc + lk) hblk.right
    (by simp only [List.length_append, hlC, codePrim, hlE, hlP, copyFin_length, lk]; omega)
  intro ρ hb
  let e0 : Expr O (I.dom g :: Γ) (I.dom g) := .var .zero
  let le0 := exprLen E e0
  have hC_ok := okC p offs (dst + 1) (room - 1) o (by omega) hC'
  obtain ⟨Fc, -, hJc⟩ := hC_ok.1 ρ hb
  have hKE : BlockAt p (o + lc) (compileExpr w E e0 ((dst + 1) :: offs) (dst + 2 + 1) (o + lc)) :=
    hK'.left.left
  have hKP := blockAt_cast (o + lc + le0) hK'.left.right (by dsimp only [e0, le0]; rw [hlE])
  have hKfin := blockAt_cast (o + lc + le0 + lQ) hK'.right
    (by dsimp only [e0, le0]; simp only [List.length_append, hlE, hlP]; omega)
  have hFin12_blk : BlockAt p ((o + lc + le0) + lQ)
      (copyFin (dst + 2 + 2) (dst + 2) ++ copyFin (dst + 2) dst) := by
    intro i hi
    by_cases hlt : i < 6
    · rw [List.getElem?_append_left (by simp [copyFin_length]; exact hlt)]
      simpa [Nat.add_assoc] using hKfin i (by simp [copyFin_length]; exact hlt)
    · rw [List.getElem?_append_right (by simp [copyFin_length]; omega)]
      simp only [List.length_append, copyFin_length] at hi ⊢
      have hidx : (o + lc + le0) + lQ + i = (o + lc + lk) + (i - 6) := by
        dsimp only [lk, le0, e0]; omega
      rw [hidx]
      exact hfin (i - 6) (by simp only [copyFin_length]; omega)
  have hFin12Ex : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p
      ((o + lc + le0) + lQ) 12
      (fun c₂ => c₂.data.regs regFp + (dst + 2 + 2) < c₂.data.regs regHp + 12)
      (fun c₂ => c₂.data.regs regHp + 12) := by
    have hlen12 : (copyFin (dst + 2 + 2) (dst + 2) ++ copyFin (dst + 2) dst).length = 12 := rfl
    simpa [hlen12] using
      simple_blockExitsHaltTouchedWhere (P := P)
        (copyFin (dst + 2 + 2) (dst + 2) ++ copyFin (dst + 2) dst) hFin12_blk
        rfl
        (fun c₂ _ hlt => by
          rw [instrsTouchedBelow_append]
          refine ⟨copyFin_instrsTouchedBelow (dst + 2 + 2) (dst + 2) hlt (by omega), ?_⟩
          have hfp_c : (execs (copyFin (dst + 2 + 2) (dst + 2)) c₂).data.regs regFp =
              c₂.data.regs regFp := by
            simp [copyFin, loadSlot, storeSlot, execs, exec, _root_.MainSecurity.RAMData.set,
              Computational.Proofs.WordRAM.Compile.Templates.Scalar.r2,
              Computational.Proofs.WordRAM.Compile.Templates.Scalar.r4, regFp]
          exact copyFin_instrsTouchedBelow (dst + 2) dst
            (by rw [hfp_c]; omega) (by rw [hfp_c]; omega))
  let PreK : RAMCfg numRegs → Prop := fun c₁ =>
    ∃ x ∈ gsupp I A (wireEval c ρ),
      FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ ∧
      compFitsW (O := O) w enc A (Comp.query g (.var .zero)) (.cons x ρ) ∧
      c₁.data.regs regFp + (dst + 2 + 2) < hb ∧ hb ≤ c₁.data.regs regHp
  have hKF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc) (lk + 6) PreK
      (fun c₁ => c₁.data.regs regHp + (tK ρ + 6)) := by
    intro Td c₁ res hpc₁ ⟨x, hx, hP₁, hfit₁, hfp_hb, hbh₁⟩ hres
    have hQx : Qx x := hc_Q ρ x hx
    let ρ' : Env (I.dom g :: Γ) := .cons x ρ
    have hE_ret := CompOKGHT_ret (A := A) P e0
      (okE p ((dst + 1) :: offs) (dst + 2 + 1) (room - 2 - 1) (o + lc) (by omega) hKE)
    obtain ⟨Fe, -, hJe⟩ := hE_ret.1 ρ' hb
    obtain ⟨⟨FQ, -, hJQ⟩, hQT⟩ :=
      okP p ((dst + 2 + 1) :: (dst + 1) :: offs) (dst + 2 + 2) (room - 2 - 2) (o + lc + le0)
        (by omega) hKP x hQx ρ' hb
    have hQF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc + le0) (lQ + 12)
        (fun c_q => FramePre w enc (.cons x ρ') ((dst + 2 + 1) :: (dst + 1) :: offs) hb
          (dst + 2 + 2) (room - 2 - 2) (tP (.cons x ρ')) c_q ∧
          compFitsW (O := O) w enc A (Comp.query g (.var .zero)) (.cons x ρ'))
        (fun c_q => c_q.data.regs regHp + (tP (.cons x ρ') + 12)) :=
      blockExitsHaltTouchedWhere_seq hJQ.toBlockSpec hQT hFin12Ex
        (fun _ _ h => h)
        (fun _ _ _ => by omega)
        (fun c_q c₂ _ ⟨hPq, _⟩ _ _ ⟨_, _, hdq, _⟩ => by
          have hfp_eq : c₂.data.regs regFp = c_q.data.regs regFp := hdq.1
          have hhp_le : c_q.data.regs regHp ≤ c₂.data.regs regHp := hdq.2.1
          have hhp_ub : c₂.data.regs regHp ≤ c_q.data.regs regHp + tP (.cons x ρ') := hdq.2.2.1
          have hwin : c_q.data.regs regFp + (dst + 2 + 2) + (room - 2 - 2) ≤ hb := hPq.2.2.2.1
          have hbh' : hb ≤ c_q.data.regs regHp := hPq.2.2.2.2.1
          exact ⟨by omega, by omega⟩)
    have hEQF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc) (lk + 6)
        (fun c' => FramePre w enc ρ' ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk ρ') c' ∧
          compFitsW (O := O) w enc A (Comp.query g (.var .zero)) ρ')
        (fun c' => c'.data.regs regHp + (tK ρ + 6)) := by
      have hSeq := blockExitsHaltTouchedWhere_seq
        (PreA := fun c' => FramePre w enc ρ' ((dst + 1) :: offs) hb (dst + 2) (room - 2)
          (tk ρ') c' ∧ compFitsW (O := O) w enc A (Comp.query g (.var .zero)) ρ')
        (B := fun c' => c'.data.regs regHp + (tK ρ + 6))
        hJe.toBlockSpec
        ((hE_ret.2 ρ' hb).mono
          (fun c' _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 2 + 1)
            (room' := room - 2 - 1) h.1 (Mid.refl (dst + 2) (room - 2) c') (Nat.zero_le _)
            (by omega) (by omega)) (by dsimp only [tk]; omega), trivial⟩)
          (fun _ _ _ => le_rfl))
        hQF
        (fun c' _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 2 + 1)
          (room' := room - 2 - 1) h.1 (Mid.refl (dst + 2) (room - 2) c') (Nat.zero_le _)
          (by omega) (by omega)) (by dsimp only [tk]; omega), trivial⟩)
        (fun _ _ _ => by have := htk ρ x hx; dsimp only [tk, ρ'] at this ⊢; omega)
        (fun c' c_q _ ⟨hPe, hfit_q⟩ _ _ ⟨y, _, hde, hgy⟩ => by
          have hyx : y = x := by
            have h1 := eq_of_mem_gsupp_ret hgy
            simpa [e0, ρ', Expr.eval] using h1
          subst y
          have hgx : (Env.cons x ρ).get .zero = x := rfl
          have htk_le := htk ρ x hx
          have hPq := bind_keyK (dst := dst + 2) (room := room - 2) (tB := tP (.cons x ρ'))
            (by omega) (by dsimp only [tk, ρ']; rw [hgx]; omega) hPe hde hPe.2.2.2.2.2.2.1
          have hhp_ub : c_q.data.regs regHp ≤ c'.data.regs regHp + tE ρ' := hde.2.2.1
          exact ⟨⟨hPq, ⟨trivial, hfit_q.2⟩⟩,
            by dsimp only [tk, ρ'] at htk_le hhp_ub ⊢; rw [hgx] at htk_le; omega⟩)
      have hlen_eq : le0 + (lQ + 12) = lk + 6 := by dsimp only [lk, le0, e0]; omega
      rwa [hlen_eq] at hSeq
    exact hEQF Td c₁ res hpc₁ ⟨hP₁, hfit₁⟩ hres
  have hAll := blockHaltTouchedWhere_seq
    (PreA := fun c₀ => FramePre w enc ρ offs hb dst room (tC ρ + tK ρ + 6) c₀ ∧
      compFitsW w enc A (Comp.bind c (Comp.query g (.var .zero))) ρ)
    (B := fun c₀ => c₀.data.regs regHp + (tC ρ + tK ρ + 6))
    hJc.toBlockSpec
    ((hC_ok.2 ρ hb).mono
      (fun c₀ _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
        (fits_bind.1 h.2).1⟩)
      (fun _ _ _ => le_rfl))
    hKF
    (fun c₀ _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (fits_bind.1 h.2).1⟩)
    (fun _ _ _ => by omega)
    (fun c₀ c₁ _ ⟨hP₀, hfit₀⟩ _ _ ⟨a, _, hdc, hga⟩ => by
      have hv := (fits_bind.1 hfit₀).2 a hga
      have htka := htk ρ a hga
      have hP₁ := bind_keyK (tB := tk (.cons a ρ)) (by omega) (by omega) hP₀ hdc hv.1
      have hhp_ub : c₁.data.regs regHp ≤ c₀.data.regs regHp + tC ρ := hdc.2.2.1
      exact ⟨⟨a, hga, hP₁, hv.2, by have := hP₁.2.2.2.1; omega, hP₁.2.2.2.2.1⟩,
        by omega⟩)
  simpa [lk, le0, e0, Nat.add_assoc] using hAll

private def compXBQueryInvHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (EC : ExtCodeC O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → (Env Γ → Nat) → Prop
  | _, _, .query g e, X => ∀ ρ, exprExtra E e ρ + EC.queryX g (e.eval ρ) ≤ X ρ
  | _, _, _, _ => True

private theorem compXB_query_invHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (h : CompXB A E EC cm X) : compXBQueryInvHT E EC cm X := by
  cases h with
  | query _ _ _ hq => exact hq
  | _ => trivial

/-- **Halt-aware `compileComp` correctness (`GenOKCHT P`) under `CompSafeAt A U` and
`QueryCodeOKArgOnHT P … U`** (touched counterpart of `FsExtCode.asmCompileComp_okOn_at`). -/
theorem asmCompileComp_okOn_at_HT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Pop : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Pop e →
      GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc) (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} (hSafe : CompSafeAt A U cm)
    {X : Env Γ → Nat} (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps Pop cm) :
    GenOKCHT P w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hSafe hO
  induction hX with
  | ret e X h =>
    intro _ hO'
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO'
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X hcX hkX h ihc ihk =>
    intro hS hO'
    rcases hS with ⟨hSc, hSk | hBQ⟩
    · exact genCHT_bind P c k (ihc hSc hO'.1) (ihk hSk hO'.2) h (by omega)
    · cases hBQ with
      | mk g c hc_Q =>
        have hqk := compXB_query_invHT hkX
        have hqk' : ∀ ρ : Env (I.dom g :: _), qc.XQ g (ρ.get .zero) + 6 ≤ Xk ρ := by
          intro ρ
          have := hqk ρ
          simpa [compXBQueryInvHT, Expr.eval, exprExtra, asmExtCodeC,
            Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC] using this
        exact genCHT_bind_queryOn P E g c hc_Q (ihc hSc hO'.1) (hqc g) (by omega) hqk' h
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hS hO'
    exact (genCHT_ite P b c d (hExpr b hO'.1) (ihc hS.1 hO'.2.1) (ihd hS.2 hO'.2.2)
      (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hS hO'
    exact (genCHT_caseOpt P e n s (hExpr e hO'.1) (ihn hS.1 hO'.2.1) (ihs hS.2 hO'.2.2)
      (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hS hO'
    exact (genCHT_caseSum P e l r (hExpr e hO'.1) (ihl hS.1 hO'.2.1) (ihr hS.2 hO'.2.2)
      (by omega)).mono_X h
  | sample s e _ h =>
    intro _ hO'
    exact (genCHT_sample P s e hsc (hExpr e hO')).mono_X h
  | query g e _ h =>
    intro hS hO'
    exact (genCHT_queryOn P g e hS (hqc g) (hExpr e hO')).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    intro hS hO'
    exact (genCHT_iter P n e body Y (hExpr e hO'.1) (ihb hS hO'.2) hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
    intro hS hO'
    exact (genCHT_findM P K l p (hExpr l hO'.1) (ihp hS hO'.2) (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    intro hS hO'
    exact (genCHT_anyM P K l p (hExpr l hO'.1) (ihp hS hO'.2) (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    intro hS hO'
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihf hS hO'.2)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hS hO'
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO'.1)
      (ihp hS hO'.2.1) (hExpr mk hO'.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hS hO'
    exact (genCHT_foldM P K l z f Y (hExpr l hO'.1) (hExpr z hO'.2.1) (ihf hS hO'.2.2) hY
      (by omega)).mono_X h

private theorem bindQueryVar0_and_fs {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {A : AnsPred I} {U₀ : I.Tag → Prop} {U : (g : I.Tag) → (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} :
    BindQueryVar0 A U c k → QueriesIn U₀ k → BindQueryVar0 A (fun g x => U₀ g ∧ U g x) c k
  | .mk g c hc_Q, hQk => .mk g c fun ρ x hx => ⟨hQk, hc_Q ρ x hx⟩

private theorem compSafeAt_and_queriesIn_fs {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {A : AnsPred I} {U₀ : I.Tag → Prop} {U : (g : I.Tag) → (I.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompSafeAt A U c → QueriesIn U₀ c → CompSafeAt A (fun g x => U₀ g ∧ U g x) c
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, hS, hQ => fun ρ => ⟨hQ, hS ρ⟩
  | _, _, .bind c k, hS, hQ => by
      rcases hS with ⟨hSc, hSk | hBQ⟩
      · exact ⟨compSafeAt_and_queriesIn_fs c hSc hQ.1,
          Or.inl (compSafeAt_and_queriesIn_fs k hSk hQ.2)⟩
      · exact ⟨compSafeAt_and_queriesIn_fs c hSc hQ.1,
          Or.inr (bindQueryVar0_and_fs hBQ hQ.2)⟩
  | _, _, .ite _ c d, hS, hQ =>
      ⟨compSafeAt_and_queriesIn_fs c hS.1 hQ.1, compSafeAt_and_queriesIn_fs d hS.2 hQ.2⟩
  | _, _, .caseOpt _ n s, hS, hQ =>
      ⟨compSafeAt_and_queriesIn_fs n hS.1 hQ.1, compSafeAt_and_queriesIn_fs s hS.2 hQ.2⟩
  | _, _, .caseSum _ l r, hS, hQ =>
      ⟨compSafeAt_and_queriesIn_fs l hS.1 hQ.1, compSafeAt_and_queriesIn_fs r hS.2 hQ.2⟩
  | _, _, .iter _ _ b, hS, hQ => compSafeAt_and_queriesIn_fs b hS hQ
  | _, _, .findM _ _ p, hS, hQ => compSafeAt_and_queriesIn_fs p hS hQ
  | _, _, .anyM _ _ p, hS, hQ => compSafeAt_and_queriesIn_fs p hS hQ
  | _, _, .mapM _ _ f, hS, hQ => compSafeAt_and_queriesIn_fs f hS hQ
  | _, _, .consumeFirstM _ _ p _, hS, hQ => compSafeAt_and_queriesIn_fs p hS hQ
  | _, _, .foldM _ _ _ f, hS, hQ => compSafeAt_and_queriesIn_fs f hS hQ

/-- 1-stage halt-aware code generation bundle (`GenOKCHT P` on `init`, `handle`, `finish`). -/
structure RedGenOK1HT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKCHT P w M enc A B (compileComp w E EC R.init) (compLen E EC R.init)
      (compReq E EC R.init) X R.init
  handle : ∀ {X}, CompXB A E EC R.handle X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handle) (compLen E EC R.handle)
      (compReq E EC R.handle) X R.handle
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKCHT P w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish

/-- 2-stage halt-aware code generation bundle (`GenOKCHT P` across all 6 phases). -/
structure RedGenOK2HT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKCHT P w M enc A B (compileComp w E EC R.init) (compLen E EC R.init)
      (compReq E EC R.init) X R.init
  handlePre : ∀ {X}, CompXB A E EC R.handlePre X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handlePre) (compLen E EC R.handlePre)
      (compReq E EC R.handlePre) X R.handlePre
  chDone : ∀ {X}, CompXB A E EC R.chDone X →
    GenOKCHT P w M enc A B (compileComp w E EC R.chDone) (compLen E EC R.chDone)
      (compReq E EC R.chDone) X R.chDone
  resume : ∀ {X}, CompXB A E EC R.resume X →
    GenOKCHT P w M enc A B (compileComp w E EC R.resume) (compLen E EC R.resume)
      (compReq E EC R.resume) X R.resume
  handlePost : ∀ {X}, CompXB A E EC R.handlePost X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handlePost) (compLen E EC R.handlePost)
      (compReq E EC R.handlePost) X R.handlePost
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKCHT P w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish

theorem dynPubRed_genHT {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_pub).Domain, (wireSpec I_pub).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inl o)) x r)
      (_hPub : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        padWireAnsA (fsaeadPubWireSurjR ℓ Pt w hw0) (fsPubAnsCap ℓ q g₀)
          (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HT P 35 w RAMMacros.none (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n q)
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.E
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.EC
        (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))) := by
  intro _ _ I_pub P hPrim hPub
  have hEC := fsaeadPubEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapPub
    (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.E P hPrim
    (fun g₀ x r hr => by
      have := hPub g₀ x r hr
      change ((OracleRangeCodec.codec (G := FsPubG Pt ℓ)
          ((fsaeadPubWireBij ℓ Pt).toQ g₀ x)).encode
          ((fsaeadPubWireBij ℓ Pt).ansFwd g₀ x r)).length ≤ _ at this
      rwa [fsaeadPub_ans_layEnc g₀ x r])
  have hO := dynFsPubRedR_ops (ℓ := ℓ) C encT hw0
  exact
    { init := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init
      handle := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.2.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle
      finish := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.2.2
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish }

theorem dynSlotSaltRed_genHT {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (m : ℕ) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HT P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).EC
        (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ I_slot P hPrim hSlot
  have hEC := slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS
    ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).E P hPrim hSlot
  have hO := dynFsSlotSaltRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
  exact
    { init := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init
      handle := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.2.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle
      finish := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.2.2
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish }

theorem dynLWireRed_genHT {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapW : ∀ g₀, Fits w (fsWireAnsCap ℓ n g₀)) :
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let I_wire := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_wire).Domain, (wireSpec I_wire).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hWire : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HT P 35 w RAMMacros.none (aEnc ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n)
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lWireRed.E
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lWireRed.EC
        (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))) := by
  intro _ _ I_wire P hPrim hWire
  have hO := dynFsLWireRedR_ops0 (Pt := Pt) ℓ C encT hw0 (fsQ q)
  obtain ⟨hS_i, hS_h, hS_f⟩ :=
    dynFsLWireRedR_safeAt (Pt := Pt) ℓ C encT hw0 (fsQ q) (fsWirePadA ℓ Pt C encT w hw0 n)
  have hQ := redQueriesIn_liftRestRed_isLeft
    (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
    (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0)) (padRestL ℓ Pt (WireG ℓ) fsCov)
    (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
  have hExpr := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ' t') (he : ExprOps fsOpB0 e) =>
    compileExpr_fsEMF0_okT (M := RAMMacros.none) hw (by omega : 28 ≤ 35) (by omega) e he
  have hsc : SampCodeOKHT (O := atomicFsOps ℓ Pt C encT) P (w := w) (M := RAMMacros.none)
      (enc := aEnc ℓ Pt) (A := fsWirePadA ℓ Pt C encT w hw0 n) 35
      (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0) :=
    fsAdvSampCode_ok35HT (WireG ℓ) hw RAMMacros.none P (fsWirePadA ℓ Pt C encT w hw0 n)
  have hqc := wireOtccaQC_okArgOnHT C encT hw0 hw hw192 hPtL hPt hcapP hcapW P hPrim hWire
  have hmc := concreteCompMapCfmCode_okHT (O := atomicFsOps ℓ Pt C encT) P
    (w := w) (M := RAMMacros.none) (enc := aEnc ℓ Pt) (A := fsWirePadA ℓ Pt C encT w hw0 n)
    (B := 35) (by omega)
  exact
    { init := fun hX => asmCompileComp_okOn_at_HT P _ _ _ _ _ hExpr hsc hqc hmc (by omega)
        (compSafeAt_and_queriesIn_fs _ hS_i hQ.init) hX hO.1
      handle := fun hX => asmCompileComp_okOn_at_HT P _ _ _ _ _ hExpr hsc hqc hmc (by omega)
        (compSafeAt_and_queriesIn_fs _ hS_h hQ.handle) hX hO.2.1
      finish := fun hX => asmCompileComp_okOn_at_HT P _ _ _ _ _ hExpr hsc hqc hmc (by omega)
        (compSafeAt_and_queriesIn_fs _ hS_f hQ.finish) hX hO.2.2 }

end FsQueryCodesAndExtOK

end Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt
