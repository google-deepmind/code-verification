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
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt  -- proof-setup: allow-public-import shared sibling definitions and theorems

/-!
# SessionTouchedSliceFsPhase — TSerIT, Fs CodecCode DesOKT/SerNatOKPT, and concrete phase closers

**Not trusted.** Split sub-module of `SessionTouchedSliceFs` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase

open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs (sLayPt_desFOKNT_clamp
  desFOKNT_mono_tD sLayPt_desFOKNT_flat wireBytesVec66_blockTouched nserProd66_t
  wireOtccaChalNSer_t wireOtccaChalSerCode_serFOKT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (keep_fp_st_ok fsCovPrimCode_okHT_adv fsCovPrimCode_okHT_coin fsaeadPubQC_okOnHT slotOtccaQC_okOnHT saltPrfQC_okOnHT fsCoinQC_okOnHT fsaeadPubEC_extOKCHaltOn slotOtccaEC_extOKCHaltOn saltPrfEC_extOKCHaltOn fsCoinEC_extOKCHaltOn wireOtccaQC_okArgOnHT asmCompileComp_okOn_at_HT RedGenOK1HT RedGenOK2HT dynPubRed_genHT dynSlotSaltRed_genHT dynLWireRed_genHT)

open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (RAMPhaseRawHaltsAt nativeRC_phases_haltStep_of_raw_halts)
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

/-! ## §3. `TSerIT`, `serNatOKPT_of_nwTSerCode`, `phaseDesCode_desOKT`, `phaseDesAssoc6Code_desOKT`,
and Closed `DesOKT` + `SerNatOKPT` Across Every `Fs` `CodecCode` -/

section FsPhaseCodecsTouched

/-- Touched-address sidecar predicate for a tail-position native serializer `S0 : TSerI w enc lenR t π`:
every newly touched word lies strictly below `c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)`. -/
@[expose] def TSerIT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (S0 : TSerI w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (NSerPre w enc lenR hb H R t v π acc (S0.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length))

theorem TSerIT.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {S0 : TSerI w enc lenR t π} (hT : TSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (NSerPre w enc lenR hb H R t v π acc (S0.bits v).length) g
      (TWrPost w lenR acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) := by
  obtain ⟨g, hg⟩ := S0.ok (spec := spec) M p o hb H R v acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

theorem ofNSerI_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : NSerI w enc lenR t π}
    (hA : NSerIT A) : TSerIT (ofNSerI A) :=
  fun M p o hb H R v acc hc => hA M p o hb H R v acc hc

theorem tserPrefixed_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    {A : TSerI w enc lenR t π} (hA : TSerIT A) :
    TSerIT (tserPrefixed h13 pre A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
  obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o
    hb1
  have h1' := h1.mono
    (Pre' := NSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp))
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      have hlen : (pre ++ A.bits v).length = pre.length + (A.bits v).length := List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem tserProd_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : TSerIT B) :
    TSerIT (tserProd h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := NSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      refine ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega), ?_⟩
      rw [navFrom_append]; simpa using hr1)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem tserOpt_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [false])} (hA : TSerIT A) :
    TSerIT (tserOpt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
      A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
    simp [wrConst_length, A.code_length]
  have hTLen : (wrConst lenR false
      (o + (navCode π).length + (wrConst lenR true (o + (navCode π).length + 1) ++
        A.code (o + (navCode π).length + 1 + 12)).length + 2)).length = 12 :=
    wrConst_length _ _ _
  cases v with
  | none =>
      obtain ⟨_, h00⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _
        h13 hT
      have h0' := DetBT.len_eq (DetBT.of_detB_blockTouched h00
        (wrConst_blockTouched lenR h13 false acc _ hT)) hTLen
      have hI := detBT_ite_true (.eq rX rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        hbr hj h0'
        (fun c _ ⟨hc', hX⟩ => by
          have hrep : navFrom c.data.mem R π = 0 := hc'.repr
          simp [condHolds, hX, hrep, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre)
        (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav
        (DetBT.len_eq hI (by simp [wrConst_length, A.code_length])).toBlockExitsTouched
  | some a =>
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true acc _
        h13 hE1
      have h1' := (DetBT.len_eq (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 true acc _ hE1)) (wrConst_length _ _ _)).mono
        (Pre' := NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => wrPre_mono hc'.wrPre (by omega))
        (fun _ _ _ hq => hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _)
        le_rfl
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
      have h12 := detBT_seq h1' h2
        (fun c _ hc' hq1 => by
          obtain ⟨_, _, hxH, hr⟩ := hc'.repr
          exact nserPre_after_post h13 (show WrPre w lenR acc ([true].length + (A.bits a).length) c
            from hc'.wrPre) hc'.root hc'.hpLeC
            (navIn_append _ _ _ _ false hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          rw [hrC]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      have h12' := DetBT.len_eq h12 hELen.symm
      have hI := detBT_ite_false (.eq rX rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc
            (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        hbr hj h12'
        (fun c _ ⟨hc', hX⟩ => by
          have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1
          simp only [condHolds, decide_eq_false_iff_not, hX, hc'.wrPre.zero]; omega)
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [tserOpt, Nat.add_comm 1] using
          (DetBT.len_eq hI (len' := 12 + A.len + 2 + 12)
            (by simp [wrConst_length, A.code_length])).toBlockExitsTouched)

theorem tserUntaggedSum_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [true])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : TSerIT A) (hB : TSerIT B) :
    TSerIT (tserUntaggedSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  rw [B.code_length, A.code_length] at hj
  rw [B.code_length] at hbr hT
  set mBits : Nat := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _
    (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by
        cases v <;> exact hc'.repr.2.2.1
      have hHC := hc'.hpLeC
      simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c,
      NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPre w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
    intro c hc' hX
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
      by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
      by simpa [exec] using hc'.wrPre.words, by simp [exec, hneL, hc'.wrPre.len],
      by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
      by simp [exec, hX]⟩
  cases v with
  | inl a =>
      obtain ⟨_, hA0⟩ := hA.detBT (spec := spec) M p _ hb H R a acc hT
      have hI := detBT_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits a).length))
        hbr hj hA0
        (fun c _ ⟨hc', hT0⟩ => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          refine ⟨wrPre_goto _ hc'.wrPre, hc'.root, hc'.hpLeC,
            navIn_append _ _ _ _ true hc'.navIn (by simp; omega), ?_⟩
          rw [navFrom_append]; simpa using hr)
        (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      exact blockTouched_after_navSer h13 hnav (by
        simpa [tserUntaggedSum, mBits] using hLI.toBlockExitsTouched)
  | inr b =>
      obtain ⟨_, hB0⟩ := hB.detBT (spec := spec) M p _ hb H R b acc hE
      have hI := detBT_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (B.bits b).length))
        hbr hj hB0
        (fun c _ ⟨hc', hT0⟩ => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          refine ⟨wrPre_goto _ hc'.wrPre, hc'.root, hc'.hpLeC,
            navIn_append _ _ _ _ true hc'.navIn (by simp; omega), ?_⟩
          rw [navFrom_append]; simpa using hr)
        (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      exact blockTouched_after_navSer h13 hnav (by
        simpa [tserUntaggedSum, mBits, B.code_length] using hLI.toBlockExitsTouched)

private theorem wrConst_regQ_noWrite_rI_fs (b : Bool) (o : Nat) :
    (wrConst regQ b o).all (noWriteReg rI) = true := by
  cases b <;> rfl

private theorem cellPtr_step_fs (mem : Nat → Nat) :
    ∀ (k p : Nat), mem (cellPtr mem p k + 1) = cellPtr mem p (k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_step_fs mem k (mem (p + 1))

/-- **`tserList A hA_noRI π` meets `TSerIT`** whenever `NSerIT A` holds. -/
theorem tserList_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {A : NSerI w enc regQ t [false]} (hA : NSerIT A)
    (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true) (π : List Bool) :
    TSerIT (tserList A hA_noRI π) := by
  intro ι spec _ _ M p o hb H R l acc hc
  obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
  obtain ⟨hpre, hrest1⟩ := blockAt_app hrest0 (rfl : tserListPre.length = 3)
  have hloopLen : (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)).length =
      (12 + A.len + 3) + 2 := by
    simp [tserListStep, loopC_length, wrConst_length, A.code_length]; omega
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest1 hloopLen
  have hloop' : BlockAt p (o + (navCode π).length + 3)
      (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)) := hloop
  have hfin' : BlockAt p (o + (navCode π).length + 3 + ((12 + A.len + 3) + 2))
      (wrConst regQ false (o + (navCode π).length + 3 + ((12 + A.len + 3) + 2))) := hfin
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop'
  have hbodyLen : (tserListStep A (o + (navCode π).length + 3 + 1)).length = 12 + A.len + 3 := by
    simp [tserListStep, wrConst_length, A.code_length]; omega
  rw [hbodyLen] at hbr hj
  set oL := o + (navCode π).length + 3
  obtain ⟨hb1, hbr1⟩ := blockAt_app hbody (wrConst_length regQ true (oL + 1))
  obtain ⟨hb2, hb3⟩ := blockAt_app hbr1 (A.code_length (oL + 1 + 12))
  have hP := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    tserListPre (o + (navCode π).length)
    (Pre := fun c => NSerPre w enc regQ hb H R (.list t) l π acc (encodeListBits A.bits l).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + (encodeListBits A.bits l).length))
    hpre
    (fun c ⟨hc', hX⟩ => by
      have hxH := hc'.repr.2.2.1
      have hfH := hc'.fitsH
      have hf1 : Fits w (c.data.regs rX + 1) := fits_mono hfH (by rw [hX]; omega)
      simp [tserListPre, SafeAll, Safe, exec, RAMBinOp.eval, hc'.wrPre.one, hf1])
    (fun c ⟨hc', hX⟩ => by
      have hxH := hc'.repr.2.2.1
      have hHC := hc'.hpLeC
      simp [tserListPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
        hc'.wrPre.one, hX]
      omega)) (rfl : _ = 3)
  have hRestEx : ∃ gRest tRest, DetBT (spec := spec) w M p oL (((12 + A.len + 3) + 2) + 12)
      (fun d => ∃ p0 : Nat,
        WrPre w regQ acc (encodeListBits A.bits l).length d ∧
        H ≤ d.data.regs rC ∧
        d.data.regs rI = l.length ∧
        d.data.regs rR = cellPtr d.data.mem p0 0 ∧
        (∀ k (hk : k < l.length),
          hb ≤ cellPtr d.data.mem p0 k ∧ cellPtr d.data.mem p0 k + 2 ≤ H ∧
          Repr w enc hb H d.data.mem t (l.get ⟨k, hk⟩) (d.data.mem (cellPtr d.data.mem p0 k))))
      gRest (fun _ _ => True) tRest
      (fun d => d.data.regs rC + wordsFor w (acc.length + (encodeListBits A.bits l).length)) := by
    let tRest := 1 + listTimeSum A.time l
    -- Pointwise `detBT_point` at loop entry `d0`
    have hPt : ∃ gRest, DetBT (spec := spec) w M p oL (((12 + A.len + 3) + 2) + 12)
        (fun d => ∃ p0 : Nat,
          WrPre w regQ acc (encodeListBits A.bits l).length d ∧
          H ≤ d.data.regs rC ∧
          d.data.regs rI = l.length ∧
          d.data.regs rR = cellPtr d.data.mem p0 0 ∧
          (∀ k (hk : k < l.length),
            hb ≤ cellPtr d.data.mem p0 k ∧ cellPtr d.data.mem p0 k + 2 ≤ H ∧
            Repr w enc hb H d.data.mem t (l.get ⟨k, hk⟩) (d.data.mem (cellPtr d.data.mem p0 k))))
        gRest (fun _ _ => True) tRest
        (fun d => d.data.regs rC + wordsFor w (acc.length + (encodeListBits A.bits l).length)) := by
      refine detBT_point _ _ _ (fun d0 _ ⟨p0, hW0, hHC0, hI0, hR0, hcells0⟩ => ?_)
      set m0 := d0.data.mem
      set r0 := d0.data.regs
      set B₀ := r0 rC + wordsFor w (acc.length + (encodeListBits A.bits l).length) with hB₀
      let preBits : Nat → List Bool := fun k =>
        (l.take (l.length - k)).flatMap (fun x => true :: A.bits x)
      let remBits : Nat → List Bool := fun k => encodeListBits A.bits (l.drop (l.length - k))
      have hSplitBits : ∀ k, k ≤ l.length →
          preBits k ++ remBits k = encodeListBits A.bits l := by
        intro k _
        have htd : l.take (l.length - k) ++ l.drop (l.length - k) = l := List.take_append_drop _ _
        dsimp only [preBits, remBits]
        conv_rhs => rw [← htd]
        clear htd
        induction (l.take (l.length - k)) with
        | nil => rfl
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.cons_append, encodeListBits, List.append_assoc]
            rw [ih]
      let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
        k ≤ l.length ∧
        WrPre w regQ (acc ++ preBits k) (remBits k).length c ∧
        H ≤ r0 rC ∧
        c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) ∧
        c.data.regs rI = k ∧
        c.data.regs rR = cellPtr m0 p0 (l.length - k) ∧
        (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ →
          c.data.regs i = r0 i) ∧
        (∀ j (hj : j < l.length),
          hb ≤ cellPtr m0 p0 j ∧ cellPtr m0 p0 j + 2 ≤ H ∧
          Repr w enc hb H m0 t (l.get ⟨j, hj⟩) (m0 (cellPtr m0 p0 j)))
      let tBk : Nat → Nat := fun k =>
        if hk : k + 1 ≤ l.length then
          16 + A.time (l.get ⟨l.length - (k + 1), by omega⟩) + 3
        else 19
      have hBodyAll : ∀ k, ∃ gBk,
          DetBT (spec := spec) w M p (oL + 1) (12 + A.len + 3)
            (Inv (k + 1)) gBk (fun _ c' => Inv k c') (tBk k) (fun _ => B₀) := by
        intro k
        by_cases hkLe : k + 1 ≤ l.length
        · have hk : l.length - (k + 1) < l.length := by omega
          let idx := l.length - (k + 1)
          let elem := l.get ⟨idx, hk⟩
          let accK := acc ++ preBits (k + 1)
          have hremDrop : l.drop (l.length - (k + 1)) = elem :: l.drop (l.length - k) := by
            have h1' : l.length - k = (l.length - (k + 1)) + 1 := by omega
            rw [h1', ← List.cons_getElem_drop_succ (h := hk)]
            rfl
          have hremLen : (remBits (k + 1)).length = 1 + (A.bits elem).length + (remBits k).length := by
            dsimp only [remBits]
            rw [hremDrop, encodeListBits, List.length_cons, List.length_append]
            omega
          have hpreStep : preBits k = preBits (k + 1) ++ (true :: A.bits elem) := by
            dsimp only [preBits]
            have h1' : l.length - k = idx + 1 := by omega
            rw [h1', List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
              List.flatMap_append, List.flatMap_singleton]
            rfl
          have hAccBound : accK.length + 1 + (A.bits elem).length ≤
              acc.length + (encodeListBits A.bits l).length := by
            have hsp := congrArg List.length (hSplitBits (k + 1) hkLe)
            rw [List.length_append] at hsp
            dsimp only [accK]; rw [List.length_append]; omega
          obtain ⟨g1, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ true
            accK (oL + 1) regQ_ge13 hb1
          have h1k := det_keep_reg (reg := rI) hb1 (wrConst_regQ_noWrite_rI_fs true _)
            (DetB.len_eq h10 (wrConst_length _ _ _).symm)
          rw [wrConst_length] at h1k
          have h1BT := DetBT.of_detB_blockTouched h1k
            (by simpa [wrConst_length] using wrConst_blockTouched regQ regQ_ge13 true accK (oL + 1) hb1)
          have h1' := h1BT.mono (Pre' := Inv (k + 1)) (B' := fun _ => B₀)
            (Q' := fun c c1 => Inv (k + 1) c ∧ WrPost w regQ accK [true] c c1 ∧
              c1.data.regs rI = c.data.regs rI)
            (fun c ⟨_, hW, _⟩ => wrPre_mono hW (by omega))
            (fun _ _ hcI hq => ⟨hcI, hq⟩)
            (fun c _ ⟨_, _, _, _, _, _, hfr, _⟩ => by
              have hrC := hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)
              rw [hrC]; simp only [hB₀]
              exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
            le_rfl
          let Rcur := cellPtr m0 p0 idx
          obtain ⟨gA, hA0⟩ := A.ok (spec := spec) M p (oL + 1 + 12) hb H Rcur elem
            (accK ++ [true]) hb2
          have hAk := det_keep_reg (reg := rI) hb2 (hA_noRI _)
            (DetB.len_eq hA0 (A.code_length _).symm)
          rw [A.code_length] at hAk
          have hABT := (DetBT.of_detB_blockTouched hAk
            (hA M p (oL + 1 + 12) hb H Rcur elem (accK ++ [true]) hb2)).mono
            (Pre' := fun c1 => NSerPre w enc regQ hb H Rcur t elem [false] (accK ++ [true])
              (A.bits elem).length c1 ∧ c1.data.regs rC = r0 rC)
            (B' := fun _ => B₀)
            (Q' := fun c1 c2 => WrPost w regQ (accK ++ [true]) (A.bits elem) c1 c2 ∧
              c2.data.regs rI = c1.data.regs rI)
            (fun _ h => h.1)
            (fun _ _ _ hq => hq)
            (fun c1 _ ⟨_, hrC1⟩ => by
              rw [hrC1]; simp only [hB₀]
              exact Nat.add_le_add_left (wordsFor_mono (by simp [List.length_append]; omega)) _)
            le_rfl
          have h12 := detBT_seq h1' hABT
            (fun c _ _ ⟨⟨_, hW, hHC, hm0, hIk, hRk, hfr, hcells⟩, hq1, _⟩ => by
              set c1 := g1 c
              have hW1 : WrPre w regQ (accK ++ [true]) ((A.bits elem).length + (remBits k).length) c1 :=
                wrPre_after_post regQ_ge13
                  (show WrPre w regQ accK (([true]).length + ((A.bits elem).length + (remBits k).length)) c by
                    simpa [accK, hremLen, Nat.add_assoc] using hW) hq1
              have hrC1 : c1.data.regs rC = r0 rC := by
                rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide), hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)]
              have hrR1 : c1.data.regs rR = Rcur := by
                rw [hq1.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide), hRk]
              have hm1 : c1.data.mem = writeWords m0 (r0 rC) (packBits w (accK ++ [true])) := by
                rw [hq1.2.1, hm0, hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)]
                exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp [accK]))
              have hag1 : AgreeOn hb H m0 c1.data.mem := fun a _ ha => by
                rw [hm1, writeWords_below _ _ _ (by omega)]
              obtain ⟨_, hcpH, hRelem⟩ := hcells idx hk
              have hm1_cp : c1.data.mem Rcur = m0 Rcur := by
                rw [hm1, writeWords_below _ _ _ (by omega)]
              refine ⟨⟨wrPre_mono hW1 (by omega), hrR1, by rw [hrC1]; exact hHC, ?_, ?_⟩, hrC1⟩
              · simp [NavIn, Rcur]; omega
              · simp only [navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hm1_cp]
                exact Repr_stable w enc hag1 t elem _ hRelem)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          have h3 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] ((oL + 1) + (12 + A.len))
            (Pre := fun c2 => c2.data.regs rONE = 1 ∧ c2.data.regs rR + 2 ≤ H ∧ Fits w H ∧
              1 ≤ c2.data.regs rI ∧ Fits w (c2.data.regs rI))
            (B := fun _ => B₀)
            (by rw [← Nat.add_assoc (oL + 1) 12 A.len]; exact hb3)
            (fun c2 ⟨h1o, hRH, hfH, hI1, hfI⟩ => by
              have hfR1 : Fits w (c2.data.regs rR + 1) := fits_mono hfH (by omega)
              have hfSub : Fits w (c2.data.regs rI - 1) := fits_mono hfI (by omega)
              simp [SafeAll, Safe, exec, RAMBinOp.eval, h1o, hfR1, hfSub])
            (fun c2 ⟨h1o, hRH, _, _, _⟩ => by
              simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1o]
              simp only [hB₀]; omega)) (rfl : _ = 3)
          have h123 := detBT_seq h12 h3
            (fun c _ _ ⟨⟨⟨_, hW, hHC, _, hIk, hRk, hfr, hcells⟩, hq1, hI1⟩, hq2, hI2⟩ => by
              set c2 := gA (g1 c)
              have hr1_2 : c2.data.regs rONE = 1 := by
                rw [hq2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide), hq1.2.2 rONE (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)]
                exact hW.one
              have hrR_2 : c2.data.regs rR = Rcur := by
                rw [hq2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide), hq1.2.2 rR (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide), hRk]
              have hrC_0 : c.data.regs rC = r0 rC :=
                hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)
              have hfH : Fits w H := fits_mono hW.fit (by omega)
              have hrI_2 : c2.data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
              have hll : l.length ≤ (acc ++ encodeListBits A.bits l).length := by
                rw [← hSplitBits (k + 1) hkLe, List.length_append, List.length_append]
                have h1l : (l.take idx).length ≤ (preBits (k + 1)).length := by
                  dsimp only [preBits]; clear *-
                  induction (l.take idx) with
                  | nil => simp
                  | cons _ xs ih => simp [List.flatMap_cons]; omega
                have h2l : (l.drop idx).length ≤ (remBits (k + 1)).length := by
                  dsimp only [remBits]; clear *-
                  induction (l.drop idx) with
                  | nil => simp [encodeListBits]
                  | cons _ xs ih => simp [encodeListBits]; omega
                have hsum : (l.take idx).length + (l.drop idx).length = l.length := by
                  rw [← List.length_append, List.take_append_drop]
                omega
              have hfI : Fits w (k + 1) := by
                have hfitAll : Fits w (c.data.regs rC + (acc ++ preBits (k + 1)).length +
                    (remBits (k + 1)).length) := hW.fit
                have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                    (acc ++ encodeListBits A.bits l).length := by
                  rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe]
                exact fits_mono hfitAll (by omega)
              exact ⟨hr1_2, by rw [hrR_2]; exact (hcells idx hk).2.1, hfH, by rw [hrI_2]; omega,
                by rw [hrI_2]; exact hfI⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          refine ⟨_, (DetBT.len_eq (len' := 12 + A.len + 3) h123 (by omega)).mono
            (fun _ h => h)
            (fun c _ _ ⟨⟨⟨⟨_, hW, hHC, hm0, hIk, hRk, hfr, hcells⟩, hq1, hI1⟩, hq2, hI2⟩, _⟩ => ?_)
            (fun _ _ _ => le_rfl)
            (by
              dsimp only [elem, idx, List.length_cons, List.length_nil]
              simp only [tBk, hkLe, ↓reduceDIte]
              omega)⟩
          set c1 := g1 c
          set c2 := gA c1
          set c3 := execs [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] c2
          have hW1 : WrPre w regQ (accK ++ [true]) ((A.bits elem).length + (remBits k).length) c1 :=
            wrPre_after_post regQ_ge13
              (show WrPre w regQ accK (([true]).length + ((A.bits elem).length + (remBits k).length)) c by
                simpa [accK, hremLen, Nat.add_assoc] using hW) hq1
          have hW2 : WrPre w regQ ((accK ++ [true]) ++ A.bits elem) (remBits k).length c2 :=
            wrPre_after_post regQ_ge13 hW1 hq2
          have hW2' : WrPre w regQ (acc ++ preBits k) (remBits k).length c2 := by
            have heqA : (accK ++ [true]) ++ A.bits elem = acc ++ preBits k := by
              dsimp only [accK]; rw [hpreStep]; simp [List.append_assoc]
            rwa [heqA] at hW2
          have hW3 : WrPre w regQ (acc ++ preBits k) (remBits k).length c3 :=
            ⟨hW2'.wpos,
              by simp [c3, execs, exec, _root_.MainSecurity.RAMData.set, 
                rD, rR, rI, rONE, hW2'.one],
              by simp [c3, execs, exec, _root_.MainSecurity.RAMData.set, 
                rD, rR, rI, rZ, hW2'.zero],
              by simp [c3, execs, exec, _root_.MainSecurity.RAMData.set, 
                rD, rR, rI, rWR, hW2'.wr],
              by simpa [c3, execs, exec, _root_.MainSecurity.RAMData.set, Function.update_apply,
                rD, rR, rI, rC] using hW2'.words,
              by simpa [c3, execs, exec, _root_.MainSecurity.RAMData.set, Function.update_apply,
                show regQ ≠ rI by decide, show regQ ≠ rR by decide,
                show regQ ≠ rD by decide] using hW2'.len,
              by simpa [c3, execs, exec, _root_.MainSecurity.RAMData.set, Function.update_apply,
                rD, rR, rI, rC] using hW2'.fit⟩
          have hrC1 : c1.data.regs rC = r0 rC := by
            rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]
          have hm1 : c1.data.mem = writeWords m0 (r0 rC) (packBits w (accK ++ [true])) := by
            rw [hq1.2.1, hm0, hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]
            exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp [accK]))
          have hm2 : c2.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) := by
            have heqA : (accK ++ [true]) ++ A.bits elem = acc ++ preBits k := by
              dsimp only [accK]; rw [hpreStep]; simp [List.append_assoc]
            rw [hq2.2.1, hrC1, hm1, heqA]
            exact writeWords_writeWords_le _ _
              (packBits_length_mono hW.wpos (by rw [← heqA]; simp))
          have hrR2 : c2.data.regs rR = Rcur := by
            rw [hq2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hq1.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide), hRk]
          have hr1_2 : c2.data.regs rONE = 1 := hW2'.one
          have hm2_next : c2.data.mem (Rcur + 1) = m0 (Rcur + 1) := by
            have hcpH := (hcells idx hk).2.1
            rw [hm2, writeWords_below _ _ _ (by omega)]
          have hrR3 : c3.data.regs rR = cellPtr m0 p0 (l.length - k) := by
            have hidx1 : l.length - k = idx + 1 := by omega
            rw [hidx1, ← cellPtr_step_fs m0 idx p0]
            simp [c3, execs, exec, _root_.MainSecurity.RAMData.set, 
              RAMBinOp.eval, rD, rR, rI, hrR2, hr1_2, hm2_next, Rcur]
          have hrI3 : c3.data.regs rI = k := by
            have hI2' : c2.data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
            simp [c3, execs, exec, _root_.MainSecurity.RAMData.set, 
              RAMBinOp.eval, rD, rR, rI, hI2', hr1_2]
          refine ⟨by omega, hW3, hHC, by simpa [c3, execs, exec, _root_.MainSecurity.RAMData.set] using hm2,
            hrI3, hrR3, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_, hcells⟩
          have hc3_eq : c3.data.regs i = c2.data.regs i := by
            simp [c3, execs, exec, _root_.MainSecurity.RAMData.set, i3, i4, i7]
          rw [hc3_eq, hq2.2.2 i i1 i2 i3 i4 i5 i6 i8, hq1.2.2 i i1 i2 i3 i4 i5 i6 i8,
            hfr i i1 i2 i3 i4 i5 i6 i7 i8]
        · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1)
            (12 + A.len + 3) (tBk k) id (fun _ _ => False) (fun _ => B₀)).mono
            (fun _ h => hkLe h.1) (fun _ _ _ h => h.elim) (fun _ _ h => (hkLe h.1).elim) le_rfl⟩
      choose gBk hgBk using hBodyAll
      have hLoopBT := detBT_loop_sum (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ) Inv B₀
        hbr hj
        (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
          ⟨h1, wrPre_goto _ h2, h3, h4, h5, h6, h7, h8⟩)
        (fun c _ ⟨_, hW, _, _, hI0', _⟩ => by simp [condHolds, hI0', hW.zero])
        (fun _ c _ ⟨_, hW, _, _, hIS, _⟩ => by simp [condHolds, hIS, hW.zero])
        hgBk l.length
      obtain ⟨_, hFin0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ false
        (acc ++ preBits 0) (oL + ((12 + A.len + 3) + 2)) regQ_ge13 hfin'
      have hFinBT := (DetBT.len_eq (DetBT.of_detB_blockTouched hFin0
        (wrConst_blockTouched regQ regQ_ge13 false (acc ++ preBits 0) _ hfin'))
        (wrConst_length _ _ _)).mono
        (Pre' := Inv 0) (B' := fun _ => B₀)
        (fun _ ⟨_, hW, _⟩ => by simpa [remBits, encodeListBits] using hW)
        (fun _ _ _ hq => hq)
        (fun c _ ⟨_, _, _, _, _, _, hfr, _⟩ => by
          have hrC := hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
          have hsp := congrArg List.length (hSplitBits 0 (Nat.zero_le _))
          rw [List.length_append] at hsp
          simp only [remBits, Nat.sub_zero, List.drop_length, encodeListBits,
            List.length_cons, List.length_nil] at hsp
          rw [hrC]; simp only [hB₀]
          exact Nat.add_le_add_left (wordsFor_mono (by simp [List.length_append]; omega)) _)
        le_rfl
      have hAll := detBT_seq hLoopBT hFinBT (fun _ _ _ h0 => h0)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hTimeLe : Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr.loopTSum tBk
          l.length + 16 ≤ tRest := by
        -- Prove `loopTSum tBk k + 16 ≤ 1 + listTimeSum A.time (l.drop (l.length - k))` by induction on `k ≤ l.length`
        suffices ∀ k (hk : k ≤ l.length),
            Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr.loopTSum tBk k + 16 ≤
              1 + listTimeSum A.time (l.drop (l.length - k)) by
          simpa [tRest] using this l.length le_rfl
        intro k hk
        induction k with
        | zero =>
            simp [Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr.loopTSum, listTimeSum]
        | succ k ih =>
            have ih' := ih (by omega)
            have hdrop : l.drop (l.length - (k + 1)) =
                l.get ⟨l.length - (k + 1), by omega⟩ :: l.drop (l.length - k) := by
              have h1' : l.length - k = (l.length - (k + 1)) + 1 := by omega
              rw [h1', ← List.cons_getElem_drop_succ (h := by omega)]; rfl
            rw [Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr.loopTSum]
            have htk : tBk k = 16 + A.time (l.get ⟨l.length - (k + 1), by omega⟩) + 3 := by
              simp only [tBk, hk, ↓reduceDIte]
            rw [htk, hdrop]
            simp only [listTimeSum]
            omega
      exact ⟨_, hAll.mono
        (fun d ed => by
          subst ed
          refine ⟨le_rfl, ?_, hHC0, ?_, hI0, by simpa [Nat.sub_self] using hR0,
            fun _ _ _ _ _ _ _ _ _ => rfl, hcells0⟩
          · simpa [preBits, remBits] using hW0
          · simp only [preBits, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
            exact (writeWords_self hW0.words).symm)
        (fun _ _ _ _ _ => trivial)
        (fun d _ ed => by subst ed; exact le_rfl)
        hTimeLe⟩
    obtain ⟨gRest, hgRest⟩ := hPt
    exact ⟨gRest, tRest, hgRest⟩
  obtain ⟨_, tRest, hRestBT⟩ := hRestEx
  have hPR := detBT_seq hP hRestBT
    (fun c _ ⟨hc', hX⟩ _ => by
      obtain ⟨_, _, hxH, hlenM, _, hcells⟩ := hc'.repr
      set hdr := navFrom c.data.mem R π
      refine ⟨c.data.mem (hdr + 1), ?_, by simpa [tserListPre, exec] using hc'.hpLeC, ?_, ?_, ?_⟩
      · obtain ⟨hw0, ho0, hz0, hwr0, hwd0, hl0, hf0⟩ := hc'.wrPre
        exact ⟨hw0, by simpa [tserListPre, exec, rI, rD, rR, rONE] using ho0,
          by simpa [tserListPre, exec, rI, rD, rR, rZ] using hz0,
          by simpa [tserListPre, exec, rI, rD, rR, rWR] using hwr0,
          by simpa [tserListPre, exec, rI, rD, rR, rC] using hwd0,
          by simpa [tserListPre, exec, rI, rD, rR, regQ] using hl0,
          by simpa [tserListPre, exec, rI, rD, rR, rC] using hf0⟩
      · simp [tserListPre, exec, hX, hdr, hlenM]
      · simp [tserListPre, exec, RAMBinOp.eval, hc'.wrPre.one, hX, hdr, cellPtr]
      · simpa [tserListPre, exec] using hcells)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [tserListPre, exec])
  exact blockTouched_after_navSer regQ_ge13 hnav
    (DetBT.len_eq hPR (by omega)).toBlockExitsTouched

/-- **`nwTSerCode S0 src o` meets `MacroWord.SerFOKT`** whenever `TSerIT S0` holds. -/
theorem nwTSer_serFOKT {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : TSerI w enc lenR t []) (hS0 : TSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs)
    (hc : BlockAt p o (nwTSerCode S0 src o)) :
    SerFOKT (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR (SerKeepN lenR) t
      (fun v => 5 + S0.time v + 5)
      (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length) := by
  refine ⟨nwTSer_serFOK (spec := spec) hw h13 S0 M p o hb src hc, fun v => ?_⟩
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  have hP : ∃ g, DetBT (spec := spec) w M p o (5 + S0.len + 5)
      (SerFPre w enc hb src regC (5 + S0.time v + 5) t v) g (fun _ _ => True)
      (5 + S0.time v + 5) (fun c => c.data.regs regC + (5 + S0.time v + 5)) := by
    refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
    set B₀ := c0.data.regs regC + (5 + S0.time v + 5) with hB₀
    have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) o
      (Pre := fun c => c = c0) (B := fun _ => B₀) hbP
      (fun _ _ => nwSerPre_safe hw src lenR _)
      (fun _ _ => by simp [nwSerPre, InstrsTouchedBelow, InstrTouchedBelow])
    set d0 := execs (nwSerPre w src lenR) c0
    obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c0
    have rHp1 : d0.data.regs regHp = c0.data.regs regHp :=
      ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have rC1 : d0.data.regs rC = c0.data.regs regC :=
      ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have hbt := S0.bits_le_time v
    have hwf := wordsFor_le_self w (S0.bits v).length
    obtain ⟨gM, hM0⟩ := hS0.detBT (spec := spec) M p (o + 5) hb (d0.data.regs regHp)
      (d0.data.regs rR) v [] hbS
    have hW0 : WordsAt d0.data.mem (d0.data.regs rC) (packBits w []) := by
      intro _ hk
      have h0 : wordsFor w 0 = 0 := by
        simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
      have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
      simp [h0] at hk'
    have hMidPre : NSerPre w enc lenR hb (d0.data.regs regHp) (d0.data.regs rR) t v [] []
        (S0.bits v).length d0 :=
      ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, by rw [rC1]; exact fits_mono hpre.2.2 (by simp; omega)⟩,
        rfl, by rw [rHp1, rC1]; exact hpre.2.1, trivial,
        by rw [rHp1, m1, rR1]; exact hpre.1⟩
    have hM := hM0.mono (Pre' := fun c => c = d0) (B' := fun _ => B₀)
      (fun c ec => ec ▸ hMidPre) (fun _ _ _ hq => hq)
      (fun c _ ec => by subst c; rw [rC1, List.length_nil, Nat.zero_add]; simp only [hB₀]; omega)
      le_rfl
    have h12 := detBT_seq hD1 hM (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hE := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) _
      (Pre := fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR))
      (B := fun _ => B₀) hbE
      (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit)
      (fun _ _ => by simp [nwSerPost, InstrsTouchedBelow, InstrTouchedBelow])
    have h123 := detBT_seq h12 hE
      (fun c _ ec ⟨_, hq1⟩ => by
        subst c
        have rWR2 : (gM d0).data.regs rWR = w := by
          rw [hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm, rWR1]
        have rC2 : (gM d0).data.regs rC = c0.data.regs regC := by
          rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm, rC1]
        exact ⟨rWR2, by rw [rC2, hq1.1]; exact fits_mono hpre.2.2 (by simp; omega)⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, DetBT.len_eq (h123.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (by simp [nwSerPre, nwSerPost]))
      (by simp [nwSerPre, nwSerPost])⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

/-- **`nwTSerCode S0 regX o` (`hS0 : TSerIT S0`) meets `SerNatOKPT`!** -/
theorem serNatOKPT_of_nwTSerCode {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSerI w enc regQ t []) (hS0 : TSerIT S0)
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + S0.time v + 5) ≤ tS)
    (hc : BlockAt p o (nwTSerCode S0 regX o)) :
    SerNatOKPT (spec := spec) w M enc p o (5 + S0.len + 5) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  have hFOKT := nwTSer_serFOKT (spec := spec) hw regQ_ge13 S0 hS0 M p o HB regX hc
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨g, hg⟩ := hFOKT.1 v
    have hvB : 5 + S0.time v + 5 ≤ tS / 2 := by have := htS v hvP; omega
    refine ⟨g, hg.mono ?_ ?_ hvB⟩
    · rintro c ⟨hpc, hR, -, hC, -, _, hFit, -⟩
      exact ⟨hpc, hR, by omega, fits_mono hFit (by dsimp only; omega)⟩
    · rintro c c' ⟨_, -, hOut, hC, -, _, hFit, -⟩
        ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
      have hKOut := hK regOut serKeepN_regOut_regQ
      have hKFp := hK regFp serKeepN_regFp_regQ
      have hKSt := hK regSt serKeepN_regSt_regQ
      subst hws
      have hpkLen : (packBits w (S0.bits v)).length = wordsFor w (S0.bits v).length :=
        packBits_length hw (S0.bits v)
      dsimp only at hwlen
      rw [hpkLen] at hwlen
      have hlen' : c'.data.regs regLen = (S0.bits v).length := by rwa [regLen_eq_regQ]
      refine ⟨hpc', ⟨?_, ?_, ?_, hHp, hKFp, hKSt, fun a ha => ?_⟩, hKOut⟩
      · simp only [haltOut]
        rw [hmem, hKOut, hOut, hC, hlen']
        exact unpackWords_writeWords_packBits hw c.data.mem (c.data.regs regHp) (S0.bits v)
      · rw [hKOut, hOut, hlen']; exact fits_mono hFit (by omega)
      · rw [hlen']; omega
      · rw [hmem, hC, writeWords_below c.data.mem _ _ ha]
  · have hvB : 2 * (5 + S0.time v + 5) ≤ tS := htS v hvP
    refine (hFOKT.2 v).mono ?_ ?_
    · rintro c _ ⟨hR, -, hC, -, _, hFit, -⟩
      exact ⟨hR, by omega, fits_mono hFit (by dsimp only; omega)⟩
    · rintro c _ ⟨-, -, hC, -, -, -, -⟩
      dsimp only; rw [hC]; omega

/-- Closed `NSerIT` for `flatNSer`. -/
theorem flatNSer_nserIT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    NSerIT (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π) :=
  sessFlatSer_t (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t ht π

/-- Closed `TSerIT` for `fsRecvStTSer`. -/
theorem fsRecvStTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) :
    TSerIT (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tserProd_t regQ_ge13 (flatNSer_nserIT w BV256 rfl _)
    (tserProd_t regQ_ge13 (flatNSer_nserIT w .nat rfl _)
      (tserList_t (flatNSer_nserIT w (.prod .nat BV256) rfl [false]) _ _))

/-- Closed `TSerIT` for `fsCrOptTSer`. -/
theorem fsCrOptTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) :
    TSerIT (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tserOpt_t regQ_ge13 (tserProd_t regQ_ge13 (flatNSer_nserIT w _ rfl _) (fsRecvStTSer_t w _))

/-- Closed `TSerIT` for `slotRTSer`. -/
theorem slotRTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) :
    TSerIT (slotRTSer (ℓ := ℓ) (Pt := Pt) w) :=
  tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
    (ofNSerI_t (flatNSer_nserIT w _ rfl _))

/-- Closed `TSerIT` for `fsPubRTSer`. -/
theorem fsPubRTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) :
    TSerIT (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
    (tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
      (tserUntaggedSum_t regQ_ge13 (fsCrOptTSer_t w _)
        (ofNSerI_t (flatNSer_nserIT w _ rfl _))))

/-- Closed `TSerIT` for `fsRatchetRTSer`. -/
theorem fsRatchetRTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) :
    TSerIT (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
    (tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
      (tserUntaggedSum_t regQ_ge13 (fsCrOptTSer_t w _)
        (ofNSerI_t (flatNSer_nserIT w _ rfl _))))

theorem fsRatchetPreBitTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) :
    TSerIT (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w) :=
  tserUntaggedSum_t regQ_ge13
    (tserPrefixed_t regQ_ge13 [false] (fsRatchetRTSer_t w [true]))
    (tserPrefixed_t regQ_ge13 [true] (ofNSerI_t (flatNSer_nserIT w .unit rfl [true])))

/-- **Closed `DesOKT` for `phaseDesCode` on any `adm` type `t`** (supports `.nat` leaves via
`ValFitsW`). -/
theorem phaseDesCode_desOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      1 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb (3 + T) t
      In := by
  obtain ⟨hpro, hrest⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  have hN : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4)
      (sLayPtDesLen w hw t (adm_noTbl t ha)) hb regC regQ regT regX (· = regSt) t
      (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w) In :=
    Computational.Proofs.WordRAM.Compile.Touched.Native.ndes_desFOKNT'
      (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p
      (o + 4) hb regC regQ regT regX (· = regSt) In nwRegs_regC_regQ regX_ne_regHp
      (fun i hi => keep_fp_st_ok i (Or.inr hi))
      (fun bs v hv => ⟨(hIn bs v hv).1, sLayPt_layOK hPt t (adm_noTbl t ha) ha v,
        (hIn bs v hv).2.1⟩)
      hdes
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)
  simpa only [phaseDesLen, show 3 + (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) =
      4 + sLayPtDesLen w hw t (adm_noTbl t ha) by omega] using
    desOKT_of_desFOKT (spec := spec) (T := 3 + T) hpro hF0 rfl (by omega)
      (fun bs v hv => by have := (hIn bs v hv).2.2; omega)

theorem fsSlotCC_desOKT_bool {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → Bool → Prop)
    (hIn : ∀ bs b, In bs b → bs = BitCodec.encode b ∧
      4 + ndesTD (sLayPt ℓ Pt .bool trivial) w bs.length ≤ fsOtherTD ℓ n)
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).des .bool o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsSlotCC ℓ Pt w hw n q).desLen .bool) hb
      (fsSlotCC ℓ Pt w hw n q).tD .bool In := by
  have hT3 : 3 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have h0 := phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt .bool rfl M p o hb
    (fsOtherTD ℓ n - 3) In
    (fun bs b hb' => ⟨(hIn bs b hb').1.trans (by
        rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]), trivial,
      by have := (hIn bs b hb').2; omega⟩) hc
  simpa [fsSlotCC, oneStageGameCodecCode, show 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n by omega]
    using h0

theorem dynFsSlotCC_desOKT_rIn {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) v ∧
      ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) v ∧
      4 + ndesTD (sLayPt ℓ Pt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) w bs.length ≤
        fsOtherTD ℓ n)
    (hc : BlockAt p o ((dynFsSlotCC ℓ Pt w hw n q).des (dynInTy .unit) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((dynFsSlotCC ℓ Pt w hw n q).desLen (dynInTy .unit)) hb
      (dynFsSlotCC ℓ Pt w hw n q).tD (dynInTy .unit) In := by
  have hT3 : 3 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have h0 := phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt (dynInTy .unit) rfl
    M p o hb (fsOtherTD ℓ n - 3) In
    (fun bs v hv => ⟨(hIn bs v hv).1, (hIn bs v hv).2.1, by have := (hIn bs v hv).2.2; omega⟩) hc
  simpa [dynFsSlotCC, dynOneStageGameCodecCode, dynInTy,
    show 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n by omega] using h0

/-- Closed `SerNatOKPT` for `(fsSlotCC ℓ Pt w hw n q).ser .unit` (and `dynFsSlotCC`). -/
theorem fsSlotCC_serNatOKPT_unit {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).ser .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((fsSlotCC ℓ Pt w hw n q).serLen .unit) HB Hmax
      (fsSlotCC ℓ Pt w hw n q).tS .unit (fun _ => True) Extra (fun bs _ => bs = []) := by
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sUnit
    (ofNSerI_t (flatNSer_nserIT w .unit rfl [])) (HB := HB) (Hmax := Hmax)
    (tS := fsOtherTS ℓ q) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).time v + 5) ≤
        fsOtherTS ℓ q
      have hb0 : (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v = [] := rfl
      rw [hb0] at ht
      simp only [List.length_nil] at ht
      unfold fsOtherTS; omega)
    hc
  have hbits : ∀ u : Unit,
      (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits u = [] := fun _ => rfl
  simpa [fsSlotCC, oneStageGameCodecCode, sUnit, ofNSerI, flatNSer, hbits] using h

/-- Closed `SerNatOKPT` for `(fsSlotCC ℓ Pt w hw n q).ser .bool` (and `dynFsSlotCC`). -/
theorem fsSlotCC_serNatOKPT_bool {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).ser .bool o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((fsSlotCC ℓ Pt w hw n q).serLen .bool) HB Hmax
      (fsSlotCC ℓ Pt w hw n q).tS .bool (fun _ => True) Extra
      (fun bs b => bs = BitCodec.encode b) := by
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sBool
    (ofNSerI_t (flatNSer_nserIT w .bool rfl [])) (HB := HB) (Hmax := Hmax)
    (tS := fsOtherTS ℓ q) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).time v + 5) ≤
        fsOtherTS ℓ q
      have hb1 : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).bits v).length =
          1 := by
        cases v <;> rfl
      rw [hb1] at ht
      simp only [navCode, Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps,
        List.flatMap_nil, List.length_cons, List.length_nil] at ht
      unfold fsOtherTS; omega)
    hc
  have hbits : ∀ b : Bool, (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl []).bits b =
      BitCodec.encode b := fun b => by
    cases b <;> rfl
  simpa [fsSlotCC, oneStageGameCodecCode, sBool, ofNSerI, hbits] using h

/-- Closed `SerNatOKPT` for `(fsSlotCC ℓ Pt w hw n q).ser (slotOtccaCodec ℓ Pt).R` (and `dynFsSlotCC`). -/
theorem fsSlotCC_serNatOKPT_R {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {P : (slotOtccaCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q)
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).ser (slotOtccaCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsSlotCC ℓ Pt w hw n q).serLen (slotOtccaCodec ℓ Pt).R) HB Hmax
      (fsSlotCC ℓ Pt w hw n q).tS (slotOtccaCodec ℓ Pt).R P Extra
      (fun bs v => bs = (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (slotRTSer w) (slotRTSer_t w) htS hc

/-! ### Per-Phase `CodecCode` Decomposition & Closed `DesOKT` + `SerNatOKPT` for `fsRatchet2StageRC` -/

@[expose] def fsRatchetCCI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (w : ℕ) (hw : 0 < w) :
    CodecCode (atomicSig ℓ Pt) :=
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  singlePhaseCodecCode
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn)
    (nwTSerCode sUnit regX) (5 + sUnit.len + 5)
    (nwTSerCode_length sUnit regX)
    (2 ^ 20) (2 ^ 16)

@[expose] def fsRatchetCCP (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  let sPre := fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w
  singlePhaseCodecCode
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (nwTSerCode sPre regX) (5 + sPre.len + 5)
    (nwTSerCode_length sPre regX)
    (fsOtherTD ℓ n) (fsOtherTS ℓ q)

@[expose] def fsRatchetCCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) : CodecCode (atomicSig ℓ Pt) :=
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  singlePhaseCodecCode
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
    (nwTSerCode sUnit regX) (5 + sUnit.len + 5)
    (nwTSerCode_length sUnit regX)
    (2 ^ 20) (2 ^ 16)

@[expose] def fsRatchetCCR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let sR := fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []
  singlePhaseCodecCode
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .unit trivial)
    (nwTSerCode sR regX) (5 + sR.len + 5)
    (nwTSerCode_length sR regX)
    (2 ^ 20) (fsOtherTS ℓ q)

@[expose] def fsRatchetCCO (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  let sR := fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []
  singlePhaseCodecCode
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (nwTSerCode sR regX) (5 + sR.len + 5)
    (nwTSerCode_length sR regX)
    (fsOtherTD ℓ n) (fsOtherTS ℓ q)

@[expose] def fsRatchetCCF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) : CodecCode (atomicSig ℓ Pt) :=
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  singlePhaseCodecCode
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (nwTSerCode sBool regX) (5 + sBool.len + 5)
    (nwTSerCode_length sBool regX)
    (2 ^ 20) (2 ^ 16)

theorem fsRatchet2StageRC_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (w : ℕ) (hw : 0 < w) (n q : ℕ)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) :
    fsRatchet2StageRC rIn hrIn w hw n q E EC R =
      nativeRC2 E EC R
        (fsRatchetCCI ℓ Pt rIn hrIn w hw)
        (fsRatchetCCP ℓ Pt w hw n q)
        (fsRatchetCCC ℓ Pt w hw)
        (fsRatchetCCR ℓ Pt w hw q)
        (fsRatchetCCO ℓ Pt w hw n q)
        (fsRatchetCCF ℓ Pt w hw)
        (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
        (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) := rfl

theorem fsRatchetCCI_serNatOKPT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsRatchetCCI ℓ Pt rIn hrIn w hw).ser .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCI ℓ Pt rIn hrIn w hw).serLen .unit) HB Hmax
      (fsRatchetCCI ℓ Pt rIn hrIn w hw).tS .unit (fun _ => True) Extra
      (fun bs _ => bs = []) := by
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sUnit
    (ofNSerI_t (flatNSer_nserIT w .unit rfl [])) (HB := HB) (Hmax := Hmax)
    (tS := 2 ^ 16) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).time v + 5) ≤
        2 ^ 16
      have hb0 : (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v = [] := rfl
      rw [hb0] at ht
      simp only [List.length_nil] at ht; omega)
    hc
  have hbits : ∀ u : Unit,
      (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits u = [] := fun _ => rfl
  simpa [fsRatchetCCI, singlePhaseCodecCode, sUnit, ofNSerI, flatNSer, hbits] using h

theorem fsRatchetCCP_serNatOKPT {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ)
    {P : (Ty.sum (fsaeadRatchetCodec ℓ Pt).R .unit).denote → Prop}
    {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v →
      2 * (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q)
    (hc : BlockAt p o
      ((fsRatchetCCP ℓ Pt w hw n q).ser (.sum (fsaeadRatchetCodec ℓ Pt).R .unit) o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCP ℓ Pt w hw n q).serLen (.sum (fsaeadRatchetCodec ℓ Pt).R .unit)) HB Hmax
      (fsRatchetCCP ℓ Pt w hw n q).tS (.sum (fsaeadRatchetCodec ℓ Pt).R .unit) P Extra
      (fun bs v => bs = (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (fsRatchetPreBitTSer w) (fsRatchetPreBitTSer_t w)
    htS hc

theorem fsRatchetCCC_desOKT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → Bool → Prop)
    (hIn : ∀ bs b, In bs b → bs = BitCodec.encode b ∧
      4 + ndesTD (sLayPt ℓ Pt .bool trivial) w bs.length ≤ 2 ^ 20)
    (hc : BlockAt p o ((fsRatchetCCC ℓ Pt w hw).des .bool o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCC ℓ Pt w hw).desLen .bool) hb
      (fsRatchetCCC ℓ Pt w hw).tD .bool In := by
  have h0 := phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt .bool rfl M p o hb
    (2 ^ 20 - 3) In
    (fun bs b hb' => ⟨(hIn bs b hb').1.trans (by
        rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]), trivial,
      by have := (hIn bs b hb').2; omega⟩) hc
  simpa [fsRatchetCCC, singlePhaseCodecCode, show 3 + (2 ^ 20 - 3) = 2 ^ 20 by decide] using h0

theorem fsRatchetCCC_serNatOKPT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsRatchetCCC ℓ Pt w hw).ser .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCC ℓ Pt w hw).serLen .unit) HB Hmax
      (fsRatchetCCC ℓ Pt w hw).tS .unit (fun _ => True) Extra (fun bs _ => bs = []) := by
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sUnit
    (ofNSerI_t (flatNSer_nserIT w .unit rfl [])) (HB := HB) (Hmax := Hmax)
    (tS := 2 ^ 16) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).time v + 5) ≤
        2 ^ 16
      have hb0 : (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v = [] := rfl
      rw [hb0] at ht
      simp only [List.length_nil] at ht; omega)
    hc
  have hbits : ∀ u : Unit,
      (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits u = [] := fun _ => rfl
  simpa [fsRatchetCCC, singlePhaseCodecCode, sUnit, ofNSerI, flatNSer, hbits] using h

theorem fsRatchetCCR_desOKT {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → Unit → Prop)
    (hIn : ∀ bs u, In bs u → bs = [] ∧
      4 + ndesTD (sLayPt ℓ Pt .unit trivial) w bs.length ≤ 2 ^ 20)
    (hc : BlockAt p o ((fsRatchetCCR ℓ Pt w hw q).des .unit o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCR ℓ Pt w hw q).desLen .unit) hb
      (fsRatchetCCR ℓ Pt w hw q).tD .unit In := by
  have h0 := phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt .unit rfl M p o hb
    (2 ^ 20 - 3) In
    (fun bs u hu => ⟨(hIn bs u hu).1.trans (by
        cases u; rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; rfl), trivial,
      by have := (hIn bs u hu).2; omega⟩) hc
  simpa [fsRatchetCCR, singlePhaseCodecCode, show 3 + (2 ^ 20 - 3) = 2 ^ 20 by decide] using h0

theorem fsRatchetCCR_serNatOKPT {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {P : (fsaeadRatchetCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsOtherTS ℓ q)
    (hc : BlockAt p o ((fsRatchetCCR ℓ Pt w hw q).ser (fsaeadRatchetCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCR ℓ Pt w hw q).serLen (fsaeadRatchetCodec ℓ Pt).R) HB Hmax
      (fsRatchetCCR ℓ Pt w hw q).tS (fsaeadRatchetCodec ℓ Pt).R P Extra
      (fun bs v => bs = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (fsRatchetRTSer w []) (fsRatchetRTSer_t w []) htS hc

theorem fsRatchetCCO_serNatOKPT {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {P : (fsaeadRatchetCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsOtherTS ℓ q)
    (hc : BlockAt p o ((fsRatchetCCO ℓ Pt w hw n q).ser (fsaeadRatchetCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCO ℓ Pt w hw n q).serLen (fsaeadRatchetCodec ℓ Pt).R) HB Hmax
      (fsRatchetCCO ℓ Pt w hw n q).tS (fsaeadRatchetCodec ℓ Pt).R P Extra
      (fun bs v => bs = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (fsRatchetRTSer w []) (fsRatchetRTSer_t w []) htS hc

theorem fsRatchetCCF_desOKT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → (Bool × Unit) → Prop)
    (hIn : ∀ bs bu, In bs bu → bs = BitCodec.encode bu.1 ∧
      4 + ndesTD (sLayPt ℓ Pt (.prod .bool .unit) ⟨trivial, trivial⟩) w bs.length ≤ 2 ^ 20)
    (hc : BlockAt p o ((fsRatchetCCF ℓ Pt w hw).des (.prod .bool .unit) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCF ℓ Pt w hw).desLen (.prod .bool .unit)) hb
      (fsRatchetCCF ℓ Pt w hw).tD (.prod .bool .unit) In := by
  have h0 := phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt (.prod .bool .unit) rfl
    M p o hb (2 ^ 20 - 3) In
    (fun bs ⟨b, _⟩ hbu => by
      obtain ⟨hbs, hT⟩ := hIn bs (b, ()) hbu
      refine ⟨?_, ⟨trivial, trivial⟩, by omega⟩
      rw [hbs, sLayPt_layEnc_eq_sLay, sLay_layEnc]
      cases b <;> rfl)
    hc
  simpa [fsRatchetCCF, singlePhaseCodecCode, show 3 + (2 ^ 20 - 3) = 2 ^ 20 by decide] using h0

theorem fsRatchetCCF_serNatOKPT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsRatchetCCF ℓ Pt w hw).ser .bool o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCF ℓ Pt w hw).serLen .bool) HB Hmax
      (fsRatchetCCF ℓ Pt w hw).tS .bool (fun _ => True) Extra
      (fun bs b => bs = BitCodec.encode b) := by
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sBool
    (ofNSerI_t (flatNSer_nserIT w .bool rfl [])) (HB := HB) (Hmax := Hmax)
    (tS := 2 ^ 16) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).time v + 5) ≤
        2 ^ 16
      have hb1 : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).bits v).length =
          1 := by
        cases v <;> rfl
      rw [hb1] at ht
      simp only [navCode, Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps,
        List.flatMap_nil, List.length_cons, List.length_nil] at ht; omega)
    hc
  have hbits : ∀ b : Bool, (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl []).bits b =
      BitCodec.encode b := fun b => by
    cases b <;> rfl
  simpa [fsRatchetCCF, singlePhaseCodecCode, sBool, ofNSerI, hbits] using h

end FsPhaseCodecsTouched

/-! ## §4. Concrete Challenger-Level `< B` & `RAMPhaseHaltsStepAt` Closers (1-Stage & 2-Stage `Fs`)
with 0 Open `ExtOKCHaltOn` / `DesOKT` / `SerNatOKPT` Hypotheses + Regime A & B Witnesses -/

section FsConcretePhaseClosers

end FsConcretePhaseClosers

end Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase
