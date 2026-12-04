/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Words
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWrAux
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp  -- proof-setup: allow-public-import shared sibling definitions and theorems

/-!
# SessionTouchedSlices34QueryCodes — Slices s3 and s4 per-op QueryCodeOKOnHT and ExtOKCHaltOn

**Not trusted.** Split sub-module of `SessionTouchedSlices34` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes

open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp (nw_desFOKNT_bs sLayPtCap_blockTouched sLayPt_desFOKNT_clamp sLayPt_desFOKNT_clamp65 sLayPt_desFOKNT_fpSt65 sessTag_primOKC_at_cap_HT sessTag_primOKC_capNat65_HT queryPrimOKN_post_bPost_HT mkSessQueryCodeOfChal_opCap_okOnHT mkSessQueryCodeAll_opCap_okOnHT)

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (SessPrimBundle sessPrimAnsBudget sessionIOBound sessionTimeH
  sessionWireMin)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG SessG advWire gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt TransducerWireSpec ansBudgetSum natToBits packBits ramRunPhase wordBits
  wordsFor writeWords)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec
  GhostStT Iface Ops PK PlainT PtT SMTag SMTagDF Sig Ty atomicFig8Ops atomicPureOps
  atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface e2eSessionCodec emptyOps fig8CtOfV
  fig8CtT fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT fsRecvStOfV
  fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lpubOfV lpubT
  prngTargetIface recvResultDec recvResultT smQT smQenc smRT smRrDec smRrT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG RedGenOK1 compileRedB)
open Computational.Proofs.WordRAM.Compile.Compose (ExprOK.mono_time FinPost seq_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast compileExpr
  exprExtra exprLen exprReq foldrX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr Slots ValFitsW
  cellPtr exprFitsW gsupp numRegs regFp regHp tblWord trieFind triePathBelow wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree det_ite_false det_ite_true det_of
  det_seq det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desOptArmP
  desOptArmP_facts desProdP1 desProdP1_facts desProdP1_safe desProdP2 desProdP2_facts
  desProdP2_safe desRestoreR desRestoreR_facts desRestoreR_safe desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn fits_mono navCode navCode_data
  navCode_safe navFrom navFrom_append navIn_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app det_point)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK
  blockSpec_choose finLoadCode pairLoadCode pairLoadCode_exec ramLoad_eq regC regLen regOut
  regSt regT regX serPreCode serPreCode_exec serPreCode_safe stStoreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_mono Repr_stable Repr_transfer
  Repr_update Safe SafeAll exec execs execs_pc loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time TailPost TailPre envHead
  envHead_cons framePre_head qSeg1 qSeg1_exec qSeg1_length qSeg1_safe qSeg4_exec qSeg4_safe
  queryCfg_regs_ne queryCfg_regs_outLen regD regQ unpackWords_writeWords_packBits
  unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN codeQueryN_length
  qSeg3N qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKG)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (trieFind_step triePathBelow_le
  triePathBelow_step)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.BitsRd (rdFixOK)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_of_le_w fits_one lenR_ne loopC_parts wrConstOK)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC loopC_length rdFix rdFix_length rdNat
  rdNat_length wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag rdAll)
open Computational.Proofs.WordRAM.Native.DesComb (arm_core layEnc_opt_none layEnc_opt_some
  layEnc_prod layEnc_sum_inl layEnc_sum_inr ndesOpt ndesProd ndesSum prod_core tag_read)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono ndes_cost tagK
  wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs bitsAt_norm div_le_wordsFor div_split nwP
  nwP_facts nwP_length nwP_safe)
open Computational.Proofs.WordRAM.Native.DesI (NDesI NDesPost NDesPre NScratch bitsAt_frame
  fixBits_one_bool nscr_ne rdPre_of rdPre_prefix)
open Computational.Proofs.WordRAM.Native.DesList (encPre encPre_take_succ flag_read layEncList_head
  layEncList_split loopT_tBL nhp nhp_ge nhp_ge_idx nhp_le nhp_length nhp_succ nhp_zero nlAlloc nlB1
  nlB1_facts nlB1_safe nlB2 nlB2_facts nlB2_safe nlPre nlPre_facts nlPre_safe nprev nprev_bounds
  tBL)
open Computational.Proofs.WordRAM.Native.DesTag (NTagI TagLay.depth idx_inl idx_inr idx_le_depth
  tagPay_inl tagPay_inr tagPay_one)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay TagOK fixBits layEnc layEncList tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPost RdPre WrPost WrPre)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nserPre_after_nav
  nserPre_after_post nwSerCode nwSerCode_length nwSerPre nwSerPre_facts nwSerPre_length
  nwSerPre_safe nwSer_serFOK serKeepN_regFp_regQ serKeepN_regOut_regQ serKeepN_regSt_regQ
  wrPre_after_post wrPre_goto wrPre_mono)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  grpCod_adm grpCod_layEnc prngCod_adm sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc
  sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc
  sLay_smRr_layEnc spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr curveOpDomSer
  curveOpDomSer_bits encode_boolToParty fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr flatSer flatSer_bits flatSer_time_le flatTimeConst fsaeadHeaderChalSer
  fsaeadHeaderChalSer_bits_inr grpOpDomSer grpOpDomSer_bits lawful_wireBij_domCodec
  length_lt_layEncList mem_layEnc_le_layEncList prngChalSer prngChalSer_bits_inr ptDecDomSer
  ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc samplePtDomSer
  samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits
  tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data queryCfg queryIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched BlockTouched ExtOKOnT
  ExprOKT GenOKT InstrTouchedBelow InstrsTouchedBelow TouchedBelow blockExitsTouched_of_blockSpec
  blockExitsTouched_of_det blockExitsTouched_seq_of_left isSimpleAll simple_blockExitsTouched
  simple_blockTouched touchedBelow_of_blockSpec)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn compileExpr_okT
  loopBase_extOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesFOKT DesOKT DetBT
  DetBT.of_detB_blockTouched SerFOKT detBT_ite_false detBT_ite_true detBT_loopK detBT_param
  detBT_point detBT_seq detBT_straight navCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT NDesIT NSerIT NTagIT
  arm_coreQ_BT ndes_desFOKNT ndes_desFOKNT' ndes_t ntag_t nwSer_serFOKT rdFix_blockTouched
  rdNat_blockTouched tag_read_BT wrConst_detBT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT
  finishPCN_touched_where glue_suf_spec_touched handlePCN_touched_where initPCN_touched_where
  serNatOKPT_of_flatSer serNatOKPT_of_nwSerCode)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (AGuardTagHT ckaChalSer_t curveOpDomSer_t
  fig8SmChalSer_t fig8SmDFChalSer_t fsaeadHeaderChalSer_t grpOpDomSer_t lenGuardTagOK_HT
  prngChalSer_t ptDecDomSer_t ptEncDomSer_t queryAfterHead_exitsHT queryTailN_exitsHT
  sLayPt_desFOKNT_of_fits samplePtDomSer_t sessFlatSer_t spqrFlatOpDomSer_t symOpDomSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompOKGHT ExtOKCHaltOn GenOKCHT PrimOKCHT QueryCodeOKOnHT
  blockExitsHaltTouchedWhere_of_det blockExitsHaltTouchedWhere_seq
  simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8Dst dynFig8FB dynFig8HB
  dynFig8SmCodecCode dynFig8SmDFCodecCode dynFig8XF dynFig8XI dynFig8XS)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (NDesCap clampCr clampCrRaw
  clampNat clampNat_eq_self clampRegCode codeQueryNPost
  crPostExpr emptyLoopBase_extOK encode_nat_length_eq fig8CapNat fig8Cod_adm_ne_cr fig8CrRawStT
  fig8CrRawT fig8CrRawT_adm fig8DFCod_adm_ne_cr fsCapNat
  layEnc_clampNat_length_le natLeavesLt_clampNat
  ndesListCap ndesNatCap ndesOptCap ndesProdCap ndesSumCap ofCrRaw ofCrRawSt sLayPtCap
  sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp sLayPt_ndes_clamp_ok
  toCrRaw toCrRawSt valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (cka_primAdd_domain liftSessBaseRed
  prng_primAdd_domain reSampEC sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK ckaG_sigma_split
  fig8DFG_sigma_split fig8G_sigma_split fsG_sigma_split
  mkSessQueryCodeOfChal pqLenGuardBlk_sessWireAnsA_ok
  primAddAnsBits prngG_sigma_split reSampQC sessBaseExtCodeC sessFlatTag
  sessPureExtCode sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch NSerPre4 TSer4 TSerI
  TWrPost4 assoc5Val_fig8SmQLOfQ assoc6Val_fig8SmDFQLOfQ assocSumVal encodeListBits fig8NativeRedCode
  fig8SerShiftPre fig8SerShiftPre_length fig8SmCodecCode fig8SmDFCodecCode fig8SmDFQDesCode
  fig8SmDFQDesLen fig8SmDFQL fig8SmDFQLOfQ fig8SmDFQL_adm fig8SmDFQL_layEnc fig8SmDesLen
  fig8SmQDesCode fig8SmQDesLen fig8SmQL fig8SmQLOfQ fig8SmQL_adm fig8SmQL_layEnc fig8SmRSerCode
  fig8SmRSerLen fig8SmRTSer fig8SmSer fig8SmSerLen fig8TailSetup fig8TailSetup_length
  fig8TblLoadIdx fig8TblStepPost listTimeSum loopGSum loopTSum natLeavesFit_fig8SmDFQLOfQ
  natLeavesFit_fig8SmQLOfQ nwTSer4Code nwTSer4Code_length ofNSerI ofTSerI optRecvSer phaseDesCode
  phaseDesCode_length phaseDesLen serNatOKP_of_nwTSer4Code tblEntryTimeSum tblLookupCode
  tblLookupCode_length tblLookupCode_ok tblLookupFin tblPrefixStep tblPrefixStep_length tblTrieStep
  tser4Opt tser4Prod tser4TblPrefixRest tser4UntaggedSum tserList tserListPre tserListStep tserOpt
  tserProd tserUntaggedSum valFitsW_of_natLeavesFit_and_len)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmDFQL_layConst65_le
  fig8SmQL_layConst65_le fig8SmRSerCode_serNatOKP_split fig8SmRTSerBound
  fig8SmRTSer_time_le_arm0 fig8SmRTSer_time_le_arm1 mkSessQueryCodeAll_cap
  mkSessQueryCodeOfChal_cap ndesTD65 ndesTD65_mono queryPrimOKN_clamp_cap sessTag_primOKC_at_cap
  tyNoList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8AnsFwd fig8DFAnsFwd
  fig8DFToQ fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij
  prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap fig8DFAnsCap fsAnsCap
  sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.clampN natFieldsFit natLeavesFit_clampN sat_lt)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost bPost_ge_28 bPost_w_ok
  dfChalAnsA_at dfChalAnsA_at_prim dfChalQC_at dfChalQC_at_ok f8ChalQC_at
  fig8ChalAnsA_at fig8ChalAnsA_at_prim fsChalAnsA_at fsChalAnsA_at_prim queryPrimOKN_post_bPost)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (LeftTagPost boolPhaseDesCode
  boolPhaseDesLen boolPhaseDesOK boolPhaseSerCode boolPhaseSerLen boolPhaseSerNatOKP
  fig8DFQPhaseDesCode fig8DFQPhaseDesLen fig8DFQTagLay fig8DFQTagLay_depth fig8DFQTagLay_tagW
  fig8DFQ_phaseDesOK heapSumIdx heapSumIdxLen heapSumIdx_length heapSumIdx_ok leftTagBits
  leftTagPhaseDesCode leftTagPhaseDesCode_length leftTagPhaseDesLen leftTagPhaseDesOK leftTagTD
  ndesLeftTagCode ndesLeftTagCode_length ndesLeftTagLen ndesLeftTag_ok nw_desFOKN_bs rdLeftTag
  rdLeftTagLen rdLeftTagTime rdLeftTagTime_le rdLeftTag_length rdLeftTag_ok sessPhaseCodecCode
  smQTagLay smQTagLay_depth smQTagLay_tagOK smQTagLay_tagW smQTPhaseDesCode smQTPhaseDesLen
  smQT_natLeavesFit smQT_phaseDesOK smQ_bits_eq smQenc_layEnc_len_le smRTFitsTS smRTFlatConst
  smRTSerCode smRTSerLen smRT_arm0_encode smRT_arm1_encode smRT_arm2_encode smRT_decR
  smRT_encode_le_of_repr smRT_serNatOKP smRT_serNatOKP_of_hmax unitPhaseDesCode
  unitPhaseDesLen unitPhaseDesOK unitPhaseSerCode unitPhaseSerLen unitPhaseSerNatOKP)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFTD outerDFTS outerDFXF
  outerDFXI outerDFXS outerDst outerFB outerHB outerPrimCap outerSessTD outerSessTS outerSessXF
  outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaSessQueryCode_opCap
  dfChalAnsA_opCap dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8SessQueryCodeAll_opCap
  f8SessQueryCode_opCap fig8ChalAnsA_opCap fsChalAnsA_opCap fsSessQueryCode_opCap
  mkSessQueryCodeAll_opCap mkSessQueryCodeOfChal_opCap prngChalAnsA_opCap prngSessQueryCode_opCap
  sessAnsPred_opCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.PrependConstIds (dynIdsBitLen encode_idKeyPair_length
  encode_pair_length)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (InvSessT codeQueryN_haltTouched_cap compileComp_sessPureExtCode_ok35HT compileComp_sessSpqrExtCode_ok35HT compilePhase_compOKGHT_of_genOKCHT_sess nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt sessAtomicSampCodeR_ok35HT sessionBankSize spqrStateSplitInline97 touched_wireIso_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desFOKT_assocSum
  desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT detBT_loop_sum spqrChainAddEpochDomSer_nserIT)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP SerNatPost SerNatPre
  blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des
  blockAt_stepN_ser finishPCN handlePCN initPCN keep_regSt nativeRC reSampEC_sessBase_eq
  regLen_eq_regQ)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open _root_.MainSecurity (OracleRAMTransducer WireCodec ramLoad unpackWords)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK DesFPost DesFPre desPrologue)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Compile.Phase (loadCfg pairLoadCode_safe writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tblWord_fin)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (instrsTouchedBelow_append repr_prod_bounds)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (detBT_loop detBT_vac)
open Computational.Proofs.WordRAM.Compile.Touched.Native (blockTouched_after_navSer
  wrConst_blockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (desSerOKG_touched_where
  desStore_prefix_spec_touched)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (pairLoadCode_instrsTouchedBelow
  pairLoadCode_isSimpleAll ramLoad_touched_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono)
open Computational.Proofs.WordRAM.Native.BitsWr (packBits_length_mono)
open Computational.Proofs.WordRAM.Native.BitsWrAux (writeWords_self writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.DesCost (ntag_cost)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (regLen_ge13)
open Computational.Proofs.WordRAM.Native.SerI (wrPost_data wrPost_trans)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams compileFig8Adv
  compileRedB_reSampR compileSessAdv fig8ToSessOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB mkSessRedParams
  reSamp_liftFig8_queriesIn_flat reSamp_liftFig8_redOps sessPureOpB)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch TWrPost assoc5Code
  assoc5Code_length assoc5Val assoc6Code assoc6Code_length assoc6Val assocSumCode
  assocSumCode_length fig8SmDFR_decR_eq_rdec fig8SmRSerCode_length fig8SmRTSer_time_le
  fig8SmR_decR_eq_rdec fig8StRestT fig8StSer fig8StTailSer fig8StTailT flatNSer flatSer_noWrite_rI
  fsRecvStTSer nativeWire_decodeOut_eq noWriteReg phaseDesAssoc5Code phaseDesAssoc5Len
  phaseDesAssoc6Code phaseDesAssoc6Len sumL5 sumL6 sumR5 sumR6 tblLookupPre)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (qfree_ndesLeftTagCode)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (pureOkOpB
  reSamp_liftSessBaseRed_redOps_spqrSplit sessOkOpB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (desSerOKG_finishN desSerOKG_handleN
  desSerOK_initN sessLiftOpPred)

/-! ## §2a. Slice `s3` (`Fig8`) & §3a Slice `s4` (`OuterDF`) Closed `*_opCap` `QueryCodeOKOnHT` & `ExtOKCHaltOn` -/

section Fig8AndOuterDFQueryCodes

private theorem sessAnsPred_opCap_prim_iff_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x : _) (y : _) (o : SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g = some o) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g x y ↔
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (capOp o) g x y := by
  rcases g with g₁ | (g₂ | g₀)
  · dsimp only [sessAnsPred_opCap]
    rw [ho]
  · rcases g₂ with ⟨s, h⟩
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · dsimp only [sessOpOfBaseTag] at ho
      injection ho with hEq
      subst hEq
      rfl
  · cases ho

private theorem fsHdrAns_layEnc_s3 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT)
          (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  rcases g₀ with _ | _ | _ | _ | _ | _
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV
      (sLay_lct_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV
      (sLay_lct_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV
      (sLay_fsSendSt_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod fsSendStT fsRecvStT)
      (adm_noTbl (.prod fsSendStT fsRecvStT) rfl)
      (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
      (fun ⟨ss, rs⟩ => by
        rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]; rfl) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT))
      _ (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT))
      _ (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm

private theorem fig8SmAns_layEnc_ne_cr_s3 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
        (.inr (fig8ToQ ℓ Pt g₀ x)) (Fig8WireBij.fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT)
          (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  cases g₀ with
  | tr => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
      (sLay_fig8Ct_layEnc _) y).symm
  | ch => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
      (sLay_fig8Ct_layEnc _) y).symm
  | dl => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | ij => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | cr => exact absurd rfl hne

private theorem fig8SmDFAns_layEnc_ne_cr_s4 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
        (.inr (fig8DFToQ ℓ Pt g₀ x)) (fig8DFAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ (fig8DFCod_adm_ne_cr g₀ hne))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT)
          (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  cases g₀ with
  | tr => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
      (sLay_fig8Ct_layEnc _) y).symm
  | ch => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
      (sLay_fig8Ct_layEnc _) y).symm
  | dl => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | ij => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | df => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | cr => exact absurd rfl hne

/-- **Closed `QueryCodeOKOnHT` for `ckaSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem ckaSessQueryCode_opCap_okOnHT {ℓ w capChal B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := ckaTargetIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (ckaWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (ckaWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y) :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (ckaChalAnsA_opCap capOp capChal) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) g = true)
      (reSampQC f (ckaSessQueryCode_opCap w hw0 capOp capChal)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
    ckaG_sigma_split (ckaWireBij ℓ Pt) P
    (sessAnsPred_opCap_prim_iff_local (ckaWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_
  refine PrimOKCHT.mono_time
    (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcapChal hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
      ckaG_sigma_split (ckaWireBij ℓ Pt) (A := ckaChalAnsA_opCap capOp capChal)
      M (.inr (.inr g₀)) P (fun _ _ => Iff.rfl) (hPAchal g₀)
      (ckaCod_adm g₀) (by cases g₀ <;> rfl)
      (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (ckaChalSer_t w regQ_ge13 [true] g₀)
      (ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) ?_)
    (fun _ => Nat.le_add_left _ _)
  intro _ y
  rcases g₀ with _ | _ | _ | _ | _
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .send) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .sendBad) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .chall) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .receive) _ y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV
      (sLay_ckaSt_layEnc _) y).symm

/-- **Closed `QueryCodeOKOnHT` for `prngSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem prngSessQueryCode_opCap_okOnHT {ℓ w capChal B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := prngTargetIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (prngWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (prngWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y) :
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (prngChalAnsA_opCap capOp capChal) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) g = true)
      (reSampQC f (prngSessQueryCode_opCap w hw0 capOp capChal)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
    prngG_sigma_split (prngWireBij ℓ Pt) P
    (sessAnsPred_opCap_prim_iff_local (prngWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_
  refine PrimOKCHT.mono_time
    (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcapChal hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
      prngG_sigma_split (prngWireBij ℓ Pt) (A := prngChalAnsA_opCap capOp capChal)
      M (.inr (.inr g₀)) P (fun _ _ => Iff.rfl) (hPAchal g₀)
      (prngCod_adm g₀) (by cases g₀ <;> rfl)
      (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (prngChalSer_t w regQ_ge13 [true] g₀)
      (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) ?_)
    (fun _ => Nat.le_add_left _ _)
  intro _ y
  rcases g₀ with _ | _ | _ | _
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .process) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .challPrng) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .challPrf) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .corr) _ y).symm

/-- **Closed `QueryCodeOKOnHT` for `fsSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem fsSessQueryCode_opCap_okOnHT {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (fsChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  refine mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt hL fsG_sigma_split
    (fsaeadHeaderWireBij ℓ Pt) P
    (sessAnsPred_opCap_prim_iff_local (fsaeadHeaderWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_
  exact PrimOKCHT.mono_time
    (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (hcapTag g₀) hcapNat hPt hL fsG_sigma_split
      (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr g₀)) P
      (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl) (hPAchal g₀)
      (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (fsaeadHeaderChalSer_t w regQ_ge13 [true] g₀)
      (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fsHdrAns_layEnc_s3 g₀))
    (fun _ => Nat.le_add_left _ _)

private theorem foldrX_zero {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX f (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by simp [foldrX, foldrX_zero f xs z]

private theorem sLay_list_map_layEnc {ℓ : ℕ} {Pt α : Type} [BitCodec Pt] [BitCodec α]
    {msgT : Ty (atomicSig ℓ Pt)} (hm : msgT.NoTbl) (f : msgT.denote → α)
    (hf : ∀ m, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT hm) m = BitCodec.encode (f m)) :
    ∀ xs : List msgT.denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list msgT) hm) xs = BitCodec.encode (xs.map f)
  | [] => by simp only [sLay, layEnc, layEncList, List.map]; rfl
  | x :: xs => by
      have ih := sLay_list_map_layEnc hm f hf xs
      simp only [sLay, layEnc] at ih
      simp only [sLay, layEnc, layEncList, List.map, hf x, ih]
      rfl

private theorem layEnc_sLay_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) none = [false] := by
  simp [sLay, layEnc]

private theorem layEnc_sLay_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (show t.NoTbl from h)) x := by
  simp [sLay, layEnc]

private theorem layEnc_sLay_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) h) x =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (show t.NoTbl from h.1)) x.1 ++
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt u (show u.NoTbl from h.2)) x.2 := by
  simp [sLay, layEnc]

private theorem fig8St_layEnc_toCrRaw {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    BitCodec.encode (a.map fig8StOfV) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a) := by
  rw [sLayPt_layEnc_eq_sLay]
  cases a with
  | none =>
      have hnone : toCrRaw (ℓ := ℓ) (Pt := Pt) none = none := rfl
      rw [hnone, layEnc_sLay_none (Pt := Pt)]
      rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hvs := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT)
        (adm_noTbl fsSendStT rfl) fsSendStOfV (sLay_fsSendSt_layEnc _) vs?
      have hvr := sLay_list_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .opt fsRecvStT)
        (adm_noTbl (.opt fsRecvStT) rfl) (Option.map fsRecvStOfV)
        (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRecvStT)
          (adm_noTbl fsRecvStT rfl) fsRecvStOfV (sLay_fsRecvSt_layEnc _))
        ((List.range (tc + 1)).map vrTbl)
      rw [List.map_map] at hvr
      have hcka := sLay_ckaSt_layEnc (ℓ := ℓ) (Pt := Pt) (adm_noTbl ckaStT rfl) γv
      have hcur := sLay_layEnc (ℓ := ℓ) (Pt := Pt) (.opt PtT) (adm_noTbl (.opt PtT) rfl) cur?
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLay_some (Pt := Pt),
        layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt),
        layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt)]
      have hp : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) p = BitCodec.encode p := by
        simp [sLay, layEnc]; rfl
      have hrk : layEnc (aEnc ℓ Pt) (sLay ℓ Pt BV256 trivial) rk = BitCodec.encode rk := by
        simp [sLay, layEnc]; rfl
      have htc : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .nat trivial) tc = BitCodec.encode tc := by
        simp [sLay, layEnc]
      dsimp only
      rw [hp, hrk, hvs, hvr, hcka, hcur, htc]
      change true ::
          (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++
            (BitCodec.encode rk ++
              (BitCodec.encode (vs?.map fsSendStOfV) ++
                (BitCodec.encode
                  (List.map (Option.map fsRecvStOfV ∘ vrTbl) (List.range (tc + 1))) ++
                  (BitCodec.encode (ckaStOfV γv) ++
                    (BitCodec.encode cur? ++ BitCodec.encode tc)))))) = _
      rw [encode_boolToParty]

private theorem layEncList_take_le {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (L : Lay t) :
    ∀ (xs : List t.denote) (n : ℕ),
      (layEncList enc L (xs.take n)).length ≤ (layEncList enc L xs).length
  | [], _ => by simp [layEncList]
  | _ :: _, 0 => by simp [layEncList]
  | _ :: xs, n + 1 => by
      have ih := layEncList_take_le enc L xs n
      simp only [List.take_succ_cons, layEncList, List.length_cons, List.length_append]
      omega

private theorem range_map_getD_self {α : Type} (xs : List (Option α)) :
    (List.range xs.length).map (fun k => xs.getD k none) = xs := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

private theorem opt_noTbl {S : Sig} {t : Ty S} (h : (Ty.opt t).NoTbl) : t.NoTbl := h
private theorem prod_noTbl_fst {S : Sig} {t u : Ty S} (h : (Ty.prod t u).NoTbl) : t.NoTbl := h.1
private theorem prod_noTbl_snd {S : Sig} {t u : Ty S} (h : (Ty.prod t u).NoTbl) : u.NoTbl := h.2
private theorem list_noTbl {S : Sig} {t : Ty S} (h : (Ty.list t).NoTbl) : t.NoTbl := h

private theorem layEnc_sLayPt_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (opt_noTbl h)) x := by
  simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.prod t u) h) x =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (prod_noTbl_fst h)) x.1 ++
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u (prod_noTbl_snd h)) x.2 := by
  simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_list {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) (xs : List t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.list t) h) xs =
      layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt t (list_noTbl h)) xs := by
  simp [sLayPt, layEnc]

private theorem toCrRaw_clampCr_length_le {ℓ capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw (clampCr capNat a))).length ≤
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length := by
  refine le_trans
    (b := (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (clampCrRaw capNat a)).length) ?_
    (layEnc_clampNat_length_le (capNat := capNat) fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)
      (toCrRaw a))
  cases a with
  | none => exact le_rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let hntSend : (Ty.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))).NoTbl := hntRaw.2.2.1
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl :=
        list_noTbl (prod_noTbl_fst (prod_noTbl_snd (prod_noTbl_snd (prod_noTbl_snd (opt_noTbl hntRaw)))))
      let hntCka : (ckaStT (Pt := Pt)).NoTbl := hntRaw.2.2.2.2.1
      let hntPt : (Ty.opt (PtT (Pt := Pt))).NoTbl := hntRaw.2.2.2.2.2.1
      let vs' := clampNat capNat (.opt fsSendStT) hntSend vs?
      let vrList' := ((List.range (tc + 1)).map vrTbl).map (clampNat capNat (.opt fsRecvStT) hntRecv)
      let γv' := clampNat capNat ckaStT hntCka γv
      let cur' := clampNat capNat (.opt PtT) hntPt cur?
      let tc' := min tc capNat
      have hlen' : (vrList'.take (tc' + 1)).length = tc' + 1 := by simp [vrList', tc']
      have hmap : (List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none) =
          vrList'.take (tc' + 1) := by
        have h0 := range_map_getD_self (vrList'.take (tc' + 1))
        rwa [hlen'] at h0
      have hLHS : toCrRaw (clampCr capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) =
          some (p, (rk, (vs', (vrList'.take (tc' + 1), (γv', (cur', tc')))))) := by
        change some (p, (rk, (vs', ((List.range (tc' + 1)).map
            (fun k => (vrList'.take (tc' + 1)).getD k none), (γv', (cur', tc')))))) = _
        rw [hmap]
      have hRHS : clampCrRaw capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs', (vrList', (γv', (cur', tc')))))) := rfl
      have htake := layEncList_take_le (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
        vrList' (tc' + 1)
      rw [hLHS, hRHS]
      simp only [layEnc_sLayPt_some (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_list (Pt := Pt), List.length_cons, List.length_append]
      omega

private theorem natLeavesLt_toCrRaw {ℓ B : ℕ} {Pt : Type}
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (ha : NatLeavesLt B (.opt fig8StT) a) :
    NatLeavesLt B fig8CrRawT (toCrRaw a) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := ha
      refine ⟨hp, hrk, hvs, ?_, hγ, hcur, htc⟩
      intro y hy
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
      exact hvr k

private theorem clampCr_eq_self {ℓ capNat : ℕ} {Pt : Type}
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
    (hnl : NatLeavesLt (capNat + 1) (.opt fig8StT) a)
    (hcr : ∀ yps, a.map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none) :
    clampCr capNat a = a := by
  unfold clampCr clampCrRaw
  rw [clampNat_eq_self fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a)
    (natLeavesLt_toCrRaw hnl)]
  cases a with
  | none => rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hcr' := hcr _ rfl
      dsimp only [toCrRaw, ofCrRaw, toCrRawSt, ofCrRawSt, Option.map]
      congr 1; congr 1; congr 1; congr 1; congr 1
      funext k
      have htake : (((List.range (tc + 1)).map vrTbl).take (tc + 1)) =
          (List.range (tc + 1)).map vrTbl :=
        List.take_of_length_le (by simp)
      rw [htake]
      by_cases hk : k < tc + 1
      · have hlen : k < ((List.range (tc + 1)).map vrTbl).length := by simp [hk]
        simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some,
          List.getElem_map, List.getElem_range]
      · have hge : ((List.range (tc + 1)).map vrTbl).length ≤ k := by simp; omega
        simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]
        have hkgt : k > tc := by omega
        have hnone : (vrTbl k).map fsRecvStOfV = none := hcr' k hkgt
        cases hvk : vrTbl k with
        | none => rfl
        | some r => rw [hvk] at hnone; cases hnone

private theorem getD_mem_or_none {α : Type} :
    ∀ (xs : List (Option α)) (k : ℕ), xs.getD k none = none ∨ xs.getD k none ∈ xs
  | [], _ => Or.inl rfl
  | _ :: _, 0 => Or.inr (List.Mem.head _)
  | _ :: xs, k + 1 =>
      match getD_mem_or_none xs k with
      | Or.inl h => Or.inl h
      | Or.inr h => Or.inr (List.Mem.tail _ h)

private theorem valFitsW_ofCrRaw {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
    (hr : ValFitsW w (aEnc ℓ Pt) fig8CrRawT r) :
    ValFitsW w (aEnc ℓ Pt) (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, ⟨_, hvr⟩, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k _ => ?_, hγ, hcur, htc⟩
      change ValFitsW w (aEnc ℓ Pt) (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

private theorem natLeavesLt_ofCrRaw {ℓ B : ℕ} {Pt : Type}
    {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
    (hr : NatLeavesLt B fig8CrRawT r) :
    NatLeavesLt B (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k => ?_, hγ, hcur, htc⟩
      change NatLeavesLt B (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

private theorem ofCrRaw_vR_gt_tcur {ℓ : ℕ} {Pt : Type}
    (r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (yps : _) (hy : (ofCrRaw r).map fig8StOfV = some yps) :
    ∀ k > yps.tcur, yps.vR k = none := by
  cases r with
  | none => cases hy
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only [ofCrRaw, Option.map] at hy
      cases hy
      intro k hk
      have htc : (fig8StOfV (ofCrRawSt (p, (rk, (vs?, (vrList, (γv, (cur?, tc)))))))).tcur = tc :=
        rfl
      rw [htc] at hk
      have hge : (vrList.take (tc + 1)).length ≤ k := by
        have := List.length_take_le (tc + 1) vrList
        omega
      change (((vrList.take (tc + 1)).getD k none).map fsRecvStOfV) = none
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none, Option.map]

private theorem crPostExpr_exprExtra {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote) :
    exprExtra (loopBase (emptyOps (atomicSig ℓ Pt))) (crPostExpr cap) (.cons v .nil) = 0 := by
  cases v with
  | none => rfl
  | some s => simp [crPostExpr, exprExtra, Expr.eval, Option.elim, foldrX_zero]

private theorem foldr_step_tbl {α : Type} :
    ∀ (xs : List (Option α)) (m : ℕ), xs.length ≤ m →
      xs.foldr (fun x (acc : ℕ × (ℕ → Option α)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
        (m, fun _ => none) =
      (m - xs.length,
       fun j => if m - xs.length ≤ j ∧ j < m then xs.getD (j - (m - xs.length)) none else none)
  | [], m, _ => by
      apply Prod.ext
      · simp
      · funext j
        dsimp only [List.foldr, List.length_nil]
        split
        · next h => omega
        · rfl
  | x :: xs, m, hle => by
      simp only [List.length_cons] at hle
      have ih := foldr_step_tbl xs m (by omega)
      simp only [List.foldr_cons, ih, List.length_cons]
      apply Prod.ext
      · omega
      · funext j
        dsimp only
        split
        · next hj =>
          split
          · have hsub : j - (m - (xs.length + 1)) = 0 := by omega
            rw [hsub]; rfl
          · next h1 => omega
        · next hj =>
          split
          · next h2 =>
            split
            · have hsub : j - (m - (xs.length + 1)) = (j - (m - xs.length)) + 1 := by omega
              rw [hsub]; rfl
            · next h2' => omega
          · next h2 =>
            split
            · next h2' => omega
            · rfl

private theorem crPostExpr_eval {ℓ cap : ℕ} {Pt : Type}
    (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlen : match v with
      | none => True
      | some (_, (_, (_, (vrList, (_, (_, tc)))))) => (vrList.take (tc + 1)).length ≤ cap) :
    (crPostExpr cap).eval (.cons v .nil) = ofCrRaw v := by
  cases v with
  | none => rfl
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only at hlen
      let L := vrList.take (tc + 1)
      have htake : L.take cap = L := List.take_of_length_le hlen
      have hf := congrArg Prod.snd (foldr_step_tbl L L.length le_rfl)
      simp only [Nat.sub_self, Nat.zero_le, true_and, Nat.sub_zero] at hf
      have hf' : (L.foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
          (L.length, fun _ => none)).2 = fun k => L.getD k none := by
        rw [hf]
        funext k
        by_cases hk : k < L.length
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte]
          have hge : L.length ≤ k := by omega
          simp [List.getD, List.getElem?_eq_none hge]
      have heval :
          (crPostExpr cap).eval
              (.cons (some (p, (rk, (vs?, (vrList, (γv, (cur?, tc))))))) .nil) =
            some (p, (rk, (vs?,
              (((L.take cap).foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
                  (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
                (L.length, fun _ => none)).2,
              (γv, (cur?, tc)))))) := rfl
      rw [heval, htake, hf']
      rfl

private theorem fits_one_of_pos {w : ℕ} (hw : 0 < w) : Fits w 1 := by
  unfold Fits
  have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  omega

private theorem crPostExpr_fitsW {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (hw0 : 0 < w) (hcap : Fits w cap)
    (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (htc : match v with
      | none => True
      | some (_, (_, (_, (_, (_, (_, tc)))))) => Fits w (tc + 1)) :
    exprFitsW w (aEnc ℓ Pt) (crPostExpr cap) (.cons v .nil) := by
  have h1 : Fits w 1 := fits_one_of_pos hw0
  cases v with
  | none => exact ⟨trivial, trivial⟩
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only at htc
      dsimp only [crPostExpr, exprFitsW, Expr.eval, Env.get]
      refine ⟨trivial, trivial, trivial, trivial, ⟨⟨⟨trivial, h1, htc⟩, trivial⟩,
        hcap, trivial, ⟨trivial, trivial⟩, fun _ _ _ =>
          ⟨⟨trivial, h1⟩, trivial, ⟨trivial, h1⟩, trivial⟩⟩,
        trivial, trivial, trivial⟩

private theorem crRaw_tc_and_len_le_cap {ℓ cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    (match clampCrRaw capNat a with
      | none => True
      | some (_, (_, (_, (vrList', (_, (_, tc')))))) =>
          (vrList'.take (tc' + 1)).length ≤ cap ∧ tc' + 1 ≤ cap) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl :=
        list_noTbl (prod_noTbl_fst (prod_noTbl_snd (prod_noTbl_snd (prod_noTbl_snd (opt_noTbl hntRaw)))))
      have hgt := length_lt_layEncList (enc := aEnc ℓ Pt)
        (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
        ((List.range (tc + 1)).map vrTbl)
      simp only [List.length_map, List.length_range] at hgt
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLayPt_some (Pt := Pt),
        layEnc_sLayPt_prod (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_prod (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_list (Pt := Pt)] at hlen
      dsimp only at hlen
      simp only [List.length_cons, List.length_append] at hlen
      have hlenL : (layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
          ((List.range (tc + 1)).map vrTbl)).length ≤ cap := by omega
      have htc : (tc : ℕ) + 1 ≤ cap := le_trans (Nat.le_of_lt hgt) hlenL
      have htcLe : min (tc : ℕ) capNat + 1 ≤ cap :=
        le_trans (Nat.add_le_add_right (Nat.min_le_left (tc : ℕ) capNat) 1) htc
      change ((((List.range (tc + 1)).map vrTbl).map
          (clampNat capNat (.opt fsRecvStT) hntRecv)).take (min (tc : ℕ) capNat + 1)).length ≤ cap ∧
        min (tc : ℕ) capNat + 1 ≤ cap
      exact ⟨le_trans (List.length_take_le _ _) htcLe, htcLe⟩

private theorem crRaw_valFitsW_of_len {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hcap : Fits w cap) (hcapNat : Fits w capNat)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    ValFitsW w (aEnc ℓ Pt) fig8CrRawT (clampCrRaw capNat a) :=
  valFitsW_clampNat hcapNat fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a)
    (Computational.Proofs.WordRAM.Compile.Phase.fits_mono hlen hcap)

private theorem crPost_fitsW_of_len {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hcap : Fits w cap)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (crPostExpr cap) (.cons (clampCrRaw capNat a) .nil) := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  refine crPostExpr_fitsW hw0 hcap (clampCrRaw capNat a) ?_
  cases hraw : clampCrRaw capNat a with
  | none => exact trivial
  | some s =>
      rcases s with ⟨_, _, _, _, _, _, _⟩
      rw [hraw] at hbnd
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono hbnd.2 hcap

private theorem crPost_eval_of_len {ℓ cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    (crPostExpr cap).eval (.cons (clampCrRaw capNat a) .nil) = clampCr capNat a := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  refine crPostExpr_eval (clampCrRaw capNat a) ?_
  cases hraw : clampCrRaw capNat a with
  | none => exact trivial
  | some s =>
      rcases s with ⟨_, _, _, _, _, _, _⟩
      rw [hraw] at hbnd
      exact hbnd.1

/-- Local `QueryCode (fig8SmIface ℓ Pt)` `rfl`-equal to `SessOpAnsCap`'s `bPost w` (`35`) challenger QC. -/
@[expose] def f8ChalQC35_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIface ℓ Pt) :=
  let base := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let xq : (g₀ : SMTag) → ((fig8SmIface ℓ Pt).dom g₀).denote → ℕ
    | .tr => fun x =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .tr (by decide))
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .tr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .tr
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .tr) hnt) w (capTag .tr) + 12
    | .ch => fun x =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ch (by decide))
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .ch x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .ch
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .ch) hnt) w (capTag .ch) + 12
    | .dl => fun x =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .dl (by decide))
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .dl x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .dl
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .dl) hnt) w (capTag .dl) + 12
    | .ij => fun x =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ij (by decide))
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .ij x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .ij
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .ij) hnt) w (capTag .ij) + 12
    | .cr => base.XQ .cr
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

/-- Local `QueryCode (fig8SmIfaceDF ℓ Pt)` `rfl`-equal to `SessOpAnsCap`'s `bPost w` (`35`) challenger QC. -/
@[expose] def dfChalQC35_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let base := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let xq : (g₀ : SMTagDF) → ((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ
    | .tr => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .tr (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .tr x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .tr
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .tr) hnt) w (capTag .tr) + 12
    | .ch => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ch (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .ch x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .ch
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .ch) hnt) w (capTag .ch) + 12
    | .dl => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .dl (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .dl x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .dl
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .dl) hnt) w (capTag .dl) + 12
    | .ij => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ij (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .ij x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .ij
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .ij) hnt) w (capTag .ij) + 12
    | .df => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .df
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .df (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .df x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .df
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .df) hnt) w (capTag .df) + 12
    | .cr => base.XQ .cr
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

/-- **Closed per-tag `PrimOKCHT` for `f8ChalQC35_opCap` across all 5 `SMTag`s (`s3` & `s4`).** -/
theorem f8ChalQC35_opCap_primOKCHT {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)
    (g₀ : SMTag) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let qc := f8ChalQC35_opCap (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimOKCHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat)
      (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro f J_re BR qc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  cases g₀ with
  | tr =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .tr) hcapNat hPt hL fig8G_sigma_split
          (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .tr)) P
          (fig8Cod_adm_ne_cr .tr (by decide)) (fun _ _ => Iff.rfl) (hPAchal .tr)
          (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr)
          (fig8SmChalSer_t w regQ_ge13 [true] .tr)
          (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .tr)
          (fig8SmAns_layEnc_ne_cr_s3 .tr (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | ch =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .ch) hcapNat hPt hL fig8G_sigma_split
          (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .ch)) P
          (fig8Cod_adm_ne_cr .ch (by decide)) (fun _ _ => Iff.rfl) (hPAchal .ch)
          (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch)
          (fig8SmChalSer_t w regQ_ge13 [true] .ch)
          (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ch)
          (fig8SmAns_layEnc_ne_cr_s3 .ch (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | dl =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .dl) hcapNat hPt hL fig8G_sigma_split
          (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .dl)) P
          (fig8Cod_adm_ne_cr .dl (by decide)) (fun _ _ => Iff.rfl) (hPAchal .dl)
          (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl)
          (fig8SmChalSer_t w regQ_ge13 [true] .dl)
          (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .dl)
          (fig8SmAns_layEnc_ne_cr_s3 .dl (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | ij =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .ij) hcapNat hPt hL fig8G_sigma_split
          (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .ij)) P
          (fig8Cod_adm_ne_cr .ij (by decide)) (fun _ _ => Iff.rfl) (hPAchal .ij)
          (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij)
          (fig8SmChalSer_t w regQ_ge13 [true] .ij)
          (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ij)
          (fig8SmAns_layEnc_ne_cr_s3 .ij (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | cr =>
      let B0 := sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8SmWireBij ℓ Pt)
      let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
      let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
      let cap := capTag .cr
      let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
      have hcapCr := hcapTag .cr
      have hPACr := hPAchal .cr
      have hlay : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
          primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
              (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a) =
            layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a) :=
        fun _ a => fig8St_layEnc_toCrRaw a
      have hdec : ∀ x : (J_re.dom (.inr (.inr .cr))).denote,
          BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
            (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ :
              Σ g' : J_re.Tag, (J_re.dom g').denote)) =
          some (⟨(.inr (.inr .cr) : J_re.Tag), x⟩, []) :=
        fun x => by simpa using lawful_wireBij_domCodec BR hL ⟨(.inr (.inr .cr) : J_re.Tag), x⟩ []
      have hlenEq : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
          sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) cap (.inr (.inr .cr)) x a ↔
            (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a)).length ≤ cap := by
        intro x a
        change (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
            (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a)).length ≤ cap ↔ _
        rw [hlay x a]
      refine PrimOKCHT.mono_time ?_ (fun _ => Nat.le_add_left _ _)
      exact queryPrimOKN_post_bPost_HT
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
        (A := fig8ChalAnsA_opCap w capOp capTag capNat)
        (A₀ := sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) cap)
        (rawT := fig8CrRawT)
        (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
        (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
        (In := fun bs v => ∃ y,
          bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧
          Fits w bs.length ∧
          v = clampNat capNat fig8CrRawT hntRaw y)
        hw0 (.inr (.inr .cr))
        (fun _ a => clampCrRaw capNat a)
        (fun _ a => clampCr capNat a)
        ePost
        (crPostExpr_exprExtra cap)
        (fun x a ha0 => crRaw_valFitsW_of_len hcapCr hcapNat ((hlenEq x a).mp ha0))
        (fun x a ha0 => crPost_fitsW_of_len hw0 hcapCr ((hlenEq x a).mp ha0))
        (fun x a ha0 => crPost_eval_of_len ((hlenEq x a).mp ha0))
        (fun _ a ⟨ha0, _, hnl, hcr⟩ => ⟨ha0, clampCr_eq_self a hnl hcr⟩)
        (fun x a ha0 => by
          have ha0' := (hlenEq x a).mp ha0
          exact ⟨(hlenEq x (clampCr capNat a)).mpr (le_trans (toCrRaw_clampCr_length_le a) ha0'),
            valFitsW_ofCrRaw (crRaw_valFitsW_of_len hcapCr hcapNat ha0'),
            natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw (toCrRaw a)),
            ofCrRaw_vR_gt_tcur (clampCrRaw capNat a)⟩)
        (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
        (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw)
        serKeepN_regFp_regQ rfl
        (fun p o hb hblk =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (fig8SmChalSer_t w regQ_ge13 [true] .cr) M p o hb regX hblk)
        (fun n ws x ⟨hws, hn⟩ => by
          change ws = packBits w (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
              (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)) ∧
            n = (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
              (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length
          rw [← fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr x]
          exact ⟨hws, hn⟩)
        hdec
        (fun p o hblk =>
          ⟨pqLenGuardBlk_sessWireAnsA_ok (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
             (decT := decT) (lam := lam) hw0 hcapCr fig8G_sigma_split (fig8SmWireBij ℓ Pt) M p o hblk,
           lenGuardTagOK_HT (I := J_re) P
             (fun g' x' y' => (primAddAnsBits (B0.toQ g' x') (B0.ansFwd g' x' y')).length)
             (fun _ _ _ => Iff.rfl)
             (fun g' x' y' => by
               have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam) fig8G_sigma_split
                 (fig8SmWireBij ℓ Pt) g' x' y'
               change (BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩).length =
                 (BR.domCodec.encode ⟨g', x'⟩).length + _
               rw [show BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ = B0.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ from rfl,
                 show BR.domCodec.encode ⟨g', x'⟩ = B0.domCodec.encode ⟨g', x'⟩ from rfl,
                 hsp, List.length_append])
             hcapCr hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
             ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hPACr⟩)
        (fun p o hb hblk =>
          sLayPt_desFOKNT_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm M p o hb hblk)
        (fun x a ha0 => by
          have ha0' := (hlenEq x a).mp ha0
          exact ⟨primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
              (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a),
            ⟨toCrRaw a, hlay x a, by rw [hlay x a]; exact fits_mono hcapCr ha0', rfl⟩,
            sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) fig8G_sigma_split
              (fig8SmWireBij ℓ Pt) (.inr (.inr .cr)) x a⟩)
        (fun x a ha0 => by
          have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) fig8G_sigma_split
            (fig8SmWireBij ℓ Pt) (.inr (.inr .cr)) x a
          change (B0.pairCodec.encode ⟨⟨.inr (.inr .cr), x⟩, a⟩).length ≤
            (BitCodec.encode (B0.toQ (.inr (.inr .cr)) x)).length + cap
          rw [hsp, List.length_append]
          exact Nat.add_le_add_left ha0 _)
        (fun _ _ _ => le_rfl)
        (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)

private theorem queryCode_ext_local {S : Sig} {ι : Type} {G : OracleSpec ι} {I : Iface S G}
    {q₁ q₂ : QueryCode I}
    (h1 : ∀ g, q₁.gQ g = q₂.gQ g) (h2 : ∀ g, q₁.lQ g = q₂.lQ g)
    (h3 : ∀ g, q₁.rQ g = q₂.rQ g) (h4 : ∀ g, q₁.XQ g = q₂.XQ g) : q₁ = q₂ := by
  cases q₁; cases q₂; dsimp only at h1 h2 h3 h4
  congr <;> funext g <;> [exact h1 g; exact h2 g; exact h3 g; exact h4 g]

private theorem f8SessQueryCode_opCap_eq_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : SMTag → ℕ) (capNat : ℕ) :
    f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capOp capTag capNat =
      mkSessQueryCodeOfChal_opCap (fig8SmWireBij ℓ Pt) w hw0 capOp
        (f8ChalQC35_opCap w hw0 capTag capNat) := by
  unfold f8SessQueryCode_opCap
  refine congrArg (mkSessQueryCodeOfChal_opCap (fig8SmWireBij ℓ Pt) w hw0 capOp) ?_
  exact queryCode_ext_local (fun g₀ => by cases g₀ <;> rfl) (fun g₀ => by cases g₀ <;> rfl)
    (fun g₀ => by cases g₀ <;> rfl) (fun g₀ => by cases g₀ <;> rfl)

/-- **Closed `QueryCodeOKOnHT` for `f8SessQueryCode_opCap` (`s3`).** -/
theorem f8SessQueryCode_opCap_okOnHT {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fig8SmIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (fig8SmWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      (reSampQC f (f8SessQueryCode_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  rw [f8SessQueryCode_opCap_eq_local w hw0 capOp capTag capNat]
  exact mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt hL fig8G_sigma_split
    (fig8SmWireBij ℓ Pt) P (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _)
    hPAprim (f8ChalQC35_opCap w hw0 capTag capNat) M
    (f8ChalQC35_opCap_primOKCHT (capOp := capOp) hw0 hcapTag hcapNat hLawfulPt hPt M P hPAchal)

/-- **Closed per-tag `PrimOKCHT` for `dfChalQC35_opCap` across all 6 `SMTagDF`s (`s4`).** -/
theorem dfChalQC35_opCap_primOKCHT {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)
    (g₀ : SMTagDF) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let qc := dfChalQC35_opCap (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimOKCHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat)
      (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro f J_re BR qc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  cases g₀ with
  | tr =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .tr) hcapNat hPt hL fig8DFG_sigma_split
          (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .tr)) P
          (fig8DFCod_adm_ne_cr .tr (by decide)) (fun _ _ => Iff.rfl) (hPAchal .tr)
          (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr)
          (fig8SmDFChalSer_t w regQ_ge13 [true] .tr)
          (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .tr)
          (fig8SmDFAns_layEnc_ne_cr_s4 .tr (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | ch =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .ch) hcapNat hPt hL fig8DFG_sigma_split
          (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .ch)) P
          (fig8DFCod_adm_ne_cr .ch (by decide)) (fun _ _ => Iff.rfl) (hPAchal .ch)
          (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch)
          (fig8SmDFChalSer_t w regQ_ge13 [true] .ch)
          (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ch)
          (fig8SmDFAns_layEnc_ne_cr_s4 .ch (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | dl =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .dl) hcapNat hPt hL fig8DFG_sigma_split
          (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .dl)) P
          (fig8DFCod_adm_ne_cr .dl (by decide)) (fun _ _ => Iff.rfl) (hPAchal .dl)
          (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl)
          (fig8SmDFChalSer_t w regQ_ge13 [true] .dl)
          (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .dl)
          (fig8SmDFAns_layEnc_ne_cr_s4 .dl (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | ij =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .ij) hcapNat hPt hL fig8DFG_sigma_split
          (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .ij)) P
          (fig8DFCod_adm_ne_cr .ij (by decide)) (fun _ _ => Iff.rfl) (hPAchal .ij)
          (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij)
          (fig8SmDFChalSer_t w regQ_ge13 [true] .ij)
          (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ij)
          (fig8SmDFAns_layEnc_ne_cr_s4 .ij (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | df =>
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_capNat65_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag .df) hcapNat hPt hL fig8DFG_sigma_split
          (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr .df)) P
          (fig8DFCod_adm_ne_cr .df (by decide)) (fun _ _ => Iff.rfl) (hPAchal .df)
          (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .df)
          (fig8SmDFChalSer_t w regQ_ge13 [true] .df)
          (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .df)
          (fig8SmDFAns_layEnc_ne_cr_s4 .df (by decide)))
        (fun _ => Nat.le_add_left _ _)
  | cr =>
      let B0 := sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8SmDFWireBij ℓ Pt)
      let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
      let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
      let cap := capTag .cr
      let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
      have hcapCr := hcapTag .cr
      have hPACr := hPAchal .cr
      have hlay : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
          primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
              (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a) =
            layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a) :=
        fun _ a => fig8St_layEnc_toCrRaw a
      have hdec : ∀ x : (J_re.dom (.inr (.inr .cr))).denote,
          BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
            (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ :
              Σ g' : J_re.Tag, (J_re.dom g').denote)) =
          some (⟨(.inr (.inr .cr) : J_re.Tag), x⟩, []) :=
        fun x => by simpa using lawful_wireBij_domCodec BR hL ⟨(.inr (.inr .cr) : J_re.Tag), x⟩ []
      have hlenEq : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
          sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) cap (.inr (.inr .cr)) x a ↔
            (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a)).length ≤ cap := by
        intro x a
        change (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
            (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a)).length ≤ cap ↔ _
        rw [hlay x a]
      refine PrimOKCHT.mono_time ?_ (fun _ => Nat.le_add_left _ _)
      exact queryPrimOKN_post_bPost_HT
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
        (A := dfChalAnsA_opCap w capOp capTag capNat)
        (A₀ := sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) cap)
        (rawT := fig8CrRawT)
        (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
        (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
        (In := fun bs v => ∃ y,
          bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧
          Fits w bs.length ∧
          v = clampNat capNat fig8CrRawT hntRaw y)
        hw0 (.inr (.inr .cr))
        (fun _ a => clampCrRaw capNat a)
        (fun _ a => clampCr capNat a)
        ePost
        (crPostExpr_exprExtra cap)
        (fun x a ha0 => crRaw_valFitsW_of_len hcapCr hcapNat ((hlenEq x a).mp ha0))
        (fun x a ha0 => crPost_fitsW_of_len hw0 hcapCr ((hlenEq x a).mp ha0))
        (fun x a ha0 => crPost_eval_of_len ((hlenEq x a).mp ha0))
        (fun _ a ⟨ha0, _, hnl, hcr⟩ => ⟨ha0, clampCr_eq_self a hnl hcr⟩)
        (fun x a ha0 => by
          have ha0' := (hlenEq x a).mp ha0
          exact ⟨(hlenEq x (clampCr capNat a)).mpr (le_trans (toCrRaw_clampCr_length_le a) ha0'),
            valFitsW_ofCrRaw (crRaw_valFitsW_of_len hcapCr hcapNat ha0'),
            natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw (toCrRaw a)),
            ofCrRaw_vR_gt_tcur (clampCrRaw capNat a)⟩)
        (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
        (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw)
        serKeepN_regFp_regQ rfl
        (fun p o hb hblk =>
          nwSer_serFOKT hw0 regQ_ge13 S0 (fig8SmDFChalSer_t w regQ_ge13 [true] .cr) M p o hb regX hblk)
        (fun n ws x ⟨hws, hn⟩ => by
          change ws = packBits w (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
              (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)) ∧
            n = (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
              (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length
          rw [← fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr x]
          exact ⟨hws, hn⟩)
        hdec
        (fun p o hblk =>
          ⟨pqLenGuardBlk_sessWireAnsA_ok (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
             (decT := decT) (lam := lam) hw0 hcapCr fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) M p o
             hblk,
           lenGuardTagOK_HT (I := J_re) P
             (fun g' x' y' => (primAddAnsBits (B0.toQ g' x') (B0.ansFwd g' x' y')).length)
             (fun _ _ _ => Iff.rfl)
             (fun g' x' y' => by
               have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam) fig8DFG_sigma_split
                 (fig8SmDFWireBij ℓ Pt) g' x' y'
               change (BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩).length =
                 (BR.domCodec.encode ⟨g', x'⟩).length + _
               rw [show BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ = B0.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ from rfl,
                 show BR.domCodec.encode ⟨g', x'⟩ = B0.domCodec.encode ⟨g', x'⟩ from rfl,
                 hsp, List.length_append])
             hcapCr hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
             ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hPACr⟩)
        (fun p o hb hblk =>
          sLayPt_desFOKNT_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm M p o hb hblk)
        (fun x a ha0 => by
          have ha0' := (hlenEq x a).mp ha0
          exact ⟨primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
              (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a),
            ⟨toCrRaw a, hlay x a, by rw [hlay x a]; exact fits_mono hcapCr ha0', rfl⟩,
            sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) fig8DFG_sigma_split
              (fig8SmDFWireBij ℓ Pt) (.inr (.inr .cr)) x a⟩)
        (fun x a ha0 => by
          have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) fig8DFG_sigma_split
            (fig8SmDFWireBij ℓ Pt) (.inr (.inr .cr)) x a
          change (B0.pairCodec.encode ⟨⟨.inr (.inr .cr), x⟩, a⟩).length ≤
            (BitCodec.encode (B0.toQ (.inr (.inr .cr)) x)).length + cap
          rw [hsp, List.length_append]
          exact Nat.add_le_add_left ha0 _)
        (fun _ _ _ => le_rfl)
        (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)

/-- **Closed `QueryCodeOKOnHT` for `dfSessQueryCode_opCap` (`s4`, `sessFlatTag`).** -/
theorem dfSessQueryCode_opCap_okOnHT {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (fig8SmDFWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = true)
      (reSampQC f (dfSessQueryCode_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt hL fig8DFG_sigma_split
    (fig8SmDFWireBij ℓ Pt) P (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _)
    hPAprim (dfChalQC35_opCap w hw0 capTag capNat) M
    (dfChalQC35_opCap_primOKCHT hw0 hcapTag hcapNat hLawfulPt hPt M P hPAchal)

private theorem f8SessQueryCodeAll_opCap_eq_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : SMTag → ℕ) (capNat : ℕ) :
    f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capOp capTag capNat =
      mkSessQueryCodeAll_opCap (fig8SmWireBij ℓ Pt) w hw0 capOp
        (f8ChalQC35_opCap w hw0 capTag capNat) := by
  unfold f8SessQueryCodeAll_opCap
  refine congrArg (mkSessQueryCodeAll_opCap (fig8SmWireBij ℓ Pt) w hw0 capOp) ?_
  exact queryCode_ext_local (fun g₀ => by cases g₀ <;> rfl) (fun g₀ => by cases g₀ <;> rfl)
    (fun g₀ => by cases g₀ <;> rfl) (fun g₀ => by cases g₀ <;> rfl)

/-- **Closed all-tag `QueryCodeOKOnHT` (`fun _ => True`) for `f8SessQueryCodeAll_opCap` (`s4`
`simFig8`).** -/
theorem f8SessQueryCodeAll_opCap_okHT {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fig8SmIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (fig8SmWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
      (reSampQC f (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  rw [f8SessQueryCodeAll_opCap_eq_local w hw0 capOp capTag capNat]
  exact mkSessQueryCodeAll_opCap_okOnHT hw0 hcapOp hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
    (fig8ChalAnsA_opCap w capOp capTag capNat) P
    (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _)
    hPAprim (f8ChalQC35_opCap w hw0 capTag capNat) M
    (f8ChalQC35_opCap_primOKCHT (capOp := capOp) hw0 hcapTag hcapNat hLawfulPt hPt M P hPAchal)

/-- **Closed all-tag `QueryCodeOKOnHT` (`fun _ => True`) for `dfSessQueryCodeAll_opCap` (`s4`
`simDeliverForge`).** -/
theorem dfSessQueryCodeAll_opCap_okHT {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (fig8SmDFWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
      (reSampQC f (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeAll_opCap_okOnHT hw0 hcapOp hPt hL fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt)
    (dfChalAnsA_opCap w capOp capTag capNat) P
    (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _)
    hPAprim (dfChalQC35_opCap w hw0 capTag capNat) M
    (dfChalQC35_opCap_primOKCHT hw0 hcapTag hcapNat hLawfulPt hPt M P hPAchal)

/-- Universal `sessBaseExtCodeC` → `ExtOKCHaltOn` wrapper (`B = 35`) valid for **every**
`E : ExtCode` (instantiating immediately to both `sessPureExtCode` and `sessSpqrExtCode`!). -/
theorem sessBaseExtCodeC_extOKCHaltOn_of_qc {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (U : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag → Prop)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (P : ∀ q : (wireSpec (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hQC : let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec
      letI := BR.pairCodec
      QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) P
        w M (aEnc ℓ Pt) A 35 U (reSampQC f qc)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P U w M (aEnc ℓ Pt) A 35 E (reSampEC f (sessBaseExtCodeC w hw0 qc)) := by
  intro f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  rw [Computational.Proofs.WordRAM.Session.Fig8ExtCode.reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact asmExtOKCHaltOn P U _ _ _ (by decide)
    (sessAtomicSampCodeR_ok35HT (hw0 := hw0) hw64 M P A rfl)
    hQC
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `ckaSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem ckaSessExtCodeC_extOKCHaltOn_closed {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := ckaTargetIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (ckaWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (ckaWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) g = true)
      w M (aEnc ℓ Pt) (ckaChalAnsA_opCap capOp capChal) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (ckaSessQueryCode_opCap w hw0 capOp capChal))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (ckaWireBij ℓ Pt) M E _ _ _ P
    (ckaSessQueryCode_opCap_okOnHT _ hcapOp hcapChal hLawfulPt hPt M P hPAprim hPAchal)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `prngSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem prngSessExtCodeC_extOKCHaltOn_closed {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := prngTargetIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (prngWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (prngWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) g = true)
      w M (aEnc ℓ Pt) (prngChalAnsA_opCap capOp capChal) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (prngSessQueryCode_opCap w hw0 capOp capChal))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (prngWireBij ℓ Pt) M E _ _ _ P
    (prngSessQueryCode_opCap_okOnHT _ hcapOp hcapChal hLawfulPt hPt M P hPAprim hPAchal)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `fsSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem fsSessExtCodeC_extOKCHaltOn_closed {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      w M (aEnc ℓ Pt) (fsChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fsaeadHeaderWireBij ℓ Pt) M E _ _ _ P
    (fsSessQueryCode_opCap_okOnHT _ hcapOp hcapTag hcapNat hLawfulPt hPt M P hPAprim hPAchal)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `f8SessQueryCode_opCap` (`s3`).** -/
theorem f8SessExtCodeC_extOKCHaltOn_closed {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fig8SmIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (fig8SmWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (f8SessQueryCode_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmWireBij ℓ Pt) M E _ _ _ P
    (f8SessQueryCode_opCap_okOnHT _ hcapOp hcapTag hcapNat hLawfulPt hPt M P hPAprim hPAchal)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `dfSessQueryCode_opCap` (`s4`).** -/
theorem dfSessExtCodeC_extOKCHaltOn_closed {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (fig8SmDFWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = true)
      w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCode_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmDFWireBij ℓ Pt) M E _ _ _ P
    (dfSessQueryCode_opCap_okOnHT _ hcapOp hcapTag hcapNat hLawfulPt hPt M P hPAprim hPAchal)

/-- **Closed all-tag `ExtOKCHaltOn` (`fun _ => True`, `B = 35`) for `f8SessQueryCodeAll_opCap`
(`s4` `simFig8`).** -/
theorem f8SessAllExtCodeC_extOKCHaltOn_closed {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fig8SmIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (fig8SmWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0
        (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmWireBij ℓ Pt) M E _ _ _ P
    (f8SessQueryCodeAll_opCap_okHT _ hcapOp hcapTag hcapNat hLawfulPt hPt M P hPAprim hPAchal)

/-- **Closed all-tag `ExtOKCHaltOn` (`fun _ => True`, `B = 35`) for `dfSessQueryCodeAll_opCap`
(`s4` `simDeliverForge`).** -/
theorem dfSessAllExtCodeC_extOKCHaltOn_closed {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA (fig8SmDFWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0
        (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmDFWireBij ℓ Pt) M E _ _ _ P
    (dfSessQueryCodeAll_opCap_okHT _ hcapOp hcapTag hcapNat hLawfulPt hPt M P hPAprim hPAchal)

end Fig8AndOuterDFQueryCodes

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
