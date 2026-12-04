/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import

/-!
# `RedGenOK1` for the canonical `KeyInd` sig / gdh reductions at `keyIndNativeSigDdhAns`

Untrusted, proofs only (`Computational/Proofs/`). `PqCanonSimHoles.canonKiSigDdh_pqEMFG_redGenOK1`
gives `RedGenOK1` at the answer predicate `pqAuthSigDdhAnsBridge.nativeAnsA (4 * m)`. The
`CompiledSim1` fields of `KeyIndCompileSimHolesPqMF` use `keyIndNativeSigDdhAns (4 * m)` instead.
That predicate agrees with `nativeAnsA (4 * m)` everywhere except the root tags
`.inl (.inr _)`, where it is `True`.

The reductions `canonAuthSigDdhR W (pqSigDdhToAuthR R)` never query a root tag, so the query
compiler is only entered at the tags in `KiSigDdhTag W` (canonical and non-root). There the
tag-local guard `nativeAnsA (auSigDdhCapG m g)` agrees with `keyIndNativeSigDdhAns (4 * m)`.

* `primOKCOnG_of_iff`: the per-tag `PrimOKCOn` of `pqQuerySer_primOKCOnG`, stated for any global
  answer predicate `A` that agrees with `nativeAnsA (capG g)` at tag `g`.
* `pqSigDdhToAuthC_queriesIn_nonRoot`, `mapQueryComp_queriesIn_of`,
  `canonAuthSigDdhC_pqSigDdhToAuthC_queriesIn`: the static tag facts.
* `canonKiSigDdh_pqEMFG_redGenOK1_keyIndAns`: the closed `RedGenOK1 35`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits
  wordsFor packBits writeWords)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction
  pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH)
open Computational.Proofs.WordRAM.RamLib.Run (runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryOK queryIn)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp FrameDiscipline
  wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT fits_mono)
open Computational.Proofs.WordRAM.Compile.Prims (execs straight_spec loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKGAt AGuardOK)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.ExprCompile (blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtRC compReq_le_compSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compSize_le_two_dslCompSize)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW QueryL QueryR asmExtCodeC
  asmExtWC asmExtLC asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_ok
  concreteCompMapCfmCode_W concreteCompMapCfmCode_L concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ qSeg1 qSeg1_exec qSeg1_safe qSeg1_length
  TailPre TailPost envHead envHead_cons qEnc aEnc guardRun_queryThen mem_gsupp_query framePre_head
  wordsAt_writeWords writeWords_below unpackWords_writeWords_take runIn_none_of_block
  queryCfg_regs_ne queryCfg_regs_outLen)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN qSeg3N codeQueryN codeQueryN_length
  queryTailN)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35'
  atomicSampCodeR_W atomicSampCodeR_R)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR atomicSampCodeR_L64)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB pqAuthEMF pqAuthEMF_extR
  pqAuthEMF_extOKOn_opB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (gen_of_asmOpsOn)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.SerI (serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (dslCompSize_le_size)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrimOKCOn QueryCodeOKArgOn CanonWidths
  CanonAuthSigDdhTag decode_encode_of_retract ansBridgeReSamp querySerReSamp pqAuthSigDdhWireSecW
  pqAuthSigDdhW_ofQ_toQ canonAuthSigDdhR canonAuthSigDdhR_queriesIn tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuSigR canonAuGdhR
  redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1s2H_pqAuthMFOpB a1g2H_pqAuthMFOpB
  redOpsB_canonAuthSigDdhR_pqAuthMFOpB)
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMInstr RAMMacros
  RAMProgram RAMWidthOK RAMWordWindow TwoStageRAMTransducer capQ natFieldBits ramProgramBits
  ramTime wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty bits pqAtomicOps pqAtomicSig pqPrimIface pqSigAndDdhIface
  reductionSizeBudget)
open _root_.SignalPqxdh (AeadIndCpa AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  GapDhWithSign GapSigEufCma KemShCr KeyIndAdversary PrimBaseSpec PrimQuery Primitives PrfChainKey
  PrfHmac PrfMsgKeys QueryBudget Setup SetupFits32 authMaxAdLen authMaxMsgLen authMaxWireLen
  gdhPrimQueryBudget gdhQueryBudget isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery
  primBaseImpl primQueryBudget sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (Auth1KeyReductionFamily KeyIndReductionFamily
  authPrimIfacePrimQueryWeight samplerZeroQueryWeight stepCostBudget stepCostLead)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire cpaWire gdhWire intWire keyIndGame
  mkWire pqxdhRAMTime pqxdhRAMTimeSplit ramWireMin shcrWire sigWire)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims shcrKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl_add absorb_primBaseImpl_liftTarget_add primBaseImpl_inr primElimL primVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
  (shcrKeyInd1KeyKindAtomicProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (prfCk1KeyKindProgH_size_le prfHmac1KeyKindProgH_size_le prfMsgKeys1KeyKindProgH_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
  (shcrAuth1KeyKindProgH_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
  (aeadCpa1KeyKindProgH_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs regFp regHp wireBridge)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW fmax wideBits
  wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW SmallP genW_let sp_copyFin)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compOpW compileExpr_genW_op exprOpW
  genW_mono_L)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode
  concreteCompMapCfmCode_ok concreteExtCodeC concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extR)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (pqEMF_extWOp_1954)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (ckH_finish_nb ckH_handle_nb ckH_init_nb
  hmH_finish_nb hmH_handle_nb hmH_init_nb mkH_finish_nb mkH_handle_nb mkH_init_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2 (cpaH_chDone_nb cpaH_finish_nb
  cpaH_handlePost_nb cpaH_handlePre_nb cpaH_init_nb cpaH_resume_nb shcrAH_chDone_nb shcrAH_finish_nb
  shcrAH_handlePost_nb shcrAH_handlePre_nb shcrAH_init_nb shcrAH_resume_nb)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extOKOn_opB pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqSampR (atomicSampCodeR_L64 pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  size_reSampR size_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif liftImpl run_liftImpl)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_W
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats NatPhaseOK canonKiGdh_phase_bounds
  canonKiPrim_bounds canonKiShcrHNatRC2 canonKiShcrH_phase_bounds canonKiSigDdh_bounds
  canonKiSig_phase_bounds compKSB compKS_bounds_of_ksb compLen_pqECNatReSamp_le
  compLitW_le_two_size_nodes compLitW_reSampC compNodes_reSampC compOpW_reSampC compQueries_reSampC
  compReq_pqECNatReSamp_le_nodes compSamps_reSampC compileRed2B_pqECNat_descBits_le
  gdhH_finish_ksb gdhH_handle_ksb gdhH_init_ksb genW_pqNatQuery_shift pqOpW1954 pqTightCompLen
  pqTightCompLen_reSampC shcrKH_chDone_ksb shcrKH_finish_ksb shcrKH_handlePost_ksb
  shcrKH_handlePre_ksb shcrKH_resume_ksb shcrK_init_ksb sigH_finish_ksb sigH_handle_ksb
  sigH_init_ksb wordCap_bounds_of_w64)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (PhaseCodeSmall22 RedCode2ShiftOK
  RedCode2Small22 RedCodeShiftOK RedCodeSmall22 authPhaseB ckH_finish_pb ckH_handle_pb ckH_init_pb
  ckH_phases_le cpaH_chDone_pb cpaH_finish_pb cpaH_handlePost_pb cpaH_handlePre_pb cpaH_init_pb
  cpaH_phases_le cpaH_resume_pb hmH_finish_pb hmH_handle_pb hmH_init_pb hmH_phases_le
  mkH_finish_pb mkH_handle_pb mkH_init_pb mkH_phases_le of_authPhaseB pqAuthTightCompLen
  pqAuthTightCompLen_reSampC pqAuthTightRed1Len pqAuthTightRed2Len canonAuthPrimC_stats
  canonPrfHmacC_stats canonPrfMkC_stats res1_descBits_le_pqAuthECNat_tight
  res2_descBits_le_pqAuthECNat_tight shcrAH_chDone_pb shcrAH_finish_pb shcrAH_handlePost_pb
  shcrAH_handlePre_pb shcrAH_init_pb shcrAH_phases_le shcrAH_resume_pb two_pow_22_le_of_wordCap)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (a1g2H_nat_descBits_le_tight_qc
  a1s2H_nat_descBits_le_tight_qc auth_cpa_prePC_small22 auth_handlePC_small22 auth_shcr_prePC_small22
  natCdPC_small22 natFin2PC_small22 natFinishPC_small22 natInitPC_small22 natResPC_small22
  wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layMaxK layPhaseDesLen)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfHmacQuerySer pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay boolSer
  fin2PairLay keyIndQLay keyIndQLay_layMaxK keyIndQLay_noList keyIndQLay_phaseDesLen_le keyIndRSer
  keyIndRSer_pre_len_le keyIndRSer_root_len_le optPbLay pbPairLay pbPairSer pbPqLay pbSer
  pbTripleSer preSumSer sp_keyIndRSer unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen boolSer_len
  fin2Pair_optPb_phaseDesLen fin2Pair_pbPair_phaseDesLen layW_authQ layW_bool layW_fin2Pair
  layW_keyIndQ layW_optPb layW_pb layW_pbPair layW_unit natCdPC natCdPC_size_wide natFin2PC
  natFin2PC_size_wide natFinishPC natFinishPC_size_wide natHandlePC natHandlePC_size_wide natInitPC
  natInitPC_size_wide natPrePC natPrePC_size_wide natRC natRC2 natResPC natResPC_size_wide
  optPbLay_phaseDesLen pbPairLay_phaseDesLen pbPairSer_root_len pbPqLay_phaseDesLen pbSer_len
  pbTripleSer_root_len sp_boolSer sp_pbPairSer sp_pbSer sp_pbTripleSer sp_unitSer
  unitLay_phaseDesLen unitSer_len)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort capDefault)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimFree PrimOnly)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_primL
  implS_prim_liftTarget_add runEqD2_reSampR2 runEqD_capQ_primElim)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 gdhReal shcrYOK
  sigReal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps genW_codePrim_shift
  natFieldBits_le_386_of_lt_w192 natFieldBits_le_of_lt_two_pow natFieldBits_two_pow_20_le
  natFieldBits_two_pow_22_le ramProgramBits_le_44_wide redQueries1 redQueries2 redSamps1 redSamps2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2 pqSigDdhToAuthC
  pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds KeyIndAdvLink KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvLinkSpqr KeyIndAdvLinkSpqr
  UnboundedAuthSide UnboundedSide authNIO keyIndNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2
  answersInSInv_keyIndGdhReal answersInSInv_keyIndPrim_capChalS answersInSInv_keyIndSigReal
  authSigGdhHPrimCap_proved capQ₀_eq_capQ coinUnif_gdhReal coinUnif_primBaseImpl coinUnif_sigReal
  keyIndPrimAnsPred keyIndPrimAnsPred_default keyIndPrimAnsPred_primBaseImpl keyIndSigDdhAnsPred
  pqBaseSampFn pqBaseSampFn_deq pqPrimToAuthR2_totalQueries primBaseImpl_inl
  reSampR2_authPrim_primBounded runEqD2_pqPrimToAuthR2 runEqD2_wire_of_kernelSim2 runEqD_of_primElimL
  runEqD_pqSigDdhToAuthR runEqD_reSampR runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthSigDdhTag CanonWidths
  QueriesArgIn QueryCodeOKArgOn RedQueriesArgIn ansBridgeReSamp canonAuthPTag canonAuthPrimC
  canonAuthPrimC_queries canonAuthPrimR canonAuthPrimR2 canonAuthSigDdhC canonAuthSigDdhR
  canonAuthSigDdhR_queriesIn canonPrfHmacR canonPrfMkR gen_of_asmOps_argOn pqAuthPrimWireSecW
  pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW pqPrfHmacWireSecW pqPrfMkWireSecW queriesArgIn_reSampC
  querySerReSamp tightWidths)

open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthCanonKernelSim AuthHmDomShort
  AuthMkDomShort AuthSigDdhDomShort authAdvLinkAtP_linearSpqr_of_canonKernelSim pqECNatAuthPrim
  pqECNatAuthSigDdh pqECNatPrfHmac pqECNatPrfMk pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR canonAuCpaR2 canonAuGdhR canonAuHmR canonAuMkR canonAuShcrR2 canonAuSigR canonKiGdhR canonKiSigR keyIndNativePrimAns keyIndNativePrimAns_of_ansPred keyIndNativeSigDdhAns keyIndNativeSigDdhAns_of_ansPred kernelSim1_mono_ans kernelSim2_mono_ans pqAuthPrim_tight_wireCompat pqAuthSigDdh_tight_wireCompat redOpsB_pqSigDdhToAuthR redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim1 CompiledSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2 gdhKH_pqMFOpB sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le auSigDdh_nativeAnsAG_eq nativeAnsAG nativeQueryCodeG pqECNatAuthSigDdhG pqECNatReSampG queryLG queryRG queryWG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed (authPrfCpaHElim_proved
  shcrKeyInd1KeyKindAtomicProgH_shcr_elim)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (queryPrimOKN_on_tag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrimOKCOn CanonAuthPTag mapQueryComp
  canonAuthSigDdhQuery canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)

/-! ## 1. Per-tag `PrimOKCOn` under any tag-agreeing global answer predicate -/

section PerTagAns

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- `pqQuerySer_primOKCOnG` with the global answer predicate generalized to any `A` that agrees
with the tag-local guard `B.nativeAnsA (capG g)` at tag `g`. -/
theorem primOKCOnG_of_iff {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    {O : Ops pqAtomicSig} {capG : I.Tag → Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w (capG g)) (Q : (I.dom g).denote → Prop)
    (hAg : ∀ x y, B.nativeAnsA (capG g) g x y ↔ A g x y)
    (hencQ : ∀ x, BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) =
      BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++
          layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Q x → BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, [])) :
    PrimOKCOn (O := O) Q w M sEnc A
      ((nativeQueryCodeG Sr hw capG).gQ g)
      ((nativeQueryCodeG Sr hw capG).lQ g)
      ((nativeQueryCodeG Sr hw capG).rQ g)
      (fun _ => Comp.query g (.var .zero))
      ((nativeQueryCodeG Sr hw capG).XQ g) := by
  have h0 : PrimOKCOn (O := O) Q w M sEnc A
      (codeQueryN (Sr.serCode g) (pqLenGuardBlk (capG g)) (B.desCode w hw g) (Sr.serLen g) 5)
      (Sr.serLen g + 5 + B.desLen w hw g + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g
        2 * Sr.serTime g x + Lx + 4 + ndesSlopeTD (B.codLay g) w (capG g) + 12) :=
    queryPrimOKN_on_tag (O := O) (A := A) (A_g := B.nativeAnsA (capG g))
      (L := fun x => (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g)
      (Lsuf := fun _ => capG g)
      (KeepD := (· = regFp))
      (In := fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length)
      hw g Q hAg (Sr.serCode_length g) (pqLenGuardBlk_length (capG g))
      (B.desCode_length w hw g) serKeepN_regFp_regQ rfl
      (fun p o hb hblk => Sr.serFOK hw g M p o hb hblk)
      (fun _ _ x ⟨hws, hn⟩ => by rw [hencQ x]; exact ⟨hws, hn⟩)
      hdec
      (fun _ _ hblk => B.lenGuard_aGuardOK hsplit hcap hblk)
      (fun p o hb hblk => B.desFOKN_of_fits hw g M p o hb hblk)
      (fun x y hy => ⟨layEnc sEnc (B.codLay g) y,
        ⟨rfl, fits_mono ((hAg x y).mpr hy) hcap⟩, ((hAg x y).mpr hy), hsplit g x y⟩)
      (fun x y hy => by
        rw [hsplit g x y, List.length_append]
        exact Nat.add_le_add_left ((hAg x y).mpr hy) _)
      (fun _ _ _ => le_rfl) (ndesSlopeTD_mono (B.codLay g) w)
  exact h0.mono_time fun x => by
    dsimp only [nativeQueryCodeG, PqIfaceQuerySer.nativeQueryCode]
    rw [hencQ x]

end PerTagAns

/-! ## 2. Static tag facts: the canonical `KeyInd` reductions avoid the root tags -/

/-- Non-root tags of `pqAuthSigAndDdhIface` (everything except `.inl (.inr _)`). -/
@[expose] def NonRootSigDdhTag : pqAuthSigAndDdhIface.Tag → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => False
  | .inr _ => True

/-- Tags the canonical `KeyInd` sig / gdh reductions query: canonical and non-root. -/
@[expose] def KiSigDdhTag (W : CanonWidths) (g : pqAuthSigAndDdhIface.Tag) : Prop :=
  CanonAuthSigDdhTag W g ∧ NonRootSigDdhTag g

theorem pqSigDdhToAuthC_queriesIn_nonRoot {O : Ops pqAtomicSig} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp O pqSigAndDdhIface Γ t),
      QueriesIn NonRootSigDdhTag (pqSigDdhToAuthC c)
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => by rcases g with _ | (_ | ⟨⟩) <;> trivial
  | _, _, .bind c k => ⟨pqSigDdhToAuthC_queriesIn_nonRoot c, pqSigDdhToAuthC_queriesIn_nonRoot k⟩
  | _, _, .ite _ c d => ⟨pqSigDdhToAuthC_queriesIn_nonRoot c, pqSigDdhToAuthC_queriesIn_nonRoot d⟩
  | _, _, .caseOpt _ n s =>
      ⟨pqSigDdhToAuthC_queriesIn_nonRoot n, pqSigDdhToAuthC_queriesIn_nonRoot s⟩
  | _, _, .caseSum _ l r =>
      ⟨pqSigDdhToAuthC_queriesIn_nonRoot l, pqSigDdhToAuthC_queriesIn_nonRoot r⟩
  | _, _, .iter _ _ body => pqSigDdhToAuthC_queriesIn_nonRoot body
  | _, _, .findM _ _ p => pqSigDdhToAuthC_queriesIn_nonRoot p
  | _, _, .anyM _ _ p => pqSigDdhToAuthC_queriesIn_nonRoot p
  | _, _, .mapM _ _ f => pqSigDdhToAuthC_queriesIn_nonRoot f
  | _, _, .consumeFirstM _ _ p _ => pqSigDdhToAuthC_queriesIn_nonRoot p
  | _, _, .foldM _ _ _ f => pqSigDdhToAuthC_queriesIn_nonRoot f

/-- Conditional `mapQueryComp_queriesIn`: only the source tags in `U` need to be rewritten into
`V`. -/
theorem mapQueryComp_queriesIn_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {U V : I.Tag → Prop}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      U g → QueriesIn V (fQ g e)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn U c → QueriesIn V (mapQueryComp @fQ c)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g e, h => hfQ g e h
  | _, _, .bind c k, h =>
      ⟨mapQueryComp_queriesIn_of fQ hfQ c h.1, mapQueryComp_queriesIn_of fQ hfQ k h.2⟩
  | _, _, .ite _ c d, h =>
      ⟨mapQueryComp_queriesIn_of fQ hfQ c h.1, mapQueryComp_queriesIn_of fQ hfQ d h.2⟩
  | _, _, .caseOpt _ n s, h =>
      ⟨mapQueryComp_queriesIn_of fQ hfQ n h.1, mapQueryComp_queriesIn_of fQ hfQ s h.2⟩
  | _, _, .caseSum _ l r, h =>
      ⟨mapQueryComp_queriesIn_of fQ hfQ l h.1, mapQueryComp_queriesIn_of fQ hfQ r h.2⟩
  | _, _, .iter _ _ body, h => mapQueryComp_queriesIn_of fQ hfQ body h
  | _, _, .findM _ _ p, h => mapQueryComp_queriesIn_of fQ hfQ p h
  | _, _, .anyM _ _ p, h => mapQueryComp_queriesIn_of fQ hfQ p h
  | _, _, .mapM _ _ f, h => mapQueryComp_queriesIn_of fQ hfQ f h
  | _, _, .consumeFirstM _ _ p _, h => mapQueryComp_queriesIn_of fQ hfQ p h
  | _, _, .foldM _ _ _ f, h => mapQueryComp_queriesIn_of fQ hfQ f h

/-- Canonicalizing a non-root query only emits canonical non-root queries. -/
theorem canonAuthSigDdhQuery_queriesIn_ki (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (hg : NonRootSigDdhTag g) :
    QueriesIn (KiSigDdhTag W) (canonAuthSigDdhQuery W g e) := by
  rcases g with (t | t) | (m | ⟨⟩)
  · cases t <;> exact ⟨by simp [CanonAuthSigDdhTag, CanonAuthPTag], trivial⟩
  · exact hg.elim
  · exact ⟨rfl, trivial⟩
  · exact ⟨trivial, trivial⟩

/-! ## 3. Closed `RedGenOK1` at `keyIndNativeSigDdhAns (4 * m)` -/

/-- On every non-root tag, the tag-local guard `nativeAnsA (auSigDdhCapG m g)` agrees with
`keyIndNativeSigDdhAns (4 * m)`. -/
theorem keyIndNativeSigDdhAns_iff_capG {m : Nat} (h8 : 8 ≤ 4 * m) (g : pqAuthSigAndDdhIface.Tag)
    (hg : NonRootSigDdhTag g) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote) :
    pqAuthSigDdhAnsBridge.nativeAnsA (auSigDdhCapG m g) g x y ↔
      keyIndNativeSigDdhAns (4 * m) g x y := by
  have h := congrFun (congrFun (congrFun (auSigDdh_nativeAnsAG_eq h8) g) x) y
  rcases g with (t | t) | (c | ⟨⟩)
  · exact Iff.of_eq h
  · exact hg.elim
  · exact Iff.of_eq h
  · exact Iff.of_eq h

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns
