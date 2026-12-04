/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
import Computational.Proofs.WordRAM.Form1.KeyIndKindHSize
import Computational.Proofs.WordRAM.Form1.KeyIndShcrHSize
import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg

/-!
# Unified Canonical Macro-Free PQXDH Reduction Families, Tight `descBits` Closers, & Hoisted `AdvLink` (`PqCanonSimHoles`)

Untrusted, proofs only (`Computational/Proofs/`). Unifies all 10 PQXDH reductions (`3` `KeyInd` +
`7` `Auth`) onto a single canonical hoisted macro-free `RAMMacros.none` compiler configuration with
exact-bit native phase codecs (`PqPhaseCodec.natRC` / `natRC2`), proving unconditionally under
`UnboundedSide S b w n` and `UnboundedAuthSide S b w n`:

1. **Unbounded-side `bits (stepCostBudget S b) ≤ 408` discharger (§1):**
   Discharges `bits (stepCostBudget S b) ≤ 408` directly from `SetupFits32 S`, `RAMWordWindow w`,
   and `RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO` (covering both Lemma 1 and downstream
   `Composition/AbstractBridge` and `Cli/AbstractBridge` consumers without requiring `16 * pqxdhAddrBudget`),
   plus `FB, HB ≤ 2 ^ 192` at `FB := wordsFor w nIO + 2`, `HB := FB + 3 + 2000000`, `dst := 3`.
2. **Unified `keyIndPqMFRedsOf` (`pqEMF w`) and `authPqMFRedsOf` (`pqAuthEMF w`) (§2):**
   - `KeyInd` (`sig`, `gdh` over `pqECNatAuthSigDdhG w hw (2 ^ 15)` with `8`-bit DDH guard and
     `2 ^ 17`-bit primitive/signature guard; hoisted `shcr` `canonKiShcrHR2` over
     `pqECNatAuthPrim w hw (2 ^ 17)`).
   - `Auth` (`sig`, `gdh` over `pqECNatAuthSigDdhG w hw 150000` with `8`-bit DDH guard and
     `600000`-bit primitive/signature guard; `shcr`, `ck`, `msgk`, `cpa`, `int` over `pqECNat*` at
     `authAnsCap = 600000 = 4 * 150000`).
3. **All 10 tight `descBits` bounds (`256 * descBits ≤ 2 ^ 35` for `KeyInd`, `≤ 2 ^ 38` for `Auth`),
   `r_le : R.r ≤ 256`, and `RedGenOK1 35` / `RedGenOK 35` (§3).**
4. **Hoisted `KeyIndCompileSimHolesPqMF` → `KeyIndAdvLinkSpqr` & `AuthCompileSimHolesPqMF` →
   `AuthAdvLinkSpqr` (§4):**
   Closes all 10 advantage links, including hoisted 2-stage `KeyInd.shcr`
   (`shcrKeyInd1KeyKindAtomicProgH_q_prim` + `reSampR2_canon_shcrKH_eval*` +
   `shcrKeyInd1KeyKindAtomicProgH_shcr_elim`) and hoisted `Auth` (`authSigGdhHPrimCap_proved` +
   `authPrfCpaHElim_proved`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMInstr RAMMacros
  RAMProgram RAMWidthOK RAMWordWindow TwoStageRAMTransducer capQ natFieldBits ramProgramBits
  ramTime wordsFor)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty bits pqAtomicOps pqAtomicSig pqPrimIface pqSigAndDdhIface
  reductionSizeBudget)
open _root_.SignalPqxdh (AeadIndCpa AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  GapDhWithSign GapSigEufCma KemShCr KeyIndAdversary PrimBaseSpec PrimQuery Primitives PrfChainKey
  PrfHmac PrfMsgKeys QueryBudget Setup SetupFits32 authMaxAdLen authMaxMsgLen authMaxWireLen
  gdhPrimQueryBudget gdhQueryBudget isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery
  primBaseImpl primQueryBudget sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Security (Auth1KeyReductionFamily KeyIndReductionFamily
  authPrimIfacePrimQueryWeight samplerZeroQueryWeight stepCostBudget stepCostLead)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire cpaWire gdhWire intWire keyIndGame
  mkWire pqxdhRAMTime pqxdhRAMTimeSplit ramWireMin shcrWire sigWire)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims shcrKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
  (sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
  (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl_add absorb_primBaseImpl_liftTarget_add primBaseImpl_inr primElimL primVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
  (sigKeyInd1KeyKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
  (fgKeyInd1KeyGapDhKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
  (shcrKeyInd1KeyKindAtomicProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
  (fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap fgKeyInd1KeyGapDhKindAtomicProgH_sigCap
   sigKeyInd1KeyKindAtomicProgH_ddhCap sigKeyInd1KeyKindAtomicProgH_sigCap)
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
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compLitW_le compNodes exprLitW fmax
  wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW SmallP genW_let sp_copyFin)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compOpW
  compSize_le_two_dslCompSize compileExpr_genW_op exprOpW genW_mono_L)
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
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extR
  pqAuthEMF_extWOp_1954)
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
  canonKiSig_phase_bounds compKSB compKSB_clampPhase1 compKSB_clampPhase3 compKS_bounds_of_ksb
  compLen_pqECNatReSamp_le compLitW_le_two_size_nodes compLitW_reSampC compNodes_reSampC
  compOpW_reSampC compQueries_reSampC compReq_pqECNatReSamp_le_nodes compSamps_reSampC
  compileRed2B_pqECNat_descBits_le gdhH_finish_ksb gdhH_handle_ksb gdhH_init_ksb
  genW_pqNatQuery_shift pqOpW1954 pqTightCompLen pqTightCompLen_reSampC shcrKH_chDone_ksb
  shcrKH_finish_ksb shcrKH_handlePost_ksb shcrKH_handlePre_ksb shcrKH_resume_ksb shcrK_init_ksb
  sigH_finish_ksb sigH_handle_ksb sigH_init_ksb wordCap_bounds_of_w64)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (PhaseCodeSmall22 PhaseShiftOK
  RedCode2ShiftOK RedCode2Small22 RedCodeShiftOK RedCodeSmall22 authPhaseB authPhaseB_clampPhase1
  authPhaseB_clampPhase3 ckH_finish_pb ckH_handle_pb ckH_init_pb ckH_phases_le cpaH_chDone_pb
  cpaH_finish_pb cpaH_handlePost_pb cpaH_handlePre_pb cpaH_init_pb cpaH_phases_le cpaH_resume_pb
  hmH_finish_pb hmH_handle_pb hmH_init_pb hmH_phases_le mkH_finish_pb mkH_handle_pb mkH_init_pb
  mkH_phases_le of_authPhaseB pqAuthTightCompLen pqAuthTightCompLen_reSampC pqAuthTightExprLen
  pqAuthTightOpLen pqAuthTightRed1Len pqAuthTightRed2Len canonAuthPrimC_stats canonPrfHmacC_stats
  canonPrfMkC_stats shcrAH_chDone_pb shcrAH_finish_pb shcrAH_handlePost_pb shcrAH_handlePre_pb
  shcrAH_init_pb shcrAH_phases_le shcrAH_resume_pb two_pow_22_le_of_wordCap)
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
open Computational.Proofs.WordRAM.Form1.KeyIndKindHSize (fgKeyInd1KeyGapDhKindAtomicProgH_size_le
  sigKeyInd1KeyKindAtomicProgH_size_le)
open Computational.Proofs.WordRAM.Form1.KeyIndShcrHSize (shcrKeyInd1KeyKindAtomicProgH_size_le)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort authBg authChalBg authSigDdhBg
  capDefault)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimFree PrimOnly)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_primL
  implS_prim_liftTarget_add runEqD2_reSampR2 runEqD_capQ_primElim)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 gdhReal shcrYOK
  sigReal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps dslCompSize_le_size
  genW_codePrim_shift natFieldBits_le_386_of_lt_w192 natFieldBits_le_of_lt_two_pow
  natFieldBits_two_pow_20_le natFieldBits_two_pow_22_le ramProgramBits_le_44_wide redQueries1
  redQueries2 redSamps1 redSamps2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2 pqSigDdhToAuthC
  pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds KeyIndAdvLink KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvLinkSpqr CkInHonest
  GdhInHonest KeyIndAdvLinkSpqr ShcrIn₁Honest SigInHonest UnboundedAuthSide UnboundedSide authNIO
  keyIndNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2
  answersInSInv_keyIndGdhReal answersInSInv_keyIndPrim_capChalS answersInSInv_keyIndSigReal
  authSigGdhHPrimCap_proved capQ₀_eq_capQ coinUnif_gdhReal coinUnif_primBaseImpl coinUnif_sigReal
  keyIndPrimAnsPred keyIndPrimAnsPred_default keyIndPrimAnsPred_primBaseImpl keyIndSigDdhAnsPred
  pqBaseSampFn pqBaseSampFn_deq pqPrimToAuthR2_totalQueries primBaseImpl_inl
  reSampR2_authPrim_primBounded runEqD2_pqPrimToAuthR2 runEqD2_wire_of_kernelSim2
  runEqD_of_coinDropRel_primElimL runEqD_pqSigDdhToAuthR runEqD_reSampR
  runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthSigDdhTag CanonWidths
  QueriesArgIn QueryCodeOKArgOn RedQueriesArgIn ansBridgeReSamp canonAuthPTag canonAuthPrimC
  canonAuthPrimC_queries canonAuthPrimR canonAuthPrimR2 canonAuthSigDdhC canonAuthSigDdhR
  canonAuthSigDdhR_queriesIn canonPrfHmacR canonPrfMkR gen_of_asmOps_argOn pqAuthPrimWireSecW
  pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW pqPrfHmacWireSecW pqPrfMkWireSecW queriesArgIn_reSampC
  querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  reSampR2_canonAuthPrimR2_runEqD2 reSampR_canonAuthSigDdhR_eval shcrKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize
  clampFixedBounded_gdh clampFixedBounded_of_shcrYOK clampFixedBounded_shcr1 clampFixedBounded_sig
  clampIn1 clampIn1_eval clampIn2 pqPrimToAuthR2_clampIn2 pqSigDdhToAuthR_clampIn1
  redOpsB_pqMFOpB_clampIn1 redQueriesIn2_clampIn2 redQueriesIn_clampIn1 runEqD2_clampIn2
  size_clampIn1_le size_clampIn2_le totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthCanonKernelSimAns AuthHmDomShort
  AuthMkDomShort AuthSigDdhDomShort SpqrOutBounded2 auBg1 authAdvLinkAtP_of_canonKernelSimAns
  pqECNatAuthPrim pqECNatAuthSigDdh pqECNatPrfHmac pqECNatPrfMk pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR canonAuCpaR2 canonAuGdhR canonAuHmR canonAuMkR canonAuShcrR2 canonAuSigR canonKiGdhR canonKiSigR keyIndNativePrimAns keyIndNativePrimAns_of_ansPred keyIndNativeSigDdhAns keyIndNativeSigDdhAns_of_ansPred kernelSim1_mono_ans kernelSim2_mono_ans pqAuthPrim_tight_wireCompat pqAuthSigDdh_tight_wireCompat redOpsB_pqSigDdhToAuthR redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim1 CompiledSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2 gdhKH_pqMFOpB sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG auAuthSigDdhCapG_le auPTagCapG auPTagCapG_le auPrfHmacCapG auPrfHmacCapG_le auPrfMkCapG auPrfMkCapG_le auSigDdhCapG auSigDdhCapG_le auSigDdh_nativeAnsAG_eq nativeAnsAG nativeQueryCodeG pqECNatAuthPrimG pqECNatAuthSigDdhCapG pqECNatAuthSigDdhG pqECNatPrfHmacG pqECNatPrfMkG pqECNatReSampG queryLG queryRG queryWG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed (authPrfCpaHElim_proved
  shcrKeyInd1KeyKindAtomicProgH_shcr_elim)

/-! ## 1. `bits (stepCostBudget S b) ≤ 408` & Word-Cap / Layout Bounds under `UnboundedSide` -/

section UnboundedBudgetBounds

private theorem lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : RAMWidthOK w T n) :
    T + n + 1 < 2 ^ w := by
  unfold RAMWidthOK at hw
  have h1 : (T + n + 1) * (w + 1) < 2 ^ (Nat.log 2 ((T + n + 1) * (w + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ (Nat.log 2 ((T + n + 1) * (w + 1)) + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by norm_num) hw
  have h3 : T + n + 1 ≤ (T + n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem bits_le_add_of_lt_mul_pow {x k1 k2 : Nat} (hk : 0 < k1 + k2)
    (h : x < 2 ^ k1 * 2 ^ k2) : bits x ≤ k1 + k2 := by
  rw [← Nat.pow_add] at h
  exact bits_le_of_lt_two_pow hk h

private theorem setupFits32_N_bounds {S : Setup} (hs : SetupFits32 S) :
    S.N_dh < 2 ^ 98 ∧ S.N_sess_tot < 2 ^ 98 ∧
      Nat.log 2 S.N_dh ≤ 98 ∧ Nat.log 2 S.N_sess_tot ≤ 98 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hs
  have hSpk : S.N_spk_tot ≤ 2 ^ 64 := by
    unfold Setup.N_spk_tot
    exact le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkT : S.N_opk_tot ≤ 2 ^ 96 := by
    unfold Setup.N_opk_tot
    exact le_trans (Nat.mul_le_mul hSpk hOpk) (by norm_num)
  have hNoOpkT : S.N_no_opk_tot ≤ 2 ^ 96 := by
    unfold Setup.N_no_opk_tot
    exact le_trans (Nat.mul_le_mul hSpk hNoOpk) (by norm_num)
  have hRecvT : S.N_recv_tot ≤ 2 ^ 97 := by
    unfold Setup.N_recv_tot; omega
  have hSendOpkT : S.N_send_opk_tot ≤ 2 ^ 64 := by
    unfold Setup.N_send_opk_tot
    exact le_trans (Nat.mul_le_mul hId hSendOpk) (by norm_num)
  have hSendNoOpkT : S.N_send_no_opk_tot ≤ 2 ^ 64 := by
    unfold Setup.N_send_no_opk_tot
    exact le_trans (Nat.mul_le_mul hId hSendNoOpk) (by norm_num)
  have hSendT : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot; omega
  have hdh : S.N_dh < 2 ^ 98 := by
    unfold Setup.N_dh; omega
  have hsess : S.N_sess_tot < 2 ^ 98 := by
    unfold Setup.N_sess_tot; omega
  have hl1 : Nat.log 2 S.N_dh ≤ 98 := by
    have hle := Nat.log_mono_right (b := 2) (le_of_lt hdh)
    rw [Nat.log_pow (by decide : 1 < 2) 98] at hle
    exact hle
  have hl2 : Nat.log 2 S.N_sess_tot ≤ 98 := by
    have hle := Nat.log_mono_right (b := 2) (le_of_lt hsess)
    rw [Nat.log_pow (by decide : 1 < 2) 98] at hle
    exact hle
  exact ⟨hdh, hsess, hl1, hl2⟩

/-- Discharges `bits (stepCostBudget S b) ≤ 408` from `SetupFits32 S`, `RAMWordWindow w`, and
`RAMWidthOK w T nIO` whenever `b.q_total ≤ T`. -/
theorem bits_stepCostBudget_le_408_of_ramWidthOK {S : Setup} {b : QueryBudget} {w T nIO : Nat}
    (hs : SetupFits32 S) (hW : RAMWordWindow w) (hqT : b.q_total ≤ T)
    (hOK : RAMWidthOK w T nIO) :
    bits (stepCostBudget S b) ≤ 408 := by
  obtain ⟨-, -, hlDh, hlSess⟩ := setupFits32_N_bounds hs
  have hlt := lt_two_pow_of_ramWidthOK hOK
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hW.2
  set Q := b.q_total + 1
  have hQ : Q ≤ 2 ^ 192 := by omega
  have hMdh : min b.q_total S.N_dh ≤ 2 ^ 192 := le_trans (Nat.min_le_left _ _) (by omega)
  have hMsess : min b.q_total S.N_sess_tot ≤ 2 ^ 192 := le_trans (Nat.min_le_left _ _) (by omega)
  have hLead : stepCostLead ≤ 2 ^ 20 := by decide
  have hQQ : Q * Q ≤ 2 ^ 192 * 2 ^ 192 := Nat.mul_le_mul hQ hQ
  have h1 : stepCostLead * Q * Q ≤ 2 ^ 204 * 2 ^ 200 := by
    rw [Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul hLead hQQ) (by norm_num)
  have h2 : 2 ^ 15 * Q * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) ≤
      2 ^ 204 * 2 ^ 196 := by
    have hm : min b.q_total S.N_dh + min b.q_total S.N_sess_tot ≤ 2 * 2 ^ 192 := by omega
    have hq2 : 2 ^ 15 * Q ≤ 2 ^ 15 * 2 ^ 192 := Nat.mul_le_mul_left _ hQ
    exact le_trans (Nat.mul_le_mul hq2 hm) (by norm_num)
  have h3 : 2 ^ 10 * Q * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) ≤ 2 ^ 204 * 2 ^ 10 := by
    have hl : Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot ≤ 196 := by omega
    have hq2 : 2 ^ 10 * Q ≤ 2 ^ 10 * 2 ^ 192 := Nat.mul_le_mul_left _ hQ
    exact le_trans (Nat.mul_le_mul hq2 hl) (by norm_num)
  have h4 : 2 ^ 11 * (min b.q_total S.N_dh) ^ 2 ≤ 2 ^ 204 * 2 ^ 191 := by
    have hsq : (min b.q_total S.N_dh) ^ 2 ≤ 2 ^ 192 * 2 ^ 192 := by
      rw [sq]; exact Nat.mul_le_mul hMdh hMdh
    exact le_trans (Nat.mul_le_mul_left _ hsq) (by norm_num)
  have h5 : 2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot ≤ 2 ^ 204 * 2 ^ 188 := by
    rw [Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hMdh hMsess)) (by norm_num)
  have hTot : stepCostBudget S b < 2 ^ 204 * 2 ^ 204 := by
    unfold stepCostBudget
    dsimp only
    change stepCostLead * Q * Q +
        2 ^ 15 * Q * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * Q * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * (min b.q_total S.N_dh) ^ 2 +
        2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot < _
    have hsum : 2 ^ 204 * 2 ^ 200 + 2 ^ 204 * 2 ^ 196 + 2 ^ 204 * 2 ^ 10 +
        2 ^ 204 * 2 ^ 191 + 2 ^ 204 * 2 ^ 188 < 2 ^ 204 * 2 ^ 204 := by norm_num
    omega
  exact bits_le_add_of_lt_mul_pow (by decide : 0 < 204 + 204) hTot

private theorem q_total_le_two_pqxdhRAMTimeMin (S : Setup) (b : QueryBudget) (q_off nIO : Nat) :
    b.q_total ≤ 2 * pqxdhRAMTimeMin S b q_off nIO := by
  have hrt : ∀ c : Nat, b.q_total ≤ ramTime c b.q_total nIO := fun c => by
    unfold ramTime
    have h1 : b.q_total + 1 ≤ (b.q_total + 1) * (nIO + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (b.q_total + 1) * (nIO + 1) ≤
        MainSecurity.ramQueryIOK * ((b.q_total + 1) * (nIO + 1)) :=
      Nat.le_mul_of_pos_left _ (by decide)
    omega
  unfold pqxdhRAMTimeMin pqxdhRAMTime pqxdhRAMTimeSplit
  have ha := hrt (SignalPqxdh.Security.stepCostBudgetRAM S b)
  have hb := hrt (SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off)
  omega

/-- `bits (stepCostBudget S b) ≤ 408` directly from `UnboundedSide S b w n`. -/
theorem bits_stepCostBudget_le_408_of_unboundedSide {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) :
    bits (stepCostBudget S b) ≤ 408 :=
  bits_stepCostBudget_le_408_of_ramWidthOK hs.2.2.2.1 hs.1
    (q_total_le_two_pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n)) hs.2.2.2.2

/-- `bits (stepCostBudget S b) ≤ 408` directly from `UnboundedAuthSide S b w n`. -/
theorem bits_stepCostBudget_le_408_of_unboundedAuthSide {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) :
    bits (stepCostBudget S b) ≤ 408 :=
  bits_stepCostBudget_le_408_of_ramWidthOK hs.2.2.2.1 hs.1
    (q_total_le_two_pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) hs.2.2.2.2

/-- Answer-bit cap (`2 ^ 17 = 131,072 = 4 * 2 ^ 15`) for `KeyInd` non-DDH queries. -/
@[expose] def keyIndAnsCap : Nat := 2 ^ 17

/-- Answer-bit cap (`2 ^ 23 = 8,388,608 = 4 * 2 ^ 21`) for `Auth` non-DDH queries, covering both
`pqPrimAnsBudget` (`≤ 8,062,144` under `AuthPrimEncShort ≤ 3,900,000`) and
`authAdvLinkAtP_of_canonKernelSim` at `(B_msg, B_pt, B_ct) = (2 ^ 17, 2 ^ 17, 2 ^ 17)` (`B_st =
2 ^ 17 + 8192 = 139,264`, `9 * (139,264 + 131,072) + 296 = 2,433,320 ≤ 2 ^ 23`) across all
`n ≤ ramWireMax = 2 ^ 20`. -/
@[expose] def authAnsCap : Nat := 2 ^ 23

theorem fits_of_le_two_pow_20 {w c : Nat} (hw : 64 ≤ w) (hc : c ≤ 2 ^ 20) :
    Fits w c ∧ c ≤ wordCap w := by
  have hp : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h20 : (2 : Nat) ^ 20 + 1 ≤ 2 ^ 64 := by norm_num
  unfold Fits wordCap
  exact ⟨by omega, by omega⟩

theorem fits_of_le_two_pow_24 {w c : Nat} (hw : 64 ≤ w) (hc : c ≤ 2 ^ 24) :
    Fits w c ∧ c ≤ wordCap w := by
  have hp : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h24 : (2 : Nat) ^ 24 + 1 ≤ 2 ^ 64 := by norm_num
  unfold Fits wordCap
  exact ⟨by omega, by omega⟩

theorem wordCap_lt_two_pow_w {w : Nat} (hw : 64 ≤ w) : wordCap w < 2 ^ w := by
  have hp : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h0 : 1 ≤ (2 : Nat) ^ 64 := by norm_num
  unfold wordCap; omega

end UnboundedBudgetBounds

/-! ## 2. Unified Canonical Hoisted Macro-Free Reduction Families (`KeyInd` & `Auth`) -/

section CanonReductionFamilies

/-- Per-phase runtime fuel parameters (`xMax`, deserializer `tD`, serializer `tS`, and per-kind
step fuels `ks`) for the 3 `KeyInd` native phase codecs (`natRC` / `natRC2`). Keeping these
grouped in a plain data record makes `descBits`, `r_le`, `RedGenOK`, and `KeyIndAdvLinkSpqr`
completely independent of fuel tuning. -/
structure KeyIndNatFuels where
  sigXI : Nat
  sigXS : Nat
  sigXF : Nat
  sigTDI : Nat
  sigTSI : Nat
  sigTDS : Nat
  sigTSS : Nat
  sigTDF : Nat
  sigTSF : Nat
  sigKs : List Nat
  gdhXI : Nat
  gdhXS : Nat
  gdhXF : Nat
  gdhTDI : Nat
  gdhTSI : Nat
  gdhTDS : Nat
  gdhTSS : Nat
  gdhTDF : Nat
  gdhTSF : Nat
  gdhKs : List Nat
  shcrXI : Nat
  shcrXP : Nat
  shcrXC : Nat
  shcrXR : Nat
  shcrXO : Nat
  shcrXF : Nat
  shcrTDI : Nat
  shcrTSI : Nat
  shcrTDP : Nat
  shcrTSP : Nat
  shcrTDC : Nat
  shcrTSC : Nat
  shcrTDR : Nat
  shcrTSR : Nat
  shcrTDO : Nat
  shcrTSO : Nat
  shcrTDF : Nat
  shcrTSF : Nat
  shcrKsPre : List Nat
  shcrKsPost : List Nat

/-- Per-phase runtime fuel parameters for the 7 `Auth` native phase codecs (`natRC` / `natRC2`). -/
structure AuthNatFuels where
  sigXI : Nat
  sigXS : Nat
  sigXF : Nat
  sigTDI : Nat
  sigTSI : Nat
  sigTDS : Nat
  sigTSS : Nat
  sigTDF : Nat
  sigTSF : Nat
  sigKs : List Nat
  shcrXI : Nat
  shcrXP : Nat
  shcrXC : Nat
  shcrXR : Nat
  shcrXO : Nat
  shcrXF : Nat
  shcrTDI : Nat
  shcrTSI : Nat
  shcrTDP : Nat
  shcrTSP : Nat
  shcrTDC : Nat
  shcrTSC : Nat
  shcrTDR : Nat
  shcrTSR : Nat
  shcrTDO : Nat
  shcrTSO : Nat
  shcrTDF : Nat
  shcrTSF : Nat
  shcrKsPre : List Nat
  shcrKsPost : List Nat
  gdhXI : Nat
  gdhXS : Nat
  gdhXF : Nat
  gdhTDI : Nat
  gdhTSI : Nat
  gdhTDS : Nat
  gdhTSS : Nat
  gdhTDF : Nat
  gdhTSF : Nat
  gdhKs : List Nat
  ckXI : Nat
  ckXS : Nat
  ckXF : Nat
  ckTDI : Nat
  ckTSI : Nat
  ckTDS : Nat
  ckTSS : Nat
  ckTDF : Nat
  ckTSF : Nat
  ckKs : List Nat
  mkXI : Nat
  mkXS : Nat
  mkXF : Nat
  mkTDI : Nat
  mkTSI : Nat
  mkTDS : Nat
  mkTSS : Nat
  mkTDF : Nat
  mkTSF : Nat
  mkKs : List Nat
  cpaXI : Nat
  cpaXP : Nat
  cpaXC : Nat
  cpaXR : Nat
  cpaXO : Nat
  cpaXF : Nat
  cpaTDI : Nat
  cpaTSI : Nat
  cpaTDP : Nat
  cpaTSP : Nat
  cpaTDC : Nat
  cpaTSC : Nat
  cpaTDR : Nat
  cpaTSR : Nat
  cpaTDO : Nat
  cpaTSO : Nat
  cpaTDF : Nat
  cpaTSF : Nat
  cpaKsPre : List Nat
  cpaKsPost : List Nat
  intXI : Nat
  intXS : Nat
  intXF : Nat
  intTDI : Nat
  intTSI : Nat
  intTDS : Nat
  intTSS : Nat
  intTDF : Nat
  intTSF : Nat
  intKs : List Nat

/-- Native `RedCode` for `canonKiSigR` over `(pqEMF w, pqECNatAuthSigDdhG w hw (2 ^ 15))` at
`FB := wordsFor w (keyIndNIO n) + 2`, `HB := FB + 3 + 2000000`, `dst := 3`. -/
@[expose] def canonKiSigNatRCG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) : RedCode :=
  let FB := wordsFor w (keyIndNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiSigR S b w (by omega))
    FB HB F.sigXI F.sigXS F.sigXF F.sigTDI F.sigTSI F.sigTDS F.sigTSS F.sigTDF F.sigTSF
    (pbPqLay 32) (layW_pb (by omega) 32) (unitSer w [])
    (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
    boolLay (layW_bool w) (pbPairSer w 1569 64 []) 3

/-- Native `RedCode` for `canonKiGdhR` over `(pqEMF w, pqECNatAuthSigDdhG w hw (2 ^ 15))` at
`FB := wordsFor w (keyIndNIO n) + 2`, `HB := FB + 3 + 2000000`, `dst := 3`. -/
@[expose] def canonKiGdhNatRCG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) : RedCode :=
  let FB := wordsFor w (keyIndNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiGdhR S b w (by omega))
    FB HB F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
    boolLay (layW_bool w) (pbSer w 32 []) 3

/-- Native `RedCode2` for hoisted `canonKiShcrHR2` over `(pqEMF w, pqECNatAuthPrim w hw (2 ^ 17))`
at `FB := wordsFor w (keyIndNIO n) + 2`, `HB := FB + 3 + 2000000`, `dst := 3`. -/
@[expose] def canonKiShcrHNatRC2Of (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) : RedCode2 :=
  let FB := wordsFor w (keyIndNIO n) + 2
  let HB := FB + 3 + 2000000
  canonKiShcrHNatRC2 S b hw keyIndAnsCap FB HB
    F.shcrXI F.shcrXP F.shcrXC F.shcrXR F.shcrXO F.shcrXF
    F.shcrTDI F.shcrTSI F.shcrTDP F.shcrTSP F.shcrTDC F.shcrTSC
    F.shcrTDR F.shcrTSR F.shcrTDO F.shcrTSO F.shcrTDF F.shcrTSF 3

/-- **Canonical unified hoisted macro-free `KeyIndReds`** (`pqEMF w`, `Bm = 35`). -/
@[expose] def keyIndPqMFRedsOf (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) : KeyIndReds where
  sig := withKindFuels
    (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiSigR S b w (by omega)) (canonKiSigNatRCG S b hw n F))
    F.sigKs
  shcr := withKindFuels2
    (compileRed2B 35 w (pqEMF w) (pqECNatAuthPrim w (by omega) keyIndAnsCap)
      (canonKiShcrHR2 S b w (by omega)) (canonKiShcrHNatRC2Of S b hw n F))
    F.shcrKsPre F.shcrKsPost
  gdh := withKindFuels
    (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiGdhR S b w (by omega)) (canonKiGdhNatRCG S b hw n F))
    F.gdhKs

/-- Native `RedCode` for `canonAuSigR` over `(pqAuthEMF w, pqECNatAuthSigDdhCapG w hw authAnsCap)`. -/
@[expose] def canonAuSigNatRCG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuSigR S b w (by omega))
    FB HB F.sigXI F.sigXS F.sigXF F.sigTDI F.sigTSI F.sigTDS F.sigTSS F.sigTDF F.sigTSF
    (pbPqLay 32) (layW_pb (by omega) 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (pbPairSer w 1569 64 []) 3

/-- Native `RedCode` for `canonAuGdhR` over `(pqAuthEMF w, pqECNatAuthSigDdhCapG w hw authAnsCap)`. -/
@[expose] def canonAuGdhNatRCG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuGdhR S b w (by omega))
    FB HB F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (pbSer w 32 []) 3

/-- Native `RedCode2` for `canonAuShcrR2` over `(pqAuthEMF w, pqECNatAuthPrimG w hw authAnsCap)`. -/
@[expose] def canonAuShcrNatRC2 (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) : RedCode2 :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC2 (by omega) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
    (canonAuShcrR2 S b w (by omega))
    FB HB F.shcrXI F.shcrXP F.shcrXC F.shcrXR F.shcrXO F.shcrXF
    F.shcrTDI F.shcrTSI F.shcrTDP F.shcrTSP F.shcrTDC F.shcrTSC
    F.shcrTDR F.shcrTSR F.shcrTDO F.shcrTSO F.shcrTDF F.shcrTSF
    (pbPairLay 1568 3168) (layW_pbPair (by omega) 1568 3168) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [true]) (pbSer w 1568 [true])
    boolLay (layW_bool w) (pbSer w 1568 [])
    (pbPairLay 32 1568) (layW_pbPair (by omega) 32 1568) (authRSer w [])
    (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair (by omega) 32 1568))
    (pbSer w 1568 []) 3

/-- Native `RedCode` for `canonAuCkR` over `(pqAuthEMF w, pqECNatAuthPrimG w hw authAnsCap)`. -/
@[expose] def canonAuCkNatRC (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
    (canonAuCkR S b w (by omega))
    FB HB F.ckXI F.ckXS F.ckXF F.ckTDI F.ckTSI F.ckTDS F.ckTSS F.ckTDF F.ckTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

/-- Native `RedCode` for `canonAuMkR` over `(pqAuthEMF w, pqECNatPrfMkG w hw authAnsCap)`. -/
@[expose] def canonAuMkNatRC (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
    (canonAuMkR S b w (by omega))
    FB HB F.mkXI F.mkXS F.mkXF F.mkTDI F.mkTSI F.mkTDS F.mkTSS F.mkTDF F.mkTSF
    unitLay (layW_unit w) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

/-- Native `RedCode2` for `canonAuCpaR2` over `(pqAuthEMF w, pqECNatAuthPrimG w hw authAnsCap)`. -/
@[expose] def canonAuCpaNatRC2 (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) : RedCode2 :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC2 (by omega) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
    (canonAuCpaR2 S b w (by omega))
    FB HB F.cpaXI F.cpaXP F.cpaXC F.cpaXR F.cpaXO F.cpaXF
    F.cpaTDI F.cpaTSI F.cpaTDP F.cpaTSP F.cpaTDC F.cpaTSC
    F.cpaTDR F.cpaTSR F.cpaTDO F.cpaTSO F.cpaTDF F.cpaTSF
    unitLay (layW_unit w) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [true])
    (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true])
    boolLay (layW_bool w) (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
    (optPbLay authMaxWireLen) (layW_optPb (by omega) authMaxWireLen) (authRSer w [])
    (fin2PairLay (optPbLay authMaxWireLen))
    (layW_fin2Pair (layW_optPb (by omega) authMaxWireLen)) (boolSer w []) 3

/-- Native `RedCode` for `canonAuHmR` over `(pqAuthEMF w, pqECNatPrfHmacG w hw authAnsCap)`. -/
@[expose] def canonAuHmNatRC (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
    (canonAuHmR S b w (by omega))
    FB HB F.intXI F.intXS F.intXF F.intTDI F.intTSI F.intTDS F.intTSS F.intTDF F.intTSF
    unitLay (layW_unit w) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

/-- **Canonical unified hoisted macro-free `AuthReds`** (`pqAuthEMF w`, `Bm = 35`, RES-compatible
per-tag answer caps `au*CapG authAnsCap`). -/
@[expose] def authPqMFRedsOf (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) : AuthReds where
  sig := withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuSigR S b w (by omega)) (canonAuSigNatRCG S b hw n F))
    F.sigKs
  shcr := withKindFuels2
    (compileRed2B 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuShcrR2 S b w (by omega)) (canonAuShcrNatRC2 S b hw n F))
    F.shcrKsPre F.shcrKsPost
  gdh := withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuGdhR S b w (by omega)) (canonAuGdhNatRCG S b hw n F))
    F.gdhKs
  ck := withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuCkR S b w (by omega)) (canonAuCkNatRC S b hw n F))
    F.ckKs
  msgk := withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
      (canonAuMkR S b w (by omega)) (canonAuMkNatRC S b hw n F))
    F.mkKs
  cpa := withKindFuels2
    (compileRed2B 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuCpaR2 S b w (by omega)) (canonAuCpaNatRC2 S b hw n F))
    F.cpaKsPre F.cpaKsPost
  int := withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
      (canonAuHmR S b w (by omega)) (canonAuHmNatRC S b hw n F))
    F.intKs

/-- Register-count cap `r ≤ 256` (`r = 16`) for all 3 `KeyInd` transducers of `keyIndPqMFRedsOf`. -/
theorem keyIndPqMFRedsOf_r_le (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsOf S b hw n F).sig.r ≤ 256 ∧
      (keyIndPqMFRedsOf S b hw n F).shcr.r ≤ 256 ∧
      (keyIndPqMFRedsOf S b hw n F).gdh.r ≤ 256 :=
  ⟨show 16 ≤ 256 by decide, show 16 ≤ 256 by decide, show 16 ≤ 256 by decide⟩

/-- Register-count cap `r ≤ 256` (`r = 16`) for all 7 `Auth` transducers of `authPqMFRedsOf`. -/
theorem authPqMFRedsOf_r_le (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) :
    (authPqMFRedsOf S b hw n F).sig.r ≤ 256 ∧
      (authPqMFRedsOf S b hw n F).shcr.r ≤ 256 ∧
      (authPqMFRedsOf S b hw n F).gdh.r ≤ 256 ∧
      (authPqMFRedsOf S b hw n F).ck.r ≤ 256 ∧
      (authPqMFRedsOf S b hw n F).msgk.r ≤ 256 ∧
      (authPqMFRedsOf S b hw n F).cpa.r ≤ 256 ∧
      (authPqMFRedsOf S b hw n F).int.r ≤ 256 :=
  ⟨show 16 ≤ 256 by decide, show 16 ≤ 256 by decide, show 16 ≤ 256 by decide,
   show 16 ≤ 256 by decide, show 16 ≤ 256 by decide, show 16 ≤ 256 by decide,
   show 16 ≤ 256 by decide⟩

end CanonReductionFamilies

/-! ## 3. Closed `RedGenOK1 35` / `RedGenOK 35` & Tight `256 * descBits ≤ 2 ^ 35` / `2 ^ 38` Closers -/

section TightDescAndRedGen

/-! ### `compLen` & `compReq` invariance between `pqECNatReSampG` and `pqECNatReSamp` -/

theorem compLen_pqECNatReSampG_eq {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (cap : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compLen E (pqECNatReSampG w hw f hI Sr capG) cm =
        compLen E (pqECNatReSamp w hw f hI Sr cap) cm := by
  intro Γ t cm
  unfold compLen
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [compileComp.compLen, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compileComp.compLen, ih1, ih2]; rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [compileComp.compLen, ih]; rfl

theorem compReq_pqECNatReSampG_eq {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (cap : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compReq E (pqECNatReSampG w hw f hI Sr capG) cm =
        compReq E (pqECNatReSamp w hw f hI Sr cap) cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [compReq, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compReq, ih1, ih2]; rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [compReq, ih]; rfl

theorem compLen_pqECNatAuthSigDdhG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t) :
    compLen (pqEMF w) (pqECNatAuthSigDdhG w hw m) cm =
      compLen (pqEMF w) (pqECNatAuthSigDdh w hw cap) cm :=
  compLen_pqECNatReSampG_eq (I := pqAuthSigAndDdhIface) (pqEMF w) w hw (pqBaseSampFn w hw) rfl
    (pqAuthSigDdhQuerySer (w := w) hw) (auSigDdhCapG m) cap cm

theorem compReq_pqECNatAuthSigDdhG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t) :
    compReq (pqEMF w) (pqECNatAuthSigDdhG w hw m) cm =
      compReq (pqEMF w) (pqECNatAuthSigDdh w hw cap) cm :=
  compReq_pqECNatReSampG_eq (I := pqAuthSigAndDdhIface) (pqEMF w) w hw (pqBaseSampFn w hw) rfl
    (pqAuthSigDdhQuerySer (w := w) hw) (auSigDdhCapG m) cap cm

theorem compLen_pqECNatAuthPrimG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t) :
    compLen (pqAuthEMF w) (pqECNatAuthPrimG w hw m) cm =
      compLen (pqAuthEMF w) (pqECNatAuthPrim w hw cap) cm :=
  compLen_pqECNatReSampG_eq (I := pqAuthPrimIface) (pqAuthEMF w) w hw (pqBaseSampFn w hw) rfl
    (pqAuthPrimQuerySer (w := w) hw) (auAuthPrimCapG m) cap cm

theorem compReq_pqECNatAuthPrimG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t) :
    compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw m) cm =
      compReq (pqAuthEMF w) (pqECNatAuthPrim w hw cap) cm :=
  compReq_pqECNatReSampG_eq (I := pqAuthPrimIface) (pqAuthEMF w) w hw (pqBaseSampFn w hw) rfl
    (pqAuthPrimQuerySer (w := w) hw) (auAuthPrimCapG m) cap cm

theorem compLen_pqECNatPrfMkG_eq (w : Nat) (hw6 : 6 ≤ w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) Γ t) :
    compLen (pqAuthEMF w) (pqECNatPrfMkG w hw6 m) cm =
      compLen (pqAuthEMF w) (pqECNatPrfMk w hw6 cap) cm :=
  compLen_pqECNatReSampG_eq (I := pqPrfMkIface) (pqAuthEMF w) w (by omega)
    (pqBaseSampFn w (by omega)) rfl (pqPrfMkQuerySer (w := w) hw6) (auPrfMkCapG m) cap cm

theorem compReq_pqECNatPrfMkG_eq (w : Nat) (hw6 : 6 ≤ w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) Γ t) :
    compReq (pqAuthEMF w) (pqECNatPrfMkG w hw6 m) cm =
      compReq (pqAuthEMF w) (pqECNatPrfMk w hw6 cap) cm :=
  compReq_pqECNatReSampG_eq (I := pqPrfMkIface) (pqAuthEMF w) w (by omega)
    (pqBaseSampFn w (by omega)) rfl (pqPrfMkQuerySer (w := w) hw6) (auPrfMkCapG m) cap cm

theorem compLen_pqECNatPrfHmacG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) Γ t) :
    compLen (pqAuthEMF w) (pqECNatPrfHmacG w hw m) cm =
      compLen (pqAuthEMF w) (pqECNatPrfHmac w hw cap) cm :=
  compLen_pqECNatReSampG_eq (I := pqPrfHmacIface) (pqAuthEMF w) w hw (pqBaseSampFn w hw) rfl
    (pqPrfHmacQuerySer (w := w) hw) (auPrfHmacCapG m) cap cm

theorem compReq_pqECNatPrfHmacG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) Γ t) :
    compReq (pqAuthEMF w) (pqECNatPrfHmacG w hw m) cm =
      compReq (pqAuthEMF w) (pqECNatPrfHmac w hw cap) cm :=
  compReq_pqECNatReSampG_eq (I := pqPrfHmacIface) (pqAuthEMF w) w hw (pqBaseSampFn w hw) rfl
    (pqPrfHmacQuerySer (w := w) hw) (auPrfHmacCapG m) cap cm

/-! ### `KeyInd` `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` under `UnboundedSide` -/

private def dummyECNatK {S : Sig} (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ExtCodeC O I :=
  concreteExtCodeC
    ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩
    ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩

private theorem dummyECNatK_extWC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N₀ : Nat} (hN₀ : 15 ≤ N₀) : ExtWC N₀ (dummyECNatK O I) :=
  concreteExtCodeC_extWC _ _ hN₀
    ⟨fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩
    ⟨fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩

private theorem compileComp_ext_pqECNatG_genW_shift {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    {N₀ N w : Nat} {capG : I.Tag → Nat} (E : ExtCode pqAtomicOps) (wOp : AtomicPureOp → Nat)
    (hw : 64 ≤ w) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hEW : ExtWOp N₀ wOp E) (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      GenW N₀ (compileComp w E (pqECNatReSampG w (by omega) f hI Sr capG) cm)
        (compLen E (pqECNatReSampG w (by omega) f hI Sr capG) cm)
        (compReq E (pqECNatReSampG w (by omega) f hI Sr capG) cm)
        (compLitW cm + compOpW wOp cm +
          compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N)) := by
  have hN15 : 15 ≤ N₀ := by omega
  have hNbig : 512 ≤ N := by omega
  have hDum := dummyECNatK_extWC (O := pqAtomicOps) (I := reSampI I f) hN15
  have hSmpW := atomicSampCodeR_W (I := reSampI I f) (N := N) (w := w)
    (by omega) (by omega) hwc hNbig hI
  have hSmpL := atomicSampCodeR_L64 (I := reSampI I f) (C := 47) hw le_rfl hI
  intro Γ t cm
  induction cm with
  | ret e =>
    exact genW_mono_L (compileExpr_genW_op E hN15 hwN₀ hEW e)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | bind c k ihc ihk =>
    exact genW_mono_L (genW_let hN15 ihc ihk)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | ite b c d ihc ihd =>
    exact genW_mono_L (hDum.ite _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW b) ihc ihd)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | caseOpt e n s ihn ihs =>
    exact genW_mono_L (hDum.caseOpt _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW e) ihn ihs)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | caseSum e l r ihl ihr =>
    exact genW_mono_L (hDum.caseSum _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW e) ihl ihr)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | sample s e =>
    have he := compileExpr_genW_op E hN15 hwN₀ hEW e
    have hs := genW_codePrim_shift hN15 hNN he (hSmpW.1 s)
    have hsl : (atomicSampCodeR w (by omega) hI).lS s ≤ 47 := by have := hSmpL.1 s; omega
    have hmul : (atomicSampCodeR w (by omega) hI).lS s * natFieldBits N ≤ 47 * natFieldBits N :=
      Nat.mul_le_mul_right _ hsl
    exact genW_mono_L hs (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | query g e =>
    have he := compileExpr_genW_op E hN15 hwN₀ hEW e
    have hq := genW_pqNatQuery_shift (by omega) hN15 hwN₀ hNN (hcap g) (querySerReSamp Sr f) g he
    exact genW_mono_L hq (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | iter n e b ih =>
    exact genW_mono_L (hDum.iter n _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW e) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | findM K l p ih =>
    exact genW_mono_L (hDum.findM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | anyM K l p ih =>
    exact genW_mono_L (hDum.anyM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | mapM K l fn ih =>
    exact genW_mono_L (hDum.mapM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | consumeFirstM K l p mk ih =>
    exact genW_mono_L (hDum.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l) ih
      (compileExpr_genW_op E hN15 hwN₀ hEW mk))
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | foldM K l z fn ih =>
    exact genW_mono_L (hDum.foldM K _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l)
      (compileExpr_genW_op E hN15 hwN₀ hEW z) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)

theorem compileComp_pqECNatG_genW_shift {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    {N₀ N w : Nat} {capG : I.Tag → Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t) :
    GenW N₀ (compileComp w (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm)
      (compLen (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm)
      (compReq (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm)
      (compLitW cm + compOpW pqOpW1954 cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N)) :=
  compileComp_ext_pqECNatG_genW_shift (pqEMF w) pqOpW1954 hw hN₀ hwN₀ hNN
    (pqEMF_extWOp_1954 w hw hw192 (by omega) hwN₀) hwc hcap f hI Sr cm

theorem compilePhase_pqECNatG_bits_shift {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    {N₀ N w cP Wpc dstMax : Nat} {capG : I.Tag → Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    {pc : PhaseCode} (hpc : NatPhaseOK N₀ cP Wpc dstMax pc)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hd : dstMax + compReq (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm ≤ N₀)
    (hl : cP + compLen (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm ≤ N₀) :
    ramProgramBits (compilePhase w (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm) ≤
      12 + natFieldBits (N₀ + cP + 1) +
        (cP + compLen (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm + 1) *
          (44 + natFieldBits N₀) +
        Wpc + compLitW cm + compOpW pqOpW1954 cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) := by
  have hN15 : 15 ≤ N₀ := by omega
  have hd' : pc.dst + compReq (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm ≤ N₀ := by
    have := hpc.dst_le; omega
  have hl' : pc.pre.length + compLen (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm ≤ N₀ := by
    have := hpc.len_le; omega
  obtain ⟨gLen, gW⟩ :=
    compileComp_pqECNatG_genW_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr cm
      pc.offs pc.dst pc.pre.length hpc.offs_le hd' hl'
  have hplen :
      (compilePhase w (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm).length ≤
        cP + compLen (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm + 1 := by
    rw [compilePhase_length, gLen]; have := hpc.len_le; omega
  have hplenN :
      (compilePhase w (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm).length ≤
        N₀ + cP + 1 := by
    rw [compilePhase_length, gLen]; have := hpc.len_le; omega
  have hlenBits := natFieldBits_mono hplenN
  have hmul := Nat.mul_le_mul_right (44 + natFieldBits N₀) hplen
  have hh : wideBits N₀ (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := pc.ptr.isLt
    have hq : pc.len.val < 16 := pc.len.isLt
    unfold wideBits
    have hfm : fmax (RAMInstr.halt pc.ptr pc.len) ≤ N₀ := by simp only [fmax]; omega
    simp only [hfm, ite_true]
  have h0 : wideSum N₀ ([] : List (RAMInstr numRegs)) = 0 := rfl
  have hwPC := hpc.wide_le
  have hwTot :
      wideSum N₀ (compilePhase w (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm) ≤
        Wpc + compLitW cm + compOpW pqOpW1954 cm +
          compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; omega
  have hprog := ramProgramBits_le_44_wide hN15
    (compilePhase w (pqEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm)
  omega

theorem wideBits_const20_le_388 (r : Fin numRegs) {v : Nat} (hv : v ≤ 2 ^ 192) :
    wideBits (2 ^ 20) (.const r v) ≤ 388 := by
  have hr : r.val < 16 := r.isLt
  have hlt : fmax (RAMInstr.const r v) < 2 ^ 193 := by simp only [fmax]; omega
  exact le_trans (Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_le (2 ^ 20) (.const r v))
    (natFieldBits_le_of_lt_two_pow hlt)

theorem natInitPC_phaseOK20 {w FB HB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192)
    (hdst : dst ≤ 860000) (hlB : lB ≤ 900000)
    {Xt At : Ty pqAtomicSig}
    (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true) (hkX : layMaxK LX ≤ 2 ^ 20)
    (hdX : layPhaseDesLen LX ≤ 5000)
    (SA : NSerI w (sEnc (S := pqAtomicSig)) regLen At [])
    (hsA : SA.len ≤ 5000) (hspA : ∀ o, o + SA.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SA.code o)) :
    NatPhaseOK (2 ^ 20) 12000 776 dst
      (natInitPC (by omega) FB HB room xMax lB tD tS LX hLX SA dst) := by
  obtain ⟨_, hwS, hoffs⟩ := natInitPC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB HB room xMax lB tD tS LX hLX hnX hkX SA
    (by omega) hspA (by omega)
  have hbH := wideBits_const20_le_388 regHp hHB
  have hbF := wideBits_const20_le_388 regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

theorem natHandlePC_phaseOK20 {w FB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192)
    (hdst : dst ≤ 860000) (hlB : lB ≤ 900000)
    {Qt Rt : Ty pqAtomicSig}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true) (hkQ : layMaxK LQ ≤ 2 ^ 20)
    (hdQ : layPhaseDesLen LQ ≤ 7100)
    (SR : NSerI w (sEnc (S := pqAtomicSig)) regLen Rt [])
    (hsR : SR.len ≤ 3600) (hspR : ∀ o, o + SR.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SR.code o)) :
    NatPhaseOK (2 ^ 20) 12000 388 dst
      (natHandlePC (by omega) FB room xMax lB tD tS LQ hLQ SR dst) := by
  obtain ⟨_, hwS, hoffs⟩ := natHandlePC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB room xMax lB tD tS LQ hLQ hnQ hkQ SR
    (by omega) hspR (by omega)
  have hbF := wideBits_const20_le_388 regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

theorem natFinishPC_phaseOK20 {w FB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192)
    (hdst : dst ≤ 860000) (hlB : lB ≤ 900000)
    {Bt Ot : Ty pqAtomicSig}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true) (hkB : layMaxK LB ≤ 2 ^ 20)
    (hdB : layPhaseDesLen LB ≤ 5000)
    (SO : NSerI w (sEnc (S := pqAtomicSig)) regLen Ot [])
    (hsO : SO.len ≤ 5000) (hspO : ∀ o, o + SO.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SO.code o)) :
    NatPhaseOK (2 ^ 20) 12000 388 dst
      (natFinishPC (by omega) FB room xMax lB tD tS LB hLB SO dst) := by
  obtain ⟨_, hwS, hoffs⟩ := natFinishPC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB room xMax lB tD tS LB hLB hnB hkB SO
    (by omega) hspO (by omega)
  have hbF := wideBits_const20_le_388 regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

private theorem natCdPC_phaseOK20 {w FB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192)
    (hdst : dst ≤ 860000) (hlB : lB ≤ 610000)
    {Bt Ct : Ty pqAtomicSig}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true) (hkB : layMaxK LB ≤ 2 ^ 20)
    (hdB : layPhaseDesLen LB ≤ 5000)
    (SC : NSerI w (sEnc (S := pqAtomicSig)) regLen Ct [])
    (hsC : SC.len ≤ 5000) (hspC : ∀ o, o + SC.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SC.code o)) :
    NatPhaseOK (2 ^ 20) 12000 388 dst
      (natCdPC (by omega) FB room xMax lB tD tS LB hLB SC dst) := by
  obtain ⟨_, hwS, hoffs⟩ := natCdPC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB room xMax lB tD tS LB hLB hnB hkB SC
    (by omega) hspC (by omega)
  have hbF := wideBits_const20_le_388 regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

private theorem natResPC_phaseOK20 {w FB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192)
    (hdst : dst ≤ 860000) (hlB : lB ≤ 610000)
    {Yt Rt : Ty pqAtomicSig}
    (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true) (hkY : layMaxK LY ≤ 2 ^ 20)
    (hdY : layPhaseDesLen LY ≤ 5000)
    (SR : NSerI w (sEnc (S := pqAtomicSig)) regLen Rt [])
    (hsR : SR.len ≤ 3600) (hspR : ∀ o, o + SR.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SR.code o)) :
    NatPhaseOK (2 ^ 20) 12000 388 dst
      (natResPC (by omega) FB room xMax lB tD tS LY hLY SR dst) := by
  obtain ⟨_, hwS, hoffs⟩ := natResPC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB room xMax lB tD tS LY hLY hnY hkY SR
    (by omega) hspR (by omega)
  have hbF := wideBits_const20_le_388 regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

private theorem natFin2PC_phaseOK20 {w FB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192)
    (hdst : dst ≤ 860000) (hlB : lB ≤ 610000)
    {Bt Yt Ot : Ty pqAtomicSig}
    (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true)
    (hkBY : layMaxK LBY ≤ 2 ^ 20) (hdBY : layPhaseDesLen LBY ≤ 5000)
    (SO : NSerI w (sEnc (S := pqAtomicSig)) regLen Ot [])
    (hsO : SO.len ≤ 5000) (hspO : ∀ o, o + SO.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SO.code o)) :
    NatPhaseOK (2 ^ 20) 12000 388 dst
      (natFin2PC (by omega) FB room xMax lB tD tS LBY hLBY SO dst) := by
  obtain ⟨_, hwS, hoffs⟩ := natFin2PC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB room xMax lB tD tS LBY hLBY hnBY hkBY SO
    (by omega) hspO (by omega)
  have hbF := wideBits_const20_le_388 regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

private theorem natPrePC_phaseOK20 {w FB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192)
    (hdst : dst ≤ 860000) (hlB : lB ≤ 610000)
    {Qt Rt Ct : Ty pqAtomicSig}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true) (hkQ : layMaxK LQ ≤ 2 ^ 20)
    (hdQ : layPhaseDesLen LQ ≤ 7100)
    (rSer : NSerI w (sEnc (S := pqAtomicSig)) regLen Rt [true])
    (chSer : NSerI w (sEnc (S := pqAtomicSig)) regLen Ct [true])
    (hsR : rSer.len ≤ 3600) (hsC : chSer.len ≤ 200)
    (hspR : ∀ o, o + rSer.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (rSer.code o))
    (hspC : ∀ o, o + chSer.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (chSer.code o)) :
    NatPhaseOK (2 ^ 20) 12000 388 dst
      (natPrePC (by omega) FB room xMax lB tD tS LQ hLQ rSer chSer dst) := by
  have hps : (preSumSer rSer chSer).len = 1 + (1 + ((12 + chSer.len) + 2 + (12 + rSer.len))) := rfl
  obtain ⟨_, hwS, hoffs⟩ := natPrePC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB room xMax lB tD tS LQ hLQ hnQ hkQ rSer chSer
    (by omega) hspR hspC (by omega)
  have hbF := wideBits_const20_le_388 regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

private theorem add_req_le_20 {d r M : Nat} (hd : d ≤ 860000) (hr : r ≤ M) (hM : M ≤ 181000) :
    d + r ≤ 2 ^ 20 := by omega

private theorem add_len_le_20 {cP l S : Nat} (hcP : cP ≤ 12000) (hl : l ≤ S) (hS : S ≤ 905000) :
    cP + l ≤ 2 ^ 20 := by omega

private theorem sum3_le {a1 a2 a3 b1 b2 b3 B : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (hB : b1 + b2 + b3 ≤ B) :
    a1 + a2 + a3 ≤ B := by omega

private theorem sum6_le {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 B : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6)
    (hB : b1 + b2 + b3 + b4 + b5 + b6 ≤ B) :
    a1 + a2 + a3 + a4 + a5 + a6 ≤ B := by omega

private theorem lit3_le_185 {w1 w2 w3 s1 s2 s3 sz n1 n2 n3 : Nat}
    (h1 : w1 ≤ 2 * s1 + 2 * n1) (h2 : w2 ≤ 2 * s2 + 2 * n2) (h3 : w3 ≤ 2 * s3 + 2 * n3)
    (hszEq : s1 + s2 + s3 = sz) (hsz : sz ≤ 18500000) (hn : n1 + n2 + n3 ≤ 25000) :
    w1 + w2 + w3 ≤ 2 * 18500000 + 2 * 25000 := by omega

private theorem lit6_le_185 {w1 w2 w3 w4 w5 w6 s1 s2 s3 s4 s5 s6 sz n1 n2 n3 n4 n5 n6 : Nat}
    (h1 : w1 ≤ 2 * s1 + 2 * n1) (h2 : w2 ≤ 2 * s2 + 2 * n2) (h3 : w3 ≤ 2 * s3 + 2 * n3)
    (h4 : w4 ≤ 2 * s4 + 2 * n4) (h5 : w5 ≤ 2 * s5 + 2 * n5) (h6 : w6 ≤ 2 * s6 + 2 * n6)
    (hszEq : s1 + s2 + s3 + s4 + s5 + s6 = sz) (hsz : sz ≤ 18500000)
    (hn : n1 + n2 + n3 + n4 + n5 + n6 ≤ 40000) :
    w1 + w2 + w3 + w4 + w5 + w6 ≤ 2 * 18500000 + 2 * 40000 := by omega

private theorem close_1stage_35_185 {d cP W L Lit Op Smp Qry : Nat}
    (hcP : cP ≤ 12000) (hW : W ≤ 1000000) (hL : L ≤ 640000)
    (hLit : Lit ≤ 2 * 18500000 + 2 * 25000) (hOp : Op ≤ 1750000)
    (hSmp : Smp ≤ 85) (hQry : Qry ≤ 280)
    (hd : d ≤ 3 * (12 + 44 + (cP + 1) * 88) + W + L * 88 + Lit + Op +
      Smp * (47 * 386) + Qry * (5 * 386)) :
    d ≤ 2 ^ 27 ∧ 256 * d ≤ 2 ^ 35 := by omega

private theorem close_2stage_35_185 {d cP W L Lit Op Smp Qry : Nat}
    (hcP : cP ≤ 12000) (hW : W ≤ 1000000) (hL : L ≤ 905000)
    (hLit : Lit ≤ 2 * 18500000 + 2 * 40000) (hOp : Op ≤ 2200000)
    (hSmp : Smp ≤ 125) (hQry : Qry ≤ 345)
    (hd : d ≤ 6 * (12 + 44 + (cP + 1) * 88) + W + L * 88 + Lit + Op +
      Smp * (47 * 386) + Qry * (5 * 386)) :
    d ≤ 2 ^ 27 ∧ 256 * d ≤ 2 ^ 35 := by omega

private theorem canonSigDdhG_descBits_35_of_ksb {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    {w : Nat} (m : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) (h8 : 8 ≤ 4 * m) (hcap : 4 * m ≤ 2 ^ 20)
    (R0 : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn .unit .bool out)
    (rc : RedCode) (ks : List Nat)
    (hpcI : NatPhaseOK (2 ^ 20) 12000 776 3 rc.init)
    (hpcS : NatPhaseOK (2 ^ 20) 12000 388 3 rc.step)
    (hpcF : NatPhaseOK (2 ^ 20) 12000 388 3 rc.fin)
    {K1 K2 K3 : KStats}
    (hk1 : compKSB K1 R0.init = true)
    (hk2 : compKSB K2 R0.handle = true)
    (hk3 : compKSB K3 R0.finish = true)
    (hSz : R0.size ≤ 18500000)
    (hReq1 : 7 * (K1.nodes + 12 * K1.qrys) ≤ 181000)
    (hReq2 : 7 * (K2.nodes + 12 * K2.qrys) ≤ 181000)
    (hReq3 : 7 * (K3.nodes + 12 * K3.qrys) ≤ 181000)
    (hLenTot : (K1.len + 623 * K1.qrys) + (K2.len + 623 * K2.qrys) +
      (K3.len + 623 * K3.qrys) ≤ 640000)
    (hNodTot : K1.nodes + K2.nodes + K3.nodes ≤ 25000)
    (hOpTot : (K1.opW + 1954 * K1.qrys) + (K2.opW + 1954 * K2.qrys) +
      (K3.opW + 1954 * K3.qrys) ≤ 1750000)
    (hSmpTot : K1.samps + K2.samps + K3.samps ≤ 85)
    (hQryTot : K1.qrys + K2.qrys + K3.qrys ≤ 280) :
    let EC := pqECNatAuthSigDdhG w (by omega) m
    let R := reSampR (pqBaseSampFn w (by omega))
      (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR R0))
    (withKindFuels (compileRedB 35 w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 27 ∧
      256 * (withKindFuels (compileRedB 35 w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 35 := by
  intro EC R
  have hw0 : 0 < w := by omega
  let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw0
  let Sr := pqAuthSigDdhQuerySer (w := w) hw0
  obtain ⟨hN₀, hwN₀, hNN, _, hnfbN⟩ :=
    wordCap_bounds_of_w64 hw hw192 (fits_of_le_two_pow_20 (c := 4 * m) hw hcap).1
  have hcapG : ∀ g, auSigDdhCapG m g ≤ wordCap w := fun g =>
    le_trans (auSigDdhCapG_le h8 g) (le_trans hcap hNN)
  have phaseStats : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) {K : KStats}, compKSB K c = true →
      let cm := reSampC f (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c))
      compLen (pqEMF w) EC cm ≤ K.len + 623 * K.qrys ∧
        compReq (pqEMF w) EC cm ≤ 7 * (K.nodes + 12 * K.qrys) ∧
        compLitW cm ≤ 2 * c.size + 2 * K.nodes ∧
        compOpW pqOpW1954 cm ≤ K.opW + 1954 * K.qrys ∧
        compSamps cm ≤ K.samps ∧ compQueries cm ≤ K.qrys := by
    intro Γ t c K hc cm
    obtain ⟨hN, hL, hS, hQ, hO⟩ := compKS_bounds_of_ksb hc
    obtain ⟨cN, cL, cS, cQ, cW, cO⟩ := canonKiSigDdh_bounds tightWidths c
    have hl0 := compLen_pqECNatReSamp_le (cap := 0) hw f rfl Sr cm
    have hr0 := compReq_pqECNatReSamp_le_nodes (cap := 0) hw f rfl Sr cm
    have hl : compLen (pqEMF w) EC cm ≤ pqTightCompLen cm + 420 * compQueries cm := by
      have heq := compLen_pqECNatReSampG_eq (pqEMF w) w hw0 f rfl Sr (auSigDdhCapG m) 0 cm
      exact le_trans (Nat.le_of_eq heq) hl0
    have hr : compReq (pqEMF w) EC cm ≤ 7 * compNodes cm := by
      have heq := compReq_pqECNatReSampG_eq (pqEMF w) w hw0 f rfl Sr (auSigDdhCapG m) 0 cm
      exact le_trans (Nat.le_of_eq heq) hr0
    have hlit := compLitW_le_two_size_nodes c
    have rN := compNodes_reSampC f (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c))
    have rL := pqTightCompLen_reSampC f (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c))
    have rS := compSamps_reSampC f (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c))
    have rQ := compQueries_reSampC f (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c))
    have rW := compLitW_reSampC f (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c))
    have rO := compOpW_reSampC pqOpW1954 f (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c))
    have hcO' : compOpW pqOpW1954 (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c)) ≤
        compOpW pqOpW1954 c + 1954 * compQueries c := cO
    have hhO' : compOpW pqOpW1954 c ≤ K.opW := hO
    dsimp only [cm] at hl hr rN rL rS rQ rW rO ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨l1, r1, w1, o1, s1, q1⟩ := phaseStats R0.init hk1
  obtain ⟨l2, r2, w2, o2, s2, q2⟩ := phaseStats R0.handle hk2
  obtain ⟨l3, r3, w3, o3, s3, q3⟩ := phaseStats R0.finish hk3
  have hlSum : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle +
      compLen (pqEMF w) EC R.finish ≤ 640000 := sum3_le l1 l2 l3 hLenTot
  have h12 : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle ≤ 640000 :=
    le_trans (Nat.le_add_right _ _) hlSum
  have p1 := compilePhase_pqECNatG_bits_shift hw hw192 hN₀ hwN₀ hNN le_rfl hcapG f rfl Sr hpcI
    R.init (add_req_le_20 (by decide) r1 hReq1)
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_right _ _) h12) (by decide))
  have p2 := compilePhase_pqECNatG_bits_shift hw hw192 hN₀ hwN₀ hNN le_rfl hcapG f rfl Sr hpcS
    R.handle (add_req_le_20 (by decide) r2 hReq2)
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_left _ _) h12) (by decide))
  have p3 := compilePhase_pqECNatG_bits_shift hw hw192 hN₀ hwN₀ hNN le_rfl hcapG f rfl Sr hpcF
    R.finish (add_req_le_20 (by decide) r3 hReq3)
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_left _ _) hlSum) (by decide))
  have hnfb21 : natFieldBits (2 ^ 20 + 12000 + 1) ≤ 44 :=
    natFieldBits_le_of_lt_two_pow (k := 21) (by decide)
  have hnfb20 : 44 + natFieldBits (2 ^ 20) ≤ 88 := by have := natFieldBits_two_pow_20_le; omega
  have hm1 := Nat.mul_le_mul_left (12000 + compLen (pqEMF w) EC R.init + 1) hnfb20
  have hm2 := Nat.mul_le_mul_left (12000 + compLen (pqEMF w) EC R.handle + 1) hnfb20
  have hm3 := Nat.mul_le_mul_left (12000 + compLen (pqEMF w) EC R.finish + 1) hnfb20
  have hsM1 := Nat.mul_le_mul_left (compSamps R.init) (Nat.mul_le_mul_left 47 hnfbN)
  have hsM2 := Nat.mul_le_mul_left (compSamps R.handle) (Nat.mul_le_mul_left 47 hnfbN)
  have hsM3 := Nat.mul_le_mul_left (compSamps R.finish) (Nat.mul_le_mul_left 47 hnfbN)
  have hqM1 := Nat.mul_le_mul_left (compQueries R.init) (Nat.mul_le_mul_left 5 hnfbN)
  have hqM2 := Nat.mul_le_mul_left (compQueries R.handle) (Nat.mul_le_mul_left 5 hnfbN)
  have hqM3 := Nat.mul_le_mul_left (compQueries R.finish) (Nat.mul_le_mul_left 5 hnfbN)
  have hMain : (withKindFuels (compileRedB 35 w (pqEMF w) EC R rc) ks).descBits ≤
      3 * (12 + 44 + (12000 + 1) * 88) + (776 + 388 + 388) +
        (compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle +
          compLen (pqEMF w) EC R.finish) * 88 +
        (compLitW R.init + compLitW R.handle + compLitW R.finish) +
        (compOpW pqOpW1954 R.init + compOpW pqOpW1954 R.handle + compOpW pqOpW1954 R.finish) +
        (compSamps R.init + compSamps R.handle + compSamps R.finish) * (47 * 386) +
        (compQueries R.init + compQueries R.handle + compQueries R.finish) * (5 * 386) := by
    change ramProgramBits (compilePhase w (pqEMF w) EC rc.init R.init) +
        ramProgramBits (compilePhase w (pqEMF w) EC rc.step R.handle) +
        ramProgramBits (compilePhase w (pqEMF w) EC rc.fin R.finish) ≤ _
    have p1' : ramProgramBits (compilePhase w (pqEMF w) EC rc.init R.init) ≤
        12 + natFieldBits (2 ^ 20 + 12000 + 1) +
          (12000 + compLen (pqEMF w) EC R.init + 1) * (44 + natFieldBits (2 ^ 20)) +
          776 + compLitW R.init + compOpW pqOpW1954 R.init +
          compSamps R.init * (47 * natFieldBits (wordCap w)) +
          compQueries R.init * (5 * natFieldBits (wordCap w)) := p1
    have p2' : ramProgramBits (compilePhase w (pqEMF w) EC rc.step R.handle) ≤
        12 + natFieldBits (2 ^ 20 + 12000 + 1) +
          (12000 + compLen (pqEMF w) EC R.handle + 1) * (44 + natFieldBits (2 ^ 20)) +
          388 + compLitW R.handle + compOpW pqOpW1954 R.handle +
          compSamps R.handle * (47 * natFieldBits (wordCap w)) +
          compQueries R.handle * (5 * natFieldBits (wordCap w)) := p2
    have p3' : ramProgramBits (compilePhase w (pqEMF w) EC rc.fin R.finish) ≤
        12 + natFieldBits (2 ^ 20 + 12000 + 1) +
          (12000 + compLen (pqEMF w) EC R.finish + 1) * (44 + natFieldBits (2 ^ 20)) +
          388 + compLitW R.finish + compOpW pqOpW1954 R.finish +
          compSamps R.finish * (47 * natFieldBits (wordCap w)) +
          compQueries R.finish * (5 * natFieldBits (wordCap w)) := p3
    have hDistL : (12000 + compLen (pqEMF w) EC R.init + 1) * 88 +
        (12000 + compLen (pqEMF w) EC R.handle + 1) * 88 +
        (12000 + compLen (pqEMF w) EC R.finish + 1) * 88 =
      3 * ((12000 + 1) * 88) +
        (compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle +
          compLen (pqEMF w) EC R.finish) * 88 := by ring
    have hDistS : compSamps R.init * (47 * 386) + compSamps R.handle * (47 * 386) +
        compSamps R.finish * (47 * 386) =
      (compSamps R.init + compSamps R.handle + compSamps R.finish) * (47 * 386) := by ring
    have hDistQ : compQueries R.init * (5 * 386) + compQueries R.handle * (5 * 386) +
        compQueries R.finish * (5 * 386) =
      (compQueries R.init + compQueries R.handle + compQueries R.finish) * (5 * 386) := by ring
    omega
  exact close_1stage_35_185 le_rfl (by decide) hlSum
    (lit3_le_185 w1 w2 w3 rfl hSz hNodTot)
    (sum3_le o1 o2 o3 hOpTot)
    (sum3_le s1 s2 s3 hSmpTot)
    (sum3_le q1 q2 q3 hQryTot)
    hMain

theorem red_size_le_18500000 {S : Setup} {b : QueryBudget} {sz : Nat}
    (hB : bits (stepCostBudget S b) ≤ 408)
    (hSz : sz ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 52) :
    sz ≤ 18500000 := by
  have hr : reductionSizeBudget = 2 ^ 24 := rfl
  omega

/-- **1. `keyIndPqMFRedsOf.sig` tight `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35`** under
`UnboundedSide S b w n` (for arbitrary `F : KeyIndNatFuels`). -/
theorem keyIndPqMFRedsOf_sig_desc_le_35 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 35 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hw8 : 8 ≤ w := by have := hs.1.1; omega
  obtain ⟨hl1, -, hl2, -, hl3, -⟩ := canonKiSig_phase_bounds S b (cap := 0) hs.1.1
  have hl1' : compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (canonKiSigR S b w hw0).init ≤ 2800 :=
    le_trans (Nat.le_of_eq
      (compLen_pqECNatAuthSigDdhG_eq w hw0 (2 ^ 15) 0 (canonKiSigR S b w hw0).init)) hl1
  have hl2' : compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (canonKiSigR S b w hw0).handle ≤ 610000 :=
    le_trans (Nat.le_of_eq
      (compLen_pqECNatAuthSigDdhG_eq w hw0 (2 ^ 15) 0 (canonKiSigR S b w hw0).handle)) hl2
  have hl3' : compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (canonKiSigR S b w hw0).finish ≤ 500 :=
    le_trans (Nat.le_of_eq
      (compLen_pqECNatAuthSigDdhG_eq w hw0 (2 ^ 15) 0 (canonKiSigR S b w hw0).finish)) hl3
  exact canonSigDdhG_descBits_35_of_ksb (2 ^ 15) hs.1.1 hs.1.2 (by decide) (by decide)
    (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)) (canonKiSigNatRCG S b hs.1.1 n F) F.sigKs
    (natInitPC_phaseOK20 hs.1.1 hs.1.2 hFB hHB (by decide) (le_trans hl1' (by decide))
      (pbPqLay 32) (layW_pb hw8 32) rfl (by decide)
      (by rw [pbPqLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []))
    (natHandlePC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl2' (by decide))
      (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndQLay_noList S)
      (by rw [keyIndQLay_layMaxK]; decide) (keyIndQLay_phaseDesLen_le S)
      (keyIndRSer w []) (le_trans (keyIndRSer_root_len_le w) (by decide)) (sp_keyIndRSer []))
    (natFinishPC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl3' (by decide))
      boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (pbPairSer w 1569 64 []) (by rw [pbPairSer_root_len]; decide) (sp_pbPairSer 1569 64 []))
    (compKSB_clampPhase1 (sigH_init_ksb S b)) (sigH_handle_ksb S b) (sigH_finish_ksb S b)
    (red_size_le_18500000 (bits_stepCostBudget_le_408_of_unboundedSide hs)
      (by have h0 := size_clampIn1_le (sigKeyInd1KeyKindAtomicProgH S b)
          have h1 := sigKeyInd1KeyKindAtomicProgH_size_le S b
          dsimp only [clampExprSize] at h0; omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **2. `keyIndPqMFRedsOf.gdh` tight `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35`** under
`UnboundedSide S b w n` (for arbitrary `F : KeyIndNatFuels`). -/
theorem keyIndPqMFRedsOf_gdh_desc_le_35 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 35 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hw8 : 8 ≤ w := by have := hs.1.1; omega
  obtain ⟨hl1, -, hl2, -, hl3, -⟩ := canonKiGdh_phase_bounds S b (cap := 0) hs.1.1
  have hl1' : compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (canonKiGdhR S b w hw0).init ≤ 10500 :=
    le_trans (Nat.le_of_eq
      (compLen_pqECNatAuthSigDdhG_eq w hw0 (2 ^ 15) 0 (canonKiGdhR S b w hw0).init)) hl1
  have hl2' : compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (canonKiGdhR S b w hw0).handle ≤ 610000 :=
    le_trans (Nat.le_of_eq
      (compLen_pqECNatAuthSigDdhG_eq w hw0 (2 ^ 15) 0 (canonKiGdhR S b w hw0).handle)) hl2
  have hl3' : compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (canonKiGdhR S b w hw0).finish ≤ 20000 :=
    le_trans (Nat.le_of_eq
      (compLen_pqECNatAuthSigDdhG_eq w hw0 (2 ^ 15) 0 (canonKiGdhR S b w hw0).finish)) hl3
  exact canonSigDdhG_descBits_35_of_ksb (2 ^ 15) hs.1.1 hs.1.2 (by decide) (by decide)
    (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)) (canonKiGdhNatRCG S b hs.1.1 n F) F.gdhKs
    (natInitPC_phaseOK20 hs.1.1 hs.1.2 hFB hHB (by decide) (le_trans hl1' (by decide))
      (pbPairLay 32 32) (layW_pbPair hw8 32 32) rfl (by decide)
      (by rw [pbPairLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []))
    (natHandlePC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl2' (by decide))
      (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndQLay_noList S)
      (by rw [keyIndQLay_layMaxK]; decide) (keyIndQLay_phaseDesLen_le S)
      (keyIndRSer w []) (le_trans (keyIndRSer_root_len_le w) (by decide)) (sp_keyIndRSer []))
    (natFinishPC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl3' (by decide))
      boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (pbSer w 32 []) (by rw [pbSer_len]; decide) (sp_pbSer 32 []))
    (compKSB_clampPhase1 (gdhH_init_ksb S b)) (gdhH_handle_ksb S b) (gdhH_finish_ksb S b)
    (red_size_le_18500000 (bits_stepCostBudget_le_408_of_unboundedSide hs)
      (by have h0 := size_clampIn1_le (fgKeyInd1KeyGapDhKindAtomicProgH S b)
          have h1 := fgKeyInd1KeyGapDhKindAtomicProgH_size_le S b
          dsimp only [clampExprSize] at h0; omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **3. `keyIndPqMFRedsOf.shcr` (hoisted `canonKiShcrHR2`) tight `descBits ≤ 2 ^ 27 ∧
256 * descBits ≤ 2 ^ 35`** under `UnboundedSide S b w n` (for arbitrary `F : KeyIndNatFuels`). -/
theorem keyIndPqMFRedsOf_shcr_desc_le_35 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsOf S b hs.1.1 n F).shcr.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsOf S b hs.1.1 n F).shcr.descBits ≤ 2 ^ 35 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hw8 : 8 ≤ w := by have := hs.1.1; omega
  have hcap := (fits_of_le_two_pow_20 (c := keyIndAnsCap) hs.1.1 (by decide)).1
  obtain ⟨hl1, -, hl2, -, hl3, -, hl4, -, hl5, -, hl6, -⟩ :=
    canonKiShcrH_phase_bounds S b (cap := keyIndAnsCap) hs.1.1
  let f : SampFn pqAuthPrimIface := pqBaseSampFn w hw0
  let Sr := pqAuthPrimQuerySer (w := w) hw0
  let H := shcrKeyInd1KeyKindAtomicProgH S b
  let R0 := clampIn2 H
  let R := canonKiShcrHR2 S b w hw0
  let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
  have hk10 : compKSB ⟨200, 2000, 5, 0, 12000⟩ H.init = true := shcrK_init_ksb S b
  have hk1 := compKSB_clampPhase1 hk10
  have hk4 := compKSB_clampPhase3 (shcrKH_resume_ksb S b)
  have hk6 := compKSB_clampPhase3 (shcrKH_finish_ksb S b)
  have phaseStats : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t) {K : KStats}, compKSB K c = true →
      let cm := reSampC f (canonAuthPrimC tightWidths (pqPrimToAuthC c))
      compLen (pqEMF w) EC cm ≤ K.len + 623 * K.qrys ∧
        compReq (pqEMF w) EC cm ≤ 7 * (K.nodes + 12 * K.qrys) ∧
        compLitW cm ≤ 2 * c.size + 2 * K.nodes ∧
        compOpW pqOpW1954 cm ≤ K.opW + 1954 * K.qrys ∧
        compSamps cm ≤ K.samps ∧ compQueries cm ≤ K.qrys := by
    intro Γ t c K hc cm
    obtain ⟨hN, hL, hS, hQ, hO⟩ := compKS_bounds_of_ksb hc
    obtain ⟨cN, cL, cS, cQ, cW, cO⟩ := canonKiPrim_bounds tightWidths c
    have hl : compLen (pqEMF w) EC cm ≤ pqTightCompLen cm + 420 * compQueries cm :=
      compLen_pqECNatReSamp_le (cap := keyIndAnsCap) hs.1.1 f rfl Sr cm
    have hr : compReq (pqEMF w) EC cm ≤ 7 * compNodes cm :=
      compReq_pqECNatReSamp_le_nodes (cap := keyIndAnsCap) hs.1.1 f rfl Sr cm
    have hlit := compLitW_le_two_size_nodes c
    have rN := compNodes_reSampC f (canonAuthPrimC tightWidths (pqPrimToAuthC c))
    have rL := pqTightCompLen_reSampC f (canonAuthPrimC tightWidths (pqPrimToAuthC c))
    have rS := compSamps_reSampC f (canonAuthPrimC tightWidths (pqPrimToAuthC c))
    have rQ := compQueries_reSampC f (canonAuthPrimC tightWidths (pqPrimToAuthC c))
    have rW := compLitW_reSampC f (canonAuthPrimC tightWidths (pqPrimToAuthC c))
    have rO := compOpW_reSampC pqOpW1954 f (canonAuthPrimC tightWidths (pqPrimToAuthC c))
    have hcO' : compOpW pqOpW1954 (canonAuthPrimC tightWidths (pqPrimToAuthC c)) ≤
        compOpW pqOpW1954 c + 1954 * compQueries c := cO
    have hhO' : compOpW pqOpW1954 c ≤ K.opW := hO
    dsimp only [cm] at hl hr rN rL rS rQ rW rO ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨l1, r1, w1, o1, s1, q1⟩ := phaseStats R0.init hk1
  obtain ⟨l2, r2, w2, o2, s2, q2⟩ := phaseStats R0.handlePre (shcrKH_handlePre_ksb S b)
  obtain ⟨l3, r3, w3, o3, s3, q3⟩ := phaseStats R0.chDone (shcrKH_chDone_ksb S b)
  obtain ⟨l4, r4, w4, o4, s4, q4⟩ := phaseStats R0.resume hk4
  obtain ⟨l5, r5, w5, o5, s5, q5⟩ := phaseStats R0.handlePost (shcrKH_handlePost_ksb S b)
  obtain ⟨l6, r6, w6, o6, s6, q6⟩ := phaseStats R0.finish hk6
  have hlSum : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handlePre +
      compLen (pqEMF w) EC R.chDone + compLen (pqEMF w) EC R.resume +
      compLen (pqEMF w) EC R.handlePost + compLen (pqEMF w) EC R.finish ≤ 905000 :=
    sum6_le l1 l2 l3 l4 l5 l6 (by decide)
  have h15 : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handlePre +
      compLen (pqEMF w) EC R.chDone + compLen (pqEMF w) EC R.resume +
      compLen (pqEMF w) EC R.handlePost ≤ 905000 := le_trans (Nat.le_add_right _ _) hlSum
  have h14 : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handlePre +
      compLen (pqEMF w) EC R.chDone + compLen (pqEMF w) EC R.resume ≤ 905000 :=
    le_trans (Nat.le_add_right _ _) h15
  have h13 : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handlePre +
      compLen (pqEMF w) EC R.chDone ≤ 905000 := le_trans (Nat.le_add_right _ _) h14
  have h12 : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handlePre ≤ 905000 :=
    le_trans (Nat.le_add_right _ _) h13
  have hMain := compileRed2B_pqECNat_descBits_le 35 hs.1.1 hs.1.2 hcap (le_rfl : 12000 ≤ 12000)
    f rfl Sr R (canonKiShcrHNatRC2Of S b hs.1.1 n F) F.shcrKsPre F.shcrKsPost
    (natInitPC_phaseOK20 hs.1.1 hs.1.2 hFB hHB (by decide) (le_trans hl1 (by decide))
      (pbPairLay 1568 3168) (layW_pbPair hw8 1568 3168) rfl (by decide)
      (by rw [pbPairLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []))
    (natPrePC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl2 (by decide))
      (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndQLay_noList S)
      (by rw [keyIndQLay_layMaxK]; decide) (keyIndQLay_phaseDesLen_le S)
      (keyIndRSer w [true]) (pbSer w 1568 [true])
      (le_trans (keyIndRSer_pre_len_le w) (by decide)) (by rw [pbSer_len]; decide)
      (sp_keyIndRSer [true]) (sp_pbSer 1568 [true]))
    (natCdPC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl3 (by decide))
      boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 []))
    (natResPC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl4 (by decide))
      (pbPairLay 32 1568) (layW_pbPair hw8 32 1568) rfl (by decide)
      (by rw [pbPairLay_phaseDesLen]; decide)
      (keyIndRSer w []) (le_trans (keyIndRSer_root_len_le w) (by decide)) (sp_keyIndRSer []))
    (natHandlePC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl5 (by decide))
      (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndQLay_noList S)
      (by rw [keyIndQLay_layMaxK]; decide) (keyIndQLay_phaseDesLen_le S)
      (keyIndRSer w []) (le_trans (keyIndRSer_root_len_le w) (by decide)) (sp_keyIndRSer []))
    (natFin2PC_phaseOK20 hs.1.1 hs.1.2 hFB (by decide) (le_trans hl6 (by decide))
      (fin2PairLay (pbPairLay 32 1568))
      (layW_fin2Pair (layW_pbPair hw8 32 1568))
      rfl (by decide) (by rw [fin2Pair_pbPair_phaseDesLen]; decide)
      (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 []))
    (add_req_le_20 (by decide) r1 (by decide))
    (add_req_le_20 (by decide) r2 (by decide))
    (add_req_le_20 (by decide) r3 (by decide))
    (add_req_le_20 (by decide) r4 (by decide))
    (add_req_le_20 (by decide) r5 (by decide))
    (add_req_le_20 (by decide) r6 (by decide))
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_right _ _) h12) le_rfl)
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_left _ _) h12) le_rfl)
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_left _ _) h13) le_rfl)
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_left _ _) h14) le_rfl)
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_left _ _) h15) le_rfl)
    (add_len_le_20 le_rfl (le_trans (Nat.le_add_left _ _) hlSum) le_rfl)
  have hSz : R0.size ≤ 18500000 := red_size_le_18500000 (bits_stepCostBudget_le_408_of_unboundedSide hs)
    (by have h0 := size_clampIn2_le H
        have h1 := shcrKeyInd1KeyKindAtomicProgH_size_le S b
        dsimp only [R0, H, clampExprSize] at h0 ⊢; omega)
  dsimp only [keyIndPqMFRedsOf, pqECNatAuthPrim]
  exact close_2stage_35_185 le_rfl (by decide) hlSum
    (lit6_le_185 w1 w2 w3 w4 w5 w6 rfl hSz (by decide))
    (sum6_le o1 o2 o3 o4 o5 o6 (by decide))
    (sum6_le s1 s2 s3 s4 s5 s6 (by decide))
    (sum6_le q1 q2 q3 q4 q5 q6 (by decide))
    hMain

/-! ### `Auth` `descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38` under `UnboundedAuthSide` -/

private theorem pqAuthTightOpLen_ge_48' (o : AtomicPureOp) : 48 ≤ pqAuthTightOpLen o := by
  unfold pqAuthTightOpLen; split_ifs <;> decide

private theorem exprOpW_le_41_tightLen' {wOp : AtomicPureOp → Nat}
    (hw : ∀ o, wOp o ≤ 1954) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    exprOpW wOp e ≤ 41 * pqAuthTightExprLen e := by
  induction e with
  | op o a ih =>
    have ho := hw o
    have h48 := pqAuthTightOpLen_ge_48' o
    simp only [exprOpW, pqAuthTightExprLen, Nat.mul_add]; omega
  | _ => simp only [exprOpW, pqAuthTightExprLen, Nat.mul_add] at *; omega

private theorem compOpW_le_41_tightLen' {wOp : AtomicPureOp → Nat}
    (hw : ∀ o, wOp o ≤ 1954) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    compOpW wOp cm ≤ 41 * pqAuthTightCompLen cm := by
  induction cm with
  | ret e | sample _ e | query _ e =>
    have he := exprOpW_le_41_tightLen' hw e
    simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | bind c k ihc ihk =>
    simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := exprOpW_le_41_tightLen' hw b
    simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    have he := exprOpW_le_41_tightLen' hw e
    simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | consumeFirstM _ l p mk ih =>
    have hl := exprOpW_le_41_tightLen' hw l; have hmk := exprOpW_le_41_tightLen' hw mk
    simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | foldM _ l z fn ih =>
    have hl := exprOpW_le_41_tightLen' hw l; have hz := exprOpW_le_41_tightLen' hw z
    simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega

private theorem compilePhase_pqAuthG_bits_shift {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {N₀ N w cP Wpc : Nat} {capG : I.Tag → Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (pc : PhaseCode) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hpc : PhaseShiftOK N₀ cP Wpc
      (compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm)
      (compReq (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm) pc) :
    ramProgramBits (compilePhase w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm) ≤
      12 + natFieldBits (N₀ + cP + 1) +
        (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm + 1) *
          (44 + natFieldBits N₀) +
        Wpc + 4 * cm.size + 41 * pqAuthTightCompLen cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) := by
  have hN15 : 15 ≤ N₀ := by omega
  let wOp : AtomicPureOp → Nat := fun _ => 1954
  obtain ⟨gLen, gW⟩ :=
    compileComp_ext_pqECNatG_genW_shift (pqAuthEMF w) wOp hw hN₀ hwN₀ hNN
      (pqAuthEMF_extWOp_1954 w hw hw192 hN15 hwN₀) hwc hcap f hI Sr cm
      pc.offs pc.dst pc.pre.length hpc.offs_le hpc.req_le hpc.pre_body_le
  have hplen :
      (compilePhase w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm).length ≤
        cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) cm + 1 := by
    rw [compilePhase_length, gLen]; have := hpc.len_le; omega
  have hplenN :
      (compilePhase w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm).length ≤
        N₀ + cP + 1 := by
    rw [compilePhase_length, gLen]; have := hpc.len_le; have := hpc.pre_body_le; omega
  have hlenBits := natFieldBits_mono hplenN
  have hmul := Nat.mul_le_mul_right (44 + natFieldBits N₀) hplen
  have hh : wideBits N₀ (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := pc.ptr.isLt
    have hq : pc.len.val < 16 := pc.len.isLt
    unfold wideBits
    have hfm : fmax (RAMInstr.halt pc.ptr pc.len) ≤ N₀ := by simp only [fmax]; omega
    simp only [hfm, ite_true]
  have h0 : wideSum N₀ ([] : List (RAMInstr numRegs)) = 0 := rfl
  have hlit : compLitW cm ≤ 4 * cm.size := by
    have h1 := compLitW_le cm; have h2 := compSize_le_two_dslCompSize cm
    have h3 := dslCompSize_le_size cm; omega
  have hop := compOpW_le_41_tightLen' (wOp := wOp) (fun _ => le_rfl) cm
  have hwPC := hpc.wide_le
  have hwTot :
      wideSum N₀ (compilePhase w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm) ≤
        Wpc + 4 * cm.size + 41 * pqAuthTightCompLen cm +
          compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; omega
  have hprog := ramProgramBits_le_44_wide hN15
    (compilePhase w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) pc cm)
  omega

private theorem res1_descBits_le_pqAuthECNatG_tight {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {N₀ N w cP Wpc : Nat} {capG : I.Tag → Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀)
    (hNN : N₀ ≤ N) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : CostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hrc : RedCodeShiftOK (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R N₀ cP Wpc rc) :
    (withKindFuels
        (compileRedB Bm w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R rc)
        ks).descBits ≤
      3 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        pqAuthTightRed1Len R * (85 + natFieldBits N₀) +
        4 * R.size +
        redSamps1 R * (47 * 386) + redQueries1 R * (5 * 386) := by
  change ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.init R.init) +
        ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.step R.handle) +
        ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.fin R.finish) ≤ _
  have hnfbN : natFieldBits N ≤ 386 := natFieldBits_le_386_of_lt_w192 hNw hw192
  have pI := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.init R.init hrc.init
  have pS := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.step R.handle hrc.step
  have pF := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.fin R.finish hrc.fin
  have lI : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.init ≤
      pqAuthTightCompLen R.init := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.init
  have lS : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handle ≤
      pqAuthTightCompLen R.handle := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.handle
  have lF : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.finish ≤
      pqAuthTightCompLen R.finish := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.finish
  have hLenSum :
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.init + 1) *
          (44 + natFieldBits N₀) +
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handle + 1) *
          (44 + natFieldBits N₀) +
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.finish + 1) *
          (44 + natFieldBits N₀) ≤
      3 * ((cP + 1) * (44 + natFieldBits N₀)) + pqAuthTightRed1Len R * (44 + natFieldBits N₀) := by
    have hsum : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.init +
        compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handle +
        compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.finish ≤
        pqAuthTightRed1Len R := by unfold pqAuthTightRed1Len; omega
    have hmul := Nat.mul_le_mul_right (44 + natFieldBits N₀) hsum
    have hring : ∀ a b c M : Nat,
        (cP + a + 1) * M + (cP + b + 1) * M + (cP + c + 1) * M =
          3 * ((cP + 1) * M) + (a + b + c) * M := fun _ _ _ _ => by ring
    rw [hring]; omega
  have hSmpEq : compSamps R.init * (47 * natFieldBits N) +
      compSamps R.handle * (47 * natFieldBits N) +
      compSamps R.finish * (47 * natFieldBits N) ≤ redSamps1 R * (47 * 386) := by
    have h1 : compSamps R.init * (47 * natFieldBits N) +
        compSamps R.handle * (47 * natFieldBits N) +
        compSamps R.finish * (47 * natFieldBits N) = redSamps1 R * (47 * natFieldBits N) := by
      unfold redSamps1; ring
    rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
  have hQryEq : compQueries R.init * (5 * natFieldBits N) +
      compQueries R.handle * (5 * natFieldBits N) +
      compQueries R.finish * (5 * natFieldBits N) ≤ redQueries1 R * (5 * 386) := by
    have h1 : compQueries R.init * (5 * natFieldBits N) +
        compQueries R.handle * (5 * natFieldBits N) +
        compQueries R.finish * (5 * natFieldBits N) = redQueries1 R * (5 * natFieldBits N) := by
      unfold redQueries1; ring
    rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
  have hSzEq : 4 * R.init.size + 4 * R.handle.size + 4 * R.finish.size = 4 * R.size := by
    unfold CostedReduction.size; ring
  have hOpWEq : pqAuthTightRed1Len R * (44 + natFieldBits N₀) +
      (41 * pqAuthTightCompLen R.init + 41 * pqAuthTightCompLen R.handle +
        41 * pqAuthTightCompLen R.finish) =
      pqAuthTightRed1Len R * (85 + natFieldBits N₀) := by
    unfold pqAuthTightRed1Len; ring
  omega

private theorem res2_descBits_le_pqAuthECNatG_tight {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} {N₀ N w cP Wpc : Nat} {capG : I.Tag → Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀)
    (hNN : N₀ ≤ N) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (hrc : RedCode2ShiftOK (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R N₀ cP Wpc rc) :
    (withKindFuels2
        (compileRed2B Bm w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R rc)
        ksPre ksPost).descBits ≤
      6 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        pqAuthTightRed2Len R * (85 + natFieldBits N₀) +
        4 * R.size +
        redSamps2 R * (47 * 386) + redQueries2 R * (5 * 386) := by
  change ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.init R.init) +
        ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.pre R.handlePre) +
        ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.cd R.chDone) +
        ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.res R.resume) +
        ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.post R.handlePost) +
        ramProgramBits (compilePhase w (pqAuthEMF w)
          (pqECNatReSampG w (by omega) f hI Sr capG) rc.fin R.finish) ≤ _
  have hnfbN : natFieldBits N ≤ 386 := natFieldBits_le_386_of_lt_w192 hNw hw192
  have p1 := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.init R.init hrc.init
  have p2 := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.pre R.handlePre hrc.pre
  have p3 := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.cd R.chDone hrc.cd
  have p4 := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.res R.resume hrc.res
  have p5 := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.post R.handlePost hrc.post
  have p6 := compilePhase_pqAuthG_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr
    rc.fin R.finish hrc.fin
  have l1 : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.init ≤
      pqAuthTightCompLen R.init := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.init
  have l2 : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handlePre ≤
      pqAuthTightCompLen R.handlePre := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.handlePre
  have l3 : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.chDone ≤
      pqAuthTightCompLen R.chDone := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.chDone
  have l4 : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.resume ≤
      pqAuthTightCompLen R.resume := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.resume
  have l5 : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handlePost ≤
      pqAuthTightCompLen R.handlePost := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.handlePost
  have l6 : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.finish ≤
      pqAuthTightCompLen R.finish := by
    rw [compLen_pqECNatReSampG_eq (cap := 0)]
    exact Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compLen_pqECNatReSamp_le hw f hI Sr R.finish
  have hLenSum :
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.init + 1) *
          (44 + natFieldBits N₀) +
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handlePre + 1) *
          (44 + natFieldBits N₀) +
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.chDone + 1) *
          (44 + natFieldBits N₀) +
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.resume + 1) *
          (44 + natFieldBits N₀) +
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handlePost + 1) *
          (44 + natFieldBits N₀) +
      (cP + compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.finish + 1) *
          (44 + natFieldBits N₀) ≤
      6 * ((cP + 1) * (44 + natFieldBits N₀)) + pqAuthTightRed2Len R * (44 + natFieldBits N₀) := by
    have hsum : compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.init +
        compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handlePre +
        compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.chDone +
        compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.resume +
        compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.handlePost +
        compLen (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R.finish ≤
        pqAuthTightRed2Len R := by unfold pqAuthTightRed2Len; omega
    have hmul := Nat.mul_le_mul_right (44 + natFieldBits N₀) hsum
    have hring : ∀ a1 a2 a3 a4 a5 a6 M : Nat,
        (cP + a1 + 1) * M + (cP + a2 + 1) * M + (cP + a3 + 1) * M +
        (cP + a4 + 1) * M + (cP + a5 + 1) * M + (cP + a6 + 1) * M =
          6 * ((cP + 1) * M) + (a1 + a2 + a3 + a4 + a5 + a6) * M := fun _ _ _ _ _ _ _ => by ring
    rw [hring]; omega
  have hSmpEq : compSamps R.init * (47 * natFieldBits N) +
      compSamps R.handlePre * (47 * natFieldBits N) +
      compSamps R.chDone * (47 * natFieldBits N) +
      compSamps R.resume * (47 * natFieldBits N) +
      compSamps R.handlePost * (47 * natFieldBits N) +
      compSamps R.finish * (47 * natFieldBits N) ≤ redSamps2 R * (47 * 386) := by
    have h1 : compSamps R.init * (47 * natFieldBits N) +
        compSamps R.handlePre * (47 * natFieldBits N) +
        compSamps R.chDone * (47 * natFieldBits N) +
        compSamps R.resume * (47 * natFieldBits N) +
        compSamps R.handlePost * (47 * natFieldBits N) +
        compSamps R.finish * (47 * natFieldBits N) = redSamps2 R * (47 * natFieldBits N) := by
      unfold redSamps2; ring
    rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
  have hQryEq : compQueries R.init * (5 * natFieldBits N) +
      compQueries R.handlePre * (5 * natFieldBits N) +
      compQueries R.chDone * (5 * natFieldBits N) +
      compQueries R.resume * (5 * natFieldBits N) +
      compQueries R.handlePost * (5 * natFieldBits N) +
      compQueries R.finish * (5 * natFieldBits N) ≤ redQueries2 R * (5 * 386) := by
    have h1 : compQueries R.init * (5 * natFieldBits N) +
        compQueries R.handlePre * (5 * natFieldBits N) +
        compQueries R.chDone * (5 * natFieldBits N) +
        compQueries R.resume * (5 * natFieldBits N) +
        compQueries R.handlePost * (5 * natFieldBits N) +
        compQueries R.finish * (5 * natFieldBits N) = redQueries2 R * (5 * natFieldBits N) := by
      unfold redQueries2; ring
    rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
  have hSzEq : 4 * R.init.size + 4 * R.handlePre.size + 4 * R.chDone.size +
      4 * R.resume.size + 4 * R.handlePost.size + 4 * R.finish.size = 4 * R.size := by
    unfold TwoStageCostedReduction.size; ring
  have hOpWEq : pqAuthTightRed2Len R * (44 + natFieldBits N₀) +
      (41 * pqAuthTightCompLen R.init + 41 * pqAuthTightCompLen R.handlePre +
        41 * pqAuthTightCompLen R.chDone + 41 * pqAuthTightCompLen R.resume +
        41 * pqAuthTightCompLen R.handlePost + 41 * pqAuthTightCompLen R.finish) =
      pqAuthTightRed2Len R * (85 + natFieldBits N₀) := by
    unfold pqAuthTightRed2Len; ring
  omega

private theorem res1_desc_pqAuthECNatG_30_408 {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {N w cP Wpc : Nat} {capG : I.Tag → Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N)
    (hcap : ∀ g, capG g ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : CostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat) (hcP : cP ≤ 12000) (hWpc : Wpc ≤ 20 * 386)
    (hrc : RedCodeShiftOK (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG)
      R (2 ^ 22) cP Wpc rc)
    (hLen : pqAuthTightRed1Len R ≤ 7000000)
    (hSmp : redSamps1 R ≤ 1500) (hQry : redQueries1 R ≤ 2500)
    (hSz : R.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 200000) :
    (withKindFuels
        (compileRedB Bm w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R rc)
        ks).descBits ≤ 2 ^ 30 ∧
      256 * (withKindFuels
        (compileRedB Bm w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R rc)
        ks).descBits ≤ 2 ^ 38 := by
  have hNN := two_pow_22_le_of_wordCap hw hwc
  have hD := res1_descBits_le_pqAuthECNatG_tight (N₀ := 2 ^ 22) Bm hw hw192 (by decide) (by omega)
    hNN hNw hwc hcap f hI Sr R rc ks hrc
  have hnfb0 : 44 + natFieldBits (2 ^ 22) ≤ 92 := by have := natFieldBits_two_pow_22_le; omega
  have hnfb85 : 85 + natFieldBits (2 ^ 22) ≤ 133 := by have := natFieldBits_two_pow_22_le; omega
  have hnfb : natFieldBits (2 ^ 22 + cP + 1) ≤ 48 :=
    natFieldBits_le_of_lt_two_pow (k := 23) (by omega)
  have hcPM : (cP + 1) * (44 + natFieldBits (2 ^ 22)) ≤ 12001 * 92 :=
    Nat.mul_le_mul (by omega) hnfb0
  have hLM : pqAuthTightRed1Len R * (85 + natFieldBits (2 ^ 22)) ≤ 7000000 * 133 :=
    Nat.mul_le_mul hLen hnfb85
  have hSM : redSamps1 R * (47 * 386) ≤ 1500 * (47 * 386) := Nat.mul_le_mul_right _ hSmp
  have hQM : redQueries1 R * (5 * 386) ≤ 2500 * (5 * 386) := Nat.mul_le_mul_right _ hQry
  have hnum : 3 * (12 + 48 + 12001 * 92 + 20 * 386) + 7000000 * 133 +
      4 * (2 ^ 24 + 2 ^ 12 * 408 + 200000) +
      1500 * (47 * 386) + 2500 * (5 * 386) ≤ 2 ^ 30 := by decide
  exact ⟨by omega, by omega⟩

private theorem res2_desc_pqAuthECNatG_30_408 {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} {N w cP Wpc : Nat} {capG : I.Tag → Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N)
    (hcap : ∀ g, capG g ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat) (hcP : cP ≤ 12000) (hWpc : Wpc ≤ 20 * 386)
    (hrc : RedCode2ShiftOK (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG)
      R (2 ^ 22) cP Wpc rc)
    (hLen : pqAuthTightRed2Len R ≤ 7000000)
    (hSmp : redSamps2 R ≤ 1500) (hQry : redQueries2 R ≤ 2500)
    (hSz : R.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 200000) :
    (withKindFuels2
        (compileRed2B Bm w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R rc)
        ksPre ksPost).descBits ≤ 2 ^ 30 ∧
      256 * (withKindFuels2
        (compileRed2B Bm w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG) R rc)
        ksPre ksPost).descBits ≤ 2 ^ 38 := by
  have hNN := two_pow_22_le_of_wordCap hw hwc
  have hD := res2_descBits_le_pqAuthECNatG_tight (N₀ := 2 ^ 22) Bm hw hw192 (by decide) (by omega)
    hNN hNw hwc hcap f hI Sr R rc ksPre ksPost hrc
  have hnfb0 : 44 + natFieldBits (2 ^ 22) ≤ 92 := by have := natFieldBits_two_pow_22_le; omega
  have hnfb85 : 85 + natFieldBits (2 ^ 22) ≤ 133 := by have := natFieldBits_two_pow_22_le; omega
  have hnfb : natFieldBits (2 ^ 22 + cP + 1) ≤ 48 :=
    natFieldBits_le_of_lt_two_pow (k := 23) (by omega)
  have hcPM : (cP + 1) * (44 + natFieldBits (2 ^ 22)) ≤ 12001 * 92 :=
    Nat.mul_le_mul (by omega) hnfb0
  have hLM : pqAuthTightRed2Len R * (85 + natFieldBits (2 ^ 22)) ≤ 7000000 * 133 :=
    Nat.mul_le_mul hLen hnfb85
  have hSM : redSamps2 R * (47 * 386) ≤ 1500 * (47 * 386) := Nat.mul_le_mul_right _ hSmp
  have hQM : redQueries2 R * (5 * 386) ≤ 2500 * (5 * 386) := Nat.mul_le_mul_right _ hQry
  have hnum : 6 * (12 + 48 + 12001 * 92 + 20 * 386) + 7000000 * 133 +
      4 * (2 ^ 24 + 2 ^ 12 * 408 + 200000) +
      1500 * (47 * 386) + 2500 * (5 * 386) ≤ 2 ^ 30 := by decide
  exact ⟨by omega, by omega⟩

private def CanonStats408 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ₀ Γ₁ : List (Ty pqAtomicSig)} {t₀ t₁ : Ty pqAtomicSig}
    (Ksz Klen : Nat) (c0 : Comp pqAtomicOps I Γ₀ t₀) (c1 : Comp pqAtomicOps I Γ₁ t₁) : Prop :=
  compSamps c1 = compSamps c0 ∧
    compQueries c1 = compQueries c0 ∧
    c1.size ≤ c0.size + Ksz * compQueries c0 ∧
    compNodes c1 ≤ compNodes c0 + 25 * compQueries c0 ∧
    pqAuthTightCompLen c1 ≤ pqAuthTightCompLen c0 + Klen * compQueries c0

private theorem generic_auth_res1_408G {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    {S : Setup} {b : QueryBudget} (hB : bits (stepCostBudget S b) ≤ 408)
    {w : Nat} (capG : I.Tag → Nat) (cap : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : ∀ g, capG g ≤ wordCap w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (P0 P1 : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    {Ksz Klen : Nat}
    (st1 : CanonStats408 Ksz Klen P0.init P1.init)
    (st2 : CanonStats408 Ksz Klen P0.handle P1.handle)
    (st3 : CanonStats408 Ksz Klen P0.finish P1.finish)
    (rc : RedCode) (ks : List Nat) (hrc : RedCodeSmall22 12000 776 rc)
    (hPh : (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f P1).init ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f P1).init ≤
          2000000) ∧
      (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f P1).handle ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f P1).handle ≤
          2000000) ∧
      (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f P1).finish ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f P1).finish ≤
          2000000))
    {L1 S1 Q1 L2 S2 Q2 L3 S3 Q3 : Nat}
    (pb1 : authPhaseB L1 S1 Q1 P0.init = true)
    (pb2 : authPhaseB L2 S2 Q2 P0.handle = true)
    (pb3 : authPhaseB L3 S3 Q3 P0.finish = true)
    (hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hTotL : (L1 + L2 + L3) + Klen * (Q1 + Q2 + Q3) ≤ 7000000)
    (hTotS : S1 + S2 + S3 ≤ 1500) (hTotQ : Q1 + Q2 + Q3 ≤ 2500)
    (hTotSz : Ksz * (Q1 + Q2 + Q3) + 100 ≤ 200000) :
    (withKindFuels
        (compileRedB 35 w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG)
          (reSampR f P1) rc) ks).descBits ≤ 2 ^ 30 ∧
      256 * (withKindFuels
        (compileRedB 35 w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG)
          (reSampR f P1) rc) ks).descBits ≤ 2 ^ 38 := by
  obtain ⟨s1, q1, sz1, _, t1⟩ := st1
  obtain ⟨s2, q2, sz2, _, t2⟩ := st2
  obtain ⟨s3, q3, sz3, _, t3⟩ := st3
  obtain ⟨p1L, p1S, p1Q⟩ := of_authPhaseB pb1
  obtain ⟨p2L, p2S, p2Q⟩ := of_authPhaseB pb2
  obtain ⟨p3L, p3S, p3Q⟩ := of_authPhaseB pb3
  have mL1 := Nat.mul_le_mul_left Klen p1Q
  have mL2 := Nat.mul_le_mul_left Klen p2Q
  have mL3 := Nat.mul_le_mul_left Klen p3Q
  have mZ1 := Nat.mul_le_mul_left Ksz p1Q
  have mZ2 := Nat.mul_le_mul_left Ksz p2Q
  have mZ3 := Nat.mul_le_mul_left Ksz p3Q
  have hr : reductionSizeBudget = 2 ^ 24 := rfl
  exact res1_desc_pqAuthECNatG_30_408 35 hw hw192 (wordCap_lt_two_pow_w hw) le_rfl hcap
    f hI Sr (reSampR f P1) rc ks le_rfl (by decide)
    ⟨hrc.init.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.1.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.1.2),
     hrc.step.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.1.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.1.2),
     hrc.fin.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.2)⟩
    (by dsimp only [pqAuthTightRed1Len, reSampR]; simp only [pqAuthTightCompLen_reSampC]
        have : Klen * Q1 + Klen * Q2 + Klen * Q3 = Klen * (Q1 + Q2 + Q3) := by ring
        omega)
    (by dsimp only [redSamps1, reSampR]; simp only [compSamps_reSampC]; omega)
    (by dsimp only [redQueries1, reSampR]; simp only [compQueries_reSampC]; omega)
    (by rw [size_reSampR]; unfold CostedReduction.size at hSz0 ⊢
        have : Ksz * Q1 + Ksz * Q2 + Ksz * Q3 = Ksz * (Q1 + Q2 + Q3) := by ring
        omega)

private theorem generic_auth_res2_408G {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {S : Setup} {b : QueryBudget} (hB : bits (stepCostBudget S b) ≤ 408)
    {w : Nat} (capG : I.Tag → Nat) (cap : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : ∀ g, capG g ≤ wordCap w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (P0 P1 : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    {Ksz Klen : Nat}
    (st1 : CanonStats408 Ksz Klen P0.init P1.init)
    (st2 : CanonStats408 Ksz Klen P0.handlePre P1.handlePre)
    (st3 : CanonStats408 Ksz Klen P0.chDone P1.chDone)
    (st4 : CanonStats408 Ksz Klen P0.resume P1.resume)
    (st5 : CanonStats408 Ksz Klen P0.handlePost P1.handlePost)
    (st6 : CanonStats408 Ksz Klen P0.finish P1.finish)
    (rc : RedCode2) (ksPre ksPost : List Nat) (hrc : RedCode2Small22 12000 776 rc)
    (hPh : (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).init ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).init ≤
          2000000) ∧
      (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).handlePre ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).handlePre ≤
          2000000) ∧
      (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).chDone ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).chDone ≤
          2000000) ∧
      (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).resume ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).resume ≤
          2000000) ∧
      (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).handlePost ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).handlePost ≤
          2000000) ∧
      (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).finish ≤
          4150000 ∧
        compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR2 f P1).finish ≤
          2000000))
    {L1 S1 Q1 L2 S2 Q2 L3 S3 Q3 L4 S4 Q4 L5 S5 Q5 L6 S6 Q6 : Nat}
    (pb1 : authPhaseB L1 S1 Q1 P0.init = true)
    (pb2 : authPhaseB L2 S2 Q2 P0.handlePre = true)
    (pb3 : authPhaseB L3 S3 Q3 P0.chDone = true)
    (pb4 : authPhaseB L4 S4 Q4 P0.resume = true)
    (pb5 : authPhaseB L5 S5 Q5 P0.handlePost = true)
    (pb6 : authPhaseB L6 S6 Q6 P0.finish = true)
    (hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hTotL : (L1 + L2 + L3 + L4 + L5 + L6) + Klen * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) ≤ 7000000)
    (hTotS : S1 + S2 + S3 + S4 + S5 + S6 ≤ 1500)
    (hTotQ : Q1 + Q2 + Q3 + Q4 + Q5 + Q6 ≤ 2500)
    (hTotSz : Ksz * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) + 100 ≤ 200000) :
    (withKindFuels2
        (compileRed2B 35 w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG)
          (reSampR2 f P1) rc) ksPre ksPost).descBits ≤ 2 ^ 30 ∧
      256 * (withKindFuels2
        (compileRed2B 35 w (pqAuthEMF w) (pqECNatReSampG w (by omega) f hI Sr capG)
          (reSampR2 f P1) rc) ksPre ksPost).descBits ≤ 2 ^ 38 := by
  obtain ⟨s1, q1, sz1, _, t1⟩ := st1
  obtain ⟨s2, q2, sz2, _, t2⟩ := st2
  obtain ⟨s3, q3, sz3, _, t3⟩ := st3
  obtain ⟨s4, q4, sz4, _, t4⟩ := st4
  obtain ⟨s5, q5, sz5, _, t5⟩ := st5
  obtain ⟨s6, q6, sz6, _, t6⟩ := st6
  obtain ⟨p1L, p1S, p1Q⟩ := of_authPhaseB pb1
  obtain ⟨p2L, p2S, p2Q⟩ := of_authPhaseB pb2
  obtain ⟨p3L, p3S, p3Q⟩ := of_authPhaseB pb3
  obtain ⟨p4L, p4S, p4Q⟩ := of_authPhaseB pb4
  obtain ⟨p5L, p5S, p5Q⟩ := of_authPhaseB pb5
  obtain ⟨p6L, p6S, p6Q⟩ := of_authPhaseB pb6
  have mL1 := Nat.mul_le_mul_left Klen p1Q
  have mL2 := Nat.mul_le_mul_left Klen p2Q
  have mL3 := Nat.mul_le_mul_left Klen p3Q
  have mL4 := Nat.mul_le_mul_left Klen p4Q
  have mL5 := Nat.mul_le_mul_left Klen p5Q
  have mL6 := Nat.mul_le_mul_left Klen p6Q
  have mZ1 := Nat.mul_le_mul_left Ksz p1Q
  have mZ2 := Nat.mul_le_mul_left Ksz p2Q
  have mZ3 := Nat.mul_le_mul_left Ksz p3Q
  have mZ4 := Nat.mul_le_mul_left Ksz p4Q
  have mZ5 := Nat.mul_le_mul_left Ksz p5Q
  have mZ6 := Nat.mul_le_mul_left Ksz p6Q
  have hr : reductionSizeBudget = 2 ^ 24 := rfl
  exact res2_desc_pqAuthECNatG_30_408 35 hw hw192 (wordCap_lt_two_pow_w hw) le_rfl hcap
    f hI Sr (reSampR2 f P1) rc ksPre ksPost le_rfl (by decide)
    ⟨hrc.init.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.1.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.1.2),
     hrc.pre.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.1.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.1.2),
     hrc.cd.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.1.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.1.2),
     hrc.res.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.2.1.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.2.1.2),
     hrc.post.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.2.2.1.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.2.2.1.2),
     hrc.fin.toShiftOK le_rfl
       (by rw [compLen_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.2.2.2.1)
       (by rw [compReq_pqECNatReSampG_eq (cap := cap)]; exact hPh.2.2.2.2.2.2)⟩
    (by dsimp only [pqAuthTightRed2Len, reSampR2]; simp only [pqAuthTightCompLen_reSampC]
        have : Klen * Q1 + Klen * Q2 + Klen * Q3 + Klen * Q4 + Klen * Q5 + Klen * Q6 =
            Klen * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) := by ring
        omega)
    (by dsimp only [redSamps2, reSampR2]; simp only [compSamps_reSampC]; omega)
    (by dsimp only [redQueries2, reSampR2]; simp only [compQueries_reSampC]; omega)
    (by rw [size_reSampR2]; unfold TwoStageCostedReduction.size at hSz0 ⊢
        have : Ksz * Q1 + Ksz * Q2 + Ksz * Q3 + Ksz * Q4 + Ksz * Q5 + Ksz * Q6 =
            Ksz * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) := by ring
        omega)

/-- **4. `authPqMFRedsOf.sig` (`a1s2H` over `pqECNatAuthSigDdhCapG w hw authAnsCap`) tight
`descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38`** under `UnboundedAuthSide S b w n`. -/
theorem authPqMFRedsOf_sig_desc_le_38 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 38 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let qc := nativeQueryCodeG
    (querySerReSamp (pqAuthSigDdhQuerySer hw0) (pqBaseSampFn w hw0)) hw0
    (auAuthSigDdhCapG authAnsCap)
  have hcapW : ∀ g, auAuthSigDdhCapG authAnsCap g ≤ wordCap w := fun g =>
    le_trans (auAuthSigDdhCapG_le (by decide) g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2
  have hwc22 := two_pow_22_le_of_wordCap hs.1.1 (le_rfl : wordCap w ≤ wordCap w)
  exact a1s2H_nat_descBits_le_tight_qc S b
    (bits_stepCostBudget_le_408_of_unboundedAuthSide hs) 35 tightWidths hs.1 hw0
    (wordCap_lt_two_pow_w hs.1.1) le_rfl qc
    (queryWG _ hw0 (by omega) (by have := hs.1.2; omega) hcapW)
    (queryLG _ hw0 _) (queryRG _ hw0 _)
    (wordsFor w (authNIO n) + 2) ((wordsFor w (authNIO n) + 2) + 3 + 2000000)
    F.sigXI F.sigXS F.sigXF F.sigTDI F.sigTSI F.sigTDS F.sigTSS F.sigTDF F.sigTSF
    hFB hHB (layW_pb (by have := hs.1.1; omega) 32) (layW_authQ hs.1.1) (layW_bool w)
    F.sigKs 3 (by decide)

/-- **5. `authPqMFRedsOf.gdh` (`a1g2H` over `pqECNatAuthSigDdhCapG w hw authAnsCap`) tight
`descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38`** under `UnboundedAuthSide S b w n`. -/
theorem authPqMFRedsOf_gdh_desc_le_38 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 38 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let qc := nativeQueryCodeG
    (querySerReSamp (pqAuthSigDdhQuerySer hw0) (pqBaseSampFn w hw0)) hw0
    (auAuthSigDdhCapG authAnsCap)
  have hcapW : ∀ g, auAuthSigDdhCapG authAnsCap g ≤ wordCap w := fun g =>
    le_trans (auAuthSigDdhCapG_le (by decide) g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2
  have hwc22 := two_pow_22_le_of_wordCap hs.1.1 (le_rfl : wordCap w ≤ wordCap w)
  exact a1g2H_nat_descBits_le_tight_qc S b
    (bits_stepCostBudget_le_408_of_unboundedAuthSide hs) 35 tightWidths hs.1 hw0
    (wordCap_lt_two_pow_w hs.1.1) le_rfl qc
    (queryWG _ hw0 (by omega) (by have := hs.1.2; omega) hcapW)
    (queryLG _ hw0 _) (queryRG _ hw0 _)
    (wordsFor w (authNIO n) + 2) ((wordsFor w (authNIO n) + 2) + 3 + 2000000)
    F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    hFB hHB (layW_pbPair (by have := hs.1.1; omega) 32 32) (layW_authQ hs.1.1) (layW_bool w)
    F.gdhKs 3 (by decide)

/-- **6. `authPqMFRedsOf.ck` (`ckH`) tight `descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38`**. -/
theorem authPqMFRedsOf_ck_desc_le_38 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsOf S b hs.1.1 n F).ck.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsOf S b hs.1.1 n F).ck.descBits ≤ 2 ^ 38 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  obtain ⟨⟨l1, r1⟩, ⟨l2, r2⟩, ⟨l3, r3⟩⟩ := ckH_phases_le (cap := authAnsCap) S b tightWidths hs.1.1 hw0
  have hrc : RedCodeSmall22 12000 776 (canonAuCkNatRC S b hs.1.1 n F) :=
    ⟨natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l1 (by decide)))
      (by decide) (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide)
      (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide)
      (sp_unitSer []),
     auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l2 (by decide)))
      (by decide) (layW_authQ hs.1.1),
     natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l3 (by decide)))
      (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩
  exact generic_auth_res1_408G (I := pqAuthPrimIface)
    (bits_stepCostBudget_le_408_of_unboundedAuthSide hs) (auAuthPrimCapG authAnsCap) authAnsCap
    hs.1.1 hs.1.2
    (fun g => le_trans (auPTagCapG_le (by decide) g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2)
    (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (clampIn1 (prfCk1KeyKindProgH S b)) (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
    (canonAuthPrimC_stats tightWidths (clampIn1 (prfCk1KeyKindProgH S b)).init)
    (canonAuthPrimC_stats tightWidths (clampIn1 (prfCk1KeyKindProgH S b)).handle)
    (canonAuthPrimC_stats tightWidths (clampIn1 (prfCk1KeyKindProgH S b)).finish)
    (canonAuCkNatRC S b hs.1.1 n F) F.ckKs hrc
    ⟨⟨le_trans l1 (by decide), r1⟩, ⟨le_trans l2 (by decide), r2⟩, ⟨le_trans l3 (by decide), r3⟩⟩
    (authPhaseB_clampPhase1 (ckH_init_pb S b)) (ckH_handle_pb S b) (ckH_finish_pb S b)
    (by have h0 := size_clampIn1_le (prfCk1KeyKindProgH S b)
        have h1 := prfCk1KeyKindProgH_size_le S b
        dsimp only [clampExprSize] at h0; omega)
    (by decide) (by decide) (by decide) (by decide)

/-- **7. `authPqMFRedsOf.msgk` (`mkH`) tight `descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38`**. -/
theorem authPqMFRedsOf_msgk_desc_le_38 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsOf S b hs.1.1 n F).msgk.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsOf S b hs.1.1 n F).msgk.descBits ≤ 2 ^ 38 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw6 : 6 ≤ w := by have := hs.1.1; omega
  have hw0 : 0 < w := by have := hs.1.1; omega
  obtain ⟨⟨l1, r1⟩, ⟨l2, r2⟩, ⟨l3, r3⟩⟩ := mkH_phases_le (cap := authAnsCap) S b tightWidths hs.1.1
    hw6 hw0
  have hrc : RedCodeSmall22 12000 776 (canonAuMkNatRC S b hs.1.1 n F) :=
    ⟨natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB
      (le_trans (Nat.le_of_eq (compLen_pqECNatPrfMkG_eq w hw6 authAnsCap authAnsCap _))
        (le_trans l1 (by decide)))
      (by decide) unitLay (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
     auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatPrfMkG_eq w hw6 authAnsCap authAnsCap _)) l2)
      (by decide) (layW_authQ hs.1.1),
     natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatPrfMkG_eq w hw6 authAnsCap authAnsCap _))
        (le_trans l3 (by decide)))
      (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩
  exact generic_auth_res1_408G (I := pqPrfMkIface)
    (bits_stepCostBudget_le_408_of_unboundedAuthSide hs) (auPrfMkCapG authAnsCap) authAnsCap
    hs.1.1 hs.1.2
    (fun g => le_trans (auPrfMkCapG_le (by decide) g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2)
    (pqBaseSampFn w hw0) rfl (pqPrfMkQuerySer hw6)
    (prfMsgKeys1KeyKindProgH S b) (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
    (canonPrfMkC_stats tightWidths (prfMsgKeys1KeyKindProgH S b).init)
    (canonPrfMkC_stats tightWidths (prfMsgKeys1KeyKindProgH S b).handle)
    (canonPrfMkC_stats tightWidths (prfMsgKeys1KeyKindProgH S b).finish)
    (canonAuMkNatRC S b hs.1.1 n F) F.mkKs hrc
    ⟨⟨le_trans l1 (by decide), r1⟩, ⟨l2, r2⟩, ⟨le_trans l3 (by decide), r3⟩⟩
    (mkH_init_pb S b) (mkH_handle_pb S b) (mkH_finish_pb S b)
    (le_trans (prfMsgKeys1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (by decide) (by decide) (by decide) (by decide)

/-- **8. `authPqMFRedsOf.int` (`hmH`) tight `descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38`**. -/
theorem authPqMFRedsOf_int_desc_le_38 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsOf S b hs.1.1 n F).int.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsOf S b hs.1.1 n F).int.descBits ≤ 2 ^ 38 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  obtain ⟨⟨l1, r1⟩, ⟨l2, r2⟩, ⟨l3, r3⟩⟩ := hmH_phases_le (cap := authAnsCap) S b tightWidths hs.1.1 hw0
  have hrc : RedCodeSmall22 12000 776 (canonAuHmNatRC S b hs.1.1 n F) :=
    ⟨natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB
      (le_trans (Nat.le_of_eq (compLen_pqECNatPrfHmacG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l1 (by decide)))
      (by decide) unitLay (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
     auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatPrfHmacG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l2 (by decide)))
      (by decide) (layW_authQ hs.1.1),
     natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatPrfHmacG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l3 (by decide)))
      (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩
  exact generic_auth_res1_408G (I := pqPrfHmacIface)
    (bits_stepCostBudget_le_408_of_unboundedAuthSide hs) (auPrfHmacCapG authAnsCap) authAnsCap
    hs.1.1 hs.1.2
    (fun g => le_trans (auPrfHmacCapG_le (by decide) g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2)
    (pqBaseSampFn w hw0) rfl (pqPrfHmacQuerySer hw0)
    (prfHmac1KeyKindProgH S b) (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
    (canonPrfHmacC_stats tightWidths (prfHmac1KeyKindProgH S b).init)
    (canonPrfHmacC_stats tightWidths (prfHmac1KeyKindProgH S b).handle)
    (canonPrfHmacC_stats tightWidths (prfHmac1KeyKindProgH S b).finish)
    (canonAuHmNatRC S b hs.1.1 n F) F.intKs hrc
    ⟨⟨le_trans l1 (by decide), r1⟩, ⟨le_trans l2 (by decide), r2⟩, ⟨le_trans l3 (by decide), r3⟩⟩
    (hmH_init_pb S b) (hmH_handle_pb S b) (hmH_finish_pb S b)
    (le_trans (prfHmac1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (by decide) (by decide) (by decide) (by decide)

/-- **9. `authPqMFRedsOf.shcr` (`shcrAH`, 2-stage) tight `descBits ≤ 2 ^ 30 ∧
256 * descBits ≤ 2 ^ 38`**. -/
theorem authPqMFRedsOf_shcr_desc_le_38 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsOf S b hs.1.1 n F).shcr.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsOf S b hs.1.1 n F).shcr.descBits ≤ 2 ^ 38 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  obtain ⟨⟨l1, r1⟩, ⟨l2, r2⟩, ⟨l3, r3⟩, ⟨l4, r4⟩, ⟨l5, r5⟩, ⟨l6, r6⟩⟩ :=
    shcrAH_phases_le (cap := authAnsCap) S b tightWidths hs.1.1 hw0
  have hrc : RedCode2Small22 12000 776 (canonAuShcrNatRC2 S b hs.1.1 n F) :=
    ⟨natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l1 (by decide)))
      (by decide) (pbPairLay 1568 3168) (layW_pbPair (by have := hs.1.1; omega) 1568 3168) rfl
      (by decide) (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w [])
      (by rw [unitSer_len]; decide) (sp_unitSer []),
     auth_shcr_prePC_small22 hs.1.1 hs.1.2 hw0 1568 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l2 (by decide)))
      (by decide) (layW_authQ hs.1.1),
     natCdPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l3 (by decide)))
      (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 []),
     natResPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l4 (by decide)))
      (by decide) (pbPairLay 32 1568) (layW_pbPair (by have := hs.1.1; omega) 32 1568) rfl
      (by decide) (by rw [pbPairLay_phaseDesLen]; decide),
     auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l5 (by decide)))
      (by decide) (layW_authQ hs.1.1),
     natFin2PC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l6 (by decide)))
      (by decide) (fin2PairLay (pbPairLay 32 1568))
      (layW_fin2Pair (layW_pbPair (by have := hs.1.1; omega) 32 1568)) rfl (by decide)
      (by rw [fin2Pair_pbPair_phaseDesLen]; decide) (pbSer w 1568 [])
      (by rw [pbSer_len]; decide) (sp_pbSer 1568 [])⟩
  let H := shcrAuth1KeyKindProgH S b
  let P0 := clampIn2 H
  let P1 := canonAuthPrimR2 tightWidths P0
  have pb1 := authPhaseB_clampPhase1 (shcrAH_init_pb S b)
  have pb4 := authPhaseB_clampPhase3 (shcrAH_resume_pb S b)
  have pb6 := authPhaseB_clampPhase3 (shcrAH_finish_pb S b)
  dsimp only [authPqMFRedsOf, canonAuShcrR2, pqECNatAuthPrimG]
  exact generic_auth_res2_408G (I := pqAuthPrimIface)
    (bits_stepCostBudget_le_408_of_unboundedAuthSide hs) (auAuthPrimCapG authAnsCap) authAnsCap
    hs.1.1 hs.1.2
    (fun g => le_trans (auPTagCapG_le (by decide) g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2)
    (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    P0 P1
    (canonAuthPrimC_stats tightWidths P0.init)
    (canonAuthPrimC_stats tightWidths P0.handlePre)
    (canonAuthPrimC_stats tightWidths P0.chDone)
    (canonAuthPrimC_stats tightWidths P0.resume)
    (canonAuthPrimC_stats tightWidths P0.handlePost)
    (canonAuthPrimC_stats tightWidths P0.finish)
    (canonAuShcrNatRC2 S b hs.1.1 n F) F.shcrKsPre F.shcrKsPost hrc
    ⟨⟨le_trans l1 (by decide), r1⟩, ⟨le_trans l2 (by decide), r2⟩, ⟨le_trans l3 (by decide), r3⟩,
     ⟨le_trans l4 (by decide), r4⟩, ⟨le_trans l5 (by decide), r5⟩, ⟨le_trans l6 (by decide), r6⟩⟩
    pb1 (shcrAH_handlePre_pb S b) (shcrAH_chDone_pb S b)
    pb4 (shcrAH_handlePost_pb S b) pb6
    (by have h0 := size_clampIn2_le H
        have h1 := shcrAuth1KeyKindProgH_size_le S b
        dsimp only [P0, H, clampExprSize] at h0 ⊢; omega)
    (by decide) (by decide) (by decide) (by decide)

/-- **10. `authPqMFRedsOf.cpa` (`cpaH`, 2-stage) tight `descBits ≤ 2 ^ 30 ∧
256 * descBits ≤ 2 ^ 38`**. -/
theorem authPqMFRedsOf_cpa_desc_le_38 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsOf S b hs.1.1 n F).cpa.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsOf S b hs.1.1 n F).cpa.descBits ≤ 2 ^ 38 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  obtain ⟨⟨l1, r1⟩, ⟨l2, r2⟩, ⟨l3, r3⟩, ⟨l4, r4⟩, ⟨l5, r5⟩, ⟨l6, r6⟩⟩ :=
    cpaH_phases_le (cap := authAnsCap) S b tightWidths hs.1.1 hw0
  have hrc : RedCode2Small22 12000 776 (canonAuCpaNatRC2 S b hs.1.1 n F) :=
    ⟨natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l1 (by decide)))
      (by decide) unitLay (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
     auth_cpa_prePC_small22 hs.1.1 hs.1.2 hw0 authMaxAdLen authMaxMsgLen authMaxMsgLen
      _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l2 (by decide)))
      (by decide) (layW_authQ hs.1.1),
     natCdPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l3 (by decide)))
      (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
      (by rw [pbTripleSer_root_len]; decide)
      (sp_pbTripleSer authMaxAdLen authMaxMsgLen authMaxMsgLen []),
     natResPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l4 (by decide)))
      (by decide) (optPbLay authMaxWireLen) (layW_optPb (by have := hs.1.1; omega) authMaxWireLen)
      rfl (by decide) (by rw [optPbLay_phaseDesLen]; decide),
     auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l5 (by decide)))
      (by decide) (layW_authQ hs.1.1),
     natFin2PC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB
      (le_trans (Nat.le_of_eq (compLen_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap _))
        (le_trans l6 (by decide)))
      (by decide) (fin2PairLay (optPbLay authMaxWireLen))
      (layW_fin2Pair (layW_optPb (by have := hs.1.1; omega) authMaxWireLen)) rfl (by decide)
      (by rw [fin2Pair_optPb_phaseDesLen]; decide) (boolSer w [])
      (by rw [boolSer_len]; decide) (sp_boolSer [])⟩
  exact generic_auth_res2_408G (I := pqAuthPrimIface)
    (bits_stepCostBudget_le_408_of_unboundedAuthSide hs) (auAuthPrimCapG authAnsCap) authAnsCap
    hs.1.1 hs.1.2
    (fun g => le_trans (auPTagCapG_le (by decide) g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2)
    (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (aeadCpa1KeyKindProgH S b) (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
    (canonAuthPrimC_stats tightWidths (aeadCpa1KeyKindProgH S b).init)
    (canonAuthPrimC_stats tightWidths (aeadCpa1KeyKindProgH S b).handlePre)
    (canonAuthPrimC_stats tightWidths (aeadCpa1KeyKindProgH S b).chDone)
    (canonAuthPrimC_stats tightWidths (aeadCpa1KeyKindProgH S b).resume)
    (canonAuthPrimC_stats tightWidths (aeadCpa1KeyKindProgH S b).handlePost)
    (canonAuthPrimC_stats tightWidths (aeadCpa1KeyKindProgH S b).finish)
    (canonAuCpaNatRC2 S b hs.1.1 n F) F.cpaKsPre F.cpaKsPost hrc
    ⟨⟨le_trans l1 (by decide), r1⟩, ⟨le_trans l2 (by decide), r2⟩, ⟨le_trans l3 (by decide), r3⟩,
     ⟨le_trans l4 (by decide), r4⟩, ⟨le_trans l5 (by decide), r5⟩, ⟨le_trans l6 (by decide), r6⟩⟩
    (cpaH_init_pb S b) (cpaH_handlePre_pb S b) (cpaH_chDone_pb S b)
    (cpaH_resume_pb S b) (cpaH_handlePost_pb S b) (cpaH_finish_pb S b)
    (le_trans (aeadCpa1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (by decide) (by decide) (by decide) (by decide)

end TightDescAndRedGen

/-! ## 4. Hoisted `CanonKeyIndKernelSimH` → `KeyIndAdvLinkSpqr` & `AuthCompileSimHolesPqMF` → `AuthAdvLinkSpqr` -/

section HoistedLinks

/-- **Hoisted canonical `KeyInd` kernel-simulation contract (`CanonKeyIndKernelSimH`):**
identical to `KeyIndKernelSim.CanonKeyIndKernelSim` except `shcr_kernel` targets the **hoisted**
`shcrKeyInd1KeyKindAtomicProgH S b` (`canonKiShcrHR2`), eliminating all loop primitive queries! -/
structure CanonKeyIndKernelSimH (S : Setup) (b : QueryBudget) (w cap : Nat) (hw : 0 < w)
    (R : KeyIndReds) (A : BoundedAdv (KeyIndAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativeSigDdhAns cap)
        (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
        (sigWire (keyIndGame S)) R.sig w b.q_total A.1.run pk
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativeSigDdhAns cap)
        (canonAuthSigDdhR tightWidths
          (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
        (gdhWire (keyIndGame S)) R.gdh w b.q_total A.1.run (U, V)
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativePrimAns cap)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
        (shcrYOK P) (shcrWire (keyIndGame S)) R.shcr w b.q_total A.1.run (pk, sk)

/-- Shared Arm-2 (`KeyInd.shcr`, hoisted `shcrKeyInd1KeyKindAtomicProgH`) `RunEqD2` from `KernelSim2`. -/
theorem keyIndShcrH_runEqD2_canon {S : Setup} {b : QueryBudget} {w nAns cap : Nat}
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    {R : TwoStageRAMTransducer} {A : BoundedAdv (KeyIndAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {pk sk : Bytes}
    (hkp : pk.length ≤ 1568 ∧ sk.length ≤ 3168)
    (hShcrK : KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
      (keyIndNativePrimAns cap)
      (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (shcrYOK P) (shcrWire (keyIndGame S)) R w b.q_total A.1.run (pk, sk)) :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ()) (shcrYOK P)
      (capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (R.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => A.1.run) (pk, sk) b.q_total))
      (fun st y => capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (R.eval2 w RAMMacros.none (shcrWire (keyIndGame S)) st y b.q_total))
      ((shcrKeyInd1KeyKindAtomicProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (shcrKeyInd1KeyKindAtomicProg S b).eval2 m y b.q_total false) := by
  let fp : SampFn pqAuthPrimIface := pqBaseSampFn w hw
  let RdCH := canonAuthPrimR2 tightWidths
    (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)))
  obtain ⟨hY₁, hY₂⟩ := reSampR2_authPrim_primBounded (q := b.q_total)
    (q_prim := primQueryBudget S b) fp RdCH
    ((CanonComp.canonAuthPrimR2_totalQueries tightWidths (fun _ => rfl) _ b.q_total).le.trans
      ((pqPrimToAuthR2_totalQueries (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)) b.q_total).le.trans
        ((totalQueries_clampIn2 _ _ _ _).le.trans (shcrKeyInd1KeyKindAtomicProgH_q_prim S b))))
  have hK := kernelSim2_mono_ans (pqAuthPrimWireSecW tightWidths) fp
    (fun _ _ _ => keyIndNativePrimAns_of_ansPred hw hwc hnc) RdCH (shcrYOK P)
    (shcrWire (keyIndGame S)) R w b.q_total A.1.run (pk, sk) hShcrK
  have hStage := runEqD2_wire_of_kernelSim2
    (Good₁ := fun impl => impl = primBaseImpl P)
    (Good₂ := fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
    (pqAuthPrimWireSecW tightWidths)
    pqAuthPrim_tight_wireCompat fp (keyIndPrimAnsPred w nAns) RdCH (shcrYOK P)
    (shcrWire (keyIndGame S)) rfl rfl R w b.q_total A.1.run (pk, sk) hK ![isPrimQuery₀]
    ![primQueryBudget S b] ![primQueryBudget S b] (capDefault PrimBaseSpec)
    (keyIndPrimAnsPred_default hw h12 h16)
    (fun impl himpl g x u hu => by
      subst himpl; exact keyIndPrimAnsPred_primBaseImpl hP hw h12 h16 g x u hu)
    (fun σ impl₂ s ⟨hσ, himpl, hs⟩ => by
      cases hσ; cases himpl; cases hs
      exact ⟨fun _ => True, answersInSInv_keyIndPrim_capChalS hP hw h12 h16 _, trivial⟩)
    (fun j => by fin_cases j; exact hY₁ _ _)
    (fun m y _ j => by fin_cases j; exact hY₂ m y)
  have hCanon2 := reSampR2_canonAuthPrimR2_runEqD2
    (Good₁ := fun impl => impl = primBaseImpl P)
    (Good₂ := fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
    (YOK := shcrYOK P) tightWidths fp
    (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)))
    (by rw [pqPrimToAuthR2_clampIn2]; exact redQueriesIn2_clampIn2 _ _ (shcrKH_toAuth_inRange S b))
    (fun _ => A.1.run) (pk, sk) b.q_total b.q_total false
  have hSamp2 := runEqD2_reSampR2
    (Good₁ := fun impl => impl = primBaseImpl P)
    (Good₂ := fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
    (YOK := shcrYOK P) fp (pqBaseSampFn_deq w hw)
    (fun impl himpl m => by
      subst himpl; dsimp only
      have hsq : simulateQ (primBaseImpl P) (query (Sum.inl m)) =
          primBaseImpl P (Sum.inl m) := by
        change simulateQ (primBaseImpl P) (liftM (OracleSpec.query (Sum.inl m))) = _; simp
      rw [hsq, primBaseImpl_inl])
    (fun σ impl s ⟨hσ, himpl, hs⟩ => by
      cases hσ; cases himpl; cases hs; exact coinUnif_primBaseImpl P)
    (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))) (fun _ => A.1.run) (pk, sk)
    b.q_total b.q_total false
  have hH := (((hStage.trans hCanon2).trans hSamp2).trans
      (runEqD2_pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)) A.1.run (pk, sk)
        b.q_total b.q_total false)).trans
    (runEqD2_clampIn2 (fun _ hy => clampFixedBounded_of_shcrYOK hP hy)
      (shcrKeyInd1KeyKindAtomicProgH S b) (fun _ => A.1.run)
      (clampFixedBounded_shcr1 (ps := (pk, sk)) hkp) b.q_total b.q_total false)
  exact hH.trans (shcrKeyInd1KeyKindAtomicProgH_shcr_elim S P b (shcrYOK P) (fun _ => A.1.run)
    (pk, sk) b.q_total b.q_total false)

/-- **Unconditional `KeyIndAdvLink` from hoisted `CanonKeyIndKernelSimH`:**
discharges `KeyInd.sig`, hoisted `KeyInd.shcr` (via `shcrKeyInd1KeyKindAtomicProgH_q_prim`,
`reSampR2_canon_shcrKH_eval*`, and `shcrKeyInd1KeyKindAtomicProgH_shcr_elim`), and `KeyInd.gdh`. -/
theorem keyIndAdvLink_of_canonKernelSimH {S : Setup} {b : QueryBudget} {w nAns cap : Nat}
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : CanonKeyIndKernelSimH S b w cap hw R A) :
    KeyIndAdvLink S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
  let GoodS : Primitives → ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ _ chal s =>
    CoinUnif (fun m => Js.fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s
  refine Link.keyIndAdvLink_of_armRunEq GoodS GoodS ?_ ?_ ?_ ?_ ?_
  · intro P hP pk hpk
    have hpkLen : SigInHonest pk := by
      obtain ⟨sk0, hsk0⟩ := hpk; exact hsk0 ▸ (hP.x25519Base_len sk0).le
    exact KeyIndKernelSim.keyIndSig_runEqD_canon hw hwc hnc hpkLen (hSim.sig_kernel pk hpkLen)
  · intro P hP sk
    exact ⟨coinUnif_capChalS_primL _ _ Link.sigCap_coin_false _
        (coinUnif_sigReal P P.isValidDhTriple sk),
      fun _ => True, answersInSInv_keyIndSigReal hP P.isValidDhTriple sk hw h12 h16 _, trivial⟩
  · intro P hP pk sk hkp
    exact keyIndShcrH_runEqD2_canon hw h12 h16 hwc hnc hP hkp (hSim.shcr_kernel pk sk hkp P hP)
  · intro P hP U V hUV
    have hUVLen : GdhInHonest (U, V) := by
      obtain ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩⟩ := hUV
      exact ⟨hu0 ▸ (hP.x25519Base_len u0).le, hv0 ▸ (hP.x25519Base_len v0).le⟩
    exact KeyIndKernelSim.keyIndGdh_runEqD_canon hw hwc hnc hUVLen (hSim.gdh_kernel U V hUVLen)
  · intro P hP sc
    exact ⟨coinUnif_capChalS_primL _ _ Link.gdhCap_coin_false _
        (coinUnif_gdhReal P P.isValidDhTriple sc),
      fun _ => True, answersInSInv_keyIndGdhReal hP P.isValidDhTriple sc hw h12 h16 _, trivial⟩

/-- `KeyIndAdvLinkSpqr` directly from `CanonKeyIndKernelSimH` at `cap := keyIndAnsCap = 2 ^ 17`
under `RAMWordWindow w`. -/
theorem keyIndAdvLinkSpqr_of_canonKernelSimH {S : Setup} {b : QueryBudget} {w : Nat}
    (hW : RAMWordWindow w) {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : CanonKeyIndKernelSimH S b w keyIndAnsCap (by have := hW.1; omega) R A) :
    KeyIndAdvLinkSpqr S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  have hw := hW.1
  have hw' := hW.2
  exact fun P hP _ =>
    keyIndAdvLink_of_canonKernelSimH (nAns := keyIndAnsCap) (by omega)
      (by unfold keyIndAnsCap; omega) (by decide) (by unfold keyIndAnsCap; omega) le_rfl hSim P hP

/-- **Per-tag RES-compatible `Auth` kernel simulation contract (`AuthCanonKernelSimG`):**
instantiates `AuthCanonKernelSimAns` with `nativeAnsAG ... (au*CapG nAns)` while keeping
`AuthDomShort B_msg B_pt B_ct` (`(2 ^ 17, 2 ^ 17, 2 ^ 17)`) completely unchanged. -/
abbrev AuthCanonKernelSimG (S : Setup) (b : QueryBudget)
    (w n nAns B_msg B_pt B_ct : Nat) (hw : 0 < w) (R : AuthReds)
    (A : BoundedAdv (AuthAdversary S) b) : Prop :=
  AuthCanonKernelSimAns S b w n B_msg B_pt B_ct hw
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG nAns))
    (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG nAns))
    (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG nAns))
    (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG nAns)) R A

/-- Unconditional dominance `auBg1 nAns t ≤ auPTagCapG nAns t` across all 19 `AuthPTag`s. -/
theorem auBg1_le_auPTagCapG (nAns : Nat) (t : AuthPTag) :
    auBg1 nAns t ≤ auPTagCapG nAns t := by
  rcases t with t0 | t0 <;> cases t0 <;> dsimp only [auBg1, authBg, auPTagCapG] <;> omega

/-- **Compiled 7-arm `Auth` simulation package over `(pqAuthEMF w, pqECNat*G w hw authAnsCap)`
at `authPqMFRedsOf S b hw n F` (`authAnsCap = 2 ^ 23`, `(B_msg, B_pt, B_ct) = (2 ^ 17, 2 ^ 17, 2 ^ 17)`)**. -/
structure AuthCompileSimHolesPqMF (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) (A : BoundedAdv (AuthAdversary S) b) where
  sig_sim : ∀ pk : Bytes, SigInHonest pk →
    CompiledSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b))) (sigWire (authGame S))
      (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuSigNatRCG S b hw n F) F.sigKs w b.q_total A.1.run pk
  shcr_sim : ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    CompiledSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
      (shcrWire (authGame S))
      (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuShcrNatRC2 S b hw n F) F.shcrKsPre F.shcrKsPost w b.q_total A.1.run (pk, sk)
  gdh_sim : ∀ U V : Bytes, GdhInHonest (U, V) →
    CompiledSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b))) (gdhWire (authGame S))
      (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuGdhNatRCG S b hw n F) F.gdhKs w b.q_total A.1.run (U, V)
  ck_sim : ∀ a0 c0 : Bytes, CkInHonest (a0, c0) →
    CompiledSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) (ckWire (authGame S))
      (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuCkNatRC S b hw n F) F.ckKs w b.q_total A.1.run (a0, c0)
  mk_sim :
    CompiledSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
      (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) (mkWire (authGame S))
      (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
      (canonAuMkNatRC S b hw n F) F.mkKs w b.q_total A.1.run ()
  cpa_sim :
    CompiledSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuCpaNatRC2 S b hw n F) F.cpaKsPre F.cpaKsPost w b.q_total A.1.run ()
  int_sim :
    CompiledSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) (intWire (authGame S))
      (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
      (canonAuHmNatRC S b hw n F) F.intKs w b.q_total A.1.run ()

/-- Any `P` satisfying `SpqrOutBoundedLinear P` satisfies
`SpqrOutBounded2 P (2 ^ 17) (2 ^ 17 + 8192)`. -/
theorem spqrOutBounded2_2pow17_of_linear {P : Primitives}
    (hSend : ∀ k r stA salt? pqMsg, P.spqrInitSend k r = some (stA, salt?, pqMsg) →
      stA.length ≤ k.length + r.length + 8128 ∧ pqMsg.length ≤ k.length + r.length + 8128)
    (hRecv : ∀ k m stB salt?, P.spqrInitRecv k m = some (stB, salt?) →
      stB.length ≤ k.length + m.length + 8160) :
    SpqrOutBounded2 P (2 ^ 17) (2 ^ 17 + 8192) :=
  ⟨fun k r stA salt? pqMsg hk hr hs =>
     let ⟨h1, h2⟩ := hSend k r stA salt? pqMsg hs
     ⟨by omega, by omega⟩,
   fun k m stB salt? hk hm hr =>
     let h1 := hRecv k m stB salt? hr
     by omega⟩

/-- **Unconditional `AuthAdvLinkSpqr` directly from `AuthCanonKernelSimG`** at
`authAnsCap = 2 ^ 23` and `(B_msg, B_pt, B_ct) = (2 ^ 17, 2 ^ 17, 2 ^ 17)` (`B_st = 2 ^ 17 + 8192`),
covering all 19 `AuthPTag`s + challenger tags via `AnswersInSInv` (`PqAuthAnsBg` `pb_bits_le` pair
and triple bounds) while keeping `AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` unchanged. -/
theorem authAdvLinkSpqr_of_canonKernelSim {S : Setup} {b : QueryBudget} {w n : Nat}
    (hW : RAMWordWindow w) {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b}
    (hFit : AllGameQueriesFit n A.1.run)
    (hSim : AuthCanonKernelSimG S b w n authAnsCap (2 ^ 17) (2 ^ 17) (2 ^ 17)
      (by have := hW.1; omega) R A) :
    AuthAdvLinkSpqr S (auth1KeyKindDslFamily S).R.eval b w R A :=
  fun P hP hSpqr =>
    authAdvLinkAtP_of_canonKernelSimAns (B_st := 2 ^ 17 + 8192) (by have := hW.1; omega)
      (by decide : 2 ^ 17 ≤ authAnsCap)
      (by decide : 9 * ((2 ^ 17 + 8192) + 2 ^ 17) + 296 ≤ authAnsCap)
      (by decide : 9 * (2 ^ 17 + 24) + 2 ≤ authAnsCap)
      (by decide : 9 * 2 ^ 17 + 3 ≤ authAnsCap)
      (fun g _ y hy => le_trans
        (pqAuthPrimAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (auBg1_le_auPTagCapG authAnsCap g))
      (fun g _ y hy => le_trans
        (pqAuthSigDdhAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (by rcases g with t | (_ | ⟨⟩)
            · exact auBg1_le_auPTagCapG authAnsCap t
            · exact le_rfl
            · dsimp only [auAuthSigDdhCapG, authSigDdhBg]; decide))
      (fun g _ y hy => le_trans
        (pqPrfMkAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (by rcases g with t | _
            · exact auBg1_le_auPTagCapG authAnsCap t
            · exact le_rfl))
      (fun g _ y hy => le_trans
        (pqPrfHmacAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (by rcases g with t | _
            · exact auBg1_le_auPTagCapG authAnsCap t
            · exact le_rfl))
      hFit hSim (authSigGdhHPrimCap_proved S b A) hP
      (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2)
      (authPrfCpaHElim_proved S P b A)

end HoistedLinks

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
