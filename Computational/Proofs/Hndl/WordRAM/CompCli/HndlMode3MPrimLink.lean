/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import KeyInd1KeyHndlAdvantage appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import KeyIndHndlMPrimRAMWithin, InSecKeyInd1KeyHndlMPrim appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs -- proof-setup: allow-public-import pqxdhHndlKeyIndMPrimBoundδ appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import pqxdhRAMTimeMin appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz appears in public signatures
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrim
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared
import Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer
import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1
import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightReloc
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Touched.NatInvAt
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Mode-3 HNDL `MPrim` Handshake Bridge (`HndlMode3MPrimLink`)

Untrusted, proofs only (`0` `sorry`, strictly `std3` axioms, read-only reuse of HNDL-B1
`Computational/Proofs/Hndl/WordRAM/Pqxdh/`). Compiles the Mode-3 (`roMode = true,
allowRevealDh = true, hybridCheck = false`) HNDL active reductions (`hndlKemCcaRunRed` and
`hndlHkdfPrfRunRed`) directly at arbitrary decoupled `(n_ki, nIO)` satisfying
`hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO` (no `n_ki ≤ ramWireMax` cap and no
`nIO = hndlKeyIndIOBound S b n_ki` equality), certifies `HndlMPrimCert1 (2 ^ 27)` +
`countQuery ≤ 256`, links both reductions through `HndlLink1MPrim`, and combines with
`ActiveHops4.compCliHndl_le_active` to prove:
1. **`keyInd1KeyHndlMPrim_le_bound`**: any `KeyIndHndlMPrimRAMWithin` adversary `B` has
   `KeyInd1KeyHndlAdvantage S MP.P B.1 ≤ pqxdhHndlKeyIndMPrimBoundδ ...`
2. **`inSecKeyInd1KeyHndlMPrim_le_bound`**:
   `InSecKeyInd1KeyHndlMPrim ℓ Pt S MP w n_ki T_B D_B b cAdvK ≤ pqxdhHndlKeyIndMPrimBoundδ ...`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlMode3MPrimLink

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMMacros RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt ansBudgetSum capQ₀ decodeOrDefault evalRAMPhase natFieldBits nativeWire
  ramRunPhase stepFuel supportAnsAt)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ty pqAtomicOps pqAtomicSig
  pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey KemDeltaCorrect
  KeyIndAdversary KeyIndQuery Primitives QueryBudget Setup SetupFits32 isPrimQuery keyIndSpec
  kyberCtLen kyberPkLen primBaseImpl primImpl primQueryBudget primSpec sampleBytes32 sampleDRKey96
  sampleKemKeyGen)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecKeyIndQuery instBitCodecKeyIndResponse
  instBitCodecPrimQuery)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhDescH
  pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive pqxdhTimeH primAnsBudget
  ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfQuery KemIndCca KemIndCcaAdv
  hkdfPrfAnsBudget hkdfPrfExp hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget
  hndlKeyIndAnsBound hndlKeyIndAnsBudget hndlKeyIndIOBound kemCcaAnsBudget kemCcaSpec kemIndCcaExp)
open _root_.CryptoVerification.E2E.Abstract (ModelPrimBundle)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool lawfulBitCodec_unit)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len encode_bytes_len
  encode_drKey_len_of_32 encode_option_none_len encode_option_some_len encode_prod_len
  hkdfDerive96_byte_lens primImpl_shortAnsAt shortAnsAt_sigmaCodec_iff shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW wideSum)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB compileRedB_tFin
  compileRedB_tInit compileRedB_tStep)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireBridge
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats NatPhaseOK compKSB
  compKS_bounds_of_ksb compLen_pqECNatReSamp_le compLitW_reSampC compNodes_reSampC compOpW_reSampC
  compQueries_reSampC compReq_pqECNatReSamp_le_nodes compSamps_reSampC pqOpW1954
  pqTightCompLen_reSampC wordCap_bounds_of_w64)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (PhaseCodeNoQHM QuerySerNoQHM
  noQHM_boolSer noQHM_natFinishPC noQHM_natInitPC noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (compilePhase_raw_pqEMF
  rawStats1_of_compileRedB)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (countHalt countMacro countQuery)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (liftImpl run_liftImpl)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (boolSer_t unitSer_t)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels_tFin
  withKindFuels_tInit withKindFuels_tStep)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts
  supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps
  natFieldBits_two_pow_20_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn pqBaseSampFn_deq
  runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts Arm1RunFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where
  handleChainHaltsByKind_of_inv supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
  (phaseOKG_guarded_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps (assocPred
  reSampR_eval_isQueryBoundP res1_assoc_queryCaps_of_kernelSim1_q wireQueriesWithin_true)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (supportWhere_iso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTSplit_1stage_le_ramTimeSplit pqCanonTUnif pqCanonTUnif_1stage_le_ramTime)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canon1_hp_le_hm
  canonSpace_lt_two_pow_w_of_ramWidthOK natInit_phaseOKG_and_touched_at pqCanonFB pqCanonHB
  pqCanonHm pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  pqCanon_overhead_slack_4x q_total_le_two_pow_192_of_ramWidthOK touched_lt_of_phaseOKG_wireIso
  wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  UnitInHonest isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded liftChalPred pqChalAnsBudget
  pqxdhRAMTimeMin supportHonest)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  primBaseImpl_liftTarget_inl_run primBaseImpl_liftTarget_inr_mem sampleBytes32_len
  simulateQ_routeUnifAssoc_split simulateQ_stateful_capQ_eq_of_restrictAnsAt
  unifAssocBridge_toQueryImpl)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolSer_tS_le keyIndQ_ndesSlopeTD_le
  layW_bool layW_keyIndQ layW_unit unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay boolSer boolSer_bits bool_layEnc
  bool_layOK keyIndGame_decR_encode keyIndQLay keyIndQLay_noList keyIndQ_layEnc keyIndQ_layOK
  unitLay unitSer unitSer_bits unit_layEnc unit_layOK valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (ramRunPhase_transport)
open Computational.Proofs.Hndl.CompCli.Defs (KeyInd1KeyHndlAdvantage)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest KemCcaAnsHonest
  KemCcaInHonest hkdfPrfChalPreds hkdfPrfOracle hndlHkdfPrfWire hndlKemCcaWire kemCcaChalPreds
  kemCcaOracle noQHM_pqHkdfPrfQuerySer noQHM_pqKemCcaQuerySer pqChalAnsBudget_eq_hkdfPrf
  pqChalAnsBudget_eq_kemCca pqHkdfPrfIface pqHkdfPrfQuerySer pqKemCcaIface pqKemCcaQuerySer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (hndlHandlePC hndlKeyIndRSer
  hndlKeyIndRSer_bits kemInLay kemInLay_layConst kemInLay_layEnc kemInLay_layOK kemInLay_laySlope
  kemInLay_noList kemIn_valFitsW_of_fits layW_kemIn noQHM_hndlHandlePC noQHM_hndlKeyIndRSer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlRAMHandleChainHonestResp HndlRes1
  hkdfPrfAdvOf kemCcaAdvOf)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (pqECNatHkdfPrf pqECNatKemCca
  pqHkdfPrfW_bridgeCompat pqHkdfPrfWireSecW pqKemCcaW_bridgeCompat pqKemCcaWireSecW)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (boolLay_ndesSlopeTD_le
  card_touched_le_of_lt compilePhase_hndlHandlePC_tS_eq evalDistEq_bind_right_of_support_loc
  evalRAMPhase_withKindFuels_handle evalRAMPhase_withKindFuels_init eval_reSampR_deq_hkdfPrf
  eval_reSampR_deq_kemCca hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns hndlHandleChainHonestResp_of_inv
  hndlHandlePC_phaseOK20 hndlHkdfPrfNativeAns hndlHp_step0_arith hndlHp_step1_arith
  hndlKemCcaNativeAns hndlKeyIndRSer_t hndlStep_phaseOKG_and_touched_at inOK_of_le_nIO_hndl
  kemCcaAnsHonest_to_hndlKemCcaNativeAns kernelSim1_of_arm1PhaseFacts mem_gsupp_dispatchKeyIndQ_ro
  natFin_phaseOKG_bits_and_touched_at natFinishPC_phaseOK20_bool natInitPC_phaseOK20_kem
  natInitPC_phaseOK20_unit phaseOKG_mono_rel pqHkdfPrf_pqEMF_redGenOK1HT pqKemCca_pqEMF_redGenOK1HT
  queries_reSampR_parts ramWordWindow_ge64 ramWordWindow_ge8 ramWordWindow_le192 ramWordWindow_pos
  reSampR_handle_eq shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns
  shortAnsAt_pqChal_to_hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMDh activeMOn activeMSend bindV
  hndlHkdfPrfActiveRed hndlHkdfPrfActiveRed_handle_ksb hndlHkdfPrfActiveRed_init_ksb
  hndlHkdfPrfHandleC hndlHkdfPrfInitC hndlKemCcaHandleC hndlStateT roQueryArm)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (dslHkdfPrfAdv dslKemCcaAdv)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4 (compCliHndl_le_active)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlRespInv HndlStateInv
  eval_hndlKemCcaClampedRed_eq_of_honest hndlHkdfPrfHonestAns hndlHkdfPrfInitC_inv
  hndlKemCcaClampedInitC hndlKemCcaClampedInitC_inv hndlKemCcaClampedRed
  hndlKemCcaClampedRed_handle_ksb hndlKemCcaClampedRed_init_ksb hndlKemCcaHonestAns
  hndlRespHonest_encode_len_le_budget hndlStateInv_mono hkdfPrfAnsHonest_to_hndlHkdfPrfHonestAns
  kemCcaAnsHonest_to_hndlKemCcaHonestAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv (StateOK
  compFitsW_reSampC_hkdfPrf_iff compFitsW_reSampC_kemCca_iff gsupp_reSampC_hkdfPrf_eq
  gsupp_reSampC_kemCca_eq hndlHkdfPrfHandleC_honest_inv hndlHkdfPrfHandleC_native_inv
  hndlHkdfPrfHandleC_respTag hndlKemCcaHandleC_honest_inv hndlKemCcaHandleC_native_inv
  hndlKemCcaHandleC_respTag)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries (activeMSend_add_12_le_pqCanonQKind0
  hndlHkdfPrfActiveRed_eval_qPrf_bound hndlHkdfPrfActiveRed_eval_qPrim_bound
  hndlHkdfPrfHandleC_compFitsW hndlHkdfPrfHandleC_queries_le hndlHkdfPrfInitC_compFitsW
  hndlHkdfPrfInitC_queries_zero hndlKemCcaClampedInitC_compFitsW hndlKemCcaClampedInitC_queries_zero
  hndlKemCcaClampedRed_eval_qDec_bound hndlKemCcaClampedRed_eval_qPrim_bound
  hndlKemCcaHandleC_compFitsW hndlKemCcaHandleC_queries_le one_le_pqCanonQKind1
  reSampC_hkdfPrfHandle_ro_guarded reSampC_kemCcaHandle_ro_guarded)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX (costAtS_reSampC_hkdfPrfHandle_ro_le
  costAtS_reSampC_kemCcaHandle_ro_le hndlArmSplitNums hndlArmSplitNums_split_le hndlCanonRC
  hndlCanonRC_all_fuels_ok hndlCanonRC_step_def hndlCanonRC_step_parts hndlDelta
  hndlFinishQuadC hndlFinishQuadC_cost_le hndlFinishQuadC_ksb hndlFinishQuadC_queries_zero
  hndlHkdfPrfFinishQuadC_compFitsW hndlHkdfPrfHandleC_cost_le hndlHkdfPrfInitC_cost_le
  hndlHkdfPrfRunRed hndlHkdfPrfRunRed_compReq_le hndlHkdfPrfRunRed_compXB hndlHkdfPrfRunRed_eval
  hndlHkdfPrfRunRed_hndlQueryTag hndlHkdfPrfRunRed_litW_le hndlHkdfPrfRunRed_opsB
  hndlKemCcaClampedInitC_cost_le hndlKemCcaFinishQuadC_compFitsW hndlKemCcaHandleC_cost_le
  hndlKemCcaRunRed hndlKemCcaRunRed_compReq_le hndlKemCcaRunRed_compXB hndlKemCcaRunRed_eval
  hndlKemCcaRunRed_hndlQueryTag hndlKemCcaRunRed_litW_le hndlKemCcaRunRed_opsB
  hndlKeyIndRSer_time_kind0_le hndlKeyIndRSer_time_kind1_le hndlKs hndlXFin stepFuel_kind0_le
  stepFuel_kind1_le)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX (exactX_finishQuad_hkdfPrf_le
  exactX_finishQuad_kemCca_le exactX_hkdfPrfHandle_kind0_le exactX_hkdfPrfHandle_kind1_le
  exactX_hkdfPrfInit_le exactX_kemCcaHandle_kind0_le exactX_kemCcaHandle_kind1_le
  exactX_kemCcaInit_le)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (InSecKeyInd1KeyHndlMPrim
  KeyIndHndlMPrimRAMWithin)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs (pqxdhHndlKeyIndAdvantageBoundActiveδ_mono
  pqxdhHndlKeyIndMPrimBoundδ)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg (HndlMPrimCert1)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrim (hndlLink1MPrim_hkdfPrf
  hndlLink1MPrim_kemCca)

/-! ## §1. Tight `HndlMPrimCert1 (2 ^ 27)` + `countQuery ≤ 256` Builder -/

private theorem pqCanonFB_HB_le_two_pow_192_m3 {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    pqCanonFB w nIO ≤ 2 ^ 192 ∧ pqCanonHB w nIO ≤ 2 ^ 192 := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hOK
  have h4 := pqCanon_overhead_slack_4x S b (w := w) (q_off := q_off) (nIO := nIO)
    (by have := hWin.1; omega)
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  dsimp only [canonSpace, pqCanonHB] at hsp h4 ⊢
  omega

private theorem hndlMPrimCert1_of_ksb {ιT ιW κ : Type} {T : OracleSpec ιT} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {I : Iface pqAtomicSig T} {B : PqIfaceAnsBridge I Wspec}
    {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    {w cap L1 L2 L3 W_sum Q_cnt H_cnt : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : cap ≤ 2 ^ 20)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega))
    (Sr : Computational.Proofs.WordRAM.Native.PqQuerySer.PqIfaceQuerySer B w)
    (hSr : QuerySerNoQHM Sr)
    (R₀ : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List ℕ)
    (hpc1 : NatPhaseOK (2 ^ 20) 12000 776 3 rc.init)
    (hpc2 : NatPhaseOK (2 ^ 20) 12000 388 3 rc.step)
    (hpc3 : NatPhaseOK (2 ^ 20) 12000 388 3 rc.fin)
    (hno1 : PhaseCodeNoQHM rc.init) (hno2 : PhaseCodeNoQHM rc.step) (hno3 : PhaseCodeNoQHM rc.fin)
    {K1 K2 K3 : KStats}
    (hk1 : compKSB K1 R₀.init = true) (hk2 : compKSB K2 R₀.handle = true)
    (hk3 : compKSB K3 R₀.finish = true)
    {litW : ℕ} (hLit : compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish ≤ litW)
    (hL1 : K1.len + 420 * K1.qrys + 12001 ≤ L1)
    (hL2 : K2.len + 420 * K2.qrys + 12001 ≤ L2)
    (hL3 : K3.len + 420 * K3.qrys + 12001 ≤ L3)
    (hL20 : L1 ≤ 2 ^ 20 ∧ L2 ≤ 2 ^ 20 ∧ L3 ≤ 2 ^ 20)
    (hR1 : 3 + 7 * K1.nodes ≤ 2 ^ 20)
    (hR2 : 3 + 7 * K2.nodes ≤ 2 ^ 20)
    (hR3 : 3 + 7 * K3.nodes ≤ 2 ^ 20)
    (hW : 1552 + litW + (K1.opW + K2.opW + K3.opW) +
      (K1.samps + K2.samps + K3.samps) * (47 * 386) +
      (K1.qrys + K2.qrys + K3.qrys) * (5 * 386) ≤ W_sum)
    (hQ : K1.qrys + K2.qrys + K3.qrys ≤ Q_cnt)
    (hH : Q_cnt + 3 ≤ H_cnt)
    (hLen35 : 2 * (L1 + L2 + L3) + 17 * Q_cnt + 5 * H_cnt + 500 < 2 ^ 35)
    (hDT : (max 52 (29 + 44) + 136) * (L1 + L2 + L3) + W_sum +
      2431 * Q_cnt + 783 * H_cnt + 588 ≤ 2 ^ 27)
    (hQ256 : Q_cnt ≤ 256) :
    let R := withKindFuels (compileRedB 35 w (pqEMF w)
      (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f R₀) rc) ks
    HndlMPrimCert1 (2 ^ 27) R ∧
      countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ 256 := by
  have hw0 : 0 < w := by omega
  have hcapFit : cap < 2 ^ w := by
    calc cap ≤ 2 ^ 20 := hcap
      _ < 2 ^ 64 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  obtain ⟨hN₀, hwN₀, hNN, hcapWC, hnfbN⟩ := wordCap_bounds_of_w64 hw64 hw192 hcapFit
  have hcapN : cap ≤ wordCap w := le_trans hcap hNN
  have mkP : ∀ {Γ t Wpc L} (c : Comp pqAtomicOps I Γ t) (pc : PhaseCode) {K : KStats},
      NatPhaseOK (2 ^ 20) 12000 Wpc 3 pc → PhaseCodeNoQHM pc → compKSB K c = true →
      K.len + 420 * K.qrys + 12001 ≤ L → L ≤ 2 ^ 20 → 3 + 7 * K.nodes ≤ 2 ^ 20 →
      let cm := reSampC f c
      let EC := pqECNatReSamp w hw0 f hI Sr cap
      (compilePhase w (pqEMF w) EC pc cm).length ≤ L ∧
        wideSum (2 ^ 20) (compilePhase w (pqEMF w) EC pc cm) ≤
          Wpc + compLitW c + K.opW + K.samps * (47 * 386) + K.qrys * (5 * 386) ∧
        countQuery (compilePhase w (pqEMF w) EC pc cm) ≤ K.qrys ∧
        countHalt (compilePhase w (pqEMF w) EC pc cm) ≤ K.qrys + 1 ∧
        countMacro (compilePhase w (pqEMF w) EC pc cm) = 0 := by
    intro Γ t Wpc L c pc K hpc hno hk hll hL hrr cm EC
    obtain ⟨hN, hLen, hS, hQ', hO⟩ := compKS_bounds_of_ksb hk
    change Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW pqOpW1954 c ≤ K.opW at hO
    have hcl := compLen_pqECNatReSamp_le (cap := cap) hw64 f hI Sr cm
    have hcr := compReq_pqECNatReSamp_le_nodes (cap := cap) hw64 f hI Sr cm
    rw [pqTightCompLen_reSampC, compQueries_reSampC] at hcl
    rw [compNodes_reSampC] at hcr
    obtain ⟨pl, pw, pq, ph, pm⟩ :=
      compilePhase_raw_pqEMF hw64 hw192 hN₀ hwN₀ hNN le_rfl hcapN f hI Sr hSr hpc hno cm
        (by omega) (by omega)
    rw [compLitW_reSampC, compOpW_reSampC, compSamps_reSampC, compQueries_reSampC] at pw
    rw [compQueries_reSampC] at pq ph
    have hmS : compSamps c * (47 * natFieldBits (wordCap w)) ≤ K.samps * (47 * 386) :=
      Nat.mul_le_mul hS (Nat.mul_le_mul_left 47 hnfbN)
    have hmQ : compQueries c * (5 * natFieldBits (wordCap w)) ≤ K.qrys * (5 * 386) :=
      Nat.mul_le_mul hQ' (Nat.mul_le_mul_left 5 hnfbN)
    dsimp only [cm, EC] at *
    exact ⟨by omega, by omega, by omega, by omega, pm⟩
  obtain ⟨l1, w1, q1, h1, m1⟩ := mkP R₀.init rc.init hpc1 hno1 hk1 hL1 hL20.1 hR1
  obtain ⟨l2, w2, q2, h2, m2⟩ := mkP R₀.handle rc.step hpc2 hno2 hk2 hL2 hL20.2.1 hR2
  obtain ⟨l3, w3, q3, h3, m3⟩ := mkP R₀.finish rc.fin hpc3 hno3 hk3 hL3 hL20.2.2 hR3
  have hRaw := rawStats1_of_compileRedB 35 w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap)
    (reSampR f R₀) rc ks l1 l2 l3
    (show wideSum (2 ^ 20) (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.init (reSampC f R₀.init)) +
          wideSum (2 ^ 20) (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.step (reSampC f R₀.handle)) +
          wideSum (2 ^ 20) (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.fin (reSampC f R₀.finish)) ≤ W_sum by
      omega)
    (show countQuery (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.init (reSampC f R₀.init)) +
          countQuery (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.step (reSampC f R₀.handle)) +
          countQuery (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.fin (reSampC f R₀.finish)) ≤ Q_cnt by
      omega)
    (show countHalt (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.init (reSampC f R₀.init)) +
          countHalt (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.step (reSampC f R₀.handle)) +
          countHalt (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.fin (reSampC f R₀.finish)) ≤ H_cnt by
      omega)
    (show countMacro (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.init (reSampC f R₀.init)) +
          countMacro (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.step (reSampC f R₀.handle)) +
          countMacro (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.fin (reSampC f R₀.finish)) ≤ 0 by
      rw [m1, m2, m3])
  exact ⟨⟨2 ^ 20, 44, L1, L2, L3, W_sum, Q_cnt, H_cnt, hRaw, by decide,
    natFieldBits_two_pow_20_le, hLen35, hDT⟩, hRaw.qrys_le.trans hQ256⟩

private theorem tS0_le_pqCanonTSMax_of_ansIO {S : Setup} {b : QueryBudget} {w nIO : ℕ}
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO) :
    10000 * activeMDh S b + 50000000 ≤ pqCanonTSMax nIO := by
  have h0 := (hndlKeyIndRSer_time_kind0_le (S := S) (b := b) (w := w) (n := 0)
    (r := .inl ()) trivial).2
  unfold pqCanonTSMax hndlKeyIndIOBound at h0
  unfold pqCanonTSMax
  omega

private theorem pqxdhHndlKeyIndAdvantageBoundActiveδ_mono (S : Setup) (q_on : ℕ) (δ : ℝ≥0∞)
    {eCca₁ eCca₂ ePrf₁ ePrf₂ eShcr₁ eShcr₂ : ℝ≥0∞}
    (h1 : eCca₁ ≤ eCca₂) (h2 : ePrf₁ ≤ ePrf₂) (h3 : eShcr₁ ≤ eShcr₂) :
    pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca₁ ePrf₁ eShcr₁ ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca₂ ePrf₂ eShcr₂ := by
  unfold pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive
  dsimp only
  gcongr

/-! ## §2. Active-Mode `KemIndCca` Transducer, Certificate, `HndlRes1`, & Equality -/

private def hndlKemCcaTransducerM3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    {w : ℕ} (hWin : RAMWordWindow w) (n nIO : ℕ) : OracleRAMTransducer :=
  let hw0 : 0 < w := ramWordWindow_pos hWin
  let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
  let EC := pqECNatKemCca w hw0 keyIndAnsCap
  let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
    kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
  withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc)
    (hndlKs S b n)

private theorem hndlMPrimCert1_kemCca_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let R := hndlKemCcaTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO
    HndlMPrimCert1 (2 ^ 27) R ∧
      countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ 256 := by
  dsimp only [hndlKemCcaTransducerM3]
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
  set EC' := pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) keyIndAnsCap
  have hEC : pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap = EC' := rfl
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  obtain ⟨hFB, hHB⟩ := pqCanonFB_HB_le_two_pow_192_m3 hWin hOK
  have hInitEq : (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).init = R₀.init := rfl
  have hHdlEq : (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).handle = R₀.handle := rfl
  have hFinEq : hndlFinishQuadC (C := kemCcaOracle) S b hybridCheck = R₀.finish := rfl
  have hk1 : compKSB _ R₀.init = true :=
    hInitEq ▸ hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck
  have hk2 : compKSB _ R₀.handle = true :=
    hHdlEq ▸ hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck
  have hk3 : compKSB _ R₀.finish = true :=
    hFinEq ▸ hndlFinishQuadC_ksb (C := kemCcaOracle) S b hybridCheck
  have hlen : ∀ {Γ t} (c : Comp pqAtomicOps pqKemCcaIface Γ t) {K : KStats},
      compKSB K c = true → K.len + 420 * K.qrys ≤ 905000 →
      compLen (pqEMF w) EC' (reSampC (pqBaseSampFn w hw0) c) ≤ 905000 := by
    intro Γ t c K hk hK
    have hcl := compLen_pqECNatReSamp_le (cap := keyIndAnsCap) hWin.1 (pqBaseSampFn w hw0) rfl
      (pqKemCcaQuerySer hw0) (reSampC (pqBaseSampFn w hw0) c)
    rw [pqTightCompLen_reSampC, compQueries_reSampC] at hcl
    obtain ⟨-, hL, -, hQ, -⟩ := compKS_bounds_of_ksb hk
    have hq420 : 420 * compQueries c ≤ 420 * K.qrys := Nat.mul_le_mul_left 420 hQ
    exact hcl.trans (by omega)
  have hre1 : (reSampR (pqBaseSampFn w hw0) R₀).init = reSampC (pqBaseSampFn w hw0) R₀.init := rfl
  have hre2 : (reSampR (pqBaseSampFn w hw0) R₀).handle = reSampC (pqBaseSampFn w hw0) R₀.handle := rfl
  have hre3 : (reSampR (pqBaseSampFn w hw0) R₀).finish = reSampC (pqBaseSampFn w hw0) R₀.finish := rfl
  have hL1 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).init ≤ 905000 :=
    hre1.symm ▸ hlen R₀.init hk1 (by decide)
  have hL2 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).handle ≤ 905000 :=
    hre2.symm ▸ hlen R₀.handle hk2 (by decide)
  have hL3 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).finish ≤ 905000 :=
    hre3.symm ▸ hlen R₀.finish hk3 (by decide)
  set rc' := hndlCanonRC hw0 (ramWordWindow_ge64 hWin) (pqEMF w) EC'
    (reSampR (pqBaseSampFn w hw0) R₀) kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
  have hpc1 : NatPhaseOK (2 ^ 20) 12000 776 3 rc'.init :=
    natInitPC_phaseOK20_kem (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).init)
      (xMax := 1000000000) (tD := 70 * (nIO + 1) + 30000) (tS := 10000) (dst := 3)
      hWin.1 hWin.2 hFB hHB (by decide) hL1
  have hpc2 : NatPhaseOK (2 ^ 20) 12000 388 3 rc'.step :=
    hndlHandlePC_phaseOK20 S (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).handle)
      (xMax := 4000000000 * (b.q_total + 1) + 150 * (n + 1)) (tD := 70 * (n + 1) + 30000)
      (tS := 26 * (n + 1) + 50000000) (dst := 3) hWin.1 hWin.2 hFB (by decide) hL2
  have hpc3 : NatPhaseOK (2 ^ 20) 12000 388 3 rc'.fin :=
    natFinishPC_phaseOK20_bool (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).finish)
      (xMax := hndlXFin S b) (tD := 70 * (nIO + 1) + 30000) (tS := 100 * (nIO + 1) + 40000000)
      (dst := 3) hWin.1 hWin.2 hFB (by decide) hL3
  have hno1 : PhaseCodeNoQHM rc'.init :=
    noQHM_natInitPC _ _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) _
  have hno2 : PhaseCodeNoQHM rc'.step :=
    noQHM_hndlHandlePC _ _ _ _ _ _ _ _ _ (noQHM_hndlKeyIndRSer w []) _
  have hno3 : PhaseCodeNoQHM rc'.fin :=
    noQHM_natFinishPC _ _ _ _ _ _ _ _ _ (noQHM_boolSer w []) _
  have hRes := hndlMPrimCert1_of_ksb (cap := keyIndAnsCap)
    (L1 := 14000) (L2 := 245000) (L3 := 31000) (W_sum := 7500000) (Q_cnt := 75) (H_cnt := 78)
    hWin.1 hWin.2 (by unfold keyIndAnsCap; decide)
    (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (noQHM_pqKemCcaQuerySer hw0)
    R₀ rc' (hndlKs S b n) hpc1 hpc2 hpc3 hno1 hno2 hno3
    hk1 hk2 hk3 (hndlKemCcaRunRed_litW_le S hq192 roMode allowRevealDh hybridCheck)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hEC]
  exact hRes

private def kemHpM3 (S : Setup) (b : QueryBudget) (w n nIO c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO +
    ((70 * (nIO + 1) + 30000) +
      (35 * (hndlKemCcaClampedInitC S b).cost + 1000000000)) +
    c0 * hndlDelta S b n 0 + c1 * hndlDelta S b n 1

private def kemInvM3 (S : Setup) (b : QueryBudget) (w n nIO : ℕ) (_k : ℕ) (rem : Fin 2 → ℕ)
    (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (pqCanonHB w nIO)
    (kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro nIO n) (hndlStateT S) snap st

private theorem kemInLay_ndesSlopeTD_le_m3 {w nIO L : ℕ} (hw192 : w ≤ 192) (hL : L ≤ nIO) :
    ndesSlopeTD kemInLay w L ≤ 70 * (nIO + 1) + 30000 := by
  simp only [ndesSlopeTD, kemInLay_laySlope, kemInLay_layConst]
  omega

private theorem kemHpM3_add_fin_le_hm (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO c0 c1 : ℕ}
    (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    kemHpM3 S b w n nIO c0 c1 +
      ((70 * (nIO + 1) + 30000) +
        (35 * (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).finish.cost + hndlXFin S b)) ≤
      pqCanonHm S b b.q_ro nIO n := by
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  have hIC := hndlKemCcaClampedInitC_cost_le S b
  have hFC := hndlFinishQuadC_cost_le (C := kemCcaOracle) S b hybridCheck
  have hMquad : activeMOn S b ≤ activeMOn S b * (activeMOn S b + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hFix : 35 * ((hndlKemCcaClampedInitC S b).cost +
      (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).finish.cost) ≤
      8000 * (hndlArmSplitNums S b).cFix + 200000000 := by
    change 35 * ((hndlKemCcaClampedInitC S b).cost +
      (hndlFinishQuadC (C := kemCcaOracle) S b hybridCheck).cost) ≤
      8000 * (1000 * (activeMOn S b * (activeMOn S b + 1)) + 1000) + 200000000
    omega
  exact canon1_hp_le_hm S b (w := w) (n := n) (nIO := nIO) (q_off := b.q_ro)
    (cInit := (hndlKemCcaClampedInitC S b).cost)
    (cFin := (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).finish.cost)
    (xFin := hndlXFin S b) (mult := 8000) (kSl0 := 250) (kSl1 := 150) (constOn := 6800050000)
    (by have := hWin.1; omega) hn hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide)
    (by unfold hndlXFin activeMOn keyIndKindCounts; dsimp only; omega)
    (hndlArmSplitNums S b) hFix (hndlArmSplitNums_split_le S b)

private theorem hndlKemCcaHandleC_ro_resp_shape_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st) (sec : Bytes)
    {v : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface (hndlKemCcaNativeAns keyIndAnsCap)
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)))) :
    v.1 = .inl () ∨
      ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
        DrKeyLenLe 14563 dk := by
  have hInv := (hndlKemCcaHandleC_native_inv S b roMode allowRevealDh hSt (.roQuery sec) hv).1
  have hRo := mem_gsupp_dispatchKeyIndQ_ro S sec hv
  dsimp only [roQueryArm] at hRo
  cases roMode
  · simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hRo
    left; exact congrArg Prod.fst (mem_gsupp_pure hRo)
  · simp only [↓reduceIte, bindV, wireEval] at hRo
    obtain ⟨dk, -, hv'⟩ := mem_gsupp_bind hRo
    have hV1 : v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) :=
      congrArg Prod.fst (mem_gsupp_pure hv')
    right; refine ⟨dk, hV1, ?_⟩; rw [hV1] at hInv; exact hInv

private theorem kem_init_both_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (_hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (x : Bytes × Bytes × Bytes) (hx : ((hndlKemCcaWire (keyIndGame S)).cIn.encode x).length ≤ nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqKemCcaWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
    let R' := reSampR f R₀
    let EC := pqECNatKemCca w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
    PhaseOKG (I := reSampI pqKemCcaIface f) w RAMMacros.none sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
      (RAMSnapshot.empty numRegs) ((hndlKemCcaWire (keyIndGame S)).cIn.encode x) R'.init
      (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × (hndlStateT S).denote) =>
        ((hndlKemCcaWire (keyIndGame S)).withBridge (wireBridgeT (reSampI pqKemCcaIface f))).cAIn.decodeOut p.1 = q.1 ∧
          kemInvM3 S b w n nIO b.q_total (keyIndKindCounts b) p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqKemCcaIface f)) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
          (RAMSnapshot.empty numRegs) ((hndlKemCcaWire (keyIndGame S)).cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b b.q_ro nIO) := by
  intro hw0 hw64 f ws R₀ R' EC rc
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hRedGen := pqKemCca_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlKemCcaRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlKemCcaRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).1
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ hx
  have hHm : kemHpM3 S b w n nIO 0 0 ≤ pqCanonHm S b b.q_ro nIO n := by
    have h1 := kemHpM3_add_fin_le_hm S b roMode allowRevealDh hybridCheck hWin hn hOK
      (Nat.zero_le _) (Nat.zero_le _)
    omega
  have hcostEq : R'.init.cost = R₀.init.cost := by
    change (reSampC f R₀.init).cost = R₀.init.cost
    exact cost_reSampC f R₀.init
  have hInitCost : R₀.init.cost = (hndlKemCcaClampedInitC S b).cost := rfl
  have hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqKemCcaIface f) w sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      R'.init (.cons x .nil) :=
    (compFitsW_reSampC_kemCca_iff hw0 sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      R₀.init (.cons x .nil)).mpr (hndlKemCcaClampedInitC_compFitsW hWin hOK x hx)
  have hEx := exactX_kemCcaInit_le S b roMode allowRevealDh hybridCheck hWin x
  have hboth := natInit_phaseOKG_and_touched_at (I := reSampI pqKemCcaIface f)
    (B := canonSpace S b b.q_ro nIO) hw0 RAMMacros.none sEnc (hndlKemCcaNativeAns keyIndAnsCap)
    (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) EC R'.init)
    (kemHpM3 S b w n nIO 0 0) (pqCanonHm S b b.q_ro nIO n) 1000000000
    (35 * (hndlKemCcaClampedInitC S b).cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (compileRedB 35 w (pqEMF w) EC R' rc).tInit
    (pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega))
    kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) kemInLay_noList
    (unitSer w []) (unitSer_t w []) R'.init (hRedGen.init hXB) le_rfl (nativeWire ()).decodeOut
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 (by unfold pqCanonTSMax; omega) hOK)
    (pqCanonLayoutOK (hndlKemCcaRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).1)
    (by dsimp only [kemHpM3]; omega) hHm
    ((hndlKemCcaWire (keyIndGame S)).cIn.encode x) hin (kemInLay_layEnc x).symm
    (kemInLay_layOK x) (kemIn_valFitsW_of_fits x hin.1)
    (kemInLay_ndesSlopeTD_le_m3 (ramWordWindow_le192 hWin) hx) (unitSer_tS_le w)
    (fun _ => rfl)
    (by change 35 * R'.init.cost + _ ≤ _; rw [hcostEq, hInitCost]; exact Nat.add_le_add_left hEx _)
    (by simp only [compileRedB_tInit, hcostEq, hInitCost]; rfl) hfits
  refine ⟨phaseOKG_mono_rel hboth.1 fun p q ⟨h1, h2⟩ => ⟨h1, le_rfl, le_rfl, ?_⟩, hboth.2⟩
  rw [Nat.sub_self, Nat.sub_self]; exact h2

private theorem kem_fin_both_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO B : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO) (hnIO : 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote)
    (c₀ : Bool) (hInv : kemInvM3 S b w n nIO k rem snap st)
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqKemCcaWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
    let R' := reSampR f R₀
    let EC := pqECNatKemCca w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
    PhaseOKG (I := reSampI pqKemCcaIface f) w RAMMacros.none sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (compileRedB 35 w (pqEMF w) EC R' rc).finishP (compileRedB 35 w (pqEMF w) EC R' rc).tFin
      snap ((hndlKemCcaWire (keyIndGame S)).cAOut.encode c₀) R'.finish
      (.cons st (.cons c₀ .nil)) id
      (fun p o => p.1 = (boolSer w []).bits o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqKemCcaIface f)) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) EC R' rc).finishP (compileRedB 35 w (pqEMF w) EC R' rc).tFin
          snap ((hndlKemCcaWire (keyIndGame S)).cAOut.encode c₀)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 hw64 f ws R₀ R' EC rc
  let _ := ws.domCodec
  let _ := ws.pairCodec
  obtain ⟨_, _, hNInv⟩ := hInv
  have hRedGen := pqKemCca_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlKemCcaRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlKemCcaRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).2.2
  have hcLen : ((hndlKemCcaWire (keyIndGame S)).cAOut.encode c₀).length ≤ nIO := by
    change (BitCodec.encode c₀).length ≤ nIO; rw [encode_bool_len]; omega
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ hcLen
  have hcostEq : R'.finish.cost = R₀.finish.cost := by
    change (reSampC f R₀.finish).cost = R₀.finish.cost
    exact cost_reSampC f R₀.finish
  have hHm := kemHpM3_add_fin_le_hm S b roMode allowRevealDh hybridCheck hWin hn hOK
    (Nat.sub_le (keyIndKindCounts b 0) (rem 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem 1))
  have hEx := exactX_finishQuad_kemCca_le S b roMode allowRevealDh hybridCheck hWin hS hSt c₀
  have hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqKemCcaIface f) w sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      R'.finish (.cons st (.cons c₀ .nil)) :=
    (compFitsW_reSampC_kemCca_iff hw0 sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      R₀.finish (.cons st (.cons c₀ .nil))).mpr
      (hndlKemCcaFinishQuadC_compFitsW hybridCheck hS hWin hOK hSt c₀)
  exact natFin_phaseOKG_bits_and_touched_at (J := reSampI pqKemCcaIface f) (B := B) hw0
    (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
    (compReq (pqEMF w) EC R'.finish)
    (kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro nIO n) (hndlXFin S b) (35 * R₀.finish.cost + hndlXFin S b)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000) (compileRedB 35 w (pqEMF w) EC R' rc).tFin
    ((pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega)).trans hB)
    boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) R'.finish (hRedGen.finish hXB) le_rfl
    (fun _ => True) (fun _ _ => trivial)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 (by unfold pqCanonTSMax; omega) hOK)
    (pqCanonLayoutOK (hndlKemCcaRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).2.2)
    hHm (fun o _ => (boolSer_tS_le w nIO o).trans (by omega))
    snap htch0 hNInv ((hndlKemCcaWire (keyIndGame S)).cAOut.encode c₀) hin (bool_layEnc c₀).symm
    (bool_layOK c₀) (valFitsW_of_noNatList sEnc boolLay rfl c₀ (by rw [bool_layEnc]; exact hin.1))
    (by show ndesSlopeTD boolLay w (BitCodec.encode c₀).length ≤ _
        rw [encode_bool_len]; exact boolLay_ndesSlopeTD_le (ramWordWindow_le192 hWin))
    (by change 35 * R'.finish.cost + _ ≤ _; rw [hcostEq]; exact Nat.add_le_add_left hEx _)
    (by simp only [compileRedB_tFin, hcostEq]; rfl) hfits

private theorem kem_step_both_gen_m3 (S : Setup) (b : QueryBudget) {w n nIO B : ℕ}
    {σ : Ty pqAtomicSig} (hWin : RAMWordWindow w)
    [cDom : BitCodec (Σ g : (reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin))).Tag,
      ((reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin))).dom g).denote)]
    [cPair : BitCodec (Σ q : (Σ g : (reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin))).Tag,
      ((reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin))).dom g).denote),
      (wireSpec (reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))).Range q)]
    (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : σ.denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hr0 : rem 0 ≤ keyIndKindCounts b 0) (hr1 : rem 1 ≤ keyIndKindCounts b 1)
    (hNInv : NatInvAt w sEnc (pqCanonHB w nIO)
      (kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (pqCanonHm S b b.q_ro nIO n) σ snap st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B)
    (cm : Comp pqAtomicOps (reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
      [σ, (pqKeyIndCodec S).Q] (.prod (pqKeyIndCodec S).R σ))
    (rcStep : PhaseCode)
    (hStepPre : rcStep.tPre = (70 * (n + 1) + 30000) + 5)
    (hStepXMax : rcStep.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hStepSuf : rcStep.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)))
    (hPC_eq : ∀ tS,
      compilePhase w (pqEMF w) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap)
        (hndlHandlePC (ramWordWindow_pos hWin) (pqCanonFB w nIO)
          (compReq (pqEMF w) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
          (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (compLen (pqEMF w) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S (ramWordWindow_ge64 hWin))
          (hndlKeyIndRSer w []) 3) cm =
      compilePhase w (pqEMF w) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) rcStep cm)
    (hHdlC : cm.cost ≤ 50000 * (activeMOn S b + 1))
    (hLayout : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (compReq (pqEMF w) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm))
    (hg : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT
      (wireAnsPred (I := reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
        (hndlKemCcaNativeAns keyIndAnsCap))
      w RAMMacros.none sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w (pqEMF w)
        (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
      (compLen (pqEMF w) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
      (compReq (pqEMF w) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
      (fun ρ => 35 * costAtS cm ρ +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
          (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w)
          (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm ρ) cm)
    (hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
      w sEnc (hndlKemCcaNativeAns keyIndAnsCap) cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (htB0 : keyIndQueryKind t = 0 →
      35 * costAtS cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
          (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w)
          (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * cm.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1)))
    (htB1 : keyIndQueryKind t ≠ 0 →
      35 * costAtS cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
          (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w)
          (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap) cm
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * 500 + (49 * (n + 1) + 9100000))
    (hResp0 : ∀ v ∈ gsupp (reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
        (hndlKemCcaNativeAns keyIndAnsCap)
        (wireEval cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      HndlRespInv S b 14563 v.1)
    (hResp1 : ∀ sec, t = .roQuery sec →
      ∀ v ∈ gsupp (reSampI pqKemCcaIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
        (hndlKemCcaNativeAns keyIndAnsCap)
        (wireEval cm (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))),
      v.1 = .inl () ∨
        ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let EC := pqECNatKemCca w hw0 keyIndAnsCap
    let fuel := stepFuel w (phaseFuel 35 rcStep cm) (hndlKs S b n) (keyIndGame S) t
    PhaseOKG (I := reSampI pqKemCcaIface f) w RAMMacros.none sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (compilePhase w (pqEMF w) EC rcStep cm) fuel snap ((keyIndGame S).encQ t)
      cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (pqKeyIndCodec S).R.denote × σ.denote) =>
        p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
          (Function.update rem kk (rem kk - 1)) 0 ≤ keyIndKindCounts b 0 ∧
          (Function.update rem kk (rem kk - 1)) 1 ≤ keyIndKindCounts b 1 ∧
          NatInvAt w sEnc (pqCanonHB w nIO)
            (kemHpM3 S b w n nIO
              (keyIndKindCounts b 0 - (Function.update rem kk (rem kk - 1)) 0)
              (keyIndKindCounts b 1 - (Function.update rem kk (rem kk - 1)) 1))
            (pqCanonHm S b b.q_ro nIO n) σ p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqKemCcaIface f)) w RAMMacros.none
          (compilePhase w (pqEMF w) EC rcStep cm) fuel snap ((keyIndGame S).encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 f EC fuel
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ (hq.trans hn)
  have htD : ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    (keyIndQ_ndesSlopeTD_le S t hq).trans (by have := ramWordWindow_le192 hWin; omega)
  have hqEnc : (keyIndGame S).encQ t =
      Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc (keyIndQLay S) ((pqKeyIndCodec S).qenc t) :=
    keyIndQ_layEnc S t
  have hqOK := keyIndQ_layOK S t
  have hqFit := valFitsW_of_noNatList sEnc (keyIndQLay S) (keyIndQLay_noList S)
    ((pqKeyIndCodec S).qenc t) (by rw [← hqEnc]; exact hin.1)
  rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
  · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl
    rw [hkk] at hkind hrem ⊢
    have hk0 : keyIndQueryKind t = 0 := Fin.ext hkind
    set rem' := Function.update rem 0 (rem 0 - 1)
    have hr0' : rem' 0 ≤ keyIndKindCounts b 0 := by simp only [rem', Function.update_self]; omega
    have hr1' : rem' 1 ≤ keyIndKindCounts b 1 := by
      simp only [rem', Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; exact hr1
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = (keyIndKindCounts b 0 - rem 0) + 1 := by
      simp only [rem', Function.update_self]; omega
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = keyIndKindCounts b 1 - rem 1 := by
      simp only [rem', Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hHm' : kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤
        pqCanonHm S b b.q_ro nIO n := by
      have h1 := kemHpM3_add_fin_le_hm S b false false false hWin hn hOK
        (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
      omega
    set tB0 := 35 * cm.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1))
    set tS0 := 10000 * activeMDh S b + 50000000
    have htS0_max : tS0 ≤ pqCanonTSMax nIO := tS0_le_pqCanonTSMax_of_ansIO (w := w) hnAns
    have hDelta0 : kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        ((70 * (n + 1) + 30000) + tB0) ≤
        kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) := by
      rw [hsub0, hsub1]; exact hndlHp_step0_arith hHdlC
    have hFuel0 : (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS0 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tPre + tB0 +
      (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS0 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tSuf + 1 ≤ fuel :=
      stepFuel_kind0_le rcStep hStepPre hStepXMax hStepSuf t hkind hHdlC rfl rfl rfl
    have hboth := hndlStep_phaseOKG_and_touched_at (I := reSampI pqKemCcaIface f)
      (B := B) hw0 RAMMacros.none sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) EC cm)
      (kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro nIO n) (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      tB0 (70 * (n + 1) + 30000) tS0 fuel ((pqCanonHm_add_ts_le S b htS0_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S)
      (hndlKeyIndRSer w []) (hndlKeyIndRSer_t w [])
      cm hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id
      (HndlRespInv S b 14563) hResp0
      (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS0_max hOK)
      hLayout hDelta0 hHm'
      (fun r hr => (hndlKeyIndRSer_time_kind0_le (n := 0) hr).1)
      (fun r _ => hndlKeyIndRSer_bits w [] t r)
      snap htch0 hNInv ((keyIndGame S).encQ t) hin hqEnc hqOK hqFit htD (htB0 hk0) hFuel0 hfits
    dsimp only at hboth; rw [hPC_eq tS0] at hboth
    exact ⟨phaseOKG_mono_rel hboth.1 fun p v ⟨h1, h2⟩ => ⟨h1, hr0', hr1', h2⟩, hboth.2⟩
  · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl
    rw [hkk] at hkind hrem ⊢
    have hk1ne : keyIndQueryKind t ≠ 0 := by
      intro he; change (keyIndQueryKind t).val = 1 at hkind; rw [he] at hkind; cases hkind
    obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
      change (keyIndQueryKind t).val = 1 at hkind
      cases t with
      | roQuery sec => exact ⟨sec, rfl⟩
      | _ => simp [keyIndQueryKind] at hkind
    set rem' := Function.update rem 1 (rem 1 - 1)
    have hr0' : rem' 0 ≤ keyIndKindCounts b 0 := by
      simp only [rem', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; exact hr0
    have hr1' : rem' 1 ≤ keyIndKindCounts b 1 := by simp only [rem', Function.update_self]; omega
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = keyIndKindCounts b 0 - rem 0 := by
      simp only [rem', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = (keyIndKindCounts b 1 - rem 1) + 1 := by
      simp only [rem', Function.update_self]; omega
    have hHm' : kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤
        pqCanonHm S b b.q_ro nIO n := by
      have h1 := kemHpM3_add_fin_le_hm S b false false false hWin hn hOK
        (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
      omega
    set tB1 := 35 * 500 + (49 * (n + 1) + 9100000)
    set tS1 := 15000000
    have htS1_max : tS1 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
    have hDelta1 : kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        ((70 * (n + 1) + 30000) + tB1) ≤
        kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) := by
      rw [hsub0, hsub1]; exact hndlHp_step1_arith
    have hFuel1 : (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS1 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tPre + tB1 +
      (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS1 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tSuf + 1 ≤ fuel :=
      stepFuel_kind1_le rcStep hStepPre hStepXMax hStepSuf (.roQuery sec) hkind
    have hboth := hndlStep_phaseOKG_and_touched_at (I := reSampI pqKemCcaIface f)
      (B := B) hw0 RAMMacros.none sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) EC cm)
      (kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (kemHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro nIO n) (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      tB1 (70 * (n + 1) + 30000) tS1 fuel ((pqCanonHm_add_ts_le S b htS1_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S)
      (hndlKeyIndRSer w []) (hndlKeyIndRSer_t w [])
      cm hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec (.roQuery sec) r)) id
      (fun r => r = .inl () ∨
        ∃ dk, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk)
      (hResp1 sec rfl) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS1_max hOK)
      hLayout hDelta1 hHm'
      (fun r hr => (hndlKeyIndRSer_time_kind1_le (S := S) (b := b) (n := 0) hr).1)
      (fun r _ => hndlKeyIndRSer_bits w [] (.roQuery sec) r)
      snap htch0 hNInv ((keyIndGame S).encQ (.roQuery sec)) hin hqEnc hqOK hqFit htD
      (htB1 hk1ne) hFuel1 hfits
    dsimp only at hboth; rw [hPC_eq tS1] at hboth
    exact ⟨phaseOKG_mono_rel hboth.1 fun p v ⟨h1, h2⟩ => ⟨h1, hr0', hr1', h2⟩, hboth.2⟩
  · omega

private theorem kem_step_both_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO B : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hInv : kemInvM3 S b w n nIO (k + 1) rem snap st)
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqKemCcaWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
    let R' := reSampR f R₀
    let EC := pqECNatKemCca w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
    let fuel := stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t
    PhaseOKG (I := reSampI pqKemCcaIface f) w RAMMacros.none sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (compilePhase w (pqEMF w) EC rc.step R'.handle) fuel snap ((keyIndGame S).encQ t)
      R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote) =>
        p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
          kemInvM3 S b w n nIO k (Function.update rem kk (rem kk - 1)) p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqKemCcaIface f)) w RAMMacros.none
          (compilePhase w (pqEMF w) EC rc.step R'.handle) fuel snap ((keyIndGame S).encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 hw64 f ws R₀ R' EC rc fuel
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  have hRedGen := pqKemCca_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlKemCcaRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlKemCcaRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).2.1
  have hParts := hndlCanonRC_step_parts hw0 hw64 (pqEMF w) EC R' kemInLay
    (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
  have hEqH : R'.handle = reSampC f (hndlKemCcaHandleC S b roMode allowRevealDh) := rfl
  have hEqR : R'.handle = reSampC f R₀.handle := reSampR_handle_eq f R₀
  have hPC : ∀ tS,
      compilePhase w (pqEMF w) EC
        (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC R'.handle)
          (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC R'.handle)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S hw64)
          (hndlKeyIndRSer w []) 3) R'.handle =
      compilePhase w (pqEMF w) EC rc.step R'.handle := fun tS =>
    (compilePhase_hndlHandlePC_tS_eq hw0 (pqEMF w) EC _ _ _ _ _ tS (26 * (n + 1) + 50000000)
      (keyIndQLay S) (layW_keyIndQ S hw64) (hndlKeyIndRSer w []) 3 R'.handle).trans
      (congrArg (fun pc => compilePhase w (pqEMF w) EC pc R'.handle)
        (hndlCanonRC_step_def hw0 hw64 (pqEMF w) EC R' kemInLay
          (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO).symm)
  have hCost : R'.handle.cost ≤ 50000 * (activeMOn S b + 1) :=
    (congrArg (fun c => c.cost) hEqH).trans (cost_reSampC (I := pqKemCcaIface) f _)
      |>.le.trans (hndlKemCcaHandleC_cost_le S hq192 roMode allowRevealDh)
  have hLay : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) EC R'.handle) :=
    pqCanonLayoutOK (w := w) (nIO := nIO) (hndlKemCcaRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).2.1
  have hFits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqKemCcaIface f) w sEnc (hndlKemCcaNativeAns keyIndAnsCap) R'.handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) :=
    (compFitsW_reSampC_kemCca_iff hw0 sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (hndlKemCcaHandleC S b roMode allowRevealDh) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))).mpr
      (hndlKemCcaHandleC_compFitsW roMode allowRevealDh hS hWin hn hOK hSt t hq)
  have hTB0 : keyIndQueryKind t = 0 →
      35 * costAtS R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) EC
          R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * R'.handle.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1)) := fun hk0 =>
    Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _))
      ((congrArg (fun c => Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
        (I := reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) EC
        c (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) hEqR).le.trans
        (exactX_kemCcaHandle_kind0_le S b roMode allowRevealDh hybridCheck hWin hS hSt t hq hk0))
  have hTB1 : keyIndQueryKind t ≠ 0 →
      35 * costAtS R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) EC
          R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * 500 + (49 * (n + 1) + 9100000) := fun hk1ne => by
    obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
      cases t with
      | roQuery sec => exact ⟨sec, rfl⟩
      | _ => simp [keyIndQueryKind] at hk1ne
    exact Nat.add_le_add
      (Nat.mul_le_mul_left 35 (costAtS_reSampC_kemCcaHandle_ro_le S b roMode allowRevealDh hw0 st sec))
      ((congrArg (fun c => Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
        (I := reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) EC
        c (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) hEqR).le.trans
        (exactX_kemCcaHandle_kind1_le S b roMode allowRevealDh hybridCheck hWin hS hSt (.roQuery sec) hq hk1ne))
  have hR0 : ∀ v ∈ gsupp (reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap)
      (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      HndlRespInv S b 14563 v.1 := fun v hv => by
    have hv' : v ∈ gsupp pqKemCcaIface (hndlKemCcaNativeAns keyIndAnsCap)
        (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
      (congrArg (v ∈ ·) (gsupp_reSampC_kemCca_eq hw0 _ _ _)).mp hv
    exact (hndlKemCcaHandleC_native_inv S b roMode allowRevealDh hSt t hv').1
  have hR1 : ∀ sec, t = .roQuery sec →
      ∀ v ∈ gsupp (reSampI pqKemCcaIface f) (hndlKemCcaNativeAns keyIndAnsCap)
        (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))),
      v.1 = .inl () ∨
        ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk := fun sec _ v hv => by
    have hv' : v ∈ gsupp pqKemCcaIface (hndlKemCcaNativeAns keyIndAnsCap)
        (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh) (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) :=
      (congrArg (v ∈ ·) (gsupp_reSampC_kemCca_eq hw0 _ _ _)).mp hv
    exact hndlKemCcaHandleC_ro_resp_shape_m3 S b roMode allowRevealDh hSt sec hv'
  exact kem_step_both_gen_m3 S b hWin hn hnAns hOK rem snap st t kk
    hkind hrem hq hInv.1 hInv.2.1 hInv.2.2 hB htch0 R'.handle rc.step hParts.1 hParts.2.1 hParts.2.2
    hPC hCost hLay (hRedGen.handleAt hXB) hFits hTB0 hTB1 hR0 hR1

private noncomputable def kemPhaseFactsM3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqKemCcaWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
    let R' := reSampR f R₀
    let EC := pqECNatKemCca w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
    Arm1PhaseFacts b w n nIO (keyIndKindCounts b) (hndlKemCcaWire (keyIndGame S))
      (wireBridgeT (reSampI pqKemCcaIface f)) 35 sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (pqEMF w) EC R' rc (hndlKs S b n) := by
  intro hw0 hw64 f ws R₀ R' EC rc
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  exact {
    Inv := kemInvM3 S b w n nIO
    Reach := fun _ _ st => HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st
    init := fun x hx => (kem_init_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hOK x hx).1
    reachInit := fun x _ v hv => by
      have hv' : v ∈ gsupp pqKemCcaIface (hndlKemCcaNativeAns keyIndAnsCap)
          (wireEval (hndlKemCcaClampedInitC S b) (.cons x .nil)) :=
        (congrArg (v ∈ ·) (gsupp_reSampC_kemCca_eq hw0 _ _ _)).mp hv
      exact (hndlKemCcaClampedInitC_inv S b (hndlKemCcaNativeAns keyIndAnsCap) 14563 x hv').1
    step := fun k rem snap st t kk hkind hrem hq hInv hSt => by
      have hboth :=
        kem_step_both_m3 (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1)) S b
          roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK k rem snap st t kk hkind hrem hq
          hInv hSt (le_max_left _ _)
          (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
      refine phaseOKG_mono_rel
        (Rel := fun (p : List Bool × RAMSnapshot numRegs)
            (v : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote) =>
          p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
            kemInvM3 S b w n nIO k (Function.update rem kk (rem kk - 1)) p.2 v.2)
        hboth.1 fun p v ⟨h1, h2⟩ =>
          ⟨h1.symm ▸ keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v.1), h2⟩
    reachStep := fun _ _ st t _ _ _ _ hSt v hv => by
      have hv' : v ∈ gsupp pqKemCcaIface (hndlKemCcaNativeAns keyIndAnsCap)
          (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
            (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
        (congrArg (v ∈ ·) (gsupp_reSampC_kemCca_eq hw0 _ _ _)).mp hv
      exact (hndlKemCcaHandleC_native_inv S b roMode allowRevealDh hSt t hv').2
    fin := fun k rem snap st c₀ _ hInv hSt =>
      phaseOKG_mono_rel
        (kem_fin_both_m3 (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1)) S b
          roMode allowRevealDh hybridCheck hS hWin hn hnIO18 hOK k rem snap st c₀ hInv hSt
          (le_max_left _ _)
          (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
        fun p o h => by
          rw [h, boolSer_bits]
          change decodeOrDefault false (BitCodec.encode o) = o
          have hB := lawfulBitCodec_bool o []
          simp only [List.append_nil] at hB
          simp only [decodeOrDefault, hB] }

private theorem kemRunFactsM3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqKemCcaWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    Arm1RunFacts S (kemPhaseFactsM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK)
      b.q_ro (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro)
      pqChalAnsBudget ws.wireIso := by
  intro hw0 f ws
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  have hSA := shortAnsAt_pqChal_to_hndlKemCcaNativeAns tightWidths hw0
  obtain ⟨hQInitR, hQHandR, hQFinR⟩ :=
    queries_reSampR_parts (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
  refine ⟨hSA, ?_, ?_, ?_⟩
  · intro x hx o ho out c heq; subst heq
    have hboth := kem_init_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hOK x hx
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 hSA hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQ, v, -, -, _⟩ :=
      phaseOKG_where_halts_queries (I := reSampI pqKemCcaIface f) w RAMMacros.none
        sEnc (hndlKemCcaNativeAns keyIndAnsCap) _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ hSA g x' a' h1) _ ho'
    cases hEq'
    have hQ0 : (reSampR (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)).init.queries
        (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) = 0 :=
      hQInitR.trans (hndlKemCcaClampedInitC_queries_zero S b)
    exact ⟨(hQ.trans (le_of_eq hQ0)).trans (Nat.zero_le _), card_touched_le_of_lt htch, htch, (), out, rfl⟩
  · intro k rem snap st t kk hkind hrem hq hInv hSt htch0 o ho out c heq; subst heq
    have hboth := kem_step_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK k rem
      snap st t kk hkind hrem hq hInv hSt le_rfl htch0
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 hSA hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQall, v, -, -, hRel⟩ :=
      phaseOKG_where_halts_queries (I := reSampI pqKemCcaIface f) w RAMMacros.none
        sEnc (hndlKemCcaNativeAns keyIndAnsCap) _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ hSA g x' a' h1) _ ho'
    cases hEq'
    let v1 : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote := v.1
    have hOutEq : out = BitCodec.encode ((pqKeyIndCodec S).rdec t v1) := hRel.1
    have hOutCan : out = BitCodec.encode ((keyIndGame S).decR t out) := by
      rw [hOutEq, keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v1)]
    refine ⟨?_, card_touched_le_of_lt htch, htch, hOutCan⟩
    rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
    · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl; rw [hkk]
      have hQle : (reSampR (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)).handle.queries
          (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) ≤
          activeMSend S b + 12 :=
        (le_of_eq hQHandR).trans (hndlKemCcaHandleC_queries_le S b roMode allowRevealDh)
      exact (hQall.trans hQle).trans (activeMSend_add_12_le_pqCanonQKind0 S b b.q_ro)
    · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl; rw [hkk] at hkind ⊢
      obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
        change (keyIndQueryKind t).val = 1 at hkind
        cases t with
        | roQuery sec => exact ⟨sec, rfl⟩
        | _ => simp [keyIndQueryKind] at hkind
      obtain ⟨out'', c'', hEq'', -, hQ1⟩ :=
        phaseOKG_guarded_where_halts_queries (I := reSampI pqKemCcaIface f) w RAMMacros.none
          sEnc (hndlKemCcaNativeAns keyIndAnsCap) (fun _ _ => True) 1 _ _ _ _ _ _ id _ hboth.1
          (reSampC_kemCcaHandle_ro_guarded f (hndlKemCcaNativeAns keyIndAnsCap) S b roMode allowRevealDh st sec)
          _ (fun g x' y _ ⟨a', h1, h2⟩ => h2 ▸ hSA g x' a' h1) _ ho'
      cases hEq''
      exact hQ1.trans (one_le_pqCanonQKind1 S b b.q_ro)
    · omega
  · intro k rem snap st c₀ _ hInv hSt htch0 o ho out c heq; subst heq
    have hboth := kem_fin_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hnIO18 hOK
      k rem snap st c₀ hInv hSt le_rfl htch0
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 hSA hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQ, v, -, -, hRel⟩ :=
      phaseOKG_where_halts_queries (I := reSampI pqKemCcaIface f) w RAMMacros.none
        sEnc (hndlKemCcaNativeAns keyIndAnsCap) _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ hSA g x' a' h1) _ ho'
    cases hEq'
    let vB : Bool := v
    have hOutEq : out = (boolSer w []).bits vB := hRel
    have hQ0 : (reSampR (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)).finish.queries
        (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) = 0 :=
      hQFinR.trans (hndlFinishQuadC_queries_zero S b hybridCheck)
    have hDec : (hndlKemCcaWire (keyIndGame S)).cOut.decode out = some (vB, []) := by
      change BitCodec.decode out = some (vB, [])
      rw [hOutEq, boolSer_bits]
      simpa only [List.append_nil] using lawfulBitCodec_bool vB []
    exact ⟨(hQ.trans (le_of_eq hQ0)).trans (Nat.zero_le _), card_touched_le_of_lt htch, htch, vB, [], hDec⟩

private theorem kemCcaIn_honest_len_le_m3 {pk ct ss : Bytes}
    (hPk : pk.length = kyberPkLen) (hCt : ct.length = kyberCtLen) (hSs : ss.length = 32) :
    (BitCodec.encode (pk, ct, ss)).length ≤ ramWireMin := by
  rw [encode_prod_len, encode_prod_len]; dsimp only
  rw [encode_bytes_len, encode_bytes_len, encode_bytes_len, hPk, hCt, hSs]
  unfold kyberPkLen kyberCtLen ramWireMin; decide

private theorem sampleKemKeyGen_pk_len_m3 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {kp : Bytes × Bytes} (hkp : kp ∈ support (sampleKemKeyGen P)) :
    kp.1.length = kyberPkLen := by
  simp only [sampleKemKeyGen, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hkp
  obtain ⟨seed, -, rfl⟩ := hkp; exact (hP.kemKeyGen_valid seed).1

private theorem kemHonestRespM3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRAMHandleChainHonestResp (hndlKemCcaWire (keyIndGame S))
      (hndlKemCcaTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hndlKeyIndAnsBudget S b 0)
      KemCcaInHonest KemCcaAnsHonest := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  let f := pqBaseSampFn w hw0
  let ws := (pqKemCcaWireSecW tightWidths).reSamp f
  let _ := ws.domCodec; let _ := ws.pairCodec
  let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
  let R' := reSampR f R₀
  let EC := pqECNatKemCca w hw0 keyIndAnsCap
  let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
  let P_hon : ∀ q : (wireSpec (reSampI pqKemCcaIface f)).Domain,
      (wireSpec (reSampI pqKemCcaIface f)).Range q → Prop :=
    fun q y => ∃ a', KemCcaAnsHonest (ws.wireIso.toQ q) a' ∧ ws.wireIso.ansBack q a' = y
  have hPA_nat : ∀ g x y, P_hon ⟨g, x⟩ y → hndlKemCcaNativeAns keyIndAnsCap g x y := by
    rintro g x y ⟨a', ha', rfl⟩
    exact kemCcaAnsHonest_to_hndlKemCcaNativeAns tightWidths hw0 g x a' ha'
  have hPA_hon : ∀ g x y, P_hon ⟨g, x⟩ y → hndlKemCcaHonestAns g x y := by
    rintro g x y ⟨a', ha', rfl⟩
    exact kemCcaAnsHonest_to_hndlKemCcaHonestAns hw0 g x a' ha'
  let InvH : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop := fun k rem snap =>
    ∃ st, kemInvM3 S b w n nIO k rem snap st ∧
      StateOK S b (hndlKemDecQueryBudget S b) 3168 true true st
  unfold hndlKemCcaTransducerM3; dsimp only
  refine hndlHandleChainHonestResp_of_inv (hndlKemCcaWire (keyIndGame S))
    (withKindFuels (compileRedB 35 w (pqEMF w) EC R' rc) (hndlKs S b n))
    w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hndlKeyIndAnsBudget S b 0)
    KemCcaInHonest KemCcaAnsHonest InvH ?_ ?_
  · intro x hx p₀ hp₀
    have hxIO : ((hndlKemCcaWire (keyIndGame S)).cIn.encode x).length ≤ nIO :=
      (kemCcaIn_honest_len_le_m3 hx.1 hx.2.1 hx.2.2).trans (hnMin.trans hn)
    have hph := (kem_init_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hOK x hxIO).1
    have hp₀' : p₀ ∈ supportHonest KemCcaAnsHonest
        (evalRAMPhase (spec := primSpec + kemCcaSpec) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
          (RAMSnapshot.empty numRegs) ((hndlKemCcaWire (keyIndGame S)).cIn.encode x)) :=
      (congrArg (p₀ ∈ supportHonest KemCcaAnsHonest ·)
        (evalRAMPhase_withKindFuels_init (W := primSpec + kemCcaSpec) 35 w RAMMacros.none
          (pqEMF w) EC R' rc (hndlKs S b n) ((hndlKemCcaWire (keyIndGame S)).cIn.encode x))).mp hp₀
    exact evalRAMPhase_honest_of_where w RAMMacros.none
      (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
      (RAMSnapshot.empty numRegs) ((hndlKemCcaWire (keyIndGame S)).cIn.encode x)
      KemCcaAnsHonest KemCcaAnsHonest (fun _ _ h => h)
      (fun _ snap' => InvH b.q_total (keyIndKindCounts b) snap') (fun o ho => by
        have ho1 : o ∈ supportWhere KemCcaAnsHonest
            (simulateQ ws.wireIso.impl
              (ramRunPhase (spec := wireSpec (reSampI pqKemCcaIface f)) w RAMMacros.none
                (compileRedB 35 w (pqEMF w) EC R' rc).initP
                (compileRedB 35 w (pqEMF w) EC R' rc).tInit
                (RAMSnapshot.empty numRegs) ((hndlKemCcaWire (keyIndGame S)).cIn.encode x))) :=
          (congrArg (o ∈ supportWhere KemCcaAnsHonest ·)
            (ramRunPhase_transport ws.wireIso w RAMMacros.none
              (compileRedB 35 w (pqEMF w) EC R' rc).initP
              (compileRedB 35 w (pqEMF w) EC R' rc).tInit
              (RAMSnapshot.empty numRegs) ((hndlKemCcaWire (keyIndGame S)).cIn.encode x))).mp ho
        obtain ⟨out, c, rfl, -, v, hvW, -, hRel⟩ :=
          phaseOKG_where_halts (I := reSampI pqKemCcaIface f) w RAMMacros.none sEnc
            (hndlKemCcaNativeAns keyIndAnsCap) _ _ _ _ R'.init (.cons x .nil) id _ hph P_hon
            hPA_nat _ (supportWhere_iso_subset ws.wireIso KemCcaAnsHonest _ ho1)
        have hvG : v ∈ gsupp (reSampI pqKemCcaIface f) hndlKemCcaHonestAns
            (wireEval R'.init (.cons x .nil)) :=
          supportWhere_subset_gsupp (I := reSampI pqKemCcaIface f) hndlKemCcaHonestAns P_hon
            hPA_hon _ hvW
        have hvG' : v ∈ gsupp pqKemCcaIface hndlKemCcaHonestAns
            (wireEval (hndlKemCcaClampedInitC S b) (.cons x .nil)) :=
          (congrArg (v ∈ ·) (gsupp_reSampC_kemCca_eq hw0 _ _ _)).mp hvG
        have hI := hndlKemCcaClampedInitC_inv S b hndlKemCcaHonestAns 3168 x hvG'
        exact ⟨out, c, rfl, v.2, hRel.2, hI.1, fun _ => hI.2 hx⟩) p₀ hp₀'
  · intro k rem snap ⟨st, hInv, hStHon⟩ t kk hkind hrem hq p hp
    have hStNat : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st :=
      hndlStateInv_mono (by decide) hStHon.1
    have hph := (kem_step_both_m3 (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1))
      S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK k rem snap st t kk hkind hrem hq
      hInv hStNat (le_max_left _ _)
      (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
    have hp' : p ∈ supportHonest KemCcaAnsHonest
        (evalRAMPhase (spec := primSpec + kemCcaSpec) w RAMMacros.none
          (compilePhase w (pqEMF w) EC rc.step R'.handle)
          (stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
          snap ((keyIndGame S).encQ t)) :=
      (congrArg (p ∈ supportHonest KemCcaAnsHonest ·)
        (evalRAMPhase_withKindFuels_handle (W := primSpec + kemCcaSpec) 35 w RAMMacros.none
          (pqEMF w) EC R' rc (hndlKs S b n) (keyIndGame S) t snap)).mp hp
    exact evalRAMPhase_honest_of_where w RAMMacros.none
      (compilePhase w (pqEMF w) EC rc.step R'.handle)
      (stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) KemCcaAnsHonest KemCcaAnsHonest (fun _ _ h => h)
      (fun out snap' =>
        out = BitCodec.encode ((keyIndGame S).decR t out) ∧
        out.length ≤ hndlKeyIndAnsBudget S b 0 t ∧
        InvH k (Function.update rem kk (rem kk - 1)) snap')
      (fun o ho => by
        have ho1 : o ∈ supportWhere KemCcaAnsHonest
            (simulateQ ws.wireIso.impl
              (ramRunPhase (spec := wireSpec (reSampI pqKemCcaIface f)) w RAMMacros.none
                (compilePhase w (pqEMF w) EC rc.step R'.handle)
                (stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
                snap ((keyIndGame S).encQ t))) :=
          (congrArg (o ∈ supportWhere KemCcaAnsHonest ·)
            (ramRunPhase_transport ws.wireIso w RAMMacros.none
              (compilePhase w (pqEMF w) EC rc.step R'.handle)
              (stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
              snap ((keyIndGame S).encQ t))).mp ho
        obtain ⟨out, c, rfl, -, v, hvW, -, hRel⟩ :=
          phaseOKG_where_halts (I := reSampI pqKemCcaIface f) w RAMMacros.none sEnc
            (hndlKemCcaNativeAns keyIndAnsCap) _ _ _ _ R'.handle
            (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id _ hph P_hon hPA_nat _
            (supportWhere_iso_subset ws.wireIso KemCcaAnsHonest _ ho1)
        have hvG : v ∈ gsupp (reSampI pqKemCcaIface f) hndlKemCcaHonestAns
            (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
          supportWhere_subset_gsupp (I := reSampI pqKemCcaIface f) hndlKemCcaHonestAns P_hon
            hPA_hon _ hvW
        have hvG' : v ∈ gsupp pqKemCcaIface hndlKemCcaHonestAns
            (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
          (congrArg (v ∈ ·) (gsupp_reSampC_kemCca_eq hw0 _ _ _)).mp hvG
        obtain ⟨hRespHon, hStHon'⟩ := hndlKemCcaHandleC_honest_inv S b roMode allowRevealDh hStHon t hvG'
        have hTag := hndlKemCcaHandleC_respTag S b roMode allowRevealDh st t hvG'
        let v1 : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote := v.1
        have hOutEq : out = BitCodec.encode ((pqKeyIndCodec S).rdec t v1) := hRel.1
        refine ⟨out, c, rfl, ?_, ?_, v.2, hRel.2, hStHon'⟩
        · rw [hOutEq, keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v1)]
        · rw [hOutEq]
          exact hndlRespHonest_encode_len_le_budget (n := 0) t hRespHon hTag) p hp'

private theorem kemKernelSim1M3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n oa)
    (x : Bytes × Bytes × Bytes)
    (hx : ((hndlKemCcaWire (keyIndGame S)).cIn.encode x).length ≤ nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    KernelSim1 (pqKemCcaWireSecW tightWidths) (pqBaseSampFn w hw0)
      (hndlKemCcaNativeAns keyIndAnsCap) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
      (hndlKemCcaWire (keyIndGame S))
      (hndlKemCcaTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
      w b.q_total oa x := by
  intro hw0
  exact kernelSim1_of_arm1PhaseFacts (pqKemCcaWireSecW tightWidths)
    (pqBaseSampFn w hw0) (hndlKemCcaNativeAns keyIndAnsCap)
    (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck) (hndlKemCcaWire (keyIndGame S))
    (fun t => (keyIndQueryKind t).isLt)
    (kemPhaseFactsM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK) oa x hx
    (fun c₀ => by change (BitCodec.encode c₀).length ≤ n; rw [encode_bool_len]; unfold ramWireMin at hnMin; omega)
    hAdvBnd.1 hAdvBnd.2.1 hAdvBnd.2.2

private theorem kemHndlRes1M3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRes1 S b w n (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget KemCcaInHonest KemCcaAnsHonest kemCcaChalPreds
      ![hndlKemDecQueryBudget S b, primQueryBudget S b]
      (hndlKemCcaWire (keyIndGame S))
      (hndlKemCcaTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
      (KeyIndAdvOK S b) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  let f := pqBaseSampFn w hw0
  let ws := (pqKemCcaWireSecW tightWidths).reSamp f
  let _ := ws.domCodec; let _ := ws.pairCodec
  let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
  let R' := reSampR f R₀
  let EC := pqECNatKemCca w hw0 keyIndAnsCap
  have hFuels := hndlCanonRC_all_fuels_ok S b hWin.1 (by unfold ramWireMin at hnMin; omega) hn
    (pqEMF w) EC R' kemInLay (layW_kemIn (ramWordWindow_ge8 hWin))
    (by change (reSampC f R₀.init).cost ≤ _; rw [cost_reSampC f R₀.init]
        exact (hndlKemCcaClampedInitC_cost_le S b).trans (by omega))
    (by change (reSampC f R₀.handle).cost ≤ _; rw [cost_reSampC f R₀.handle]
        exact hndlKemCcaHandleC_cost_le S hq192 roMode allowRevealDh)
    (by change (reSampC f R₀.finish).cost ≤ _; rw [cost_reSampC f R₀.finish]
        exact hndlFinishQuadC_cost_le (C := kemCcaOracle) S b hybridCheck)
  refine {
    budgetAndChain := by
      refine ⟨pqCanonTUnif S b nIO, pqCanonTSplit S b b.q_ro nIO,
        pqCanonQFix S b b.q_ro, pqCanonQFix S b b.q_ro, pqCanonQKind S b b.q_ro,
        pqCanonTUnif_1stage_le_ramTime S b b.q_ro hnIO18,
        pqCanonTSplit_1stage_le_ramTimeSplit S b b.q_ro hnIO18 le_rfl le_rfl,
        hFuels.1, hFuels.2.1, hFuels.2.2, ?_⟩
      let L := (kemPhaseFactsM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK).toPhaseLeaves
        (kemRunFactsM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK)
      exact handleChainHaltsByKind_of_inv (hndlKemCcaWire (keyIndGame S))
        (hndlKemCcaTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO) w RAMMacros.none 2
        b.q_total (keyIndKindCounts b)
        (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro)
        n nIO (canonSpace S b b.q_ro nIO) pqChalAnsBudget L.Good L.init L.fin L.step
    honestResp := kemHonestRespM3 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnAns hOK
    queryCaps := fun x _ hx oa hAdvBnd _ j => by
      have hSim := kemKernelSim1M3 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnAns hOK
        oa hAdvBnd x hx
      refine res1_assoc_queryCaps_of_kernelSim1_q (pqKemCcaWireSecW tightWidths)
        (pqKemCcaW_bridgeCompat tightWidths) f (hndlKemCcaNativeAns keyIndAnsCap) (fun _ _ => True)
        R₀ (hndlKemCcaWire (keyIndGame S))
        (hndlKemCcaTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
        w b.q_total kemCcaChalPreds ![hndlKemDecQueryBudget S b, primQueryBudget S b]
        (fun g x' a _ ha => shortAnsAt_pqChal_to_hndlKemCcaNativeAns tightWidths hw0 g x' a ha)
        oa x hSim (wireQueriesWithin_true (reSampI pqKemCcaIface f) _) (fun j' => by
          refine reSampR_eval_isQueryBoundP f (pqBaseSampFn_deq w hw0) (fun _ => rfl)
            (fun t => assocPred (kemCcaChalPreds j') t = true)
            (fun u => by simp [assocPred]) R₀ (fun _ => oa) x ?_
          rw [hndlKemCcaRunRed_eval S b roMode allowRevealDh hybridCheck (fun _ => oa) x]
          fin_cases j'
          · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
              (hndlKemCcaClampedRed_eval_qDec_bound S b roMode allowRevealDh hybridCheck (fun _ => oa) x)
            rcases t with (u | pq) | xq <;> simp [assocPred, kemCcaChalPreds] at ht ⊢
          · have hGameBnd : oa.IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := keyIndSpec S)) b.q_total :=
              isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp [_root_.ReductionDsl.isGameQuery] at hq ⊢)
                hAdvBnd.1
            refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
              (hndlKemCcaClampedRed_eval_qPrim_bound S b roMode allowRevealDh hybridCheck (fun _ => oa) hGameBnd x)
            rcases t with (u | pq) | xq <;> simp [assocPred, kemCcaChalPreds, isPrimQuery] at ht ⊢) j }

private theorem kemCcaAdvOf_eq_dslKemCcaAdv_m3 (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n A.1.run) :
    KemIndCca P (kemCcaAdvOf w
      (hndlKemCcaTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
      (keyIndGame S) A.1.run b.q_total (hndlKemDecQueryBudget S b) (primQueryBudget S b)) =
      KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let f := pqBaseSampFn w hw0
  let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
  let R_cca := hndlKemCcaTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO
  have hRes := kemHndlRes1M3 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnAns hOK
  suffices hExp : kemIndCcaExp P
      (kemCcaAdvOf w R_cca (keyIndGame S) A.1.run b.q_total
        (hndlKemDecQueryBudget S b) (primQueryBudget S b)) =ᵈ
      kemIndCcaExp P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) by
    unfold KemIndCca; rw [hExp.evalDist_eq]
  unfold kemIndCcaExp
  refine evalDistEq_bind_right_of_support_loc _ fun bBit _ =>
    evalDistEq_bind_right_of_support_loc _ fun kp hkp =>
    evalDistEq_bind_right_of_support_loc _ fun r _ => ?_
  rcases hEnc : P.kemEncaps kp.1 r with _ | ⟨ss0, ctStar⟩
  · exact EvalDistEq.refl _
  · dsimp only
    refine evalDistEq_bind_right_of_support_loc _ fun ss1 hss1 => ?_
    have hPkLen : kp.1.length = kyberPkLen := sampleKemKeyGen_pk_len_m3 hP hkp
    have hEncLen := hP.kemEncaps_len kp.1 r ss0 ctStar hEnc
    have hSs1Len : ss1.length = 32 := sampleBytes32_len hss1
    let ssStar := if bBit then ss0 else ss1
    have hSsLen : ssStar.length = 32 := by
      dsimp only [ssStar]; cases bBit <;> [exact hSs1Len; exact hEncLen.1]
    have hHonIn : KemCcaInHonest (kp.1, ctStar, ssStar) := ⟨hPkLen, hEncLen.2, hSsLen⟩
    have hInIO : ((hndlKemCcaWire (keyIndGame S)).cIn.encode (kp.1, ctStar, ssStar)).length ≤ nIO :=
      (kemCcaIn_honest_len_le_m3 hPkLen hEncLen.2 hSsLen).trans (hnMin.trans hn)
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps kp.2 ct)
    have hHonImpl : ∀ q a, a ∈ support ((primImpl P + decImpl) q) →
        KemCcaAnsHonest q a ∧ ShortAnsAt (primSpec + kemCcaSpec)
          (ansBudgetSum primAnsBudget kemCcaAnsBudget) q a := by
      intro q a ha
      rcases q with q₁ | q₂
      · simp only [QueryImpl.add_apply_inl] at ha
        exact ⟨⟨P, hP, hSpqr, ha⟩,
          (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt hP hSpqr q₁ a ha)⟩
      · rcases q₂ with ⟨ct⟩
        simp only [QueryImpl.add_apply_inr, decImpl] at ha
        split_ifs at ha with hRej
        · simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha
          refine ⟨trivial, (shortAnsAt_sum_inr_iff ..).2 ?_⟩
          rw [shortAnsAt_sigmaCodec_iff]
          change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
          rw [encode_option_none_len]; decide
        · simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha
          rcases hDec : P.kemDecaps kp.2 ct with _ | ss
          · refine ⟨by simp [KemCcaAnsHonest], (shortAnsAt_sum_inr_iff ..).2 ?_⟩
            rw [shortAnsAt_sigmaCodec_iff]
            change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
            rw [encode_option_none_len]; decide
          · have hLenSs := hP.kemDecaps_len kp.2 ct ss hDec
            refine ⟨by simp [KemCcaAnsHonest, hLenSs], (shortAnsAt_sum_inr_iff ..).2 ?_⟩
            rw [shortAnsAt_sigmaCodec_iff]
            change (BitCodec.encode (some ss)).length ≤ 2 ^ 17
            rw [encode_option_some_len, encode_bytes_len, hLenSs]; decide
    refine EvalDistEq.bind_left ?_ (fun b' => pure (b' == bBit))
    have hStrip :
        simulateQ (primBaseImpl P + decImpl)
          ((kemCcaAdvOf w R_cca (keyIndGame S) A.1.run b.q_total
            (hndlKemDecQueryBudget S b) (primQueryBudget S b)).run kp.1 ctStar ssStar) =
        simulateQ (primBaseImpl P + decImpl)
          (R_cca.eval w RAMMacros.none (hndlKemCcaWire (keyIndGame S)) (fun _ => A.1.run)
            (kp.1, ctStar, ssStar) b.q_total) := by
      dsimp only [kemCcaAdvOf, hndlKemCcaWire, OracleRAMTransducer.eval]
      rw [unifAssocBridge_toQueryImpl primSpec kemCcaSpec]; unfold capQ₀
      rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
      change simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + decImpl)) _ = _
      exact simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (fun q a ha => (hHonImpl q a ha).2) _ fun j => by
        have hQ0 := hRes.queryCaps (kp.1, ctStar, ssStar) hHonIn hInIO A.1.run hAdvBnd A.2 j
        rw [pqChalAnsBudget_eq_kemCca] at hQ0
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
        fin_cases j <;> (rcases t with _ | (_ | _) <;>
          simp [assocDom, isPrimQuery, liftChalPred, kemCcaChalPreds] at ht ⊢)
    rw [hStrip]
    let implT : QueryImpl (_root_.SignalPqxdh.PrimBaseSpec + kemCcaSpec) ProbComp :=
      primBaseImpl P + decImpl
    let Good : ImplClass (_root_.SignalPqxdh.PrimBaseSpec + kemCcaSpec) :=
      fun σ impl s => ∃ hσ : σ = Unit, hσ ▸ impl = liftImpl implT ∧ hσ ▸ s = ()
    have hSim := kemKernelSim1M3 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnAns hOK
      A.1.run hAdvBnd (kp.1, ctStar, ssStar) hInIO
    have hRun1 : RunEqD Good
        (R_cca.eval w RAMMacros.none (hndlKemCcaWire (keyIndGame S)) (fun _ => A.1.run)
          (kp.1, ctStar, ssStar) b.q_total)
        ((reSampR f R₀).eval (fun _ => A.1.run) (kp.1, ctStar, ssStar)) :=
      runEqD_wire_of_kernelSim1 (pqKemCcaWireSecW tightWidths) (pqKemCcaW_bridgeCompat tightWidths)
        f (hndlKemCcaNativeAns keyIndAnsCap) R₀ (hndlKemCcaWire (keyIndGame S)) rfl R_cca w
        b.q_total A.1.run (kp.1, ctStar, ssStar) hSim fun σ impl s ⟨hσ, hImpl, _⟩ => by
          subst hσ; dsimp only at hImpl; subst hImpl
          refine ⟨fun _ => True, ⟨fun _ _ _ _ _ => trivial, fun g x' _ _ p hp => ⟨?_, trivial⟩⟩, trivial⟩
          let ws := (pqKemCcaWireSecW tightWidths).reSamp f
          let _ := ws.domCodec; let _ := ws.pairCodec
          rcases p with ⟨p1, p2⟩
          let p1' : ((reSampI pqKemCcaIface f).cod g).denote := p1
          have hp' : (p1', p2) ∈ (fun q : _ × Unit => ((reSampI pqKemCcaIface f).dec g x' q.1, q.2)) ''
              support ((liftImpl implT ((reSampI pqKemCcaIface f).enc g x')).run ()) := by
            have hp0 : (p1', p2) ∈ support ((simulateQ (liftImpl implT)
              ((reSampI pqKemCcaIface f).dec g x' <$>
                liftM ((_root_.SignalPqxdh.PrimBaseSpec + kemCcaSpec).query
                  ((reSampI pqKemCcaIface f).enc g x')))).run ()) := hp
            simpa only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] using hp0
          obtain ⟨⟨u', _⟩, hu, hEqp⟩ := hp'
          have hP1 : (reSampI pqKemCcaIface f).dec g x' u' = p1' := congrArg Prod.fst hEqp
          simp only [liftImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff, Prod.mk.injEq] at hu
          obtain ⟨u, hu', hUeq, -⟩ := hu
          have hP1' : (reSampI pqKemCcaIface f).dec g x' u = p1' := hUeq ▸ hP1
          change hndlKemCcaNativeAns keyIndAnsCap g x' p1'; rw [← hP1']
          rcases g with (t | fm) | ⟨⟩
          · cases t <;>
              exact kemCcaAnsHonest_to_hndlKemCcaNativeAns tightWidths hw0 _ x' u (hHonImpl _ _ hu').1
          · cases fm <;>
              exact kemCcaAnsHonest_to_hndlKemCcaNativeAns tightWidths hw0 _ x' u (hHonImpl _ _ hu').1
          · exact kemCcaAnsHonest_to_hndlKemCcaNativeAns tightWidths hw0 (.inr ()) x' u
              (hHonImpl _ _ hu').1
    have hRun2 : RunEqD Good
        ((reSampR f R₀).eval (fun _ => A.1.run) (kp.1, ctStar, ssStar))
        (R₀.eval (fun _ => A.1.run) (kp.1, ctStar, ssStar)) :=
      RunEqD.of_DEqS (eval_reSampR_deq_kemCca hw0 R₀ (fun _ => A.1.run) (kp.1, ctStar, ssStar))
        fun σ impl s ⟨hσ, hImpl, _⟩ => by
          subst hσ; dsimp only at hImpl; subst hImpl
          intro m st
          change (simulateQ (liftImpl implT) (liftM ((_root_.SignalPqxdh.PrimBaseSpec + kemCcaSpec).query (.inl (.inl m))))).run st =ᵈ _
          rw [run_liftImpl, simulateQ_query]
          change ((fun x => (x, st)) <$> primBaseImpl P (.inl m)) =ᵈ _
          rw [Computational.Proofs.WordRAM.Form1.Pqxdh.Link.primBaseImpl_inl]
          exact EvalDistEq.refl _
    have hDist := (hRun1.trans hRun2).probComp implT ⟨rfl, rfl, rfl⟩
    have hR0Eq : R₀.eval (fun _ => A.1.run) (kp.1, ctStar, ssStar) =
        (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1).run kp.1 ctStar ssStar := by
      rw [hndlKemCcaRunRed_eval, eval_hndlKemCcaClampedRed_eq_of_honest S b roMode allowRevealDh hybridCheck
        (fun _ => A.1.run) hHonIn]
      rfl
    rw [hR0Eq] at hDist; exact hDist

/-! ## §3. Active-Mode `HkdfPrf` Transducer, Certificate, `HndlRes1`, & Equality -/

private def hndlHkdfPrfTransducerM3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    {w : ℕ} (hWin : RAMWordWindow w) (n nIO : ℕ) : OracleRAMTransducer :=
  let hw0 : 0 < w := ramWordWindow_pos hWin
  let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
  let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
    unitLay (layW_unit w) b n nIO
  withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc)
    (hndlKs S b n)

private theorem hndlMPrimCert1_hkdfPrf_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let R := hndlHkdfPrfTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO
    HndlMPrimCert1 (2 ^ 27) R ∧
      countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ 256 := by
  dsimp only [hndlHkdfPrfTransducerM3]
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  set EC' := pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqHkdfPrfQuerySer hw0) keyIndAnsCap
  have hEC : pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap = EC' := rfl
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  obtain ⟨hFB, hHB⟩ := pqCanonFB_HB_le_two_pow_192_m3 hWin hOK
  have hInitEq : (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).init = R₀.init := rfl
  have hHdlEq : (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).handle = R₀.handle := rfl
  have hFinEq : hndlFinishQuadC (C := hkdfPrfOracle) S b hybridCheck = R₀.finish := rfl
  have hk1 : compKSB _ R₀.init = true :=
    hInitEq ▸ hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck
  have hk2 : compKSB _ R₀.handle = true :=
    hHdlEq ▸ hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck
  have hk3 : compKSB _ R₀.finish = true :=
    hFinEq ▸ hndlFinishQuadC_ksb (C := hkdfPrfOracle) S b hybridCheck
  have hlen : ∀ {Γ t} (c : Comp pqAtomicOps pqHkdfPrfIface Γ t) {K : KStats},
      compKSB K c = true → K.len + 420 * K.qrys ≤ 905000 →
      compLen (pqEMF w) EC' (reSampC (pqBaseSampFn w hw0) c) ≤ 905000 := by
    intro Γ t c K hk hK
    have hcl := compLen_pqECNatReSamp_le (cap := keyIndAnsCap) hWin.1 (pqBaseSampFn w hw0) rfl
      (pqHkdfPrfQuerySer hw0) (reSampC (pqBaseSampFn w hw0) c)
    rw [pqTightCompLen_reSampC, compQueries_reSampC] at hcl
    obtain ⟨-, hL, -, hQ, -⟩ := compKS_bounds_of_ksb hk
    have hq420 : 420 * compQueries c ≤ 420 * K.qrys := Nat.mul_le_mul_left 420 hQ
    exact hcl.trans (by omega)
  have hre1 : (reSampR (pqBaseSampFn w hw0) R₀).init = reSampC (pqBaseSampFn w hw0) R₀.init := rfl
  have hre2 : (reSampR (pqBaseSampFn w hw0) R₀).handle = reSampC (pqBaseSampFn w hw0) R₀.handle := rfl
  have hre3 : (reSampR (pqBaseSampFn w hw0) R₀).finish = reSampC (pqBaseSampFn w hw0) R₀.finish := rfl
  have hL1 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).init ≤ 905000 :=
    hre1.symm ▸ hlen R₀.init hk1 (by decide)
  have hL2 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).handle ≤ 905000 :=
    hre2.symm ▸ hlen R₀.handle hk2 (by decide)
  have hL3 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).finish ≤ 905000 :=
    hre3.symm ▸ hlen R₀.finish hk3 (by decide)
  set rc' := hndlCanonRC hw0 (ramWordWindow_ge64 hWin) (pqEMF w) EC'
    (reSampR (pqBaseSampFn w hw0) R₀) unitLay (layW_unit w) b n nIO
  have hpc1 : NatPhaseOK (2 ^ 20) 12000 776 3 rc'.init :=
    natInitPC_phaseOK20_unit (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).init)
      (xMax := 1000000000) (tD := 70 * (nIO + 1) + 30000) (tS := 10000) (dst := 3)
      hWin.1 hWin.2 hFB hHB (by decide) hL1
  have hpc2 : NatPhaseOK (2 ^ 20) 12000 388 3 rc'.step :=
    hndlHandlePC_phaseOK20 S (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).handle)
      (xMax := 4000000000 * (b.q_total + 1) + 150 * (n + 1)) (tD := 70 * (n + 1) + 30000)
      (tS := 26 * (n + 1) + 50000000) (dst := 3) hWin.1 hWin.2 hFB (by decide) hL2
  have hpc3 : NatPhaseOK (2 ^ 20) 12000 388 3 rc'.fin :=
    natFinishPC_phaseOK20_bool (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).finish)
      (xMax := hndlXFin S b) (tD := 70 * (nIO + 1) + 30000) (tS := 100 * (nIO + 1) + 40000000)
      (dst := 3) hWin.1 hWin.2 hFB (by decide) hL3
  have hno1 : PhaseCodeNoQHM rc'.init :=
    noQHM_natInitPC _ _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) _
  have hno2 : PhaseCodeNoQHM rc'.step :=
    noQHM_hndlHandlePC _ _ _ _ _ _ _ _ _ (noQHM_hndlKeyIndRSer w []) _
  have hno3 : PhaseCodeNoQHM rc'.fin :=
    noQHM_natFinishPC _ _ _ _ _ _ _ _ _ (noQHM_boolSer w []) _
  have hRes := hndlMPrimCert1_of_ksb (cap := keyIndAnsCap)
    (L1 := 14000) (L2 := 268000) (L3 := 31000) (W_sum := 7800000) (Q_cnt := 84) (H_cnt := 87)
    hWin.1 hWin.2 (by unfold keyIndAnsCap; decide)
    (pqBaseSampFn w hw0) rfl (pqHkdfPrfQuerySer hw0) (noQHM_pqHkdfPrfQuerySer hw0)
    R₀ rc' (hndlKs S b n) hpc1 hpc2 hpc3 hno1 hno2 hno3
    hk1 hk2 hk3 (hndlHkdfPrfRunRed_litW_le S hq192 roMode allowRevealDh hybridCheck)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hEC]
  exact hRes

private def prfHpM3 (S : Setup) (b : QueryBudget) (w n nIO c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO +
    ((70 * (nIO + 1) + 30000) +
      (35 * (hndlHkdfPrfInitC S b).cost + 1000000000)) +
    c0 * hndlDelta S b n 0 + c1 * hndlDelta S b n 1

private def prfInvM3 (S : Setup) (b : QueryBudget) (w n nIO : ℕ) (_k : ℕ) (rem : Fin 2 → ℕ)
    (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (pqCanonHB w nIO)
    (prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro nIO n) (hndlStateT S) snap st

private theorem unitLay_ndesSlopeTD_le_m3 {w nIO : ℕ} (hw192 : w ≤ 192) :
    ndesSlopeTD unitLay w 0 ≤ 70 * (nIO + 1) + 30000 := by
  simp only [ndesSlopeTD, unitLay,
    Computational.Proofs.WordRAM.Native.DesSlope.laySlope,
    Computational.Proofs.WordRAM.Native.DesSlope.layConst]
  omega

private theorem prfHpM3_add_fin_le_hm (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO c0 c1 : ℕ}
    (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    prfHpM3 S b w n nIO c0 c1 +
      ((70 * (nIO + 1) + 30000) +
        (35 * (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).finish.cost + hndlXFin S b)) ≤
      pqCanonHm S b b.q_ro nIO n := by
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  have hIC := hndlHkdfPrfInitC_cost_le S b
  have hFC := hndlFinishQuadC_cost_le (C := hkdfPrfOracle) S b hybridCheck
  have hMquad : activeMOn S b ≤ activeMOn S b * (activeMOn S b + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hFix : 35 * ((hndlHkdfPrfInitC S b).cost +
      (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).finish.cost) ≤
      8000 * (hndlArmSplitNums S b).cFix + 200000000 := by
    change 35 * ((hndlHkdfPrfInitC S b).cost +
      (hndlFinishQuadC (C := hkdfPrfOracle) S b hybridCheck).cost) ≤
      8000 * (1000 * (activeMOn S b * (activeMOn S b + 1)) + 1000) + 200000000
    omega
  exact canon1_hp_le_hm S b (w := w) (n := n) (nIO := nIO) (q_off := b.q_ro)
    (cInit := (hndlHkdfPrfInitC S b).cost)
    (cFin := (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).finish.cost)
    (xFin := hndlXFin S b) (mult := 8000) (kSl0 := 250) (kSl1 := 150) (constOn := 6800050000)
    (by have := hWin.1; omega) hn hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide)
    (by unfold hndlXFin activeMOn keyIndKindCounts; dsimp only; omega)
    (hndlArmSplitNums S b) hFix (hndlArmSplitNums_split_le S b)

private theorem hndlHkdfPrfHandleC_ro_resp_shape_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st) (sec : Bytes)
    {v : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)))) :
    v.1 = .inl () ∨
      ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
        DrKeyLenLe 14563 dk := by
  have hInv := (hndlHkdfPrfHandleC_native_inv S b roMode allowRevealDh hSt (.roQuery sec) hv).1
  have hRo := mem_gsupp_dispatchKeyIndQ_ro S sec hv
  dsimp only [roQueryArm] at hRo
  cases roMode
  · simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hRo
    left; exact congrArg Prod.fst (mem_gsupp_pure hRo)
  · simp only [↓reduceIte, bindV, wireEval] at hRo
    obtain ⟨dk, -, hv'⟩ := mem_gsupp_bind hRo
    have hV1 : v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) :=
      congrArg Prod.fst (mem_gsupp_pure hv')
    right; refine ⟨dk, hV1, ?_⟩; rw [hV1] at hInv; exact hInv

private theorem hkdfPrf_init_both_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (_hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (x : Unit) (hx : ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode x).length ≤ nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
    let R' := reSampR f R₀
    let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO
    PhaseOKG (I := reSampI pqHkdfPrfIface f) w RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
      (RAMSnapshot.empty numRegs) ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode x) R'.init
      (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × (hndlStateT S).denote) =>
        ((hndlHkdfPrfWire (keyIndGame S)).withBridge (wireBridgeT (reSampI pqHkdfPrfIface f))).cAIn.decodeOut p.1 = q.1 ∧
          prfInvM3 S b w n nIO b.q_total (keyIndKindCounts b) p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqHkdfPrfIface f)) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
          (RAMSnapshot.empty numRegs) ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b b.q_ro nIO) := by
  cases x
  intro hw0 hw64 f ws R₀ R' EC rc
  let _ := ws.domCodec; let _ := ws.pairCodec
  have hRedGen := pqHkdfPrf_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).1
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ hx
  have hHm : prfHpM3 S b w n nIO 0 0 ≤ pqCanonHm S b b.q_ro nIO n := by
    have h1 := prfHpM3_add_fin_le_hm S b roMode allowRevealDh hybridCheck hWin hn hOK
      (Nat.zero_le _) (Nat.zero_le _)
    omega
  have hcostEq : R'.init.cost = R₀.init.cost := by
    change (reSampC f R₀.init).cost = R₀.init.cost
    exact cost_reSampC f R₀.init
  have hInitCost : R₀.init.cost = (hndlHkdfPrfInitC S b).cost := rfl
  have hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqHkdfPrfIface f) w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      R'.init (.cons () .nil) :=
    (compFitsW_reSampC_hkdfPrf_iff hw0 sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      R₀.init (.cons () .nil)).mpr (hndlHkdfPrfInitC_compFitsW hWin hOK)
  have hEx := exactX_hkdfPrfInit_le S b roMode allowRevealDh hybridCheck hWin
  have hEncLen : ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()).length = 0 := rfl
  have hboth := natInit_phaseOKG_and_touched_at (I := reSampI pqHkdfPrfIface f)
    (B := canonSpace S b b.q_ro nIO) hw0 RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
    (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) EC R'.init)
    (prfHpM3 S b w n nIO 0 0) (pqCanonHm S b b.q_ro nIO n) 1000000000
    (35 * (hndlHkdfPrfInitC S b).cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (compileRedB 35 w (pqEMF w) EC R' rc).tInit
    (pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega))
    unitLay (layW_unit w) rfl (unitSer w []) (unitSer_t w []) R'.init (hRedGen.init hXB) le_rfl
    (nativeWire ()).decodeOut
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 (by unfold pqCanonTSMax; omega) hOK)
    (pqCanonLayoutOK (hndlHkdfPrfRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).1)
    (by dsimp only [prfHpM3]; omega) hHm
    ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()) hin (unit_layEnc ()).symm
    (unit_layOK ()) (valFitsW_of_noNatList sEnc unitLay rfl () (by rw [unit_layEnc]; exact hin.1))
    (by rw [hEncLen]; exact unitLay_ndesSlopeTD_le_m3 (ramWordWindow_le192 hWin)) (unitSer_tS_le w)
    (fun _ => rfl)
    (by change 35 * R'.init.cost + _ ≤ _; rw [hcostEq, hInitCost]; exact Nat.add_le_add_left hEx _)
    (by simp only [compileRedB_tInit, hcostEq, hInitCost]; rfl) hfits
  refine ⟨phaseOKG_mono_rel hboth.1 fun p q ⟨h1, h2⟩ => ⟨h1, le_rfl, le_rfl, ?_⟩, hboth.2⟩
  rw [Nat.sub_self, Nat.sub_self]; exact h2

private theorem hkdfPrf_fin_both_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO B : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO) (hnIO : 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote)
    (c₀ : Bool) (hInv : prfInvM3 S b w n nIO k rem snap st)
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
    let R' := reSampR f R₀
    let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO
    PhaseOKG (I := reSampI pqHkdfPrfIface f) w RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (compileRedB 35 w (pqEMF w) EC R' rc).finishP (compileRedB 35 w (pqEMF w) EC R' rc).tFin
      snap ((hndlHkdfPrfWire (keyIndGame S)).cAOut.encode c₀) R'.finish
      (.cons st (.cons c₀ .nil)) id
      (fun p o => p.1 = (boolSer w []).bits o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqHkdfPrfIface f)) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) EC R' rc).finishP (compileRedB 35 w (pqEMF w) EC R' rc).tFin
          snap ((hndlHkdfPrfWire (keyIndGame S)).cAOut.encode c₀)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 hw64 f ws R₀ R' EC rc
  let _ := ws.domCodec; let _ := ws.pairCodec
  obtain ⟨_, _, hNInv⟩ := hInv
  have hRedGen := pqHkdfPrf_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).2.2
  have hcLen : ((hndlHkdfPrfWire (keyIndGame S)).cAOut.encode c₀).length ≤ nIO := by
    change (BitCodec.encode c₀).length ≤ nIO; rw [encode_bool_len]; omega
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ hcLen
  have hcostEq : R'.finish.cost = R₀.finish.cost := by
    change (reSampC f R₀.finish).cost = R₀.finish.cost
    exact cost_reSampC f R₀.finish
  have hHm := prfHpM3_add_fin_le_hm S b roMode allowRevealDh hybridCheck hWin hn hOK
    (Nat.sub_le (keyIndKindCounts b 0) (rem 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem 1))
  have hEx := exactX_finishQuad_hkdfPrf_le S b roMode allowRevealDh hybridCheck hWin hS hSt c₀
  have hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqHkdfPrfIface f) w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      R'.finish (.cons st (.cons c₀ .nil)) :=
    (compFitsW_reSampC_hkdfPrf_iff hw0 sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      R₀.finish (.cons st (.cons c₀ .nil))).mpr
      (hndlHkdfPrfFinishQuadC_compFitsW hybridCheck hS hWin hOK hSt c₀)
  exact natFin_phaseOKG_bits_and_touched_at (J := reSampI pqHkdfPrfIface f) (B := B) hw0
    (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
    (compReq (pqEMF w) EC R'.finish)
    (prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro nIO n) (hndlXFin S b) (35 * R₀.finish.cost + hndlXFin S b)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000) (compileRedB 35 w (pqEMF w) EC R' rc).tFin
    ((pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega)).trans hB)
    boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) R'.finish (hRedGen.finish hXB) le_rfl
    (fun _ => True) (fun _ _ => trivial)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 (by unfold pqCanonTSMax; omega) hOK)
    (pqCanonLayoutOK (hndlHkdfPrfRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).2.2)
    hHm (fun o _ => (boolSer_tS_le w nIO o).trans (by omega))
    snap htch0 hNInv ((hndlHkdfPrfWire (keyIndGame S)).cAOut.encode c₀) hin (bool_layEnc c₀).symm
    (bool_layOK c₀) (valFitsW_of_noNatList sEnc boolLay rfl c₀ (by rw [bool_layEnc]; exact hin.1))
    (by show ndesSlopeTD boolLay w (BitCodec.encode c₀).length ≤ _
        rw [encode_bool_len]; exact boolLay_ndesSlopeTD_le (ramWordWindow_le192 hWin))
    (by change 35 * R'.finish.cost + _ ≤ _; rw [hcostEq]; exact Nat.add_le_add_left hEx _)
    (by simp only [compileRedB_tFin, hcostEq]; rfl) hfits

private theorem hkdfPrf_step_both_gen_m3 (S : Setup) (b : QueryBudget) {w n nIO B : ℕ}
    {σ : Ty pqAtomicSig} (hWin : RAMWordWindow w)
    [cDom : BitCodec (Σ g : (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin))).Tag,
      ((reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin))).dom g).denote)]
    [cPair : BitCodec (Σ q : (Σ g : (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin))).Tag,
      ((reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin))).dom g).denote),
      (wireSpec (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))).Range q)]
    (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : σ.denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hr0 : rem 0 ≤ keyIndKindCounts b 0) (hr1 : rem 1 ≤ keyIndKindCounts b 1)
    (hNInv : NatInvAt w sEnc (pqCanonHB w nIO)
      (prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (pqCanonHm S b b.q_ro nIO n) σ snap st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B)
    (cm : Comp pqAtomicOps (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
      [σ, (pqKeyIndCodec S).Q] (.prod (pqKeyIndCodec S).R σ))
    (rcStep : PhaseCode)
    (hStepPre : rcStep.tPre = (70 * (n + 1) + 30000) + 5)
    (hStepXMax : rcStep.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hStepSuf : rcStep.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)))
    (hPC_eq : ∀ tS,
      compilePhase w (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap)
        (hndlHandlePC (ramWordWindow_pos hWin) (pqCanonFB w nIO)
          (compReq (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
          (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (compLen (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S (ramWordWindow_ge64 hWin))
          (hndlKeyIndRSer w []) 3) cm =
      compilePhase w (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) rcStep cm)
    (hHdlC : cm.cost ≤ 50000 * (activeMOn S b + 1))
    (hLayout : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (compReq (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm))
    (hg : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT
      (wireAnsPred (I := reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
        (hndlHkdfPrfNativeAns keyIndAnsCap))
      w RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w (pqEMF w)
        (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
      (compLen (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
      (compReq (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
      (fun ρ => 35 * costAtS cm ρ +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
          (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w)
          (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm ρ) cm)
    (hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
      w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (htB0 : keyIndQueryKind t = 0 →
      35 * costAtS cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
          (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w)
          (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * cm.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1)))
    (htB1 : keyIndQueryKind t ≠ 0 →
      35 * costAtS cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
          (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w)
          (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * 500 + (49 * (n + 1) + 9100000))
    (hResp0 : ∀ v ∈ gsupp (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
        (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      HndlRespInv S b 14563 v.1)
    (hResp1 : ∀ sec, t = .roQuery sec →
      ∀ v ∈ gsupp (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
        (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval cm (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))),
      v.1 = .inl () ∨
        ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
    let fuel := stepFuel w (phaseFuel 35 rcStep cm) (hndlKs S b n) (keyIndGame S) t
    PhaseOKG (I := reSampI pqHkdfPrfIface f) w RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (compilePhase w (pqEMF w) EC rcStep cm) fuel snap ((keyIndGame S).encQ t)
      cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (pqKeyIndCodec S).R.denote × σ.denote) =>
        p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
          (Function.update rem kk (rem kk - 1)) 0 ≤ keyIndKindCounts b 0 ∧
          (Function.update rem kk (rem kk - 1)) 1 ≤ keyIndKindCounts b 1 ∧
          NatInvAt w sEnc (pqCanonHB w nIO)
            (prfHpM3 S b w n nIO
              (keyIndKindCounts b 0 - (Function.update rem kk (rem kk - 1)) 0)
              (keyIndKindCounts b 1 - (Function.update rem kk (rem kk - 1)) 1))
            (pqCanonHm S b b.q_ro nIO n) σ p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqHkdfPrfIface f)) w RAMMacros.none
          (compilePhase w (pqEMF w) EC rcStep cm) fuel snap ((keyIndGame S).encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 f EC fuel
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ (hq.trans hn)
  have htD : ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    (keyIndQ_ndesSlopeTD_le S t hq).trans (by have := ramWordWindow_le192 hWin; omega)
  have hqEnc : (keyIndGame S).encQ t =
      Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc (keyIndQLay S) ((pqKeyIndCodec S).qenc t) :=
    keyIndQ_layEnc S t
  have hqOK := keyIndQ_layOK S t
  have hqFit := valFitsW_of_noNatList sEnc (keyIndQLay S) (keyIndQLay_noList S)
    ((pqKeyIndCodec S).qenc t) (by rw [← hqEnc]; exact hin.1)
  rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
  · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl
    rw [hkk] at hkind hrem ⊢
    have hk0 : keyIndQueryKind t = 0 := Fin.ext hkind
    set rem' := Function.update rem 0 (rem 0 - 1)
    have hr0' : rem' 0 ≤ keyIndKindCounts b 0 := by simp only [rem', Function.update_self]; omega
    have hr1' : rem' 1 ≤ keyIndKindCounts b 1 := by
      simp only [rem', Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; exact hr1
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = (keyIndKindCounts b 0 - rem 0) + 1 := by
      simp only [rem', Function.update_self]; omega
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = keyIndKindCounts b 1 - rem 1 := by
      simp only [rem', Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hHm' : prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤
        pqCanonHm S b b.q_ro nIO n := by
      have h1 := prfHpM3_add_fin_le_hm S b false false false hWin hn hOK
        (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
      omega
    set tB0 := 35 * cm.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1))
    set tS0 := 10000 * activeMDh S b + 50000000
    have htS0_max : tS0 ≤ pqCanonTSMax nIO := tS0_le_pqCanonTSMax_of_ansIO (w := w) hnAns
    have hDelta0 : prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        ((70 * (n + 1) + 30000) + tB0) ≤
        prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) := by
      rw [hsub0, hsub1]; exact hndlHp_step0_arith hHdlC
    have hFuel0 : (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS0 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tPre + tB0 +
      (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS0 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tSuf + 1 ≤ fuel :=
      stepFuel_kind0_le rcStep hStepPre hStepXMax hStepSuf t hkind hHdlC rfl rfl rfl
    have hboth := hndlStep_phaseOKG_and_touched_at (I := reSampI pqHkdfPrfIface f)
      (B := B) hw0 RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) EC cm)
      (prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro nIO n) (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      tB0 (70 * (n + 1) + 30000) tS0 fuel ((pqCanonHm_add_ts_le S b htS0_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S)
      (hndlKeyIndRSer w []) (hndlKeyIndRSer_t w [])
      cm hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id
      (HndlRespInv S b 14563) hResp0
      (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS0_max hOK)
      hLayout hDelta0 hHm'
      (fun r hr => (hndlKeyIndRSer_time_kind0_le (n := 0) hr).1)
      (fun r _ => hndlKeyIndRSer_bits w [] t r)
      snap htch0 hNInv ((keyIndGame S).encQ t) hin hqEnc hqOK hqFit htD (htB0 hk0) hFuel0 hfits
    dsimp only at hboth; rw [hPC_eq tS0] at hboth
    exact ⟨phaseOKG_mono_rel hboth.1 fun p v ⟨h1, h2⟩ => ⟨h1, hr0', hr1', h2⟩, hboth.2⟩
  · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl
    rw [hkk] at hkind hrem ⊢
    have hk1ne : keyIndQueryKind t ≠ 0 := by
      intro he; change (keyIndQueryKind t).val = 1 at hkind; rw [he] at hkind; cases hkind
    obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
      change (keyIndQueryKind t).val = 1 at hkind
      cases t with
      | roQuery sec => exact ⟨sec, rfl⟩
      | _ => simp [keyIndQueryKind] at hkind
    set rem' := Function.update rem 1 (rem 1 - 1)
    have hr0' : rem' 0 ≤ keyIndKindCounts b 0 := by
      simp only [rem', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; exact hr0
    have hr1' : rem' 1 ≤ keyIndKindCounts b 1 := by simp only [rem', Function.update_self]; omega
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = keyIndKindCounts b 0 - rem 0 := by
      simp only [rem', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = (keyIndKindCounts b 1 - rem 1) + 1 := by
      simp only [rem', Function.update_self]; omega
    have hHm' : prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤
        pqCanonHm S b b.q_ro nIO n := by
      have h1 := prfHpM3_add_fin_le_hm S b false false false hWin hn hOK
        (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
      omega
    set tB1 := 35 * 500 + (49 * (n + 1) + 9100000)
    set tS1 := 15000000
    have htS1_max : tS1 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
    have hDelta1 : prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        ((70 * (n + 1) + 30000) + tB1) ≤
        prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) := by
      rw [hsub0, hsub1]; exact hndlHp_step1_arith
    have hFuel1 : (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS1 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tPre + tB1 +
      (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS1 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tSuf + 1 ≤ fuel :=
      stepFuel_kind1_le rcStep hStepPre hStepXMax hStepSuf (.roQuery sec) hkind
    have hboth := hndlStep_phaseOKG_and_touched_at (I := reSampI pqHkdfPrfIface f)
      (B := B) hw0 RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) EC cm)
      (prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (prfHpM3 S b w n nIO (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro nIO n) (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      tB1 (70 * (n + 1) + 30000) tS1 fuel ((pqCanonHm_add_ts_le S b htS1_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S)
      (hndlKeyIndRSer w []) (hndlKeyIndRSer_t w [])
      cm hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec (.roQuery sec) r)) id
      (fun r => r = .inl () ∨
        ∃ dk, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk)
      (hResp1 sec rfl) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS1_max hOK)
      hLayout hDelta1 hHm'
      (fun r hr => (hndlKeyIndRSer_time_kind1_le (S := S) (b := b) (n := 0) hr).1)
      (fun r _ => hndlKeyIndRSer_bits w [] (.roQuery sec) r)
      snap htch0 hNInv ((keyIndGame S).encQ (.roQuery sec)) hin hqEnc hqOK hqFit htD
      (htB1 hk1ne) hFuel1 hfits
    dsimp only at hboth; rw [hPC_eq tS1] at hboth
    exact ⟨phaseOKG_mono_rel hboth.1 fun p v ⟨h1, h2⟩ => ⟨h1, hr0', hr1', h2⟩, hboth.2⟩
  · omega

private theorem hkdfPrf_step_both_m3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO B : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hInv : prfInvM3 S b w n nIO (k + 1) rem snap st)
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
    let R' := reSampR f R₀
    let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO
    let fuel := stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t
    PhaseOKG (I := reSampI pqHkdfPrfIface f) w RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (compilePhase w (pqEMF w) EC rc.step R'.handle) fuel snap ((keyIndGame S).encQ t)
      R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote) =>
        p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
          prfInvM3 S b w n nIO k (Function.update rem kk (rem kk - 1)) p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqHkdfPrfIface f)) w RAMMacros.none
          (compilePhase w (pqEMF w) EC rc.step R'.handle) fuel snap ((keyIndGame S).encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 hw64 f ws R₀ R' EC rc fuel
  let _ := ws.domCodec; let _ := ws.pairCodec
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  have hRedGen := pqHkdfPrf_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).2.1
  have hParts := hndlCanonRC_step_parts hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO
  have hEqH : R'.handle = reSampC f (hndlHkdfPrfHandleC S b roMode allowRevealDh) := rfl
  have hEqR : R'.handle = reSampC f R₀.handle := reSampR_handle_eq f R₀
  have hPC : ∀ tS,
      compilePhase w (pqEMF w) EC
        (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) EC R'.handle)
          (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) EC R'.handle)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S hw64)
          (hndlKeyIndRSer w []) 3) R'.handle =
      compilePhase w (pqEMF w) EC rc.step R'.handle := fun tS =>
    (compilePhase_hndlHandlePC_tS_eq hw0 (pqEMF w) EC _ _ _ _ _ tS (26 * (n + 1) + 50000000)
      (keyIndQLay S) (layW_keyIndQ S hw64) (hndlKeyIndRSer w []) 3 R'.handle).trans
      (congrArg (fun pc => compilePhase w (pqEMF w) EC pc R'.handle)
        (hndlCanonRC_step_def hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO).symm)
  have hCost : R'.handle.cost ≤ 50000 * (activeMOn S b + 1) :=
    (congrArg (fun c => c.cost) hEqH).trans (cost_reSampC (I := pqHkdfPrfIface) f _)
      |>.le.trans (hndlHkdfPrfHandleC_cost_le S hq192 roMode allowRevealDh)
  have hLay : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) EC R'.handle) :=
    pqCanonLayoutOK (w := w) (nIO := nIO) (hndlHkdfPrfRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).2.1
  have hFits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqHkdfPrfIface f) w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) R'.handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) :=
    (compFitsW_reSampC_hkdfPrf_iff hw0 sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (hndlHkdfPrfHandleC S b roMode allowRevealDh) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))).mpr
      (hndlHkdfPrfHandleC_compFitsW roMode allowRevealDh hS hWin hn hOK hSt t hq)
  have hTB0 : keyIndQueryKind t = 0 →
      35 * costAtS R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) EC
          R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * R'.handle.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1)) := fun hk0 =>
    Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _))
      ((congrArg (fun c => Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
        (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) EC
        c (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) hEqR).le.trans
        (exactX_hkdfPrfHandle_kind0_le S b roMode allowRevealDh hybridCheck hWin hS hSt t hq hk0))
  have hTB1 : keyIndQueryKind t ≠ 0 →
      35 * costAtS R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) EC
          R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * 500 + (49 * (n + 1) + 9100000) := fun hk1ne => by
    obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
      cases t with
      | roQuery sec => exact ⟨sec, rfl⟩
      | _ => simp [keyIndQueryKind] at hk1ne
    exact Nat.add_le_add
      (Nat.mul_le_mul_left 35 (costAtS_reSampC_hkdfPrfHandle_ro_le S b roMode allowRevealDh hw0 st sec))
      ((congrArg (fun c => Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
        (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) EC
        c (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) hEqR).le.trans
        (exactX_hkdfPrfHandle_kind1_le S b roMode allowRevealDh hybridCheck hWin hS hSt (.roQuery sec) hq hk1ne))
  have hR0 : ∀ v ∈ gsupp (reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap)
      (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      HndlRespInv S b 14563 v.1 := fun v hv => by
    have hv' : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
      (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hv
    exact (hndlHkdfPrfHandleC_native_inv S b roMode allowRevealDh hSt t hv').1
  have hR1 : ∀ sec, t = .roQuery sec →
      ∀ v ∈ gsupp (reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))),
      v.1 = .inl () ∨
        ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk := fun sec _ v hv => by
    have hv' : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh) (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) :=
      (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hv
    exact hndlHkdfPrfHandleC_ro_resp_shape_m3 S b roMode allowRevealDh hSt sec hv'
  exact hkdfPrf_step_both_gen_m3 S b hWin hn hnAns hOK rem snap st t kk
    hkind hrem hq hInv.1 hInv.2.1 hInv.2.2 hB htch0 R'.handle rc.step hParts.1 hParts.2.1 hParts.2.2
    hPC hCost hLay (hRedGen.handleAt hXB) hFits hTB0 hTB1 hR0 hR1

private noncomputable def hkdfPrfPhaseFactsM3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
    let R' := reSampR f R₀
    let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO
    Arm1PhaseFacts b w n nIO (keyIndKindCounts b) (hndlHkdfPrfWire (keyIndGame S))
      (wireBridgeT (reSampI pqHkdfPrfIface f)) 35 sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (pqEMF w) EC R' rc (hndlKs S b n) := by
  intro hw0 hw64 f ws R₀ R' EC rc
  let _ := ws.domCodec; let _ := ws.pairCodec
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  exact {
    Inv := prfInvM3 S b w n nIO
    Reach := fun _ _ st => HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st
    init := fun x hx => (hkdfPrf_init_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hOK x hx).1
    reachInit := fun x _ v hv => by
      cases x
      have hv' : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
          (wireEval (hndlHkdfPrfInitC S b) (.cons () .nil)) :=
        (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hv
      exact (hndlHkdfPrfInitC_inv S b (hndlHkdfPrfNativeAns keyIndAnsCap) 14563 hv').1
    step := fun k rem snap st t kk hkind hrem hq hInv hSt => by
      have hboth :=
        hkdfPrf_step_both_m3 (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1)) S b
          roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK k rem snap st t kk hkind hrem hq
          hInv hSt (le_max_left _ _)
          (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
      refine phaseOKG_mono_rel
        (Rel := fun (p : List Bool × RAMSnapshot numRegs)
            (v : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote) =>
          p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
            prfInvM3 S b w n nIO k (Function.update rem kk (rem kk - 1)) p.2 v.2)
        hboth.1 fun p v ⟨h1, h2⟩ =>
          ⟨h1.symm ▸ keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v.1), h2⟩
    reachStep := fun _ _ st t _ _ _ _ hSt v hv => by
      have hv' : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
          (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
            (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
        (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hv
      exact (hndlHkdfPrfHandleC_native_inv S b roMode allowRevealDh hSt t hv').2
    fin := fun k rem snap st c₀ _ hInv hSt =>
      phaseOKG_mono_rel
        (hkdfPrf_fin_both_m3 (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1)) S b
          roMode allowRevealDh hybridCheck hS hWin hn hnIO18 hOK k rem snap st c₀ hInv hSt
          (le_max_left _ _)
          (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
        fun p o h => by
          rw [h, boolSer_bits]
          change decodeOrDefault false (BitCodec.encode o) = o
          have hB := lawfulBitCodec_bool o []
          simp only [List.append_nil] at hB
          simp only [decodeOrDefault, hB] }

private theorem hkdfPrfRunFactsM3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    Arm1RunFacts S (hkdfPrfPhaseFactsM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK)
      b.q_ro (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro)
      pqChalAnsBudget ws.wireIso := by
  intro hw0 f ws
  let _ := ws.domCodec; let _ := ws.pairCodec
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  have hSA := shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns tightWidths hw0
  obtain ⟨hQInitR, hQHandR, hQFinR⟩ :=
    queries_reSampR_parts (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
  refine ⟨hSA, ?_, ?_, ?_⟩
  · intro x hx o ho out c heq; subst heq
    have hboth := hkdfPrf_init_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hOK x hx
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 hSA hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQ, v, -, -, _⟩ :=
      phaseOKG_where_halts_queries (I := reSampI pqHkdfPrfIface f) w RAMMacros.none
        sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ hSA g x' a' h1) _ ho'
    cases hEq'
    have hQ0 : (reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)).init.queries
        (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) = 0 :=
      hQInitR.trans (hndlHkdfPrfInitC_queries_zero S b)
    exact ⟨(hQ.trans (le_of_eq hQ0)).trans (Nat.zero_le _), card_touched_le_of_lt htch, htch, (), out, rfl⟩
  · intro k rem snap st t kk hkind hrem hq hInv hSt htch0 o ho out c heq; subst heq
    have hboth := hkdfPrf_step_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK
      k rem snap st t kk hkind hrem hq hInv hSt le_rfl htch0
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 hSA hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQall, v, -, -, hRel⟩ :=
      phaseOKG_where_halts_queries (I := reSampI pqHkdfPrfIface f) w RAMMacros.none
        sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ hSA g x' a' h1) _ ho'
    cases hEq'
    let v1 : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote := v.1
    have hOutEq : out = BitCodec.encode ((pqKeyIndCodec S).rdec t v1) := hRel.1
    have hOutCan : out = BitCodec.encode ((keyIndGame S).decR t out) := by
      rw [hOutEq, keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v1)]
    refine ⟨?_, card_touched_le_of_lt htch, htch, hOutCan⟩
    rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
    · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl; rw [hkk]
      have hQle : (reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)).handle.queries
          (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) ≤
          activeMSend S b + 12 :=
        (le_of_eq hQHandR).trans (hndlHkdfPrfHandleC_queries_le S b roMode allowRevealDh)
      exact (hQall.trans hQle).trans (activeMSend_add_12_le_pqCanonQKind0 S b b.q_ro)
    · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl; rw [hkk] at hkind ⊢
      obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
        change (keyIndQueryKind t).val = 1 at hkind
        cases t with
        | roQuery sec => exact ⟨sec, rfl⟩
        | _ => simp [keyIndQueryKind] at hkind
      obtain ⟨out'', c'', hEq'', -, hQ1⟩ :=
        phaseOKG_guarded_where_halts_queries (I := reSampI pqHkdfPrfIface f) w RAMMacros.none
          sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) (fun _ _ => True) 1 _ _ _ _ _ _ id _ hboth.1
          (reSampC_hkdfPrfHandle_ro_guarded f (hndlHkdfPrfNativeAns keyIndAnsCap) S b roMode allowRevealDh st sec)
          _ (fun g x' y _ ⟨a', h1, h2⟩ => h2 ▸ hSA g x' a' h1) _ ho'
      cases hEq''
      exact hQ1.trans (one_le_pqCanonQKind1 S b b.q_ro)
    · omega
  · intro k rem snap st c₀ _ hInv hSt htch0 o ho out c heq; subst heq
    have hboth := hkdfPrf_fin_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hnIO18 hOK
      k rem snap st c₀ hInv hSt le_rfl htch0
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 hSA hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQ, v, -, -, hRel⟩ :=
      phaseOKG_where_halts_queries (I := reSampI pqHkdfPrfIface f) w RAMMacros.none
        sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ hSA g x' a' h1) _ ho'
    cases hEq'
    let vB : Bool := v
    have hOutEq : out = (boolSer w []).bits vB := hRel
    have hQ0 : (reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)).finish.queries
        (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) = 0 :=
      hQFinR.trans (hndlFinishQuadC_queries_zero S b hybridCheck)
    have hDec : (hndlHkdfPrfWire (keyIndGame S)).cOut.decode out = some (vB, []) := by
      change BitCodec.decode out = some (vB, [])
      rw [hOutEq, boolSer_bits]
      simpa only [List.append_nil] using lawfulBitCodec_bool vB []
    exact ⟨(hQ.trans (le_of_eq hQ0)).trans (Nat.zero_le _), card_touched_le_of_lt htch, htch, vB, [], hDec⟩

private theorem sampleDRKey96_lens_m3 {dk : DRKey} (hdk : dk ∈ support sampleDRKey96) :
    dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 := by
  simp only [sampleDRKey96, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hdk
  obtain ⟨rk, hrk, ck, hck, pq, hpq, rfl⟩ := hdk
  exact ⟨sampleBytes32_len hrk, sampleBytes32_len hck, sampleBytes32_len hpq⟩

private theorem prfCache_step_m3 {K V : Type} {P_v : V → Prop}
    (b : Bool) (real : K → V) (samp : ProbComp V) (pred : K × V → Bool)
    (hReal : ∀ k, P_v (real k)) (hSamp : ∀ v ∈ support samp, P_v v)
    (s : List (K × V)) (hs : ∀ e ∈ s, P_v e.2) (k : K) (out : V × List (K × V))
    (h1 : b = true → out = (real k, s))
    (h2 : b = false → (∀ k' v, s.find? pred = some (k', v) → out = (v, s)) ∧
      (s.find? pred = none → ∃ v ∈ support samp, out = (v, (k, v) :: s))) :
    P_v out.1 ∧ (∀ e ∈ out.2, P_v e.2) := by
  cases b
  · rcases hf : s.find? pred with _ | ⟨k', v⟩
    · obtain ⟨v, hv, rfl⟩ := (h2 rfl).2 hf
      exact ⟨hSamp v hv, fun e he => by
        rcases List.mem_cons.mp he with rfl | hr
        · exact hSamp v hv
        · exact hs e hr⟩
    · obtain rfl := (h2 rfl).1 k' v hf
      exact ⟨hs (k', v) (List.mem_of_find?_eq_some hf), hs⟩
  · obtain rfl := h1 rfl; exact ⟨hReal k, hs⟩

private theorem hkdfPrfHonestRespM3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRAMHandleChainHonestResp (hndlHkdfPrfWire (keyIndGame S))
      (hndlHkdfPrfTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hndlKeyIndAnsBudget S b 0)
      UnitInHonest HkdfPrfAnsHonest := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  let f := pqBaseSampFn w hw0
  let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
  let _ := ws.domCodec; let _ := ws.pairCodec
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let R' := reSampR f R₀
  let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
  let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO
  let P_hon : ∀ q : (wireSpec (reSampI pqHkdfPrfIface f)).Domain,
      (wireSpec (reSampI pqHkdfPrfIface f)).Range q → Prop :=
    fun q y => ∃ a', HkdfPrfAnsHonest (ws.wireIso.toQ q) a' ∧ ws.wireIso.ansBack q a' = y
  have hPA_nat : ∀ g x y, P_hon ⟨g, x⟩ y → hndlHkdfPrfNativeAns keyIndAnsCap g x y := by
    rintro g x y ⟨a', ha', rfl⟩
    exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 g x a' ha'
  have hPA_hon : ∀ g x y, P_hon ⟨g, x⟩ y → hndlHkdfPrfHonestAns g x y := by
    rintro g x y ⟨a', ha', rfl⟩
    exact hkdfPrfAnsHonest_to_hndlHkdfPrfHonestAns (W := tightWidths) hw0 g x a' ha'
  let InvH : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop := fun k rem snap =>
    ∃ st, prfInvM3 S b w n nIO k rem snap st ∧
      StateOK S b (hndlHkdfPrfQueryBudget S b) 3168 false true st
  unfold hndlHkdfPrfTransducerM3; dsimp only
  refine hndlHandleChainHonestResp_of_inv (hndlHkdfPrfWire (keyIndGame S))
    (withKindFuels (compileRedB 35 w (pqEMF w) EC R' rc) (hndlKs S b n))
    w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hndlKeyIndAnsBudget S b 0)
    UnitInHonest HkdfPrfAnsHonest InvH ?_ ?_
  · intro x _ p₀ hp₀; cases x
    have hxIO : ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()).length ≤ nIO := Nat.zero_le _
    have hph := (hkdfPrf_init_both_m3 S b roMode allowRevealDh hybridCheck hS hWin hn hOK () hxIO).1
    have hp₀' : p₀ ∈ supportHonest HkdfPrfAnsHonest
        (evalRAMPhase (spec := primSpec + hkdfPrfSpec) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
          (RAMSnapshot.empty numRegs) ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ())) :=
      (congrArg (p₀ ∈ supportHonest HkdfPrfAnsHonest ·)
        (evalRAMPhase_withKindFuels_init (W := primSpec + hkdfPrfSpec) 35 w RAMMacros.none
          (pqEMF w) EC R' rc (hndlKs S b n) ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()))).mp hp₀
    exact evalRAMPhase_honest_of_where w RAMMacros.none
      (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
      (RAMSnapshot.empty numRegs) ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ())
      HkdfPrfAnsHonest HkdfPrfAnsHonest (fun _ _ h => h)
      (fun _ snap' => InvH b.q_total (keyIndKindCounts b) snap') (fun o ho => by
        have ho1 : o ∈ supportWhere HkdfPrfAnsHonest
            (simulateQ ws.wireIso.impl
              (ramRunPhase (spec := wireSpec (reSampI pqHkdfPrfIface f)) w RAMMacros.none
                (compileRedB 35 w (pqEMF w) EC R' rc).initP
                (compileRedB 35 w (pqEMF w) EC R' rc).tInit
                (RAMSnapshot.empty numRegs) ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()))) :=
          (congrArg (o ∈ supportWhere HkdfPrfAnsHonest ·)
            (ramRunPhase_transport ws.wireIso w RAMMacros.none
              (compileRedB 35 w (pqEMF w) EC R' rc).initP
              (compileRedB 35 w (pqEMF w) EC R' rc).tInit
              (RAMSnapshot.empty numRegs) ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()))).mp ho
        obtain ⟨out, c, rfl, -, v, hvW, -, hRel⟩ :=
          phaseOKG_where_halts (I := reSampI pqHkdfPrfIface f) w RAMMacros.none sEnc
            (hndlHkdfPrfNativeAns keyIndAnsCap) _ _ _ _ R'.init (.cons () .nil) id _ hph P_hon
            hPA_nat _ (supportWhere_iso_subset ws.wireIso HkdfPrfAnsHonest _ ho1)
        have hvG : v ∈ gsupp (reSampI pqHkdfPrfIface f) hndlHkdfPrfHonestAns
            (wireEval R'.init (.cons () .nil)) :=
          supportWhere_subset_gsupp (I := reSampI pqHkdfPrfIface f) hndlHkdfPrfHonestAns P_hon
            hPA_hon _ hvW
        have hvG' : v ∈ gsupp pqHkdfPrfIface hndlHkdfPrfHonestAns
            (wireEval (hndlHkdfPrfInitC S b) (.cons () .nil)) :=
          (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hvG
        have hI := hndlHkdfPrfInitC_inv S b hndlHkdfPrfHonestAns 3168 hvG'
        exact ⟨out, c, rfl, v.2, hRel.2, hI.1, fun _ => hI.2⟩) p₀ hp₀'
  · intro k rem snap ⟨st, hInv, hStHon⟩ t kk hkind hrem hq p hp
    have hStNat : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st :=
      hndlStateInv_mono (by decide) hStHon.1
    have hph := (hkdfPrf_step_both_m3 (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1))
      S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK k rem snap st t kk hkind hrem hq
      hInv hStNat (le_max_left _ _)
      (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
    have hp' : p ∈ supportHonest HkdfPrfAnsHonest
        (evalRAMPhase (spec := primSpec + hkdfPrfSpec) w RAMMacros.none
          (compilePhase w (pqEMF w) EC rc.step R'.handle)
          (stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
          snap ((keyIndGame S).encQ t)) :=
      (congrArg (p ∈ supportHonest HkdfPrfAnsHonest ·)
        (evalRAMPhase_withKindFuels_handle (W := primSpec + hkdfPrfSpec) 35 w RAMMacros.none
          (pqEMF w) EC R' rc (hndlKs S b n) (keyIndGame S) t snap)).mp hp
    exact evalRAMPhase_honest_of_where w RAMMacros.none
      (compilePhase w (pqEMF w) EC rc.step R'.handle)
      (stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) HkdfPrfAnsHonest HkdfPrfAnsHonest (fun _ _ h => h)
      (fun out snap' =>
        out = BitCodec.encode ((keyIndGame S).decR t out) ∧
        out.length ≤ hndlKeyIndAnsBudget S b 0 t ∧
        InvH k (Function.update rem kk (rem kk - 1)) snap')
      (fun o ho => by
        have ho1 : o ∈ supportWhere HkdfPrfAnsHonest
            (simulateQ ws.wireIso.impl
              (ramRunPhase (spec := wireSpec (reSampI pqHkdfPrfIface f)) w RAMMacros.none
                (compilePhase w (pqEMF w) EC rc.step R'.handle)
                (stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
                snap ((keyIndGame S).encQ t))) :=
          (congrArg (o ∈ supportWhere HkdfPrfAnsHonest ·)
            (ramRunPhase_transport ws.wireIso w RAMMacros.none
              (compilePhase w (pqEMF w) EC rc.step R'.handle)
              (stepFuel w (phaseFuel 35 rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
              snap ((keyIndGame S).encQ t))).mp ho
        obtain ⟨out, c, rfl, -, v, hvW, -, hRel⟩ :=
          phaseOKG_where_halts (I := reSampI pqHkdfPrfIface f) w RAMMacros.none sEnc
            (hndlHkdfPrfNativeAns keyIndAnsCap) _ _ _ _ R'.handle
            (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id _ hph P_hon hPA_nat _
            (supportWhere_iso_subset ws.wireIso HkdfPrfAnsHonest _ ho1)
        have hvG : v ∈ gsupp (reSampI pqHkdfPrfIface f) hndlHkdfPrfHonestAns
            (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
          supportWhere_subset_gsupp (I := reSampI pqHkdfPrfIface f) hndlHkdfPrfHonestAns P_hon
            hPA_hon _ hvW
        have hvG' : v ∈ gsupp pqHkdfPrfIface hndlHkdfPrfHonestAns
            (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
          (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hvG
        obtain ⟨hRespHon, hStHon'⟩ := hndlHkdfPrfHandleC_honest_inv S b roMode allowRevealDh hStHon t hvG'
        have hTag := hndlHkdfPrfHandleC_respTag S b roMode allowRevealDh st t hvG'
        let v1 : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote := v.1
        have hOutEq : out = BitCodec.encode ((pqKeyIndCodec S).rdec t v1) := hRel.1
        refine ⟨out, c, rfl, ?_, ?_, v.2, hRel.2, hStHon'⟩
        · rw [hOutEq, keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v1)]
        · rw [hOutEq]
          exact hndlRespHonest_encode_len_le_budget (n := 0) t hRespHon hTag) p hp'

private theorem hkdfPrfKernelSim1M3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n oa)
    (x : Unit) (hx : ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode x).length ≤ nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    KernelSim1 (pqHkdfPrfWireSecW tightWidths) (pqBaseSampFn w hw0)
      (hndlHkdfPrfNativeAns keyIndAnsCap) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
      (hndlHkdfPrfWire (keyIndGame S))
      (hndlHkdfPrfTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
      w b.q_total oa x := by
  intro hw0
  exact kernelSim1_of_arm1PhaseFacts (pqHkdfPrfWireSecW tightWidths)
    (pqBaseSampFn w hw0) (hndlHkdfPrfNativeAns keyIndAnsCap)
    (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck) (hndlHkdfPrfWire (keyIndGame S))
    (fun t => (keyIndQueryKind t).isLt)
    (hkdfPrfPhaseFactsM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK) oa x hx
    (fun c₀ => by change (BitCodec.encode c₀).length ≤ n; rw [encode_bool_len]; unfold ramWireMin at hnMin; omega)
    hAdvBnd.1 hAdvBnd.2.1 hAdvBnd.2.2

private theorem hkdfPrfHndlRes1M3 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRes1 S b w n (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget UnitInHonest HkdfPrfAnsHonest hkdfPrfChalPreds
      ![hndlHkdfPrfQueryBudget S b, primQueryBudget S b]
      (hndlHkdfPrfWire (keyIndGame S))
      (hndlHkdfPrfTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
      (KeyIndAdvOK S b) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  let f := pqBaseSampFn w hw0
  let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
  let _ := ws.domCodec; let _ := ws.pairCodec
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let R' := reSampR f R₀
  let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
  have hFuels := hndlCanonRC_all_fuels_ok S b hWin.1 (by unfold ramWireMin at hnMin; omega) hn
    (pqEMF w) EC R' unitLay (layW_unit w)
    (by change (reSampC f R₀.init).cost ≤ _; rw [cost_reSampC f R₀.init]
        exact (hndlHkdfPrfInitC_cost_le S b).trans (by omega))
    (by change (reSampC f R₀.handle).cost ≤ _; rw [cost_reSampC f R₀.handle]
        exact hndlHkdfPrfHandleC_cost_le S hq192 roMode allowRevealDh)
    (by change (reSampC f R₀.finish).cost ≤ _; rw [cost_reSampC f R₀.finish]
        exact hndlFinishQuadC_cost_le (C := hkdfPrfOracle) S b hybridCheck)
  refine {
    budgetAndChain := by
      refine ⟨pqCanonTUnif S b nIO, pqCanonTSplit S b b.q_ro nIO,
        pqCanonQFix S b b.q_ro, pqCanonQFix S b b.q_ro, pqCanonQKind S b b.q_ro,
        pqCanonTUnif_1stage_le_ramTime S b b.q_ro hnIO18,
        pqCanonTSplit_1stage_le_ramTimeSplit S b b.q_ro hnIO18 le_rfl le_rfl,
        hFuels.1, hFuels.2.1, hFuels.2.2, ?_⟩
      let L := (hkdfPrfPhaseFactsM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK).toPhaseLeaves
        (hkdfPrfRunFactsM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK)
      exact handleChainHaltsByKind_of_inv (hndlHkdfPrfWire (keyIndGame S))
        (hndlHkdfPrfTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO) w RAMMacros.none 2
        b.q_total (keyIndKindCounts b)
        (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro)
        n nIO (canonSpace S b b.q_ro nIO) pqChalAnsBudget L.Good L.init L.fin L.step
    honestResp := hkdfPrfHonestRespM3 S b roMode allowRevealDh hybridCheck hS hWin hn hnAns hOK
    queryCaps := fun x _ hx oa hAdvBnd _ j => by
      cases x
      have hSim := hkdfPrfKernelSim1M3 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnAns hOK
        oa hAdvBnd () hx
      refine res1_assoc_queryCaps_of_kernelSim1_q (pqHkdfPrfWireSecW tightWidths)
        (pqHkdfPrfW_bridgeCompat tightWidths) f (hndlHkdfPrfNativeAns keyIndAnsCap) (fun _ _ => True)
        R₀ (hndlHkdfPrfWire (keyIndGame S))
        (hndlHkdfPrfTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
        w b.q_total hkdfPrfChalPreds ![hndlHkdfPrfQueryBudget S b, primQueryBudget S b]
        (fun g x' a _ ha => shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns tightWidths hw0 g x' a ha)
        oa () hSim (wireQueriesWithin_true (reSampI pqHkdfPrfIface f) _) (fun j' => by
          refine reSampR_eval_isQueryBoundP f (pqBaseSampFn_deq w hw0) (fun _ => rfl)
            (fun t => assocPred (hkdfPrfChalPreds j') t = true)
            (fun u => by simp [assocPred]) R₀ (fun _ => oa) () ?_
          rw [hndlHkdfPrfRunRed_eval S b roMode allowRevealDh hybridCheck (fun _ => oa)]
          fin_cases j'
          · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
              (hndlHkdfPrfActiveRed_eval_qPrf_bound S b roMode allowRevealDh hybridCheck (fun _ => oa))
            rcases t with (u | pq) | xq <;> simp [assocPred, hkdfPrfChalPreds] at ht ⊢
          · have hGameBnd : oa.IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := keyIndSpec S)) b.q_total :=
              isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp [_root_.ReductionDsl.isGameQuery] at hq ⊢)
                hAdvBnd.1
            refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
              (hndlHkdfPrfActiveRed_eval_qPrim_bound S b roMode allowRevealDh hybridCheck (fun _ => oa) hGameBnd)
            rcases t with (u | pq) | xq <;> simp [assocPred, hkdfPrfChalPreds, isPrimQuery] at ht ⊢) j }

private theorem hkdfPrfAdvOf_eq_dslHkdfPrfAdv_m3 (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n A.1.run) :
    HkdfPrf P (hkdfPrfAdvOf w
      (hndlHkdfPrfTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO)
      (keyIndGame S) A.1.run b.q_total (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b)) =
      HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let f := pqBaseSampFn w hw0
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let R_prf := hndlHkdfPrfTransducerM3 S b roMode allowRevealDh hybridCheck hWin n nIO
  have hRes := hkdfPrfHndlRes1M3 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnAns hOK
  suffices hExp : hkdfPrfExp P
      (hkdfPrfAdvOf w R_prf (keyIndGame S) A.1.run b.q_total
        (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b)) =ᵈ
      hkdfPrfExp P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) by
    unfold HkdfPrf; rw [hExp.evalDist_eq]
  unfold hkdfPrfExp
  let P_dk : DRKey → Prop := fun dk =>
    dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32
  refine evalDistEq_bind_right_of_support_loc _ fun bBit _ =>
    evalDistEq_bind_right_of_support_loc _ fun ss _ => ?_
  let implPrf : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    fun q => do
      if bBit then
        return P.hkdfDerive96 (q.buildIkm ss)
      else
        let cache ← get
        match cache.find? (fun (q', _) => q' == q) with
        | some (_, dk) => return dk
        | none =>
          let dk ← liftM sampleDRKey96
          set ((q, dk) :: cache)
          return dk
  let chalImplS : QueryImpl (primSpec + hkdfPrfSpec)
      (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    (fun q₁ => ((primBaseImpl P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp)) (.inr q₁)) +
      implPrf
  let fullImpl : QueryImpl (_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec)
      (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    (primBaseImpl P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) + implPrf
  have hHonChal : ∀ (s : List (HkdfPrfQuery × DRKey)), (∀ e ∈ s, P_dk e.2) →
      ∀ (q : (primSpec + hkdfPrfSpec).Domain) out, out ∈ support ((chalImplS q).run s) →
        (HkdfPrfAnsHonest q out.1 ∧
          ShortAnsAt (primSpec + hkdfPrfSpec)
            (ansBudgetSum primAnsBudget hkdfPrfAnsBudget) q out.1) ∧
        (∀ e ∈ out.2, P_dk e.2) := by
    intro s hs q out hout
    rcases q with q₁ | q₂
    · obtain ⟨ha, hsEq⟩ := primBaseImpl_liftTarget_inr_mem hout; rw [hsEq]
      exact ⟨⟨⟨P, hP, hSpqr, ha⟩,
        (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt hP hSpqr q₁ out.1 ha)⟩, hs⟩
    · change out ∈ support ((implPrf q₂).run s) at hout
      dsimp only [implPrf] at hout
      obtain ⟨hV, hs'⟩ := prfCache_step_m3 bBit (fun q : HkdfPrfQuery => P.hkdfDerive96 (q.buildIkm ss))
        sampleDRKey96 (fun x => x.1 == q₂) (fun q => hkdfDerive96_byte_lens hP (q.buildIkm ss))
        (fun _ => sampleDRKey96_lens_m3) s hs q₂ out
        (fun hb => by subst hb; simpa [StateT.run_pure] using hout)
        (fun hb => by
          subst hb
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
          exact ⟨fun _ _ hf => by rw [hf] at hout; simpa [StateT.run_pure] using hout,
            fun hf => by
              rw [hf] at hout
              simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
              obtain ⟨⟨v, s'⟩, hv, _, rfl, rfl⟩ := hout
              change (v, s') ∈ support (sampleDRKey96 >>= fun a => pure (a, s)) at hv
              simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hv
              obtain ⟨v', hv', rfl, -⟩ := hv; exact ⟨v, hv', rfl⟩⟩)
      refine ⟨⟨hV, (shortAnsAt_sum_inr_iff ..).2 ?_⟩, hs'⟩
      unfold ShortAnsAt
      let dk : DRKey := out.1
      change (BitCodec.encode q₂ ++ BitCodec.encode dk).length ≤ (BitCodec.encode q₂).length + 2 ^ 17
      rw [List.length_append, encode_drKey_len_of_32 hV]
      exact Nat.add_le_add_left (by decide) _
  refine EvalDistEq.bind_left ?_ (fun (p : Bool × List (HkdfPrfQuery × DRKey)) => pure (p.1 == bBit))
  have hStrip :
      (simulateQ fullImpl
        (hkdfPrfAdvOf w R_prf (keyIndGame S) A.1.run b.q_total
          (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b)).run).run [] =
      (simulateQ fullImpl
        (R_prf.eval w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => A.1.run)
          () b.q_total)).run [] := by
    dsimp only [hkdfPrfAdvOf, hndlHkdfPrfWire, OracleRAMTransducer.eval, fullImpl]
    rw [unifAssocBridge_toQueryImpl primSpec hkdfPrfSpec]; unfold capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
    change (simulateQ ((fun u => ((primBaseImpl P).liftTarget _) (.inl u)) + chalImplS)
      (MainSecurity.capQ (fun j t => (![fun q => q.isRight, isPrimQuery] : Fin 2 → _) j (assocDom t))
        ![hndlHkdfPrfQueryBudget S b, primQueryBudget S b] _
        (R_prf.evalKernel w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => A.1.run) () b.q_total))).run [] = _
    exact simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
      (fun s hs q out hout => ⟨(hHonChal s hs q out hout).1.2, (hHonChal s hs q out hout).2⟩) _
      (fun j => by
        have hQ0 := hRes.queryCaps () trivial (Nat.zero_le _) A.1.run hAdvBnd A.2 j
        rw [pqChalAnsBudget_eq_hkdfPrf] at hQ0
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
        fin_cases j <;> rcases t with _ | (q₁ | q₂)
        · simp [assocDom] at ht
        · simp [assocDom] at ht
        · simp [liftChalPred, hkdfPrfChalPreds]
        · simp [assocDom, isPrimQuery] at ht
        · simp [liftChalPred, hkdfPrfChalPreds]
        · simp [assocDom, isPrimQuery] at ht)
      [] (fun _ h => by simp at h)
  change (simulateQ fullImpl _).run [] =ᵈ (simulateQ fullImpl _).run []
  refine Eq.ndrec (motive := fun x => x =ᵈ _) ?_ hStrip.symm
  let Good : ImplClass (_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec) :=
    fun σ impl s =>
      ∃ hσ : σ = List (HkdfPrfQuery × DRKey), hσ ▸ impl = fullImpl ∧ ∀ e ∈ hσ ▸ s, P_dk e.2
  have hSim := hkdfPrfKernelSim1M3 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnAns hOK
    A.1.run hAdvBnd () (Nat.zero_le _)
  have hRun1 : RunEqD Good
      (R_prf.eval w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => A.1.run) () b.q_total)
      ((reSampR f R₀).eval (fun _ => A.1.run) ()) :=
    runEqD_wire_of_kernelSim1 (pqHkdfPrfWireSecW tightWidths) (pqHkdfPrfW_bridgeCompat tightWidths)
      f (hndlHkdfPrfNativeAns keyIndAnsCap) R₀ (hndlHkdfPrfWire (keyIndGame S)) rfl R_prf w
      b.q_total A.1.run () hSim fun σ impl s ⟨hσ, hImpl, hS0⟩ => by
        subst hσ; dsimp only at hImpl; subst hImpl
        refine ⟨fun s' => ∀ e ∈ s', P_dk e.2, ⟨?_, ?_⟩, hS0⟩
        · intro m st hInvS p hMem
          have hRunU := primBaseImpl_liftTarget_inl_run (σ := List (HkdfPrfQuery × DRKey)) P m st
          have hFwd : (reSampI pqHkdfPrfIface f).fwdU m =
              liftM ((_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec).query (.inl (.inl m))) := rfl
          have hMem' : p ∈ support (((primBaseImpl P).liftTarget
              (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) (.inl m)).run st) := by
            simp only [QueryImpl.compose, wireBridge, hFwd, simulateQ_spec_query, fullImpl,
              QueryImpl.add_apply_inl] at hMem
            exact hMem
          rw [hRunU, support_map] at hMem'
          obtain ⟨_, _, hEq⟩ := hMem'
          exact (congrArg Prod.snd hEq) ▸ hInvS
        · intro g x' st hInvS p hp
          let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
          let _ := ws.domCodec; let _ := ws.pairCodec
          rcases p with ⟨p1, st'⟩
          let p1' : ((reSampI pqHkdfPrfIface f).cod g).denote := p1
          have hp' : (p1', st') ∈ (fun q : _ × List (HkdfPrfQuery × DRKey) =>
                ((reSampI pqHkdfPrfIface f).dec g x' q.1, q.2)) ''
              support ((fullImpl ((reSampI pqHkdfPrfIface f).enc g x')).run st) := by
            have hp0 : (p1', st') ∈ support ((simulateQ fullImpl
              ((reSampI pqHkdfPrfIface f).dec g x' <$>
                liftM ((_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec).query
                  ((reSampI pqHkdfPrfIface f).enc g x')))).run st) := hp
            simpa only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] using hp0
          obtain ⟨⟨u, st''⟩, hu, hEqp⟩ := hp'
          have hP1 : (reSampI pqHkdfPrfIface f).dec g x' u = p1' := congrArg Prod.fst hEqp
          have hStEq : st'' = st' := congrArg Prod.snd hEqp
          subst hStEq
          change hndlHkdfPrfNativeAns keyIndAnsCap g x' p1' ∧ ∀ e ∈ st'', P_dk e.2
          rw [← hP1]
          rcases g with (t | fm) | c
          · have hCh := hHonChal st hInvS (.inl (t.enc x')) (u, st'') hu
            exact ⟨by cases t <;>
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1, hCh.2⟩
          · have hCh := hHonChal st hInvS (.inl (fm.enc x')) (u, st'') hu
            exact ⟨by cases fm <;>
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1, hCh.2⟩
          · have hCh := hHonChal st hInvS (.inr (hkdfPrfOracle.enc c x')) (u, st'') hu
            exact ⟨by cases c <;>
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1, hCh.2⟩
  have hRun2 : RunEqD Good
      ((reSampR f R₀).eval (fun _ => A.1.run) ()) (R₀.eval (fun _ => A.1.run) ()) :=
    RunEqD.of_DEqS (eval_reSampR_deq_hkdfPrf hw0 R₀ (fun _ => A.1.run) ())
      fun σ impl s ⟨hσ, hImpl, _⟩ => by
        subst hσ; dsimp only at hImpl; subst hImpl
        intro m st
        change (simulateQ fullImpl (liftM ((_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec).query (.inl (.inl m))))).run st =ᵈ _
        rw [simulateQ_query]
        change (((primBaseImpl P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) (.inl m)).run st) =ᵈ _
        rw [primBaseImpl_liftTarget_inl_run P m st]
        exact EvalDistEq.refl _
  have hDist := (hRun1.trans hRun2) (List (HkdfPrfQuery × DRKey)) fullImpl [] ⟨rfl, rfl, fun _ h => by simp at h⟩
  have hR0Eq : R₀.eval (fun _ => A.1.run) () =
      (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1).run := by
    rw [hndlHkdfPrfRunRed_eval]; rfl
  rw [hR0Eq] at hDist; exact hDist

/-! ## §4. Master Mode-3 `MPrim` HNDL Handshake Bridge (`InSecKeyInd1KeyHndlMPrim → pqxdhHndlKeyIndMPrimBoundδ`) -/

/-- **Pointwise Mode-3 `MPrim` HNDL handshake bridge:** every `(w, n_ki, T_B, D_B, b, cAdvK)`-bounded
Word-RAM `KeyInd` adversary `B` with `MPrimGA ℓ Pt` oracle access has
`KeyInd1KeyHndlAdvantage S MP.P B.1` bounded directly by `pqxdhHndlKeyIndMPrimBoundδ`
(zero Gap-DH / X25519 / XEdDSA / ROM / `KemShCr` terms). -/
theorem keyInd1KeyHndlMPrim_le_bound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget} {δ : ℝ≥0∞}
    {w n_ki nIO T_B D_B cAdvK : ℕ}
    (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hδ : KemDeltaCorrect MP.P δ)
    (hWin : RAMWordWindow w) (hDB : Fits w D_B)
    (hnKiMin : ramWireMin ≤ n_ki) (hnKiIO : n_ki ≤ nIO)
    (hnAnsIO : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total)
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hB : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T_B D_B b cAdvK B.1.run) :
    KeyInd1KeyHndlAdvantage S MP.P B.1 ≤
      pqxdhHndlKeyIndMPrimBoundδ ℓ Pt S MP b δ w
        (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        (pqxdhDescH (2 ^ 27) D_B) cAdvK := by
  have hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n_ki B.1.run :=
    keyIndBoundedAdv_advGameBounded B hB.2
  have hnAnsLe : hndlKeyIndAnsBound S b 0 ≤ nIO := by omega
  have hAct : KeyInd1KeyHndlAdvantage S MP.P B.1 ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca MP.P (dslKemCcaAdv S b true true false B.1))
        (HkdfPrf MP.P (dslHkdfPrfAdv S b true true false B.1)) 0 :=
    compCliHndl_le_active hP hδ B
  have ⟨hCertCca, hQCntCca⟩ := hndlMPrimCert1_kemCca_m3 S b true true false (n := n_ki) hWin hOK
  have hResCca := kemHndlRes1M3 S b true true false hS hWin hnKiMin hnKiIO hnAnsIO hOK
  have hCcaEq := kemCcaAdvOf_eq_dslKemCcaAdv_m3 S MP.P b true true false hP hSpqr hS hWin
    hnKiMin hnKiIO hnAnsIO hOK B hAdvBnd
  have hCcaLe := hndlLink1MPrim_kemCca hPt hP hSpqr hWin hDB hnKiMin hnKiIO hnAnsLe hIOLt hBank16
    hcAdvK hFuelFit (hndlKemCcaTransducerM3 S b true true false hWin n_ki nIO) hCertCca hQCntCca
    hResCca B hB
  have ⟨hCertPrf, hQCntPrf⟩ := hndlMPrimCert1_hkdfPrf_m3 S b true true false (n := n_ki) hWin hOK
  have hResPrf := hkdfPrfHndlRes1M3 S b true true false hS hWin hnKiMin hnKiIO hnAnsIO hOK
  have hPrfEq := hkdfPrfAdvOf_eq_dslHkdfPrfAdv_m3 S MP.P b true true false hP hSpqr hS hWin
    hnKiMin hnKiIO hnAnsIO hOK B hAdvBnd
  have hPrfLe := hndlLink1MPrim_hkdfPrf hPt hP hSpqr hWin hDB hnKiMin hnKiIO hnAnsLe hIOLt hBank16
    hcAdvK hFuelFit (hndlHkdfPrfTransducerM3 S b true true false hWin n_ki nIO) hCertPrf hQCntPrf
    hResPrf B hB
  rw [hCcaEq] at hCcaLe
  rw [hPrfEq] at hPrfLe
  exact hAct.trans (pqxdhHndlKeyIndAdvantageBoundActiveδ_mono S b.q_on δ hCcaLe hPrfLe le_rfl)

/-- **Supremum Mode-3 `MPrim` HNDL handshake bridge (`InSecKeyInd1KeyHndlMPrim → pqxdhHndlKeyIndMPrimBoundδ`):**
discharges `HndlKindBase.InSecKeyInd1KeyHndlMPrim` unconditionally into `pqxdhHndlKeyIndMPrimBoundδ`. -/
theorem inSecKeyInd1KeyHndlMPrim_le_bound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget} {δ : ℝ≥0∞}
    {w n_ki nIO T_B D_B cAdvK : ℕ}
    (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hδ : KemDeltaCorrect MP.P δ)
    (hWin : RAMWordWindow w) (hDB : Fits w D_B)
    (hnKiMin : ramWireMin ≤ n_ki) (hnKiIO : n_ki ≤ nIO)
    (hnAnsIO : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total) :
    InSecKeyInd1KeyHndlMPrim ℓ Pt S MP w n_ki T_B D_B b cAdvK ≤
      pqxdhHndlKeyIndMPrimBoundδ ℓ Pt S MP b δ w
        (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        (pqxdhDescH (2 ^ 27) D_B) cAdvK :=
  iSup₂_le fun B hB =>
    keyInd1KeyHndlMPrim_le_bound hS hPt hP hSpqr hδ hWin hDB hnKiMin hnKiIO hnAnsIO hOK
      hIOLt hBank16 hcAdvK hFuelFit B hB

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlMode3MPrimLink
