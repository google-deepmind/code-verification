/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1  -- proof-setup: allow-public-import
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared
import Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer
import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFTable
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

/-!
# Native Word-RAM Compilation & `InSecHkdfPrf` Closure for HNDL Active Reductions (`CompileHkdfPrf`)

Untrusted, proof-side only (`std3` axioms only). Compiles `hndlHkdfPrfRunRed` into a single native
macro-free `OracleRAMTransducer` (`hndlHkdfPrfTransducer`) parameterized by `(roMode, allowRevealDh,
hybridCheck)`, closes all phase/run/honest/query-cap/kernel-simulation obligations at
`D_tight = 2 ^ 27`, links via `Link1.hndl_hkdfPrf_link_tight`, and proves the unified theorem:

```lean
dslHkdfPrfAdv_le_inSec :
  HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) ≤
    InSecHkdfPrf P w (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH (2 ^ 27) D_A)
      (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b)
```

uniformly for every `(roMode, allowRevealDh, hybridCheck)` and every `2 ^ 60 ≤ addrBound ≤ 8 * 2 ^ (w - 4)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileHkdfPrf

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameAdvRAMWithinAt OracleRAMTransducer
  RAMCfg RAMMacros RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum capQ₀
  decodeOrDefault evalRAMPhase nativeWire packBits ramRunPhase ramWireMax stepFuel supportAnsAt
  wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ty pqAtomicOps pqAtomicSig
  pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey KeyIndAdversary
  KeyIndQuery Primitives QueryBudget Setup SetupFits32 isPrimQuery keyIndSpec primBaseImpl
  primImpl primQueryBudget primSpec sampleBytes32 sampleDRKey96)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecKeyIndQuery instBitCodecKeyIndResponse
  instBitCodecPrimQuery)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhAddrBudget pqxdhDescH pqxdhTimeH
  primAnsBudget ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfQuery InSecHkdfPrf hndlHkdfPrfQueryBudget
  hndlKeyIndAnsBound hndlKeyIndAnsBudget hndlKeyIndIOBound hkdfPrfAnsBudget hkdfPrfExp hkdfPrfSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool lawfulBitCodec_unit)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len encode_drKey_len_of_32
  hkdfDerive96_byte_lens primImpl_shortAnsAt shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB compileRedB_tFin
  compileRedB_tInit compileRedB_tStep)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireBridge
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (boolSer_t unitSer_t)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel withKindFuels withKindFuels_tFin
  withKindFuels_tInit withKindFuels_tStep)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts
  supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn pqBaseSampFn_deq
  runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_where_halts_queries
  supportWhere_wireIso_subset)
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
  canonSpace_lt_two_pow_w_of_ramWidthOK natInit_phaseOKG_and_touched_at phaseOKG_of_genOKCF
  pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK
  pqCanonLayoutOK pqCanonTSMax q_total_le_two_pow_192_of_ramWidthOK
  touched_lt_of_phaseOKG_wireIso wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  UnitInHonest isQueryBoundP_mono_pred liftChalPred pqChalAnsBudget pqxdhRAMTimeMin supportHonest)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  primBaseImpl_liftTarget_inl_run primBaseImpl_liftTarget_inr_mem sampleBytes32_len
  simulateQ_routeUnifAssoc_split simulateQ_stateful_capQ_eq_of_restrictAnsAt
  unifAssocBridge_toQueryImpl)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolSer_tS_le keyIndQ_ndesSlopeTD_le
  layW_bool layW_keyIndQ layW_unit natFinishPC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt
  natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay boolSer boolSer_bits bool_layEnc
  bool_layOK keyIndGame_decR_encode keyIndQLay keyIndQLay_noList keyIndQ_layEnc keyIndQ_layOK
  unitLay unitSer unitSer_bits unit_layEnc unit_layOK valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (ramRunPhase_transport)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest hkdfPrfChalPreds
  hkdfPrfOracle hndlHkdfPrfWire le_inSecHkdfPrf pqChalAnsBudget_eq_hkdfPrf pqHkdfPrfIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (hndlHandlePC hndlKeyIndRSer
  hndlKeyIndRSer_bits)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlLinkGameCtx HndlRAMHandleChainHonestResp
  HndlRes1 hkdfPrfAdvOf hndl_hkdfPrf_link_tight mkHndlKeyIndCtxAt)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (pqECNatHkdfPrf pqHkdfPrfW_bridgeCompat
  pqHkdfPrfWireSecW)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (boolLay_ndesSlopeTD_le
  card_touched_le_of_lt compilePhase_hndlHandlePC_tS_eq evalDistEq_bind_right_of_support_loc
  evalRAMPhase_withKindFuels_handle evalRAMPhase_withKindFuels_init eval_reSampR_deq_hkdfPrf
  hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns hndlHandleChainHonestResp_of_inv hndlHkdfPrfNativeAns
  hndlHp_step0_arith hndlHp_step1_arith hndlKeyIndRSer_t hndlStep_phaseOKG_and_touched_at
  inOK_of_le_nIO_hndl kernelSim1_of_arm1PhaseFacts mem_gsupp_dispatchKeyIndQ_ro
  natFin_phaseOKG_bits_and_touched_at phaseOKG_mono_rel pqHkdfPrf_pqEMF_redGenOK1HT
  queries_reSampR_parts ramWidthOK_two_ramTimeMin_of_addr ramWordWindow_ge64 ramWordWindow_le192
  ramWordWindow_pos reSampR_handle_eq shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMDh activeMOn activeMSend
  hndlHkdfPrfHandleC hndlHkdfPrfInitC hndlStateT)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (dslHkdfPrfAdv)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlRespHonest
  HndlRespInv HndlStateInv hkdfPrfAnsHonest_to_hndlHkdfPrfHonestAns hndlHkdfPrfHonestAns
  hndlHkdfPrfInitC_inv hndlRespHonest_encode_len_le_budget hndlStateInv_mono)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv (StateOK
  compFitsW_reSampC_hkdfPrf_iff gsupp_reSampC_hkdfPrf_eq hndlHkdfPrfHandleC_honest_inv
  hndlHkdfPrfHandleC_native_inv hndlHkdfPrfHandleC_respTag)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries (activeMSend_add_12_le_pqCanonQKind0
  hndlHkdfPrfActiveRed_eval_qPrf_bound hndlHkdfPrfActiveRed_eval_qPrim_bound
  hndlHkdfPrfHandleC_compFitsW hndlHkdfPrfHandleC_queries_le hndlHkdfPrfInitC_compFitsW
  hndlHkdfPrfInitC_queries_zero one_le_pqCanonQKind1 reSampC_hkdfPrfHandle_ro_guarded)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX (costAtS_reSampC_hkdfPrfHandle_ro_le
  hndlArmSplitNums hndlArmSplitNums_split_le hndlCanonRC hndlCanonRC_all_fuels_ok
  hndlCanonRC_step_def hndlCanonRC_step_parts hndlDelta hndlFinishQuadC_cost_le
  hndlFinishQuadC_queries_zero hndlHkdfPrfFinishQuadC_compFitsW hndlHkdfPrfHandleC_cost_le
  hndlHkdfPrfInitC_cost_le hndlHkdfPrfRunRed hndlHkdfPrfRunRed_compReq_le hndlHkdfPrfRunRed_compXB
  hndlHkdfPrfRunRed_eval hndlHkdfPrfRunRed_hndlQueryTag hndlHkdfPrfRunRed_opsB
  hndlKeyIndRSer_time_kind0_le hndlKeyIndRSer_time_kind1_le hndlKs hndlTightCert1_hkdfPrf hndlXFin
  stepFuel_kind0_le stepFuel_kind1_le)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX (exactX_finishQuad_hkdfPrf_le
  exactX_hkdfPrfHandle_kind0_le exactX_hkdfPrfHandle_kind1_le exactX_hkdfPrfInit_le)

/-! ## §1. Compiled Transducer, Heap Schedule, & Local Arithmetic Helpers -/

/-- Compiled native macro-free Word-RAM transducer for the HNDL `HkdfPrf` active reduction. -/
private def hndlHkdfPrfTransducer (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hWin : RAMWordWindow w) (n nIO : ℕ) :
    OracleRAMTransducer :=
  let hw0 : 0 < w := ramWordWindow_pos hWin
  let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
  let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
    unitLay (layW_unit w) b n nIO
  withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc)
    (hndlKs S b n)

private def prfHp (S : Setup) (b : QueryBudget) (roMode allowRevealDh hybridCheck : Bool)
    (w n nIO c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO +
    ((70 * (nIO + 1) + 30000) +
      (35 * (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).init.cost + 1000000000)) +
    c0 * hndlDelta S b n 0 + c1 * hndlDelta S b n 1

private def prfInv (S : Setup) (b : QueryBudget) (roMode allowRevealDh hybridCheck : Bool)
    (w n nIO : ℕ) (_k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (st : (hndlStateT S).denote) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (pqCanonHB w nIO)
    (prfHp S b roMode allowRevealDh hybridCheck w n nIO
      (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro nIO n) (hndlStateT S) snap st

private theorem unitLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) :
    ndesSlopeTD unitLay w 0 ≤ 70 * (nIO + 1) + 30000 := by
  simp only [ndesSlopeTD, unitLay,
    Computational.Proofs.WordRAM.Native.DesSlope.laySlope,
    Computational.Proofs.WordRAM.Native.DesSlope.layConst]
  omega

private theorem prfHp_add_fin_le_hm (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO c0 c1 : ℕ}
    (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    prfHp S b roMode allowRevealDh hybridCheck w n nIO c0 c1 +
      ((70 * (nIO + 1) + 30000) +
        (35 * (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).finish.cost + hndlXFin S b)) ≤
      pqCanonHm S b b.q_ro nIO n := by
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  have hIC := hndlHkdfPrfInitC_cost_le S b
  have hFC := hndlFinishQuadC_cost_le (C := hkdfPrfOracle) S b hybridCheck
  have hMquad : activeMOn S b ≤ activeMOn S b * (activeMOn S b + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hFix : 35 * ((hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).init.cost +
      (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).finish.cost) ≤
      8000 * (hndlArmSplitNums S b).cFix + 200000000 := by
    change 35 * ((hndlHkdfPrfInitC S b).cost +
      (ActiveCostX.hndlFinishQuadC (C := hkdfPrfOracle) S b hybridCheck).cost) ≤
      8000 * (1000 * (activeMOn S b * (activeMOn S b + 1)) + 1000) + 200000000
    omega
  have hCanon := canon1_hp_le_hm S b (w := w) (n := n) (nIO := nIO) (q_off := b.q_ro)
    (cInit := (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).init.cost)
    (cFin := (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).finish.cost)
    (xFin := hndlXFin S b) (mult := 8000) (kSl0 := 250) (kSl1 := 150) (constOn := 6800050000)
    (by have := hWin.1; omega) hn hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide)
    (by unfold hndlXFin activeMOn keyIndKindCounts; dsimp only; omega)
    (hndlArmSplitNums S b) hFix (hndlArmSplitNums_split_le S b)
  exact hCanon

private theorem hndlHkdfPrfHandleC_ro_resp_shape (S : Setup) (b : QueryBudget)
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
  dsimp only [ActiveProgs.roQueryArm] at hRo
  cases roMode
  · simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hRo
    have hEq := mem_gsupp_pure hRo
    left; exact congrArg Prod.fst hEq
  · simp only [↓reduceIte, ActiveProgs.bindV, wireEval] at hRo
    obtain ⟨dk, -, hv'⟩ := mem_gsupp_bind hRo
    have hEq := mem_gsupp_pure hv'
    have hV1 : v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) :=
      congrArg Prod.fst hEq
    right
    refine ⟨dk, hV1, ?_⟩
    rw [hV1] at hInv
    exact hInv

/-! ## §2. Per-Phase `PhaseOKG` + `touched < canonSpace`, `Arm1PhaseFacts`, & `Arm1RunFacts` -/

private theorem hkdfPrf_init_both (S : Setup) (b : QueryBudget)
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
          prfInv S b roMode allowRevealDh hybridCheck w n nIO b.q_total (keyIndKindCounts b) p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqHkdfPrfIface f)) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) EC R' rc).initP (compileRedB 35 w (pqEMF w) EC R' rc).tInit
          (RAMSnapshot.empty numRegs) ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b b.q_ro nIO) := by
  cases x
  intro hw0 hw64 f ws R₀ R' EC rc
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hRedGen := pqHkdfPrf_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).1
  have hg := hRedGen.init hXB
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ hx
  have hHm : prfHp S b roMode allowRevealDh hybridCheck w n nIO 0 0 ≤
      pqCanonHm S b b.q_ro nIO n := by
    have h1 := prfHp_add_fin_le_hm S b roMode allowRevealDh hybridCheck hWin hn hOK
      (Nat.zero_le _) (Nat.zero_le _)
    omega
  have hcostEq : R'.init.cost = R₀.init.cost := by
    change (reSampC f R₀.init).cost = R₀.init.cost; exact cost_reSampC f R₀.init
  have hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqHkdfPrfIface f) w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      R'.init (.cons () .nil) :=
    (compFitsW_reSampC_hkdfPrf_iff hw0 sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      R₀.init (.cons () .nil)).mpr (hndlHkdfPrfInitC_compFitsW hWin hOK)
  have hEx := exactX_hkdfPrfInit_le S b roMode allowRevealDh hybridCheck hWin
  have hEncLen : ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()).length = 0 := rfl
  have hboth := natInit_phaseOKG_and_touched_at (I := reSampI pqHkdfPrfIface f)
    (B := canonSpace S b b.q_ro nIO) hw0 RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
    (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC R'.init)
    (prfHp S b roMode allowRevealDh hybridCheck w n nIO 0 0)
    (pqCanonHm S b b.q_ro nIO n) 1000000000
    (35 * R₀.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (compileRedB 35 w (pqEMF w) EC R' rc).tInit
    (pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega))
    unitLay (layW_unit w) rfl
    (unitSer w []) (unitSer_t w []) R'.init hg le_rfl (nativeWire ()).decodeOut
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 (by unfold pqCanonTSMax; omega) hOK)
    (pqCanonLayoutOK (hndlHkdfPrfRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).1)
    (by dsimp only [prfHp, R₀]; omega) hHm
    ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()) hin (unit_layEnc ()).symm
    (unit_layOK ()) (valFitsW_of_noNatList sEnc unitLay rfl () (by rw [unit_layEnc]; exact hin.1))
    (by rw [hEncLen]; exact unitLay_ndesSlopeTD_le (ramWordWindow_le192 hWin))
    (unitSer_tS_le w)
    (fun _ => rfl)
    (by
      change 35 * R'.init.cost + _ ≤ _
      rw [hcostEq]
      exact Nat.add_le_add_left hEx _)
    (by simp only [compileRedB_tInit, hcostEq]; rfl)
    hfits
  refine ⟨?_, hboth.2⟩
  refine phaseOKG_mono_rel hboth.1 fun p q ⟨h1, h2⟩ => ⟨h1, le_rfl, le_rfl, ?_⟩
  rw [Nat.sub_self, Nat.sub_self]
  exact h2

private theorem hkdfPrf_fin_both (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO B : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO) (hnIO : 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote)
    (c₀ : Bool) (hInv : prfInv S b roMode allowRevealDh hybridCheck w n nIO k rem snap st)
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st)
    (hB : canonSpace S b b.q_ro nIO ≤ B)
    (htch0 : ∀ a ∈ snap.touched, a < B) :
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
  let _ := ws.domCodec
  let _ := ws.pairCodec
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  have hRedGen := pqHkdfPrf_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).2.2
  have hg := hRedGen.finish hXB
  have hcLen : ((hndlHkdfPrfWire (keyIndGame S)).cAOut.encode c₀).length ≤ nIO := by
    change (BitCodec.encode c₀).length ≤ nIO
    rw [encode_bool_len]; omega
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ hcLen
  have hcostEq : R'.finish.cost = R₀.finish.cost := by
    change (reSampC f R₀.finish).cost = R₀.finish.cost; exact cost_reSampC f R₀.finish
  have hHm := prfHp_add_fin_le_hm S b roMode allowRevealDh hybridCheck hWin hn hOK
    (Nat.sub_le (keyIndKindCounts b 0) (rem 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem 1))
  have hEx := exactX_finishQuad_hkdfPrf_le S b roMode allowRevealDh hybridCheck hWin hS hSt c₀
  have hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqHkdfPrfIface f) w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      R'.finish (.cons st (.cons c₀ .nil)) :=
    (compFitsW_reSampC_hkdfPrf_iff hw0 sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      R₀.finish (.cons st (.cons c₀ .nil))).mpr
      (hndlHkdfPrfFinishQuadC_compFitsW hybridCheck hS hWin hOK hSt c₀)
  exact natFin_phaseOKG_bits_and_touched_at (J := reSampI pqHkdfPrfIface f)
    (B := B) hw0 (hndlHkdfPrfNativeAns keyIndAnsCap)
    (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC R'.finish)
    (prfHp S b roMode allowRevealDh hybridCheck w n nIO
      (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro nIO n) (hndlXFin S b)
    (35 * R₀.finish.cost + hndlXFin S b) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    (compileRedB 35 w (pqEMF w) EC R' rc).tFin
    ((pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega)).trans hB)
    boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) R'.finish hg le_rfl
    (fun _ => True) (fun _ _ => trivial)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 (by unfold pqCanonTSMax; omega) hOK)
    (pqCanonLayoutOK (hndlHkdfPrfRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).2.2)
    hHm (fun o _ => (boolSer_tS_le w nIO o).trans (by omega))
    snap htch0 hNInv ((hndlHkdfPrfWire (keyIndGame S)).cAOut.encode c₀) hin (bool_layEnc c₀).symm
    (bool_layOK c₀) (valFitsW_of_noNatList sEnc boolLay rfl c₀ (by rw [bool_layEnc]; exact hin.1))
    (by show ndesSlopeTD boolLay w (BitCodec.encode c₀).length ≤ _
        rw [encode_bool_len]; exact boolLay_ndesSlopeTD_le (ramWordWindow_le192 hWin))
    (by
      change 35 * R'.finish.cost + _ ≤ _
      rw [hcostEq]
      exact Nat.add_le_add_left hEx _)
    (by simp only [compileRedB_tFin, hcostEq]; rfl)
    hfits

private theorem hkdfPrf_step_both_gen (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO B : ℕ}
    {σ : Ty pqAtomicSig}
    (hWin : RAMWordWindow w)
    [cDom : BitCodec (Σ g : (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin))).Tag,
      ((reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin))).dom g).denote)]
    [cPair : BitCodec (Σ q : (Σ g : (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin))).Tag,
      ((reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin))).dom g).denote),
      (wireSpec (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))).Range q)]
    (hn : n ≤ nIO) (hnIO : nIO = hndlKeyIndIOBound S b n)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : σ.denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hr0 : rem 0 ≤ keyIndKindCounts b 0) (hr1 : rem 1 ≤ keyIndKindCounts b 1)
    (hNInv : NatInvAt w sEnc (pqCanonHB w nIO)
      (prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (pqCanonHm S b b.q_ro nIO n) σ snap st)
    (hB : canonSpace S b b.q_ro nIO ≤ B)
    (htch0 : ∀ a ∈ snap.touched, a < B)
    (cm : Comp pqAtomicOps (reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
      [σ, (pqKeyIndCodec S).Q]
      (.prod (pqKeyIndCodec S).R σ))
    (rcStep : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
    (hStepPre : rcStep.tPre = (70 * (n + 1) + 30000) + 5)
    (hStepXMax : rcStep.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hStepSuf : rcStep.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)))
    (hPC_eq : ∀ tS,
      compilePhase w (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap)
        (hndlHandlePC (ramWordWindow_pos hWin) (pqCanonFB w nIO)
          (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w)
            (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
          (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (Computational.Proofs.WordRAM.Compile.CompCompile.compLen (pqEMF w)
            (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S (ramWordWindow_ge64 hWin))
          (hndlKeyIndRSer w []) 3) cm =
      compilePhase w (pqEMF w) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) rcStep cm)
    (hHdlC : cm.cost ≤ 50000 * (activeMOn S b + 1))
    (hLayout : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w)
        (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm))
    (hg : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT
      (wireAnsPred (I := reSampI pqHkdfPrfIface (pqBaseSampFn w (ramWordWindow_pos hWin)))
        (hndlHkdfPrfNativeAns keyIndAnsCap))
      w RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w (pqEMF w)
        (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compLen (pqEMF w)
        (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w)
        (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap) cm)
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
            (prfHp S b roMode allowRevealDh hybridCheck w n nIO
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
    have hHm' : prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤
        pqCanonHm S b b.q_ro nIO n := by
      have h1 := prfHp_add_fin_le_hm S b roMode allowRevealDh hybridCheck hWin hn hOK
        (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
      omega
    set tB0 := 35 * cm.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1))
    set tS0 := 10000 * activeMDh S b + 50000000
    have htS0_max : tS0 ≤ pqCanonTSMax nIO := by
      rw [hnIO]; exact (hndlKeyIndRSer_time_kind0_le (S := S) (b := b) (w := w) (n := n)
        (r := .inl ()) trivial).2
    have hDelta0 : prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        ((70 * (n + 1) + 30000) + tB0) ≤
        prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) := by
      rw [hsub0, hsub1]; exact hndlHp_step0_arith hHdlC
    have hFuel0 : (hndlHandlePC hw0 (pqCanonFB w nIO)
        (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (Computational.Proofs.WordRAM.Compile.CompCompile.compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS0 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tPre + tB0 +
      (hndlHandlePC hw0 (pqCanonFB w nIO)
        (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (Computational.Proofs.WordRAM.Compile.CompCompile.compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS0 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tSuf + 1 ≤ fuel :=
      stepFuel_kind0_le rcStep hStepPre hStepXMax hStepSuf t hkind hHdlC rfl rfl rfl
    have hboth := hndlStep_phaseOKG_and_touched_at (I := reSampI pqHkdfPrfIface f)
      (B := B) hw0 RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC cm)
      (prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro nIO n)
      (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      tB0 (70 * (n + 1) + 30000) tS0 fuel
      ((pqCanonHm_add_ts_le S b htS0_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S)
      (hndlKeyIndRSer w []) (hndlKeyIndRSer_t w [])
      cm hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id
      (HndlRespInv S b 14563) hResp0
      (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS0_max hOK)
      hLayout hDelta0 hHm'
      (fun r hr => (hndlKeyIndRSer_time_kind0_le (n := n) hr).1)
      (fun r _ => hndlKeyIndRSer_bits w [] t r)
      snap htch0 hNInv ((keyIndGame S).encQ t) hin hqEnc hqOK hqFit htD (htB0 hk0) hFuel0 hfits
    dsimp only at hboth
    rw [hPC_eq tS0] at hboth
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
    have hHm' : prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤
        pqCanonHm S b b.q_ro nIO n := by
      have h1 := prfHp_add_fin_le_hm S b roMode allowRevealDh hybridCheck hWin hn hOK
        (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
      omega
    set tB1 := 35 * 500 + (49 * (n + 1) + 9100000)
    set tS1 := 15000000
    have htS1_max : tS1 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
    have hDelta1 : prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        ((70 * (n + 1) + 30000) + tB1) ≤
        prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) := by
      rw [hsub0, hsub1]; exact hndlHp_step1_arith
    have hFuel1 : (hndlHandlePC hw0 (pqCanonFB w nIO)
        (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (Computational.Proofs.WordRAM.Compile.CompCompile.compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS1 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tPre + tB1 +
      (hndlHandlePC hw0 (pqCanonFB w nIO)
        (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (Computational.Proofs.WordRAM.Compile.CompCompile.compLen (pqEMF w) EC cm)
        (70 * (n + 1) + 30000) tS1 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tSuf + 1 ≤ fuel :=
      stepFuel_kind1_le rcStep hStepPre hStepXMax hStepSuf (.roQuery sec) hkind
    have hboth := hndlStep_phaseOKG_and_touched_at (I := reSampI pqHkdfPrfIface f)
      (B := B) hw0 RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (pqEMF w) EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC cm)
      (prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (prfHp S b roMode allowRevealDh hybridCheck w n nIO
        (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro nIO n)
      (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      tB1 (70 * (n + 1) + 30000) tS1 fuel
      ((pqCanonHm_add_ts_le S b htS1_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S)
      (hndlKeyIndRSer w []) (hndlKeyIndRSer_t w [])
      cm hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec (.roQuery sec) r)) id
      (fun r => r = .inl () ∨
        ∃ dk, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk)
      (hResp1 sec rfl)
      (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS1_max hOK)
      hLayout hDelta1 hHm'
      (fun r hr => (hndlKeyIndRSer_time_kind1_le (S := S) (b := b) (n := n) hr).1)
      (fun r _ => hndlKeyIndRSer_bits w [] (.roQuery sec) r)
      snap htch0 hNInv ((keyIndGame S).encQ (.roQuery sec)) hin hqEnc hqOK hqFit htD
      (htB1 hk1ne) hFuel1 hfits
    dsimp only at hboth
    rw [hPC_eq tS1] at hboth
    exact ⟨phaseOKG_mono_rel hboth.1 fun p v ⟨h1, h2⟩ => ⟨h1, hr0', hr1', h2⟩, hboth.2⟩
  · omega

private theorem hndlHkdfPrfRunRed_reSamp_handle_eq (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hw0 : 0 < w) :
    (reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)).handle =
      reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfHandleC S b roMode allowRevealDh) := rfl

set_option maxHeartbeats 600000 in
private theorem hkdfPrf_step_both (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO B : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO) (hnIO : nIO = hndlKeyIndIOBound S b n)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hInv : prfInv S b roMode allowRevealDh hybridCheck w n nIO (k + 1) rem snap st)
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st)
    (hB : canonSpace S b b.q_ro nIO ≤ B)
    (htch0 : ∀ a ∈ snap.touched, a < B) :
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
          prfInv S b roMode allowRevealDh hybridCheck w n nIO k
            (Function.update rem kk (rem kk - 1)) p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap))
        (ramRunPhase (spec := wireSpec (reSampI pqHkdfPrfIface f)) w RAMMacros.none
          (compilePhase w (pqEMF w) EC rc.step R'.handle) fuel snap ((keyIndGame S).encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 hw64 f ws R₀ R' EC rc fuel
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  have hRedGen := pqHkdfPrf_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap hw64 (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap; exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64))
    R₀ (hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfRunRed_opsB S b roMode allowRevealDh hybridCheck)
  have hXB := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck hw0 EC).2.1
  have hParts := hndlCanonRC_step_parts hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO
  have hEqH : R'.handle = reSampC f (hndlHkdfPrfHandleC S b roMode allowRevealDh) :=
    hndlHkdfPrfRunRed_reSamp_handle_eq S b roMode allowRevealDh hybridCheck hw0
  have hEqR : R'.handle = reSampC f R₀.handle := reSampR_handle_eq f R₀
  have hPC : ∀ tS,
      compilePhase w (pqEMF w) EC
        (hndlHandlePC hw0 (pqCanonFB w nIO)
          (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC R'.handle)
          (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (Computational.Proofs.WordRAM.Compile.CompCompile.compLen (pqEMF w) EC R'.handle)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S hw64)
          (hndlKeyIndRSer w []) 3) R'.handle =
      compilePhase w (pqEMF w) EC rc.step R'.handle := fun tS =>
    (compilePhase_hndlHandlePC_tS_eq hw0 (pqEMF w) EC _ _ _ _ _ tS (26 * (n + 1) + 50000000)
      (keyIndQLay S) (layW_keyIndQ S hw64) (hndlKeyIndRSer w []) 3 R'.handle).trans
      (congrArg (fun pc => compilePhase w (pqEMF w) EC pc R'.handle)
        (hndlCanonRC_step_def hw0 hw64 (pqEMF w) EC R' unitLay (layW_unit w) b n nIO).symm)
  have hCost : R'.handle.cost ≤ 50000 * (activeMOn S b + 1) :=
    (congrArg (fun c => c.cost) hEqH).trans
      (cost_reSampC (I := pqHkdfPrfIface) f (hndlHkdfPrfHandleC S b roMode allowRevealDh))
      |>.le.trans (hndlHkdfPrfHandleC_cost_le S hq192 roMode allowRevealDh)
  have hLay : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC R'.handle) :=
    pqCanonLayoutOK (w := w) (nIO := nIO)
      (hndlHkdfPrfRunRed_compReq_le S b roMode allowRevealDh hybridCheck hw64).2.1
  have hGen : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT
      (wireAnsPred (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap))
      w RAMMacros.none sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w (pqEMF w) EC R'.handle)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compLen (pqEMF w) EC R'.handle)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq (pqEMF w) EC R'.handle)
      (fun ρ => 35 * costAtS R'.handle ρ +
        Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
          (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) EC
          R'.handle ρ) R'.handle :=
    hRedGen.handleAt hXB
  have hFits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW
      (I := reSampI pqHkdfPrfIface f) w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) R'.handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) :=
    (congrArg (fun c => Computational.Proofs.WordRAM.Compile.Spec.compFitsW
        (I := reSampI pqHkdfPrfIface f) w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) c
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) hEqH).mpr
      ((compFitsW_reSampC_hkdfPrf_iff hw0 sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
        (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))).mpr
        (hndlHkdfPrfHandleC_compFitsW roMode allowRevealDh hS hWin hn hOK hSt t hq))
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
      (Nat.mul_le_mul_left 35
        ((congrArg (fun c => costAtS c (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)))
          hEqH).le.trans
          (costAtS_reSampC_hkdfPrfHandle_ro_le S b roMode allowRevealDh hw0 st sec)))
      ((congrArg (fun c => Computational.Proofs.WordRAM.Compile.CompXBExact.exactX
        (I := reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) EC
        c (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) hEqR).le.trans
        (exactX_hkdfPrfHandle_kind1_le S b roMode allowRevealDh hybridCheck hWin hS hSt
          (.roQuery sec) hq hk1ne))
  have hR0 : ∀ v ∈ gsupp (reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap)
      (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      HndlRespInv S b 14563 v.1 := fun v hv => by
    have hv0 : v ∈ gsupp (reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval (reSampC f (hndlHkdfPrfHandleC S b roMode allowRevealDh))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
      (congrArg (fun c => v ∈ gsupp (reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval c (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))) hEqH).mp hv
    have hv' : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
      (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hv0
    exact (hndlHkdfPrfHandleC_native_inv S b roMode allowRevealDh hSt t hv').1
  have hR1 : ∀ sec, t = .roQuery sec →
      ∀ v ∈ gsupp (reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))),
      v.1 = .inl () ∨
        ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk := fun sec _ v hv => by
    have hv0 : v ∈ gsupp (reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval (reSampC f (hndlHkdfPrfHandleC S b roMode allowRevealDh))
          (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) :=
      (congrArg (fun c => v ∈ gsupp (reSampI pqHkdfPrfIface f) (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval c (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)))) hEqH).mp hv
    have hv' : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
        (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
          (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) :=
      (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hv0
    exact hndlHkdfPrfHandleC_ro_resp_shape S b roMode allowRevealDh hSt sec hv'
  exact hkdfPrf_step_both_gen S b roMode allowRevealDh hybridCheck hWin hn hnIO hOK rem snap st t kk
    hkind hrem hq hInv.1 hInv.2.1 hInv.2.2 hB htch0 R'.handle rc.step hParts.1 hParts.2.1 hParts.2.2
    hPC hCost hLay hGen hFits hTB0 hTB1 hR0 hR1

private noncomputable def hkdfPrfPhaseFacts (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO) (hnIO : nIO = hndlKeyIndIOBound S b n)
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
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hnIO18 : 2 ^ 18 ≤ nIO := by rw [hnIO]; unfold hndlKeyIndIOBound; omega
  exact {
    Inv := prfInv S b roMode allowRevealDh hybridCheck w n nIO
    Reach := fun _ _ st => HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st
    init := fun x hx => (hkdfPrf_init_both S b roMode allowRevealDh hybridCheck hS hWin hn hOK x hx).1
    reachInit := fun x _ v hv => by
      cases x
      have hv' : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
          (wireEval (hndlHkdfPrfInitC S b) (.cons () .nil)) :=
        (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hv
      exact (hndlHkdfPrfInitC_inv S b (hndlHkdfPrfNativeAns keyIndAnsCap) 14563 hv').1
    step := fun k rem snap st t kk hkind hrem hq hInv hSt =>
      phaseOKG_mono_rel
        (hkdfPrf_step_both (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1)) S b roMode
          allowRevealDh hybridCheck hS hWin hn hnIO hOK k rem snap st t kk hkind hrem hq hInv hSt
          (le_max_left _ _)
          (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
        fun p v ⟨h1, h2⟩ =>
          ⟨by rw [h1]; exact keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v.1), h2⟩
    reachStep := fun _ _ st t _ _ _ _ hSt v hv => by
      have hv' : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
          (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
            (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
        (congrArg (v ∈ ·) (gsupp_reSampC_hkdfPrf_eq hw0 _ _ _)).mp hv
      exact (hndlHkdfPrfHandleC_native_inv S b roMode allowRevealDh hSt t hv').2
    fin := fun k rem snap st c₀ _ hInv hSt =>
      phaseOKG_mono_rel
        (hkdfPrf_fin_both (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1)) S b roMode
          allowRevealDh hybridCheck hS hWin hn hnIO18 hOK k rem snap st c₀ hInv hSt
          (le_max_left _ _)
          (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
        fun p o h => by
          rw [h, boolSer_bits]
          change decodeOrDefault false (BitCodec.encode o) = o
          have hB := lawfulBitCodec_bool o []
          simp only [List.append_nil] at hB
          simp only [decodeOrDefault, hB] }

private theorem hkdfPrfRunFacts (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO) (hnIO : nIO = hndlKeyIndIOBound S b n)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    Arm1RunFacts S (hkdfPrfPhaseFacts S b roMode allowRevealDh hybridCheck hS hWin hn hnIO hOK)
      b.q_ro (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro)
      pqChalAnsBudget ws.wireIso := by
  intro hw0 f ws
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hnIO18 : 2 ^ 18 ≤ nIO := by rw [hnIO]; unfold hndlKeyIndIOBound; omega
  have hSA := shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns tightWidths hw0
  obtain ⟨hQInitR, hQHandR, hQFinR⟩ :=
    queries_reSampR_parts (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
  refine ⟨hSA, ?_, ?_, ?_⟩
  · intro x hx o ho out c heq
    subst heq
    have hboth := hkdfPrf_init_both S b roMode allowRevealDh hybridCheck hS hWin hn hOK x hx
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
    have hQ0 : (reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)).init.queries
        (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) = 0 :=
      hQInitR.trans (hndlHkdfPrfInitC_queries_zero S b)
    refine ⟨(hQ.trans (le_of_eq hQ0)).trans (Nat.zero_le _), card_touched_le_of_lt htch, htch, (), out, ?_⟩
    rfl
  · intro k rem snap st t kk hkind hrem hq hInv hSt htch0 o ho out c heq
    subst heq
    have hboth := hkdfPrf_step_both S b roMode allowRevealDh hybridCheck hS hWin hn hnIO hOK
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
    · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl
      rw [hkk]
      have hQle : (reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)).handle.queries
          (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) ≤
          activeMSend S b + 12 :=
        (le_of_eq hQHandR).trans (hndlHkdfPrfHandleC_queries_le S b roMode allowRevealDh)
      exact (hQall.trans hQle).trans (activeMSend_add_12_le_pqCanonQKind0 S b b.q_ro)
    · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl
      rw [hkk] at hkind ⊢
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
  · intro k rem snap st c₀ _ hInv hSt htch0 o ho out c heq
    subst heq
    have hboth := hkdfPrf_fin_both S b roMode allowRevealDh hybridCheck hS hWin hn hnIO18 hOK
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

/-! ## §3. Honest-Response Closure, `HndlRes1`, Stateful `RunEqD`, & `dslHkdfPrfAdv_le_inSec` -/

private theorem sampleDRKey96_lens_loc {dk : DRKey} (hdk : dk ∈ support sampleDRKey96) :
    dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 := by
  simp only [sampleDRKey96, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hdk
  obtain ⟨rk, hrk, ck, hck, pq, hpq, rfl⟩ := hdk
  exact ⟨sampleBytes32_len hrk, sampleBytes32_len hck, sampleBytes32_len hpq⟩

private theorem prfCache_step_loc {K V : Type} {P_v : V → Prop}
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

set_option maxHeartbeats 400000 in
private theorem hkdfPrfHonestResp (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hnIO : nIO = hndlKeyIndIOBound S b n)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRAMHandleChainHonestResp (hndlHkdfPrfWire (keyIndGame S))
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hndlKeyIndAnsBudget S b n)
      UnitInHonest HkdfPrfAnsHonest := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  let f := pqBaseSampFn w hw0
  let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
  let _ := ws.domCodec
  let _ := ws.pairCodec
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
    ∃ st, prfInv S b roMode allowRevealDh hybridCheck w n nIO k rem snap st ∧
      StateOK S b (hndlHkdfPrfQueryBudget S b) 3168 false true st
  unfold hndlHkdfPrfTransducer
  dsimp only
  refine hndlHandleChainHonestResp_of_inv (hndlHkdfPrfWire (keyIndGame S))
    (withKindFuels (compileRedB 35 w (pqEMF w) EC R' rc) (hndlKs S b n))
    w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hndlKeyIndAnsBudget S b n)
    UnitInHonest HkdfPrfAnsHonest InvH ?_ ?_
  · intro x _ p₀ hp₀
    cases x
    have hxIO : ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode ()).length ≤ nIO := Nat.zero_le _
    have hph := (hkdfPrf_init_both S b roMode allowRevealDh hybridCheck hS hWin hn hOK () hxIO).1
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
      (fun _ snap' => InvH b.q_total (keyIndKindCounts b) snap')
      (fun o ho => by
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
    have hph := (hkdfPrf_step_both (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1))
      S b roMode allowRevealDh hybridCheck hS hWin hn hnIO hOK k rem
      snap st t kk hkind hrem hq hInv hStNat (le_max_left _ _)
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
      snap ((keyIndGame S).encQ t) HkdfPrfAnsHonest HkdfPrfAnsHonest
      (fun _ _ h => h)
      (fun out snap' =>
        out = BitCodec.encode ((keyIndGame S).decR t out) ∧
        out.length ≤ hndlKeyIndAnsBudget S b n t ∧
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
          exact hndlRespHonest_encode_len_le_budget (n := n) t hRespHon hTag) p hp'

private theorem hkdfPrfKernelSim1 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnIO : nIO = hndlKeyIndIOBound S b n)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n oa)
    (x : Unit)
    (hx : ((hndlHkdfPrfWire (keyIndGame S)).cIn.encode x).length ≤ nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    KernelSim1 (pqHkdfPrfWireSecW tightWidths) (pqBaseSampFn w hw0)
      (hndlHkdfPrfNativeAns keyIndAnsCap)
      (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
      (hndlHkdfPrfWire (keyIndGame S))
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
      w b.q_total oa x := by
  intro hw0
  exact kernelSim1_of_arm1PhaseFacts (pqHkdfPrfWireSecW tightWidths)
    (pqBaseSampFn w hw0) (hndlHkdfPrfNativeAns keyIndAnsCap)
    (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfWire (keyIndGame S)) (fun t => (keyIndQueryKind t).isLt)
    (hkdfPrfPhaseFacts S b roMode allowRevealDh hybridCheck hS hWin hn hnIO hOK)
    oa x hx
    (fun c₀ => by
      change (BitCodec.encode c₀).length ≤ n
      rw [encode_bool_len]; unfold ramWireMin at hnMin; omega)
    hAdvBnd.1 hAdvBnd.2.1 hAdvBnd.2.2

private theorem hkdfPrfHndlRes1 (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnIO : nIO = hndlKeyIndIOBound S b n)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRes1 S b w n (hndlKeyIndAnsBudget S b n) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget UnitInHonest HkdfPrfAnsHonest hkdfPrfChalPreds
      ![hndlHkdfPrfQueryBudget S b, primQueryBudget S b]
      (hndlHkdfPrfWire (keyIndGame S))
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
      (KeyIndAdvOK S b) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  have hnIO18 : 2 ^ 18 ≤ nIO := by rw [hnIO]; unfold hndlKeyIndIOBound; omega
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  let f := pqBaseSampFn w hw0
  let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
  let _ := ws.domCodec
  let _ := ws.pairCodec
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let R' := reSampR f R₀
  let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
  have hFuels := hndlCanonRC_all_fuels_ok S b (ramWordWindow_ge64 hWin)
    (by unfold ramWireMin at hnMin; omega) hn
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
      let L := (hkdfPrfPhaseFacts S b roMode allowRevealDh hybridCheck hS hWin hn hnIO hOK).toPhaseLeaves
        (hkdfPrfRunFacts S b roMode allowRevealDh hybridCheck hS hWin hn hnIO hOK)
      exact handleChainHaltsByKind_of_inv (hndlHkdfPrfWire (keyIndGame S))
        (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
        w RAMMacros.none 2 b.q_total (keyIndKindCounts b)
        (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro)
        n nIO (canonSpace S b b.q_ro nIO) pqChalAnsBudget L.Good L.init L.fin L.step
    honestResp := hkdfPrfHonestResp S b roMode allowRevealDh hybridCheck hS hWin hn hnIO hOK
    queryCaps := fun x _ hx oa hAdvBnd _ j => by
      cases x
      have hSim := hkdfPrfKernelSim1 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnIO hOK
        oa hAdvBnd () hx
      refine res1_assoc_queryCaps_of_kernelSim1_q (pqHkdfPrfWireSecW tightWidths)
        (pqHkdfPrfW_bridgeCompat tightWidths) f (hndlHkdfPrfNativeAns keyIndAnsCap) (fun _ _ => True)
        R₀ (hndlHkdfPrfWire (keyIndGame S))
        (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
        w b.q_total hkdfPrfChalPreds ![hndlHkdfPrfQueryBudget S b, primQueryBudget S b]
        (fun g x' a _ ha => shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns tightWidths hw0 g x' a ha)
        oa () hSim
        (wireQueriesWithin_true (reSampI pqHkdfPrfIface f) _)
        (fun j' => by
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
              (hndlHkdfPrfActiveRed_eval_qPrim_bound S b roMode allowRevealDh hybridCheck
                (fun _ => oa) hGameBnd)
            rcases t with (u | pq) | xq <;> simp [assocPred, hkdfPrfChalPreds, isPrimQuery] at ht ⊢)
        j }

private theorem hkdfPrfAdvOf_eq_dslHkdfPrfAdv (S : Setup) (P : Primitives) (b : QueryBudget)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnIO : nIO = hndlKeyIndIOBound S b n)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n A.1.run) :
    HkdfPrf P (hkdfPrfAdvOf w
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
      (keyIndGame S) A.1.run b.q_total (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b)) =
      HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let f := pqBaseSampFn w hw0
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let R_prf := hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO
  have hRes := hkdfPrfHndlRes1 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnIO hOK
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
      obtain ⟨hV, hs'⟩ := prfCache_step_loc bBit (fun q : HkdfPrfQuery => P.hkdfDerive96 (q.buildIkm ss))
        sampleDRKey96 (fun x => x.1 == q₂) (fun q => hkdfDerive96_byte_lens hP (q.buildIkm ss))
        (fun _ => sampleDRKey96_lens_loc) s hs q₂ out
        (fun hb => by subst hb; simpa [StateT.run_pure] using hout)
        (fun hb => by
          subst hb
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
            pure_bind] at hout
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
      change (BitCodec.encode q₂ ++ BitCodec.encode dk).length ≤
        (BitCodec.encode q₂).length + 2 ^ 17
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
  have hGood0 : Good (List (HkdfPrfQuery × DRKey)) fullImpl [] :=
    ⟨rfl, rfl, fun _ h => by simp at h⟩
  have hSim := hkdfPrfKernelSim1 S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hnIO hOK
    A.1.run hAdvBnd () (Nat.zero_le _)
  have hRun1 : RunEqD Good
      (R_prf.eval w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => A.1.run) () b.q_total)
      ((reSampR f R₀).eval (fun _ => A.1.run) ()) :=
    runEqD_wire_of_kernelSim1 (pqHkdfPrfWireSecW tightWidths) (pqHkdfPrfW_bridgeCompat tightWidths)
      f (hndlHkdfPrfNativeAns keyIndAnsCap) R₀ (hndlHkdfPrfWire (keyIndGame S)) rfl R_prf w
      b.q_total A.1.run () hSim fun σ impl s ⟨hσ, hImpl, hS0⟩ => by
        subst hσ
        dsimp only at hImpl; subst hImpl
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
          have hStEq : st = p.2 := congrArg Prod.snd hEq
          exact hStEq ▸ hInvS
        · intro g x' st hInvS p hp
          let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
          let _ := ws.domCodec
          let _ := ws.pairCodec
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
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1,
              hCh.2⟩
          · have hCh := hHonChal st hInvS (.inl (fm.enc x')) (u, st'') hu
            exact ⟨by cases fm <;>
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1,
              hCh.2⟩
          · have hCh := hHonChal st hInvS (.inr (hkdfPrfOracle.enc c x')) (u, st'') hu
            exact ⟨by cases c <;>
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1,
              hCh.2⟩
  have hRun2 : RunEqD Good
      ((reSampR f R₀).eval (fun _ => A.1.run) ())
      (R₀.eval (fun _ => A.1.run) ()) :=
    RunEqD.of_DEqS (eval_reSampR_deq_hkdfPrf hw0 R₀ (fun _ => A.1.run) ())
      fun σ impl s ⟨hσ, hImpl, _⟩ => by
        subst hσ; dsimp only at hImpl; subst hImpl
        intro m st
        change (simulateQ fullImpl (liftM ((_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec).query (.inl (.inl m))))).run st =ᵈ _
        rw [simulateQ_query]
        change (((primBaseImpl P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) (.inl m)).run st) =ᵈ _
        rw [primBaseImpl_liftTarget_inl_run P m st]
        exact EvalDistEq.refl _
  have hDist := (hRun1.trans hRun2) (List (HkdfPrfQuery × DRKey)) fullImpl [] hGood0
  have hR0Eq : R₀.eval (fun _ => A.1.run) () =
      (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1).run := by
    rw [hndlHkdfPrfRunRed_eval]
    rfl
  rw [hR0Eq] at hDist
  exact hDist

/-- **Unified native Word-RAM `InSecHkdfPrf` closure for all 3 HNDL active modes**
(`(roMode, allowRevealDh, hybridCheck)` ∈ `{(false,true,false), (true,false,true), (true,true,false)}`)
and any `2 ^ 60 ≤ addrBound ≤ 8 * 2 ^ (w - 4)`. -/
theorem dslHkdfPrfAdv_le_inSec {S : Setup} {P : Primitives}
    (hS : SetupFits32 S) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (hndlKeyIndIOBound S b n))
      (hndlKeyIndIOBound S b n))
    (hDA : Fits w D_A)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hndlKeyIndAnsBudget S b n)
      T_A b.q_total D_A A.1.run) :
    HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) ≤
      InSecHkdfPrf P w
        (pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n))
        (pqxdhDescH (2 ^ 27) D_A)
        (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b) := by
  let ctx := mkHndlKeyIndCtxAt hP hSpqr hw hAddrLo hAddrHi hnMin hnMax hOK hDA A hA
  have hOK2 := ramWidthOK_two_ramTimeMin_of_addr (q_off := b.q_ro) (Nat.le_add_right b.q_ro b.q_roRoot) hOK
  have hnLeIO : n ≤ hndlKeyIndIOBound S b n := by
    unfold hndlKeyIndIOBound hndlKeyIndAnsBound; omega
  have hCert : Link1.HndlTightCert1 (2 ^ 27)
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hw n (hndlKeyIndIOBound S b n)) :=
    hndlTightCert1_hkdfPrf (n := n) S b roMode allowRevealDh hybridCheck hw hOK2
  have hRes := hkdfPrfHndlRes1 S b roMode allowRevealDh hybridCheck hS hw hnMin hnLeIO rfl hOK2
  obtain ⟨prfNat, hBnd, hRAM, hEqNat⟩ := hndl_hkdfPrf_link_tight ctx hCert hRes
  have hEqDsl := hkdfPrfAdvOf_eq_dslHkdfPrfAdv S P b hP hSpqr roMode allowRevealDh hybridCheck
    hS hw hnMin hnLeIO rfl hOK2 A ctx.hAdvBnd
  rw [← hEqDsl, hEqNat]
  exact le_inSecHkdfPrf hBnd hRAM

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileHkdfPrf
