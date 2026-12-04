/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFits  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkA
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkB
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkC
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkD
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpa
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.NatRangeCut

/-!
# Universal `AuCpaSide` Bounds, 6-Phase `compFitsW`, Invariants, & `AuCpaShortDom` (`PqCanonAuthCpaPhaseFits`)

**Not trusted.** Untrusted proof module (`std3` axioms only).

Completes all six `compFitsW` obligations (`init`, `handlePre`, `chDone`, `resume`, `handlePost`,
`finish`), post-fixed-point state/pause invariants (`CpaStInv`, `CpaPauseInv`, `CpaTightStInv`,
`CpaTightPauseInv`), `AuCpaShortDom` `compQFit`, `NoDhSecretsAuth`, pause-payload sum bounds, and
`CpaStateBnd` / `finish` extractors for `canonAuCpaR2 S b w (cpa_hw0 hw)` across **all**
`64 ≤ w ≤ 192`, **all** `b : QueryBudget`, **all** `SetupFits32 S`, and **arbitrary** `n : Nat`
(**zero** `n ≤ ramWireMax` hypothesis).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaPhaseFits

set_option linter.constructorNameAsVariable false

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK ramTime)
open _root_.ReductionDsl (AtomicSort Comp Env Expr Iface PB Ty UniformSamplerTag Var bits bundleV
  foldML iterM pqAtomicOps pqAtomicSamplers pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup SetupFits32
  authMaxAdLen authMaxMsgLen authMaxWireLen authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authQT authQenc pqAuthPrimIface preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (B PSamp PTag pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaDefaultChC cpaInitC cpaPayloadTy
  cpaResumeHC cpaStTy finishCpaHC spkHonIdealFromPeerHC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext aNone anyMV authHybridStateFixedTy
  authRespTy authStateTy bindV caseOptV caseSumV checkBundleProvenanceExactHC corruptFixedB eAny
  eCaseOpt eCaseSum eFind eMap findHonestC findHonestHC findMV genOpkFixedB genSpkFixedB hkdfRoC
  idealAuthSessionTy idealShadowTy initPrin1KeyFixedB isAdvRegC isGameOpkHC isGameSpkHC
  koskBundleOkHC koskSenderOkC kyberCheckE letV matchIdealHC preKeyBundleTy recvQTy registerFixedB
  rootRoC sendQTy stUpd ahsUpd ahsfMk v)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aop compRename
  embedCtx embedTy embedVal embedVal_projVal exprRename liftRen mapAuthPrimQuery mapComp mapExpr
  mapOpExpr mapSamp projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap
  avlInsertAtPathC avlSearchB192C avlSearchPair32C sampleDrKey96AtomicC samplePbytes32C
  sampleRootPair64AtomicC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authFixedAtomicTy authFixedShadowStTy authQueryAtomicTy authRecvQAtomicTy
  authRespAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ emptyRoBothAvlE fixedRoCacheE
  fixedRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB roAvlTy
  roBothAvlTy roFixedShadowArmC roRootAvlTy roRootFixedShadowArmC roRootShadowStepC roShadowStepC
  syncFixedShadowRespC syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBind2C shadowBindC shadowFstC shadowInitC skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  aeadCpa1KeyKindProgH cpaBaseArmC cpaKindChDoneC cpaKindFinishC cpaKindHandlePostC
  cpaKindHandlePreC cpaKindInitC cpaKindResumeC cpaRecvArmC cpaRecvKC cpaRebuildE cpaSendSlotKB
  dropShadow0 dropShadow1 liftAuthPrim1 shA)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pbLay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh
  avoidsDhSecrets_of_not_contains compNoDhB compNoDhB_sound containsDhSecretsB cpaH_noDh_handlePost
  cpaH_noDh_handlePre cpaH_noDh_resume)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths
  ansBridgeReSamp canonAuthPTag canonAuthPTagQuery canonAuthPrimC mapQueryComp tightWidths
  widenAeadDom widenPBE_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (cpaH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (compFitsW_canonAuthPrimReSamp
  gsupp_canonAuthPrimReSamp_subset nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (widenRoom_of_ge64_le192)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2 (CanonGuardOK
  canonAuthPTagQuery_gsupp_prim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG (authPrimAnsAG
  canonGuardOK_nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  compQFit_reSampC_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (compQFit_mapQueryComp_in
  pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (canonAuthPrimC_compNoDhB compNoDhB_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort (CpaPayloadRoOk CpaQueryShort
  CpaRoBothInv canonAuCpaR2_compQFit_chDone canonAuCpaR2_compQFit_finish
  canonAuCpaR2_compQFit_handlePost canonAuCpaR2_compQFit_handlePre canonAuCpaR2_compQFit_init
  canonAuCpaR2_compQFit_resume cpaAvlHStep cpaAvlHStep_mono cpaKindHandlePostC_ok
  cpaKindHandlePreC_ok cpaKindInitC_ok cpaKindResumeC_ok cpaQueryShort_of_encQ prfRoList_projVal
  prfRootList_projVal projVal_cpaSt_fhst projVal_fhst_base)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (cpa_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX (cpaStateHst
  nativeAnsAG_pow8_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep (cpaYOKLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFits (cpa_fitsFin_raw
  valFitsW_of_cpaYOK valFitsW_of_nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX (CpaStateBnd)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev (AuCpaAeadDom AuCpaShortDom BLen CtxLev EnvLN EnvLev NatLN TyLev ValLev auAuthPrimCapG_canon_le auCpaTightCapG auCpaTightCapG_canon_le baseLevConst compGrow evalCompLev evalCompLev_sound maxConstC maxConstE maxIterC natLN_mono omax omaxOk omaxOk_omax tyAllowedB tyLevConst tyLevOkB tyLevZero tyLevZero_okB valFitsW_of_lev_ln valLev_leNorm)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFits (auCpaChOutShp auCpaPayShp auCpaPayShp_33334_ok auCpaPayShp_932068_ok auCpaPostOutShp
  auCpaPreOutShp auCpaRecvQShp auCpaRespShp auCpaStShp auCpaStShp_33334_ok auCpaStShp_932068_ok
  checkPostB cpaArmCorrupt cpaArmCtx cpaArmGenOpk cpaArmGenSpk cpaArmInitPrin cpaArmRegister
  cpaArmRevealDh cpaArmRo cpaArmRoRoot cpaArmSendPost cpaArmSendPre gInB gYB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkA (check_armCorrupt_33334 check_armCorrupt_932068 check_armGenOpk_33334 check_armGenOpk_932068
  check_armGenSpk_33334 check_armGenSpk_932068 check_armInitPrin_33334 check_armInitPrin_932068
  check_chDone_33334 check_chDone_932068 check_init_33334 check_init_932068 check_resume_33334
  check_resume_932068)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkB (check_armSendPre_false_33334 check_armSendPre_false_932068 check_armSendPre_true_33334
  check_armSendPre_true_932068)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkC (check_armSendPost_false_33334 check_armSendPost_false_932068 check_armSendPost_true_33334
  check_armSendPost_true_932068)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkD (check_armRecv_false_33334 check_armRecv_false_932068 check_armRecv_true_33334
  check_armRecv_true_932068 check_armRegister_33334 check_armRegister_932068
  check_armRevealDh_33334 check_armRevealDh_932068 check_armRoRoot_33334 check_armRoRoot_932068
  check_armRo_33334 check_armRo_932068)

/-! ## §1. Universal `AuCpaSide` Word-Width Bounds (`64 ≤ w ≤ 192`, Arbitrary `n : Nat`) -/

section WidthBounds

/-- Static loop/literal ceiling across all of `aeadCpa1KeyKindProgH S b`. -/
@[expose] def cpaM (b : QueryBudget) : Nat :=
  100000 + 8 * b.q_total

/-- Base `NatLN` threshold covering `3000000 + 32 * (authNIO n / 9)`, `2 ^ 32`, `cpaM b`, and `400`. -/
@[expose] def cpaNBase (b : QueryBudget) (n : Nat) : Nat :=
  4300000000 + 32 * (authNIO n / 9) + 8 * b.q_total

/-- Step-indexed `NatLN` threshold (`+ 25000` per phase step). -/
@[expose] def cpaNStep (b : QueryBudget) (n k : Nat) : Nat :=
  cpaNBase b n + 25000 * k

/-- Canonical `CpaRoBothInv` key-length ceiling (`max 87411 (n / 9)`). -/
@[expose] def cpaLKey (n : Nat) : Nat :=
  max 87411 (n / 9)

/-- Bundled word-width & setup side condition for `canonAuCpaR2` (valid for arbitrary `n : Nat`). -/
@[expose] def AuCpaSide (S : Setup) (b : QueryBudget) (w n : Nat) : Prop :=
  64 ≤ w ∧ w ≤ 192 ∧ SetupFits32 S ∧
  RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)

private theorem ramWidthOK_lt_pow {w T nIO : Nat} (hw : RAMWidthOK w T nIO) :
    (T + nIO + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at hw
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    (Nat.pow_le_pow_right (by decide) hw)

private theorem pqxdhRAMTimeMin_io_lb (S : Setup) (b : QueryBudget) (q_off nIO : Nat) :
    1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhRAMTimeMin S b q_off nIO := by
  have hU : 1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhRAMTime S b nIO := by
    unfold pqxdhRAMTime
    dsimp only [ramTime, _root_.MainSecurity.RAMBound.ramTimeK,
      _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]
    omega
  have hSp : 1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhRAMTimeSplit S b q_off nIO := by
    unfold pqxdhRAMTimeSplit
    dsimp only [ramTime, _root_.MainSecurity.RAMBound.ramTimeK,
      _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]
    omega
  exact le_min hU hSp

/-- Master linear inequality extracted from `64 ≤ w` and `RAMWidthOK` (zero `n ≤ ramWireMax`). -/
theorem cpa_width_master {S : Setup} {b : QueryBudget} {w n : Nat}
    (hw64 : 64 ≤ w)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)) :
    133120 * authNIO n + 139586570240 * b.q_total + 133120 < 2 ^ w ∧
    18446744073709551616 ≤ 2 ^ w := by
  have hlt := ramWidthOK_lt_pow hwOK
  have hT := pqxdhRAMTimeMin_io_lb S b (b.q_ro + b.q_roRoot) (authNIO n)
  have hNIO_min : 1048576 ≤ authNIO n := by
    have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
    unfold authNIO; rw [h20]; exact le_max_right _ _
  have hpow64 : 18446744073709551616 ≤ 2 ^ w := by
    have hp : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [← hp]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hw64
  generalize pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) = T at hlt hT
  generalize authNIO n = nio at hlt hT hNIO_min
  have hw65 : 65 ≤ w + 1 := Nat.succ_le_succ hw64
  have h130T : 130 * T < 2 ^ w := by
    have hle : 130 * T ≤ (2 * T + nio + 1) * (w + 1) := by
      calc 130 * T = 2 * T * 65 := by ring
        _ ≤ (2 * T + nio + 1) * 65 := Nat.mul_le_mul_right 65 (by omega)
        _ ≤ (2 * T + nio + 1) * (w + 1) := Nat.mul_le_mul_left _ hw65
    exact lt_of_le_of_lt hle hlt
  have hmul : (nio + 1) + 1048577 * b.q_total ≤ (b.q_total + 1) * (nio + 1) := by
    have hq : 1048577 * b.q_total ≤ b.q_total * (nio + 1) := by
      rw [Nat.mul_comm b.q_total]
      exact Nat.mul_le_mul_right b.q_total (by omega)
    calc (nio + 1) + 1048577 * b.q_total
        ≤ (nio + 1) + b.q_total * (nio + 1) := Nat.add_le_add_left hq _
      _ = (b.q_total + 1) * (nio + 1) := by ring
  have h130_lb : 133120 * nio + 139586570240 * b.q_total + 133120 ≤ 130 * T := by
    calc 133120 * nio + 139586570240 * b.q_total + 133120
        = 133120 * ((nio + 1) + 1048577 * b.q_total) := by ring
      _ ≤ 133120 * ((b.q_total + 1) * (nio + 1)) := Nat.mul_le_mul_left 133120 hmul
      _ = 130 * (1024 * ((b.q_total + 1) * (nio + 1))) := by ring
      _ ≤ 130 * T := Nat.mul_le_mul_left 130 (by omega)
  exact ⟨lt_of_le_of_lt h130_lb h130T, hpow64⟩

/-- Universal linear `Fits w X` criterion across all `64 ≤ w` and all `n : Nat`. -/
theorem fits_of_cpa_linear {S : Setup} {b : QueryBudget} {w n X : Nat}
    (hw64 : 64 ≤ w)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hX : 2 * X ≤ 133120 * authNIO n + 139586570240 * b.q_total + 18446744073709684736) :
    Fits w X := by
  unfold Fits
  obtain ⟨h1, h2⟩ := cpa_width_master hw64 hwOK
  have h2lt : 2 * X < 2 * 2 ^ w := by omega
  exact Nat.lt_of_mul_lt_mul_left h2lt

theorem authNIO_ge_n {n : Nat} : n + 262144 ≤ authNIO n := by
  have h18 : (2 : Nat) ^ 18 = 262144 := by decide
  unfold authNIO; rw [h18]; exact le_max_left _ _

theorem cpa_fits_nStep {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4) :
    Fits w (cpaNStep b n k + 25000) := by
  refine fits_of_cpa_linear hSide.1 hSide.2.2.2 ?_
  unfold cpaNStep cpaNBase
  have hdiv : 9 * (authNIO n / 9) ≤ authNIO n := Nat.mul_div_le (authNIO n) 9
  omega

theorem cpa_fits_byteMax {S : Setup} {b : QueryBudget} {w n : Nat}
    (hSide : AuCpaSide S b w n) :
    Fits w (9 * (3000000 + 32 * (authNIO n / 9)) + 1) := by
  refine fits_of_cpa_linear hSide.1 hSide.2.2.2 ?_
  have hdiv : 9 * (authNIO n / 9) ≤ authNIO n := Nat.mul_div_le (authNIO n) 9
  omega

theorem cpa_fits_opMax {S : Setup} {b : QueryBudget} {w n : Nat}
    (hSide : AuCpaSide S b w n) :
    Fits w (opFitsK * w * (3000000 + 32 * (authNIO n / 9) + 30)) := by
  refine fits_of_cpa_linear hSide.1 hSide.2.2.2 ?_
  have hw192 := hSide.2.1
  have hw16 : opFitsK * w ≤ 3072 := by unfold opFitsK; omega
  have hmul : opFitsK * w * (3000000 + 32 * (authNIO n / 9) + 30) ≤
      3072 * (3000030 + 32 * (authNIO n / 9)) :=
    Nat.mul_le_mul hw16 (by omega)
  have hdiv : 9 * (authNIO n / 9) ≤ authNIO n := Nat.mul_div_le (authNIO n) 9
  omega

theorem cpa_widenRoom_arg {S : Setup} {b : QueryBudget} {w n L4 : Nat}
    (hSide : AuCpaSide S b w n) (hL4 : L4 ≤ authNIO n / 9) :
    WidenRoom w (2000000 + 2 * L4) := by
  have hdiv : 9 * (authNIO n / 9) ≤ authNIO n := Nat.mul_div_le (authNIO n) 9
  refine ⟨?_, ?_⟩
  · refine fits_of_cpa_linear hSide.1 hSide.2.2.2 ?_
    have hw192 := hSide.2.1
    have hw16 : opFitsK * w ≤ 3072 := by unfold opFitsK; omega
    have hb : 2 * (((2000000 + 2 * L4) + 31) / 32 + 1) + 1 ≤ 125006 + L4 := by omega
    have hmul : opFitsK * w * (2 * (((2000000 + 2 * L4) + 31) / 32 + 1) + 1) ≤
        3072 * (125006 + L4) := Nat.mul_le_mul hw16 hb
    omega
  · refine fits_of_cpa_linear hSide.1 hSide.2.2.2 ?_
    omega

theorem cpa_widenRoom_capG {w : Nat} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (t : AuthPTag) :
    WidenRoom w (auAuthPrimCapG authAnsCap (canonAuthPTag tightWidths t) / 9) := by
  refine widenRoom_of_ge64_le192 hw64 hw192 ?_
  have hle : auAuthPrimCapG authAnsCap (canonAuthPTag tightWidths t) ≤ 2 ^ 23 := by
    rcases t with t0 | t0 <;> cases t0 <;>
      simp [canonAuthPTag, auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap]
  omega

/-- `avlHeightCap F.K_cap ≤ 400` for all `w ≤ 192` under `AuCpaSide`. -/
theorem cpa_avlHeightCap_le_400 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hSide : AuCpaSide S b w n) :
    avlHeightCap (AuthKindFuels.ofBudget S b).K_cap ≤ 400 := by
  obtain ⟨h1, _⟩ := cpa_width_master hSide.1 hSide.2.2.2
  have hw192 := hSide.2.1
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide : 0 < 2) hw192
  have hq : b.q_total < 2 ^ 192 := lt_of_le_of_lt (by omega) (lt_of_lt_of_le h1 hpow)
  let K := (AuthKindFuels.ofBudget S b).K_cap
  have hK : K ≤ 3 * b.q_total + 1 := by
    dsimp only [K, AuthKindFuels.ofBudget]
    have hm1 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
    have hm2 : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
    omega
  have hK_lt : K < 2 ^ 194 := by
    have h4 : (2 : Nat) ^ 194 = 4 * 2 ^ 192 := by ring
    omega
  have hlog : Nat.log 2 K < 194 := by
    by_cases h0 : K = 0
    · rw [h0]; decide
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hK_lt
  unfold avlHeightCap bits
  change 2 * (Nat.log 2 K + 1) ≤ 400
  omega

theorem cpa_fuels_le_cpaM (S : Setup) (b : QueryBudget) {w n : Nat}
    (hSide : AuCpaSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    100000 ≤ cpaM b ∧
    F.K_on ≤ cpaM b ∧
    F.K_ro ≤ cpaM b ∧
    min F.K_on S.N_dh ≤ cpaM b ∧
    4 * min F.K_on S.N_dh ≤ cpaM b ∧
    min F.K_on S.N_sess_tot ≤ cpaM b ∧
    min b.q_total S.N_send_tot ≤ cpaM b ∧
    avlHeightCap F.K_cap ≤ cpaM b := by
  intro F
  have hAvl := cpa_avlHeightCap_le_400 hSide
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hDh : min F.K_on S.N_dh ≤ b.q_total := le_trans (Nat.min_le_left _ _) hKon
  have hSess : min F.K_on S.N_sess_tot ≤ b.q_total := le_trans (Nat.min_le_left _ _) hKon
  have hSend : min b.q_total S.N_send_tot ≤ b.q_total := Nat.min_le_left _ _
  dsimp only [F] at *
  unfold cpaM
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end WidthBounds

/-! ## §2. `omaxOk` Checkers (`natLitOkC`, `loopsOkC`, `maxIterC`) & `runCheckPost` -/

section LoopAndLitChecks

/-- Checks that every `.nat n` and `.mulK/.divK/.modK k` is `≤ 100000` (ignoring loop `K`s). -/
@[expose] def natLitOkE : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => decide (n ≤ 100000)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .cons a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      natLitOkE a && natLitOkE b
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a =>
      decide (k ≤ 100000) && natLitOkE a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a =>
      natLitOkE a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b =>
      natLitOkE c && natLitOkE a && natLitOkE b

@[expose] def natLitOkC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => natLitOkE e
  | _, _, .bind c k => natLitOkC c && natLitOkC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      natLitOkE b && natLitOkC c && natLitOkC d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      natLitOkE e && natLitOkC body
  | _, _, .consumeFirstM _ l p mk => natLitOkE l && natLitOkC p && natLitOkE mk
  | _, _, .foldM _ l z f => natLitOkE l && natLitOkE z && natLitOkC f

/-- Checks that every loop bound `K` (and `.sample (.index K)`) satisfies `K ≤ M`. -/
@[expose] def loopsOkE (M : Nat) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .cons a b => loopsOkE M a ∧ loopsOkE M b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => loopsOkE M a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      loopsOkE M c ∧ loopsOkE M a ∧ loopsOkE M b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K ≤ M ∧ loopsOkE M a ∧ loopsOkE M b
  | _, _, .foldrB K l z f => K ≤ M ∧ loopsOkE M l ∧ loopsOkE M z ∧ loopsOkE M f

@[expose] def loopsOkC (M : Nat) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → Prop
  | _, _, .ret e | _, _, .query _ e => loopsOkE M e
  | _, _, .sample tag e =>
      (match tag with | .index K => K ≤ M | _ => True) ∧ loopsOkE M e
  | _, _, .bind c k => loopsOkC M c ∧ loopsOkC M k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      loopsOkE M b ∧ loopsOkC M c ∧ loopsOkC M d
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      K ≤ M ∧ loopsOkE M e ∧ loopsOkC M body
  | _, _, .consumeFirstM K l p mk => K ≤ M ∧ loopsOkE M l ∧ loopsOkC M p ∧ loopsOkE M mk
  | _, _, .foldM K l z f => K ≤ M ∧ loopsOkE M l ∧ loopsOkE M z ∧ loopsOkC M f

theorem omaxOk_maxConstE_of_ok {M : Nat} (hM : 100000 ≤ M) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      natLitOkE e = true → loopsOkE M e → omaxOk M (maxConstE e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intros; trivial
  | nat n =>
      intro hn _
      simp only [natLitOkE, decide_eq_true_eq] at hn
      exact le_trans hn hM
  | mulK k a iha | divK k a iha | modK k a iha =>
      intro hn hl
      simp only [natLitOkE, Bool.and_eq_true, decide_eq_true_eq] at hn
      rw [maxConstE, omaxOk_omax]
      exact ⟨le_trans hn.1 hM, iha hn.2 hl⟩
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha
  | len a iha | tconst a iha | op _ a iha =>
      intro hn hl; exact iha hn hl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb | letE a b iha ihb | cons a b iha ihb =>
      intro hn hl
      simp only [natLitOkE, Bool.and_eq_true] at hn
      rw [maxConstE, omaxOk_omax]
      exact ⟨iha hn.1 hl.1, ihb hn.2 hl.2⟩
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      intro hn hl
      simp only [natLitOkE, Bool.and_eq_true] at hn
      rw [maxConstE, omaxOk_omax, omaxOk_omax]
      exact ⟨ihc hn.1.1 hl.1, iha hn.1.2 hl.2.1, ihb hn.2 hl.2.2⟩
  | appendL K a b iha ihb | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
      intro hn hl
      simp only [natLitOkE, Bool.and_eq_true] at hn
      rw [maxConstE, omaxOk_omax, omaxOk_omax]
      exact ⟨hl.1, iha hn.1 hl.2.1, ihb hn.2 hl.2.2⟩
  | foldrB K l z f ihl ihz ihf =>
      intro hn hl
      simp only [natLitOkE, Bool.and_eq_true] at hn
      rw [maxConstE, omaxOk_omax, omaxOk_omax, omaxOk_omax]
      exact ⟨hl.1, ihl hn.1.1 hl.2.1, ihz hn.1.2 hl.2.2.1, ihf hn.2 hl.2.2.2⟩

theorem omaxOk_maxConstC_of_ok {M : Nat} (hM : 100000 ≤ M) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      natLitOkC c = true → loopsOkC M c → omaxOk M (maxConstC c) := by
  intro Γ t c
  induction c with
  | ret e | query _ e =>
      intro hn hl; exact omaxOk_maxConstE_of_ok hM e hn hl
  | sample tag e =>
      intro hn hl
      cases tag with
      | index K =>
          rw [maxConstC, omaxOk_omax]
          exact ⟨hl.1, omaxOk_maxConstE_of_ok hM e hn hl.2⟩
      | bool | base _ =>
          exact omaxOk_maxConstE_of_ok hM e hn hl.2
  | bind c k ihc ihk =>
      intro hn hl
      simp only [natLitOkC, Bool.and_eq_true] at hn
      rw [maxConstC, omaxOk_omax]
      exact ⟨ihc hn.1 hl.1, ihk hn.2 hl.2⟩
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      intro hn hl
      simp only [natLitOkC, Bool.and_eq_true] at hn
      rw [maxConstC, omaxOk_omax, omaxOk_omax]
      exact ⟨omaxOk_maxConstE_of_ok hM b hn.1.1 hl.1, ihc hn.1.2 hl.2.1, ihd hn.2 hl.2.2⟩
  | iter K e body ih | findM K e body ih | anyM K e body ih | mapM K e body ih =>
      intro hn hl
      simp only [natLitOkC, Bool.and_eq_true] at hn
      rw [maxConstC, omaxOk_omax, omaxOk_omax]
      exact ⟨hl.1, omaxOk_maxConstE_of_ok hM e hn.1 hl.2.1, ih hn.2 hl.2.2⟩
  | consumeFirstM K l p mk ih =>
      intro hn hl
      simp only [natLitOkC, Bool.and_eq_true] at hn
      rw [maxConstC, omaxOk_omax, omaxOk_omax, omaxOk_omax]
      exact ⟨hl.1, omaxOk_maxConstE_of_ok hM l hn.1.1 hl.2.1,
        ih hn.1.2 hl.2.2.1, omaxOk_maxConstE_of_ok hM mk hn.2 hl.2.2.2⟩
  | foldM K l z f ih =>
      intro hn hl
      simp only [natLitOkC, Bool.and_eq_true] at hn
      rw [maxConstC, omaxOk_omax, omaxOk_omax, omaxOk_omax]
      exact ⟨hl.1, omaxOk_maxConstE_of_ok hM l hn.1.1 hl.2.1,
        omaxOk_maxConstE_of_ok hM z hn.1.2 hl.2.2.1, ih hn.2 hl.2.2.2⟩

theorem loopsOkE_rename {M : Nat} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t),
      loopsOkE M e → loopsOkE M (exprRename ξ e) := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intros; trivial
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha | op _ a iha =>
      intro h; exact iha ξ h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb | cons a b iha ihb =>
      intro h; exact ⟨iha ξ h.1, ihb ξ h.2⟩
  | letE a b iha ihb =>
      intro h; exact ⟨iha ξ h.1, ihb (liftRen ξ) h.2⟩
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
      intro h; exact ⟨ihc ξ h.1, iha ξ h.2.1, ihb ξ h.2.2⟩
  | caseOpt c a b ihc iha ihb =>
      intro h; exact ⟨ihc ξ h.1, iha ξ h.2.1, ihb (liftRen ξ) h.2.2⟩
  | caseSum c a b ihc iha ihb =>
      intro h; exact ⟨ihc ξ h.1, iha (liftRen ξ) h.2.1, ihb (liftRen ξ) h.2.2⟩
  | appendL _ a b iha ihb =>
      intro h; exact ⟨h.1, iha ξ h.2.1, ihb ξ h.2.2⟩
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      intro h; exact ⟨h.1, iha ξ h.2.1, ihb (liftRen ξ) h.2.2⟩
  | foldrB _ l z f ihl ihz ihf =>
      intro h; exact ⟨h.1, ihl ξ h.2.1, ihz ξ h.2.2.1, ihf (liftRen (liftRen ξ)) h.2.2.2⟩

theorem loopsOkC_rename {M : Nat} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      loopsOkC M c → loopsOkC M (compRename ξ c) := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e | query _ e => intro h; exact loopsOkE_rename ξ e h
  | sample s e => intro h; cases s <;> exact ⟨h.1, loopsOkE_rename ξ e h.2⟩
  | bind c k ihc ihk => intro h; exact ⟨ihc ξ h.1, ihk (liftRen ξ) h.2⟩
  | ite b c d ihc ihd => intro h; exact ⟨loopsOkE_rename ξ b h.1, ihc ξ h.2.1, ihd ξ h.2.2⟩
  | caseOpt b c d ihc ihd =>
      intro h; exact ⟨loopsOkE_rename ξ b h.1, ihc ξ h.2.1, ihd (liftRen ξ) h.2.2⟩
  | caseSum b c d ihc ihd =>
      intro h; exact ⟨loopsOkE_rename ξ b h.1, ihc (liftRen ξ) h.2.1, ihd (liftRen ξ) h.2.2⟩
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
      intro h; exact ⟨h.1, loopsOkE_rename ξ e h.2.1, ih (liftRen ξ) h.2.2⟩
  | consumeFirstM _ l p mk ih =>
      intro h; exact ⟨h.1, loopsOkE_rename ξ l h.2.1, ih (liftRen ξ) h.2.2.1,
        loopsOkE_rename (liftRen ξ) mk h.2.2.2⟩
  | foldM _ l z f ih =>
      intro h; exact ⟨h.1, loopsOkE_rename ξ l h.2.1, loopsOkE_rename ξ z h.2.2.1,
        ih (liftRen (liftRen ξ)) h.2.2.2⟩

theorem maxIterC_rename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      maxIterC (compRename ξ c) = maxIterC c := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp [compRename, maxIterC, *]

/-- Legacy-DSL loop-bound predicate (`pqxdhOps` / `pqPrimIface`), lifted through `mapComp tlAuthPrim`. -/
@[expose] def loopsOkLegE (M : Nat) : {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Expr pqxdhOps Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .cons a b => loopsOkLegE M a ∧ loopsOkLegE M b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => loopsOkLegE M a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      loopsOkLegE M c ∧ loopsOkLegE M a ∧ loopsOkLegE M b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K ≤ M ∧ loopsOkLegE M a ∧ loopsOkLegE M b
  | _, _, .foldrB K l z f => K ≤ M ∧ loopsOkLegE M l ∧ loopsOkLegE M z ∧ loopsOkLegE M f

@[expose] def loopsOkLegC (M : Nat) : {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Comp pqxdhOps pqPrimIface Γ t → Prop
  | _, _, .ret e | _, _, .query _ e => loopsOkLegE M e
  | _, _, .sample tag e =>
      (match tag with | .index K => K ≤ M | _ => True) ∧ loopsOkLegE M e
  | _, _, .bind c k => loopsOkLegC M c ∧ loopsOkLegC M k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      loopsOkLegE M b ∧ loopsOkLegC M c ∧ loopsOkLegC M d
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      K ≤ M ∧ loopsOkLegE M e ∧ loopsOkLegC M body
  | _, _, .consumeFirstM K l p mk => K ≤ M ∧ loopsOkLegE M l ∧ loopsOkLegC M p ∧ loopsOkLegE M mk
  | _, _, .foldM K l z f => K ≤ M ∧ loopsOkLegE M l ∧ loopsOkLegE M z ∧ loopsOkLegC M f

theorem loopsOkE_mapExpr {M : Nat} :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t),
      loopsOkLegE M e → loopsOkE M (mapExpr e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intros; trivial
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      intro h; exact iha h
  | op o a iha =>
      intro h
      rcases o with o0 | o0 <;> cases o0 <;> exact iha h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb | letE a b iha ihb | cons a b iha ihb =>
      intro h; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      intro h; exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | appendL _ a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      intro h; exact ⟨h.1, iha h.2.1, ihb h.2.2⟩
  | foldrB _ l z f ihl ihz ihf =>
      intro h; exact ⟨h.1, ihl h.2.1, ihz h.2.2.1, ihf h.2.2.2⟩

theorem loopsOkC_mapSamp {M : Nat} {Γ : List (Ty pqAtomicSig)} (s : PSamp)
    (hs : match s with | .index K => K ≤ M | _ => True) :
    loopsOkC M (mapSamp aiAuthPrim (Γ := Γ) s) := by
  cases s with
  | index K => exact ⟨hs, trivial⟩
  | bool => exact ⟨trivial, trivial⟩
  | bytes32 => exact ⟨⟨trivial, trivial⟩, trivial⟩
  | random64 => exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial⟩⟩
  | drKey96 => exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩⟩⟩
  | msgKeys80 => exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩⟩⟩

theorem loopsOkC_mapComp {M : Nat} :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t),
      loopsOkLegC M c → loopsOkC M (mapComp tlAuthPrim c) := by
  intro Γ t c
  induction c with
  | ret e => intro h; exact loopsOkE_mapExpr e h
  | sample tag _ =>
      intro h
      cases tag with
      | index K => exact loopsOkC_mapSamp (.index K) h.1
      | bool => exact loopsOkC_mapSamp .bool trivial
      | bytes32 => exact loopsOkC_mapSamp .bytes32 trivial
      | random64 => exact loopsOkC_mapSamp .random64 trivial
      | drKey96 => exact loopsOkC_mapSamp .drKey96 trivial
      | msgKeys80 => exact loopsOkC_mapSamp .msgKeys80 trivial
  | query g e =>
      intro h
      cases g <;> exact loopsOkE_mapExpr e h
  | bind c k ihc ihk => intro h; exact ⟨ihc h.1, ihk h.2⟩
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      intro h; exact ⟨loopsOkE_mapExpr b h.1, ihc h.2.1, ihd h.2.2⟩
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
      intro h; exact ⟨h.1, loopsOkE_mapExpr e h.2.1, ih h.2.2⟩
  | consumeFirstM _ l p mk ih =>
      intro h; exact ⟨h.1, loopsOkE_mapExpr l h.2.1, ih h.2.2.1, loopsOkE_mapExpr mk h.2.2.2⟩
  | foldM _ l z f ih =>
      intro h; exact ⟨h.1, loopsOkE_mapExpr l h.2.1, loopsOkE_mapExpr z h.2.2.1, ih h.2.2.2⟩

theorem loopsOkC_liftAuthPrim1 {M : Nat} {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a))
    (he : loopsOkE M e) (hc : loopsOkLegC M c) :
    loopsOkC M (liftAuthPrim1 c e) :=
  ⟨he, loopsOkC_rename _ _ (loopsOkC_mapComp c hc)⟩

@[expose] def noIterLegC : {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Comp pqxdhOps pqPrimIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noIterLegC c && noIterLegC k
  | _, _, .findM _ _ p | _, _, .anyM _ _ p | _, _, .mapM _ _ p | _, _, .consumeFirstM _ _ p _ =>
      noIterLegC p
  | _, _, .iter _ _ _ | _, _, .foldM _ _ _ _ => false

theorem maxIterC_mapComp_none :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t),
      noIterLegC c = true → maxIterC (mapComp tlAuthPrim c) = none := by
  intro Γ t c
  induction c with
  | ret _ => intros; rfl
  | sample tag _ =>
      intros
      cases tag <;> rfl
  | query g _ => intros; cases g <;> rfl
  | bind c k ihc ihk | ite _ c k ihc ihk | caseOpt _ c k ihc ihk | caseSum _ c k ihc ihk =>
      intro h
      simp only [noIterLegC, Bool.and_eq_true] at h
      dsimp only [mapComp, maxIterC]
      rw [ihc h.1, ihk h.2]; rfl
  | findM _ _ p ih | anyM _ _ p ih | mapM _ _ p ih | consumeFirstM _ _ p _ ih =>
      intro h; exact ih h
  | iter _ _ _ | foldM _ _ _ _ => intro h; cases h

theorem maxIterC_liftAuthPrim1_none {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (hc : noIterLegC c = true) :
    maxIterC (liftAuthPrim1 c e) = none := by
  unfold liftAuthPrim1
  dsimp only [maxIterC]
  rw [maxIterC_rename, maxIterC_mapComp_none c hc]
  rfl

/-- Check that a legacy expression has zero loops (`noLoopsLegE e = true`). -/
@[expose] def noLoopsLegE : {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Expr pqxdhOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .cons a b => noLoopsLegE a && noLoopsLegE b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => noLoopsLegE a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      noLoopsLegE c && noLoopsLegE a && noLoopsLegE b
  | _, _, .appendL _ _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _
  | _, _, .foldrB _ _ _ _ => false

theorem loopsOkLegE_of_noLoops {M : Nat} :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t),
      noLoopsLegE e = true → loopsOkLegE M e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intros; trivial
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha | op _ a iha =>
      intro h; exact iha h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb | letE a b iha ihb | cons a b iha ihb =>
      intro h; simp only [noLoopsLegE, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      intro h; simp only [noLoopsLegE, Bool.and_eq_true] at h
      exact ⟨ihc h.1.1, iha h.1.2, ihb h.2⟩
  | appendL _ _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      intro h; cases h

@[expose] def noLoopsLegC : {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Comp pqxdhOps pqPrimIface Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => noLoopsLegE e
  | _, _, .sample tag e =>
      (match tag with | .index _ => false | _ => true) && noLoopsLegE e
  | _, _, .bind c k => noLoopsLegC c && noLoopsLegC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      noLoopsLegE b && noLoopsLegC c && noLoopsLegC d
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => false

theorem loopsOkLegC_of_noLoops {M : Nat} :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t),
      noLoopsLegC c = true → loopsOkLegC M c := by
  intro Γ t c
  induction c with
  | ret e | query _ e => intro h; exact loopsOkLegE_of_noLoops e h
  | sample tag e =>
      intro h; simp only [noLoopsLegC, Bool.and_eq_true] at h
      cases tag with
      | index _ => cases h.1
      | _ => exact ⟨trivial, loopsOkLegE_of_noLoops e h.2⟩
  | bind c k ihc ihk =>
      intro h; simp only [noLoopsLegC, Bool.and_eq_true] at h; exact ⟨ihc h.1, ihk h.2⟩
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      intro h; simp only [noLoopsLegC, Bool.and_eq_true] at h
      exact ⟨loopsOkLegE_of_noLoops b h.1.1, ihc h.1.2, ihd h.2⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      intro h; cases h

@[expose] def noLoopsAtomE : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .cons a b => noLoopsAtomE a && noLoopsAtomE b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => noLoopsAtomE a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      noLoopsAtomE c && noLoopsAtomE a && noLoopsAtomE b
  | _, _, .appendL _ _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _
  | _, _, .foldrB _ _ _ _ => false

theorem loopsOkE_of_noLoops {M : Nat} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      noLoopsAtomE e = true → loopsOkE M e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intros; trivial
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha | op _ a iha =>
      intro h; exact iha h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb | letE a b iha ihb | cons a b iha ihb =>
      intro h; simp only [noLoopsAtomE, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      intro h; simp only [noLoopsAtomE, Bool.and_eq_true] at h
      exact ⟨ihc h.1.1, iha h.1.2, ihb h.2⟩
  | appendL _ _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      intro h; cases h

/-! ### AVL `loopsOkC` & `maxIterC` Lemmas -/

private theorem avlSearchB192C_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ _} {keyE : Expr pqAtomicOps Γ _}
    (h1 : loopsOkE M tblE) (h2 : loopsOkE M keyE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (avlSearchB192C (I := pqAuthPrimIface) (V := V) cap tblE keyE) := by
  unfold avlSearchB192C
  exact ⟨⟨h1, h2⟩, ⟨hm, loopsOkE_of_noLoops _ (by kernel_rfl),
    loopsOkE_of_noLoops _ (by kernel_rfl), loopsOkE_of_noLoops _ (by kernel_rfl),
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩

private theorem avlSearchPair32C_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ _} {keyE : Expr pqAtomicOps Γ _}
    (h1 : loopsOkE M tblE) (h2 : loopsOkE M keyE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (avlSearchPair32C (I := pqAuthPrimIface) (V := V) cap tblE keyE) := by
  unfold avlSearchPair32C
  exact ⟨⟨h1, h2⟩, ⟨hm, loopsOkE_of_noLoops _ (by kernel_rfl),
    loopsOkE_of_noLoops _ (by kernel_rfl), loopsOkE_of_noLoops _ (by kernel_rfl),
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩

private theorem avlInsertAtPathC_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)}
    {K V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ _} {pathE : Expr pqAtomicOps Γ _}
    {keyE : Expr pqAtomicOps Γ K} {valE : Expr pqAtomicOps Γ V}
    (h1 : loopsOkE M tblE) (h2 : loopsOkE M pathE) (h3 : loopsOkE M keyE) (h4 : loopsOkE M valE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (avlInsertAtPathC (I := pqAuthPrimIface) cap tblE pathE keyE valE) := by
  unfold avlInsertAtPathC
  exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, loopsOkE_of_noLoops _ (by kernel_rfl),
    ⟨hm, loopsOkE_of_noLoops _ (by kernel_rfl), loopsOkE_of_noLoops _ (by kernel_rfl),
     loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩

private theorem syncRoHeadB192C_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)}
    {roE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _}
    (h1 : loopsOkE M roE) (h2 : loopsOkE M tblE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (syncRoHeadB192C (I := pqAuthPrimIface) cap roE tblE) := by
  have h1m : 1 ≤ M := by unfold avlHeightCap bits at hm; omega
  unfold syncRoHeadB192C
  exact ⟨⟨h1, h2⟩, ⟨h1m, trivial, trivial⟩, trivial,
    loopsOkE_of_noLoops _ (by kernel_rfl),
    avlSearchB192C_loops trivial trivial hm,
    trivial,
    avlInsertAtPathC_loops trivial trivial trivial trivial hm,
    trivial⟩

private theorem syncRoHeadPair32C_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)}
    {rtE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _}
    (h1 : loopsOkE M rtE) (h2 : loopsOkE M tblE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (syncRoHeadPair32C (I := pqAuthPrimIface) cap rtE tblE) := by
  have h1m : 1 ≤ M := by unfold avlHeightCap bits at hm; omega
  unfold syncRoHeadPair32C
  exact ⟨⟨h1, h2⟩, ⟨h1m, trivial, trivial⟩, trivial,
    loopsOkE_of_noLoops _ (by kernel_rfl),
    avlSearchPair32C_loops trivial trivial hm,
    trivial,
    avlInsertAtPathC_loops trivial trivial trivial trivial hm,
    trivial⟩

private theorem syncRoBothC_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)}
    (roE : Expr pqAtomicOps Γ _) (rtE : Expr pqAtomicOps Γ _) (bothE : Expr pqAtomicOps Γ _)
    (h1 : loopsOkE M roE) (h2 : loopsOkE M rtE) (h3 : loopsOkE M bothE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (syncRoBothC (I := pqAuthPrimIface) cap roE rtE bothE) := by
  unfold syncRoBothC
  exact ⟨⟨h1, h2, h3⟩,
    syncRoHeadB192C_loops trivial trivial hm,
    syncRoHeadPair32C_loops trivial trivial hm,
    ⟨trivial, trivial⟩⟩

private theorem syncRoBothC_iter {hCap cap : Nat} {Γ : List (Ty pqAtomicSig)}
    (roE : Expr pqAtomicOps Γ _) (rtE : Expr pqAtomicOps Γ _) (bothE : Expr pqAtomicOps Γ _)
    (hi : avlHeightCap cap ≤ hCap) :
    omaxOk hCap (maxIterC (syncRoBothC (I := pqAuthPrimIface) cap roE rtE bothE)) := by
  simp only [maxIterC, syncRoBothC, syncRoHeadB192C, syncRoHeadPair32C, avlSearchB192C,
    avlSearchPair32C, avlInsertAtPathC]
  repeat (first | rw [omaxOk_omax] | refine ⟨?_, ?_⟩ | exact hi | exact trivial)

private theorem syncFixedShadowRespC_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)}
    (rsfE : Expr pqAtomicOps Γ _) (roBothE : Expr pqAtomicOps Γ _)
    (h1 : loopsOkE M rsfE) (h2 : loopsOkE M roBothE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (syncFixedShadowRespC (I := pqAuthPrimIface) cap rsfE roBothE) := by
  unfold syncFixedShadowRespC
  exact ⟨⟨h1, h2⟩,
    syncRoBothC_loops _ _ _
      (loopsOkE_of_noLoops _ (by kernel_rfl))
      (loopsOkE_of_noLoops _ (by kernel_rfl))
      trivial hm,
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩

private theorem syncFixedShadowRespC_iter {hCap cap : Nat} {Γ : List (Ty pqAtomicSig)}
    (rsfE : Expr pqAtomicOps Γ _) (roBothE : Expr pqAtomicOps Γ _)
    (hi : avlHeightCap cap ≤ hCap) :
    omaxOk hCap (maxIterC (syncFixedShadowRespC (I := pqAuthPrimIface) cap rsfE roBothE)) := by
  unfold syncFixedShadowRespC
  simp only [maxIterC]
  repeat (first | rw [omaxOk_omax] | refine ⟨?_, ?_⟩ | exact syncRoBothC_iter _ _ _ hi | exact trivial)

theorem roFixedShadowArmC_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ _) (secE : Expr pqAtomicOps Γ _)
    (h1 : loopsOkE M fsE) (h2 : loopsOkE M secE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (roFixedShadowArmC aiAuthPrim cap fsE secE) := by
  unfold roFixedShadowArmC roShadowStepC
  exact ⟨⟨h1, h2⟩, loopsOkE_of_noLoops _ (by kernel_rfl),
    loopsOkE_of_noLoops _ (by kernel_rfl),
    ⟨loopsOkE_of_noLoops _ (by kernel_rfl),
     avlSearchB192C_loops trivial trivial hm,
     trivial,
     ⟨loopsOkC_mapSamp .drKey96 trivial,
      avlInsertAtPathC_loops trivial trivial trivial trivial hm,
      loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
     loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩

theorem roFixedShadowArmC_iter {hCap cap : Nat} {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ _) (secE : Expr pqAtomicOps Γ _)
    (hi : avlHeightCap cap ≤ hCap) :
    omaxOk hCap (maxIterC (roFixedShadowArmC aiAuthPrim cap fsE secE)) := by
  unfold roFixedShadowArmC roShadowStepC
  simp only [maxIterC, avlSearchB192C, avlInsertAtPathC, mapSamp]
  repeat (first | rw [omaxOk_omax] | refine ⟨?_, ?_⟩ | exact hi | exact trivial)

theorem roRootFixedShadowArmC_loops {M cap : Nat} {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ _) (inpE : Expr pqAtomicOps Γ _)
    (h1 : loopsOkE M fsE) (h2 : loopsOkE M inpE)
    (hm : avlHeightCap cap ≤ M) :
    loopsOkC M (roRootFixedShadowArmC aiAuthPrim cap fsE inpE) := by
  unfold roRootFixedShadowArmC roRootShadowStepC
  exact ⟨⟨h1, h2⟩, loopsOkE_of_noLoops _ (by kernel_rfl),
    loopsOkE_of_noLoops _ (by kernel_rfl),
    ⟨loopsOkE_of_noLoops _ (by kernel_rfl),
     avlSearchPair32C_loops trivial trivial hm,
     trivial,
     ⟨⟨loopsOkC_mapSamp .bytes32 trivial, loopsOkC_mapSamp .bytes32 trivial, ⟨trivial, trivial⟩⟩,
      avlInsertAtPathC_loops trivial trivial trivial trivial hm,
      loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
     loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩

theorem roRootFixedShadowArmC_iter {hCap cap : Nat} {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ _) (inpE : Expr pqAtomicOps Γ _)
    (hi : avlHeightCap cap ≤ hCap) :
    omaxOk hCap (maxIterC (roRootFixedShadowArmC aiAuthPrim cap fsE inpE)) := by
  unfold roRootFixedShadowArmC roRootShadowStepC
  simp only [maxIterC, avlSearchPair32C, avlInsertAtPathC, mapSamp]
  repeat (first | rw [omaxOk_omax] | refine ⟨?_, ?_⟩ | exact hi | exact trivial)

/-! ### Legacy Body `loopsOkLegC` Lemmas -/

/-- Accumulate all loop-bound caps appearing in a legacy `Expr` onto `acc`. -/
private def legLoopCapsEAcc :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Expr pqxdhOps Γ t → List Nat → List Nat
  | _, _, .var _, acc | _, _, .unit, acc | _, _, .bool _, acc
  | _, _, .nat _, acc | _, _, .none, acc | _, _, .nil, acc => acc
  | _, _, .add a b, acc | _, _, .sub a b, acc | _, _, .lt a b, acc
  | _, _, .eqN a b, acc | _, _, .and a b, acc | _, _, .pair a b, acc
  | _, _, .take a b, acc | _, _, .tget a b, acc | _, _, .letE a b, acc
  | _, _, .cons a b, acc => legLoopCapsEAcc a (legLoopCapsEAcc b acc)
  | _, _, .mulK _ a, acc | _, _, .divK _ a, acc | _, _, .modK _ a, acc
  | _, _, .not a, acc | _, _, .fst a, acc | _, _, .snd a, acc
  | _, _, .inl a, acc | _, _, .inr a, acc | _, _, .some a, acc
  | _, _, .len a, acc | _, _, .tconst a, acc | _, _, .op _ a, acc => legLoopCapsEAcc a acc
  | _, _, .ite c a b, acc | _, _, .caseOpt c a b, acc
  | _, _, .caseSum c a b, acc | _, _, .tset c a b, acc =>
      legLoopCapsEAcc c (legLoopCapsEAcc a (legLoopCapsEAcc b acc))
  | _, _, .appendL K a b, acc | _, _, .findB K a b, acc
  | _, _, .anyB K a b, acc | _, _, .mapB K a b, acc =>
      K :: legLoopCapsEAcc a (legLoopCapsEAcc b acc)
  | _, _, .foldrB K l z f, acc =>
      K :: legLoopCapsEAcc l (legLoopCapsEAcc z (legLoopCapsEAcc f acc))

/-- Accumulate all loop and index-sample caps appearing in a legacy `Comp` onto `acc`. -/
private def legLoopCapsCAcc :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps pqPrimIface Γ t → List Nat → List Nat
  | _, _, .ret e, acc | _, _, .query _ e, acc => legLoopCapsEAcc e acc
  | _, _, .sample tag e, acc =>
      match tag with
      | .index K => K :: legLoopCapsEAcc e acc
      | _ => legLoopCapsEAcc e acc
  | _, _, .bind c k, acc => legLoopCapsCAcc c (legLoopCapsCAcc k acc)
  | _, _, .ite b c d, acc | _, _, .caseOpt b c d, acc | _, _, .caseSum b c d, acc =>
      legLoopCapsEAcc b (legLoopCapsCAcc c (legLoopCapsCAcc d acc))
  | _, _, .iter K e body, acc | _, _, .findM K e body, acc
  | _, _, .anyM K e body, acc | _, _, .mapM K e body, acc =>
      K :: legLoopCapsEAcc e (legLoopCapsCAcc body acc)
  | _, _, .consumeFirstM K l p mk, acc =>
      K :: legLoopCapsEAcc l (legLoopCapsCAcc p (legLoopCapsEAcc mk acc))
  | _, _, .foldM K l z f, acc =>
      K :: legLoopCapsEAcc l (legLoopCapsEAcc z (legLoopCapsCAcc f acc))

/-- Every cap in `ks` is bounded by `M`. -/
private def AllLeM (M : Nat) : List Nat → Prop
  | [] => True
  | k :: ks => k ≤ M ∧ AllLeM M ks

private theorem loopsOkLegE_and_acc {M : Nat} :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) (acc : List Nat),
      AllLeM M (legLoopCapsEAcc e acc) → loopsOkLegE M e ∧ AllLeM M acc := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      intro acc h; exact ⟨trivial, h⟩
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha | op _ a iha =>
      intro acc h; exact iha acc h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb | letE a b iha ihb | cons a b iha ihb =>
      intro acc h
      obtain ⟨ha, h1⟩ := iha _ h
      obtain ⟨hb, hacc⟩ := ihb acc h1
      exact ⟨⟨ha, hb⟩, hacc⟩
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      intro acc h
      obtain ⟨hc, h1⟩ := ihc _ h
      obtain ⟨ha, h2⟩ := iha _ h1
      obtain ⟨hb, hacc⟩ := ihb acc h2
      exact ⟨⟨hc, ha, hb⟩, hacc⟩
  | appendL _ a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      intro acc h
      obtain ⟨ha, h1⟩ := iha _ h.2
      obtain ⟨hb, hacc⟩ := ihb acc h1
      exact ⟨⟨h.1, ha, hb⟩, hacc⟩
  | foldrB _ l z f ihl ihz ihf =>
      intro acc h
      obtain ⟨hl, h1⟩ := ihl _ h.2
      obtain ⟨hz, h2⟩ := ihz _ h1
      obtain ⟨hf, hacc⟩ := ihf acc h2
      exact ⟨⟨h.1, hl, hz, hf⟩, hacc⟩

private theorem loopsOkLegC_and_acc {M : Nat} :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) (acc : List Nat),
      AllLeM M (legLoopCapsCAcc c acc) → loopsOkLegC M c ∧ AllLeM M acc := by
  intro Γ t c
  induction c with
  | ret e | query _ e =>
      intro acc h; exact loopsOkLegE_and_acc e acc h
  | sample tag e =>
      intro acc h
      cases tag with
      | index K =>
          obtain ⟨he, hacc⟩ := loopsOkLegE_and_acc e acc h.2
          exact ⟨⟨h.1, he⟩, hacc⟩
      | bool | bytes32 | random64 | drKey96 | msgKeys80 =>
          obtain ⟨he, hacc⟩ := loopsOkLegE_and_acc e acc h
          exact ⟨⟨trivial, he⟩, hacc⟩
  | bind c k ihc ihk =>
      intro acc h
      obtain ⟨hc, h1⟩ := ihc _ h
      obtain ⟨hk, hacc⟩ := ihk acc h1
      exact ⟨⟨hc, hk⟩, hacc⟩
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      intro acc h
      obtain ⟨hb, h1⟩ := loopsOkLegE_and_acc b _ h
      obtain ⟨hc, h2⟩ := ihc _ h1
      obtain ⟨hd, hacc⟩ := ihd acc h2
      exact ⟨⟨hb, hc, hd⟩, hacc⟩
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
      intro acc h
      obtain ⟨he, h1⟩ := loopsOkLegE_and_acc e _ h.2
      obtain ⟨hb, hacc⟩ := ih acc h1
      exact ⟨⟨h.1, he, hb⟩, hacc⟩
  | consumeFirstM _ l p mk ih =>
      intro acc h
      obtain ⟨hl, h1⟩ := loopsOkLegE_and_acc l _ h.2
      obtain ⟨hp, h2⟩ := ih _ h1
      obtain ⟨hmk, hacc⟩ := loopsOkLegE_and_acc mk acc h2
      exact ⟨⟨h.1, hl, hp, hmk⟩, hacc⟩
  | foldM _ l z f ih =>
      intro acc h
      obtain ⟨hl, h1⟩ := loopsOkLegE_and_acc l _ h.2
      obtain ⟨hz, h2⟩ := loopsOkLegE_and_acc z _ h1
      obtain ⟨hf, hacc⟩ := ih acc h2
      exact ⟨⟨h.1, hl, hz, hf⟩, hacc⟩

private theorem loopsOkLegC_of_caps {M : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) {caps : List Nat}
    (heq : legLoopCapsCAcc c [] = caps) (h : AllLeM M caps) :
    loopsOkLegC M c :=
  (loopsOkLegC_and_acc c [] (heq ▸ h)).1

theorem loopsOkLegC_initPrin {M : Nat} (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat)
    (hKon : F.K_on ≤ M) :
    loopsOkLegC M (initPrin1KeyFixedKB (Δ := Δ) F fhst u) :=
  loopsOkLegC_of_caps _ (caps := [F.K_on]) (by kernel_rfl) ⟨hKon, trivial⟩

theorem loopsOkLegC_corrupt {M : Nat} (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat)
    (hKon : F.K_on ≤ M) :
    loopsOkLegC M (corruptFixedKB (Δ := Δ) F fhst u) :=
  loopsOkLegC_of_caps _ (caps := [F.K_on, F.K_on]) (by kernel_rfl) ⟨hKon, hKon, trivial⟩

theorem loopsOkLegC_genSpk {M : Nat} (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ (.prod .nat .nat))
    (hKon : F.K_on ≤ M) :
    loopsOkLegC M (genSpkFixedKB (Δ := Δ) F fhst x) :=
  loopsOkLegC_of_caps _ (caps := [F.K_on, F.K_on]) (by kernel_rfl) ⟨hKon, hKon, trivial⟩

theorem loopsOkLegC_genOpk {M : Nat} (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    (hKon : F.K_on ≤ M) :
    loopsOkLegC M (genOpkFixedKB (Δ := Δ) F fhst x) :=
  loopsOkLegC_of_caps _ (caps := [F.K_on]) (by kernel_rfl) ⟨hKon, trivial⟩

private theorem loopsOkLegC_sendSlotKB {M K_on K_ro : Nat} (S : Setup) (opk allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    (hKon : K_on ≤ M) (hKro : K_ro ≤ M) (hDh : min K_on S.N_dh ≤ M) :
    loopsOkLegC M (cpaSendSlotKB (Δ := Δ) S K_on K_ro opk allowPause idx ns fhst x sh) := by
  cases opk <;> cases allowPause <;>
    exact loopsOkLegC_of_caps _
      (caps := [K_on, K_on, min K_on S.N_dh, min K_on S.N_dh, K_on, min K_on S.N_dh, K_on,
        min K_on S.N_dh, K_on, min K_on S.N_dh, K_on, K_on, min K_on S.N_dh, min K_on S.N_dh,
        K_ro, K_ro])
      (by kernel_rfl)
      ⟨hKon, hKon, hDh, hDh, hKon, hDh, hKon, hDh, hKon, hDh, hKon, hKon, hDh, hDh, hKro, hKro,
        trivial⟩

private theorem loopsOkLegC_recvKC {M K_on K_ro : Nat} (S : Setup) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    (hKon : K_on ≤ M) (hKro : K_ro ≤ M)
    (hDh : min K_on S.N_dh ≤ M) (hSess : min K_on S.N_sess_tot ≤ M) :
    loopsOkLegC M (cpaRecvKC (Δ := Δ) S K_on K_ro opk fhst x sh) := by
  cases opk
  · exact loopsOkLegC_of_caps _
      (caps := [K_on, min K_on S.N_dh, K_on, K_on, K_on, K_on,
        min K_on S.N_dh, min K_on S.N_sess_tot, K_ro, K_ro, K_on, min K_on S.N_dh])
      (by kernel_rfl)
      ⟨hKon, hDh, hKon, hKon, hKon, hKon, hDh, hSess, hKro, hKro, hKon, hDh, trivial⟩
  · exact loopsOkLegC_of_caps _
      (caps := [K_on, min K_on S.N_dh, K_on, K_on, K_on, K_on, K_on,
        min K_on S.N_dh, min K_on S.N_sess_tot, K_ro, K_ro, K_on, min K_on S.N_dh, K_on])
      (by kernel_rfl)
      ⟨hKon, hDh, hKon, hKon, hKon, hKon, hKon, hDh, hSess, hKro, hKro, hKon, hDh, hKon, trivial⟩

/-! ### Shadow-Wrapper Combinators for `loopsOkC` & `maxIterC` -/

private theorem shadowBindC_loops_iter {M hCap : Nat} {a σR sh t r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) (.prod r σR))
    (hpre : loopsOkC M pre) (hpost : loopsOkC M post)
    (hipre : omaxOk hCap (maxIterC pre)) (hipost : omaxOk hCap (maxIterC post)) :
    loopsOkC M (shadowBindC pre post) ∧ omaxOk hCap (maxIterC (shadowBindC pre post)) := by
  unfold shadowBindC
  refine ⟨⟨trivial, trivial, loopsOkC_rename _ pre hpre,
    ⟨trivial, loopsOkC_rename _ post hpost⟩,
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩, ?_⟩
  simp only [maxIterC, maxIterC_rename]
  repeat (first | rw [omaxOk_omax] | refine ⟨?_, ?_⟩ | exact hipre | exact hipost | exact trivial)

private theorem shadowBind2C_loops_iter {M hCap : Nat} {a σR sh t r₁ r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) r₁)
    (post2 : Comp pqAtomicOps pqAuthPrimIface (r₁ :: a :: σR :: Γ) (.prod r σR))
    (hpre : loopsOkC M pre) (hp1 : loopsOkC M post1) (hp2 : loopsOkC M post2)
    (hipre : omaxOk hCap (maxIterC pre)) (hip1 : omaxOk hCap (maxIterC post1))
    (hip2 : omaxOk hCap (maxIterC post2)) :
    loopsOkC M (shadowBind2C pre post1 post2) ∧
    omaxOk hCap (maxIterC (shadowBind2C pre post1 post2)) := by
  unfold shadowBind2C
  refine ⟨⟨trivial, trivial, loopsOkC_rename _ pre hpre,
    ⟨⟨trivial, loopsOkC_rename _ post1 hp1⟩, loopsOkC_rename _ post2 hp2⟩,
    loopsOkE_of_noLoops _ (by kernel_rfl)⟩, ?_⟩
  simp only [maxIterC, maxIterC_rename]
  repeat (first | rw [omaxOk_omax] | refine ⟨?_, ?_⟩ | exact hipre | exact hip1 | exact hip2 | exact trivial)

theorem shadowArmC_loops_iter {M hCap : Nat} {a σR sh r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} {m : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: Γ) (.prod r σR)}
    (hm : loopsOkC M m) (hi : omaxOk hCap (maxIterC m)) :
    loopsOkC M (shadowArmC (sh := sh) m) ∧ omaxOk hCap (maxIterC (shadowArmC (sh := sh) m)) := by
  unfold shadowArmC
  refine ⟨⟨trivial, loopsOkC_rename _ m hm, loopsOkE_of_noLoops _ (by kernel_rfl)⟩, ?_⟩
  simp only [maxIterC, maxIterC_rename]
  repeat rw [omaxOk_omax]
  exact ⟨trivial, hi, trivial⟩

theorem cpaBaseArmC_loops_iter {M hCap : Nat} (S : Setup) (F : AuthKindFuels)
    {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ _)
    (hStep : loopsOkLegC M (step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg]) .zero .zero))
    (hIter0 : maxIterC (liftAuthPrim1
      (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
      (.pair (.snd (.snd (.fst .v1))) .v0 :
        Expr pqAtomicOps [embedTy arg, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q] _)) = none)
    (_hmCap : avlHeightCap F.K_cap ≤ M) (_hiCap : avlHeightCap F.K_cap ≤ hCap) :
    loopsOkC M (shadowArmC (sh := shA) (cpaBaseArmC S step (Γ := [(authCodec S).Q]))) ∧
    omaxOk hCap (maxIterC (shadowArmC (sh := shA) (cpaBaseArmC S step (Γ := [(authCodec S).Q])))) := by
  apply shadowArmC_loops_iter
  · unfold cpaBaseArmC
    exact ⟨loopsOkC_liftAuthPrim1 _ _ ⟨trivial, trivial⟩ ⟨trivial, trivial, hStep⟩,
      loopsOkE_of_noLoops _ (by kernel_rfl)⟩
  · unfold cpaBaseArmC
    simp only [maxIterC, hIter0]
    repeat rw [omaxOk_omax]
    exact ⟨trivial, trivial⟩

/-! ### `runCheckPost`: Single-Step Evaluator Combining `checkPostB` + `evalCompLev_sound` -/

theorem runCheckPost {S : Setup} {b : QueryBudget} {w n k L1 L2 L3 L4 spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat}
    (hSide : AuCpaSide S b w n)
    (hk : k ≤ 2 * b.q_total + 4)
    (h123 : L1 + L2 + L3 ≤ L4)
    (hL4 : L4 ≤ authNIO n / 9)
    (hMode : (spqrSendCap = 932068 ∧ capG = auAuthPrimCapG authAnsCap) ∨
             (spqrSendCap = 33334 ∧ capG = auCpaTightCapG))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ε : CtxLev Γ) (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (target : TyLev t) (ρ : Env Γ)
    (hε : ε.okB = true)
    (hchk : checkPostB spqrSendCap tight ε c target = true)
    (hnat : natLitOkC c = true)
    (hloop : loopsOkC (cpaM b) c)
    (hiter : omaxOk 400 (maxIterC c))
    (hEnvLev : EnvLev L1 L2 L3 L4 (authNIO n / 9) ε ρ)
    (hEnvLN : EnvLN (cpaNStep b n k) ρ) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    compFitsW w sEnc A c ρ ∧
    compQFit A (AuthPTagArgLen (2000000 + 2 * L4)) c ρ ∧
    (tight = true → L4 ≤ 131072 → compQFit A AuCpaAeadDom c ρ) ∧
    (∀ v ∈ gsupp pqAuthPrimIface A (wireEval c ρ),
      ValLev L1 L2 L3 L4 (authNIO n / 9) t target v ∧ NatLN (cpaNStep b n (k + 1)) t v) := by
  dsimp only [checkPostB] at hchk
  rcases hev : evalCompLev spqrSendCap tight ε c with _ | shOut
  · rw [hev] at hchk; cases hchk
  rcases hgr : compGrow 400 c with _ | d
  · rw [hev, hgr] at hchk; cases hchk
  rw [hev, hgr] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hN0 : cpaNBase b n ≤ cpaNStep b n k := by unfold cpaNStep; omega
  have hd_fit : Fits w (cpaNStep b n k + d) :=
    fits_mono (by omega) (cpa_fits_nStep hSide hk)
  have hm := omaxOk_maxConstC_of_ok (M := cpaM b) (by unfold cpaM; omega) c hnat hloop
  have hs := evalCompLev_sound (L := authNIO n / 9) (M := cpaM b) (N := cpaNBase b n) (hCap := 400)
    hSide.1 hSide.2.1 h123 hL4 le_rfl
    (by unfold cpaNBase; omega)
    (by change 4294967296 ≤ 4300000000 + 32 * (authNIO n / 9) + 8 * b.q_total; omega)
    (by unfold cpaM cpaNBase; omega)
    (by unfold cpaNBase; omega)
    (cpa_fits_byteMax hSide)
    (cpa_fits_opMax hSide)
    hMode c ε shOut d (cpaNStep b n k) ρ hN0 hd_fit hε hev hgr hm hiter hEnvLev hEnvLN
  refine ⟨hs.1, hs.2.1, hs.2.2.1, fun v hv => ?_⟩
  have hv' := hs.2.2.2 v hv
  exact ⟨valLev_leNorm h123 t shOut target v hchk.1 hv'.1,
    natLN_mono (by unfold cpaNStep; omega) t v hv'.2⟩

end LoopAndLitChecks

/-! ## §3. `noVarAtC`, `no123B`, Opaque 12-Arm `dispatchAuthQ` Splitter, & `authQenc` / Pause Bounds -/

section DispatchAndQueryBounds

@[expose] def varIdx : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Var Γ t → Nat
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

@[expose] def noVarAtE (d : Nat) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Bool
  | _, _, .var v => decide (varIdx v ≠ d)
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .cons a b
  | _, _, .appendL _ a b => noVarAtE d a && noVarAtE d b
  | _, _, .letE a b => noVarAtE d a && noVarAtE (d + 1) b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => noVarAtE d a
  | _, _, .ite c a b | _, _, .tset c a b => noVarAtE d c && noVarAtE d a && noVarAtE d b
  | _, _, .caseOpt c a b => noVarAtE d c && noVarAtE d a && noVarAtE (d + 1) b
  | _, _, .caseSum c a b => noVarAtE d c && noVarAtE (d + 1) a && noVarAtE (d + 1) b
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      noVarAtE d l && noVarAtE (d + 1) p
  | _, _, .foldrB _ l z f =>
      noVarAtE d l && noVarAtE d z && noVarAtE (d + 2) f

@[expose] def noVarAtC (d : Nat) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noVarAtE d e
  | _, _, .bind c k => noVarAtC d c && noVarAtC (d + 1) k
  | _, _, .ite b c k => noVarAtE d b && noVarAtC d c && noVarAtC d k
  | _, _, .caseOpt b c k => noVarAtE d b && noVarAtC d c && noVarAtC (d + 1) k
  | _, _, .caseSum b c k => noVarAtE d b && noVarAtC (d + 1) c && noVarAtC (d + 1) k
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      noVarAtE d e && noVarAtC (d + 1) body
  | _, _, .consumeFirstM _ l p mk =>
      noVarAtE d l && noVarAtC (d + 1) p && noVarAtE (d + 1) mk
  | _, _, .foldM _ l z f =>
      noVarAtE d l && noVarAtE d z && noVarAtC (d + 2) f

private theorem env_agree_cons {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {d : Nat} {ρ1 ρ2 : Env Γ} (x : a.denote)
    (hρ : ∀ {u} (v : Var Γ u), varIdx v ≠ d → ρ1.get v = ρ2.get v) :
    ∀ {u} (v : Var (a :: Γ) u), varIdx v ≠ d + 1 →
      (Env.cons x ρ1).get v = (Env.cons x ρ2).get v
  | _, .zero, _ => rfl
  | _, .succ v, h => hρ v (fun heq => h (congrArg (· + 1) heq))

private theorem noVarAtE_congr {w : Nat} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (d : Nat) (ρ1 ρ2 : Env Γ),
      (∀ {u} (v : Var Γ u), varIdx v ≠ d → ρ1.get v = ρ2.get v) →
      noVarAtE d e = true →
      e.eval ρ1 = e.eval ρ2 ∧ (exprFitsW w sEnc e ρ1 ↔ exprFitsW w sEnc e ρ2) := by
  intro Γ t e
  induction e with
  | var v =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtE, decide_eq_true_eq] at hn
      exact ⟨hρ v hn, Iff.rfl⟩
  | unit | bool _ | nat _ | none | nil => intros; exact ⟨rfl, Iff.rfl⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb | cons a b iha ihb
  | appendL _ a b iha ihb =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtE, Bool.and_eq_true] at hn
      obtain ⟨ea, fa⟩ := iha d ρ1 ρ2 hρ hn.1
      obtain ⟨eb, fb⟩ := ihb d ρ1 ρ2 hρ hn.2
      dsimp only [Expr.eval, exprFitsW]
      rw [ea, eb, fa, fb]; exact ⟨rfl, Iff.rfl⟩
  | letE a b iha ihb =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtE, Bool.and_eq_true] at hn
      obtain ⟨ea, fa⟩ := iha d ρ1 ρ2 hρ hn.1
      dsimp only [Expr.eval, exprFitsW]
      rw [ea]
      obtain ⟨eb, fb⟩ := ihb (d + 1) (.cons (a.eval ρ2) ρ1) (.cons (a.eval ρ2) ρ2)
        (env_agree_cons _ hρ) hn.2
      rw [eb, fa, fb]; exact ⟨rfl, Iff.rfl⟩
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha | op _ a iha =>
      intro d ρ1 ρ2 hρ hn
      obtain ⟨ea, fa⟩ := iha d ρ1 ρ2 hρ hn
      dsimp only [Expr.eval, exprFitsW]
      rw [ea, fa]; exact ⟨rfl, Iff.rfl⟩
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtE, Bool.and_eq_true] at hn
      obtain ⟨ec, fc⟩ := ihc d ρ1 ρ2 hρ hn.1.1
      obtain ⟨ea, fa⟩ := iha d ρ1 ρ2 hρ hn.1.2
      obtain ⟨eb, fb⟩ := ihb d ρ1 ρ2 hρ hn.2
      dsimp only [Expr.eval, exprFitsW]
      rw [ec, ea, eb, fc, fa, fb]; exact ⟨rfl, Iff.rfl⟩
  | caseOpt c a b ihc iha ihb =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtE, Bool.and_eq_true] at hn
      obtain ⟨ec, fc⟩ := ihc d ρ1 ρ2 hρ hn.1.1
      dsimp only [Expr.eval, exprFitsW]
      rw [ec, fc]
      rcases hc : c.eval ρ2 with _ | x <;> dsimp only
      · obtain ⟨ea, fa⟩ := iha d ρ1 ρ2 hρ hn.1.2
        rw [ea, fa]; exact ⟨rfl, Iff.rfl⟩
      · obtain ⟨eb, fb⟩ := ihb (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.2
        rw [eb, fb]; exact ⟨rfl, Iff.rfl⟩
  | caseSum c a b ihc iha ihb =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtE, Bool.and_eq_true] at hn
      obtain ⟨ec, fc⟩ := ihc d ρ1 ρ2 hρ hn.1.1
      dsimp only [Expr.eval, exprFitsW]
      rw [ec, fc]
      rcases hc : c.eval ρ2 with x | y <;> dsimp only
      · obtain ⟨ea, fa⟩ := iha (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.1.2
        rw [ea, fa]; exact ⟨rfl, Iff.rfl⟩
      · obtain ⟨eb, fb⟩ := ihb (d + 1) (.cons y ρ1) (.cons y ρ2) (env_agree_cons y hρ) hn.2
        rw [eb, fb]; exact ⟨rfl, Iff.rfl⟩
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtE, Bool.and_eq_true] at hn
      obtain ⟨el, fl⟩ := ihl d ρ1 ρ2 hρ hn.1
      have hp_eq : (fun x => p.eval (.cons x ρ1)) = (fun x => p.eval (.cons x ρ2)) :=
        funext fun x => (ihp (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.2).1
      have hp_f : ∀ x, exprFitsW w sEnc p (.cons x ρ1) ↔ exprFitsW w sEnc p (.cons x ρ2) :=
        fun x => (ihp (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.2).2
      dsimp only [Expr.eval, exprFitsW]
      rw [el, hp_eq, fl]
      exact ⟨rfl, and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun x _ => hp_f x⟩
  | foldrB K l z f ihl ihz ihf =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtE, Bool.and_eq_true] at hn
      obtain ⟨el, fl⟩ := ihl d ρ1 ρ2 hρ hn.1.1
      obtain ⟨ez, fz⟩ := ihz d ρ1 ρ2 hρ hn.1.2
      have hf_eq : (fun x acc => f.eval (.cons x (.cons acc ρ1))) =
          (fun x acc => f.eval (.cons x (.cons acc ρ2))) :=
        funext fun x => funext fun acc =>
          (ihf (d + 2) (.cons x (.cons acc ρ1)) (.cons x (.cons acc ρ2))
            (env_agree_cons x (env_agree_cons acc hρ)) hn.2).1
      have hf_f : ∀ x acc, exprFitsW w sEnc f (.cons x (.cons acc ρ1)) ↔
          exprFitsW w sEnc f (.cons x (.cons acc ρ2)) :=
        fun x acc =>
          (ihf (d + 2) (.cons x (.cons acc ρ1)) (.cons x (.cons acc ρ2))
            (env_agree_cons x (env_agree_cons acc hρ)) hn.2).2
      dsimp only [Expr.eval, exprFitsW]
      rw [el, ez, hf_eq, fl, fz]
      exact ⟨rfl, and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun j => forall_congr' fun x =>
          imp_congr_right fun _ => hf_f x _⟩

theorem noVarAtC_congr {w : Nat} (A : AnsPred pqAuthPrimIface)
    (Qp : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (d : Nat) (ρ1 ρ2 : Env Γ),
      (∀ {u} (v : Var Γ u), varIdx v ≠ d → ρ1.get v = ρ2.get v) →
      noVarAtC d c = true →
      wireEval c ρ1 = wireEval c ρ2 ∧
      (compFitsW w sEnc A c ρ1 ↔ compFitsW w sEnc A c ρ2) ∧
      (compQFit A Qp c ρ1 ↔ compQFit A Qp c ρ2) := by
  intro Γ t c
  induction c with
  | ret e =>
      intro d ρ1 ρ2 hρ hn
      obtain ⟨ee, fe⟩ := noVarAtE_congr (w := w) e d ρ1 ρ2 hρ hn
      dsimp only [wireEval, compFitsW, compQFit]
      rw [ee, fe]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
  | sample _ e =>
      intro d ρ1 ρ2 hρ hn
      obtain ⟨_, fe⟩ := noVarAtE_congr (w := w) e d ρ1 ρ2 hρ hn
      dsimp only [wireEval, compFitsW, compQFit]
      rw [fe]; exact ⟨rfl, and_congr_left fun _ => Iff.rfl, Iff.rfl⟩
  | query _ e =>
      intro d ρ1 ρ2 hρ hn
      obtain ⟨ee, fe⟩ := noVarAtE_congr (w := w) e d ρ1 ρ2 hρ hn
      dsimp only [wireEval, compFitsW, compQFit]
      rw [ee, fe]; exact ⟨rfl, and_congr_left fun _ => Iff.rfl, Iff.rfl⟩
  | bind c k ihc ihk =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtC, Bool.and_eq_true] at hn
      obtain ⟨ec, fc, qc⟩ := ihc d ρ1 ρ2 hρ hn.1
      have hk_all : ∀ x,
          wireEval k (.cons x ρ1) = wireEval k (.cons x ρ2) ∧
          (compFitsW w sEnc A k (.cons x ρ1) ↔ compFitsW w sEnc A k (.cons x ρ2)) ∧
          (compQFit A Qp k (.cons x ρ1) ↔ compQFit A Qp k (.cons x ρ2)) :=
        fun x => ihk (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.2
      dsimp only [wireEval, compFitsW, compQFit]
      rw [ec, show (fun x => wireEval k (.cons x ρ1)) = (fun x => wireEval k (.cons x ρ2)) from
        funext fun x => (hk_all x).1, fc, qc]
      exact ⟨rfl,
        and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ => (hk_all x).2.1,
        and_congr_right fun _ => forall₂_congr fun x _ => (hk_all x).2.2⟩
  | ite b c k ihc ihk =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtC, Bool.and_eq_true] at hn
      obtain ⟨eb, fb⟩ := noVarAtE_congr (w := w) b d ρ1 ρ2 hρ hn.1.1
      dsimp only [wireEval, compFitsW, compQFit]
      rw [eb, fb]
      split
      · obtain ⟨ec, fc, qc⟩ := ihc d ρ1 ρ2 hρ hn.1.2
        rw [ec, fc, qc]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
      · obtain ⟨ek, fk, qk⟩ := ihk d ρ1 ρ2 hρ hn.2
        rw [ek, fk, qk]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
  | caseOpt b c k ihc ihk =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtC, Bool.and_eq_true] at hn
      obtain ⟨eb, fb⟩ := noVarAtE_congr (w := w) b d ρ1 ρ2 hρ hn.1.1
      dsimp only [wireEval, compFitsW, compQFit]
      rw [eb, fb]
      rcases hb : b.eval ρ2 with _ | x <;> dsimp only
      · obtain ⟨ec, fc, qc⟩ := ihc d ρ1 ρ2 hρ hn.1.2
        rw [ec, fc, qc]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
      · obtain ⟨ek, fk, qk⟩ := ihk (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.2
        rw [ek, fk, qk]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
  | caseSum b c k ihc ihk =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtC, Bool.and_eq_true] at hn
      obtain ⟨eb, fb⟩ := noVarAtE_congr (w := w) b d ρ1 ρ2 hρ hn.1.1
      dsimp only [wireEval, compFitsW, compQFit]
      rw [eb, fb]
      rcases hb : b.eval ρ2 with x | y <;> dsimp only
      · obtain ⟨ec, fc, qc⟩ := ihc (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.1.2
        rw [ec, fc, qc]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
      · obtain ⟨ek, fk, qk⟩ := ihk (d + 1) (.cons y ρ1) (.cons y ρ2) (env_agree_cons y hρ) hn.2
        rw [ek, fk, qk]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
  | iter K e body ih =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtC, Bool.and_eq_true] at hn
      obtain ⟨ee, fe⟩ := noVarAtE_congr (w := w) e d ρ1 ρ2 hρ hn.1
      have hb_all : ∀ a,
          wireEval body (.cons a ρ1) = wireEval body (.cons a ρ2) ∧
          (compFitsW w sEnc A body (.cons a ρ1) ↔ compFitsW w sEnc A body (.cons a ρ2)) ∧
          (compQFit A Qp body (.cons a ρ1) ↔ compQFit A Qp body (.cons a ρ2)) :=
        fun a => ih (d + 1) (.cons a ρ1) (.cons a ρ2) (env_agree_cons a hρ) hn.2
      dsimp only [wireEval, compFitsW, compQFit]
      rw [ee, show (fun a => wireEval body (.cons a ρ1)) = (fun a => wireEval body (.cons a ρ2)) from
        funext fun a => (hb_all a).1, fe]
      exact ⟨rfl,
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
          imp_congr_right fun _ => forall₂_congr fun a _ => and_congr_right fun _ => (hb_all a).2.1,
        forall_congr' fun j => imp_congr_right fun _ => forall₂_congr fun a _ => (hb_all a).2.2⟩
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtC, Bool.and_eq_true] at hn
      obtain ⟨el, fl⟩ := noVarAtE_congr (w := w) l d ρ1 ρ2 hρ hn.1
      have hp_all : ∀ x,
          wireEval p (.cons x ρ1) = wireEval p (.cons x ρ2) ∧
          (compFitsW w sEnc A p (.cons x ρ1) ↔ compFitsW w sEnc A p (.cons x ρ2)) ∧
          (compQFit A Qp p (.cons x ρ1) ↔ compQFit A Qp p (.cons x ρ2)) :=
        fun x => ih (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.2
      dsimp only [wireEval, compFitsW, compQFit]
      rw [el, show (fun x => wireEval p (.cons x ρ1)) = (fun x => wireEval p (.cons x ρ2)) from
        funext fun x => (hp_all x).1, fl]
      exact ⟨rfl,
        and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => (hp_all x).2.1,
        forall₂_congr fun x _ => (hp_all x).2.2⟩
  | consumeFirstM K l p mk ih =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtC, Bool.and_eq_true] at hn
      obtain ⟨el, fl⟩ := noVarAtE_congr (w := w) l d ρ1 ρ2 hρ hn.1.1
      have hp_all : ∀ x,
          wireEval p (.cons x ρ1) = wireEval p (.cons x ρ2) ∧
          (compFitsW w sEnc A p (.cons x ρ1) ↔ compFitsW w sEnc A p (.cons x ρ2)) ∧
          (compQFit A Qp p (.cons x ρ1) ↔ compQFit A Qp p (.cons x ρ2)) :=
        fun x => ih (d + 1) (.cons x ρ1) (.cons x ρ2) (env_agree_cons x hρ) hn.1.2
      have hmk_all : ∀ x,
          mk.eval (.cons x ρ1) = mk.eval (.cons x ρ2) ∧
          (exprFitsW w sEnc mk (.cons x ρ1) ↔ exprFitsW w sEnc mk (.cons x ρ2)) :=
        fun x => noVarAtE_congr (w := w) mk (d + 1) (.cons x ρ1) (.cons x ρ2)
          (env_agree_cons x hρ) hn.2
      dsimp only [wireEval, compFitsW, compQFit]
      rw [el,
        show (fun x => wireEval p (.cons x ρ1)) = (fun x => wireEval p (.cons x ρ2)) from
          funext fun x => (hp_all x).1,
        show (fun x => mk.eval (.cons x ρ1)) = (fun x => mk.eval (.cons x ρ2)) from
          funext fun x => (hmk_all x).1,
        fl]
      exact ⟨rfl,
        and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
          and_congr (hp_all x).2.1 (hmk_all x).2,
        forall₂_congr fun x _ => (hp_all x).2.2⟩
  | foldM K l z f ih =>
      intro d ρ1 ρ2 hρ hn
      simp only [noVarAtC, Bool.and_eq_true] at hn
      obtain ⟨el, fl⟩ := noVarAtE_congr (w := w) l d ρ1 ρ2 hρ hn.1.1
      obtain ⟨ez, fz⟩ := noVarAtE_congr (w := w) z d ρ1 ρ2 hρ hn.1.2
      have hf_all : ∀ x acc,
          wireEval f (.cons x (.cons acc ρ1)) = wireEval f (.cons x (.cons acc ρ2)) ∧
          (compFitsW w sEnc A f (.cons x (.cons acc ρ1)) ↔
            compFitsW w sEnc A f (.cons x (.cons acc ρ2))) ∧
          (compQFit A Qp f (.cons x (.cons acc ρ1)) ↔
            compQFit A Qp f (.cons x (.cons acc ρ2))) :=
        fun x acc => ih (d + 2) (.cons x (.cons acc ρ1)) (.cons x (.cons acc ρ2))
          (env_agree_cons x (env_agree_cons acc hρ)) hn.2
      dsimp only [wireEval, compFitsW, compQFit]
      rw [el, ez,
        show (fun x acc => wireEval f (.cons x (.cons acc ρ1))) =
            (fun x acc => wireEval f (.cons x (.cons acc ρ2))) from
          funext fun x => funext fun acc => (hf_all x acc).1,
        fl, fz]
      exact ⟨rfl,
        and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun j => imp_congr_right fun _ => forall_congr' fun x =>
            imp_congr_right fun _ => forall₂_congr fun acc _ =>
              and_congr_right fun _ => (hf_all x acc).2.1,
        forall_congr' fun j => imp_congr_right fun _ => forall_congr' fun x =>
          imp_congr_right fun _ => forall₂_congr fun acc _ => (hf_all x acc).2.2⟩

/-- `no123B t sh`: every `BLen` leaf in `sh` has `k1 = k2 = k3 = 0`. -/
@[expose] def no123B : (t : Ty pqAtomicSig) → TyLev t → Bool
  | .base b, sh =>
      match b, sh with
      | .pbytes _, sh' | .bytes _, sh' => decide (sh'.k1 = 0 ∧ sh'.k2 = 0 ∧ sh'.k3 = 0)
      | _, _ => true
  | .unit, _ | .bool, _ | .nat, _ => true
  | .opt t, sh | .list t, sh | .tbl t, sh => no123B t sh
  | .prod a b, sh | .sum a b, sh => no123B a sh.1 && no123B b sh.2

theorem valLev_of_no123B {L1 L2 L3 L1' L2' L3' L4 L5 : Nat} :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) (v : t.denote),
      no123B t sh = true →
      ValLev L1 L2 L3 L4 L5 t sh v → ValLev L1' L2' L3' L4 L5 t sh v
  | .base b, sh, v, hn, hv => by
      cases b <;> first
        | (simp only [no123B, decide_eq_true_eq] at hn
           simp only [ValLev, BLen.eval, hn.1, hn.2.1, hn.2.2, Nat.zero_mul] at hv ⊢
           exact hv)
        | exact hv
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ => trivial
  | .opt _, _, none, _, _ => trivial
  | .opt t, sh, some a, hn, hv => valLev_of_no123B t sh a hn hv
  | .list t, sh, l, hn, hv => fun x hx => valLev_of_no123B t sh x hn (hv x hx)
  | .tbl t, sh, m, hn, hv => fun i => valLev_of_no123B t sh (m i) hn (hv i)
  | .prod a b, sh, v, hn, hv => by
      simp only [no123B, Bool.and_eq_true] at hn
      exact ⟨valLev_of_no123B a sh.1 v.1 hn.1 hv.1, valLev_of_no123B b sh.2 v.2 hn.2 hv.2⟩
  | .sum a _, sh, .inl x, hn, hv => by
      simp only [no123B, Bool.and_eq_true] at hn
      exact valLev_of_no123B a sh.1 x hn.1 hv
  | .sum _ b, sh, .inr y, hn, hv => by
      simp only [no123B, Bool.and_eq_true] at hn
      exact valLev_of_no123B b sh.2 y hn.2 hv

theorem auCpaStShp_932068_no123 : no123B _ (auCpaStShp 932068) = true := by kernel_rfl
theorem auCpaStShp_33334_no123 : no123B _ (auCpaStShp 33334) = true := by kernel_rfl
theorem auCpaPreOutShp_932068_no123 : no123B _ (auCpaPreOutShp 932068) = true := by kernel_rfl
theorem auCpaPreOutShp_33334_no123 : no123B _ (auCpaPreOutShp 33334) = true := by kernel_rfl
theorem auCpaPostOutShp_932068_no123 : no123B _ (auCpaPostOutShp 932068) = true := by kernel_rfl
theorem auCpaPostOutShp_33334_no123 : no123B _ (auCpaPostOutShp 33334) = true := by kernel_rfl

/-- Dummy zero `authQueryAtomicTy` value used to discharge unused `.v2` in `cpaArmCtx`. -/
@[expose] def zeroAuthQV : authQueryAtomicTy.denote := .inl 0

private theorem env3_agree_at2 {a b c : Ty pqAtomicSig} (x : a.denote) (y : b.denote)
    (z1 z2 : c.denote) :
    ∀ {u : Ty pqAtomicSig} (v : Var [a, b, c] u), varIdx v ≠ 2 →
      (Env.cons x (.cons y (.cons z1 .nil))).get v =
        (Env.cons x (.cons y (.cons z2 .nil))).get v := by
  intro u v hv
  cases v with
  | zero => rfl
  | succ v1 =>
    cases v1 with
    | zero => rfl
    | succ v2 =>
      cases v2 with
      | zero => exact absurd rfl hv
      | succ v3 => nomatch v3

theorem cpaArm_congr_zeroQ {w : Nat} (A : AnsPred pqAuthPrimIface)
    (Qp : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {a out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface
      [a, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), authQueryAtomicTy] out)
    (hn : noVarAtC 2 c = true)
    (xv : a.denote)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (qv : authQueryAtomicTy.denote) :
    wireEval c (.cons xv (.cons s (.cons qv .nil))) =
      wireEval c (.cons xv (.cons s (.cons zeroAuthQV .nil))) ∧
    (compFitsW w sEnc A c (.cons xv (.cons s (.cons qv .nil))) ↔
      compFitsW w sEnc A c (.cons xv (.cons s (.cons zeroAuthQV .nil)))) ∧
    (compQFit A Qp c (.cons xv (.cons s (.cons qv .nil))) ↔
      compQFit A Qp c (.cons xv (.cons s (.cons zeroAuthQV .nil)))) :=
  noVarAtC_congr A Qp c 2
    (.cons xv (.cons s (.cons qv .nil)))
    (.cons xv (.cons s (.cons zeroAuthQV .nil)))
    (fun v hv => env3_agree_at2 xv s qv zeroAuthQV v hv) hn

@[expose] def CompQuad (w : Nat) (A : AnsPred pqAuthPrimIface)
    (Q1 Q2 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (P : out.denote → Prop)
    (c : Comp pqAtomicOps pqAuthPrimIface Γ out) (ρ : Env Γ) : Prop :=
  compFitsW w sEnc A c ρ ∧
  compQFit A Q1 c ρ ∧
  compQFit A Q2 c ρ ∧
  ∀ v ∈ gsupp pqAuthPrimIface A (wireEval c ρ), P v

private theorem compQuad_caseSum_inl {w : Nat} {A : AnsPred pqAuthPrimIface}
    {Q1 Q2 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {ta tb out : Ty pqAtomicSig} {P : out.denote → Prop}
    {v : Var Γ (.sum ta tb)} {l : Comp pqAtomicOps pqAuthPrimIface (ta :: Γ) out}
    {r : Comp pqAtomicOps pqAuthPrimIface (tb :: Γ) out}
    {ρ : Env Γ} {x : ta.denote} (hv : ρ.get v = .inl x) :
    CompQuad w A Q1 Q2 P (.caseSum (.var v) l r) ρ ↔ CompQuad w A Q1 Q2 P l (.cons x ρ) := by
  dsimp only [CompQuad, compFitsW, compQFit, wireEval, Expr.eval, exprFitsW]
  rw [hv]; dsimp only
  exact ⟨fun ⟨⟨_, h1⟩, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨trivial, h1⟩, h2, h3, h4⟩⟩

private theorem compQuad_caseSum_inr {w : Nat} {A : AnsPred pqAuthPrimIface}
    {Q1 Q2 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {ta tb out : Ty pqAtomicSig} {P : out.denote → Prop}
    {v : Var Γ (.sum ta tb)} {l : Comp pqAtomicOps pqAuthPrimIface (ta :: Γ) out}
    {r : Comp pqAtomicOps pqAuthPrimIface (tb :: Γ) out}
    {ρ : Env Γ} {y : tb.denote} (hv : ρ.get v = .inr y) :
    CompQuad w A Q1 Q2 P (.caseSum (.var v) l r) ρ ↔ CompQuad w A Q1 Q2 P r (.cons y ρ) := by
  dsimp only [CompQuad, compFitsW, compQFit, wireEval, Expr.eval, exprFitsW]
  rw [hv]; dsimp only
  exact ⟨fun ⟨⟨_, h1⟩, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨trivial, h1⟩, h2, h3, h4⟩⟩

private theorem compQuad_compRename {w : Nat} {A : AnsPred pqAuthPrimIface}
    {Q1 Q2 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    {Γ Δ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} {P : out.denote → Prop}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ out)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hξ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    CompQuad w A Q1 Q2 P (compRename ξ c) ρ' ↔ CompQuad w A Q1 Q2 P c ρ := by
  dsimp only [CompQuad]
  rw [compFitsW_rename w sEnc A c ξ ρ ρ' hξ,
      AuthCoreKReach.compQFit_rename A Q1 c ξ ρ ρ' hξ,
      AuthCoreKReach.compQFit_rename A Q2 c ξ ρ ρ' hξ,
      wireEval_rename c ξ ρ ρ' hξ]

/-- Generic opaque 12-arm `↔` equivalence for `dispatchAuthQ (.var v0)` on `CompQuad`. -/
theorem dispatchAuthQ_iff {w : Nat} {S : Setup}
    (A : AnsPred pqAuthPrimIface)
    (Q1 Q2 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (v0 : Var Γ authQueryAtomicTy) (ρ : Env Γ) (q : AuthQuery S)
    (hv0 : ρ.get v0 = (authCodec S).qenc q)
    (a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) out)
    (P : out.denote → Prop) :
    CompQuad w A Q1 Q2 P (dispatchAuthQ (.var v0) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ ↔
    (match q with
     | .initPrin u => CompQuad w A Q1 Q2 P a1 (.cons u.val ρ)
     | .corruptIK u => CompQuad w A Q1 Q2 P a2 (.cons u.val ρ)
     | .genSPK u j => CompQuad w A Q1 Q2 P a3 (.cons (u.val, j.val) ρ)
     | .genOPK u j o => CompQuad w A Q1 Q2 P a4 (.cons (u.val, (j.val, o.val)) ρ)
     | .sendOPK u i bu m0 m1 =>
         CompQuad w A Q1 Q2 P a5 (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) ρ)
     | .sendNoOPK u i bu m0 m1 =>
         CompQuad w A Q1 Q2 P a6 (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) ρ)
     | .recvOPK u j o msg =>
         CompQuad w A Q1 Q2 P a7 (.cons (u.val, (j.val, (o.val, preKeyMsgV msg))) ρ)
     | .recvNoOPK u j l msg =>
         CompQuad w A Q1 Q2 P a8 (.cons (u.val, (j.val, (l.val, preKeyMsgV msg))) ρ)
     | .roQuery sec => CompQuad w A Q1 Q2 P a9 (.cons sec ρ)
     | .roRootQuery rk dh => CompQuad w A Q1 Q2 P a10 (.cons (rk, dh) ρ)
     | .revealDhSecrets => CompQuad w A Q1 Q2 P a11 (.cons () ρ)
     | .registerKey sk => CompQuad w A Q1 Q2 P a12 (.cons sk ρ)) := by
  unfold dispatchAuthQ
  cases q with
  | initPrin _ => exact compQuad_caseSum_inl hv0
  | _ =>
      refine (compQuad_caseSum_inr hv0).trans ?_
      repeat (refine (compQuad_caseSum_inr rfl).trans ?_)
      try (refine (compQuad_caseSum_inl rfl).trans ?_)
      exact compQuad_compRename _ _ _ _ (fun v => by cases v <;> rfl)

/-- Lift post-arm guarantees through `Comp.bind arm (.ret (.inl .v0))` (`cpaWrapInl`). -/
theorem wrapInl_arm_sound {w L1 L2 L3 L4 L5 Nout spqrSendCap : Nat}
    (hw64 : 64 ≤ w) (h123 : L1 + L2 + L3 ≤ L4) (h4 : L4 ≤ L5)
    (hByteFit : Fits w (9 * (3000000 + 32 * L5) + 1))
    (hFitN : Fits w Nout)
    (hStOk : tyAllowedB (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA) = true ∧
      tyLevOkB _ (auCpaStShp spqrSendCap) = true)
    (A : AnsPred pqAuthPrimIface)
    (Q1 Q2 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqAuthPrimIface Γ
      (.prod authRespAtomicTy (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (ρ : Env Γ)
    (harm : compFitsW w sEnc A arm ρ ∧
      compQFit A Q1 arm ρ ∧
      compQFit A Q2 arm ρ ∧
      ∀ v ∈ gsupp pqAuthPrimIface A (wireEval arm ρ),
        ValLev L1 L2 L3 L4 L5 _ (auCpaPostOutShp spqrSendCap) v ∧
        NatLN Nout (.prod authRespAtomicTy (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) v) :
    let wrapped : Comp pqAtomicOps pqAuthPrimIface Γ
        (.sum (.prod authRespAtomicTy (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
          (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
            (.prod (embedTy cpaPayloadTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))) :=
      Comp.bind arm (.ret (.inl .v0))
    compFitsW w sEnc A wrapped ρ ∧
    compQFit A Q1 wrapped ρ ∧
    compQFit A Q2 wrapped ρ ∧
    ∀ u ∈ gsupp pqAuthPrimIface A (wireEval wrapped ρ),
      ValLev L1 L2 L3 L4 L5 _ (auCpaPreOutShp spqrSendCap) u ∧
      NatLN Nout
        (.sum (.prod authRespAtomicTy (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
          (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
            (.prod (embedTy cpaPayloadTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))) u := by
  have hPostOk : tyAllowedB (.prod authRespAtomicTy (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) = true ∧
      tyLevOkB _ (auCpaPostOutShp spqrSendCap) = true := by
    have hResp : tyAllowedB authRespAtomicTy = true ∧ tyLevOkB authRespAtomicTy auCpaRespShp = true :=
      ⟨by kernel_rfl, by kernel_rfl⟩
    exact ⟨by rw [tyAllowedB, hResp.1, hStOk.1]; rfl,
      by rw [tyLevOkB, auCpaPostOutShp, hResp.2, hStOk.2]; rfl⟩
  refine ⟨⟨harm.1, fun v hv => ?_⟩,
    ⟨harm.2.1, fun _ _ => trivial⟩,
    ⟨harm.2.2.1, fun _ _ => trivial⟩,
    fun u hu => ?_⟩
  · have hv' := harm.2.2.2 v hv
    exact ⟨valFitsW_of_lev_ln hw64 h123 h4 le_rfl hByteFit hFitN _ _ v hPostOk.1 hPostOk.2 hv'.1 hv'.2,
      trivial⟩
  · obtain ⟨v, hv, hu'⟩ := mem_gsupp_bind hu
    cases mem_gsupp_pure hu'
    exact harm.2.2.2 v hv

private theorem send_arg_lev_ln {n N : Nat} {uVal iVal : Nat}
    (hu : uVal ≤ N) (hi : iVal ≤ N)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (tagBits : List Bool)
    (henc : (tagBits ++ BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n) :
    ValLev 0 0 0 (n / 9) (authNIO n / 9) authSendQAtomicTy (tyLevConst gInB authSendQAtomicTy)
      (uVal, (iVal, (bundleV bu, (m0, m1)))) ∧
    NatLN N authSendQAtomicTy (uVal, (iVal, (bundleV bu, (m0, m1)))) ∧
    9 * (bu.ikB.length + bu.spkB.length +
      Option.elim bu.opkB? 0 (fun o => o.2.length) + min m0.length m1.length) ≤ n := by
  have hbu : BitCodec.encode bu =
      BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
        BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
        BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig := rfl
  rw [hbu] at henc
  simp only [List.length_append, bytes_encode_length] at henc
  have hopk : 9 * Option.elim bu.opkB? 0 (fun o => o.2.length) ≤ (BitCodec.encode bu.opkB?).length := by
    rcases bu.opkB? with _ | ⟨oid, opk⟩
    · simp
    · change 9 * opk.length ≤ (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length
      simp only [List.length_cons, List.length_append, bytes_encode_length]; omega
  have hopk_ln : NatLN N (.opt (.prod (.base .pu32) (PB 32))) bu.opkB? := by
    rcases bu.opkB? with _ | ⟨_, _⟩
    · trivial
    · exact ⟨trivial, trivial⟩
  have hopk_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) (.opt (.prod (.base .pu32) (PB 32)))
      ((), gInB) bu.opkB? := by
    rcases hob : bu.opkB? with _ | ⟨oid, opk⟩
    · trivial
    · have h9 : 9 * opk.length ≤ (BitCodec.encode bu.opkB?).length := by
        rw [hob]
        change 9 * opk.length ≤ (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length
        simp only [List.length_cons, List.length_append, bytes_encode_length]; omega
      dsimp only [ValLev, gInB, BLen.eval]
      exact ⟨trivial, by omega⟩
  refine ⟨?_, ⟨hu, hi, ⟨trivial, trivial, trivial, trivial,
    hopk_ln, trivial, trivial, trivial⟩,
    trivial, trivial⟩, by omega⟩
  dsimp only [bundleV, ValLev, tyLevConst, baseLevConst, gInB, BLen.eval]
  exact ⟨trivial, trivial, ⟨by omega, trivial, by omega, by omega, hopk_lev, trivial, by omega, by omega⟩,
    by omega, by omega⟩

private theorem recv_arg_lev_ln {n N : Nat} {uVal jVal oVal : Nat}
    (hu : uVal ≤ N) (hj : jVal ≤ N) (ho : oVal ≤ N)
    (msg : PreKeyMsg) (tagBits : List Bool)
    (henc : (tagBits ++ BitCodec.encode msg).length ≤ n) :
    msg.hdr.ikAPk.length + msg.ephAPk.length + msg.pqRatchetMsg.length ≤ n / 9 ∧
    ValLev msg.hdr.ikAPk.length msg.ephAPk.length msg.pqRatchetMsg.length (n / 9) (authNIO n / 9)
      authRecvQAtomicTy auCpaRecvQShp (uVal, (jVal, (oVal, preKeyMsgV msg))) ∧
    NatLN N authRecvQAtomicTy (uVal, (jVal, (oVal, preKeyMsgV msg))) := by
  have hpkm : BitCodec.encode msg =
      BitCodec.encode msg.hdr ++ BitCodec.encode msg.ephAPk ++
        BitCodec.encode msg.pqRatchetMsg ++ BitCodec.encode msg.aeadCt := rfl
  have hhdr : BitCodec.encode msg.hdr =
      BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
        BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
        BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt := rfl
  rw [hpkm, hhdr] at henc
  simp only [List.length_append, bytes_encode_length] at henc
  have hop_ln : NatLN N (.opt (.base .pu32)) msg.hdr.opkId? := by
    rcases msg.hdr.opkId? with _ | _ <;> trivial
  have hop_lev : ValLev msg.hdr.ikAPk.length msg.ephAPk.length msg.pqRatchetMsg.length
      (n / 9) (authNIO n / 9) (.opt (.base .pu32)) () msg.hdr.opkId? := by
    rcases msg.hdr.opkId? with _ | _ <;> trivial
  refine ⟨by omega, ?_, ?_⟩
  · dsimp only [preKeyMsgV, _root_.ReductionDsl.hdrV, ValLev, auCpaRecvQShp, gInB, BLen.eval]
    exact ⟨trivial, trivial, trivial,
      ⟨by omega, by omega, trivial, hop_lev, trivial, by omega⟩,
      by omega, by omega, by omega⟩
  · dsimp only [preKeyMsgV, _root_.ReductionDsl.hdrV, NatLN]
    exact ⟨hu, hj, ho,
      ⟨trivial, trivial, trivial, hop_ln, trivial, trivial⟩,
      trivial, trivial, trivial⟩

/-- Unwrapped query argument bounds for all 12 `AuthQuery S` constructors from `encQ.length ≤ n`
and `SetupFits32 S`. -/
theorem authQuery_arg_lev_ln {S : Setup} {n N : Nat} (hS : SetupFits32 S)
    (h32N : 2 ^ 32 ≤ N) (q : AuthQuery S) (hn : ((authGame S).encQ q).length ≤ n) :
    let L4 := n / 9
    (∀ u : Fin S.N_id, q = .initPrin u → u.val ≤ N) ∧
    (∀ u : Fin S.N_id, q = .corruptIK u → u.val ≤ N) ∧
    (∀ (u : Fin S.N_id) (j : Fin S.N_recv), q = .genSPK u j → u.val ≤ N ∧ j.val ≤ N) ∧
    (∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk), q = .genOPK u j o →
      u.val ≤ N ∧ j.val ≤ N ∧ o.val ≤ N) ∧
    (∀ (u : Fin S.N_id) (i : Fin S.N_send_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes),
      q = .sendOPK u i bu m0 m1 →
      ValLev 0 0 0 L4 (authNIO n / 9) authSendQAtomicTy (tyLevConst gInB authSendQAtomicTy)
        (u.val, (i.val, (bundleV bu, (m0, m1)))) ∧
      NatLN N authSendQAtomicTy (u.val, (i.val, (bundleV bu, (m0, m1)))) ∧
      9 * (bu.ikB.length + bu.spkB.length +
        Option.elim bu.opkB? 0 (fun o => o.2.length) + min m0.length m1.length) ≤ n) ∧
    (∀ (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes),
      q = .sendNoOPK u i bu m0 m1 →
      ValLev 0 0 0 L4 (authNIO n / 9) authSendQAtomicTy (tyLevConst gInB authSendQAtomicTy)
        (u.val, (i.val, (bundleV bu, (m0, m1)))) ∧
      NatLN N authSendQAtomicTy (u.val, (i.val, (bundleV bu, (m0, m1)))) ∧
      9 * (bu.ikB.length + bu.spkB.length +
        Option.elim bu.opkB? 0 (fun o => o.2.length) + min m0.length m1.length) ≤ n) ∧
    (∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg),
      q = .recvOPK u j o msg →
      msg.hdr.ikAPk.length + msg.ephAPk.length + msg.pqRatchetMsg.length ≤ L4 ∧
      ValLev msg.hdr.ikAPk.length msg.ephAPk.length msg.pqRatchetMsg.length L4 (authNIO n / 9)
        authRecvQAtomicTy auCpaRecvQShp (u.val, (j.val, (o.val, preKeyMsgV msg))) ∧
      NatLN N authRecvQAtomicTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) ∧
    (∀ (u : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg),
      q = .recvNoOPK u j l msg →
      msg.hdr.ikAPk.length + msg.ephAPk.length + msg.pqRatchetMsg.length ≤ L4 ∧
      ValLev msg.hdr.ikAPk.length msg.ephAPk.length msg.pqRatchetMsg.length L4 (authNIO n / 9)
        authRecvQAtomicTy auCpaRecvQShp (u.val, (j.val, (l.val, preKeyMsgV msg))) ∧
      NatLN N authRecvQAtomicTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) ∧
    (∀ sec : Bytes, q = .roQuery sec → sec.length ≤ L4) ∧
    (∀ rk dh : Bytes, q = .roRootQuery rk dh → rk.length ≤ L4 ∧ dh.length ≤ L4) ∧
    (∀ sk : Bytes, q = .registerKey sk → sk.length ≤ L4) := by
  intro L4
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSo, hSno⟩ := hS
  have hblobs := PqCanonAuthCpaDynX.authQ_all_blobs_le q hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u _; exact le_trans (Nat.le_of_lt u.isLt) (le_trans hId h32N)
  · intro u _; exact le_trans (Nat.le_of_lt u.isLt) (le_trans hId h32N)
  · intro u j _; exact ⟨le_trans (Nat.le_of_lt u.isLt) (le_trans hId h32N),
      le_trans (Nat.le_of_lt j.isLt) (le_trans hRecv h32N)⟩
  · intro u j o _; exact ⟨le_trans (Nat.le_of_lt u.isLt) (le_trans hId h32N),
      le_trans (Nat.le_of_lt j.isLt) (le_trans hRecv h32N),
      le_trans (Nat.le_of_lt o.isLt) (le_trans hOpk h32N)⟩
  · intro u i bu m0 m1 hq; subst hq
    exact send_arg_lev_ln (le_trans (Nat.le_of_lt u.isLt) (le_trans hId h32N))
      (le_trans (Nat.le_of_lt i.isLt) (le_trans hSo h32N)) bu m0 m1
      (BitCodec.encode (4 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i) hn
  · intro u i bu m0 m1 hq; subst hq
    exact send_arg_lev_ln (le_trans (Nat.le_of_lt u.isLt) (le_trans hId h32N))
      (le_trans (Nat.le_of_lt i.isLt) (le_trans hSno h32N)) bu m0 m1
      (BitCodec.encode (5 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i) hn
  · intro u j o msg hq; subst hq
    exact recv_arg_lev_ln (le_trans (Nat.le_of_lt u.isLt) (le_trans hId h32N))
      (le_trans (Nat.le_of_lt j.isLt) (le_trans hRecv h32N))
      (le_trans (Nat.le_of_lt o.isLt) (le_trans hOpk h32N)) msg
      (BitCodec.encode (6 : Nat) ++ BitCodec.encode u ++ BitCodec.encode j ++ BitCodec.encode o) hn
  · intro u j l msg hq; subst hq
    exact recv_arg_lev_ln (le_trans (Nat.le_of_lt u.isLt) (le_trans hId h32N))
      (le_trans (Nat.le_of_lt j.isLt) (le_trans hRecv h32N))
      (le_trans (Nat.le_of_lt l.isLt) (le_trans hNoOpk h32N)) msg
      (BitCodec.encode (7 : Nat) ++ BitCodec.encode u ++ BitCodec.encode j ++ BitCodec.encode l) hn
  · intro sec hq; exact hblobs.2.2.2.2.1 sec hq
  · intro rk dh hq
    have hsum := hblobs.2.2.2.2.2 rk dh hq
    exact ⟨by omega, by omega⟩
  · intro sk hq; subst hq
    have henc : (BitCodec.encode (11 : Nat) ++ BitCodec.encode sk).length ≤ n := hn
    rw [List.length_append, bytes_encode_length] at henc
    dsimp only [L4]; omega

/-! ### Pause-Payload Exact Projection (`pv.2.2.2.1 = bundleV bu ∧ pv.2.2.2.2.1 = (m0, m1)`) -/

section PausePayload

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre (AllPaths allPaths_bind
  allPaths_bind_any allPaths_bind_ret allPaths_caseOpt_both allPaths_caseSum_inl
  allPaths_caseSum_inr allPaths_ite_both allPaths_liftAuthPrim1 allPaths_mono allPaths_ret
  allPaths_sound)

private theorem allPaths_letV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop}
    (h : AllPaths (k .zero) (.cons (e.eval ρ) ρ) P) :
    AllPaths (letV e k) ρ P := h

private theorem allPaths_bindV_any {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop}
    (h : ∀ x, AllPaths (k .zero) (.cons x ρ) P) :
    AllPaths (bindV c k) ρ P :=
  allPaths_bind_any h

private theorem allPaths_caseOptV_both {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ (.opt a))
    (n : Comp pqxdhOps pqPrimIface Γ b)
    (s : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop}
    (hn : AllPaths n ρ P) (hs : ∀ x, AllPaths (s .zero) (.cons x ρ) P) :
    AllPaths (caseOptV e n s) ρ P :=
  allPaths_caseOpt_both hn hs

private theorem allPaths_allowPause_apply {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (allowPause : Bool) (b : Expr pqxdhOps Γ .bool) (p q : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env Γ) {P : t.denote → Prop}
    (hp : allowPause = true → AllPaths p ρ P) (hq : AllPaths q ρ P) :
    AllPaths ((if allowPause then Comp.ite b p else id) q) ρ P := by
  cases allowPause with
  | false => exact hq
  | true => exact allPaths_ite_both (hp rfl) hq

private theorem cpaSendSlotKB_inr_payload (S : Setup) (K_on K_ro : Nat) (opk allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    [hx1 : Ext Γ₁ Δ] [hx2 : Ext Γ₂ Δ] [hx3 : Ext Γ₃ Δ] [hx4 : Ext Γ₄ Δ] [hx5 : Ext Γ₅ Δ]
    (ρ : Env Δ) :
    let xv := ρ.get (hx4.wk x)
    AllPaths (cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x sh) ρ
      (fun rs => ∀ p, rs.1 = .inr p →
        p.2.1.2.2.2.1 = xv.2.2.1 ∧ p.2.1.2.2.2.2.1 = xv.2.2.2) := by
  intro xv
  unfold cpaSendSlotKB Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.cpaSendSlotKB
  refine allPaths_letV _ _ _ ?_
  refine allPaths_ite_both (allPaths_ret (fun _ h => by cases h)) ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_ite_both (allPaths_ret (fun _ h => by cases h)) ?_
  refine allPaths_ite_both (allPaths_ret (fun _ h => by cases h)) ?_
  refine allPaths_caseOptV_both _ _ _ _ (allPaths_ret (fun _ h => by cases h)) (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_ite_both (allPaths_ret (fun _ h => by cases h)) ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_ite_both (allPaths_ret (fun _ h => by cases h)) ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_ite_both (allPaths_ret (fun _ h => by cases h)) ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_caseOptV_both _ _ _ _ (allPaths_ret (fun _ h => by cases h)) (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bindV_any _ _ _ (fun _ => ?_)
  refine allPaths_caseOptV_both _ _ _ _ (allPaths_ret (fun _ h => by cases h)) (fun _ => ?_)
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_ite_both ?_ ?_
  · refine allPaths_letV _ _ _ ?_
    refine allPaths_allowPause_apply allowPause _ _ _ _
      (fun _ => allPaths_ret (fun _ h => by cases h; exact ⟨rfl, rfl⟩)) ?_
    refine allPaths_bindV_any _ _ _ (fun _ => ?_)
    refine allPaths_bindV_any _ _ _ (fun _ => ?_)
    refine allPaths_bindV_any _ _ _ (fun _ => ?_)
    exact allPaths_ret (fun _ h => by cases h)
  · refine allPaths_bindV_any _ _ _ (fun _ => ?_)
    refine allPaths_bindV_any _ _ _ (fun _ => ?_)
    refine allPaths_bindV_any _ _ _ (fun _ => ?_)
    exact allPaths_ret (fun _ h => by cases h)

theorem cpaArmSendPre_inr_payload (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (u i : Nat) (bu : _root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty) |>.denote) (m0 m1 : Bytes)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (qv : authQueryAtomicTy.denote) :
    AllPaths (cpaArmSendPre S F opk)
      (.cons (u, (i, (bu, (m0, m1)))) (.cons s (.cons qv .nil)))
      (Sum.elim (fun _ => True) (fun p => p.2.1.2.2.2.1 = bu ∧ p.2.1.2.2.2.2.1 = (m0, m1))) := by
  unfold cpaArmSendPre
  refine allPaths_bind_ret (allPaths_bind_ret (allPaths_bind ?_))
  refine allPaths_liftAuthPrim1 _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bind ?_
  refine allPaths_mono _ _ ?_
    (cpaSendSlotKB_inr_payload S F.K_on F.K_ro opk true _ _ _ _ _ _)
  intro rs hrs
  refine allPaths_letV _ _ _ ?_
  cases h : rs.1 with
  | inl d =>
    refine allPaths_caseSum_inl h (allPaths_ret ?_)
    refine allPaths_caseSum_inl (by rfl) ?_
    exact allPaths_bind_any (fun _ => allPaths_ret trivial)
  | inr p =>
    refine allPaths_caseSum_inr h (allPaths_ret ?_)
    refine allPaths_caseSum_inr (by rfl) (allPaths_ret ?_)
    obtain ⟨h1, h2⟩ := hrs p h
    have h1' : p.2.1.2.2.2.1 = projVal _ bu := h1
    have h2' : p.2.1.2.2.2.2.1 = (m0, m1) := h2
    change (embedVal cpaPayloadTy p.2.1).2.2.2.1 = bu ∧
      (embedVal cpaPayloadTy p.2.1).2.2.2.2.1 = (m0, m1)
    change embedVal _ p.2.1.2.2.2.1 = bu ∧
      (p.2.1.2.2.2.2.1.1, p.2.1.2.2.2.2.1.2) = (m0, m1)
    rw [h1', h2']
    exact ⟨embedVal_projVal preKeyBundleTy bu, rfl⟩

end PausePayload

end DispatchAndQueryBounds

/-! ## §4. `CpaStInv`, `CpaPauseInv`, Tight Variants, All 6 `canonAuCpa_fits*`, `AuCpaShortDom`, & Extractors -/

section PhaseFitsAndInvariants

abbrev cpaFullStTy : Ty pqAtomicSig := .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA
abbrev cpaPostOutTy : Ty pqAtomicSig := .prod authRespAtomicTy cpaFullStTy
abbrev cpaPreOutTy : Ty pqAtomicSig :=
  .sum cpaPostOutTy
    (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
      (.prod (embedTy cpaPayloadTy) cpaFullStTy))
abbrev cpaChOutTy : Ty pqAtomicSig :=
  .prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen))

/-- Optional OPK public-key byte length in `cpaPayloadTy`. -/
@[expose] def optOpkLen {α : Type} : Option (α × Bytes) → Nat
  | none => 0
  | some o => o.2.length

/-- Reachable state invariant on `canonAuCpaR2.σ` at step `k` (parametric in `n : Nat`, zero
`n ≤ ramWireMax`!). -/
structure CpaStInv (S : Setup) (b : QueryBudget) (n k : Nat)
    (s : cpaFullStTy.denote) : Prop where
  lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) s
  ln  : NatLN (cpaNStep b n k) cpaFullStTy s
  ro  : CpaRoBothInv (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) s

/-- Reachable pause invariant on `(pv, s)` after Stage-1 pause at step `k`. -/
structure CpaPauseInv (S : Setup) (b : QueryBudget) (n k : Nat)
    (pv : (embedTy cpaPayloadTy).denote)
    (s : cpaFullStTy.denote) : Prop where
  st      : CpaStInv S b n k s
  pv_lev  : ValLev 0 0 0 (n / 9) (authNIO n / 9) (embedTy cpaPayloadTy) (auCpaPayShp 932068) pv
  pv_ln   : NatLN (cpaNStep b n k) (embedTy cpaPayloadTy) pv
  pv_ro   : CpaPayloadRoOk (cpaLKey n) pv
  pv_sum  : 9 * (pv.2.2.2.1.1.length + pv.2.2.2.1.2.2.1.length +
              optOpkLen pv.2.2.2.1.2.2.2.2.1 +
              min pv.2.2.2.2.1.1.length pv.2.2.2.2.1.2.length) ≤ n

/-- Tight (`spqrSendCap = 33334`, `auCpaTightCapG`) state invariant for `#9` and `SC7p`. -/
structure CpaTightStInv (S : Setup) (b : QueryBudget) (n k : Nat)
    (s : cpaFullStTy.denote) : Prop where
  lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 33334) s
  ln  : NatLN (cpaNStep b n k) cpaFullStTy s
  ro  : CpaRoBothInv (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) s

/-- Tight (`spqrSendCap = 33334`, `auCpaTightCapG`) pause invariant for `#9` and `SC7p`. -/
structure CpaTightPauseInv (S : Setup) (b : QueryBudget) (n k : Nat)
    (pv : (embedTy cpaPayloadTy).denote)
    (s : cpaFullStTy.denote) : Prop where
  st      : CpaTightStInv S b n k s
  pv_lev  : ValLev 0 0 0 (n / 9) (authNIO n / 9) (embedTy cpaPayloadTy) (auCpaPayShp 33334) pv
  pv_ln   : NatLN (cpaNStep b n k) (embedTy cpaPayloadTy) pv
  pv_ro   : CpaPayloadRoOk (cpaLKey n) pv
  pv_sum  : 9 * (pv.2.2.2.1.1.length + pv.2.2.2.1.2.2.1.length +
              optOpkLen pv.2.2.2.1.2.2.2.2.1 +
              min pv.2.2.2.2.1.1.length pv.2.2.2.2.1.2.length) ≤ n

private theorem cpaLKey_bounds (n : Nat) :
    32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
      auAuthPrimCapG authAnsCap (.inl .kemEncaps) / 9 ≤ cpaLKey n ∧
    32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
      auAuthPrimCapG authAnsCap (.inl .kemDecaps) / 9 ≤ cpaLKey n ∧
    (32 ≤ cpaLKey n ∧ auAuthPrimCapG authAnsCap (.inl .x25519) / 9 ≤ cpaLKey n) := by
  have hx : auAuthPrimCapG authAnsCap (.inl .x25519) = 131072 := rfl
  have he : auAuthPrimCapG authAnsCap (.inl .kemEncaps) = 262144 := rfl
  have hd : auAuthPrimCapG authAnsCap (.inl .kemDecaps) = 131072 := rfl
  unfold cpaLKey
  rw [hx, he, hd]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cpaTightLKey_bounds (n : Nat) :
    32 + 4 * (auCpaTightCapG (.inl .x25519) / 9) +
      auCpaTightCapG (.inl .kemEncaps) / 9 ≤ cpaLKey n ∧
    32 + 4 * (auCpaTightCapG (.inl .x25519) / 9) +
      auCpaTightCapG (.inl .kemDecaps) / 9 ≤ cpaLKey n ∧
    (32 ≤ cpaLKey n ∧ auCpaTightCapG (.inl .x25519) / 9 ≤ cpaLKey n) :=
  cpaLKey_bounds n

private theorem cpaQueryShort_mono {B1 B2 L1 L2 : Nat} {S : Setup} {q : AuthQuery S}
    (hB : B1 ≤ B2) (hL : L1 ≤ L2) (hq : CpaQueryShort B1 B1 B1 L1 q) :
    CpaQueryShort B2 B2 B2 L2 q := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      exact ⟨le_trans hq.1 hB, le_trans hq.2 hB⟩
  | roQuery _ => exact le_trans hq hL
  | roRootQuery _ _ => exact ⟨le_trans hq.1 hL, le_trans hq.2 hL⟩
  | _ => trivial

/-! ### Per-Arm `runCheckPost` Specializations (Shared Between `(932068, false)` and `(33334, true)`) -/

abbrev CpaMode (spqrSendCap : Nat) (tight : Bool) (capG : AuthPTag → Nat) : Prop :=
  (spqrSendCap = 932068 ∧ tight = false ∧ capG = auAuthPrimCapG authAnsCap) ∨
  (spqrSendCap = 33334 ∧ tight = true ∧ capG = auCpaTightCapG)

private theorem cpaMode_to_raw {spqrSendCap : Nat} {tight : Bool} {capG : AuthPTag → Nat}
    (hMode : CpaMode spqrSendCap tight capG) :
    (spqrSendCap = 932068 ∧ capG = auAuthPrimCapG authAnsCap) ∨
    (spqrSendCap = 33334 ∧ capG = auCpaTightCapG) := by
  rcases hMode with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h1, h3⟩

private theorem mode_okB {spqrSendCap : Nat} {tight : Bool} {capG : AuthPTag → Nat}
    (hMode : CpaMode spqrSendCap tight capG) :
    (tyAllowedB cpaFullStTy = true ∧
     tyLevOkB cpaFullStTy (auCpaStShp spqrSendCap) = true) ∧
    (tyAllowedB (embedTy cpaPayloadTy) = true ∧
     tyLevOkB (embedTy cpaPayloadTy) (auCpaPayShp spqrSendCap) = true) ∧
    no123B cpaFullStTy (auCpaStShp spqrSendCap) = true ∧
    no123B cpaPreOutTy (auCpaPreOutShp spqrSendCap) = true ∧
    no123B cpaPostOutTy (auCpaPostOutShp spqrSendCap) = true := by
  rcases hMode with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  · exact ⟨auCpaStShp_932068_ok, auCpaPayShp_932068_ok,
      auCpaStShp_932068_no123, auCpaPreOutShp_932068_no123, auCpaPostOutShp_932068_no123⟩
  · exact ⟨auCpaStShp_33334_ok, auCpaPayShp_33334_ok,
      auCpaStShp_33334_no123, auCpaPreOutShp_33334_no123, auCpaPostOutShp_33334_no123⟩

private theorem arm_ctx_okB {a : Ty pqAtomicSig} {spqrSendCap : Nat} {sa : TyLev a}
    (ha1 : tyAllowedB a = true) (ha2 : tyLevOkB a sa = true)
    (hs1 : tyAllowedB cpaFullStTy = true)
    (hs2 : tyLevOkB cpaFullStTy (auCpaStShp spqrSendCap) = true) :
    (cpaArmCtx spqrSendCap sa).okB = true := by
  have hq1 : tyAllowedB authQueryAtomicTy = true := by kernel_rfl
  have hq2 : tyLevOkB authQueryAtomicTy (tyLevZero authQueryAtomicTy) = true := tyLevZero_okB _
  show (tyAllowedB a && tyLevOkB a sa &&
    (tyAllowedB cpaFullStTy && tyLevOkB cpaFullStTy (auCpaStShp spqrSendCap) &&
      (tyAllowedB authQueryAtomicTy && tyLevOkB authQueryAtomicTy (tyLevZero authQueryAtomicTy) &&
        true))) = true
  rw [ha1, ha2, hs1, hs2, hq1, hq2]
  rfl

private theorem zeroAuthQV_lev_ln (L1 L2 L3 L4 L5 N : Nat) :
    ValLev L1 L2 L3 L4 L5 authQueryAtomicTy (tyLevZero authQueryAtomicTy) zeroAuthQV ∧
    NatLN N authQueryAtomicTy zeroAuthQV :=
  ⟨trivial, Nat.zero_le N⟩

private theorem compQFit_of_queriesIn {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {P : I.Tag → Prop} (hPQ : ∀ g x, P g → Q g x) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t), QueriesIn P c → ∀ ρ : Env Γ, compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, hp, ρ => hPQ g (e.eval ρ) hp
  | _, _, .bind c k, hp, ρ =>
      ⟨compQFit_of_queriesIn A Q hPQ c hp.1 ρ,
       fun x _ => compQFit_of_queriesIn A Q hPQ k hp.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, hp, ρ => by
      dsimp only [compQFit]
      split_ifs <;> [exact compQFit_of_queriesIn A Q hPQ c hp.1 ρ;
        exact compQFit_of_queriesIn A Q hPQ d hp.2 ρ]
  | _, _, .caseOpt e n s, hp, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ <;> [exact compQFit_of_queriesIn A Q hPQ n hp.1 ρ;
        exact compQFit_of_queriesIn A Q hPQ s hp.2 _]
  | _, _, .caseSum e l r, hp, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ <;> [exact compQFit_of_queriesIn A Q hPQ l hp.1 _;
        exact compQFit_of_queriesIn A Q hPQ r hp.2 _]
  | _, _, .iter _ _ body, hp, ρ =>
      fun _ _ a _ => compQFit_of_queriesIn A Q hPQ body hp (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ | _, _, .anyM _ _ p, hp, ρ
  | _, _, .mapM _ _ p, hp, ρ | _, _, .consumeFirstM _ _ p _, hp, ρ =>
      fun x _ => compQFit_of_queriesIn A Q hPQ p hp (.cons x ρ)
  | _, _, .foldM _ _ _ g, hp, ρ =>
      fun _ _ x _ acc _ => compQFit_of_queriesIn A Q hPQ g hp (.cons x (.cons acc ρ))

private theorem compQFit_of_true {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hQ : ∀ g x, Q g x) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) : compQFit A Q c ρ :=
  compQFit_of_queriesIn A Q (P := fun _ => True) (fun g x _ => hQ g x) c
    (by clear ρ; induction c with
      | ret _ | sample _ _ | query _ _ => trivial
      | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          exact ⟨ih1, ih2⟩
      | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
      | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih) ρ

private theorem cpaQ2_to {tight : Bool} {n : Nat} {A : AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ)
    (h : tight = true → n / 9 ≤ 131072 → compQFit A AuCpaAeadDom c ρ) :
    compQFit A (fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x) c ρ := by
  by_cases hcond : tight = true ∧ n / 9 ≤ 131072
  · exact AuthCoreKReach.compQFit_mono A
      (fun _ _ hd _ _ => hd) c ρ (h hcond.1 hcond.2)
  · exact compQFit_of_true A _
      (fun _ _ ht h17 => absurd ⟨ht, h17⟩ hcond) c ρ

private theorem check_sendPost_mode (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {spqrSendCap : Nat} {tight : Bool} {capG : AuthPTag → Nat}
    (hMode : CpaMode spqrSendCap tight capG) :
    checkPostB spqrSendCap tight (cpaArmCtx spqrSendCap (tyLevConst gInB authSendQAtomicTy))
      (cpaArmSendPost S F opk) (auCpaPostOutShp spqrSendCap) = true := by
  cases opk <;> rcases hMode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact check_armSendPost_false_932068 S F
  · exact check_armSendPost_false_33334 S F
  · exact check_armSendPost_true_932068 S F
  · exact check_armSendPost_true_33334 S F

private theorem check_recv_mode (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {spqrSendCap : Nat} {tight : Bool} {capG : AuthPTag → Nat}
    (hMode : CpaMode spqrSendCap tight capG) :
    checkPostB spqrSendCap tight (cpaArmCtx spqrSendCap auCpaRecvQShp)
      (cpaRecvArmC S F opk) (auCpaPostOutShp spqrSendCap) = true := by
  cases opk <;> rcases hMode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact check_armRecv_false_932068 S F
  · exact check_armRecv_false_33334 S F
  · exact check_armRecv_true_932068 S F
  · exact check_armRecv_true_33334 S F

private theorem check_sendPre_mode (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {spqrSendCap : Nat} {tight : Bool} {capG : AuthPTag → Nat}
    (hMode : CpaMode spqrSendCap tight capG) :
    checkPostB spqrSendCap tight (cpaArmCtx spqrSendCap (tyLevConst gInB authSendQAtomicTy))
      (cpaArmSendPre S F opk) (auCpaPreOutShp spqrSendCap) = true := by
  cases opk <;> rcases hMode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact check_armSendPre_false_932068 S F
  · exact check_armSendPre_false_33334 S F
  · exact check_armSendPre_true_932068 S F
  · exact check_armSendPre_true_33334 S F

private theorem check_init_mode (S : Setup) (b : QueryBudget)
    {spqrSendCap : Nat} {tight : Bool} {capG : AuthPTag → Nat}
    (hMode : CpaMode spqrSendCap tight capG) :
    checkPostB spqrSendCap tight (.cons () .nil)
      (shadowInitC (sh := shA) (cpaKindInitC S b) .nil) ((), auCpaStShp spqrSendCap) = true := by
  rcases hMode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact check_init_932068 S b
  · exact check_init_33334 S b

private theorem check_chDone_mode
    {spqrSendCap : Nat} {tight : Bool} {capG : AuthPTag → Nat}
    (hMode : CpaMode spqrSendCap tight capG) :
    checkPostB spqrSendCap tight (.cons (auCpaStShp spqrSendCap) (.cons () .nil))
      (shadowFstC (sh := shA) cpaKindChDoneC) (auCpaChOutShp spqrSendCap) = true := by
  rcases hMode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact check_chDone_932068
  · exact check_chDone_33334

private theorem check_resume_mode (S : Setup)
    {spqrSendCap : Nat} {tight : Bool} {capG : AuthPTag → Nat}
    (hMode : CpaMode spqrSendCap tight capG) :
    checkPostB spqrSendCap tight
      (.cons (auCpaStShp spqrSendCap) (.cons (auCpaPayShp spqrSendCap) (.cons gYB .nil)))
      (cpaKindResumeC S) (auCpaPostOutShp spqrSendCap) = true := by
  rcases hMode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact check_resume_932068 S
  · exact check_resume_33334 S

/-- Generic arm runner: everything opaque (`c` is a variable), so no arm term is unfolded here. -/
private theorem cpaArm_raw_gen {S : Setup} {b : QueryBudget} {w n k L1 L2 L3 spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat} {a out : Ty pqAtomicSig} {sa : TyLev a}
    {target : TyLev out}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (h123 : L1 + L2 + L3 ≤ n / 9)
    (hMode : CpaMode spqrSendCap tight capG)
    (c : Comp pqAtomicOps pqAuthPrimIface
      [a, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q] out)
    (ha1 : tyAllowedB a = true) (ha2 : tyLevOkB a sa = true)
    (hn : noVarAtC 2 c = true)
    (hchk : checkPostB spqrSendCap tight (cpaArmCtx spqrSendCap sa) c target = true)
    (hnat : natLitOkC c = true)
    (hli : loopsOkC (cpaM b) c ∧ omaxOk 400 (maxIterC c))
    (xv : a.denote) (s : cpaFullStTy.denote) (qv : (authCodec S).Q.denote)
    (hx_lev : ValLev L1 L2 L3 (n / 9) (authNIO n / 9) a sa xv)
    (hx_ln : NatLN (cpaNStep b n k) a xv)
    (hs_lev : ValLev L1 L2 L3 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s) :
    CompQuad w (nativeAnsAG pqAuthPrimAnsBridge capG) (AuthPTagArgLen (2000000 + 2 * (n / 9)))
      (fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x)
      (fun v => ValLev L1 L2 L3 (n / 9) (authNIO n / 9) out target v ∧
        NatLN (cpaNStep b n (k + 1)) out v)
      c (.cons xv (.cons s (.cons qv .nil))) := by
  have hOk := mode_okB hMode
  have hL4 : n / 9 ≤ authNIO n / 9 :=
    Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  have hZ := zeroAuthQV_lev_ln L1 L2 L3 (n / 9) (authNIO n / 9) (cpaNStep b n k)
  have hc := cpaArm_congr_zeroQ (w := w) (nativeAnsAG pqAuthPrimAnsBridge capG)
    (fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x) c hn xv s qv
  have hc1 := cpaArm_congr_zeroQ (w := w) (nativeAnsAG pqAuthPrimAnsBridge capG)
    (AuthPTagArgLen (2000000 + 2 * (n / 9))) c hn xv s qv
  have hr := runCheckPost hSide hk h123 hL4 (cpaMode_to_raw hMode)
    (cpaArmCtx spqrSendCap sa) c target
    (.cons xv (.cons s (.cons zeroAuthQV .nil)))
    (arm_ctx_okB ha1 ha2 hOk.1.1 hOk.1.2)
    hchk hnat hli.1 hli.2 ⟨hx_lev, hs_lev, hZ.1, trivial⟩ ⟨hx_ln, hs_ln, hZ.2, trivial⟩
  exact ⟨hc.2.1.mpr hr.1, hc1.2.2.mpr hr.2.1, hc.2.2.mpr (cpaQ2_to _ _ hr.2.2.1),
    fun v hv => hr.2.2.2 v (hc.1 ▸ hv)⟩

theorem cpaSendPost_li (S : Setup) (F : AuthKindFuels) (opk : Bool) {M : Nat}
    (hKon : F.K_on ≤ M) (hKro : F.K_ro ≤ M) (hDh : min F.K_on S.N_dh ≤ M)
    (hAvlM : avlHeightCap F.K_cap ≤ M) (hAvl : avlHeightCap F.K_cap ≤ 400) :
    loopsOkC M (cpaArmSendPost S F opk) ∧ omaxOk 400 (maxIterC (cpaArmSendPost S F opk)) := by
  cases opk <;>
  · unfold cpaArmSendPost
    refine shadowBindC_loops_iter _ _
      (loopsOkC_liftAuthPrim1 _ _ (loopsOkE_of_noLoops _ (by kernel_rfl))
        ⟨trivial, trivial, trivial, trivial, trivial, trivial,
         loopsOkLegC_sendSlotKB S _ false _ _ _ _ _ hKon hKro hDh,
         trivial, loopsOkLegE_of_noLoops _ (by kernel_rfl),
         loopsOkLegC_of_noLoops _ (by kernel_rfl),
         loopsOkLegC_of_noLoops _ (by kernel_rfl)⟩)
      ⟨syncRoBothC_loops _ _ _
        (loopsOkE_of_noLoops _ (by kernel_rfl))
        (loopsOkE_of_noLoops _ (by kernel_rfl))
        (loopsOkE_of_noLoops _ (by kernel_rfl)) hAvlM,
       loopsOkE_of_noLoops _ (by kernel_rfl)⟩
      (by rw [maxIterC_liftAuthPrim1_none _ _ (by kernel_rfl)]; trivial)
      (by rw [maxIterC, omaxOk_omax]; exact ⟨syncRoBothC_iter _ _ _ hAvl, trivial⟩)

private theorem cpaSendPost_raw {S : Setup} {b : QueryBudget} {w n k spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat} (opk : Bool)
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (hMode : CpaMode spqrSendCap tight capG)
    (xv : authSendQAtomicTy.denote) (s : cpaFullStTy.denote) (qv : authQueryAtomicTy.denote)
    (hx_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) authSendQAtomicTy
      (tyLevConst gInB authSendQAtomicTy) xv)
    (hx_ln : NatLN (cpaNStep b n k) authSendQAtomicTy xv)
    (hs_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    let F := AuthKindFuels.ofBudget S b
    CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9)))
      (fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x)
      (fun v => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp spqrSendCap) v ∧
        NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v)
      (cpaArmSendPost S F opk) (.cons xv (.cons s (.cons qv .nil))) := by
  intro A F
  have hF := cpa_fuels_le_cpaM S b hSide
  have hAvl := cpa_avlHeightCap_le_400 hSide
  have hchk := check_sendPost_mode S F opk hMode
  have hli := cpaSendPost_li S F opk hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.2.2.2 hAvl
  have hn : noVarAtC 2 (cpaArmSendPost S F opk) = true := by cases opk <;> kernel_rfl
  have hnat : natLitOkC (cpaArmSendPost S F opk) = true := by cases opk <;> kernel_rfl
  generalize cpaArmSendPost S F opk = c at hli hchk hn hnat ⊢
  exact cpaArm_raw_gen hSide hk (Nat.zero_le _) hMode c (by kernel_rfl) (by kernel_rfl) hn hchk
    hnat hli xv s qv hx_lev hx_ln hs_lev hs_ln

theorem cpaRecv_li (S : Setup) (F : AuthKindFuels) (opk : Bool) {M : Nat}
    (hKon : F.K_on ≤ M) (hKro : F.K_ro ≤ M) (hDh : min F.K_on S.N_dh ≤ M)
    (hSess : min F.K_on S.N_sess_tot ≤ M)
    (hAvlM : avlHeightCap F.K_cap ≤ M) (hAvl : avlHeightCap F.K_cap ≤ 400) :
    loopsOkC M (cpaRecvArmC S F opk (Γ := [authQueryAtomicTy])) ∧
      omaxOk 400 (maxIterC (cpaRecvArmC S F opk (Γ := [authQueryAtomicTy]))) := by
  cases opk <;>
  · unfold cpaRecvArmC
    refine shadowBind2C_loops_iter _ _ _
      (loopsOkC_liftAuthPrim1 _ _ (loopsOkE_of_noLoops _ (by kernel_rfl))
        ⟨trivial, trivial, trivial,
         loopsOkLegC_recvKC S _ _ _ _ hKon hKro hDh hSess,
         loopsOkLegE_of_noLoops _ (by kernel_rfl)⟩)
      (syncFixedShadowRespC_loops _ _ (loopsOkE_of_noLoops _ (by kernel_rfl))
        (loopsOkE_of_noLoops _ (by kernel_rfl)) hAvlM)
      (loopsOkE_of_noLoops _ (by kernel_rfl))
      (by rw [maxIterC_liftAuthPrim1_none _ _ (by kernel_rfl)]; trivial)
      (syncFixedShadowRespC_iter _ _ hAvl)
      trivial

private theorem cpaRecv_raw {S : Setup} {b : QueryBudget} {w n k L1 L2 L3 spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat} (opk : Bool)
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (h123 : L1 + L2 + L3 ≤ n / 9)
    (hMode : CpaMode spqrSendCap tight capG)
    (xv : authRecvQAtomicTy.denote) (s : cpaFullStTy.denote) (qv : authQueryAtomicTy.denote)
    (hx_lev : ValLev L1 L2 L3 (n / 9) (authNIO n / 9) authRecvQAtomicTy auCpaRecvQShp xv)
    (hx_ln : NatLN (cpaNStep b n k) authRecvQAtomicTy xv)
    (hs_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    let F := AuthKindFuels.ofBudget S b
    CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9)))
      (fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x)
      (fun v => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp spqrSendCap) v ∧
        NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v)
      (cpaRecvArmC S F opk) (.cons xv (.cons s (.cons qv .nil))) := by
  intro A F
  have hF := cpa_fuels_le_cpaM S b hSide
  have hAvl := cpa_avlHeightCap_le_400 hSide
  have hOk := mode_okB hMode
  have hs_lev' := valLev_of_no123B (L1' := L1) (L2' := L2) (L3' := L3) _ _ s hOk.2.2.1 hs_lev
  have hchk := check_recv_mode S F opk hMode
  have hli := cpaRecv_li S F opk hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.2.1
    hF.2.2.2.2.2.2.2 hAvl
  have hn : noVarAtC 2 (cpaRecvArmC S F opk (Γ := [authQueryAtomicTy])) = true := by
    cases opk <;> kernel_rfl
  have hnat : natLitOkC (cpaRecvArmC S F opk (Γ := [authQueryAtomicTy])) = true := by
    cases opk <;> kernel_rfl
  generalize cpaRecvArmC S F opk (Γ := [authQueryAtomicTy]) = c at hli hchk hn hnat ⊢
  have hg := cpaArm_raw_gen hSide hk h123 hMode c (by kernel_rfl) (by kernel_rfl) hn hchk
    hnat hli xv s qv hx_lev hx_ln hs_lev' hs_ln
  exact ⟨hg.1, hg.2.1, hg.2.2.1, fun v hv =>
    let hv0 := hg.2.2.2 v hv
    ⟨valLev_of_no123B (L1' := 0) (L2' := 0) (L3' := 0) _ _ v hOk.2.2.2.2 hv0.1, hv0.2⟩⟩

theorem cpaSendPre_li (S : Setup) (F : AuthKindFuels) (opk : Bool) {M : Nat}
    (hKon : F.K_on ≤ M) (hKro : F.K_ro ≤ M) (hDh : min F.K_on S.N_dh ≤ M)
    (hAvlM : avlHeightCap F.K_cap ≤ M) (hAvl : avlHeightCap F.K_cap ≤ 400) :
    loopsOkC M (cpaArmSendPre S F opk) ∧
      omaxOk 400 (maxIterC (cpaArmSendPre S F opk)) := by
  cases opk <;>
  · unfold cpaArmSendPre
    refine ⟨⟨trivial, trivial,
      loopsOkC_liftAuthPrim1 _ _ (loopsOkE_of_noLoops _ (by kernel_rfl))
        ⟨trivial, trivial, trivial, trivial, trivial, trivial,
         loopsOkLegC_sendSlotKB S _ true _ _ _ _ _ hKon hKro hDh,
         trivial, loopsOkLegE_of_noLoops _ (by kernel_rfl),
         loopsOkLegC_of_noLoops _ (by kernel_rfl),
         loopsOkLegC_of_noLoops _ (by kernel_rfl)⟩,
      loopsOkE_of_noLoops _ (by kernel_rfl),
      ⟨syncRoBothC_loops _ _ _
        (loopsOkE_of_noLoops _ (by kernel_rfl))
        (loopsOkE_of_noLoops _ (by kernel_rfl))
        (loopsOkE_of_noLoops _ (by kernel_rfl)) hAvlM,
       loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
      loopsOkE_of_noLoops _ (by kernel_rfl)⟩, ?_⟩
    rw [maxIterC, omaxOk_omax]; refine ⟨trivial, ?_⟩
    rw [maxIterC, omaxOk_omax]; refine ⟨trivial, ?_⟩
    rw [maxIterC, omaxOk_omax]; refine ⟨?_, ?_⟩
    · rw [maxIterC_liftAuthPrim1_none _ _ (by kernel_rfl)]; trivial
    · rw [maxIterC, omaxOk_omax]; refine ⟨?_, trivial⟩
      rw [maxIterC, omaxOk_omax]
      exact ⟨syncRoBothC_iter _ _ _ hAvl, trivial⟩

-- Core of `cpaSendPre_raw`, opaque in the arm `c`.
private theorem cpaSendPre_core {S : Setup} {b : QueryBudget} {w n k spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (hMode : CpaMode spqrSendCap tight capG)
    (uVal iVal : Nat) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (s : cpaFullStTy.denote) (qv : authQueryAtomicTy.denote)
    (hsnd : ValLev 0 0 0 (n / 9) (authNIO n / 9) authSendQAtomicTy
        (tyLevConst gInB authSendQAtomicTy) (uVal, (iVal, (bundleV bu, (m0, m1)))) ∧
      NatLN (cpaNStep b n k) authSendQAtomicTy (uVal, (iVal, (bundleV bu, (m0, m1)))) ∧
      9 * (bu.ikB.length + bu.spkB.length +
        Option.elim bu.opkB? 0 (fun o => o.2.length) + min m0.length m1.length) ≤ n)
    (hs_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s)
    (c : Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      cpaPreOutTy)
    (hchk : checkPostB spqrSendCap tight (cpaArmCtx spqrSendCap (tyLevConst gInB authSendQAtomicTy))
      c (auCpaPreOutShp spqrSendCap) = true)
    (hn : noVarAtC 2 c = true) (hnat : natLitOkC c = true)
    (hli : loopsOkC (cpaM b) c ∧ omaxOk 400 (maxIterC c))
    (hall : PqCanonAuthCpaChPre.AllPaths c (.cons (uVal, (iVal, (bundleV bu, (m0, m1)))) (.cons s (.cons qv .nil)))
      (Sum.elim (fun _ => True) (fun p => p.2.1.2.2.2.1 = bundleV (ℓ := 0) (Pt := Empty) bu ∧ p.2.1.2.2.2.2.1 = (m0, m1)))) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9)))
      (fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x)
      (fun v => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPreOutTy (auCpaPreOutShp spqrSendCap) v ∧
        NatLN (cpaNStep b n (k + 1)) cpaPreOutTy v ∧
        Sum.elim (fun _ => True)
          (fun p => 9 * (p.2.1.2.2.2.1.1.length + p.2.1.2.2.2.1.2.2.1.length +
            optOpkLen p.2.1.2.2.2.1.2.2.2.2.1 +
            min p.2.1.2.2.2.2.1.1.length p.2.1.2.2.2.2.1.2.length) ≤ n) v)
      c
      (.cons (uVal, (iVal, (bundleV bu, (m0, m1)))) (.cons s (.cons qv .nil))) := by
  intro A
  have hg := cpaArm_raw_gen (L1 := 0) (L2 := 0) (L3 := 0) hSide hk (Nat.zero_le _) hMode
    c (by kernel_rfl) (by kernel_rfl) hn hchk hnat hli
    (uVal, (iVal, (bundleV bu, (m0, m1)))) s qv hsnd.1 hsnd.2.1 hs_lev hs_ln
  have hop : optOpkLen (bundleV (ℓ := 0) (Pt := Empty) bu).2.2.2.2.1 =
      Option.elim bu.opkB? 0 (fun o => o.2.length) := by
    show optOpkLen bu.opkB? = Option.elim bu.opkB? 0 (fun o => o.2.length)
    cases bu.opkB? <;> rfl
  have h1 := hg.1
  have h2 := hg.2.1
  have h3 := hg.2.2.1
  have h4 := hg.2.2.2
  refine ⟨h1, h2, h3, ?_⟩
  intro v hv
  have hv0 := h4 v hv
  refine ⟨hv0.1, hv0.2, ?_⟩
  have hp := PqCanonAuthCpaChPre.allPaths_sound A _ _ hall v hv
  cases v with
  | inl _ => trivial
  | inr p =>
      obtain ⟨hbu, hms⟩ := hp
      dsimp only [Sum.elim]
      rw [hbu, hms]
      change 9 * ((bundleV (ℓ := 0) (Pt := Empty) bu).1.length +
        (bundleV (ℓ := 0) (Pt := Empty) bu).2.2.1.length +
        optOpkLen (bundleV (ℓ := 0) (Pt := Empty) bu).2.2.2.2.1 +
        min m0.length m1.length) ≤ n
      rw [hop]; exact hsnd.2.2

private theorem cpaSendPre_raw {S : Setup} {b : QueryBudget} {w n k spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat} (opk : Bool)
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (hMode : CpaMode spqrSendCap tight capG)
    (uVal iVal : Nat) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (s : cpaFullStTy.denote) (qv : authQueryAtomicTy.denote)
    (hsnd : ValLev 0 0 0 (n / 9) (authNIO n / 9) authSendQAtomicTy
        (tyLevConst gInB authSendQAtomicTy) (uVal, (iVal, (bundleV bu, (m0, m1)))) ∧
      NatLN (cpaNStep b n k) authSendQAtomicTy (uVal, (iVal, (bundleV bu, (m0, m1)))) ∧
      9 * (bu.ikB.length + bu.spkB.length +
        Option.elim bu.opkB? 0 (fun o => o.2.length) + min m0.length m1.length) ≤ n)
    (hs_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    let F := AuthKindFuels.ofBudget S b
    CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9)))
      (fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x)
      (fun v => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPreOutTy (auCpaPreOutShp spqrSendCap) v ∧
        NatLN (cpaNStep b n (k + 1)) cpaPreOutTy v ∧
        Sum.elim (fun _ => True)
          (fun p => 9 * (p.2.1.2.2.2.1.1.length + p.2.1.2.2.2.1.2.2.1.length +
            optOpkLen p.2.1.2.2.2.1.2.2.2.2.1 +
            min p.2.1.2.2.2.2.1.1.length p.2.1.2.2.2.2.1.2.length) ≤ n) v)
      (cpaArmSendPre S F opk)
      (.cons (uVal, (iVal, (bundleV bu, (m0, m1)))) (.cons s (.cons qv .nil))) := by
  intro A F
  have hF := cpa_fuels_le_cpaM S b hSide
  have hAvl := cpa_avlHeightCap_le_400 hSide
  have hchk := check_sendPre_mode S F opk hMode
  have hli := cpaSendPre_li S F opk hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.2.2.2 hAvl
  have hn : noVarAtC 2 (cpaArmSendPre S F opk) = true := by cases opk <;> kernel_rfl
  have hnat : natLitOkC (cpaArmSendPre S F opk) = true := by cases opk <;> kernel_rfl
  have hall := cpaArmSendPre_inr_payload S F opk uVal iVal (bundleV bu) m0 m1 s qv
  generalize cpaArmSendPre S F opk = c at hchk hli hn hnat hall ⊢
  exact cpaSendPre_core hSide hk hMode uVal iVal bu m0 m1 s qv hsnd hs_lev hs_ln c hchk hn hnat
    hli hall

private theorem cpaHandlePost_raw_step {S : Setup} {b : QueryBudget} {w n k spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat}
    (hSide : AuCpaSide S b w n)
    (hk : k ≤ 2 * b.q_total + 4)
    (hMode : CpaMode spqrSendCap tight capG)
    (s : cpaFullStTy.denote)
    (q : AuthQuery S)
    (hs_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s)
    (hn : ((authGame S).encQ q).length ≤ n) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    let F := AuthKindFuels.ofBudget S b
    let ρ0 : Env [cpaFullStTy, authQueryAtomicTy] :=
      .cons s (.cons ((authCodec S).qenc q) .nil)
    compFitsW w sEnc A (cpaKindHandlePostC S F) ρ0 ∧
    compQFit A (AuthPTagArgLen (2000000 + 2 * (n / 9))) (cpaKindHandlePostC S F) ρ0 ∧
    (tight = true → n / 9 ≤ 131072 → compQFit A AuCpaAeadDom (cpaKindHandlePostC S F) ρ0) ∧
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval (cpaKindHandlePostC S F) ρ0),
      ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp spqrSendCap) v ∧
      NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v := by
  intro A F ρ0
  have hF := cpa_fuels_le_cpaM S b hSide
  have hAvl := cpa_avlHeightCap_le_400 hSide
  have hOk := mode_okB hMode
  have hMraw := cpaMode_to_raw hMode
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  have h32N : 2 ^ 32 ≤ cpaNStep b n k := by
    change 4294967296 ≤ cpaNBase b n + 25000 * k
    unfold cpaNBase; omega
  have hQ := authQuery_arg_lev_ln hSide.2.2.1 h32N q hn
  let Q2 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop :=
    fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x
  have heq : cpaKindHandlePostC S F =
      dispatchAuthQ (.var (.succ .zero))
        (cpaArmInitPrin S F) (cpaArmCorrupt S F) (cpaArmGenSpk S F) (cpaArmGenOpk S F)
        (cpaArmSendPost S F true) (cpaArmSendPost S F false)
        (cpaRecvArmC S F true) (cpaRecvArmC S F false)
        (cpaArmRo S F) (cpaArmRoRoot S F) (cpaArmRevealDh S) (cpaArmRegister S) := rfl
  rw [heq]
  have hd : CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2
      (fun v => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp spqrSendCap) v ∧
        NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v)
      (dispatchAuthQ (.var (.succ .zero))
        (cpaArmInitPrin S F) (cpaArmCorrupt S F) (cpaArmGenSpk S F) (cpaArmGenOpk S F)
        (cpaArmSendPost S F true) (cpaArmSendPost S F false)
        (cpaRecvArmC S F true) (cpaRecvArmC S F false)
        (cpaArmRo S F) (cpaArmRoRoot S F) (cpaArmRevealDh S) (cpaArmRegister S)) ρ0 := by
    refine (dispatchAuthQ_iff A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2 (.succ .zero) ρ0 q rfl
      _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_
    have hZ := zeroAuthQV_lev_ln 0 0 0 (n / 9) (authNIO n / 9) (cpaNStep b n k)
    have hArm0 : ∀ {a : Ty pqAtomicSig}
        (c : Comp pqAtomicOps pqAuthPrimIface [a, cpaFullStTy, authQueryAtomicTy] cpaPostOutTy)
        (sa : TyLev a),
        tyAllowedB a = true → tyLevOkB a sa = true → noVarAtC 2 c = true →
        checkPostB 932068 false (cpaArmCtx 932068 sa) c (auCpaPostOutShp 932068) = true →
        checkPostB 33334 true (cpaArmCtx 33334 sa) c (auCpaPostOutShp 33334) = true →
        natLitOkC c = true → loopsOkC (cpaM b) c ∧ omaxOk 400 (maxIterC c) →
        ∀ (xv : a.denote), ValLev 0 0 0 (n / 9) (authNIO n / 9) a sa xv →
          NatLN (cpaNStep b n k) a xv →
          CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2
            (fun v => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp spqrSendCap) v ∧
              NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v) c (.cons xv ρ0) := by
      intro a c sa ha1 ha2 hnv h1 h2 hnat hl xv hx1 hx2
      have hchk : checkPostB spqrSendCap tight (cpaArmCtx spqrSendCap sa) c (auCpaPostOutShp spqrSendCap) = true := by
        clear hs_lev hs_ln hOk hx1 hx2; rcases hMode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
      exact cpaArm_raw_gen (L1 := 0) (L2 := 0) (L3 := 0) hSide hk (Nat.zero_le _) hMode
        c ha1 ha2 hnv hchk hnat hl xv s _ hx1 hx2 hs_lev hs_ln
    cases q with
    | initPrin u =>
        exact hArm0 (cpaArmInitPrin S F) () (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (check_armInitPrin_932068 S F) (check_armInitPrin_33334 S F) (by kernel_rfl)
          (cpaBaseArmC_loops_iter (M := cpaM b) (hCap := 400) S F (fun fhst u' => initPrin1KeyFixedKB F fhst u')
            (loopsOkLegC_initPrin F _ _ hF.2.1) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl)
          u.val trivial (hQ.1 u rfl)
    | corruptIK u =>
        exact hArm0 (cpaArmCorrupt S F) () (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (check_armCorrupt_932068 S F) (check_armCorrupt_33334 S F) (by kernel_rfl)
          (cpaBaseArmC_loops_iter (M := cpaM b) (hCap := 400) S F (fun fhst u' => corruptFixedKB F fhst u')
            (loopsOkLegC_corrupt F _ _ hF.2.1) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl)
          u.val trivial (hQ.2.1 u rfl)
    | genSPK u j =>
        exact hArm0 (cpaArmGenSpk S F) ((), ()) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (check_armGenSpk_932068 S F) (check_armGenSpk_33334 S F) (by kernel_rfl)
          (cpaBaseArmC_loops_iter (M := cpaM b) (hCap := 400) S F (fun fhst x' => genSpkFixedKB F fhst x')
            (loopsOkLegC_genSpk F _ _ hF.2.1) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl)
          (u.val, j.val) ⟨trivial, trivial⟩ (hQ.2.2.1 u j rfl)
    | genOPK u j o =>
        exact hArm0 (cpaArmGenOpk S F) ((), ((), ())) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (check_armGenOpk_932068 S F) (check_armGenOpk_33334 S F) (by kernel_rfl)
          (cpaBaseArmC_loops_iter (M := cpaM b) (hCap := 400) S F (fun fhst x' => genOpkFixedKB F fhst x')
            (loopsOkLegC_genOpk F _ _ hF.2.1) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl)
          (u.val, (j.val, o.val)) ⟨trivial, trivial, trivial⟩ (hQ.2.2.2.1 u j o rfl)
    | sendOPK u i bu m0 m1 =>
        have hsnd := hQ.2.2.2.2.1 u i bu m0 m1 rfl
        exact cpaSendPost_raw true hSide hk hMode _ s _ hsnd.1 hsnd.2.1 hs_lev hs_ln
    | sendNoOPK u i bu m0 m1 =>
        have hsnd := hQ.2.2.2.2.2.1 u i bu m0 m1 rfl
        exact cpaSendPost_raw false hSide hk hMode _ s _ hsnd.1 hsnd.2.1 hs_lev hs_ln
    | recvOPK u j o msg =>
        have hrcv := hQ.2.2.2.2.2.2.1 u j o msg rfl
        exact cpaRecv_raw true hSide hk hrcv.1 hMode _ s _ hrcv.2.1 hrcv.2.2 hs_lev hs_ln
    | recvNoOPK u j l msg =>
        have hrcv := hQ.2.2.2.2.2.2.2.1 u j l msg rfl
        exact cpaRecv_raw false hSide hk hrcv.1 hMode _ s _ hrcv.2.1 hrcv.2.2 hs_lev hs_ln
    | roQuery sec =>
        have hl : loopsOkC (cpaM b) (cpaArmRo S F) ∧ omaxOk 400 (maxIterC (cpaArmRo S F)) := by
          unfold cpaArmRo
          exact shadowArmC_loops_iter (M := cpaM b) (hCap := 400) (sh := shA)
            (hm := ⟨roFixedShadowArmC_loops _ _ ⟨trivial, trivial⟩ trivial hF.2.2.2.2.2.2.2,
                    loopsOkE_of_noLoops _ (by kernel_rfl)⟩)
            (hi := by rw [maxIterC, omaxOk_omax]; exact ⟨roFixedShadowArmC_iter _ _ hAvl, trivial⟩)
        exact hArm0 (cpaArmRo S F) gInB (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (check_armRo_932068 S F) (check_armRo_33334 S F) (by kernel_rfl) hl
          sec (by dsimp only [ValLev, gInB, BLen.eval]; have := hQ.2.2.2.2.2.2.2.2.1 sec rfl; omega) trivial
    | roRootQuery rk dh =>
        have hl : loopsOkC (cpaM b) (cpaArmRoRoot S F) ∧ omaxOk 400 (maxIterC (cpaArmRoRoot S F)) := by
          unfold cpaArmRoRoot
          exact shadowArmC_loops_iter (M := cpaM b) (hCap := 400) (sh := shA)
            (hm := ⟨roRootFixedShadowArmC_loops _ _ ⟨trivial, trivial⟩ trivial hF.2.2.2.2.2.2.2,
                    loopsOkE_of_noLoops _ (by kernel_rfl)⟩)
            (hi := by rw [maxIterC, omaxOk_omax]; exact ⟨roRootFixedShadowArmC_iter _ _ hAvl, trivial⟩)
        exact hArm0 (cpaArmRoRoot S F) (gInB, gInB) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (check_armRoRoot_932068 S F) (check_armRoRoot_33334 S F) (by kernel_rfl) hl
          (rk, dh) (by dsimp only [ValLev, gInB, BLen.eval]; have hp := hQ.2.2.2.2.2.2.2.2.2.1 rk dh rfl; exact ⟨by omega, by omega⟩)
          ⟨trivial, trivial⟩
    | revealDhSecrets =>
        exact hArm0 (cpaArmRevealDh S) () (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (check_armRevealDh_932068 S) (check_armRevealDh_33334 S) (by kernel_rfl)
          (shadowArmC_loops_iter (M := cpaM b) (hCap := 400) (sh := shA)
            (m := (.ret (.pair aNoneAtomicE .v1) : Comp pqAtomicOps pqAuthPrimIface
              [.unit, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q] _))
            (loopsOkE_of_noLoops _ (by kernel_rfl)) trivial)
          () trivial trivial
    | registerKey sk =>
        exact hArm0 (cpaArmRegister S) gInB (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (check_armRegister_932068 S) (check_armRegister_33334 S) (by kernel_rfl)
          (cpaBaseArmC_loops_iter (M := cpaM b) (hCap := 400) S F (fun fhst sk' => registerFixedKB fhst sk')
            (loopsOkLegC_of_noLoops _ (by kernel_rfl)) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl)
          sk (by dsimp only [ValLev, gInB, BLen.eval]; have := hQ.2.2.2.2.2.2.2.2.2.2 sk rfl; omega) trivial
  exact ⟨hd.1, hd.2.1,
    fun ht h17 => AuthCoreKReach.compQFit_mono A (fun _ _ hx => hx ht h17) _ _ hd.2.2.1,
    hd.2.2.2⟩

private theorem cpaHandlePre_raw_step {S : Setup} {b : QueryBudget} {w n k spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat}
    (hSide : AuCpaSide S b w n)
    (hk : k ≤ 2 * b.q_total + 4)
    (hMode : CpaMode spqrSendCap tight capG)
    (s : cpaFullStTy.denote)
    (q : AuthQuery S)
    (hs_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s)
    (hn : ((authGame S).encQ q).length ≤ n) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    let F := AuthKindFuels.ofBudget S b
    let ρ0 : Env [cpaFullStTy, authQueryAtomicTy] :=
      .cons s (.cons ((authCodec S).qenc q) .nil)
    compFitsW w sEnc A (cpaKindHandlePreC S F) ρ0 ∧
    compQFit A (AuthPTagArgLen (2000000 + 2 * (n / 9))) (cpaKindHandlePreC S F) ρ0 ∧
    (tight = true → n / 9 ≤ 131072 → compQFit A AuCpaAeadDom (cpaKindHandlePreC S F) ρ0) ∧
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval (cpaKindHandlePreC S F) ρ0),
      ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPreOutTy (auCpaPreOutShp spqrSendCap) v ∧
      NatLN (cpaNStep b n (k + 1)) cpaPreOutTy v ∧
      Sum.elim (fun _ => True)
        (fun p => 9 * (p.2.1.2.2.2.1.1.length + p.2.1.2.2.2.1.2.2.1.length +
          optOpkLen p.2.1.2.2.2.1.2.2.2.2.1 +
          min p.2.1.2.2.2.2.1.1.length p.2.1.2.2.2.2.1.2.length) ≤ n) v := by
  intro A F ρ0
  have hOk := mode_okB hMode
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  have h32N : 2 ^ 32 ≤ cpaNStep b n k := by
    change 4294967296 ≤ cpaNBase b n + 25000 * k
    unfold cpaNBase; omega
  have hQ := authQuery_arg_lev_ln hSide.2.2.1 h32N q hn
  have hFitNext : Fits w (cpaNStep b n (k + 1)) := by
    have heq : cpaNStep b n (k + 1) = cpaNStep b n k + 25000 := by unfold cpaNStep; ring
    rw [heq]; exact cpa_fits_nStep hSide hk
  let Q2 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop :=
    fun g x => tight = true → n / 9 ≤ 131072 → AuCpaAeadDom g x
  let wrapInl {α} (m : Comp pqAtomicOps pqAuthPrimIface
        [α, cpaFullStTy, authQueryAtomicTy] cpaPostOutTy) :
      Comp pqAtomicOps pqAuthPrimIface [α, cpaFullStTy, authQueryAtomicTy] cpaPreOutTy :=
    Comp.bind m (.ret (.inl .v0))
  have hWrapPost : ∀ {α : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface [α, cpaFullStTy, authQueryAtomicTy] cpaPostOutTy)
      (xv : α.denote),
      CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2
        (fun v => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp spqrSendCap) v ∧
          NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v)
        m (.cons xv ρ0) →
      CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2
        (fun u => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPreOutTy (auCpaPreOutShp spqrSendCap) u ∧
          NatLN (cpaNStep b n (k + 1)) cpaPreOutTy u ∧
          Sum.elim (fun _ => True)
            (fun p => 9 * (p.2.1.2.2.2.1.1.length + p.2.1.2.2.2.1.2.2.1.length +
              optOpkLen p.2.1.2.2.2.1.2.2.2.2.1 +
              min p.2.1.2.2.2.2.1.1.length p.2.1.2.2.2.2.1.2.length) ≤ n) u)
        (wrapInl m) (.cons xv ρ0) := by
    intro α m xv hm
    have hw := wrapInl_arm_sound hSide.1 (Nat.zero_le _) hL4 (cpa_fits_byteMax hSide) hFitNext
      hOk.1 A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2 m (.cons xv ρ0) hm
    refine ⟨hw.1, hw.2.1, hw.2.2.1, fun u hu => ?_⟩
    obtain ⟨v, _, hu'⟩ := mem_gsupp_bind hu
    cases mem_gsupp_pure hu'
    exact ⟨(hw.2.2.2 (.inl v) hu).1, (hw.2.2.2 (.inl v) hu).2, trivial⟩
  have hPostRaw := cpaHandlePost_raw_step hSide hk hMode s q hs_lev hs_ln hn
  have hPostEq : cpaKindHandlePostC S F =
      dispatchAuthQ (.var (.succ .zero))
        (cpaArmInitPrin S F) (cpaArmCorrupt S F) (cpaArmGenSpk S F) (cpaArmGenOpk S F)
        (cpaArmSendPost S F true) (cpaArmSendPost S F false)
        (cpaRecvArmC S F true) (cpaRecvArmC S F false)
        (cpaArmRo S F) (cpaArmRoRoot S F) (cpaArmRevealDh S) (cpaArmRegister S) := rfl
  have hPostQuad : CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2
      (fun v => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp spqrSendCap) v ∧
        NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v)
      (cpaKindHandlePostC S F) ρ0 :=
    ⟨hPostRaw.1, hPostRaw.2.1, cpaQ2_to _ _ hPostRaw.2.2.1, hPostRaw.2.2.2⟩
  rw [hPostEq] at hPostQuad
  replace hPostQuad := (dispatchAuthQ_iff A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2 (.succ .zero) ρ0 q rfl
    _ _ _ _ _ _ _ _ _ _ _ _ _).mp hPostQuad
  have heq : cpaKindHandlePreC S F =
      dispatchAuthQ (.var (.succ .zero))
        (wrapInl (cpaArmInitPrin S F)) (wrapInl (cpaArmCorrupt S F))
        (wrapInl (cpaArmGenSpk S F)) (wrapInl (cpaArmGenOpk S F))
        (cpaArmSendPre S F true) (cpaArmSendPre S F false)
        (wrapInl (cpaRecvArmC S F true)) (wrapInl (cpaRecvArmC S F false))
        (wrapInl (cpaArmRo S F)) (wrapInl (cpaArmRoRoot S F))
        (wrapInl (cpaArmRevealDh S)) (wrapInl (cpaArmRegister S)) := rfl
  rw [heq]
  have hd : CompQuad w A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2
      (fun u => ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPreOutTy (auCpaPreOutShp spqrSendCap) u ∧
        NatLN (cpaNStep b n (k + 1)) cpaPreOutTy u ∧
        Sum.elim (fun _ => True)
          (fun p => 9 * (p.2.1.2.2.2.1.1.length + p.2.1.2.2.2.1.2.2.1.length +
            optOpkLen p.2.1.2.2.2.1.2.2.2.2.1 +
            min p.2.1.2.2.2.2.1.1.length p.2.1.2.2.2.2.1.2.length) ≤ n) u)
      (dispatchAuthQ (.var (.succ .zero))
        (wrapInl (cpaArmInitPrin S F)) (wrapInl (cpaArmCorrupt S F))
        (wrapInl (cpaArmGenSpk S F)) (wrapInl (cpaArmGenOpk S F))
        (cpaArmSendPre S F true) (cpaArmSendPre S F false)
        (wrapInl (cpaRecvArmC S F true)) (wrapInl (cpaRecvArmC S F false))
        (wrapInl (cpaArmRo S F)) (wrapInl (cpaArmRoRoot S F))
        (wrapInl (cpaArmRevealDh S)) (wrapInl (cpaArmRegister S))) ρ0 := by
    refine (dispatchAuthQ_iff A (AuthPTagArgLen (2000000 + 2 * (n / 9))) Q2 (.succ .zero) ρ0 q rfl
      _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_
    cases q with
    | sendOPK u i bu m0 m1 =>
        exact cpaSendPre_raw true hSide hk hMode u.val i.val bu m0 m1 s _
          (hQ.2.2.2.2.1 u i bu m0 m1 rfl) hs_lev hs_ln
    | sendNoOPK u i bu m0 m1 =>
        exact cpaSendPre_raw false hSide hk hMode u.val i.val bu m0 m1 s _
          (hQ.2.2.2.2.2.1 u i bu m0 m1 rfl) hs_lev hs_ln
    | _ => dsimp only at hPostQuad; exact hWrapPost _ _ hPostQuad
  exact ⟨hd.1, hd.2.1,
    fun ht h17 => AuthCoreKReach.compQFit_mono A (fun _ _ hx => hx ht h17) _ _ hd.2.2.1,
    hd.2.2.2⟩

/-! ### `init`, `chDone`, `resume` Raw Evaluators -/

private theorem cpaInit_raw_step {S : Setup} {b : QueryBudget} {w n spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat}
    (hSide : AuCpaSide S b w n)
    (hMode : CpaMode spqrSendCap tight capG) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    let c0 := shadowInitC (sh := shA) (cpaKindInitC S b) .nil
    compFitsW w sEnc A c0 (.cons () .nil) ∧
    compQFit A (AuthPTagArgLen (2000000 + 2 * (n / 9))) c0 (.cons () .nil) ∧
    (tight = true → n / 9 ≤ 131072 → compQFit A AuCpaAeadDom c0 (.cons () .nil)) ∧
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval c0 (.cons () .nil)),
      ValLev 0 0 0 (n / 9) (authNIO n / 9) (.prod .unit cpaFullStTy) ((), auCpaStShp spqrSendCap) v ∧
      NatLN (cpaNStep b n 1) (.prod .unit cpaFullStTy) v := by
  have hF := cpa_fuels_le_cpaM S b hSide
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  have hchk := check_init_mode S b hMode
  have hl : loopsOkC (cpaM b) (shadowInitC (sh := shA) (cpaKindInitC S b) .nil) := by
    unfold shadowInitC cpaKindInitC cpaInitC
    exact ⟨⟨loopsOkC_mapComp _ ⟨⟨hF.2.2.2.2.2.2.1, trivial⟩,
      loopsOkLegE_of_noLoops _ (by kernel_rfl)⟩,
      loopsOkE_of_noLoops _ (by kernel_rfl)⟩,
      loopsOkE_of_noLoops _ (by kernel_rfl)⟩
  have hi : omaxOk 400 (maxIterC (shadowInitC (sh := shA) (cpaKindInitC S b) .nil)) := by
    have : maxIterC (shadowInitC (sh := shA) (cpaKindInitC S b) .nil) = none := by kernel_rfl
    rw [this]; trivial
  exact runCheckPost hSide (k := 0) (by omega) (Nat.zero_le _) hL4 (cpaMode_to_raw hMode)
    (CtxLev.cons (t := .unit) () .nil) (shadowInitC (sh := shA) (cpaKindInitC S b) .nil)
    ((), auCpaStShp spqrSendCap) (.cons () .nil)
    rfl hchk (by kernel_rfl) hl hi ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

private theorem cpaChDone_raw_step {S : Setup} {b : QueryBudget} {w n k spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat}
    (hSide : AuCpaSide S b w n)
    (hk : k ≤ 2 * b.q_total + 4)
    (hMode : CpaMode spqrSendCap tight capG)
    (s : cpaFullStTy.denote) (bb : Bool)
    (hs_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    let c0 := shadowFstC (sh := shA) cpaKindChDoneC
    compFitsW w sEnc A c0 (.cons s (.cons bb .nil)) ∧
    compQFit A (AuthPTagArgLen (2000000 + 2 * (n / 9))) c0 (.cons s (.cons bb .nil)) ∧
    (tight = true → n / 9 ≤ 131072 → compQFit A AuCpaAeadDom c0 (.cons s (.cons bb .nil))) ∧
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval c0 (.cons s (.cons bb .nil))),
      ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaChOutTy (auCpaChOutShp spqrSendCap) v ∧
      NatLN (cpaNStep b n (k + 1)) cpaChOutTy v := by
  have hOk := mode_okB hMode
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  have hchk := check_chDone_mode hMode
  have hl : loopsOkC (cpaM b) (shadowFstC (sh := shA) cpaKindChDoneC) := by
    unfold shadowFstC cpaKindChDoneC
    exact ⟨trivial, loopsOkC_rename _ _ ⟨trivial,
      loopsOkC_rename _ _ (loopsOkC_mapComp _ (loopsOkLegC_of_noLoops _ (by kernel_rfl)))⟩⟩
  have hi : omaxOk 400 (maxIterC (shadowFstC (sh := shA) cpaKindChDoneC)) := by
    have : maxIterC (shadowFstC (sh := shA) cpaKindChDoneC) = none := by kernel_rfl
    rw [this]; trivial
  exact runCheckPost hSide hk (Nat.zero_le _) hL4 (cpaMode_to_raw hMode)
    (CtxLev.cons (t := cpaFullStTy) (auCpaStShp spqrSendCap) (CtxLev.cons (t := .bool) () .nil))
    (shadowFstC (sh := shA) cpaKindChDoneC)
    (auCpaChOutShp spqrSendCap) (.cons s (.cons bb .nil))
    (by
      show (tyAllowedB cpaFullStTy && tyLevOkB cpaFullStTy (auCpaStShp spqrSendCap) &&
        (tyAllowedB (.bool : Ty pqAtomicSig) && tyLevOkB (.bool : Ty pqAtomicSig) () && true)) = true
      rw [hOk.1.1, hOk.1.2]; rfl)
    hchk (by kernel_rfl) hl hi ⟨hs_lev, trivial, trivial⟩ ⟨hs_ln, trivial, trivial⟩

private theorem cpaResume_raw_step {S : Setup} {b : QueryBudget} {w n k spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat}
    (hSide : AuCpaSide S b w n)
    (hk : k ≤ 2 * b.q_total + 4)
    (hMode : CpaMode spqrSendCap tight capG)
    (s : cpaFullStTy.denote)
    (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hs_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp spqrSendCap) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s)
    (hp_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) (embedTy cpaPayloadTy) (auCpaPayShp spqrSendCap) pv)
    (hp_ln : NatLN (cpaNStep b n k) (embedTy cpaPayloadTy) pv)
    (hy : cpaYOKLen S hSide.1 n y) :
    let A := nativeAnsAG pqAuthPrimAnsBridge capG
    compFitsW w sEnc A (cpaKindResumeC S) (.cons s (.cons pv (.cons y .nil))) ∧
    compQFit A (AuthPTagArgLen (2000000 + 2 * (n / 9)))
      (cpaKindResumeC S) (.cons s (.cons pv (.cons y .nil))) ∧
    (tight = true → n / 9 ≤ 131072 →
      compQFit A AuCpaAeadDom (cpaKindResumeC S) (.cons s (.cons pv (.cons y .nil)))) ∧
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval (cpaKindResumeC S) (.cons s (.cons pv (.cons y .nil)))),
      ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp spqrSendCap) v ∧
      NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v := by
  have hOk := mode_okB hMode
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  have hchk := check_resume_mode S hMode
  have hl : loopsOkC (cpaM b) (cpaKindResumeC S) := by
    unfold cpaKindResumeC
    exact ⟨⟨loopsOkE_of_noLoops _ (by kernel_rfl),
      loopsOkC_rename _ _ (loopsOkC_mapComp _ (loopsOkLegC_of_noLoops _ (by kernel_rfl)))⟩,
      loopsOkE_of_noLoops _ (by kernel_rfl)⟩
  have hi : omaxOk 400 (maxIterC (cpaKindResumeC S)) := by
    have : maxIterC (cpaKindResumeC S) = none := by kernel_rfl
    rw [this]; trivial
  have hy_lev : ValLev 0 0 0 (n / 9) (authNIO n / 9) (.opt (PB authMaxWireLen)) gYB y := by
    rcases y with _ | bs
    · trivial
    · have hy' : ((cpaWire (authGame S)).cIn₂.encode (some bs)).length ≤ authNIO n := hy
      change (true :: BitCodec.encode bs).length ≤ authNIO n at hy'
      simp only [List.length_cons, bytes_encode_length] at hy'
      dsimp only [ValLev, gYB, BLen.eval]; omega
  have hy_ok : tyAllowedB (.opt (PB authMaxWireLen)) = true ∧
      tyLevOkB (.opt (PB authMaxWireLen)) gYB = true := ⟨by kernel_rfl, by kernel_rfl⟩
  exact runCheckPost hSide hk (Nat.zero_le _) hL4 (cpaMode_to_raw hMode)
    (CtxLev.cons (t := cpaFullStTy) (auCpaStShp spqrSendCap)
      (CtxLev.cons (t := embedTy cpaPayloadTy) (auCpaPayShp spqrSendCap)
        (CtxLev.cons (t := .opt (PB authMaxWireLen)) gYB .nil)))
    (cpaKindResumeC S) (auCpaPostOutShp spqrSendCap)
    (.cons s (.cons pv (.cons y .nil)))
    (by
      show (tyAllowedB cpaFullStTy && tyLevOkB cpaFullStTy (auCpaStShp spqrSendCap) &&
        (tyAllowedB (embedTy cpaPayloadTy) && tyLevOkB (embedTy cpaPayloadTy) (auCpaPayShp spqrSendCap) &&
          (tyAllowedB (.opt (PB authMaxWireLen) : Ty pqAtomicSig) &&
            tyLevOkB (.opt (PB authMaxWireLen) : Ty pqAtomicSig) gYB && true))) = true
      rw [hOk.1.1, hOk.1.2, hOk.2.1.1, hOk.2.1.2, hy_ok.1, hy_ok.2]; rfl)
    hchk (by kernel_rfl) hl hi ⟨hs_lev, hp_lev, hy_lev, trivial⟩
    ⟨hs_ln, hp_ln, (by cases y <;> trivial), trivial⟩

/-! ### Top-Level Canonical `compFitsW` & State/Pause Invariant Preservation on `canonAuCpaR2` -/

private theorem pqBaseSampFn_sub (w : Nat) (hw : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw s x) ⊆ support (pqAuthPrimIface.smp.samp s x) :=
  fun s x => le_of_eq (pqBaseSampFn_support_eq w hw s x)

/-- **1. `init`: `compFitsW` + `CpaStInv` at `k = 1`** (zero `n ≤ ramWireMax`!). -/
theorem canonAuCpa_fitsInit {S : Setup} {b : QueryBudget} {w n : Nat}
    (hSide : AuCpaSide S b w n) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).init (.cons () .nil) ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).init (.cons () .nil)),
      CpaStInv S b n 1 v.2 := by
  intro hw0 A
  have hraw := cpaInit_raw_step hSide (Or.inl ⟨rfl, rfl, rfl⟩)
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  refine ⟨compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    (cpa_widenRoom_arg hSide hL4) (cpa_widenRoom_capG hSide.1 hSide.2.1)
    _ (cpaH_inRange S b).init (.cons () .nil) hraw.2.1 hraw.1,
    fun v hv => ?_⟩
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    _ (cpaH_inRange S b).init (.cons () .nil) hv
  have hout := hraw.2.2.2 v hv_raw
  have hro := (cpaKindInitC_ok (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    (n / 9) (n / 9) (n / 9) (cpaLKey n) S b).2 v hv_raw
  exact ⟨hout.1.2, hout.2.2, hro.mono le_rfl (Nat.zero_le _) (Nat.zero_le _)⟩

/-- **2. `handlePre`: `compFitsW` + `CpaStInv (k + 1)` / `CpaPauseInv (k + 1)`** (zero `n ≤ ramWireMax`!). -/
theorem canonAuCpa_fitsPre {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hs : CpaStInv S b n k s) (hn : ((authGame S).encQ q).length ≤ n) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons ((authCodec S).qenc q) .nil)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).handlePre ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).handlePre ρ),
      Sum.elim (fun u => CpaStInv S b n (k + 1) u.2)
               (fun p => CpaPauseInv S b n (k + 1) p.2.1 p.2.2) v := by
  intro hw0 A ρ
  have hraw := cpaHandlePre_raw_step hSide hk (Or.inl ⟨rfl, rfl, rfl⟩) s q hs.lev hs.ln hn
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  refine ⟨compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    (cpa_widenRoom_arg hSide hL4) (cpa_widenRoom_capG hSide.1 hSide.2.1)
    _ (cpaH_inRange S b).handlePre ρ hraw.2.1 hraw.1,
    fun v hv => ?_⟩
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    _ (cpaH_inRange S b).handlePre ρ hv
  have hout := hraw.2.2.2 v hv_raw
  obtain ⟨hLe, hLd, hLrt⟩ := cpaLKey_bounds n
  have hqS := cpaQueryShort_mono le_rfl (le_max_right 87411 (n / 9)) (cpaQueryShort_of_encQ q hn)
  have hro := (cpaKindHandlePreC_ok (auAuthPrimCapG authAnsCap) (n / 9) (n / 9) (n / 9)
    (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) S
    (AuthKindFuels.ofBudget S b) hLe hLd hLrt s q hs.ro hqS).2 v hv_raw
  cases v with
  | inl u =>
      exact ⟨hout.1.2, hout.2.1.2, hro⟩
  | inr p =>
      exact ⟨⟨hout.1.2.2, hout.2.1.2.2,
          hro.2.mono le_rfl (Nat.le_succ k) (cpaAvlHStep_mono _ (Nat.le_succ k))⟩,
        hout.1.2.1, hout.2.1.2.1, hro.1, hout.2.2⟩

/-- **3. `chDone`: `compFitsW`** (zero `n ≤ ramWireMax`!). -/
theorem canonAuCpa_fitsCD {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (bb : Bool)
    (hs : CpaStInv S b n k s) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons bb .nil)) := by
  intro hw0 A
  have hraw := cpaChDone_raw_step hSide hk (Or.inl ⟨rfl, rfl, rfl⟩) s bb hs.lev hs.ln
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  exact compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    (cpa_widenRoom_arg hSide hL4) (cpa_widenRoom_capG hSide.1 hSide.2.1)
    _ (cpaH_inRange S b).chDone (.cons s (.cons bb .nil)) hraw.2.1 hraw.1

open Lean Elab Tactic Meta in
local elab "phase_kernel_exact " t:term : tactic => do
  let g ← getMainGoal
  let e ← Lean.Elab.Tactic.elabTerm t none
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "phase_kernel_exact: term has unassigned metavariables"
  g.assign e
  replaceMainGoal []

private theorem cpaKindResume_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths) (cpaKindResumeC S) :=
  (cpaH_inRange S b).resume

private theorem fitsRes_gen (S : Setup) (b : QueryBudget) (w n k : Nat)
    (hSide : AuCpaSide S b w n)
    (cRaw : Comp pqAtomicOps pqAuthPrimIface
      [.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, embedTy cpaPayloadTy,
        .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (hR : QueriesIn (AuthPTagInRange tightWidths) cRaw)
    (hStep : ∀ (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes),
      ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) s →
      NatLN (cpaNStep b n k) cpaFullStTy s →
      ValLev 0 0 0 (n / 9) (authNIO n / 9) (embedTy cpaPayloadTy) (auCpaPayShp 932068) pv →
      NatLN (cpaNStep b n k) (embedTy cpaPayloadTy) pv →
      cpaYOKLen S hSide.1 n y →
      let A := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
      compFitsW w sEnc A cRaw (.cons s (.cons pv (.cons y .nil))) ∧
      compQFit A (AuthPTagArgLen (2000000 + 2 * (n / 9)))
        cRaw (.cons s (.cons pv (.cons y .nil))) ∧
      (false = true → n / 9 ≤ 131072 →
        compQFit A AuCpaAeadDom cRaw (.cons s (.cons pv (.cons y .nil)))) ∧
      ∀ v ∈ gsupp pqAuthPrimIface A (wireEval cRaw (.cons s (.cons pv (.cons y .nil)))),
        ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp 932068) v ∧
        NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v)
    (hOk : ∀ (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
      (pl : (embedTy cpaPayloadTy).denote) (y : (Ty.opt (PB authMaxWireLen)).denote),
      CpaRoBothInv (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) s →
      CpaPayloadRoOk (cpaLKey n) pl →
      compQFit (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (AuthDomShort (n / 9) (n / 9) (n / 9))
        cRaw (.cons s (.cons pl (.cons y .nil))) ∧
      ∀ out ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
          (wireEval cRaw (.cons s (.cons pl (.cons y .nil)))),
        CpaRoBothInv (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) out.2)
    (s : cpaFullStTy.denote)
    (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hp : CpaPauseInv S b n k pv s) (hy : cpaYOKLen S hSide.1 n y) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons pv (.cons y .nil))
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) ρ),
      CpaStInv S b n (k + 1) v.2 := by
  intro hw0 A ρ
  have hraw := hStep s pv y hp.st.lev hp.st.ln hp.pv_lev hp.pv_ln hy
  have hok := hOk s pv y hp.st.ro hp.pv_ro
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  refine ⟨compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    (cpa_widenRoom_arg hSide hL4) (cpa_widenRoom_capG hSide.1 hSide.2.1)
    cRaw hR ρ hraw.2.1 hraw.1,
    fun v hv => ?_⟩
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    cRaw hR ρ hv
  have hout := hraw.2.2.2 v hv_raw
  have hro := hok.2 v hv_raw
  exact ⟨hout.1.2, hout.2.2,
    hro.mono le_rfl (Nat.le_succ k) (cpaAvlHStep_mono _ (Nat.le_succ k))⟩

/-- **4. `resume`: `compFitsW` + `CpaStInv (k + 1)`** (zero `n ≤ ramWireMax`!). -/
theorem canonAuCpa_fitsRes {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote)
    (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hp : CpaPauseInv S b n k pv s) (hy : cpaYOKLen S hSide.1 n y) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons pv (.cons y .nil))
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).resume ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).resume ρ),
      CpaStInv S b n (k + 1) v.2 := by
  revert s pv y hp hy
  phase_kernel_exact
    (fitsRes_gen S b w n k hSide (cpaKindResumeC S) (cpaKindResume_inRange S b)
      (cpaResume_raw_step hSide hk (Or.inl ⟨rfl, rfl, rfl⟩))
      (cpaKindResumeC_ok (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (n / 9) (n / 9) (n / 9) (cpaLKey n) k
        (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) S))

/-- **5. `handlePost`: `compFitsW` + `CpaStInv (k + 1)`** (zero `n ≤ ramWireMax`!). -/
theorem canonAuCpa_fitsPost {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hs : CpaStInv S b n k s) (hn : ((authGame S).encQ q).length ≤ n) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons ((authCodec S).qenc q) .nil)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).handlePost ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).handlePost ρ),
      CpaStInv S b n (k + 1) v.2 := by
  intro hw0 A ρ
  have hraw := cpaHandlePost_raw_step hSide hk (Or.inl ⟨rfl, rfl, rfl⟩) s q hs.lev hs.ln hn
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  refine ⟨compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    (cpa_widenRoom_arg hSide hL4) (cpa_widenRoom_capG hSide.1 hSide.2.1)
    _ (cpaH_inRange S b).handlePost ρ hraw.2.1 hraw.1,
    fun v hv => ?_⟩
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths (auAuthPrimCapG authAnsCap) (auAuthPrimCapG_canon_le authAnsCap)
    _ (cpaH_inRange S b).handlePost ρ hv
  have hout := hraw.2.2.2 v hv_raw
  obtain ⟨hLe, hLd, hLrt⟩ := cpaLKey_bounds n
  have hqS := cpaQueryShort_mono le_rfl (le_max_right 87411 (n / 9)) (cpaQueryShort_of_encQ q hn)
  have hro := (cpaKindHandlePostC_ok (auAuthPrimCapG authAnsCap) (n / 9) (n / 9) (n / 9)
    (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) S
    (AuthKindFuels.ofBudget S b) hLe hLd hLrt s q hs.ro hqS).2 v hv_raw
  exact ⟨hout.1.2, hout.2.2, hro⟩

private theorem valLev_pbytes_const {w0 : ℕ+} {c L4 L5 : Nat} {bs : Bytes}
    (h : ValLev 0 0 0 L4 L5 (.base (.pbytes w0)) (BLen.const c) bs) :
    bs.length ≤ c := by
  change bs.length ≤ (BLen.const c).eval 0 0 0 L4 L5 at h
  simpa [BLen.const, BLen.eval] using h

/-- **6. `finish`: `compFitsW`** (zero `n ≤ ramWireMax`!). -/
theorem canonAuCpa_fitsFin {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (bb : Bool) (y : Option Bytes)
    (hs : CpaStInv S b n k s) (hy : cpaYOKLen S hSide.1 n y) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).finish (.cons s (.cons bb (.cons y .nil))) := by
  intro hw0 A
  have hL4 : n / 9 ≤ authNIO n / 9 := Nat.div_le_div_right (le_trans (Nat.le_add_right n _) authNIO_ge_n)
  have hs_val : ValFitsW w sEnc cpaFullStTy s :=
    valFitsW_of_lev_ln hSide.1 (Nat.zero_le _) hL4 le_rfl
      (cpa_fits_byteMax hSide)
      (fits_mono (by omega) (cpa_fits_nStep hSide hk))
      _ _ s auCpaStShp_932068_ok.1 auCpaStShp_932068_ok.2 hs.lev hs.ln
  have hNIO_fit : Fits w (authNIO n) :=
    fits_of_cpa_linear hSide.1 hSide.2.2.2 (by omega)
  have hKon_fit : Fits w (AuthKindFuels.ofBudget S b).K_on := by
    have := AuthKindFuels.K_on_le_q_total S b
    exact fits_of_cpa_linear hSide.1 hSide.2.2.2 (by omega)
  have hM_fit : Fits w (4 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh) := by
    have h1 := Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_dh
    have h2 := AuthKindFuels.K_on_le_q_total S b
    exact fits_of_cpa_linear hSide.1 hSide.2.2.2 (by omega)
  have h131_fit : Fits w 131072 := fits_of_cpa_linear hSide.1 hSide.2.2.2 (by omega)
  have hP8OpFit : Fits w (16 * w * (2 * 14563 + 6)) := by
    have hw192 := hSide.2.1
    exact fits_of_cpa_linear hSide.1 hSide.2.2.2 (by omega)
  have hPqOpFit : Fits w (16 * w * (2 * 29127 + 6)) := by
    have hw192 := hSide.2.1
    exact fits_of_cpa_linear hSide.1 hSide.2.2.2 (by omega)
  let B_kem := max 29127 (n / 9)
  have hKemOpFit : Fits w (16 * w * (2 * B_kem + 6)) := by
    have hw192 := hSide.2.1
    have hw16 : 16 * w ≤ 3072 := by omega
    have hb : B_kem ≤ 29127 + authNIO n / 9 := by dsimp only [B_kem]; omega
    have hmul : 16 * w * (2 * B_kem + 6) ≤ 3072 * (58260 + 2 * (authNIO n / 9)) :=
      Nat.mul_le_mul hw16 (by omega)
    have hdiv : 9 * (authNIO n / 9) ≤ authNIO n := Nat.mul_div_le (authNIO n) 9
    exact fits_of_cpa_linear hSide.1 hSide.2.2.2 (by omega)
  exact cpa_fitsFin_raw S b hSide.1
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)) s bb y
    hs_val (valFitsW_of_cpaYOK S hw0 hNIO_fit hy) hKon_fit hM_fit
    (fun _ _ hans => valFitsW_of_nativeAnsAG h131_fit hans)
    (fun _ _ hans => valFitsW_of_nativeAnsAG h131_fit hans)
    (fun q ans hans => nativeAnsAG_pow8_len_le (auAuthPrimCapG authAnsCap) q ans hans)
    hP8OpFit
    (fun sb hsb => by
      have h := hs.lev.1.1.2.2.1.1.2.2.2.1 sb (List.mem_of_mem_take hsb)
      exact valLev_pbytes_const h.2.2.2.2.2.1)
    hPqOpFit
    (fun r hr => by
      have h := hs.lev.1.1.2.2.1.2.1 r (List.mem_of_mem_take hr)
      have h1 : r.2.2.2.length ≤ 29127 := valLev_pbytes_const h.2.2.2
      have h2 : r.2.2.1.length ≤ 29127 := valLev_pbytes_const h.2.2.1
      have h3 : r.2.1.length ≤ n / 9 := by
        have h3' : r.2.1.length ≤ (gInB.eval 0 0 0 (n / 9) (authNIO n / 9)) := h.2.1
        simpa [gInB, BLen.eval] using h3'
      dsimp only [B_kem]
      exact ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_left _ _),
        le_trans h3 (le_max_right _ _)⟩)
    (fun r hr => by
      have h := hs.lev.1.1.2.2.1.2.2.1 r (List.mem_of_mem_take hr)
      have h1 : r.2.2.2.2.2.length ≤ 14563 := valLev_pbytes_const h.2.2.2.2.2
      have h2 : r.2.2.2.2.1.length ≤ n / 9 := by
        have h2' : r.2.2.2.2.1.length ≤ (gInB.eval 0 0 0 (n / 9) (authNIO n / 9)) := h.2.2.2.2.1
        simpa [gInB, BLen.eval] using h2'
      have h3 : r.2.2.1.length ≤ 29127 := valLev_pbytes_const h.2.2.1
      dsimp only [B_kem]
      exact ⟨le_trans h1 (le_trans (by decide : 14563 ≤ 29127) (le_max_left _ _)),
        le_trans h2 (le_max_right _ _),
        le_trans h3 (le_max_left _ _)⟩)
    hKemOpFit

/-! ### `AuCpaShortDom` Canonical Transfer & Tight (`33334`, `auCpaTightCapG`) Preservation -/

private theorem widenAeadDom_eval {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT
      (.prod (CanonComp.PBT a) (CanonComp.PBT b))))
    (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

theorem compQFit_canonAuthPTagQuery_aeadDom (W : CanonWidths) (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ)
    (hdom : AuCpaAeadDom t (e.eval ρ)) :
    compQFit A AuCpaAeadDom
      (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') t e) ρ := by
  rcases t with t | t
  · cases t <;> exact trivial
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact trivial
    | spqrInitSend p c =>
        simp only [canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact trivial
        · exact ⟨trivial, fun _ _ => trivial⟩
    | spqrInitRecv p c =>
        simp only [canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact trivial
        · exact ⟨trivial, fun _ _ => trivial⟩
    | aeadEnc a m c =>
        simp only [canonAuthPTagQuery]
        split_ifs with hc
        · subst hc
          change AuCpaAeadDom (.inr (.aeadEnc W.encA W.encM W.encC)) ((widenAeadDom a m W.encA W.encM e).eval ρ)
          rw [widenAeadDom_eval ht.1 ht.2.1]; exact hdom
        · refine ⟨?_, fun _ _ => trivial⟩
          change AuCpaAeadDom (.inr (.aeadEnc W.encA W.encM W.encC)) ((widenAeadDom a m W.encA W.encM e).eval ρ)
          rw [widenAeadDom_eval ht.1 ht.2.1]; exact hdom
    | aeadDec a c m =>
        simp only [canonAuthPTagQuery]
        split_ifs with hm
        · subst hm
          change AuCpaAeadDom (.inr (.aeadDec W.decA W.decC W.decM)) ((widenAeadDom a c W.decA W.decC e).eval ρ)
          rw [widenAeadDom_eval ht.1 ht.2.1]; exact hdom
        · refine ⟨?_, fun _ _ => trivial⟩
          change AuCpaAeadDom (.inr (.aeadDec W.decA W.decC W.decM)) ((widenAeadDom a c W.decA W.decC e).eval ρ)
          rw [widenAeadDom_eval ht.1 ht.2.1]; exact hdom

theorem compQFit_canonPrimReSamp_aeadDom (W : CanonWidths) {w : Nat} (hw : 0 < w)
    (capG : AuthPTag → Nat)
    (hcap : ∀ t, AuthPTagInRange W t → capG (canonAuthPTag W t) ≤ capG t)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hR : QueriesIn (AuthPTagInRange W) c) (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthPrimAnsBridge capG) AuCpaAeadDom c ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw)) capG)
      AuCpaAeadDom (reSampC (pqBaseSampFn w hw) (canonAuthPrimC W c)) ρ := by
  rw [nativeAnsAG_reSamp_eq]
  refine (compQFit_reSampC_iff (I := pqAuthPrimIface) (pqBaseSampFn w hw) (pqBaseSampFn_support_eq w hw)
    (nativeAnsAG pqAuthPrimAnsBridge capG) AuCpaAeadDom (canonAuthPrimC W c) ρ).mpr ?_
  unfold canonAuthPrimC
  exact compQFit_mapQueryComp_in
    (fun g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g => AuthPTagInRange W g ∧
      CanonGuardOK W (nativeAnsAG pqAuthPrimAnsBridge capG) (nativeAnsAG pqAuthPrimAnsBridge capG) g)
    (nativeAnsAG pqAuthPrimAnsBridge capG) (nativeAnsAG pqAuthPrimAnsBridge capG)
    AuCpaAeadDom AuCpaAeadDom
    (fun g hg e => canonAuthPTagQuery_gsupp_prim W _ _ g hg.1 hg.2 e)
    (fun g hg e ρ' hdom => compQFit_canonAuthPTagQuery_aeadDom W _ g hg.1 e ρ' hdom)
    c (QueriesIn.mono (fun g hg => ⟨hg, canonGuardOK_nativeAnsAG W capG capG g (hcap g hg)⟩) c hR) ρ hq

private theorem compQFit_and_shortDom {w : Nat} {hw : 0 < w}
    {A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw))}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t) (ρ : Env Γ)
    (h1 : compQFit A (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c ρ)
    (h2 : compQFit A AuCpaAeadDom c ρ) :
    compQFit A AuCpaShortDom c ρ := by
  have hAnd : ∀ {Γ'} {t'} (c' : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ' t')
      (ρ' : Env Γ'),
      compQFit A (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c' ρ' →
      compQFit A AuCpaAeadDom c' ρ' →
      compQFit A (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuCpaAeadDom g x) c' ρ' := by
    intro Γ' t' c'
    induction c' with
    | ret _ | sample _ _ => intros; trivial
    | query g e => intro ρ' a b; exact ⟨a, b⟩
    | bind c1 k1 ih1 ih2 =>
        intro ρ' a b
        exact ⟨ih1 ρ' a.1 b.1, fun x hx => ih2 (.cons x ρ') (a.2 x hx) (b.2 x hx)⟩
    | ite b1 c1 d1 ih1 ih2 =>
        intro ρ' a b
        dsimp only [compQFit] at a b ⊢
        split_ifs at a b ⊢ <;> [exact ih1 ρ' a b; exact ih2 ρ' a b]
    | caseOpt e1 n1 s1 ih1 ih2 =>
        intro ρ' a b
        dsimp only [compQFit] at a b ⊢
        rcases he : e1.eval ρ' with _ | x <;> simp only [he] at a b ⊢
        · exact ih1 ρ' a b
        · exact ih2 _ a b
    | caseSum e1 l1 r1 ih1 ih2 =>
        intro ρ' a b
        dsimp only [compQFit] at a b ⊢
        rcases he : e1.eval ρ' with x | y <;> simp only [he] at a b ⊢
        · exact ih1 _ a b
        · exact ih2 _ a b
    | iter K e1 body ih =>
        intro ρ' a b j hj z hz; exact ih _ (a j hj z hz) (b j hj z hz)
    | findM K l1 p1 ih | anyM K l1 p1 ih | mapM K l1 p1 ih | consumeFirstM K l1 p1 _ ih =>
        intro ρ' a b x hx; exact ih _ (a x hx) (b x hx)
    | foldM K l1 z1 f1 ih =>
        intro ρ' a b j hj x hx acc hacc; exact ih _ (a j hj x hx acc hacc) (b j hj x hx acc hacc)
  refine AuthCoreKReach.compQFit_mono A
    (fun g x ⟨hd, ha⟩ => ?_) c ρ (hAnd c ρ h1 h2)
  rcases g with t0 | t0
  · trivial
  · cases t0 with
    | spqrInitSend _ _ => exact hd
    | spqrInitRecv _ _ =>
        have h17 : (2 : Nat) ^ 17 = 131072 := by decide
        exact ⟨le_trans hd.1 (by decide : 32 ≤ 14563), h17 ▸ hd.2⟩
    | aeadEnc _ _ _ | aeadDec _ _ _ => exact ha
    | _ => trivial

/-- Tight `init`: `compQFit AuCpaShortDom` + `CpaTightStInv` at `k = 1` when `n ≤ 2 ^ 20`. -/
theorem canonAuCpa_tightInit {S : Setup} {b : QueryBudget} {w n : Nat}
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A AuCpaShortDom
      (canonAuCpaR2 S b w hw0).init (.cons () .nil) ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).init (.cons () .nil)),
      CpaTightStInv S b n 1 v.2 := by
  intro hw0 A
  have h17 : n / 9 ≤ 131072 := by omega
  have hraw := cpaInit_raw_step hSide (Or.inr ⟨rfl, rfl, rfl⟩)
  have hq1 := canonAuCpaR2_compQFit_init S b hw0 auCpaTightCapG auCpaTightCapG
    (fun t _ => auCpaTightCapG_canon_le t) (2 ^ 17) (2 ^ 17) (2 ^ 17)
  have hq2 := compQFit_canonPrimReSamp_aeadDom tightWidths hw0 auCpaTightCapG
    (fun t _ => auCpaTightCapG_canon_le t) _ (cpaH_inRange S b).init (.cons () .nil)
    (hraw.2.2.1 rfl h17)
  refine ⟨compQFit_and_shortDom _ _ hq1 hq2, fun v hv => ?_⟩
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths auCpaTightCapG auCpaTightCapG_canon_le _ (cpaH_inRange S b).init (.cons () .nil) hv
  have hout := hraw.2.2.2 v hv_raw
  have hro := (cpaKindInitC_ok (nativeAnsAG pqAuthPrimAnsBridge auCpaTightCapG)
    (n / 9) (n / 9) (n / 9) (cpaLKey n) S b).2 v hv_raw
  exact ⟨hout.1.2, hout.2.2, hro.mono le_rfl (Nat.zero_le _) (Nat.zero_le _)⟩

/-- Tight `handlePre`: `compQFit AuCpaShortDom` + `CpaTightStInv` / `CpaTightPauseInv` (`n ≤ 2 ^ 20`). -/
theorem canonAuCpa_tightPre {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hs : CpaTightStInv S b n k s) (hn : ((authGame S).encQ q).length ≤ n) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG
    let ρ := Env.cons s (.cons ((authCodec S).qenc q) .nil)
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A AuCpaShortDom
      (canonAuCpaR2 S b w hw0).handlePre ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).handlePre ρ),
      Sum.elim (fun u => CpaTightStInv S b n (k + 1) u.2)
               (fun p => CpaTightPauseInv S b n (k + 1) p.2.1 p.2.2) v := by
  intro hw0 A ρ
  have h17 : n / 9 ≤ 2 ^ 17 := by omega
  have hraw := cpaHandlePre_raw_step hSide hk (Or.inr ⟨rfl, rfl, rfl⟩) s q hs.lev hs.ln hn
  obtain ⟨hLe, hLd, hLrt⟩ := cpaTightLKey_bounds n
  have hqS := cpaQueryShort_mono h17 (le_max_right 87411 (n / 9)) (cpaQueryShort_of_encQ q hn)
  have hq1 := canonAuCpaR2_compQFit_handlePre S b hw0 auCpaTightCapG auCpaTightCapG
    (fun t _ => auCpaTightCapG_canon_le t) (2 ^ 17) (2 ^ 17) (2 ^ 17) (cpaLKey n) k
    (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) hLe hLd hLrt s q hs.ro hqS
  have hq2 := compQFit_canonPrimReSamp_aeadDom tightWidths hw0 auCpaTightCapG
    (fun t _ => auCpaTightCapG_canon_le t) _ (cpaH_inRange S b).handlePre ρ
    (hraw.2.2.1 rfl (by omega))
  refine ⟨compQFit_and_shortDom _ _ hq1 hq2, fun v hv => ?_⟩
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths auCpaTightCapG auCpaTightCapG_canon_le _ (cpaH_inRange S b).handlePre ρ hv
  have hout := hraw.2.2.2 v hv_raw
  have hro := (cpaKindHandlePreC_ok auCpaTightCapG (2 ^ 17) (2 ^ 17) (2 ^ 17)
    (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) S
    (AuthKindFuels.ofBudget S b) hLe hLd hLrt s q hs.ro hqS).2 v hv_raw
  cases v with
  | inl u => exact ⟨hout.1.2, hout.2.1.2, hro⟩
  | inr p =>
      exact ⟨⟨hout.1.2.2, hout.2.1.2.2,
          hro.2.mono le_rfl (Nat.le_succ k) (cpaAvlHStep_mono _ (Nat.le_succ k))⟩,
        hout.1.2.1, hout.2.1.2.1, hro.1, hout.2.2⟩

private theorem tightRes_raw {w : Nat} (hw0 : 0 < w)
    (Γ : List (Ty pqAtomicSig)) (t : Ty pqAtomicSig)
    (P : t.denote → Prop)
    (cRaw : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hR : QueriesIn (AuthPTagInRange tightWidths) cRaw)
    (ρRaw : Env Γ)
    (hDom : compQFit (authPrimAnsAG auCpaTightCapG) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      cRaw ρRaw)
    (hAe : compQFit (nativeAnsAG pqAuthPrimAnsBridge auCpaTightCapG) AuCpaAeadDom cRaw ρRaw)
    (hPost : ∀ v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge auCpaTightCapG)
      (wireEval cRaw ρRaw), P v) :
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG
    let cRes := reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A AuCpaShortDom cRes ρRaw ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval cRes ρRaw), P v := by
  intro A cRes
  have hq1 : compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cRes ρRaw := by
    dsimp only [A]
    rw [nativeAnsAG_reSamp_eq]
    exact AuthCanonDomShort.compQFit_canonPrimReSamp_authDomShortG
      tightWidths hw0 auCpaTightCapG auCpaTightCapG (fun t0 _ => auCpaTightCapG_canon_le t0)
      (2 ^ 17) (2 ^ 17) (2 ^ 17) cRaw hR ρRaw hDom
  have hq2 := compQFit_canonPrimReSamp_aeadDom tightWidths hw0 auCpaTightCapG
    (fun t0 _ => auCpaTightCapG_canon_le t0) cRaw hR ρRaw hAe
  refine ⟨compQFit_and_shortDom cRes ρRaw hq1 hq2, fun v hv => hPost v ?_⟩
  exact gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths auCpaTightCapG auCpaTightCapG_canon_le cRaw hR ρRaw hv

private theorem tightRes_gen (S : Setup) (b : QueryBudget) (w n k : Nat)
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20)
    (cRaw : Comp pqAtomicOps pqAuthPrimIface
      [.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, embedTy cpaPayloadTy,
        .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (hR : QueriesIn (AuthPTagInRange tightWidths) cRaw)
    (hStep : ∀ (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes),
      ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 33334) s →
      NatLN (cpaNStep b n k) cpaFullStTy s →
      ValLev 0 0 0 (n / 9) (authNIO n / 9) (embedTy cpaPayloadTy) (auCpaPayShp 33334) pv →
      NatLN (cpaNStep b n k) (embedTy cpaPayloadTy) pv →
      cpaYOKLen S hSide.1 n y →
      let A := nativeAnsAG pqAuthPrimAnsBridge auCpaTightCapG
      compFitsW w sEnc A cRaw (.cons s (.cons pv (.cons y .nil))) ∧
      compQFit A (AuthPTagArgLen (2000000 + 2 * (n / 9)))
        cRaw (.cons s (.cons pv (.cons y .nil))) ∧
      (true = true → n / 9 ≤ 131072 →
        compQFit A AuCpaAeadDom cRaw (.cons s (.cons pv (.cons y .nil)))) ∧
      ∀ v ∈ gsupp pqAuthPrimIface A (wireEval cRaw (.cons s (.cons pv (.cons y .nil)))),
        ValLev 0 0 0 (n / 9) (authNIO n / 9) cpaPostOutTy (auCpaPostOutShp 33334) v ∧
        NatLN (cpaNStep b n (k + 1)) cpaPostOutTy v)
    (hOk : ∀ (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
      (pl : (embedTy cpaPayloadTy).denote) (y : (Ty.opt (PB authMaxWireLen)).denote),
      CpaRoBothInv (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) s →
      CpaPayloadRoOk (cpaLKey n) pl →
      compQFit (authPrimAnsAG auCpaTightCapG) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        cRaw (.cons s (.cons pl (.cons y .nil))) ∧
      ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG auCpaTightCapG)
          (wireEval cRaw (.cons s (.cons pl (.cons y .nil)))),
        CpaRoBothInv (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) out.2)
    (s : cpaFullStTy.denote)
    (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hp : CpaTightPauseInv S b n k pv s) (hy : cpaYOKLen S hSide.1 n y) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG
    let ρ0 : Env [cpaFullStTy, embedTy cpaPayloadTy, .opt (PB authMaxWireLen)] :=
      .cons s (.cons pv (.cons y .nil))
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A AuCpaShortDom
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) ρ0 ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) ρ0),
      CpaTightStInv S b n (k + 1) v.2 := by
  have hraw := hStep s pv y hp.st.lev hp.st.ln hp.pv_lev hp.pv_ln hy
  have hok := hOk s pv y hp.st.ro hp.pv_ro
  exact tightRes_raw (cpa_hw0 hSide.1)
    [cpaFullStTy, embedTy cpaPayloadTy, .opt (PB authMaxWireLen)]
    (.prod (authCodec S).R cpaFullStTy)
    (fun v => CpaTightStInv S b n (k + 1) v.2)
    cRaw hR (.cons s (.cons pv (.cons y .nil)))
    hok.1 (hraw.2.2.1 rfl (by omega))
    (fun v hv_raw =>
      ⟨(hraw.2.2.2 v hv_raw).1.2, (hraw.2.2.2 v hv_raw).2.2,
        (hok.2 v hv_raw).mono le_rfl (Nat.le_succ k) (cpaAvlHStep_mono _ (Nat.le_succ k))⟩)

/-- Tight `resume`: `compQFit AuCpaShortDom` + `CpaTightStInv (k + 1)` (`n ≤ 2 ^ 20`). -/
theorem canonAuCpa_tightRes {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote)
    (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hp : CpaTightPauseInv S b n k pv s) (hy : cpaYOKLen S hSide.1 n y) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG
    let ρ := Env.cons s (.cons pv (.cons y .nil))
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A AuCpaShortDom
      (canonAuCpaR2 S b w hw0).resume ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).resume ρ),
      CpaTightStInv S b n (k + 1) v.2 := by
  revert s pv y hp hy
  phase_kernel_exact
    (tightRes_gen S b w n k hSide hn20 (cpaKindResumeC S) (cpaKindResume_inRange S b)
      (cpaResume_raw_step hSide hk (Or.inr ⟨rfl, rfl, rfl⟩))
      (cpaKindResumeC_ok (authPrimAnsAG auCpaTightCapG) (2 ^ 17) (2 ^ 17) (2 ^ 17) (cpaLKey n) k
        (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) S))

/-- Tight `handlePost`: `compQFit AuCpaShortDom` + `CpaTightStInv (k + 1)` (`n ≤ 2 ^ 20`). -/
theorem canonAuCpa_tightPost {S : Setup} {b : QueryBudget} {w n k : Nat}
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hs : CpaTightStInv S b n k s) (hn : ((authGame S).encQ q).length ≤ n) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG
    let ρ := Env.cons s (.cons ((authCodec S).qenc q) .nil)
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A AuCpaShortDom
      (canonAuCpaR2 S b w hw0).handlePost ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).handlePost ρ),
      CpaTightStInv S b n (k + 1) v.2 := by
  intro hw0 A ρ
  have h17 : n / 9 ≤ 2 ^ 17 := by omega
  have hraw := cpaHandlePost_raw_step hSide hk (Or.inr ⟨rfl, rfl, rfl⟩) s q hs.lev hs.ln hn
  obtain ⟨hLe, hLd, hLrt⟩ := cpaTightLKey_bounds n
  have hqS := cpaQueryShort_mono h17 (le_max_right 87411 (n / 9)) (cpaQueryShort_of_encQ q hn)
  have hq1 := canonAuCpaR2_compQFit_handlePost S b hw0 auCpaTightCapG auCpaTightCapG
    (fun t _ => auCpaTightCapG_canon_le t) (2 ^ 17) (2 ^ 17) (2 ^ 17) (cpaLKey n) k
    (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) hLe hLd hLrt s q hs.ro hqS
  have hq2 := compQFit_canonPrimReSamp_aeadDom tightWidths hw0 auCpaTightCapG
    (fun t _ => auCpaTightCapG_canon_le t) _ (cpaH_inRange S b).handlePost ρ
    (hraw.2.2.1 rfl (by omega))
  refine ⟨compQFit_and_shortDom _ _ hq1 hq2, fun v hv => ?_⟩
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) (pqBaseSampFn_sub w hw0)
    tightWidths auCpaTightCapG auCpaTightCapG_canon_le _ (cpaH_inRange S b).handlePost ρ hv
  have hout := hraw.2.2.2 v hv_raw
  have hro := (cpaKindHandlePostC_ok auCpaTightCapG (2 ^ 17) (2 ^ 17) (2 ^ 17)
    (cpaLKey n) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) S
    (AuthKindFuels.ofBudget S b) hLe hLd hLrt s q hs.ro hqS).2 v hv_raw
  exact ⟨hout.1.2, hout.2.2, hro⟩

/-! ### `NoDhSecretsAuth` on `canonAuCpaR2` (`handlePre`, `resume`, `handlePost`) -/

private theorem authPTag_cod_noDh (g : AuthPTag) :
    containsDhSecretsB g.cod = false := by
  rcases g with t | t <;> cases t <;> rfl

theorem canonAuCpa_pre_noDhSecrets (S : Setup) (b : QueryBudget) (w : Nat) (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : (canonAuCpaR2 S b w hw).σ.denote) (q : (authCodec S).Q.denote)
    (r : (authCodec S).R.denote) (s' : (canonAuCpaR2 S b w hw).σ.denote)
    (hv : Sum.inl (r, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuCpaR2 S b w hw).handlePre (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth r := by
  let J := reSampI pqAuthPrimIface (pqBaseSampFn w hw)
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ (by kernel_rfl) s,
     avoidsDhSecrets_of_not_contains _ (by kernel_rfl) q, trivial⟩
  have hB : compNoDhB (canonAuCpaR2 S b w hw).handlePre = true := by
    change compNoDhB (reSampC (pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (aeadCpa1KeyKindProgH S b).handlePre)) = true
    rw [compNoDhB_reSampC, canonAuthPrimC_compNoDhB]
    exact cpaH_noDh_handlePre S b
  have hAv := compNoDhB_sound (I := J) (fun s0 => by cases s0 <;> rfl)
    authPTag_cod_noDh A (canonAuCpaR2 S b w hw).handlePre (.cons s (.cons q .nil)) hEnv hB _ hv
  exact noDhSecretsAuth_of_avoidsDh r hAv.2.1

private theorem cpaProgH_σ_noDh (S : Setup) (b : QueryBudget) :
    containsDhSecretsB (aeadCpa1KeyKindProgH S b).σ = false := by kernel_rfl

private theorem cpaProgH_π_noDh (S : Setup) (b : QueryBudget) :
    containsDhSecretsB (aeadCpa1KeyKindProgH S b).π = false := by kernel_rfl

private theorem optWire_noDh :
    containsDhSecretsB (.opt (PB authMaxWireLen)) = false := by kernel_rfl

private theorem res_noDhSecrets_raw (S : Setup) {w : Nat} (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (σ π : Ty pqAtomicSig)
    (hσ : containsDhSecretsB σ = false) (hπ : containsDhSecretsB π = false)
    (cRaw : Comp pqAtomicOps pqAuthPrimIface
      [σ, π, .opt (PB authMaxWireLen)] (.prod (authCodec S).R σ))
    (hc : compNoDhB cRaw = true)
    (s : σ.denote) (pv : π.denote) (y : Option Bytes)
    (v : (authCodec S).R.denote × σ.denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths cRaw))
        (.cons s (.cons pv (.cons y .nil))))) :
    NoDhSecretsAuth v.1 := by
  let J := reSampI pqAuthPrimIface (pqBaseSampFn w hw)
  have hEnv : EnvAvoidsDh
      (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .opt (PB authMaxWireLen)]) :=
    ⟨avoidsDhSecrets_of_not_contains σ hσ s,
     avoidsDhSecrets_of_not_contains π hπ pv,
     avoidsDhSecrets_of_not_contains (.opt (PB authMaxWireLen)) optWire_noDh y, trivial⟩
  have hB : compNoDhB (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths cRaw)) = true := by
    rw [compNoDhB_reSampC, canonAuthPrimC_compNoDhB]; exact hc
  have hAv := compNoDhB_sound (I := J) (fun s0 => by cases s0 <;> rfl)
    authPTag_cod_noDh A (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths cRaw))
    (.cons s (.cons pv (.cons y .nil))) hEnv hB v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

theorem canonAuCpa_res_noDhSecrets (S : Setup) (b : QueryBudget) (w : Nat) (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : (canonAuCpaR2 S b w hw).σ.denote) (pv : (canonAuCpaR2 S b w hw).π.denote) (y : Option Bytes)
    (v : (authCodec S).R.denote × (canonAuCpaR2 S b w hw).σ.denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuCpaR2 S b w hw).resume (.cons s (.cons pv (.cons y .nil))))) :
    NoDhSecretsAuth v.1 := by
  revert s pv y v hv
  phase_kernel_exact
    (res_noDhSecrets_raw S hw A (aeadCpa1KeyKindProgH S b).σ (aeadCpa1KeyKindProgH S b).π
      (cpaProgH_σ_noDh S b) (cpaProgH_π_noDh S b)
      (aeadCpa1KeyKindProgH S b).resume (cpaH_noDh_resume S b))

theorem canonAuCpa_post_noDhSecrets (S : Setup) (b : QueryBudget) (w : Nat) (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : (canonAuCpaR2 S b w hw).σ.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × (canonAuCpaR2 S b w hw).σ.denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuCpaR2 S b w hw).handlePost (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  let J := reSampI pqAuthPrimIface (pqBaseSampFn w hw)
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ (by kernel_rfl) s,
     avoidsDhSecrets_of_not_contains _ (by kernel_rfl) q, trivial⟩
  have hB : compNoDhB (canonAuCpaR2 S b w hw).handlePost = true := by
    change compNoDhB (reSampC (pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (aeadCpa1KeyKindProgH S b).handlePost)) = true
    rw [compNoDhB_reSampC, canonAuthPrimC_compNoDhB]
    exact cpaH_noDh_handlePost S b
  have hAv := compNoDhB_sound (I := J) (fun s0 => by cases s0 <;> rfl)
    authPTag_cod_noDh A (canonAuCpaR2 S b w hw).handlePost (.cons s (.cons q .nil)) hEnv hB _ hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

/-! ### `CpaStateBnd` & `finish` `hst` Extractors from `CpaStInv` -/

/-- `CpaStInv` implies `CpaStateBnd 14563 29127 (cpaLKey n) (cpaLKey n)` for `cpa_xPre` / `cpa_xPost`. -/
theorem CpaStInv.toStateBnd {S : Setup} {b : QueryBudget} {n k : Nat}
    {s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote}
    (hs : CpaStInv S b n k s) :
    CpaStateBnd 14563 29127 (cpaLKey n) (cpaLKey n) s.1.1.2.2 s.2 where
  prin_ok e he := by
    have h := hs.lev.1.1.2.2.1.1.2.2.1 e he
    exact ⟨le_trans (valLev_pbytes_const (w0 := 32) h.2.1) (by decide : 32 ≤ 14563),
      valLev_pbytes_const (w0 := 32) h.2.2.1,
      le_trans (valLev_pbytes_const (w0 := 32) h.2.2.2.1) (by decide : 32 ≤ 14563),
      valLev_pbytes_const (w0 := 32) h.2.2.2.2.1⟩
  spk_ok e he := by
    have h := hs.lev.1.1.2.2.1.1.2.2.2.1 e he
    exact ⟨le_trans (valLev_pbytes_const (w0 := 32) h.2.1) (by decide : 32 ≤ 14563),
      valLev_pbytes_const (w0 := 32) h.2.2.1,
      valLev_pbytes_const (w0 := 3168) h.2.2.2.2.1,
      valLev_pbytes_const (w0 := 1568) h.2.2.2.2.2.1⟩
  opk_ok e he := by
    have h := hs.lev.1.1.2.2.1.1.2.2.2.2.1 e he
    exact ⟨le_trans (valLev_pbytes_const (w0 := 32) h.2.1) (by decide : 32 ≤ 14563),
      valLev_pbytes_const (w0 := 32) h.2.2.1⟩
  ro_ok e he := by
    have hmem : e ∈ AuthCpaDomShort.prfRoList (projVal cpaStTy s.1.1).2.2.1.1 := by
      rw [projVal_cpaSt_fhst, projVal_fhst_base, ← prfRoList_projVal]; exact he
    have hr := hs.ro.ro_ok e hmem
    obtain ⟨hd1, hd2, hd3⟩ := hr.2
    exact ⟨hr.1, ⟨by omega, by omega, by omega⟩⟩
  root_ok e he := by
    have hmem : e ∈ AuthCpaDomShort.prfRootList (projVal cpaStTy s.1.1).2.2.1.1 := by
      rw [projVal_cpaSt_fhst, projVal_fhst_base, ← prfRootList_projVal]; exact he
    have hr := hs.ro.root_ok e hmem
    obtain ⟨hr1, hr2⟩ := hr.2.2
    have h32 : 32 ≤ cpaLKey n := by unfold cpaLKey; omega
    exact ⟨hr.1, hr.2.1, by omega, by omega⟩
  mkCache_ok e he := by
    have h := hs.lev.1.1.2.2.2.2.1 e he
    have hopt : Option.elim e.1.2 0 List.length ≤ max 14563 932068 := by
      have h2 := h.1.2
      generalize e.1.2 = o at h2 ⊢
      rcases o with _ | bs
      · simp
      · exact le_trans (valLev_pbytes_const (w0 := 32) h2) (le_max_right _ _)
    exact ⟨hopt, valLev_pbytes_const (w0 := 32) h.2.2.1, valLev_pbytes_const (w0 := 32) h.2.2.2.1,
      valLev_pbytes_const (w0 := 16) h.2.2.2.2⟩
  sh_ok p hp := by
    have h := hs.lev.2 p hp
    have hd := hs.ro.sh_ok (projVal _ p)
      (List.mem_map_of_mem (f := projVal _) hp)
    obtain ⟨hd1, hd2, hd3⟩ := hd
    have hdr : AuthCoreKReach.DrKeyLe32 p.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
      change p.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.length ≤ 32 at hd1
      change p.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1.length ≤ 32 at hd2
      change p.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.length ≤ 32 at hd3
      exact ⟨hd1, hd2, hd3⟩
    have hsp : Option.elim p.1.2.2.2.2.2.2.2.2.2.1 0 List.length ≤ max 14563 932068 := by
      have h2 := h.1.2.2.2.2.2.2.2.2.2.1
      generalize p.1.2.2.2.2.2.2.2.2.2.1 = o at h2 ⊢
      rcases o with _ | bs
      · simp
      · exact le_trans (valLev_pbytes_const (w0 := 32) h2) (le_max_right _ _)
    exact ⟨valLev_pbytes_const (w0 := 32) h.1.2.1,
      valLev_pbytes_const (w0 := 32) h.1.2.2.2.2.2.1,
      valLev_pbytes_const (w0 := 1568) h.1.2.2.2.2.2.2.2.1,
      valLev_pbytes_const (w0 := 32) h.1.2.2.2.2.2.2.2.2.1,
      hsp, hdr,
      valLev_pbytes_const (w0 := 32) h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      valLev_pbytes_const (w0 := 32) h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      valLev_pbytes_const (w0 := 32) h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      valLev_pbytes_const (w0 := 32) h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      le_trans (valLev_pbytes_const (w0 := 32) h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide : 32 ≤ 14563),
      le_trans (valLev_pbytes_const (w0 := 32) h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide : 32 ≤ 14563),
      le_trans (valLev_pbytes_const (w0 := 16) h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (by decide : 16 ≤ 14563)⟩

/-- `finish` `hst` byte-length extractors from `CpaStInv` (including constant `rRec.2.2.1 ≤ 29127`). -/
theorem CpaStInv.finHstBounds {S : Setup} {b : QueryBudget} {w n k : Nat} (hw : 64 ≤ w)
    {s : cpaFullStTy.denote}
    (hs : CpaStInv S b n k s) :
    let hst := cpaStateHst S b (cpa_hw0 hw) s
    (∀ p ∈ hst.1.2.2.1, p.2.2.1.length ≤ 14563) ∧
    (∀ sb ∈ hst.1.2.2.2.1, sb.2.2.1.length ≤ 14563 ∧ sb.2.2.2.2.2.1.length ≤ 29127) ∧
    (∀ o ∈ hst.1.2.2.2.2.1, o.2.2.1.length ≤ 14563) ∧
    (∀ se ∈ hst.1.2.2.2.2.2.1, se.2.2.2.2.2.2.2.2.1.length ≤ 32) ∧
    (∀ r ∈ hst.2.1, r.2.2.2.length ≤ 29127 ∧ r.2.2.1.length ≤ 29127 ∧ r.2.1.length ≤ n / 9) ∧
    (∀ r ∈ hst.2.2.1, r.2.2.1.length ≤ 29127) := by
  intro hst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact valLev_pbytes_const (w0 := 32) (hs.lev.1.1.2.2.1.1.2.2.1 p hp).2.2.1
  · intro sb hsb
    have h := hs.lev.1.1.2.2.1.1.2.2.2.1 sb hsb
    exact ⟨valLev_pbytes_const (w0 := 32) h.2.2.1, valLev_pbytes_const (w0 := 1568) h.2.2.2.2.2.1⟩
  · intro o ho
    exact valLev_pbytes_const (w0 := 32) (hs.lev.1.1.2.2.1.1.2.2.2.2.1 o ho).2.2.1
  · intro se hse
    exact valLev_pbytes_const (w0 := 32) (hs.lev.1.1.2.2.1.1.2.2.2.2.2.1 se hse).2.2.2.2.2.2.2.2.1
  · intro r hr
    have h := hs.lev.1.1.2.2.1.2.1 r hr
    have hpk : r.2.1.length ≤ n / 9 := by
      have hp' : r.2.1.length ≤ gInB.eval 0 0 0 (n / 9) (authNIO n / 9) := h.2.1
      simpa [gInB, BLen.eval] using hp'
    exact ⟨valLev_pbytes_const (w0 := 32) h.2.2.2, valLev_pbytes_const (w0 := 1568) h.2.2.1, hpk⟩
  · intro r hr
    exact valLev_pbytes_const (w0 := 1568) (hs.lev.1.1.2.2.1.2.2.1 r hr).2.2.1

end PhaseFitsAndInvariants

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaPhaseFits
