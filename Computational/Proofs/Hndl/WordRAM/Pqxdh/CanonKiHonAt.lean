/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.TransducerLink1

/-!
# Hybrid Classical Answer-Budget Bounds, Tight `sig`/`gdh` Linkers, & 32-Byte Honest `shcr` Shapes (`CanonKiHonAt`)

Untrusted, proof-side only (`std3` axioms only). Bridges the per-query HNDL answer
budget `hndlKeyIndAnsBudget S b n` to all three classical hybrid reductions (`sig`, `gdh`, `shcr`)
at `nIO = keyIndNIO n` without modifying any existing file under `Computational/Proofs/WordRAM/**`:

1. **`hybridShcrAnsBudget S` & 15-instruction fallback `hybridAnsCapFallbackCode` (§1):**
   Defines `hybridShcrAnsBudget S` (`2 ^ 15` on `.genSPK`, `.initiateOPK`, `.initiateNoOPK`,
   `2 ^ 10` elsewhere), proves `hybridShcrAnsBudget S q ≤ hndlKeyIndAnsBudget S b n q` and
   `≤ n`, exports prefix-free query-tag bitmask classification `keyIndQuery_hybridMasks` (shared
   with `ClampResp.lean`), and certifies `hybridAnsCapFallbackCode` (`FallbackSpecAt`, `15`
   instructions, `≤ 15` steps, `≤ 4096` bits).
2. **`SmallTagKeyIndResp` & `keyIndRespShort_encode_len_le_hybrid` (§2):**
   Proves that any `KeyIndRespShort` response whose tag avoids `.bundleResp` / `.hdrResp` /
   `.initUnfreshResp` on small queries encodes in `≤ hybridShcrAnsBudget S q` bits (`≤ 877 ≤ 2 ^ 10`
   on small queries; `≤ 18,000 ≤ 2 ^ 15` on `.genSPK` / `.initiate*`).
3. **O(1)-skipping syntactic response-tag checker `compSmallB` (§3):**
   Skips every expression/sub-computation whose return type does not contain `keyIndRT`, certifying
   in milliseconds that all 11 small-query arms of `canonKiTSigR`, `canonKiTGdhR`, and
   `canonKiShcrHR2.{handlePre, handlePost}` satisfy `SmallTagKeyIndResp`, and that
   `canonKiShcrHR2.handlePre` pauses (`.inr`) only on `.initiateOPK` / `.initiateNoOPK`.
4. **Tight `2 ^ 27` hybrid `sig` & `gdh` native linkers (§4):**
   Upgrades `keyIndSigCHT_closed` / `keyIndGdhCHT_closed` + `kiTSig_phaseFacts_closed` /
   `kiTGdh_phaseFacts_closed` to `HndlRAMHandleChainHonestResp ... (hybridShcrAnsBudget S)`, and
   exports `hybrid_sig_link_tight` / `hybrid_gdh_link_tight` via `Link1.hndlLink1_core_tight` at
   `maxAns := n`, `nIO := keyIndNIO n`, `D_tight := 2 ^ 27`.
5. **32-byte honest `shcr` shape certification (`kiShcr_honestStep32_at`, §5):**
   Refines `PqCanonKiShcrCerts` from 64-byte to 32-byte honest key shapes (`stShpHon32`,
   `respBShp32`, `kiHonestQOut32`), proving `KeyIndRespShort r` and
   `(BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ hybridShcrAnsBudget S t` for
   `handlePre` continue, `resume`, and `handlePost` under `KiHonPull hw0`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameAdvRAMWithinAt GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt TransducerWireSpec ansBudgetSum evalRAMPhase natFieldBits natToBits packBits
  ramInstrBits ramRunPhase ramWireMax restrictAnsAt routeUnifAssoc specAnsAt stepFuel supportAnsAt
  unpackWords wordsFor)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface PB PU32 PTag Ty Var
  bundleT dhSecretsT drKeyT hdrT keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface
  pqSigAndDdhIface sidT)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign
  GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KeyIndAdversary KeyIndQuery KeyIndResponse
  Primitives QueryBudget Setup SigQuery gapDhOracleSpec gapDhWithSignExp gapSigEufCmaExp
  gdhPrimQueryBudget gdhQueryBudget isDdhChalQuery isPrimQuery isSigChalQuery keyIndSpec
  primImpl primSpec sampleRandom64 sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit
  shcrWire sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (GapDhNativeRAMWithin GapSigNativeRAMWithin
  SpqrOutBounded pqxdhAddrBudget pqxdhDescH pqxdhTimeH primAnsBudget ramWireMin sigAndDdhAnsBudget)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound hndlKeyIndAnsBudget)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_prod)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedTy exprRename mapComp
  projVal projVal_embedVal tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (gdh1KeyActiveKindStateTy gdhKindRoArm sig1KeyActiveKindStTy sigKindRoArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (gdh1KeyKindHandleCH shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   sig1KeyKindHandleCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE atomicRNoneE dispatchKeyIndQ emptyRoAvlE finPairToNatE finTripleToNatE initPayToNatE
   keyIndCoreFuels ren2 ren3 ren4 ren5 roAvlTy roShadowQueryC runAt2 runAt3 runAt4 runAt5
   shcrActiveGenSpkLeg shcrCorruptLeg shcrGenOpkLeg shcrInitPrin1KeyLeg shcrKindStTy shcrLiftLegArmK
   shcrRegKeyLeg shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK shcrRoListAtomicE
   shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAccArmPostKH shcrInitArmPostKH shcrInitArmPreKH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (answersFitAt_sum encode_bool_len
  encode_bytes_len primImpl_shortAnsAt shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  sigAndDdh_stateless_shortAnsAt sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (keyInd_gdh_rawStats
  keyInd_sig_rawStats)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK CompHooks DXRes
  EnvBShp EnvBShpOK FuelPoly LoopCapTag OpHook compLoopCaps evalCompDXG evalExprDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkOpH_ok capShp
  sampleIndex_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (BShp.le_ok CapsOK CompHooksOK
  evalCompDXG_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit (wireEval_clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX (GdhStepStateShort
  canonKiTGdh_handle_short)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed (keyIndCanonExecHypsT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (canonKeyIndHeadlineRedsT
  canonKeyIndHeadlineRedsT_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG canonKiTSigNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX (canonKiTSig_handle_short
  canonKiTSig_init_short_any kiTComp_gsupp_eq_kiTSupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore (SigStateShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT (canonKiTGdh_init_short_any
  kiTGdhCloseInv kiTGdh_phaseFacts_closed kiTSigCloseInv kiTSig_phaseFacts_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT
  (sigDdhAnsHonest_to_keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon (BundleValShort DrKeyShort
  HdrValShort KeyIndRespShort LegacyRespShort keyIndResp_encode_len_le_18000
  kiTSupp_dispatchKeyIndQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (kiTComp kiTSupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_20_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampPhase1 clampPhase3
  pqPrimToAuthC_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (gdhIn_fit sigDdhAnsHonest_shortAnsAt
  sigIn_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose (keyIndGdhCHT_closed
  keyIndSigCHT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (L_ki bShpOK_bytesBot_of_leafLen
  canonX_compRename canonX_eq_canonAuthPrimC init_roAvl_bShpOK init_shcrSt_bShpOK isKiCapTag
  keyIndQ_respLeaf116508 mem_gsupp_bind_inv_ki mem_gsupp_pure_ki pqPrimToAuthC_compRename
  supportWhere_reSampC_sub_gsupp_hon wireEval_canonX_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (accArmPost2G bytesBot canonX
  csAccPost csInitPost csInitPre csResume eraseLoopsC eraseLoopsC_canonX eraseLoopsC_compRename
  eraseLoopsC_pqPrimToAuthC eraseLoopsE erase_accArmPost2G erase_initArmPost2G erase_initArmPre2G
  erase_resume2G erase_roArm2G evalCompDXG_eraseLoopsC initArmPost2G initArmPre2G kiHonestSiteD
  kiPauseShp kiRTy kiRawHonestAns kiS0 kiShcrStShp resume2G roArm2G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_hw0 queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps RespLeaf
  gsupp_canonKiPrim_subset kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res
  shcrKH_clampPhase1_inRange wireEval_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal (KiHonPull)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (canonKiShcrHR2_post_eq
  canonKiShcrHR2_pre_eq canonKiShcrHR2_res_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (evalRAMPhase_honest_of_phaseOKG_iso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped clampBudget
  gdhPrimQueryBudget_clampBudget gdhQueryBudget_clampBudget keyIndAdvOK_clampBudget
  keyIndBudgetClamped_clampBudget keyIndKindCounts_clampBudget pqxdhRAMTimeSplit_clampBudget_ki
  res1ForAbstract_of_canonArm1 two_pow_18_le_keyIndNIO unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvOK RAMHandleLoopHonestResp Res1ForAbstract SigDdhAnsHonest SigInHonest UnboundedSide
  gdhChalPreds isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded keyIndNIO liftChalPred
  pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapInertInstr ValidCapTarget
  clsPredThreeRightSum exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false
  exec_branch_lt_true exec_const exec_jump exec_load exec_store linkRegs modeCapTotal
  modeNumClasses modeSpec_threeRightSum not_isProtectedCapReg_sys regCur regOne regOutLen
  regOutPtr regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne unpackWords_getElem
  unpackWords_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred natFieldBits_le_of_lt_pow
  ramExec)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  isQueryBoundP_routeUnifAssoc pqChalAnsBudget_eq_sigAndDdh primBaseImpl_liftTarget_inl_run
  primBaseImpl_liftTarget_inr_mem shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh
  shortAnsNonemptyAt_sum sigPkGen_honest_and_fit simulateQ_routeUnifAssoc_split
  simulateQ_stateful_capQ_eq_of_restrictAnsAt simulateQ_stateful_eq_of_honest
  unifAssocBridge_toQueryImpl x25519Base_pair_honest_and_fit)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (supportHonest)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlLinkGameCtx HndlRAMHandleChainHonestResp
  HndlRAMHandleLoopHonestResp HndlRes1 HndlTightCert1 hndlLink1_core_tight)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At (FallbackSpecAt)

/-! ## §1. `hybridShcrAnsBudget S`, Tag Bitmasks, & 15-Instruction Fallback (`hybridAnsCapFallbackCode`) -/

/-- Tight per-query answer-bit budget shared across all three classical hybrid reductions
(`sig`, `gdh`, `shcr`): `2 ^ 15` on `.genSPK` / `.initiateOPK` / `.initiateNoOPK` (bundles and
headers `≤ 18,000` bits), `2 ^ 10` on every other query (keys/statuses `≤ 877` bits). -/
@[expose] def hybridShcrAnsBudget (S : Setup) : KeyIndQuery S → ℕ
  | .genSPK _ _ | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => 2 ^ 15
  | _ => 2 ^ 10

theorem hybridShcrAnsBudget_le_hndl (S : Setup) (b : QueryBudget) (n : ℕ) (q : KeyIndQuery S) :
    hybridShcrAnsBudget S q ≤ hndlKeyIndAnsBudget S b n q := by
  cases q <;> dsimp [hybridShcrAnsBudget, hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega

theorem hybridShcrAnsBudget_le_n {S : Setup} {n : ℕ} (hn : ramWireMin ≤ n) (q : KeyIndQuery S) :
    hybridShcrAnsBudget S q ≤ n := by
  unfold ramWireMin at hn
  cases q <;> dsimp [hybridShcrAnsBudget] <;> omega

theorem hybridShcrAnsBudget_ge_1024 (S : Setup) (q : KeyIndQuery S) :
    2 ^ 10 ≤ hybridShcrAnsBudget S q := by
  cases q <;> dsimp [hybridShcrAnsBudget] <;> decide

theorem two_le_hybridShcrAnsBudget (S : Setup) (q : KeyIndQuery S) :
    2 ≤ hybridShcrAnsBudget S q :=
  le_trans (by decide) (hybridShcrAnsBudget_ge_1024 S q)

private theorem nat_and_eq_iff_testBit {x m v k : ℕ} (hm : m < 2 ^ k) (hv : v < 2 ^ k) :
    (x &&& m) = v ↔ ∀ i < k, (x.testBit i && m.testBit i) = v.testBit i := by
  constructor
  · intro h i _; rw [← h, Nat.testBit_and]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < k
    · exact h i hi
    · have hm0 : m.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      have hv0 : v.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hm0, hv0, Bool.and_false]

private theorem testBit_mem0_of_unpackWords {w len : ℕ} {mem : ℕ → ℕ} {stageBase : ℕ}
    {bs : List Bool} (hw : 8 ≤ w)
    (hUnp : unpackWords w mem stageBase len = bs)
    {k : ℕ} (hk8 : k < 8) (hkBs : k < bs.length) :
    (mem stageBase).testBit k = bs[k] := by
  have hLen : len = bs.length := by
    have hL := unpackWords_length (w := w) (by omega) mem stageBase len
    rw [hUnp] at hL; exact hL.symm
  have hkLen : k < len := hLen ▸ hkBs
  have hG := unpackWords_getElem (w := w) (by omega) mem stageBase len k hkLen
  have hDiv : k / w = 0 := Nat.div_eq_of_lt (by omega)
  have hMod : k % w = k := Nat.mod_eq_of_lt (by omega)
  rw [hDiv, hMod, Nat.add_zero] at hG
  have hIdx :
      (unpackWords w mem stageBase len)[k]'(by rw [unpackWords_length (by omega)]; exact hkLen) =
      bs[k] := by
    congr 1
  rw [← hG, hIdx]

private theorem enc_nat_val :
    enc (0 : ℕ) = [false, false] ∧
    enc (1 : ℕ) = [true, true, false, false] ∧
    enc (2 : ℕ) = [true, false, true, true, false, false] ∧
    enc (3 : ℕ) = [true, true, true, true, false, false] ∧
    enc (4 : ℕ) = [true, false, true, false, true, true, false, false] ∧
    enc (5 : ℕ) = [true, true, true, false, true, true, false, false] ∧
    enc (6 : ℕ) = [true, false, true, true, true, true, false, false] ∧
    enc (7 : ℕ) = [true, true, true, true, true, true, false, false] ∧
    enc (8 : ℕ) = [true, false, true, false, true, false, true, true, false, false] ∧
    enc (9 : ℕ) = [true, true, true, false, true, false, true, true, false, false] ∧
    enc (10 : ℕ) = [true, false, true, true, true, false, true, true, false, false] ∧
    enc (11 : ℕ) = [true, true, true, true, true, false, true, true, false, false] ∧
    enc (12 : ℕ) = [true, false, true, false, true, true, true, true, false, false] ∧
    enc (13 : ℕ) = [true, true, true, false, true, true, true, true, false, false] := by
  have h0 : natToBits 0 = [] := by simp [natToBits]
  have h1 : natToBits 1 = [true] := by simp [natToBits, h0]
  have h2 : natToBits 2 = [false, true] := by simp [natToBits, h1]
  have h3 : natToBits 3 = [true, true] := by simp [natToBits, h1]
  have h4 : natToBits 4 = [false, false, true] := by simp [natToBits, h2]
  have h5 : natToBits 5 = [true, false, true] := by simp [natToBits, h2]
  have h6 : natToBits 6 = [false, true, true] := by simp [natToBits, h3]
  have h7 : natToBits 7 = [true, true, true] := by simp [natToBits, h3]
  have h8 : natToBits 8 = [false, false, false, true] := by simp [natToBits, h4]
  have h9 : natToBits 9 = [true, false, false, true] := by simp [natToBits, h4]
  have h10 : natToBits 10 = [false, true, false, true] := by simp [natToBits, h5]
  have h11 : natToBits 11 = [true, true, false, true] := by simp [natToBits, h5]
  have h12 : natToBits 12 = [false, false, true, true] := by simp [natToBits, h6]
  have h13 : natToBits 13 = [true, false, true, true] := by simp [natToBits, h6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [enc, BitCodec.encode, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

/-- Prefix-free 8-bit tag classification of the first packed word `mem[base]` of any encoded
`KeyIndQuery S` (shared by `hybridAnsCapFallback_spec` and `ClampResp`):
* `w0 &&& 63 = 13` iff `.genSPK`
* `w0 &&& 253 = 53` iff `.initiateOPK` or `.initiateNoOPK` -/
theorem keyIndQuery_hybridMasks {S : Setup} {w len base : ℕ} {mem : ℕ → ℕ}
    (hw : 8 ≤ w) (gq : KeyIndQuery S)
    (hUnp : unpackWords w mem base len = BitCodec.encode gq) :
    let w0 := mem base
    match gq with
    | .genSPK _ _ => (w0 &&& 63) = 13
    | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) = 53
    | _ => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) ≠ 53 := by
  intro w0
  obtain ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13⟩ := enc_nat_val
  have hBit : ∀ (k : ℕ) (hk8 : k < 8) (hkBs : k < (BitCodec.encode gq).length),
      w0.testBit k = (BitCodec.encode gq)[k] :=
    fun k hk8 hkBs => testBit_mem0_of_unpackWords hw hUnp hk8 hkBs
  have hNeBit : ∀ (m v k : ℕ), (w0.testBit k && m.testBit k) ≠ v.testBit k → (w0 &&& m) ≠ v := by
    intro m v k hne heq
    apply hne; rw [← Nat.testBit_and, heq]
  have hPfxL : ∀ (pfx rest : List Bool), BitCodec.encode gq = pfx ++ rest →
      ∀ (k : ℕ) (hk8 : k < 8) (hkT : k < pfx.length), w0.testBit k = pfx[k] := by
    intro pfx rest hEq k hk8 hkT
    have hkBs : k < (BitCodec.encode gq).length := by rw [hEq, List.length_append]; omega
    rw [hBit k hk8 hkBs]; simp only [hEq, List.getElem_append_left hkT]
  cases gq with
  | initPrin u =>
      have hEq : BitCodec.encode (KeyIndQuery.initPrin (S := S) u) = [false, false] ++ enc u := by
        simp [BitCodec.encode, he0]
      have hb0 := hPfxL _ _ hEq 0 (by decide) (by decide)
      exact ⟨hNeBit 63 13 0 (by rw [hb0]; decide), hNeBit 253 53 0 (by rw [hb0]; decide)⟩
  | corruptIK u =>
      have hEq : BitCodec.encode (KeyIndQuery.corruptIK (S := S) u) = [true, true, false, false] ++ enc u := by
        simp [BitCodec.encode, he1]
      have hb2 := hPfxL _ _ hEq 2 (by decide) (by decide)
      exact ⟨hNeBit 63 13 2 (by rw [hb2]; decide), hNeBit 253 53 2 (by rw [hb2]; decide)⟩
  | genSPK u j =>
      have hEq : BitCodec.encode (KeyIndQuery.genSPK (S := S) u j) =
          [true, false, true, true, false, false] ++ (enc u ++ enc j) := by
        simp [BitCodec.encode, he2]
      rw [nat_and_eq_iff_testBit (k := 6) (by decide) (by decide)]
      intro i hi; interval_cases i <;> (rw [hPfxL _ _ hEq _ (by decide) (by decide)]; decide)
  | genOPK u j o =>
      have hEq : BitCodec.encode (KeyIndQuery.genOPK (S := S) u j o) =
          [true, true, true, true, false, false] ++ (enc u ++ enc j ++ enc o) := by
        simp [BitCodec.encode, List.append_assoc, he3]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      exact ⟨hNeBit 63 13 1 (by rw [hb1]; decide), hNeBit 253 53 4 (by rw [hb4]; decide)⟩
  | initiateOPK u i bu =>
      have hEq : BitCodec.encode (KeyIndQuery.initiateOPK (S := S) u i bu) =
          [true, false, true, false, true, true, false, false] ++ (enc u ++ enc i ++ enc bu) := by
        simp [BitCodec.encode, List.append_assoc, he4]
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      refine ⟨hNeBit 63 13 4 (by rw [hb4]; decide), ?_⟩
      rw [nat_and_eq_iff_testBit (k := 8) (by decide) (by decide)]
      intro k hk; interval_cases k <;> (rw [hPfxL _ _ hEq _ (by decide) (by decide)]; decide)
  | initiateNoOPK u i bu =>
      have hEq : BitCodec.encode (KeyIndQuery.initiateNoOPK (S := S) u i bu) =
          [true, true, true, false, true, true, false, false] ++ (enc u ++ enc i ++ enc bu) := by
        simp [BitCodec.encode, List.append_assoc, he5]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      refine ⟨hNeBit 63 13 1 (by rw [hb1]; decide), ?_⟩
      rw [nat_and_eq_iff_testBit (k := 8) (by decide) (by decide)]
      intro k hk; interval_cases k <;> (rw [hPfxL _ _ hEq _ (by decide) (by decide)]; decide)
  | acceptOPK k j o h =>
      have hEq : BitCodec.encode (KeyIndQuery.acceptOPK (S := S) k j o h) =
          [true, false, true, true, true, true, false, false] ++ (enc k ++ enc j ++ enc o ++ enc h) := by
        simp [BitCodec.encode, List.append_assoc, he6]
      have hb3 := hPfxL _ _ hEq 3 (by decide) (by decide)
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      exact ⟨hNeBit 63 13 4 (by rw [hb4]; decide), hNeBit 253 53 3 (by rw [hb3]; decide)⟩
  | acceptNoOPK k j l h =>
      have hEq : BitCodec.encode (KeyIndQuery.acceptNoOPK (S := S) k j l h) =
          [true, true, true, true, true, true, false, false] ++ (enc k ++ enc j ++ enc l ++ enc h) := by
        simp [BitCodec.encode, List.append_assoc, he7]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb3 := hPfxL _ _ hEq 3 (by decide) (by decide)
      exact ⟨hNeBit 63 13 1 (by rw [hb1]; decide), hNeBit 253 53 3 (by rw [hb3]; decide)⟩
  | testSession sid =>
      have hEq : BitCodec.encode (KeyIndQuery.testSession (S := S) sid) =
          [true, false, true, false, true, false, true, true, false, false] ++ enc sid := by
        simp [BitCodec.encode, he8]
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      exact ⟨hNeBit 63 13 4 (by rw [hb4]; decide), hNeBit 253 53 6 (by rw [hb6]; decide)⟩
  | roQuery s =>
      have hEq : BitCodec.encode (KeyIndQuery.roQuery (S := S) s) =
          [true, true, true, false, true, false, true, true, false, false] ++ enc s := by
        simp [BitCodec.encode, he9]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      exact ⟨hNeBit 63 13 1 (by rw [hb1]; decide), hNeBit 253 53 6 (by rw [hb6]; decide)⟩
  | revealDhSecrets =>
      have hEq : BitCodec.encode (KeyIndQuery.revealDhSecrets (S := S)) =
          [true, false, true, true, true, false, true, true, false, false] ++ [] := by
        simp [BitCodec.encode, he10]
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      exact ⟨hNeBit 63 13 4 (by rw [hb4]; decide), hNeBit 253 53 6 (by rw [hb6]; decide)⟩
  | revealSessionKey sid =>
      have hEq : BitCodec.encode (KeyIndQuery.revealSessionKey (S := S) sid) =
          [true, true, true, true, true, false, true, true, false, false] ++ enc sid := by
        simp [BitCodec.encode, he11]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      exact ⟨hNeBit 63 13 1 (by rw [hb1]; decide), hNeBit 253 53 6 (by rw [hb6]; decide)⟩
  | registerKey sk =>
      have hEq : BitCodec.encode (KeyIndQuery.registerKey (S := S) sk) =
          [true, false, true, false, true, true, true, true, false, false] ++ enc sk := by
        simp [BitCodec.encode, he12]
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      exact ⟨hNeBit 63 13 4 (by rw [hb4]; decide), hNeBit 253 53 6 (by rw [hb6]; decide)⟩
  | revealSpkSk u j =>
      have hEq : BitCodec.encode (KeyIndQuery.revealSpkSk (S := S) u j) =
          [true, true, true, false, true, true, true, true, false, false] ++ (enc u ++ enc j) := by
        simp [BitCodec.encode, he13]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      exact ⟨hNeBit 63 13 1 (by rw [hb1]; decide), hNeBit 253 53 6 (by rw [hb6]; decide)⟩

/-- 15-instruction per-query answer-budget dispatcher for `hybridShcrAnsBudget S`
(`fallbackLen = 15 ≤ 21`, `fallbackSteps = 15 ≤ 64`, `≤ 4096` bits). -/
@[expose] def hybridAnsCapFallbackCode {r_R r_A : ℕ} (dfltBase : ℕ) (basePC : ℕ) :
    RAMProgram (linkRegs r_R (r_A + 1)) :=
  [ .load regTmp3 regStage,
    .const regTmp1 63,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 13,
    .branch (.eq regTmp2 regTmp1) (basePC + 13),
    .const regTmp1 253,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 53,
    .branch (.eq regTmp2 regTmp1) (basePC + 13),
    .const regOutPtr dfltBase,
    .store regOutPtr regZero,
    .const regOutLen 2,
    .jump (basePC + 15),
    .const regTmp1 (2 ^ 15),
    .branch (.lt regTmp1 regOutLen) (basePC + 9) ]

private theorem natFieldBits_sysReg_le_12 {r_R r_A k : ℕ} (hk : k < 22) :
    natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 12 := by
  have hlt : (sysReg (r_R := r_R) (r_A := r_A) k hk).val < 2 ^ 5 := by simp [sysReg]; omega
  exact le_trans (natFieldBits_le_of_lt_pow hlt) (by decide)

private theorem unpackWords_zero_two {w dfltBase : ℕ} (hw : 2 ≤ w) (m : ℕ → ℕ) :
    unpackWords w (Function.update m dfltBase 0) dfltBase 2 = [false, false] := by
  have hL : (unpackWords w (Function.update m dfltBase 0) dfltBase 2).length = 2 :=
    unpackWords_length (by omega) _ _ 2
  refine List.ext_getElem (by simp [hL]) fun i hi1 _ => ?_
  have hi2 : i < 2 := by omega
  rw [unpackWords_getElem (by omega) _ _ 2 i hi2]
  have hDiv : i / w = 0 := Nat.div_eq_of_lt (by omega)
  rw [hDiv, Nat.add_zero, Function.update_self, Nat.zero_testBit]
  interval_cases i <;> rfl

private theorem list_sum_le_sum_of_forall2 :
    ∀ {xs ys : List ℕ}, List.Forall₂ (· ≤ ·) xs ys → xs.sum ≤ ys.sum
  | [], [], _ => le_rfl
  | _ :: _, _ :: _, .cons h hl => Nat.add_le_add h (list_sum_le_sum_of_forall2 hl)

private theorem hybridAnsCapFallback_bits_le {r_R r_A : ℕ}
    (dfltBase basePC : ℕ) (hDflt : dfltBase < 2 ^ 192) (hPC192 : basePC + 15 < 2 ^ 192) :
    ((hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC).map ramInstrBits).sum ≤
      4096 := by
  have hReg : ∀ k (hk : k < 22),
      natFieldBits (sysReg (r_R := r_R) (r_A := r_A + 1) k hk).val ≤ 12 :=
    fun _ hk => natFieldBits_sysReg_le_12 hk
  have hB192 : ∀ x < 2 ^ 192, natFieldBits x ≤ 386 := fun _ hx =>
    le_trans (natFieldBits_le_of_lt_pow hx) (by decide)
  have hS0 := hReg 0 (by decide); have hS5 := hReg 5 (by decide)
  have hS14 := hReg 14 (by decide); have hS15 := hReg 15 (by decide)
  have hS16 := hReg 16 (by decide); have hS17 := hReg 17 (by decide); have hS18 := hReg 18 (by decide)
  have hD := hB192 dfltBase hDflt
  have hP9 := hB192 (basePC + 9) (lt_of_le_of_lt (Nat.add_le_add_left (by decide) basePC) hPC192)
  have hP13 := hB192 (basePC + 13) (lt_of_le_of_lt (Nat.add_le_add_left (by decide) basePC) hPC192)
  have hP15 := hB192 (basePC + 15) hPC192
  have hC63 : natFieldBits 63 ≤ 14 := le_trans (natFieldBits_le_of_lt_pow (k := 6) (by decide)) (by decide)
  have hC13 : natFieldBits 13 ≤ 10 := le_trans (natFieldBits_le_of_lt_pow (k := 4) (by decide)) (by decide)
  have hC253 : natFieldBits 253 ≤ 18 := le_trans (natFieldBits_le_of_lt_pow (k := 8) (by decide)) (by decide)
  have hC53 : natFieldBits 53 ≤ 14 := le_trans (natFieldBits_le_of_lt_pow (k := 6) (by decide)) (by decide)
  have hC2 : natFieldBits 2 ≤ 6 := le_trans (natFieldBits_le_of_lt_pow (k := 2) (by decide)) (by decide)
  have hC215 : natFieldBits (2 ^ 15) ≤ 34 := le_trans (natFieldBits_le_of_lt_pow (k := 16) (by decide)) (by decide)
  have hSum := list_sum_le_sum_of_forall2
    (xs := (hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC).map ramInstrBits)
    (ys := [28, 30, 44, 26, 415, 34, 44, 30, 415, 402, 28, 22, 390, 50, 415]) <| by
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))))))))
    · exact Nat.add_le_add (Nat.add_le_add_left hS18 4) hS5
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC63
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 8) hS18) hS16
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC13
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 5) hS16) hP13
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC253
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 8) hS18) hS16
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC53
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 5) hS16) hP13
    · exact Nat.add_le_add (Nat.add_le_add_left hS14 4) hD
    · exact Nat.add_le_add (Nat.add_le_add_left hS14 4) hS0
    · exact Nat.add_le_add (Nat.add_le_add_left hS15 4) hC2
    · exact Nat.add_le_add_left hP15 4
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC215
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS16 5) hS15) hP9
  exact le_trans hSum (by decide)

set_option maxHeartbeats 600000 in
/-- Full `FallbackSpecAt` certificate for `hybridAnsCapFallbackCode` against `hybridShcrAnsBudget S`
at `nAnsMin = 2 ^ 10` and `maxAns = n` (`ramWireMin ≤ n`). -/
theorem hybridAnsCapFallback_spec (S : Setup) {r_R r_A : ℕ}
    (w n stageBase dfltBase : ℕ) (hw : 64 ≤ w) (hn : ramWireMin ≤ n) :
    FallbackSpecAt (r_R := r_R) (r_A := r_A) (keyIndSpec S) w (2 ^ 10) n stageBase dfltBase
      1 15 15 (hybridShcrAnsBudget S) (hybridAnsCapFallbackCode dfltBase) where
  len_eq _ := rfl
  steps_le := by decide
  dfltWords_pos := le_rfl
  ans_ge_min := hybridShcrAnsBudget_ge_1024 S
  ans_le_max := hybridShcrAnsBudget_le_n hn
  cap_inert basePC bootDonePC dLen dPCs hBoot hDisj instr hMem := by
    have hV : ∀ k ≤ 15, ValidCapTarget bootDonePC dLen dPCs (basePC + k) := fun k hk =>
      ⟨by omega, fun dPC hd hIn => by rcases hDisj dPC hd with h | h <;> omega⟩
    simp only [hybridAnsCapFallbackCode, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 13 (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 13 (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · trivial
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 15 (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 9 (by decide)
  bits_le basePC _ hDflt hPC192 := hybridAnsCapFallback_bits_le dfltBase basePC hDflt hPC192
  exec {ιW W _ _ maxTime p} basePC hProg gq out_R decR hEncPair c hpc hZ _ _ hStg hOver
      hStgUnp hOutUnp hDfltFit hTime := by
    have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    have hOutLenEq : out_R.length = c.data.regs regOutLen := by
      rw [← hOutUnp, unpackWords_length (by omega)]
    have hIns : ∀ i (hi : i < 15),
        p[basePC + i]? = some (hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC)[i] :=
      fun i hi => by
        have hlen : i < (hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC).length := by
          simpa [hybridAnsCapFallbackCode] using hi
        simpa [List.getElem?_eq_getElem hlen] using hProg i hi
    have hAt : ∀ i (hi : i < 15) {pc' : ℕ}, pc' = basePC + i →
        p[pc']? = some (hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC)[i] :=
      fun i hi _ hEq => hEq ▸ hIns i hi
    have hF1 : ∀ v < 2 ^ 16, Fits w v := fun _ hv => lt_of_lt_of_le hv (le_trans (by decide) hPow64)
    let w0 := c.data.mem stageBase
    -- Execute fallback block `9..12` from any state `cF` at `basePC + 9` with `time ≤ c.time + 11`
    have runFallback : ∀ (cF : RAMCfg (linkRegs r_R (r_A + 1))),
        cF.pc = basePC + 9 → cF.data.regs regZero = 0 → cF.data.mem = c.data.mem →
        cF.queries = c.queries → cF.time ≤ c.time + 11 →
        cF.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) →
        (∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
          cF.data.regs rg = c.data.regs rg) →
        hybridShcrAnsBudget S gq < out_R.length →
        ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (ans_eff : KeyIndResponse),
          ramExec (spec := W) w p maxTime cF = ramExec (spec := W) w p maxTime c' ∧
          c'.pc = basePC + 15 ∧
          ShortAnsAt (keyIndSpec S) (hybridShcrAnsBudget S) gq ans_eff ∧
          (out_R.length ≤ hybridShcrAnsBudget S gq → ans_eff = decR gq out_R) ∧
          c'.data.regs regOutLen ≤ hybridShcrAnsBudget S gq ∧
          BitCodec.encode gq ++ unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
            BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
          ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧ c'.data.regs regOutLen = c.data.regs regOutLen) ∨
           (dfltBase ≤ c'.data.regs regOutPtr ∧
            c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + 1)) ∧
          (∀ addr, (addr < dfltBase ∨ dfltBase + 1 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
          c'.queries = c.queries ∧
          c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪ Finset.Ico dfltBase (dfltBase + 1) ∧
          c'.time ≤ c.time + 15 ∧
          ∀ rg : Fin (linkRegs r_R (r_A + 1)),
            rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
            c'.data.regs rg = c.data.regs rg := by
      intro cF hFpc hFZ hFmem hFq hFt hFtch hFregs hGt
      have hDflt0 : Fits w dfltBase := by unfold Fits; omega
      have hNe_OP_Z : (regOutPtr (r_R := r_R) (r_A := r_A + 1)) ≠ regZero := sysReg_ne (by decide)
      have hNe_OL_OP : (regOutLen (r_R := r_R) (r_A := r_A + 1)) ≠ regOutPtr := sysReg_ne (by decide)
      have hs9 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) cF
        (hAt 9 (by decide) hFpc) hDflt0 (by omega)
      let cF1 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨cF.pc + 1, cF.data.set regOutPtr dfltBase, cF.time + 1, cF.queries, cF.touched⟩
      have hP0 : cF1.data.regs regOutPtr = dfltBase := by
        simp [cF1, MainSecurity.RAMData.set]
      have hZ0 : cF1.data.regs regZero = 0 := by
        simp [cF1, MainSecurity.RAMData.set, Function.update_of_ne hNe_OP_Z.symm, hFZ]
      have hs10 := exec_store (spec := W) (w := w) (p := p) (maxTime := maxTime) cF1
        (hAt 10 (by decide) (by dsimp [cF1]; omega)) hP0 hZ0 (by dsimp [cF1]; omega)
      let cF2 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨cF1.pc + 1, ⟨cF1.data.regs, Function.update cF1.data.mem dfltBase 0⟩, cF1.time + 1,
         cF1.queries, insert dfltBase cF1.touched⟩
      have hs11 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) cF2
        (hAt 11 (by decide) (by dsimp [cF2, cF1]; omega)) (hF1 2 (by decide)) (by dsimp [cF2, cF1]; omega)
      let cF3 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨cF2.pc + 1, cF2.data.set regOutLen 2, cF2.time + 1, cF2.queries, cF2.touched⟩
      have hs12 := exec_jump (spec := W) (w := w) (p := p) (maxTime := maxTime) cF3
        (hAt 12 (by decide) (by dsimp [cF3, cF2, cF1]; omega)) (by dsimp [cF3, cF2, cF1]; omega)
      have hExec := hs9.trans (hs10.trans (hs11.trans hs12))
      have hP : cF3.data.regs regOutPtr = dfltBase := by
        simp [cF3, cF2, cF1, MainSecurity.RAMData.set, Function.update_of_ne hNe_OL_OP.symm]
      have hL : cF3.data.regs regOutLen = 2 := by
        simp [cF3, MainSecurity.RAMData.set]
      refine ⟨_, .noneResp, hExec, rfl, ?_, fun hle => absurd hle (by omega), ?_, ?_, ?_, ?_, hFq, ?_, by dsimp [cF3, cF2, cF1]; omega, ?_⟩
      · unfold ShortAnsAt
        have hNoneLen : (BitCodec.encode (KeyIndResponse.noneResp)).length = 2 := by
          simp [BitCodec.encode, enc, natToBits]
        change (BitCodec.encode gq ++ BitCodec.encode KeyIndResponse.noneResp).length ≤ _
        rw [List.length_append, hNoneLen]
        have := hybridShcrAnsBudget_ge_1024 S gq; omega
      · dsimp only; rw [hL]
        have := hybridShcrAnsBudget_ge_1024 S gq; omega
      · dsimp only; rw [hP, hL]; dsimp only [cF3, cF2, MainSecurity.RAMData.set]
        rw [unpackWords_zero_two (by omega)]
        change BitCodec.encode gq ++ [false, false] =
          BitCodec.encode gq ++ BitCodec.encode KeyIndResponse.noneResp
        simp [BitCodec.encode, enc, natToBits]
      · right
        have hWF2 : wordsFor w 2 = 1 := by
          have hw0 : w ≠ 0 := by omega
          simp only [wordsFor, hw0, ↓reduceIte]
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        dsimp only; rw [hP, hL, hWF2]; exact ⟨le_rfl, le_rfl⟩
      · intro addr hOut
        dsimp only [cF3, cF2, cF1, MainSecurity.RAMData.set]
        rw [Function.update_of_ne (by omega), hFmem]
      · intro a ha
        dsimp only [cF3, cF2, cF1] at ha; rw [Finset.mem_insert] at ha
        rcases ha with rfl | ha'
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        · exact Finset.mem_union_left _ (hFtch ha')
      · intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        dsimp only [cF3, cF2, cF1, MainSecurity.RAMData.set]
        rw [Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
        exact hFregs rg (by simp [hrg])
    -- Execute 2^15 budget check at `basePC + 13..14` from any state `cK` at `basePC + 13` with `time ≤ c.time + 9`
    have runCheck15 : ∀ (cK : RAMCfg (linkRegs r_R (r_A + 1))),
        cK.pc = basePC + 13 → cK.data.regs regZero = 0 →
        cK.data.regs regOutPtr = c.data.regs regOutPtr →
        cK.data.regs regOutLen = c.data.regs regOutLen →
        cK.data.mem = c.data.mem → cK.queries = c.queries → cK.time ≤ c.time + 9 →
        cK.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) →
        (∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
          cK.data.regs rg = c.data.regs rg) →
        hybridShcrAnsBudget S gq = 2 ^ 15 →
        ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (ans_eff : KeyIndResponse),
          ramExec (spec := W) w p maxTime cK = ramExec (spec := W) w p maxTime c' ∧
          c'.pc = basePC + 15 ∧
          ShortAnsAt (keyIndSpec S) (hybridShcrAnsBudget S) gq ans_eff ∧
          (out_R.length ≤ hybridShcrAnsBudget S gq → ans_eff = decR gq out_R) ∧
          c'.data.regs regOutLen ≤ hybridShcrAnsBudget S gq ∧
          BitCodec.encode gq ++ unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
            BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
          ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧ c'.data.regs regOutLen = c.data.regs regOutLen) ∨
           (dfltBase ≤ c'.data.regs regOutPtr ∧
            c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + 1)) ∧
          (∀ addr, (addr < dfltBase ∨ dfltBase + 1 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
          c'.queries = c.queries ∧
          c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪ Finset.Ico dfltBase (dfltBase + 1) ∧
          c'.time ≤ c.time + 15 ∧
          ∀ rg : Fin (linkRegs r_R (r_A + 1)),
            rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
            c'.data.regs rg = c.data.regs rg := by
      intro cK hKpc hKZ hKptr hKlen hKmem hKq hKt hKtch hKregs hBud
      have hNe_OL_T1 : (regOutLen (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp1 := sysReg_ne (by decide)
      have hNe_OP_T1 : (regOutPtr (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp1 := sysReg_ne (by decide)
      have hNe_Z_T1 : (regZero (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp1 := sysReg_ne (by decide)
      have hs13 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) cK
        (hAt 13 (by decide) hKpc) (hF1 _ (by decide)) (by omega)
      let cK1 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨cK.pc + 1, cK.data.set regTmp1 (2 ^ 15), cK.time + 1, cK.queries, cK.touched⟩
      have hT1 : cK1.data.regs regTmp1 = 2 ^ 15 := by simp [cK1, MainSecurity.RAMData.set]
      have hOL : cK1.data.regs regOutLen = c.data.regs regOutLen := by
        simp [cK1, MainSecurity.RAMData.set, Function.update_of_ne hNe_OL_T1, hKlen]
      have hOP : cK1.data.regs regOutPtr = c.data.regs regOutPtr := by
        simp [cK1, MainSecurity.RAMData.set, Function.update_of_ne hNe_OP_T1, hKptr]
      have hZ1 : cK1.data.regs regZero = 0 := by
        simp [cK1, MainSecurity.RAMData.set, Function.update_of_ne hNe_Z_T1, hKZ]
      by_cases hLt : 2 ^ 15 < c.data.regs regOutLen
      · have hs14 := exec_branch_lt_true (spec := W) (w := w) (p := p) (maxTime := maxTime) cK1
          (hAt 14 (by decide) (by dsimp [cK1]; omega)) (by rw [hT1, hOL]; exact hLt) (by dsimp [cK1]; omega)
        obtain ⟨c', ans_eff, hFexec, hRest⟩ := runFallback
          ⟨basePC + 9, cK1.data, cK1.time + 1, cK1.queries, cK1.touched⟩
          rfl hZ1 hKmem hKq (by dsimp [cK1]; omega) hKtch
          (fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            simp only [cK1, MainSecurity.RAMData.set, Function.update_of_ne hrg.2.2.1]
            exact hKregs rg (by simp [hrg]))
          (by omega)
        exact ⟨c', ans_eff, hs13.trans (hs14.trans hFexec), hRest⟩
      · have hs14 := exec_branch_lt_false (spec := W) (w := w) (p := p) (maxTime := maxTime) cK1
          (hAt 14 (by decide) (by dsimp [cK1]; omega)) (by rw [hT1, hOL]; omega) (by dsimp [cK1]; omega)
        refine ⟨_, decR gq out_R, hs13.trans hs14, by dsimp [cK1]; omega, ?_, fun _ => rfl, ?_, ?_,
          Or.inl ⟨hOP, hOL⟩, fun _ _ => hKmem ▸ rfl, hKq,
          Finset.Subset.trans hKtch Finset.subset_union_left, by dsimp [cK1]; omega, fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            simp only [cK1, MainSecurity.RAMData.set, Function.update_of_ne hrg.2.2.1]
            exact hKregs rg (by simp [hrg])⟩
        · unfold ShortAnsAt; rw [← hEncPair, List.length_append]; omega
        · dsimp only; rw [hOL]; omega
        · dsimp only; rw [hOP, hOL]; dsimp only [cK1, MainSecurity.RAMData.set]; rw [hKmem, hOutUnp, hEncPair]
    -- Execute shared prefix `0..3`
    have hNe_T3_T1 : (regTmp3 (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp1 := sysReg_ne (by decide)
    have hNe_T3_T2 : (regTmp3 (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp2 := sysReg_ne (by decide)
    have hNe_T2_T1 : (regTmp2 (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp1 := sysReg_ne (by decide)
    have hNe_Z_T1 : (regZero (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp1 := sysReg_ne (by decide)
    have hNe_Z_T2 : (regZero (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp2 := sysReg_ne (by decide)
    have hNe_Z_T3 : (regZero (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp3 := sysReg_ne (by decide)
    have hNe_OP_T1 : (regOutPtr (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp1 := sysReg_ne (by decide)
    have hNe_OP_T2 : (regOutPtr (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp2 := sysReg_ne (by decide)
    have hNe_OP_T3 : (regOutPtr (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp3 := sysReg_ne (by decide)
    have hNe_OL_T1 : (regOutLen (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp1 := sysReg_ne (by decide)
    have hNe_OL_T2 : (regOutLen (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp2 := sysReg_ne (by decide)
    have hNe_OL_T3 : (regOutLen (r_R := r_R) (r_A := r_A + 1)) ≠ regTmp3 := sysReg_ne (by decide)
    have hs0 := exec_load (spec := W) (w := w) (p := p) (maxTime := maxTime) c
      (hAt 0 (by decide) hpc) hStg rfl (by omega)
    let c1 : RAMCfg (linkRegs r_R (r_A + 1)) :=
      ⟨c.pc + 1, c.data.set regTmp3 w0, c.time + 1, c.queries, insert stageBase c.touched⟩
    have hs1 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) c1
      (hAt 1 (by decide) (by dsimp [c1]; omega)) (hF1 63 (by decide)) (by dsimp [c1]; omega)
    let c2 : RAMCfg (linkRegs r_R (r_A + 1)) :=
      ⟨c1.pc + 1, c1.data.set regTmp1 63, c1.time + 1, c1.queries, c1.touched⟩
    have hAnd63 : MainSecurity.RAMBinOp.and.eval (c2.data.regs regTmp3) (c2.data.regs regTmp1) = w0 &&& 63 := by
      simp [c2, c1, MainSecurity.RAMData.set, MainSecurity.RAMBinOp.eval, Function.update_of_ne hNe_T3_T1]
    have hs2 := exec_bin (spec := W) (w := w) (p := p) (maxTime := maxTime) c2
      (hAt 2 (by decide) (by dsimp [c2, c1]; omega)) hAnd63
      (lt_of_le_of_lt Nat.and_le_right (hF1 63 (by decide))) (by dsimp [c2, c1]; omega)
    let c3 : RAMCfg (linkRegs r_R (r_A + 1)) :=
      ⟨c2.pc + 1, c2.data.set regTmp2 (w0 &&& 63), c2.time + 1, c2.queries, c2.touched⟩
    have hs3 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) c3
      (hAt 3 (by decide) (by dsimp [c3, c2, c1]; omega)) (hF1 13 (by decide)) (by dsimp [c3, c2, c1]; omega)
    have hPfx0 := hs0.trans (hs1.trans (hs2.trans hs3))
    let c4 : RAMCfg (linkRegs r_R (r_A + 1)) :=
      ⟨basePC + 4, c3.data.set regTmp1 13, c.time + 4, c.queries, insert stageBase c.touched⟩
    have hPfx0' : ramExec (spec := W) w p maxTime c = ramExec (spec := W) w p maxTime c4 := by
      simpa [c4, c3, c2, c1, hpc, Nat.add_assoc] using hPfx0
    have hTch0 : insert stageBase c.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) := by
      intro a ha; rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha'
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      · exact Finset.mem_union_left _ ha'
    have hValT2_0 : c4.data.regs regTmp2 = w0 &&& 63 := by
      simp [c4, c3, MainSecurity.RAMData.set, Function.update_of_ne hNe_T2_T1]
    have hValT1_0 : c4.data.regs regTmp1 = 13 := by
      simp [c4, MainSecurity.RAMData.set]
    have hValT3_0 : c4.data.regs regTmp3 = w0 := by
      simp [c4, c3, c2, c1, MainSecurity.RAMData.set, Function.update_of_ne hNe_T3_T1,
        Function.update_of_ne hNe_T3_T2]
    have hValZ_0 : c4.data.regs regZero = 0 := by
      simp [c4, c3, c2, c1, MainSecurity.RAMData.set, Function.update_of_ne hNe_Z_T1,
        Function.update_of_ne hNe_Z_T2, Function.update_of_ne hNe_Z_T3, hZ]
    have hValOP_0 : c4.data.regs regOutPtr = c.data.regs regOutPtr := by
      simp [c4, c3, c2, c1, MainSecurity.RAMData.set, Function.update_of_ne hNe_OP_T1,
        Function.update_of_ne hNe_OP_T2, Function.update_of_ne hNe_OP_T3]
    have hValOL_0 : c4.data.regs regOutLen = c.data.regs regOutLen := by
      simp [c4, c3, c2, c1, MainSecurity.RAMData.set, Function.update_of_ne hNe_OL_T1,
        Function.update_of_ne hNe_OL_T2, Function.update_of_ne hNe_OL_T3]
    have hMasks := keyIndQuery_hybridMasks (by omega) gq hStgUnp
    dsimp only at hMasks
    -- Helper for the non-genSPK path (`4..7`, branching at `4` as false)
    have step4to7 : (w0 &&& 63) ≠ 13 →
        ∃ c8 : RAMCfg (linkRegs r_R (r_A + 1)),
          ramExec (spec := W) w p maxTime c4 = ramExec (spec := W) w p maxTime c8 ∧
          c8.pc = basePC + 8 ∧ c8.time = c.time + 8 ∧ c8.data.mem = c.data.mem ∧
          c8.queries = c.queries ∧ c8.touched = insert stageBase c.touched ∧
          c8.data.regs regTmp2 = w0 &&& 253 ∧ c8.data.regs regTmp1 = 53 ∧
          c8.data.regs regZero = 0 ∧ c8.data.regs regOutPtr = c.data.regs regOutPtr ∧
          c8.data.regs regOutLen = c.data.regs regOutLen ∧
          (∀ rg : Fin (linkRegs r_R (r_A + 1)),
            rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
            c8.data.regs rg = c.data.regs rg) := by
      intro hNe13
      have hs4 := exec_branch_eq_false (spec := W) (w := w) (p := p) (maxTime := maxTime) c4
        (hAt 4 (by decide) rfl) (by rw [hValT2_0, hValT1_0]; exact hNe13) (by dsimp [c4]; omega)
      let c5 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨c4.pc + 1, c4.data, c4.time + 1, c4.queries, c4.touched⟩
      have hs5 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) c5
        (hAt 5 (by decide) (by dsimp [c5, c4])) (hF1 253 (by decide)) (by dsimp [c5, c4]; omega)
      let c6 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨c5.pc + 1, c5.data.set regTmp1 253, c5.time + 1, c5.queries, c5.touched⟩
      have hAnd253 : MainSecurity.RAMBinOp.and.eval (c6.data.regs regTmp3) (c6.data.regs regTmp1) = w0 &&& 253 := by
        simp [c6, c5, MainSecurity.RAMData.set, MainSecurity.RAMBinOp.eval, Function.update_of_ne hNe_T3_T1, hValT3_0]
      have hs6 := exec_bin (spec := W) (w := w) (p := p) (maxTime := maxTime) c6
        (hAt 6 (by decide) (by dsimp [c6, c5, c4])) hAnd253
        (lt_of_le_of_lt Nat.and_le_right (hF1 253 (by decide))) (by dsimp [c6, c5, c4]; omega)
      let c7 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨c6.pc + 1, c6.data.set regTmp2 (w0 &&& 253), c6.time + 1, c6.queries, c6.touched⟩
      have hs7 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) c7
        (hAt 7 (by decide) (by dsimp [c7, c6, c5, c4])) (hF1 53 (by decide)) (by dsimp [c7, c6, c5, c4]; omega)
      refine ⟨_, hs4.trans (hs5.trans (hs6.trans hs7)), by dsimp [c7, c6, c5, c4],
        by dsimp [c7, c6, c5, c4], rfl, rfl, rfl,
        by simp [c7, MainSecurity.RAMData.set, Function.update_of_ne hNe_T2_T1],
        by simp [MainSecurity.RAMData.set],
        by simp [c7, c6, c5, MainSecurity.RAMData.set, Function.update_of_ne hNe_Z_T1,
            Function.update_of_ne hNe_Z_T2, hValZ_0],
        by simp [c7, c6, c5, MainSecurity.RAMData.set, Function.update_of_ne hNe_OP_T1,
            Function.update_of_ne hNe_OP_T2, hValOP_0],
        by simp [c7, c6, c5, MainSecurity.RAMData.set, Function.update_of_ne hNe_OL_T1,
            Function.update_of_ne hNe_OL_T2, hValOL_0],
        fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp only [c7, c6, c5, c4, c3, c2, c1, MainSecurity.RAMData.set,
            Function.update_of_ne hrg.2.2.1, Function.update_of_ne hrg.2.2.2.1,
            Function.update_of_ne hrg.2.2.2.2.1]⟩
    -- Dispatch by query constructor
    cases gq with
    | genSPK u j =>
        have hs4 := exec_branch_eq_true (spec := W) (w := w) (p := p) (maxTime := maxTime) c4
          (hAt 4 (by decide) rfl) (by rw [hValT2_0, hValT1_0]; exact hMasks) (by dsimp [c4]; omega)
        obtain ⟨c', ans_eff, hRest⟩ := runCheck15
          ⟨basePC + 13, c4.data, c4.time + 1, c4.queries, c4.touched⟩
          rfl hValZ_0 hValOP_0 hValOL_0
          rfl rfl (by dsimp [c4]; omega) hTch0
          (fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            simp only [c4, c3, c2, c1, MainSecurity.RAMData.set, Function.update_of_ne hrg.2.2.1,
              Function.update_of_ne hrg.2.2.2.1, Function.update_of_ne hrg.2.2.2.2.1])
          rfl
        exact ⟨c', ans_eff, hPfx0'.trans (hs4.trans hRest.1), hRest.2⟩
    | initiateOPK u i bu | initiateNoOPK u i bu =>
        obtain ⟨hNe13, hEq53⟩ := hMasks
        obtain ⟨c8, h48, h8pc, h8t, h8m, h8q, h8tch, h8t2, h8t1, h8Z, h8ptr, h8len, h8regs⟩ :=
          step4to7 hNe13
        have hs8 := exec_branch_eq_true (spec := W) (w := w) (p := p) (maxTime := maxTime) c8
          (hAt 8 (by decide) h8pc) (by rw [h8t2, h8t1]; exact hEq53) (by omega)
        obtain ⟨c', ans_eff, hRest⟩ := runCheck15
          ⟨basePC + 13, c8.data, c8.time + 1, c8.queries, c8.touched⟩
          rfl h8Z h8ptr h8len h8m h8q (by dsimp only; omega)
          (h8tch ▸ hTch0) h8regs rfl
        exact ⟨c', ans_eff, hPfx0'.trans (h48.trans (hs8.trans hRest.1)), hRest.2⟩
    | initPrin _ | corruptIK _ | genOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
    | testSession _ | roQuery _ | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
        obtain ⟨hNe13, hNe53⟩ := hMasks
        obtain ⟨c8, h48, h8pc, h8t, h8m, h8q, h8tch, h8t2, h8t1, h8Z, _, _, h8regs⟩ := step4to7 hNe13
        have hs8 := exec_branch_eq_false (spec := W) (w := w) (p := p) (maxTime := maxTime) c8
          (hAt 8 (by decide) h8pc) (by rw [h8t2, h8t1]; exact hNe53) (by omega)
        obtain ⟨c', ans_eff, hRest⟩ := runFallback
          ⟨c8.pc + 1, c8.data, c8.time + 1, c8.queries, c8.touched⟩
          (by dsimp only; omega) h8Z h8m h8q (by dsimp only; omega)
          (h8tch ▸ hTch0) h8regs (by dsimp [hybridShcrAnsBudget]; omega)
        exact ⟨c', ans_eff, hPfx0'.trans (h48.trans (hs8.trans hRest.1)), hRest.2⟩

/-! ## §2. `SmallTagKeyIndResp` & `keyIndRespShort_encode_len_le_hybrid` -/

/-- Query classifier: `false` on the 3 bundle/header queries (`.genSPK`, `.initiateOPK`,
`.initiateNoOPK`, budget `2 ^ 15`), `true` on the remaining 11 small-response queries (`2 ^ 10`). -/
@[expose] def isSmallKeyIndQuery {S : Setup} : KeyIndQuery S → Bool
  | .genSPK _ _ | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => false
  | _ => true

/-- Response tag predicate ruling out the 3 large constructors (`.bundleResp`, `.hdrResp`,
`.initUnfreshResp`) and `.dhSecretsResp`. -/
@[expose] def SmallTagKeyIndResp : (keyIndRT (ℓ := 0) (Pt := Empty)).denote → Prop
  | .inr (.inr (.inr (.inr (.inl _)))) => False
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => False
  | _ => True

/-- Every `KeyIndRespShort` response whose tag satisfies `SmallTagKeyIndResp` on small queries
encodes in `≤ hybridShcrAnsBudget S q` bits (`≤ 877 ≤ 1024` on small queries, `≤ 18000 ≤ 32768`
on large queries). -/
theorem keyIndRespShort_encode_len_le_hybrid {S : Setup} (q : KeyIndQuery S)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote} (hv : KeyIndRespShort v)
    (hSmall : isSmallKeyIndQuery q = true → SmallTagKeyIndResp v) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec q v)).length ≤ hybridShcrAnsBudget S q := by
  by_cases hs : isSmallKeyIndQuery q = true
  · have hTag := hSmall hs
    have hBud : hybridShcrAnsBudget S q = 2 ^ 10 := by
      cases q <;> simp [isSmallKeyIndQuery, hybridShcrAnsBudget] at hs ⊢
    rw [hBud]
    have b_len : ∀ bs : Bytes, (BitCodec.encode bs).length = 9 * bs.length + 1 := bytes_encode_length
    have tag_len : ∀ k : ℕ, k ≤ 10 → (BitCodec.encode k).length ≤ 12 := fun k hk => by
      interval_cases k <;> simp [BitCodec.encode, natToBits]
    rcases v with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bu | hd | ⟨dk, hd⟩ | u7 | dk | dh | sk
    · cases u0; exact (tag_len 0 (by decide)).trans (by decide)
    · dsimp only [KeyIndRespShort, projVal, LegacyRespShort,
        _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
      obtain ⟨ha, hb⟩ := hv; have := tag_len 1 (by decide); have := b_len a; have := b_len b
      change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 2 ^ 10
      simp only [List.length_append]; omega
    · dsimp only [KeyIndRespShort, projVal, LegacyRespShort,
        _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
      have := tag_len 2 (by decide); have := b_len pk
      change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ 2 ^ 10
      simp only [List.length_append]; omega
    · dsimp only [KeyIndRespShort, projVal, LegacyRespShort,
        _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
      obtain ⟨ha, hb⟩ := hv; have := tag_len 3 (by decide); have := b_len a; have := b_len b
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 2 ^ 10
      simp only [List.length_append]; omega
    · exact False.elim hTag
    · exact False.elim hTag
    · exact False.elim hTag
    · cases u7; exact (tag_len 7 (by decide)).trans (by decide)
    · rcases dk with ⟨rk, ck, pqk⟩
      dsimp only [KeyIndRespShort, projVal, LegacyRespShort, DrKeyShort,
        _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
      obtain ⟨d1, d2, d3⟩ := hv
      have := tag_len 8 (by decide); have := b_len rk; have := b_len ck; have := b_len pqk
      change (BitCodec.encode (8 : ℕ) ++
        (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pqk)).length ≤ 2 ^ 10
      simp only [List.length_append]; omega
    · exact False.elim hTag
    · dsimp only [KeyIndRespShort, projVal, LegacyRespShort,
        _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
      have := tag_len 10 (by decide); have := b_len sk
      change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ 2 ^ 10
      simp only [List.length_append]; omega
  · have hBud : hybridShcrAnsBudget S q = 2 ^ 15 := by
      cases q <;> simp [isSmallKeyIndQuery, hybridShcrAnsBudget] at hs ⊢
    rw [hBud]
    exact (keyIndResp_encode_len_le_18000 q hv).trans (by decide)

/-! ## §3. Fast O(1)-Skipping Syntactic Response-Tag Checker (`compSmallB`) -/

@[expose] def isPB (k : ℕ) : Ty pqAtomicSig → Bool
  | .base (.pbytes m) => decide (m.val = k)
  | _ => false

@[expose] def isPU32 : Ty pqAtomicSig → Bool
  | .base .pu32 => true
  | _ => false

@[expose] def isDrKeyT : Ty pqAtomicSig → Bool
  | .prod a (.prod b c) => isPB 32 a && isPB 32 b && isPB 32 c
  | _ => false

@[expose] def isBundleT : Ty pqAtomicSig → Bool
  | .prod a (.prod b (.prod c (.prod d (.prod (.opt (.prod e f)) (.prod g (.prod h i)))))) =>
      isPB 32 a && isPU32 b && isPB 32 c && isPB 64 d && isPU32 e && isPB 32 f &&
      isPU32 g && isPB 1568 h && isPB 64 i
  | _ => false

@[expose] def isHdrT : Ty pqAtomicSig → Bool
  | .prod a (.prod b (.prod c (.prod (.opt d) (.prod e f)))) =>
      isPB 32 a && isPB 32 b && isPU32 c && isPU32 d && isPU32 e && isPB 1568 f
  | _ => false

@[expose] def isDhSecT : Ty pqAtomicSig → Bool
  | .prod (.list a) (.prod (.list b) (.prod (.list c) (.list d))) =>
      isPB 32 a && isPB 32 b && isPB 32 c && isPB 32 d
  | _ => false

/-- Fast structural test for `t = keyIndRT` (instantly `false` on `.base (.fin _)`, never touching
`Setup` fields). -/
@[expose] def isKiRTy : Ty pqAtomicSig → Bool
  | .sum .unit
      (.sum (.prod a1 b1)
        (.sum a2
          (.sum (.prod a3 b3)
            (.sum a4
              (.sum a5
                (.sum (.prod a6 b6)
                  (.sum .unit
                    (.sum a8
                      (.sum a9 a10))))))))) =>
      isPB 32 a1 && isPB 32 b1 && isPB 32 a2 && isPB 32 a3 && isPB 32 b3 &&
      isBundleT a4 && isHdrT a5 && isDrKeyT a6 && isHdrT b6 &&
      isDrKeyT a8 && isDhSecT a9 && isPB 32 a10
  | _ => false

private theorem isPB_eq {k : ℕ+} {t : Ty pqAtomicSig} (h : isPB k.val t = true) :
    t = PB (ℓ := 0) (Pt := Empty) k := by
  cases t with
  | base b =>
    cases b with
    | pbytes m =>
      simp only [isPB, decide_eq_true_eq] at h
      have : m = k := PNat.eq h
      subst this; rfl
    | _ => simp [isPB] at h
  | _ => simp [isPB] at h

private theorem isPU32_eq {t : Ty pqAtomicSig} (h : isPU32 t = true) :
    t = PU32 (ℓ := 0) (Pt := Empty) := by
  cases t with
  | base b => cases b <;> simp [isPU32] at h; rfl
  | _ => simp [isPU32] at h

private theorem isDrKeyT_eq {t : Ty pqAtomicSig} (h : isDrKeyT t = true) :
    t = drKeyT (ℓ := 0) (Pt := Empty) := by
  cases t with | prod a u => ?_ | _ => simp [isDrKeyT] at h
  cases u with | prod b c => ?_ | _ => simp [isDrKeyT] at h
  simp only [isDrKeyT, Bool.and_eq_true] at h
  rw [isPB_eq (k := 32) h.1.1, isPB_eq (k := 32) h.1.2, isPB_eq (k := 32) h.2]

private theorem isBundleT_eq {t : Ty pqAtomicSig} (h : isBundleT t = true) :
    t = bundleT (ℓ := 0) (Pt := Empty) := by
  cases t with | prod a t1 => ?_ | _ => simp [isBundleT] at h
  cases t1 with | prod b t2 => ?_ | _ => simp [isBundleT] at h
  cases t2 with | prod c t3 => ?_ | _ => simp [isBundleT] at h
  cases t3 with | prod d t4 => ?_ | _ => simp [isBundleT] at h
  cases t4 with | prod t5 t6 => ?_ | _ => simp [isBundleT] at h
  cases t5 with | opt t5' => ?_ | _ => simp [isBundleT] at h
  cases t5' with | prod e f => ?_ | _ => simp [isBundleT] at h
  cases t6 with | prod g t7 => ?_ | _ => simp [isBundleT] at h
  cases t7 with | prod h' i => ?_ | _ => simp [isBundleT] at h
  simp only [isBundleT, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩, hh⟩, hi⟩
  rw [isPB_eq (k := 32) ha, isPU32_eq hb, isPB_eq (k := 32) hc, isPB_eq (k := 64) hd,
      isPU32_eq he, isPB_eq (k := 32) hf, isPU32_eq hg, isPB_eq (k := 1568) hh, isPB_eq (k := 64) hi]

private theorem isHdrT_eq {t : Ty pqAtomicSig} (h : isHdrT t = true) :
    t = hdrT (ℓ := 0) (Pt := Empty) := by
  cases t with | prod a t1 => ?_ | _ => simp [isHdrT] at h
  cases t1 with | prod b t2 => ?_ | _ => simp [isHdrT] at h
  cases t2 with | prod c t3 => ?_ | _ => simp [isHdrT] at h
  cases t3 with | prod t4 t5 => ?_ | _ => simp [isHdrT] at h
  cases t4 with | opt d => ?_ | _ => simp [isHdrT] at h
  cases t5 with | prod e f => ?_ | _ => simp [isHdrT] at h
  simp only [isHdrT, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩
  rw [isPB_eq (k := 32) ha, isPB_eq (k := 32) hb, isPU32_eq hc, isPU32_eq hd,
      isPU32_eq he, isPB_eq (k := 1568) hf]

private theorem isDhSecT_eq {t : Ty pqAtomicSig} (h : isDhSecT t = true) :
    t = dhSecretsT (ℓ := 0) (Pt := Empty) := by
  cases t with | prod t1 t2 => ?_ | _ => simp [isDhSecT] at h
  cases t1 with | list a => ?_ | _ => simp [isDhSecT] at h
  cases t2 with | prod t3 t4 => ?_ | _ => simp [isDhSecT] at h
  cases t3 with | list b => ?_ | _ => simp [isDhSecT] at h
  cases t4 with | prod t5 t6 => ?_ | _ => simp [isDhSecT] at h
  cases t5 with | list c => ?_ | _ => simp [isDhSecT] at h
  cases t6 with | list d => ?_ | _ => simp [isDhSecT] at h
  simp only [isDhSecT, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  rw [isPB_eq (k := 32) ha, isPB_eq (k := 32) hb, isPB_eq (k := 32) hc, isPB_eq (k := 32) hd]

theorem isKiRTy_eq {t : Ty pqAtomicSig} (h : isKiRTy t = true) :
    t = keyIndRT (ℓ := 0) (Pt := Empty) := by
  cases t with | sum t0 s1 => ?_ | _ => simp [isKiRTy] at h
  cases t0 with | unit => ?_ | _ => simp [isKiRTy] at h
  cases s1 with | sum t1 s2 => ?_ | _ => simp [isKiRTy] at h
  cases t1 with | prod a1 b1 => ?_ | _ => simp [isKiRTy] at h
  cases s2 with | sum a2 s3 => ?_ | _ => simp [isKiRTy] at h
  cases s3 with | sum t3 s4 => ?_ | _ => simp [isKiRTy] at h
  cases t3 with | prod a3 b3 => ?_ | _ => simp [isKiRTy] at h
  cases s4 with | sum a4 s5 => ?_ | _ => simp [isKiRTy] at h
  cases s5 with | sum a5 s6 => ?_ | _ => simp [isKiRTy] at h
  cases s6 with | sum t6 s7 => ?_ | _ => simp [isKiRTy] at h
  cases t6 with | prod a6 b6 => ?_ | _ => simp [isKiRTy] at h
  cases s7 with | sum t7 s8 => ?_ | _ => simp [isKiRTy] at h
  cases t7 with | unit => ?_ | _ => simp [isKiRTy] at h
  cases s8 with | sum a8 s9 => ?_ | _ => simp [isKiRTy] at h
  cases s9 with | sum a9 a10 => ?_ | _ => simp [isKiRTy] at h
  simp only [isKiRTy, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  rw [isPB_eq (k := 32) h1, isPB_eq (k := 32) h2, isPB_eq (k := 32) h3,
      isPB_eq (k := 32) h4, isPB_eq (k := 32) h5, isBundleT_eq h6, isHdrT_eq h7,
      isDrKeyT_eq h8, isHdrT_eq h9, isDrKeyT_eq h10, isDhSecT_eq h11, isPB_eq (k := 32) h12]

/-- `true` iff `keyIndRT` appears anywhere inside `t`. -/
@[expose] def hasKiR : Ty pqAtomicSig → Bool
  | .prod a b => hasKiR a || hasKiR b
  | .sum a b => isKiRTy (.sum a b) || hasKiR a || hasKiR b
  | .opt a | .list a | .tbl a => hasKiR a
  | _ => false

private theorem isKiRTy_kiRTy : isKiRTy (keyIndRT (ℓ := 0) (Pt := Empty)) = true := rfl

private theorem hasKiR_kiRTy : hasKiR (keyIndRT (ℓ := 0) (Pt := Empty)) = true := rfl

/-- Suffix types of `keyIndRT` at nesting depth `k = 0..10`. -/
@[expose] def kiRTail : ℕ → Ty pqAtomicSig
  | 0 => keyIndRT (ℓ := 0) (Pt := Empty)
  | 1 => .sum (.prod (PB 32) (PB 32)) (.sum (PB 32) (.sum (.prod (PB 32) (PB 32))
           (.sum bundleT (.sum hdrT (.sum (.prod drKeyT hdrT)
             (.sum .unit (.sum drKeyT (.sum dhSecretsT (PB 32)))))))))
  | 2 => .sum (PB 32) (.sum (.prod (PB 32) (PB 32))
           (.sum bundleT (.sum hdrT (.sum (.prod drKeyT hdrT)
             (.sum .unit (.sum drKeyT (.sum dhSecretsT (PB 32))))))))
  | 3 => .sum (.prod (PB 32) (PB 32))
           (.sum bundleT (.sum hdrT (.sum (.prod drKeyT hdrT)
             (.sum .unit (.sum drKeyT (.sum dhSecretsT (PB 32)))))))
  | 4 => .sum bundleT (.sum hdrT (.sum (.prod drKeyT hdrT)
           (.sum .unit (.sum drKeyT (.sum dhSecretsT (PB 32))))))
  | 5 => .sum hdrT (.sum (.prod drKeyT hdrT)
           (.sum .unit (.sum drKeyT (.sum dhSecretsT (PB 32)))))
  | 6 => .sum (.prod drKeyT hdrT) (.sum .unit (.sum drKeyT (.sum dhSecretsT (PB 32))))
  | 7 => .sum .unit (.sum drKeyT (.sum dhSecretsT (PB 32)))
  | 8 => .sum drKeyT (.sum dhSecretsT (PB 32))
  | 9 => .sum dhSecretsT (PB 32)
  | _ => PB 32

/-- Depth-indexed tag-exclusion predicate: for `k = 0`, matches `SmallTagKeyIndResp` by `rfl`. -/
@[expose] def SmallTagTail : (k : ℕ) → (kiRTail k).denote → Prop
  | 0 => SmallTagKeyIndResp
  | 1 => fun v => SmallTagKeyIndResp (.inr v)
  | 2 => fun v => SmallTagKeyIndResp (.inr (.inr v))
  | 3 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr v)))
  | 4 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr v))))
  | 5 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr v)))))
  | 6 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr (.inr v))))))
  | 7 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))
  | 8 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v))))))))
  | 9 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))))
  | _ + 10 => fun _ => True

private theorem smallTagKeyIndResp_iff_tail0 (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote) :
    SmallTagKeyIndResp v ↔ SmallTagTail 0 v := Iff.rfl

/-- Recursive value invariant enforcing `SmallTagKeyIndResp` at every `keyIndRT` occurrence inside
`t` (`True` whenever `hasKiR t = false`). -/
@[expose] def SmallRespVal : (t : Ty pqAtomicSig) → t.denote → Prop
  | .prod a b, (x, y) => SmallRespVal a x ∧ SmallRespVal b y
  | .sum a b, v =>
      if h : isKiRTy (.sum a b) = true then
        SmallTagKeyIndResp (cast (congrArg Ty.denote (isKiRTy_eq h)) v)
      else match v with
        | .inl x => SmallRespVal a x
        | .inr y => SmallRespVal b y
  | .opt _, none => True
  | .opt a, some x => SmallRespVal a x
  | .list a, xs => ∀ x ∈ xs, SmallRespVal a x
  | .tbl a, f => ∀ i, SmallRespVal a (f i)
  | _, _ => True

theorem smallRespVal_of_not_hasKiR :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), hasKiR t = false → SmallRespVal t v
  | .unit, _, _ | .bool, _, _ | .nat, _, _ | .base _, _, _ => trivial
  | .prod a b, (x, y), h => by
      simp only [hasKiR, Bool.or_eq_false_iff] at h
      exact ⟨smallRespVal_of_not_hasKiR a x h.1, smallRespVal_of_not_hasKiR b y h.2⟩
  | .sum a b, v, h => by
      simp only [hasKiR, Bool.or_eq_false_iff] at h
      simp only [SmallRespVal, h.1.1, Bool.false_eq_true, ↓reduceDIte]
      cases v with
      | inl x => exact smallRespVal_of_not_hasKiR a x h.1.2
      | inr y => exact smallRespVal_of_not_hasKiR b y h.2
  | .opt _, none, _ => trivial
  | .opt a, some x, h => smallRespVal_of_not_hasKiR a x h
  | .list a, xs, h => fun x _ => smallRespVal_of_not_hasKiR a x h
  | .tbl a, f, h => fun i => smallRespVal_of_not_hasKiR a (f i) h

private theorem smallRespVal_kiRTy (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote) :
    SmallRespVal (keyIndRT (ℓ := 0) (Pt := Empty)) v ↔ SmallTagKeyIndResp v := by
  change (if h : isKiRTy (keyIndRT (ℓ := 0) (Pt := Empty)) = true then _ else _) ↔ _
  simp [isKiRTy_kiRTy]

private theorem smallRespVal_prod {a b : Ty pqAtomicSig} (x : a.denote) (y : b.denote) :
    SmallRespVal (.prod a b) (x, y) ↔ SmallRespVal a x ∧ SmallRespVal b y := Iff.rfl

private theorem smallRespVal_sum_inl {a b : Ty pqAtomicSig} (hNot : isKiRTy (.sum a b) = false)
    (x : a.denote) :
    SmallRespVal (.sum a b) (.inl x) ↔ SmallRespVal a x := by
  simp [SmallRespVal, hNot]

private theorem smallRespVal_sum_inr {a b : Ty pqAtomicSig} (hNot : isKiRTy (.sum a b) = false)
    (y : b.denote) :
    SmallRespVal (.sum a b) (.inr y) ↔ SmallRespVal b y := by
  simp [SmallRespVal, hNot]

private theorem smallRespVal_opt_some {a : Ty pqAtomicSig} (x : a.denote) :
    SmallRespVal (.opt a) (some x) ↔ SmallRespVal a x := Iff.rfl

private theorem smallRespVal_sum_elim {a b : Ty pqAtomicSig} {v : (Ty.sum a b).denote}
    (hv : SmallRespVal (.sum a b) v) :
    match v with | .inl x => SmallRespVal a x | .inr y => SmallRespVal b y := by
  by_cases hIs : isKiRTy (.sum a b) = true
  · have hEq := isKiRTy_eq hIs
    injection hEq with h1 h2
    cases v with
    | inl x => exact smallRespVal_of_not_hasKiR a x (by rw [h1]; rfl)
    | inr y => exact smallRespVal_of_not_hasKiR b y (by rw [h2]; rfl)
  · have hNot := Bool.eq_false_iff.2 hIs
    cases v with
    | inl x => exact (smallRespVal_sum_inl hNot x).1 hv
    | inr y => exact (smallRespVal_sum_inr hNot y).1 hv

/-- Environment lift of `SmallRespVal`. -/
@[expose] def EnvSmallVal : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], _ => True
  | t :: _, .cons v ρ => SmallRespVal t v ∧ EnvSmallVal ρ

private theorem envSmallVal_get :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ρ : Env Γ) (v : Var Γ t),
      EnvSmallVal ρ → SmallRespVal t (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ρ, .succ v, h => envSmallVal_get ρ v h.2

private theorem pqAtomicOps_cod_not_hasKiR (o : pqAtomicOps.Op) :
    hasKiR (pqAtomicOps.cod o) = false := by
  cases o <;> rfl

/-- Fast O(1)-skipping, structurally recursive syntactic checker on `Expr`:
- `tail = none`: checks that every `keyIndRT` sub-expression obeys `SmallTagKeyIndResp`,
  skipping immediately (`true`) whenever `hasKiR t = false`.
- `tail = some k`: checks that a `kiRTail k` expression avoids the forbidden tags `{4, 5, 6, 9}`. -/
@[expose] def exprSmallCore : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Option ℕ → Expr pqAtomicOps Γ t → Bool
  | _, t, none, e =>
    if !hasKiR t then true
    else match e with
      | .var _ | .unit | .bool _ | .nat _ | .none | .nil => true
      | .pair a b | .cons a b | .appendL _ a b | .ite _ a b =>
          exprSmallCore none a && exprSmallCore none b
      | .fst a | .snd a | .some a | .take _ a | .tconst a | .tget a _ =>
          exprSmallCore none a
      | .inl a => if isKiRTy t then true else exprSmallCore none a
      | .inr a => if isKiRTy t then exprSmallCore (some 1) a else exprSmallCore none a
      | .letE x b => exprSmallCore none x && exprSmallCore none b
      | .caseOpt x n s | .caseSum x n s =>
          exprSmallCore none x && exprSmallCore none n && exprSmallCore none s
      | .tset m _ a => exprSmallCore none m && exprSmallCore none a
      | _ => false
  | _, _, some k, e =>
    if k ≥ 10 then true
    else match e with
      | .ite _ a b => exprSmallCore (some k) a && exprSmallCore (some k) b
      | .letE x b => exprSmallCore none x && exprSmallCore (some k) b
      | .caseOpt x n s | .caseSum x n s =>
          exprSmallCore none x && exprSmallCore (some k) n && exprSmallCore (some k) s
      | .inl _ => (k != 4) && (k != 5) && (k != 6) && (k != 9)
      | .inr a => exprSmallCore (some (k + 1)) a
      | _ => false

/-- Top-level O(1)-skipping expression checker. -/
@[expose] def exprSmallB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : Bool :=
  exprSmallCore none e

private theorem exprSmallCore_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    (∀ (k : ℕ) (hk : t = kiRTail k),
      exprSmallCore (some k) e = true →
      ∀ ρ' : Env Γ, EnvSmallVal ρ' →
        SmallTagTail k (cast (congrArg Ty.denote hk) (e.eval ρ'))) ∧
    (exprSmallCore none e = true →
      ∀ ρ' : Env Γ, EnvSmallVal ρ' → SmallRespVal t (e.eval ρ')) := by
  induction e with
  | var v =>
    refine ⟨fun k _ hTail _ _ => ?_, fun _ ρ' hρ' => envSmallVal_get ρ' v hρ'⟩
    by_cases hge : k ≥ 10
    · match k, hge with | _ + 10, _ => exact trivial
    · simp [exprSmallCore, hge] at hTail
  | op o _ =>
    refine ⟨fun k _ hTail _ _ => ?_, fun _ _ _ =>
      smallRespVal_of_not_hasKiR _ _ (pqAtomicOps_cod_not_hasKiR o)⟩
    by_cases hge : k ≥ 10
    · match k, hge with | _ + 10, _ => exact trivial
    · simp [exprSmallCore, hge] at hTail
  | unit | bool _ | nat _ | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | and _ _ | not _ | len _ | anyB _ _ _ =>
    refine ⟨fun k _ hTail _ _ => ?_, fun _ _ _ => smallRespVal_of_not_hasKiR _ _ rfl⟩
    by_cases hge : k ≥ 10
    · match k, hge with | _ + 10, _ => exact trivial
    · simp [exprSmallCore, hge] at hTail
  | none =>
    refine ⟨fun k _ hTail _ _ => ?_, fun _ _ _ => trivial⟩
    by_cases hge : k ≥ 10
    · match k, hge with | _ + 10, _ => exact trivial
    · simp [exprSmallCore, hge] at hTail
  | nil =>
    refine ⟨fun k _ hTail _ _ => ?_, fun _ _ _ _ hx => by cases hx⟩
    by_cases hge : k ≥ 10
    · match k, hge with | _ + 10, _ => exact trivial
    · simp [exprSmallCore, hge] at hTail
  | findB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
    have hRes : ∀ {u : Ty pqAtomicSig} (v : u.denote),
        (if !hasKiR u then true else false) = true → SmallRespVal u v := fun {u} v h => by
      by_cases hK : hasKiR u = false
      · exact smallRespVal_of_not_hasKiR u v hK
      · simp [Bool.eq_true_of_not_eq_false hK] at h
    refine ⟨fun k _ hTail _ _ => ?_, fun hE _ _ => hRes _ hE⟩
    by_cases hge : k ≥ 10
    · match k, hge with | _ + 10, _ => exact trivial
    · simp [exprSmallCore, hge] at hTail
  | fst a iha =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · exact ((smallRespVal_prod _ _).1 (iha.2 hE ρ' hρ')).1
  | snd a iha =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · exact ((smallRespVal_prod _ _).1 (iha.2 hE ρ' hρ')).2
  | pair a b iha ihb =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · simp only [Bool.and_eq_true] at hE
        exact (smallRespVal_prod _ _).2 ⟨iha.2 hE.1 ρ' hρ', ihb.2 hE.2 ρ' hρ'⟩
  | some a iha =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · exact (smallRespVal_opt_some _).2 (iha.2 hE ρ' hρ')
  | cons x l ihx ihl =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · simp only [Bool.and_eq_true] at hE
        intro z hz; rcases List.mem_cons.1 hz with rfl | hz'
        · exact ihx.2 hE.1 ρ' hρ'
        · exact ihl.2 hE.2 ρ' hρ' z hz'
  | take _ l _ ihl =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · intro z hz; exact ihl.2 hE ρ' hρ' z (List.mem_of_mem_take hz)
  | appendL _ a b iha ihb =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · simp only [Bool.and_eq_true] at hE
        intro z hz; dsimp only [Expr.eval] at hz
        rcases List.mem_append.1 (List.mem_of_mem_take hz) with h1 | h2
        · exact iha.2 hE.1 ρ' hρ' z h1
        · exact ihb.2 hE.2 ρ' hρ' z h2
  | tconst a iha =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · intro _; exact iha.2 hE ρ' hρ'
  | tget m _ ihm _ =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · exact ihm.2 hE ρ' hρ' _
  | tset m _ a ihm _ iha =>
    refine ⟨fun k _ hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · simp [exprSmallCore, hge] at hTail
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · simp only [Bool.and_eq_true] at hE
        intro j; dsimp only [Expr.eval]; split_ifs
        · exact iha.2 hE.2 ρ' hρ'
        · exact ihm.2 hE.1 ρ' hρ' j
  | inl a iha =>
    refine ⟨fun k hk hTail _ _ => ?_, fun hE ρ' hρ' => ?_⟩
    · match k with
      | 0 => dsimp only [kiRTail, keyIndRT] at hk; injection hk with h1 h2; subst h1 h2; exact trivial
      | 1 | 2 | 3 | 7 | 8 => dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2; exact trivial
      | 4 | 5 | 6 | 9 => simp [exprSmallCore] at hTail
      | _ + 10 => exact trivial
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK hIs
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · have hEq := isKiRTy_eq hIs
        dsimp only [keyIndRT] at hEq
        injection hEq with h1 h2; subst h1 h2
        exact (smallRespVal_kiRTy _).2 trivial
      · exact (smallRespVal_sum_inl (Bool.eq_false_iff.2 hIs) _).2 (iha.2 hE ρ' hρ')
  | inr a iha =>
    refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => ?_⟩
    · match k with
      | 0 =>
        dsimp only [kiRTail, keyIndRT] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 1 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 1 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 2 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 2 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 3 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 3 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 4 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 4 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 5 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 5 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 6 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 6 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 7 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 7 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 8 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 8 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2
        exact iha.1 9 rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
      | 9 =>
        dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2; exact trivial
      | _ + 10 => exact trivial
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK hIs
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · have hEq := isKiRTy_eq hIs
        dsimp only [keyIndRT] at hEq
        injection hEq with h1 h2; subst h1 h2
        exact (smallRespVal_kiRTy _).2 (iha.1 1 rfl hE ρ' hρ')
      · exact (smallRespVal_sum_inr (Bool.eq_false_iff.2 hIs) _).2 (iha.2 hE ρ' hρ')
  | ite _ a b _ iha ihb =>
    refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · subst hk
        simp only [exprSmallCore, hge, ↓reduceIte, Bool.and_eq_true] at hTail
        dsimp only [Expr.eval]; split_ifs
        · exact iha.1 k rfl hTail.1 ρ' hρ'
        · exact ihb.1 k rfl hTail.2 ρ' hρ'
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · simp only [Bool.and_eq_true] at hE
        dsimp only [Expr.eval]; split_ifs
        · exact iha.2 hE.1 ρ' hρ'
        · exact ihb.2 hE.2 ρ' hρ'
  | letE x b ihx ihb =>
    refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · subst hk
        simp only [exprSmallCore, hge, ↓reduceIte, Bool.and_eq_true] at hTail
        exact ihb.1 k rfl hTail.2 (.cons (x.eval ρ') ρ') ⟨ihx.2 hTail.1 ρ' hρ', hρ'⟩
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · simp only [Bool.and_eq_true] at hE
        exact ihb.2 hE.2 (.cons (x.eval ρ') ρ') ⟨ihx.2 hE.1 ρ' hρ', hρ'⟩
  | caseOpt x n s ihx ihn ihs =>
    refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · subst hk
        simp only [exprSmallCore, hge, ↓reduceIte, Bool.and_eq_true] at hTail
        dsimp only [Expr.eval]
        have hx := ihx.2 hTail.1.1 ρ' hρ'
        cases hxE : x.eval ρ' with
        | none => exact ihn.1 k rfl hTail.1.2 ρ' hρ'
        | some a =>
          rw [hxE] at hx
          exact ihs.1 k rfl hTail.2 (.cons a ρ') ⟨(smallRespVal_opt_some a).1 hx, hρ'⟩
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · simp only [Bool.and_eq_true] at hE
        dsimp only [Expr.eval]
        have hx := ihx.2 hE.1.1 ρ' hρ'
        cases hxE : x.eval ρ' with
        | none => exact ihn.2 hE.1.2 ρ' hρ'
        | some a =>
          rw [hxE] at hx
          exact ihs.2 hE.2 (.cons a ρ') ⟨(smallRespVal_opt_some a).1 hx, hρ'⟩
  | caseSum x l r ihx ihl ihr =>
    refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => ?_⟩
    · by_cases hge : k ≥ 10
      · match k, hge with | _ + 10, _ => exact trivial
      · subst hk
        simp only [exprSmallCore, hge, ↓reduceIte, Bool.and_eq_true] at hTail
        dsimp only [Expr.eval]
        have hx := ihx.2 hTail.1.1 ρ' hρ'
        cases hxE : x.eval ρ' with
        | inl a => rw [hxE] at hx; exact ihl.1 k rfl hTail.1.2 (.cons a ρ') ⟨smallRespVal_sum_elim hx, hρ'⟩
        | inr b => rw [hxE] at hx; exact ihr.1 k rfl hTail.2 (.cons b ρ') ⟨smallRespVal_sum_elim hx, hρ'⟩
    · dsimp only [exprSmallCore] at hE; split_ifs at hE with hK
      · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
      · simp only [Bool.and_eq_true] at hE
        dsimp only [Expr.eval]
        have hx := ihx.2 hE.1.1 ρ' hρ'
        cases hxE : x.eval ρ' with
        | inl a => rw [hxE] at hx; exact ihl.2 hE.1.2 (.cons a ρ') ⟨smallRespVal_sum_elim hx, hρ'⟩
        | inr b => rw [hxE] at hx; exact ihr.2 hE.2 (.cons b ρ') ⟨smallRespVal_sum_elim hx, hρ'⟩

theorem exprSmallB_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (he : exprSmallB e = true) (ρ : Env Γ) (hρ : EnvSmallVal ρ) :
    SmallRespVal t (e.eval ρ) :=
  (exprSmallCore_sound e).2 he ρ hρ

/-- Fast O(1)-skipping syntactic response-tag checker on `Comp pqAtomicOps I Γ t`. Immediately
returns `true` whenever `hasKiR t = false`, skipping every non-response sub-computation. -/
@[expose] def compSmallB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Bool
  | _, t, c =>
    if !hasKiR t then true
    else match c with
      | .ret e => exprSmallB e
      | .bind c k => compSmallB c && compSmallB k
      | .ite _ c d => compSmallB c && compSmallB d
      | .caseOpt e n s => exprSmallB e && compSmallB n && compSmallB s
      | .caseSum e l r => exprSmallB e && compSmallB l && compSmallB r
      | _ => false

theorem compSmallB_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (A : AnsPred I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB c = true →
      ∀ (ρ : Env Γ), EnvSmallVal ρ →
        ∀ v ∈ gsupp I A (wireEval c ρ), SmallRespVal t v := by
  intro Γ t c
  induction c with
  | ret e =>
    intro hc ρ hρ v hv
    have hEq := mem_gsupp_pure hv; subst hEq
    unfold compSmallB at hc; split_ifs at hc with hK
    · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
    · exact exprSmallB_sound e hc ρ hρ
  | bind c1 c2 ih1 ih2 =>
    intro hc ρ hρ v hv
    unfold compSmallB at hc; split_ifs at hc with hK
    · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind hv
      exact ih2 hc.2 (.cons u ρ) ⟨ih1 hc.1 ρ hρ u hu, hρ⟩ v hv'
  | ite _ c1 c2 ih1 ih2 =>
    intro hc ρ hρ v hv
    unfold compSmallB at hc; split_ifs at hc with hK
    · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
    · simp only [Bool.and_eq_true] at hc
      dsimp only [wireEval] at hv; split_ifs at hv
      · exact ih1 hc.1 ρ hρ v hv
      · exact ih2 hc.2 ρ hρ v hv
  | caseOpt e n s ihn ihs =>
    intro hc ρ hρ v hv
    unfold compSmallB at hc; split_ifs at hc with hK
    · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
    · simp only [Bool.and_eq_true] at hc
      have he := exprSmallB_sound e hc.1.1 ρ hρ
      dsimp only [wireEval] at hv
      cases hev : e.eval ρ with
      | none => rw [hev] at hv; exact ihn hc.1.2 ρ hρ v hv
      | some a =>
        rw [hev] at hv he
        exact ihs hc.2 (.cons a ρ) ⟨(smallRespVal_opt_some a).1 he, hρ⟩ v hv
  | caseSum e l r ihl ihr =>
    intro hc ρ hρ v hv
    unfold compSmallB at hc; split_ifs at hc with hK
    · exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))
    · simp only [Bool.and_eq_true] at hc
      have he := exprSmallB_sound e hc.1.1 ρ hρ
      dsimp only [wireEval] at hv
      cases hev : e.eval ρ with
      | inl a => rw [hev] at hv he; exact ihl hc.1.2 (.cons a ρ) ⟨smallRespVal_sum_elim he, hρ⟩ v hv
      | inr b => rw [hev] at hv he; exact ihr hc.2 (.cons b ρ) ⟨smallRespVal_sum_elim he, hρ⟩ v hv
  | anyM _ _ _ =>
    intro _ _ _ _ _; exact trivial
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro hc _ _ v _
    dsimp only [compSmallB] at hc; split_ifs at hc with hK
    exact smallRespVal_of_not_hasKiR _ _ (Bool.eq_false_iff.2 (by simpa using hK))

private theorem compSmallB_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB (reSampC f c) = compSmallB c := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    unfold compSmallB; split_ifs <;> rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [reSampC, ih1, ih2]

private theorem compSmallB_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB c = true →
      compSmallB (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp fQ c) = true := by
  intro Γ t c
  induction c with
  | ret _ =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp] at hc ⊢
    split_ifs at hc ⊢ <;> exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp] at hc ⊢
    split_ifs at hc ⊢
    · rfl
    · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨ih1 hc.1, ih2 hc.2⟩
  | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp] at hc ⊢
    split_ifs at hc ⊢
    · rfl
    · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih1 hc.1.2⟩, ih2 hc.2⟩
  | anyM _ _ _ =>
    intro _; rfl
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro hc; dsimp only [compSmallB] at hc; split_ifs at hc with hK
    unfold compSmallB; simp [hK]

private theorem compSmallB_pqSigDdhToAuthC :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
      compSmallB c = true →
      compSmallB (Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.pqSigDdhToAuthC c) = true := by
  intro Γ t c
  induction c with
  | ret _ =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.pqSigDdhToAuthC] at hc ⊢
    split_ifs at hc ⊢ <;> exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.pqSigDdhToAuthC] at hc ⊢
    split_ifs at hc ⊢
    · rfl
    · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨ih1 hc.1, ih2 hc.2⟩
  | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.pqSigDdhToAuthC] at hc ⊢
    split_ifs at hc ⊢
    · rfl
    · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih1 hc.1.2⟩, ih2 hc.2⟩
  | anyM _ _ _ =>
    intro _; rfl
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro hc; dsimp only [compSmallB] at hc; split_ifs at hc with hK
    unfold compSmallB; simp [hK]

private theorem compSmallB_kiTComp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (hc : compSmallB c = true) :
    compSmallB (kiTComp w hw c) = true := by
  unfold kiTComp
  rw [compSmallB_reSampC]
  exact compSmallB_mapQueryComp _ _ (compSmallB_pqSigDdhToAuthC c hc)

private theorem exprSmallCore_rename {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) :
    ∀ {t : Ty pqAtomicSig} (tail : Option ℕ) (e : Expr pqAtomicOps Δ₁ t),
      exprSmallCore tail (exprRename ξ e) = exprSmallCore tail e := by
  intro t tail e
  induction e generalizing Δ₂ tail with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _ | add _ _ | sub _ _ | mulK _ _ | divK _ _
  | modK _ _ | lt _ _ | eqN _ _ | and _ _ | not _ | len _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _
  | foldrB _ _ _ _ =>
    cases tail <;> simp [exprSmallCore, exprRename]
  | fst a iha | snd a iha | some a iha | inl a iha | inr a iha | tconst a iha =>
    cases tail <;> simp [exprSmallCore, exprRename, iha]
  | take _ l _ ihl =>
    cases tail <;> simp [exprSmallCore, exprRename, ihl]
  | tget m _ ihm _ =>
    cases tail <;> simp [exprSmallCore, exprRename, ihm]
  | pair a b iha ihb | cons a b iha ihb | appendL _ a b iha ihb | ite _ a b _ iha ihb =>
    cases tail <;> simp [exprSmallCore, exprRename, iha, ihb]
  | tset m _ a ihm _ iha =>
    cases tail <;> simp [exprSmallCore, exprRename, ihm, iha]
  | letE x b ihx ihb =>
    cases tail <;> simp [exprSmallCore, exprRename, ihx, ihb]
  | caseOpt x n s ihx ihn ihs | caseSum x n s ihx ihn ihs =>
    cases tail <;> simp [exprSmallCore, exprRename, ihx, ihn, ihs]

private theorem compSmallB_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) :
    ∀ {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Δ₁ t),
      compSmallB (compRename ξ c) = compSmallB c := by
  intro t c
  induction c generalizing Δ₂ with
  | ret _ =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [compRename, exprSmallB, exprSmallCore_rename]
  | bind _ _ ih1 ih2 =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [compRename, ih1 ξ, ih2 (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)]
  | ite _ _ _ ih1 ih2 =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [compRename, ih1 ξ, ih2 ξ]
  | caseOpt _ _ _ ihn ihs =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [compRename, exprSmallB, exprSmallCore_rename, ihn ξ,
        ihs (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)]
  | caseSum _ _ _ ihl ihr =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [compRename, exprSmallB, exprSmallCore_rename,
        ihl (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ),
        ihr (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    unfold compSmallB; split_ifs <;> rfl

private theorem exprSmallCore_eraseLoopsE :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (tail : Option ℕ) (e : Expr pqAtomicOps Γ t),
      exprSmallCore tail (eraseLoopsE e) = exprSmallCore tail e := by
  intro Γ t tail e
  induction e generalizing tail with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _ | add _ _ | sub _ _ | mulK _ _ | divK _ _
  | modK _ _ | lt _ _ | eqN _ _ | and _ _ | not _ | len _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _
  | foldrB _ _ _ _ =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE]
  | fst a iha | snd a iha | some a iha | inl a iha | inr a iha | tconst a iha =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, iha]
  | take _ l _ ihl =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihl]
  | tget m _ ihm _ =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihm]
  | pair a b iha ihb | cons a b iha ihb | appendL _ a b iha ihb | ite _ a b _ iha ihb =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, iha, ihb]
  | tset m _ a ihm _ iha =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihm, iha]
  | letE x b ihx ihb =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihx, ihb]
  | caseOpt x n s ihx ihn ihs | caseSum x n s ihx ihn ihs =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihx, ihn, ihs]

private theorem compSmallB_eraseLoopsC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB (eraseLoopsC c) = compSmallB c := by
  intro Γ t c
  induction c with
  | ret _ =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [eraseLoopsC, exprSmallB, exprSmallCore_eraseLoopsE]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [eraseLoopsC, ih1, ih2]
  | caseOpt _ _ _ ihn ihs | caseSum _ _ _ ihn ihs =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [eraseLoopsC, exprSmallB, exprSmallCore_eraseLoopsE, ihn, ihs]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    unfold compSmallB; split_ifs <;> rfl

private theorem compSmallB_runAt2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps I [A, B] R)
    (ha : exprSmallB aE = true) (hb : exprSmallB bE = true) (hc : compSmallB c = true) :
    compSmallB (runAt2 aE bE c) = true := by
  by_cases hK : hasKiR R = false
  · unfold compSmallB; simp [hK]
  · have hK' : hasKiR R = true := Bool.eq_true_of_not_eq_false hK
    unfold runAt2
    have h3 : compSmallB (compRename (ren2 (Γ := Γ)) c) = true := by rw [compSmallB_rename]; exact hc
    have ha' : exprSmallB (exprRename (Δ := B :: Γ) .succ aE) = true := by
      simp only [exprSmallB, exprSmallCore_rename]; exact ha
    simp only [compSmallB, hK', Bool.not_true, Bool.false_eq_true, ↓reduceIte, h3, hb, ha', Bool.and_true]
    split_ifs <;> rfl

/-! ### Small-Arm Certificates for `sig`, `gdh`, and `shcr` -/

private theorem hasKiR_keyIndQ (S : Setup) : hasKiR ((pqKeyIndCodec S).Q) = false := by
  dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndQT]
  rfl

private theorem hasKiR_sigSt : hasKiR sig1KeyActiveKindStTy = false := by decide

private theorem hasKiR_gdhSt : hasKiR gdh1KeyActiveKindStateTy = false := by decide

theorem hasKiR_shcrSt : hasKiR shcrKindStTy = false := by decide

private theorem envSmallVal_of_all_false {Γ : List (Ty pqAtomicSig)}
    (hAll : ∀ t ∈ Γ, hasKiR t = false) (ρ : Env Γ) : EnvSmallVal ρ := by
  induction Γ with
  | nil => cases ρ; trivial
  | cons t ts ih =>
    cases ρ with
    | cons x ρ' =>
      exact ⟨smallRespVal_of_not_hasKiR t x (hAll t (List.mem_cons_self ..)),
        ih (fun u hu => hAll u (List.mem_cons_of_mem _ hu)) ρ'⟩

theorem smallTag_of_compSmallB_prod {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {St : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) St))
    (hc : compSmallB c = true) (A : AnsPred I) (ρ : Env Γ) (hρ : EnvSmallVal ρ)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote × St.denote}
    (hv : v ∈ gsupp I A (wireEval c ρ)) :
    SmallTagKeyIndResp v.1 :=
  (smallRespVal_kiRTy v.1).1 ((smallRespVal_prod v.1 v.2).1 (compSmallB_sound A c hc ρ hρ v hv)).1

private theorem smallTag_of_kiTSupp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {St : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) St))
    (hc : compSmallB c = true) (ρ : Env Γ) (hρ : EnvSmallVal ρ)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote × St.denote}
    (hv : v ∈ kiTSupp w hw c ρ) :
    SmallTagKeyIndResp v.1 :=
  smallTag_of_compSmallB_prod (kiTComp w hw c) (compSmallB_kiTComp hw c hc) _ ρ hρ hv

private theorem compSmallB_sig_noFg {qAtomTy : Ty pqAtomicSig}
    {qPayTy : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} {S : Setup}
    (payE : Expr pqAtomicOps [qAtomTy, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] (embedTy qPayTy))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy, qPayTy]
      Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.S1ARS)
    (hPay : hasKiR (embedTy qPayTy) = false)
    (hLeg : compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd leg) = true) :
    compSmallB (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.liftSigDdhNoFgArm S payE leg) = true := by
  unfold Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.liftSigDdhNoFgArm
  have hRet : compSmallB (I := pqSigAndDdhIface)
      (Comp.ret (Γ := [embedTy Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.S1ARS,
          qAtomTy, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q])
        (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) = true := by
    unfold compSmallB exprSmallB exprSmallCore
    have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) sig1KeyActiveKindStTy) = true := by decide
    have hSt : hasKiR sig1KeyActiveKindStTy = false := hasKiR_sigSt
    simp [hP, hSt, hasKiR_kiRTy, exprSmallCore, Expr.v0]
  have hRun := compSmallB_runAt2 (.fst .v1) payE
    (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd leg)
    (by unfold exprSmallB exprSmallCore
        have : hasKiR (embedTy Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy) = false := by decide
        simp [this])
    (by unfold exprSmallB exprSmallCore; simp [hPay]) hLeg
  unfold compSmallB
  have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) sig1KeyActiveKindStTy) = true := by decide
  simp [hP, hRun, hRet]

private theorem compSmallB_sig_sess {qAtomTy : Ty pqAtomicSig}
    {qPayTy : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} {S : Setup}
    (payE : Expr pqAtomicOps [qAtomTy, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] (embedTy qPayTy))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy,
       qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
        (.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)))
    (hPay : hasKiR (embedTy qPayTy) = false)
    (hLeg : compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd leg) = true) :
    compSmallB (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.liftSigDdhSessArm S payE leg) = true := by
  unfold Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.liftSigDdhSessArm
  have hRet : compSmallB (I := pqSigAndDdhIface)
      (Comp.ret (Γ := [embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
          (.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)),
          qAtomTy, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q])
        (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.fst (.snd (.snd .v0)))
          (.pair (.snd (.snd (.snd .v0))) (.snd (.snd (.snd .v2)))))))) = true := by
    unfold compSmallB exprSmallB exprSmallCore
    have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) sig1KeyActiveKindStTy) = true := by decide
    have hSt : hasKiR sig1KeyActiveKindStTy = false := hasKiR_sigSt
    simp [hP, hSt, hasKiR_kiRTy, exprSmallCore, Expr.v0]
  have hRun := compSmallB_runAt2 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) payE
    (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd leg)
    (by unfold exprSmallB exprSmallCore
        have : hasKiR (embedTy (.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)) = false := by decide
        simp [this])
    (by unfold exprSmallB exprSmallCore; simp [hPay]) hLeg
  unfold compSmallB
  have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) sig1KeyActiveKindStTy) = true := by decide
  simp [hP, hRun, hRet]

private theorem compSmallB_gdh_noFg {qAtomTy : Ty pqAtomicSig}
    {qPayTy : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} {S : Setup}
    (payE : Expr pqAtomicOps [qAtomTy, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] (embedTy qPayTy))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
        Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy))
    (hPay : hasKiR (embedTy qPayTy) = false)
    (hLeg : compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd leg) = true) :
    compSmallB (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.liftSigDdhNoFgArm S payE leg) = true := by
  unfold Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.liftSigDdhNoFgArm
  have hRet : compSmallB (I := pqSigAndDdhIface)
      (Comp.ret (Γ := [embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
          Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy),
          qAtomTy, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q])
        (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) = true := by
    unfold compSmallB exprSmallB exprSmallCore
    have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) gdh1KeyActiveKindStateTy) = true := by decide
    have hSt : hasKiR gdh1KeyActiveKindStateTy = false := hasKiR_gdhSt
    simp [hP, hSt, hasKiR_kiRTy, exprSmallCore, Expr.v0]
  have hRun := compSmallB_runAt2 (.fst .v1) payE
    (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd leg)
    (by unfold exprSmallB exprSmallCore
        have : hasKiR (embedTy Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy) = false := by decide
        simp [this])
    (by unfold exprSmallB exprSmallCore; simp [hPay]) hLeg
  unfold compSmallB
  have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) gdh1KeyActiveKindStateTy) = true := by decide
  simp [hP, hRun, hRet]

private theorem compSmallB_gdh_sess {qAtomTy : Ty pqAtomicSig}
    {qPayTy : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} {S : Setup}
    (payE : Expr pqAtomicOps [qAtomTy, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] (embedTy qPayTy))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy,
       qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
        (.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)))
    (hPay : hasKiR (embedTy qPayTy) = false)
    (hLeg : compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd leg) = true) :
    compSmallB (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.liftSigDdhSessArm S payE leg) = true := by
  unfold Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.liftSigDdhSessArm
  have hRet : compSmallB (I := pqSigAndDdhIface)
      (Comp.ret (Γ := [embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
          (.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)),
          qAtomTy, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q])
        (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.fst (.snd (.snd .v0)))
          (.pair (.snd (.snd (.snd .v0))) (.snd (.snd (.snd .v2)))))))) = true := by
    unfold compSmallB exprSmallB exprSmallCore
    have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) gdh1KeyActiveKindStateTy) = true := by decide
    have hSt : hasKiR gdh1KeyActiveKindStateTy = false := hasKiR_gdhSt
    simp [hP, hSt, hasKiR_kiRTy, exprSmallCore, Expr.v0]
  have hRun := compSmallB_runAt2 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) payE
    (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd leg)
    (by unfold exprSmallB exprSmallCore
        have : hasKiR (embedTy (.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)) = false := by decide
        simp [this])
    (by unfold exprSmallB exprSmallCore; simp [hPay]) hLeg
  unfold compSmallB
  have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) gdh1KeyActiveKindStateTy) = true := by decide
  simp [hP, hRun, hRet]

private theorem small_sig_initPrin (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigKindInitPrinLeg M)) = true :=
  rfl

private theorem small_sig_corrupt (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigWrapGdh2NoFgLeg fun pa sm bSt u =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa sm
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.corruptB M bSt u))) = true :=
  rfl

private theorem small_sig_genOpk (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigWrapGdh2NoFgLeg fun pa sm bSt x =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapSim2 pa
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.genOpkGdh2B M pa sm bSt x))) = true :=
  rfl

private theorem small_sig_acceptOpk (S : Setup) (f : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.sigKindAcceptOpkSessLegH S f)) = true :=
  rfl

private theorem small_sig_acceptNoOpk (S : Setup) (f : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.sigKindAcceptNoOpkSessLegH S f)) = true :=
  rfl

private theorem small_sig_test (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigWrapGdh2NoFgLeg fun pa sm bSt sid =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa sm
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.testB M bSt sid))) = true :=
  rfl

private theorem small_sig_reveal (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigWrapGdh2NoFgLeg fun pa sm bSt sid =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa sm
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealB M bSt sid))) = true :=
  rfl

private theorem small_sig_regKey :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigWrapGdh2NoFgLeg fun pa sm bSt sk =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapSim2 pa
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.registerGdhB sm bSt sk))) = true :=
  rfl

private theorem small_sig_revSpk (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigWrapGdh2NoFgLeg fun pa sm bSt x =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa sm
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealSpkB M bSt x))) = true :=
  rfl

private theorem small_roParsedShadow
    (f : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) :
    compSmallB (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roParsedShadowAtomicC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift1Key f) = true :=
  rfl

private theorem small_gdh_initPrin (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdhKindInitPrinLeg M)) = true :=
  rfl

private theorem small_gdh_corrupt (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdhWrapDelegNoFgLeg fun pa2 sm bSt u =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa2 sm
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.corruptB M bSt u))) = true :=
  rfl

private theorem small_gdh_genOpk (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdhKindGenOpkLeg M)) = true :=
  rfl

private theorem small_gdh_acceptOpk (S : Setup) (f : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.gdhKindAcceptOpkSessLegH S f)) = true :=
  rfl

private theorem small_gdh_acceptNoOpk (S : Setup) (f : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.gdhKindAcceptNoOpkSessLegH S f)) = true :=
  rfl

private theorem small_gdh_test (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdhWrapDelegNoFgLeg fun pa2 sm bSt sid =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa2 sm
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.testB M bSt sid))) = true :=
  rfl

private theorem small_gdh_reveal (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdhWrapDelegNoFgLeg fun pa2 sm bSt sid =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa2 sm
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealB M bSt sid))) = true :=
  rfl

private theorem small_gdh_regKey :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdhWrapDelegNoFgLeg fun pa2 sm bSt sk =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapSim2 pa2
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.registerGdhB sm bSt sk))) = true :=
  rfl

private theorem small_gdh_revSpk (M : ℕ) :
    compSmallB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlSigDdhKeyInd
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdhWrapDelegNoFgLeg fun pa2 sm bSt x =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa2 sm
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealSpkB M bSt x))) = true :=
  rfl

/-- Free-variable `dispatchKeyIndQ` small-tag lemma: isolates `kiTSupp_dispatchKeyIndQ` on
abstract arms so Lean never unfolds `kiTSupp` on concrete `sig`/`gdh` bodies. -/
private theorem smallTag_dispatchKeyIndQ {S : Setup} {w : ℕ} (hw : 0 < w)
    {σ : Ty pqAtomicSig} (hσ : hasKiR σ = false) (st : σ.denote) (t : KeyIndQuery S)
    (a1 : Comp pqAtomicOps pqSigAndDdhIface [.base (.fin S.N_id), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a2 : Comp pqAtomicOps pqSigAndDdhIface [.base (.fin S.N_id), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a3 : Comp pqAtomicOps pqSigAndDdhIface [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a4 : Comp pqAtomicOps pqSigAndDdhIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a5 : Comp pqAtomicOps pqSigAndDdhIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a6 : Comp pqAtomicOps pqSigAndDdhIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a7 : Comp pqAtomicOps pqSigAndDdhIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a8 : Comp pqAtomicOps pqSigAndDdhIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a9 : Comp pqAtomicOps pqSigAndDdhIface [sidT (ℓ := 0) (Pt := Empty) S, σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a10 : Comp pqAtomicOps pqSigAndDdhIface [PB 192, σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a11 : Comp pqAtomicOps pqSigAndDdhIface [.unit, σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a12 : Comp pqAtomicOps pqSigAndDdhIface [sidT (ℓ := 0) (Pt := Empty) S, σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a13 : Comp pqAtomicOps pqSigAndDdhIface [PB 32, σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    (a14 : Comp pqAtomicOps pqSigAndDdhIface [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), σ, (pqKeyIndCodec S).Q] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ))
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote × σ.denote}
    (hv : v ∈ kiTSupp w hw (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (ht : isSmallKeyIndQuery t = true)
    (h1 : compSmallB a1 = true) (h2 : compSmallB a2 = true) (h4 : compSmallB a4 = true)
    (h7 : compSmallB a7 = true) (h8 : compSmallB a8 = true) (h9 : compSmallB a9 = true)
    (h10 : compSmallB a10 = true) (h11 : compSmallB a11 = true) (h12 : compSmallB a12 = true)
    (h13 : compSmallB a13 = true) (h14 : compSmallB a14 = true) :
    SmallTagKeyIndResp v.1 := by
  rw [kiTSupp_dispatchKeyIndQ] at hv
  have hEnv : ∀ (A : Ty pqAtomicSig) (hA : hasKiR A = false) (a : A.denote),
      EnvSmallVal (.cons a (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
    fun A hA a => ⟨smallRespVal_of_not_hasKiR A a hA,
      smallRespVal_of_not_hasKiR σ st hσ,
      smallRespVal_of_not_hasKiR ((pqKeyIndCodec S).Q) ((pqKeyIndCodec S).qenc t) (hasKiR_keyIndQ S), trivial⟩
  have hHdr : hasKiR (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty))))) = false := by
    dsimp [hdrT, hasKiR]; rfl
  have hHdrNo : hasKiR (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty))))) = false := by
    dsimp [hdrT, hasKiR]; rfl
  have hSid : hasKiR (sidT (ℓ := 0) (Pt := Empty) S) = false := by
    dsimp [sidT, hasKiR]; rfl
  cases t with
  | genSPK _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _ => simp [isSmallKeyIndQuery] at ht
  | initPrin u =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a1 h1 _ (hEnv (.base (.fin S.N_id)) rfl u) hv
  | corruptIK u =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a2 h2 _ (hEnv (.base (.fin S.N_id)) rfl u) hv
  | genOPK u j o =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a4 h4 _
      (hEnv (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk)))) rfl (u, j, o)) hv
  | acceptOPK k j o hd =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a7 h7 _
      (hEnv (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty))))) hHdr (k, j, o, _root_.ReductionDsl.hdrV hd)) hv
  | acceptNoOPK k j l hd =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a8 h8 _
      (hEnv (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty))))) hHdrNo (k, j, l, _root_.ReductionDsl.hdrV hd)) hv
  | testSession sid =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a9 h9 _ (hEnv (sidT (ℓ := 0) (Pt := Empty) S) hSid (_root_.ReductionDsl.sidV sid)) hv
  | roQuery sec =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a10 h10 _ (hEnv (PB 192) rfl sec) hv
  | revealDhSecrets =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a11 h11 _ (hEnv .unit rfl ()) hv
  | revealSessionKey sid =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a12 h12 _ (hEnv (sidT (ℓ := 0) (Pt := Empty) S) hSid (_root_.ReductionDsl.sidV sid)) hv
  | registerKey sk =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a13 h13 _ (hEnv (PB 32) rfl sk) hv
  | revealSpkSk u j =>
    dsimp only at hv
    exact smallTag_of_kiTSupp hw a14 h14 _
      (hEnv (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv))) rfl (u, j)) hv

/-- Every small-query step of `canonKiTSigR.handle` emits a `SmallTagKeyIndResp` response. -/
theorem canonKiTSig_handle_smallTag (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S) (ht : isSmallKeyIndQuery t = true)
    {v : ((pqKeyIndCodec S).R).denote × sig1KeyActiveKindStTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTSigR S b w hw).handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    SmallTagKeyIndResp v.1 := by
  have hv' : v ∈ kiTSupp w hw (sig1KeyKindHandleCH S b) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    rwa [← kiTComp_gsupp_eq_kiTSupp hw (sig1KeyKindHandleCH S b) _]
  unfold sig1KeyKindHandleCH at hv'; dsimp only at hv'
  refine smallTag_dispatchKeyIndQ hw hasKiR_sigSt st t _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv' ht
    (compSmallB_sig_noFg _ _ rfl (small_sig_initPrin _))
    (compSmallB_sig_noFg _ _ rfl (small_sig_corrupt _))
    (compSmallB_sig_noFg _ _ rfl (small_sig_genOpk _))
    (compSmallB_sig_sess _ _ (by decide) (small_sig_acceptOpk S _))
    (compSmallB_sig_sess _ _ (by decide) (small_sig_acceptNoOpk S _))
    (compSmallB_sig_noFg _ _ (by decide) (small_sig_test _))
    ?_ ?_
    (compSmallB_sig_noFg _ _ (by decide) (small_sig_reveal _))
    (compSmallB_sig_noFg _ _ (by decide) small_sig_regKey)
    (compSmallB_sig_noFg _ _ rfl (small_sig_revSpk _))
  · unfold sigKindRoArm
    have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) sig1KeyActiveKindStTy) = true := by decide
    have hSt : hasKiR sig1KeyActiveKindStTy = false := hasKiR_sigSt
    have hSimSh : hasKiR ((embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy).prod
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy) = false := by decide
    have hRun : compSmallB (runAt2 (Γ := [PB 192, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q])
      (.pair (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigGetFgAtomicE (.fst .v1)) (.snd .v1))
      .v0
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roParsedShadowAtomicC
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift1Key
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.keyIndKFuelsOfBudget S b))) = true :=
      compSmallB_runAt2 _ _ _
        (by unfold exprSmallB exprSmallCore; simp [hSimSh])
        (by unfold exprSmallB exprSmallCore; rfl)
        (small_roParsedShadow _)
    unfold compSmallB
    simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · unfold compSmallB exprSmallB exprSmallCore
      simp [hP, hasKiR_kiRTy, isKiRTy_kiRTy, exprSmallCore, atomicRNoneE, Expr.v1]
    · unfold compSmallB
      simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      refine ⟨hRun, ?_⟩
      unfold compSmallB exprSmallB exprSmallCore
      simp [hP, hSt, hasKiR_kiRTy, exprSmallCore, Expr.v0]
  · unfold compSmallB exprSmallB exprSmallCore
    have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) sig1KeyActiveKindStTy) = true := by decide
    simp [hP, hasKiR_kiRTy, isKiRTy_kiRTy, exprSmallCore, atomicRNoneE, Expr.v1]

/-- Every small-query step of `canonKiTGdhR.handle` emits a `SmallTagKeyIndResp` response. -/
theorem canonKiTGdh_handle_smallTag (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) (ht : isSmallKeyIndQuery t = true)
    {v : ((pqKeyIndCodec S).R).denote × gdh1KeyActiveKindStateTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hw).handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    SmallTagKeyIndResp v.1 := by
  have hv' : v ∈ kiTSupp w hw (gdh1KeyKindHandleCH S b) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    rwa [← kiTComp_gsupp_eq_kiTSupp hw (gdh1KeyKindHandleCH S b) _]
  unfold gdh1KeyKindHandleCH at hv'; dsimp only at hv'
  refine smallTag_dispatchKeyIndQ hw hasKiR_gdhSt st t _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv' ht
    (compSmallB_gdh_noFg _ _ rfl (small_gdh_initPrin _))
    (compSmallB_gdh_noFg _ _ rfl (small_gdh_corrupt _))
    (compSmallB_gdh_noFg _ _ rfl (small_gdh_genOpk _))
    (compSmallB_gdh_sess _ _ (by decide) (small_gdh_acceptOpk S _))
    (compSmallB_gdh_sess _ _ (by decide) (small_gdh_acceptNoOpk S _))
    (compSmallB_gdh_noFg _ _ (by decide) (small_gdh_test _))
    ?_ ?_
    (compSmallB_gdh_noFg _ _ (by decide) (small_gdh_reveal _))
    (compSmallB_gdh_noFg _ _ (by decide) small_gdh_regKey)
    (compSmallB_gdh_noFg _ _ rfl (small_gdh_revSpk _))
  · unfold gdhKindRoArm
    have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) gdh1KeyActiveKindStateTy) = true := by decide
    have hSt : hasKiR gdh1KeyActiveKindStateTy = false := hasKiR_gdhSt
    have hSimSh : hasKiR Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy = false := by decide
    have hRun : compSmallB (runAt2 (Γ := [PB 192, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q])
      (A := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy)
      (.pair (.snd (.fst (.fst (.fst .v1)))) (.snd .v1))
      .v0
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roParsedShadowAtomicC
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift1Key
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.keyIndKFuelsOfBudget S b))) = true :=
      compSmallB_runAt2 _ _ _
        (by unfold exprSmallB exprSmallCore; simp [hSimSh])
        (by unfold exprSmallB exprSmallCore; rfl)
        (small_roParsedShadow _)
    unfold compSmallB
    simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    refine ⟨hRun, ?_⟩
    unfold compSmallB exprSmallB exprSmallCore
    simp [hP, hSt, hasKiR_kiRTy, exprSmallCore, Expr.v0]
  · unfold compSmallB exprSmallB exprSmallCore
    have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) gdh1KeyActiveKindStateTy) = true := by decide
    simp [hP, hasKiR_kiRTy, isKiRTy_kiRTy, exprSmallCore, atomicRNoneE, Expr.v1]

/-! ## §4. Tight `2 ^ 27` Hybrid `sig` & `gdh` Linkers (`hybrid_sig_link_tight`, `hybrid_gdh_link_tight`) -/

set_option linter.style.haveILetI false in
private theorem hndlLoop_of_phaseFacts {S : Setup} {b : QueryBudget} {w n : ℕ}
    {rIn out : Ty pqAtomicSig}
    {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (_root_.SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) rIn.denote Unit Bool out.denote}
    (hGameEq : wire.game = keyIndGame S)
    (hw0 : 0 < w)
    {B : ℕ} {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps}
    {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC pqAtomicOps (kiSdJ w hw0)}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out}
    {rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode} {ks : List ℕ}
    (P : letI := (kiSdWS w hw0).domCodec
         letI := (kiSdWS w hw0).pairCodec
         @Arm1PhaseFacts _ _ _ _ _ _ _ _ (kiSdJ w hw0)
           (kiSdWS w hw0).domCodec (kiSdWS w hw0).pairCodec _ _ _
           b w n (keyIndNIO n) (keyIndKindCounts b) wire
           (Computational.Proofs.WordRAM.Session.LiftCompile.wireBridgeT (kiSdJ w hw0)) B sEnc
           (keyIndNativeSigDdhAns keyIndAnsCap) E EC Rd rc ks)
    (SInv : Rd.σ.denote → Prop)
    (hLenResp : ∀ (s : Rd.σ.denote) (t : KeyIndQuery S),
      ((keyIndGame S).encQ t).length ≤ n → SInv s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
        (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧
        SInv v.2) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    ∀ k rem snap,
      RAMHandleLoopHonestResp wire
        (Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels
          (compileRedB B w E EC Rd rc) ks)
        w RAMMacros.none 2 n SigDdhAnsHonest k rem snap →
      (∃ s, P.Inv k rem snap s ∧ P.Reach k rem s ∧ SInv s) →
      HndlRAMHandleLoopHonestResp wire
        (Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels
          (compileRedB B w E EC Rd rc) ks)
        w RAMMacros.none 2 n (hybridShcrAnsBudget S) SigDdhAnsHonest k rem snap
  | 0, _, _, _, _ => trivial
  | k + 1, rem, snap, hHon, ⟨s, hInv, hRch, hSInv⟩ => by
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      intro t kk hkind hrem hq p hp
      have hUnbSup : ∀ {α : Type} (oa' : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α),
          Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest SigDdhAnsHonest oa' =
            supportHonest SigDdhAnsHonest oa' := fun _ => by
        unfold Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest supportHonest; congr 2
      obtain ⟨hCanon, -, hHonNext⟩ := hHon t kk hkind hrem hq p (hUnbSup _ ▸ hp)
      have hStep := P.step k rem snap s t kk hkind hrem hq hInv hRch
      have hEv := evalRAMPhase_honest_of_phaseOKG_iso (kiSdWS w hw0).wireIso w RAMMacros.none sEnc
        (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ Rd.handle _ id _ hStep SigDdhAnsHonest
        (sigDdhAnsHonest_to_keyIndNativeSigDdhAns hw0)
        (fun out snap' =>
          (∃ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
            (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
            wire.game.decR t out = (pqKeyIndCodec S).rdec t v.1 ∧
            P.Inv k (Function.update rem kk (rem kk - 1)) snap' v.2 ∧
            P.Reach k (Function.update rem kk (rem kk - 1)) v.2))
        (fun _ _ v hv hRel => ⟨v, hv, hRel.1, hRel.2, P.reachStep k rem s t kk hkind hrem hq hRch v hv⟩)
        p (hUnbSup _ ▸ hp)
      obtain ⟨v, hv, hDecEq, hInv', hRch'⟩ := hEv
      obtain ⟨hLenV, hSInv'⟩ := hLenResp s t (hGameEq ▸ hq) hSInv v hv
      have hLen : p.1.length ≤ hybridShcrAnsBudget S t := by
        rw [hCanon, hDecEq]; exact hLenV
      exact ⟨hCanon, hLen, hndlLoop_of_phaseFacts hGameEq hw0 P SInv hLenResp k _ p.2 hHonNext ⟨v.2, hInv', hRch', hSInv'⟩⟩

set_option linter.style.haveILetI false in
private theorem hndlChain_of_phaseFacts {S : Setup} {b : QueryBudget} {w n : ℕ}
    {rIn out : Ty pqAtomicSig} {honestIn : rIn.denote → Prop}
    {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (_root_.SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) rIn.denote Unit Bool out.denote}
    (hGameEq : wire.game = keyIndGame S)
    (hw0 : 0 < w)
    {B : ℕ} {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps}
    {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC pqAtomicOps (kiSdJ w hw0)}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out}
    {rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode} {ks : List ℕ}
    (P : letI := (kiSdWS w hw0).domCodec
         letI := (kiSdWS w hw0).pairCodec
         @Arm1PhaseFacts _ _ _ _ _ _ _ _ (kiSdJ w hw0)
           (kiSdWS w hw0).domCodec (kiSdWS w hw0).pairCodec _ _ _
           b w n (keyIndNIO n) (keyIndKindCounts b) wire
           (Computational.Proofs.WordRAM.Session.LiftCompile.wireBridgeT (kiSdJ w hw0)) B sEnc
           (keyIndNativeSigDdhAns keyIndAnsCap) E EC Rd rc ks)
    (hHon0 : Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.RAMHandleChainHonestResp wire
      (Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels (compileRedB B w E EC Rd rc) ks)
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n honestIn SigDdhAnsHonest)
    (hInFit : ∀ x, honestIn x → (wire.cIn.encode x).length ≤ keyIndNIO n)
    (SInv : Rd.σ.denote → Prop)
    (hInitSInv : ∀ x, ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval Rd.init (.cons x .nil)), SInv v.2)
    (hLenResp : ∀ (s : Rd.σ.denote) (t : KeyIndQuery S),
      ((keyIndGame S).encQ t).length ≤ n → SInv s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
        (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧
        SInv v.2) :
    HndlRAMHandleChainHonestResp wire
      (Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels (compileRedB B w E EC Rd rc) ks)
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hybridShcrAnsBudget S)
      honestIn SigDdhAnsHonest := by
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  have hUnbSup : ∀ {α : Type} (oa' : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α),
      Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest SigDdhAnsHonest oa' =
        supportHonest SigDdhAnsHonest oa' := fun _ => by
    unfold Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest supportHonest; congr 2
  intro x hx p₀ hp₀
  have hHonLoop := hHon0 x hx p₀ (hUnbSup _ ▸ hp₀)
  have hXIO := hInFit x hx
  have hGood0 : ∃ s, P.Inv b.q_total (keyIndKindCounts b) p₀.2 s ∧ P.Reach b.q_total (keyIndKindCounts b) s ∧ SInv s :=
    evalRAMPhase_honest_of_phaseOKG_iso (kiSdWS w hw0).wireIso w RAMMacros.none sEnc
      (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ Rd.init _ id _
      (P.init x hXIO) SigDdhAnsHonest (sigDdhAnsHonest_to_keyIndNativeSigDdhAns hw0)
      (fun _ snap' => ∃ s, P.Inv b.q_total (keyIndKindCounts b) snap' s ∧ P.Reach b.q_total (keyIndKindCounts b) s ∧ SInv s)
      (fun _ _ v hv hR => ⟨v.2, hR.2, P.reachInit x hXIO v hv, hInitSInv x v hv⟩) p₀ (hUnbSup _ ▸ hp₀)
  exact hndlLoop_of_phaseFacts hGameEq hw0 P SInv hLenResp b.q_total (keyIndKindCounts b) p₀.2 hHonLoop hGood0

set_option linter.constructorNameAsVariable false in
private theorem kiTSig_hndlHonestResp_hybrid {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    HndlRAMHandleChainHonestResp (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hybridShcrAnsBudget S)
      SigInHonest SigDdhAnsHonest := by
  have hHon0 := (keyIndSigCHT_closed S b w n hs hb).honestResp
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n] at hHon0 ⊢
  exact hndlChain_of_phaseFacts rfl (by have := hs.1.1; omega)
    (kiTSig_phaseFacts_closed S b hs) hHon0 (sigIn_fit (keyIndGame S) n)
    SigStateShort (fun pk _ hv => canonKiTSig_init_short_any S b (by have := hs.1.1; omega) pk hv)
    (fun s t hq hSInv v hv => by
      have hShort := canonKiTSig_handle_short S b (by have := hs.1.1; omega) hs.2.2.1 s t hSInv hq hv
      exact ⟨keyIndRespShort_encode_len_le_hybrid t hShort.1
        (fun ht => canonKiTSig_handle_smallTag S b (by have := hs.1.1; omega) s t ht hv), hShort.2.2.2⟩)

set_option linter.constructorNameAsVariable false in
private theorem kiTGdh_hndlHonestResp_hybrid {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    HndlRAMHandleChainHonestResp (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hybridShcrAnsBudget S)
      GdhInHonest SigDdhAnsHonest := by
  have hHon0 := (keyIndGdhCHT_closed S b w n hs hb).honestResp
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n] at hHon0 ⊢
  exact hndlChain_of_phaseFacts rfl (by have := hs.1.1; omega)
    (kiTGdh_phaseFacts_closed S b hs hb) hHon0 (gdhIn_fit (keyIndGame S) n)
    GdhStepStateShort (fun uv _ hv => canonKiTGdh_init_short_any S b (by have := hs.1.1; omega) uv hv)
    (fun s t hq hSInv v hv => by
      have hShort := canonKiTGdh_handle_short S b (by have := hs.1.1; omega) hs.2.2.1 s t hSInv hq hv
      exact ⟨keyIndRespShort_encode_len_le_hybrid t hShort.1
        (fun ht => canonKiTGdh_handle_smallTag S b (by have := hs.1.1; omega) s t ht hv), hShort.2.2.2⟩)

theorem keyInd_sig_hndlTightCert1_27 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    HndlTightCert1 (2 ^ 27) (canonKeyIndHeadlineRedsT S b w n).sig := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  exact HndlTightCert1.of_raw (nfbN₀ := 44) (K_pc := 21)
    (keyInd_sig_rawStats hs (canonKeyIndHeadlineFuels S b n)) natFieldBits_two_pow_20_le

theorem keyInd_gdh_hndlTightCert1_27 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    HndlTightCert1 (2 ^ 27) (canonKeyIndHeadlineRedsT S b w n).gdh := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  exact HndlTightCert1.of_raw (nfbN₀ := 44) (K_pc := 21)
    (keyInd_gdh_rawStats hs (canonKeyIndHeadlineFuels S b n)) natFieldBits_two_pow_20_le

/-- Build a `HndlLinkGameCtx` at `maxAns := n`, `ansA := hybridShcrAnsBudget S`, `nIO := keyIndNIO n`
for a classical hybrid `KeyInd` adversary. -/
theorem mkHybridKeyIndCtxAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hn : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n))
    (hDA : Fits w D_A)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hybridShcrAnsBudget S)
      T_A b.q_total D_A A.1.run) :
    HndlLinkGameCtx (keyIndSpec S) S P b addrBound w n n (hybridShcrAnsBudget S) (keyIndNIO n)
      b.q_ro T_A D_A (keyIndKindCounts b) (keyIndGame S) A.1.run (KeyIndAdvOK S b) :=
  { hP, hSpqr, hLawG := lawful_keyIndQuery S,
    hEncPos := fun t => by
      cases t <;>
        (simp only [BitCodec.encode, enc, List.length_append, List.length_cons, List.length_nil]
         omega),
    hSigG := fun _ _ => rfl, hGameEnc := rfl, hGameKindLt := fun t => (keyIndQueryKind t).isLt,
    hw, hAddrLo, hAddrHi, hnMin := hn, hnMax, hnLeAns := le_rfl,
    hnAnsIO := by unfold keyIndNIO; omega,
    hqOff := Nat.le_add_right b.q_ro b.q_roRoot, hOK, hDA,
    hCountsLe := ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩,
    hAdv := hA, hAdvBnd := keyIndBoundedAdv_advGameBounded A hA.2, hAdvOK := A.2 }

/-- **Tight `2 ^ 27` hybrid `sig` native linker** at `ansA := hybridShcrAnsBudget S`, `nIO := keyIndNIO n`. -/
theorem hybrid_sig_link_tight
    {S : Setup} {P : Primitives} {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n))
    (hDA : Fits w D_A) (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hybridShcrAnsBudget S)
      T_A b.q_total D_A A.1.run) :
    let q_sig := 2 * min S.N_spk_tot S.N_recv
    let q_ddh := gdhQueryBudget S b
    let q_prim := gdhPrimQueryBudget S b
    let R_sig := (canonKeyIndHeadlineRedsT S b w n).sig
    ∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ q_sig ∧ sigNat.q_ddh ≤ q_ddh ∧ sigNat.q_prim ≤ q_prim) ∧
      GapSigNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A (keyIndNIO n)) (pqxdhDescH (2 ^ 27) D_A) sigNat ∧
      GapSigEufCma P P.isValidDhTriple (sigAdvOf w R_sig (keyIndGame S) A.1.run b.q_total q_sig q_ddh q_prim) ≤
        GapSigEufCma P P.isValidDhTriple sigNat := by
  intro q_sig q_ddh q_prim R_sig
  have hCtx := mkHybridKeyIndCtxAt hP hSpqr hs.1 hAddrLo hAddrHi hs.2.1 hs.2.2.1 hOK hDA A hA
  have hF := Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT.ki_sig_fuels_okT S b hs
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline.canonKeyIndSplitNums S b)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline.canonKeyIndSplitOK S b).sig
  have hCH := keyIndSigCHT_closed S b w n hs hb
  have hQC := (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed.keyIndQueryCapHypsT_closed S).sig b w n hs hb
  have hEqR : R_sig = (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT.keyIndPqMFRedsTOf S b hs.1.1 n
      (canonKeyIndHeadlineFuels S b n)).sig := by
    dsimp only [R_sig]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  have hArm : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes.CanonArm1PhaseOK S b w n (keyIndNIO n) b.q_ro
      (keyIndKindCounts b) pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim]
      (sigWire (keyIndGame S)) R_sig (Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.KeyIndAdvOK S (clampBudget b)) :=
    ⟨hEqR.symm ▸ hF.1, hEqR.symm ▸ hF.2.1, hEqR.symm ▸ hF.2.2, hCH.chain_halts, hCH.honestResp, hQC.queryCaps⟩
  have hRaw := keyInd_sig_rawStats hs (canonKeyIndHeadlineFuels S b n)
  have hResPlain := res1ForAbstract_of_canonArm1
    (D_red := 256 * R_sig.descBits)
    le_rfl (by rw [hEqR, hRaw.r_eq]; decide) (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  have hRes : HndlRes1 S b w n (hybridShcrAnsBudget S) (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim]
      (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b) :=
    { budgetAndChain := hResPlain.budgetAndChain
      honestResp := kiTSig_hndlHonestResp_hybrid hs hb
      queryCaps := fun x hx hxLen oa hBnd hAdvOK j =>
        hResPlain.queryCaps x hx hxLen oa hBnd (keyIndAdvOK_clampBudget hAdvOK) j }
  let linkCaps : Fin 4 → ℕ := ![q_prim, q_sig, q_ddh, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      ∃ i : Fin 3, (∀ q, clsPredThreeRightSum j q = sigChalPreds i q) ∧
        linkCaps j = (![q_sig, q_ddh, q_prim] : Fin 3 → ℕ) i := by
    rintro ⟨_ | _ | _ | _, hj4⟩ hj
    · exact ⟨2, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨0, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨1, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · simp [modeNumClasses] at hj; omega
  obtain ⟨g, hTarget, hQB, hObsH, -⟩ :=
    hndlLink1_core_tight (Q_L := q_sig + q_ddh + q_prim) (n_in := ramWireMin) hCtx
      (([] : Bytes), ([] : Bytes)) (sigWire (keyIndGame S)) R_sig (keyInd_sig_hndlTightCert1_27 hs)
      le_rfl (by decide) (lawfulBitCodec_prod lawful_bytes lawful_bytes)
      rfl rfl rfl rfl rfl pqChalAnsBudget_eq_sigAndDdh
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh) (by decide)
      (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := hs.1.1; omega))
      hCapMap (by simp [modeCapTotal, linkCaps]; omega)
      (2 ^ 10) 15 15 (fun {r_A} dfltB basePC => hybridAnsCapFallbackCode (r_R := R_sig.r) (r_A := r_A) dfltB basePC)
      (by have : 2 ^ 16 ≤ n := hs.2.1; omega) (by decide)
      (fun stageB dfltB _ => hybridAnsCapFallback_spec S w n stageB dfltB hs.1.1 hs.2.1) hRes
  let sigNat : GapSigEufCmaAdv :=
    { run := fun pk => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g pk)
      q_sig := q_sig, q_ddh := q_ddh, q_prim := q_prim }
  refine ⟨sigNat, ⟨⟨?_, ?_, ?_⟩, le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ => rfl⟩, ?_⟩
  · intro pk; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB pk ⟨1, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · intro pk; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB pk ⟨2, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · intro pk; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB pk ⟨0, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · suffices hExp : gapSigEufCmaExp P P.isValidDhTriple
        (sigAdvOf w R_sig (keyIndGame S) A.1.run b.q_total q_sig q_ddh q_prim) =
      gapSigEufCmaExp P P.isValidDhTriple sigNat by unfold GapSigEufCma; rw [hExp]
    unfold gapSigEufCmaExp
    refine OracleComp.bind_congr_of_forall_mem_support _ fun sk _ => ?_
    set pk := P.sigPkGen sk; obtain ⟨hHonPk, hFitPk⟩ := sigPkGen_honest_and_fit hP sk
    set sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := fun (.sign m) => do
      let r ← liftM sampleRandom64; let sig := P.sigSign sk m r; modify (m :: ·); return sig
    set ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := fun (X, Y, Z) =>
      pure (P.isValidDhTriple X Y Z)
    let chalImplS : QueryImpl (primSpec + sigAndDdhSpec) (StateT (List Bytes) ProbComp) :=
      (fun q₁ => ((SignalPqxdh.primBaseImpl P).liftTarget (StateT (List Bytes) ProbComp)) (.inr q₁)) +
        (sigImpl + ddhImpl)
    have hBSig : sigAndDdhAnsBudget =
        ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec) (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by
      funext x; rcases x with _ | _ <;> rfl
    have hHonChal : ∀ s : List Bytes, True →
        ∀ (q : (primSpec + sigAndDdhSpec).Domain) out, out ∈ support ((chalImplS q).run s) →
          (SigDdhAnsHonest q out.1 ∧ ShortAnsAt (primSpec + sigAndDdhSpec)
            (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q out.1) ∧ True := by
      intro s _ q out hout; refine ⟨?_, trivial⟩
      rcases q with q₁ | (⟨⟨m⟩⟩ | ⟨X, Y, Z⟩)
      · obtain ⟨ha, -⟩ := primBaseImpl_liftTarget_inr_mem hout
        exact ⟨⟨P, hP, hSpqr, ha⟩, (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt hP hSpqr q₁ out.1 ha)⟩
      · change out ∈ support ((sigImpl (.sign m)).run s) at hout
        simp only [sigImpl, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
        obtain ⟨⟨r, _⟩, -, rfl, -⟩ := hout; have hSL := sigSign_byte_len hP sk m r
        refine ⟨hSL, ?_⟩
        rw [shortAnsAt_sum_inr_iff, hBSig, shortAnsAt_sum_inl_iff]; unfold ShortAnsAt
        change (BitCodec.encode (SigQuery.sign m) ++ BitCodec.encode (P.sigSign sk m r)).length ≤ _
        rw [List.length_append, encode_bytes_len, hSL]; exact Nat.add_le_add_left (by dsimp; decide) _
      · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout
        simp only [ddhImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
        refine ⟨trivial, ?_⟩
        rw [shortAnsAt_sum_inr_iff, hBSig, shortAnsAt_sum_inr_iff]; unfold ShortAnsAt
        change (BitCodec.encode (X, Y, Z) ++ BitCodec.encode (P.isValidDhTriple X Y Z)).length ≤ _
        rw [List.length_append, encode_bool_len]; exact Nat.add_le_add_left (by dsimp; decide) _
    refine congrArg (· >>= _) ?_
    dsimp only [sigAdvOf, sigNat, sigWire, OracleRAMTransducer.eval]
    rw [unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]; unfold MainSecurity.capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
    rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
      (fun s hs' q out hout => ⟨(hHonChal s hs' q out hout).1.2, trivial⟩) _ (fun j => by
        have hQ0 := hRes.queryCaps pk hHonPk (by dsimp [sigWire]; exact le_trans hFitPk (le_trans hs.2.1 (by unfold keyIndNIO; omega)))
          A.1.run hCtx.hAdvBnd hCtx.hAdvOK j
        rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
        fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;>
          simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, sigChalPreds] at ht ⊢)) [] trivial]
    exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run P) hHonChal
      (hObsH pk hFitPk hHonPk).symm [] trivial

/-- **Tight `2 ^ 27` hybrid `gdh` native linker** at `ansA := hybridShcrAnsBudget S`, `nIO := keyIndNIO n`. -/
theorem hybrid_gdh_link_tight
    {S : Setup} {P : Primitives} {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n))
    (hDA : Fits w D_A) (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hybridShcrAnsBudget S)
      T_A b.q_total D_A A.1.run) :
    let q_ddh := gdhQueryBudget S b
    let q_sig := 2 * min S.N_spk_tot S.N_recv
    let q_prim := gdhPrimQueryBudget S b
    let R_gdh := (canonKeyIndHeadlineRedsT S b w n).gdh
    ∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ q_ddh ∧ gdhNat.q_sig ≤ q_sig ∧ gdhNat.q_prim ≤ q_prim) ∧
      GapDhNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A (keyIndNIO n)) (pqxdhDescH (2 ^ 27) D_A) gdhNat ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh (keyIndGame S) A.1.run b.q_total q_ddh q_sig q_prim) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat := by
  intro q_ddh q_sig q_prim R_gdh
  have hCtx := mkHybridKeyIndCtxAt hP hSpqr hs.1 hAddrLo hAddrHi hs.2.1 hs.2.2.1 hOK hDA A hA
  have hF := Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT.ki_gdh_fuels_okT S b hs
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline.canonKeyIndSplitNums S b)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline.canonKeyIndSplitOK S b).gdh
  have hCH := keyIndGdhCHT_closed S b w n hs hb
  have hQC := (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed.keyIndQueryCapHypsT_closed S).gdh b w n hs hb
  have hEqR : R_gdh = (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT.keyIndPqMFRedsTOf S b hs.1.1 n
      (canonKeyIndHeadlineFuels S b n)).gdh := by
    dsimp only [R_gdh]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  have hArm : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes.CanonArm1PhaseOK S b w n (keyIndNIO n) b.q_ro
      (keyIndKindCounts b) pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim]
      (gdhWire (keyIndGame S)) R_gdh (Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.KeyIndAdvOK S (clampBudget b)) :=
    ⟨hEqR.symm ▸ hF.1, hEqR.symm ▸ hF.2.1, hEqR.symm ▸ hF.2.2, hCH.chain_halts, hCH.honestResp, hQC.queryCaps⟩
  have hRaw := keyInd_gdh_rawStats hs (canonKeyIndHeadlineFuels S b n)
  have hResPlain := res1ForAbstract_of_canonArm1
    (D_red := 256 * R_gdh.descBits)
    le_rfl (by rw [hEqR, hRaw.r_eq]; decide) (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  have hRes : HndlRes1 S b w n (hybridShcrAnsBudget S) (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim]
      (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b) :=
    { budgetAndChain := hResPlain.budgetAndChain
      honestResp := kiTGdh_hndlHonestResp_hybrid hs hb
      queryCaps := fun x hx hxLen oa hBnd hAdvOK j =>
        hResPlain.queryCaps x hx hxLen oa hBnd (keyIndAdvOK_clampBudget hAdvOK) j }
  let linkCaps : Fin 4 → ℕ := ![q_prim, q_sig, q_ddh, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      ∃ i : Fin 3, (∀ q, clsPredThreeRightSum j q = gdhChalPreds i q) ∧
        linkCaps j = (![q_ddh, q_sig, q_prim] : Fin 3 → ℕ) i := by
    rintro ⟨_ | _ | _ | _, hj4⟩ hj
    · exact ⟨2, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨1, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨0, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · simp [modeNumClasses] at hj; omega
  obtain ⟨g, hTarget, hQB, -, hObsP⟩ :=
    hndlLink1_core_tight (Q_L := q_ddh + q_sig + q_prim) (n_in := ramWireMin) hCtx ([] : Bytes)
      (gdhWire (keyIndGame S)) R_gdh (keyInd_gdh_hndlTightCert1_27 hs)
      le_rfl (by decide) lawful_bytes rfl rfl rfl rfl rfl pqChalAnsBudget_eq_sigAndDdh
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh) (by decide)
      (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := hs.1.1; omega))
      hCapMap (by simp [modeCapTotal, linkCaps]; omega)
      (2 ^ 10) 15 15 (fun {r_A} dfltB basePC => hybridAnsCapFallbackCode (r_R := R_gdh.r) (r_A := r_A) dfltB basePC)
      (by have : 2 ^ 16 ≤ n := hs.2.1; omega) (by decide)
      (fun stageB dfltB _ => hybridAnsCapFallback_spec S w n stageB dfltB hs.1.1 hs.2.1) hRes
  let gdhNat : GapDhWithSignAdv :=
    { run := fun U V => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g (U, V))
      q_ddh := q_ddh, q_sig := q_sig, q_prim := q_prim }
  refine ⟨gdhNat, ⟨⟨?_, ?_, ?_⟩, le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ _ => rfl⟩, ?_⟩
  · intro U V; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB (U, V) ⟨2, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · intro U V; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB (U, V) ⟨1, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · intro U V; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB (U, V) ⟨0, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · suffices hExp : gapDhWithSignExp P P.isValidDhTriple P.pow8
        (gdhAdvOf w R_gdh (keyIndGame S) A.1.run b.q_total q_ddh q_sig q_prim) =
      gapDhWithSignExp P P.isValidDhTriple P.pow8 gdhNat by unfold GapDhWithSign; rw [hExp]
    unfold gapDhWithSignExp
    refine OracleComp.bind_congr_of_forall_mem_support _ fun u _ =>
      OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
    set U := P.x25519Base u; set V := P.x25519Base v
    obtain ⟨hHonUV, hFitUV⟩ := x25519Base_pair_honest_and_fit hP u v
    set sigImpl : QueryImpl sigOracleSpec ProbComp := fun (.sign m) => do
      let r ← sampleRandom64; return P.sigSign u m r
    set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
    have hHonImpl : ∀ q a, a ∈ support ((primImpl P + (sigImpl + ddhImpl)) q) →
        SigDdhAnsHonest q a ∧ ShortAnsAt (primSpec + sigAndDdhSpec)
          (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q a := fun q a ha =>
      ⟨by rcases q with q₁ | (⟨⟨m⟩⟩ | _)
          · simp only [QueryImpl.add_apply_inl] at ha; exact ⟨P, hP, hSpqr, ha⟩
          · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, sigImpl, support_bind,
              Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at ha
            obtain ⟨r, -, rfl⟩ := ha; exact sigSign_byte_len hP u m r
          · trivial,
       answersFitAt_sum (primImpl_shortAnsAt hP hSpqr)
         (sigAndDdh_stateless_shortAnsAt hP u P.isValidDhTriple) q a ha⟩
    refine congrArg (· >>= _) ?_
    dsimp only [gdhAdvOf, gdhNat, gdhWire, OracleRAMTransducer.eval]
    rw [unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]; unfold MainSecurity.capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
    change simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + (sigImpl + ddhImpl))) _ = _
    rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (fun q a ha => (hHonImpl q a ha).2) _ fun j => by
      have hQ0 := hRes.queryCaps (U, V) hHonUV
        (by dsimp [gdhWire]; exact le_trans hFitUV (le_trans hs.2.1 (by unfold keyIndNIO; omega)))
        A.1.run hCtx.hAdvBnd hCtx.hAdvOK j
      rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;>
        simp [assocDom, isDdhChalQuery, isSigChalQuery, isPrimQuery, liftChalPred, gdhChalPreds] at ht ⊢)]
    exact (hObsP (U, V) (primImpl P + (sigImpl + ddhImpl)) hFitUV hHonUV hHonImpl).symm

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt
