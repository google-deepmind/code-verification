/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.SitesBudgetV
import Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeCut  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangePq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeUnif  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SigArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap1AuthSigCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer  -- proof-setup: allow-public-import
import Mathlib.Tactic.NormNum
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.BlobAI
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GdhAssemblyH
import Computational.Proofs.WordRAM.Compile.GdhResid1SH
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.PqBlobOps
import Computational.Proofs.WordRAM.Compile.SigAssembly
import Computational.Proofs.WordRAM.Compile.SigAssemblyH
import Computational.Proofs.WordRAM.Compile.SigResid1SH
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound
import Computational.Proofs.WordRAM.Form1.PqT1TightHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigReach
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Unconditional `#11` (`PQ-KI-SIM-sig`) & `#12` (`PQ-KI-SIM-gdh`) Closure Across All `64 ≤ w ≤ 192` (`CanonKiSimCloseT`)

Untrusted, proof-side only (`std3` axioms only). Instantiates `CanonKiSimLeavesT.KiTSigSimHooks`
and `CanonKiSimLeavesT.KiTGdhSimHooks` with **zero residual hypotheses** across **all**
`UnboundedSide S b w n` (`64 ≤ w ≤ 192`, including Regime A `w = 64, q_total = 2 ^ 22` and
`2 ^ 24`, and Regime B `w = 192, n = 2 ^ 20` and `2 ^ 130`), using the frozen budget
`K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`:

1. **Constant-`Bk` `Shp.unif` + `BlobAI.Comp.baseFits_gsupp` Pullback (§1):**
   In `Shp.unif pqCap Bk Nk`, `Nk` bounds both `.nat` values and `.list` lengths while `Bk` only
   appears on `.base` leaves. Keeping `Bk := kiCloseBk n = keyIndNIO n + 65536` **constant**
   across all `b.q_total` queries (`kiCloseBm n = kiCloseBk n + 2 ^ 26 + 100000`) ensures
   `opFitsK * w * (2048 * kiCloseBm n + 1) < 2 ^ 49 < 2 ^ 64 ≤ 2 ^ w` unconditionally, while
   `BlobAI.Comp.baseFits_gsupp` pulls `(kiCloseBk n + 2 ^ 26, Nk_{m+1})` back to
   `(kiCloseBk n, Nk_{m+1})` at every handler step with zero syntactic `Expr` induction.
2. **Unconditional One-Step `SigArmHyp` & Phase `SOK`s (§2):**
   Both `kiSigNm S b n < 2 ^ w` (unconditionally under `UnboundedSide S b w n`) and
   `kiGdhNm S b n < 2 ^ w` (under `UnboundedSide S b w n` and `KeyIndBudgetClamped b`) follow
   without `q_total` caps from `RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n))`
   (`3.48 × 10 ^ 10 * (b.q_total + 1) < 2 ^ w` and `4.24 × 10 ^ 12 * (b.q_on * (b.q_on + 1) + 1) < 2 ^ w`).
3. **Clamped `canonKiTGdh_init_short_any` & `.roQuery` Response Serializer Bound (§3):**
   Proves `canonKiTGdh_init_short_any` for arbitrary (possibly unhonest) `uv` via `clampPhase1`,
   and proves that on `kk = 1` (`.roQuery sec`), `v.1` is always `rNone` or `rDrKey dk` with
   `DrKeyShort dk`, so `5 + (keyIndRSer w []).time v.1 + 5 ≤ 25,610 ≤ 100,000`.
4. **Closed `#11` & `#12` `KernelSim1` and `KeyIndSimHoleHypsT` (§4) + Regime A/B Witnesses (§5):**
   Exports `kiTSig_simHooks_closed`, `kiTGdh_simHooks_closed`, `kiTSig_phaseFacts_closed`,
   `kiTGdh_phaseFacts_closed`, `kiTSig_kernelSim1_closed`, `kiTGdh_kernelSim1_closed`,
   `keyIndSimHoleHypsT_of_shcr_closed`, `kiTSig_dynHooks_of_runHon`, `kiTGdh_dynHooks_of_runHon`,
   and machine-checked Regime A (`w = 64`) and Regime B (`w = 192`) witnesses.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits RAMCfg RAMMacros RAMSnapshot RAMWidthOK
  RAMWordWindow evalRAMPhase ramRunPhase ramTime ramWireMax stepFuel supportAnsAt)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ty Var bits
  pqAtomicOps pqAtomicSamplers pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  Primitives QueryBudget Setup SetupFits32 keyIndSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (PB pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit ramWireMin
  shcrWire sigWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedEnv embedTy embedVal
  exprRename_eval mapExpr_eval projVal projVal_embedVal)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount gdh1KeyActiveStateTy sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdh1KeyKindInitC gdhKindRoArm sig1KeyActiveKindStTy sig1KeyKindInitC sigKindRoArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindHandleCH shcrKeyInd1KeyKindAtomicProgH
   sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndSentinel
  keyIndSentinel_le runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  gdhLift1Key keyIndKFuelsOfBudget parsedMissRespSimE rawMissRespSimE roHitRespSimE
  roParsedPostPosShadowAtomicC roParsedShadowAtomicC roRawFallbackShadowAtomicC simShadowAtomicTy)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (blocks_pbytes_le_iff fits_pbytes_iff)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.BlobAI (Comp.baseFits_gsupp OpsBaseBoundedOn)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.GdhAssemblyH (gdh_arm_c1 gdh_arm_c2 gdh_arm_c3
  gdh_arm_c4 gdh_arm_c5 gdh_arm_c6 gdh_arm_c7 gdh_arm_c8 gdh_arm_c9 gdh_arm_c10 gdh_arm_c11
  gdh_arm_c12 gdh_arm_c13 gdh_arm_c14)
open Computational.Proofs.WordRAM.Compile.GdhResid1SH (gdh_armGlueH gdh_stepSOKH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps EnvSat Sat Shp envSat_cons le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK compFitsW_rename wireEval_rename)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks genIfHooks_ansSound)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pbW pqCap pqCap_mono pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_unif_le unif_mono)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (pq_sampBaseBounded)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.SigAssembly (sig_arm_c1 sig_arm_c2 sig_arm_c4 sig_arm_c9
  sig_arm_c10 sig_arm_c11 sig_arm_c12 sig_arm_c13 sig_arm_c14)
open Computational.Proofs.WordRAM.Compile.SigAssemblyH (sig_arm_c3H sig_arm_c5H sig_arm_c6H
  sig_arm_c7H sig_arm_c8H)
open Computational.Proofs.WordRAM.Compile.SigResid1SH (sig_armGlueH sig_stepSOKH)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed (NatsLe baseFits_of_fits gdhFin_sok
  gdhIdxCap gdhInit_sok gdhNk0 keyIndQ_natsLe pqCap_sound pqOpHooks_pqCap_sound sat_unif_of_fits
  sigDdh_smpSound)
open Computational.Proofs.WordRAM.Form1.PqTagCap1AuthSigCaps (sigFinSOK sigInitSOK sigδ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 pqAuthPrimWireSecW
  pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhFinX (GdhFinStateShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX (GdhStepStateShort
  canonKiTGdh_body_le_kind0_canon canonKiTGdh_body_le_kind1_canon canonKiTGdh_exactX_handle_unif
  canonKiTGdh_handle_short kiTComp_gsupp_eq_kiTSupp mem_kiTSupp_gdh1KeyKindInitC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon (mem_kiTSupp_runAt3
  mem_kiTSupp_runAt4)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndSimHoleHypsT
  KiTGdhPhaseFacts KiTSigPhaseFacts canonKeyIndHeadlineRedsT)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (VarQ opBlobB pq_opsBaseBoundedQ)
open Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit (compOpsB_dispatch)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (compOpsB_eq_sites)

private def opBlobNoVarB : _root_.ReductionDsl.AtomicPureOp → Bool
  | .pbVarint => false
  | o => opBlobB 2 o

private theorem pq_opsBaseBoundedOn_noVar :
    Computational.Proofs.WordRAM.Compile.BlobAI.OpsBaseBoundedOn (O := _root_.ReductionDsl.pqAtomicOps)
      (fun o => opBlobNoVarB o = true) 84 := by
  intro o ho x W hx
  have hne : o ≠ .pbVarint := by rintro rfl; simp [opBlobNoVarB] at ho
  have hb : opBlobB 2 o = true := by cases o <;> simp_all [opBlobNoVarB]
  have hvar : VarQ 0 o x := by cases o <;> first | exact absurd rfl hne | trivial
  simpa only [show max 2 (max 84 (0 + 1)) = 84 by decide] using pq_opsBaseBoundedQ 2 0 o x W ⟨hb, hvar⟩ hx

section NoVar
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

private theorem sigH_handle_compOps_noVar (S : _root_.SignalPqxdh.Setup) (b : _root_.SignalPqxdh.QueryBudget) :
    CompOps (fun o => opBlobNoVarB o = true)
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.sigKeyInd1KeyKindAtomicProgH S b).handle := by
  refine compOps_of_compOpsB (O := _root_.ReductionDsl.pqAtomicOps) opBlobNoVarB _ ?_
  rw [compOpsB_eq_sites]
  show Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB opBlobNoVarB
    (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.sig1KeyKindHandleCH S b) = true
  refine compOpsB_dispatch S rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

private theorem gdhH_handle_compOps_noVar (S : _root_.SignalPqxdh.Setup) (b : _root_.SignalPqxdh.QueryBudget) :
    CompOps (fun o => opBlobNoVarB o = true)
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.fgKeyInd1KeyGapDhKindAtomicProgH S b).handle := by
  refine compOps_of_compOpsB (O := _root_.ReductionDsl.pqAtomicOps) opBlobNoVarB _ ?_
  rw [compOpsB_eq_sites]
  show Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB opBlobNoVarB
    (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.gdh1KeyKindHandleCH S b) = true
  refine compOpsB_dispatch S rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl
end NoVar
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG canonKiTSigNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX (canonKiTSig_body_le_kind0_canon
  canonKiTSig_body_le_kind1_canon canonKiTSig_exactX_handle_unif canonKiTSig_handle_short
  canonKiTSig_init_short_any)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore (DrKeyShort KeyIndRespShort
  SigStateShort kiTSupp_dispatchKeyIndQ mem_kiTSupp_caseOpt_iff mem_kiTSupp_ite'
  mem_kiTSupp_ite_iff noDhSecretsKeyInd_of_respShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (kiTComp kiTSupp
  kiTSupp_compRename mem_kiTSupp_bind mem_kiTSupp_ret mem_kiTSupp_runAt2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT (KiTGdhDynHooks KiTGdhSimHooks KiTSigDynHooks KiTSigSimHooks keyIndSimHoleHypsT_of_simHooks kiTGdhInv kiTGdh_kernelSim1_of_simHooks kiTGdh_phaseFacts_of_simHooks kiTSigInv kiTSig_kernelSim1_of_simHooks kiTSig_phaseFacts_of_simHooks pqCanonWitnessBudgetB_clamped)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (kiCodShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (KiCodShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenBOps (kiArgLenPre sigTargetPk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn1 clampPhase1 needsClamp renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndHeadlineReds canonKeyIndSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigForgery (SigStateForgeryShort
  gsupp_canonKiTruncReSamp_subset_declLe kiDeclAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigReach (pqBaseSampFn_support_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped pqCanonQKind
  two_pow_18_le_keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonWitnessBudgetA
  pqCanonWitnessBudgetB pqCanonWitnessSetup pqCanonWitnessSetup_fits32
  pqCanonTouchedAt_witness_regimeA_w64_n20_q22)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest ShcrIn₁Honest
  SigDdhAnsHonest SigInHonest UnboundedSide keyIndNIO pqChalAnsBudget pqxdhRAMTimeMin
  supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2 pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_time_le)

/-! ## 1. Constant-`Bk` `BaseFits` Pullback (`BlobAI` + `Shp.unif`) -/

public section BaseFitsPullback

/-- Every `kiCodShortAns` answer satisfies `Ty.Fits 1` (since `PB m`'s block size is `1` when
`|y| ≤ m`). -/
theorem kiCodShortAns_fits1 (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote)
    (y : (pqSigAndDdhIface.cod g).denote) (hy : kiCodShortAns g x y) :
    (pqSigAndDdhIface.cod g).Fits 1 y := by
  dsimp only [kiCodShortAns, KiCodShort,
    Computational.Proofs.WordRAM.Form1.PqPrimAnsBound.CodShort] at hy
  rcases g with pt | (m | ⟨⟩)
  · cases pt with
    | x25519 | x25519Base | pow8 | sigPkGen =>
      exact (fits_pbytes_iff 0 Empty 32 1 y).mpr (by simpa using hy)
    | isCanonical | sigVerify _ => trivial
    | sigSign _ =>
      exact (fits_pbytes_iff 0 Empty 64 1 y).mpr (by simpa using hy)
    | kemKeyGen =>
      exact ⟨(fits_pbytes_iff 0 Empty 1568 1 y.1).mpr (by simpa using hy.1),
        (fits_pbytes_iff 0 Empty 3168 1 y.2).mpr (by simpa using hy.2)⟩
    | kemEncaps =>
      rcases y with _ | p
      · trivial
      · have hp := hy p rfl
        exact ⟨(fits_pbytes_iff 0 Empty 32 1 p.1).mpr (by simpa using hp.1),
          (fits_pbytes_iff 0 Empty 1568 1 p.2).mpr (by simpa using hp.2)⟩
    | kemDecaps =>
      rcases y with _ | s
      · trivial
      · have hs := hy s rfl
        exact (fits_pbytes_iff 0 Empty 32 1 s).mpr (by simpa using hs)
    | hkdfDerive96 _ =>
      exact ⟨(fits_pbytes_iff 0 Empty 32 1 y.1).mpr (by simpa using hy.1),
        (fits_pbytes_iff 0 Empty 32 1 y.2.1).mpr (by simpa using hy.2.1),
        (fits_pbytes_iff 0 Empty 32 1 y.2.2).mpr (by simpa using hy.2.2)⟩
  · exact (fits_pbytes_iff 0 Empty 64 1 y).mpr (by simpa using hy)
  · trivial

theorem kiCodShortAns_ansSound {B_A : ℕ} (hB : 1 ≤ B_A) :
    (genIfHooks pqSigAndDdhIface pqCap B_A).AnsSound sEnc kiCodShortAns :=
  genIfHooks_ansSound sEnc pqSigAndDdhIface pqCap pqCap_sound B_A kiCodShortAns
    fun g x y hy => _root_.ReductionDsl.Ty.fits_mono hB _ _ (kiCodShortAns_fits1 g x y hy)

theorem kiCodShortAns_baseFits {W : ℕ} (hW : 1 ≤ W) (g : pqSigAndDdhIface.Tag)
    (x : (pqSigAndDdhIface.dom g).denote) (y : (pqSigAndDdhIface.cod g).denote)
    (hy : kiCodShortAns g x y) :
    (pqSigAndDdhIface.cod g).BaseFits W y :=
  _root_.ReductionDsl.Ty.baseFits_mono hW _ _
    (baseFits_of_fits 1 (pqSigAndDdhIface.cod g) y (kiCodShortAns_fits1 g x y hy))

/-- `authPullA kiDeclAns` equals `kiCodShortAns` definitionally across all `pqSigAndDdhIface` tags. -/
theorem authPullA_kiDeclAns_eq : authPullA kiDeclAns = kiCodShortAns := by
  funext g x y
  rcases g with pt | (m | ⟨⟩)
  · cases pt <;> simp [authPullA, kiDeclAns, kiCodShortAns, KiCodShort, DeclLe,
      Computational.Proofs.WordRAM.Form1.PqPrimAnsBound.CodShort]
  · simp [authPullA, kiDeclAns, kiCodShortAns, KiCodShort, DeclLe,
      _root_.SignalPqxdh.Costed.sigAndDdhOracle]
  · simp [authPullA, kiDeclAns, kiCodShortAns, KiCodShort]

/-- Extracts `t.BaseFits B v` directly from `Sat sEnc t (Shp.unif pqCap B N t) v`. -/
theorem baseFits_of_sat_unif {B N : ℕ} :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      Sat sEnc t (Shp.unif pqCap B N t) v → t.BaseFits B v
  | .base _, _, hv => hv.1
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => trivial
  | .opt _, Option.none, _ => trivial
  | .opt t, Option.some a, hv => baseFits_of_sat_unif t a hv
  | .prod t u, v, hv => ⟨baseFits_of_sat_unif t v.1 hv.1, baseFits_of_sat_unif u v.2 hv.2⟩
  | .sum t _, Sum.inl a, hv => baseFits_of_sat_unif t a hv
  | .sum _ u, Sum.inr b, hv => baseFits_of_sat_unif u b hv
  | .list t, _, hv => fun x hx => baseFits_of_sat_unif t x (hv.2 x hx)
  | .tbl t, _, hv => fun i => baseFits_of_sat_unif t _ (hv i)

/-- **Key `Shp.unif` Pullback:** since `Shp.unif pqCap B N` places `N` on both `.nat` values and
`.list` lengths and places `B` **only** on `.base` leaves, `Sat sEnc t (Shp.unif pqCap B' N t) v`
plus `t.BaseFits B v` immediately yields `Sat sEnc t (Shp.unif pqCap B N t) v`! -/
theorem sat_unif_pull_base {B B' N : ℕ} :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      Sat sEnc t (Shp.unif pqCap B' N t) v → t.BaseFits B v →
      Sat sEnc t (Shp.unif pqCap B N t) v
  | .base b, v, _, hb => ⟨hb, pqCap_sound b v B hb⟩
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, hs, _ => hs
  | .opt _, Option.none, _, _ => trivial
  | .opt t, Option.some a, hs, hb => sat_unif_pull_base t a hs hb
  | .prod t u, v, hs, hb =>
    ⟨sat_unif_pull_base t v.1 hs.1 hb.1, sat_unif_pull_base u v.2 hs.2 hb.2⟩
  | .sum t _, Sum.inl a, hs, hb => sat_unif_pull_base t a hs hb
  | .sum _ u, Sum.inr b, hs, hb => sat_unif_pull_base u b hs hb
  | .list t, _, hs, hb =>
    ⟨hs.1, fun x hx => sat_unif_pull_base t x (hs.2 x hx) (hb x hx)⟩
  | .tbl t, _, hs, hb => fun i => sat_unif_pull_base t _ (hs i) (hb i)

end BaseFitsPullback

/-! ## 2. Constant-`Bk` Schedule, Unconditional `SigArmHyp`, and Phase `SOK`s -/

public section ConstantBkSigArmHyp

/-- Constant `.base` block bound across all `b.q_total` steps (`= n + 2 ^ 18 + 65536`). -/
@[expose] def kiCloseBk (n : ℕ) : ℕ := keyIndNIO n + 65536

/-- Constant one-step `.base` ceiling (`kiCloseBk n + 2 ^ 26 + 100000`, independent of `b.q_total`). -/
@[expose] def kiCloseBm (n : ℕ) : ℕ := kiCloseBk n + sigδ + 100000

/-- Constant one-step I/O ceiling (`2048 * kiCloseBm n`, independent of `b.q_total`). -/
@[expose] def kiCloseKio (n : ℕ) : ℕ := 2048 * kiCloseBm n

/-- Epoch-`m` `.nat`/`.list` bound for `sig` (`m ≤ b.q_total`). -/
@[expose] def kiSigNk (S : Setup) (b : QueryBudget) (n m : ℕ) : ℕ :=
  KeyIndSigGdhHaltsClosed.sigNk0 S b (keyIndNIO n) + m * sigδ

/-- Global `.nat`/`.list` ceiling for `sig`. -/
@[expose] def kiSigNm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  max (kiCloseKio n)
    (KeyIndSigGdhHaltsClosed.sigNk0 S b (keyIndNIO n) + (b.q_total + 2) * sigδ + 100000)

/-- Epoch-`m` `.nat`/`.list` bound for `gdh` (`m ≤ b.q_total`). -/
@[expose] def kiGdhNk (S : Setup) (b : QueryBudget) (n m : ℕ) : ℕ :=
  gdhNk0 S b (keyIndNIO n) + m * sigδ

/-- Global `.nat`/`.list` ceiling for `gdh`. -/
@[expose] def kiGdhNm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  max (kiCloseKio n)
    (gdhNk0 S b (keyIndNIO n) + (b.q_total + 2) * sigδ + 100000)

/-- Initial `.nat` budget `Nin` for `gdhInit_sok` (`Nin + 64 ≤ kiGdhNk S b n 0`). -/
@[expose] def kiGdhNin (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  keyIndNIO n + 17179869184 + 8 * b.q_total + gdhIdxCap S b.q_on

private theorem bits_le_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) (hk : 1 ≤ k) :
    bits x ≤ k := by
  unfold bits
  rcases Nat.eq_zero_or_pos x with rfl | _
  · have : Nat.log 2 0 = 0 := rfl; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h; omega

private theorem two_pow_bits_succ_le (M : ℕ) : 2 ^ (bits M + 1) ≤ 4 * M + 4 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · decide
  · unfold bits
    have h1 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ (Nat.log 2 M + 1 + 1) = 4 * 2 ^ Nat.log 2 M := by
      rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega

private theorem fgActiveTotalIndexCount_le_four_sq (S : Setup) (q_on : ℕ) :
    fgActiveTotalIndexCount S q_on ≤ 4 * (q_on * q_on) := by
  dsimp only [fgActiveTotalIndexCount, _root_.SignalPqxdh.activeIdCount,
    _root_.SignalPqxdh.activeSpkCount, _root_.SignalPqxdh.activeOpkCount,
    _root_.SignalPqxdh.activeSendCount, _root_.SignalPqxdh.activeSendOpkCount]
  have h1 : min q_on S.N_id ≤ q_on := Nat.min_le_left _ _
  have h2 : min q_on S.N_spk_tot ≤ q_on := Nat.min_le_left _ _
  have h3 : min q_on S.N_opk_tot ≤ q_on := Nat.min_le_left _ _
  have h4 : min q_on S.N_send_tot ≤ q_on := Nat.min_le_left _ _
  have h5 : min q_on S.N_send_opk_tot ≤ q_on := Nat.min_le_left _ _
  have m1 := Nat.mul_le_mul h1 h2
  have m2 := Nat.mul_le_mul h4 h2
  have m3 := Nat.mul_le_mul h4 h1
  have m4 := Nat.mul_le_mul h5 h3
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m1 m2) m3) m4)
    (by ring_nf; exact le_rfl)

private theorem gdhIdxCap_le_sq (S : Setup) (q_on : ℕ) :
    gdhIdxCap S q_on ≤ 16 * (q_on * q_on) + 4 := by
  unfold gdhIdxCap
  have h1 := two_pow_bits_succ_le (fgActiveTotalIndexCount S q_on)
  have h2 := fgActiveTotalIndexCount_le_four_sq S q_on
  generalize q_on * q_on = Q at h2 ⊢
  omega

private theorem ramWidthOK_65_lt {w T n : ℕ} (hw64 : 64 ≤ w) (hO : RAMWidthOK w T n) :
    65 * (T + n + 1) < 2 ^ w := by
  unfold RAMWidthOK at hO
  have hlt := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((T + n + 1) * (w + 1)))
    (Nat.pow_le_pow_right (by decide) hO)
  refine lt_of_le_of_lt ?_ hlt
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Constant `kiCloseKio n` fits `w` bits unconditionally for all `64 ≤ w ≤ 192` and
`n ≤ ramWireMax = 2 ^ 20` (`< 2 ^ 49 < 2 ^ 64 ≤ 2 ^ w`). -/
theorem kiCloseKio_fits_w {w n : ℕ} (hW : RAMWordWindow w) (hn : n ≤ ramWireMax) :
    opFitsK * w * (kiCloseKio n + 1) < 2 ^ w := by
  have hw64 := hW.1
  have hw192 := hW.2
  change n ≤ 2 ^ 20 at hn
  have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hlt : opFitsK * w * (kiCloseKio n + 1) < 2 ^ 64 := by
    unfold opFitsK kiCloseKio kiCloseBm kiCloseBk keyIndNIO sigδ
    calc 16 * w * (2048 * (n + 2 ^ 18 + 65536 + 67108864 + 100000) + 1)
        ≤ 16 * 192 * (2048 * (2 ^ 20 + 2 ^ 18 + 65536 + 67108864 + 100000) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192)
            (Nat.add_le_add_right
              (Nat.mul_le_mul_left 2048
                (Nat.add_le_add_right
                  (Nat.add_le_add_right
                    (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) _) _)) 1)
      _ < 2 ^ 64 := by norm_num
  exact lt_of_lt_of_le hlt h64

private theorem pqCap_lt_of_kio {w Bm : ℕ} (hw : 64 ≤ w)
    (hKio : opFitsK * w * (2048 * Bm + 1) < 2 ^ w)
    (x : pqAtomicSig.Base) (hx : pbW x ≤ 65536) :
    pqCap x Bm < 2 ^ w := by
  have hpow64 : 18446744073709551616 ≤ 2 ^ w := by
    have e : (2 : ℕ) ^ 64 = 18446744073709551616 := rfl
    rw [← e]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have h1024 : 2097152 * Bm + 1024 < 2 ^ w := by
    unfold opFitsK at hKio
    have : 1024 * (2048 * Bm + 1) ≤ 16 * w * (2048 * Bm + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  cases x with
  | pbytes m | bytes m =>
    have hm : m.val * Bm ≤ 65536 * Bm := Nat.mul_le_mul_right Bm hx
    simp only [pqCap, Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap,
      _root_.ReductionDsl.AtomicSort.ioCap]
    omega
  | ghostSt | binSt => simp [pbW] at hx
  | _ =>
    simp only [pqCap, Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap,
      _root_.ReductionDsl.AtomicSort.ioCap]
    omega

/-- Simultaneous quadratic-online + linear-total floor on `pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n)`:
holds identically on BOTH `pqxdhRAMTime` and `pqxdhRAMTimeSplit`! -/
theorem pqxdhRAMTimeMin_quad_lin_lb (S : Setup) (b : QueryBudget) (n : ℕ) :
    let mOn := min b.q_on b.q_total
    32637976576 * (mOn * (mOn + 1) + 1) + 268436480 * (b.q_total + 1) ≤
      pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) := by
  dsimp only
  set mOn := min b.q_on b.q_total
  have hmOn : mOn ≤ b.q_total := Nat.min_le_right _ _
  have hnIO : 262144 ≤ keyIndNIO n := two_pow_18_le_keyIndNIO n
  have hqro : b.q_total ≤ b.q_total + b.q_ro := Nat.le_add_right _ _
  have hio1 : 268436480 * (b.q_total + 1) ≤
      1024 * ((b.q_total + b.q_ro + 1) * (keyIndNIO n + 1)) := by
    have h1 : 262145 * (b.q_total + 1) ≤ (b.q_total + b.q_ro + 1) * (keyIndNIO n + 1) := by
      rw [Nat.mul_comm (b.q_total + b.q_ro + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    calc 268436480 * (b.q_total + 1)
        = 1024 * (262145 * (b.q_total + 1)) := by ring
      _ ≤ 1024 * ((b.q_total + b.q_ro + 1) * (keyIndNIO n + 1)) := Nat.mul_le_mul_left 1024 h1
  have hio2 : 268436480 * (b.q_total + 1) ≤
      1024 * ((b.q_total + 1) * (keyIndNIO n + 1)) := by
    have h1 : 262145 * (b.q_total + 1) ≤ (b.q_total + 1) * (keyIndNIO n + 1) := by
      rw [Nat.mul_comm (b.q_total + 1)]
      exact Nat.mul_le_mul_right _ (by omega)
    calc 268436480 * (b.q_total + 1)
        = 1024 * (262145 * (b.q_total + 1)) := by ring
      _ ≤ 1024 * ((b.q_total + 1) * (keyIndNIO n + 1)) := Nat.mul_le_mul_left 1024 h1
  refine le_min ?_ ?_
  · unfold pqxdhRAMTime ramTime
    rw [← Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM]
    have hlead := _root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.stepCostLead_floor_le S b
    have h0 : 498016 * (b.q_total + 1) * (b.q_total + 1) ≤
        _root_.SignalPqxdh.Security.stepCostBudget S b :=
      le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hlead)))
    have hsq : mOn * (mOn + 1) + 1 ≤ (b.q_total + 1) * (b.q_total + 1) := by
      have h1 : mOn * (mOn + 1) ≤ b.q_total * (b.q_total + 1) :=
        Nat.mul_le_mul hmOn (Nat.succ_le_succ hmOn)
      have h2 : b.q_total * (b.q_total + 1) + 1 ≤ (b.q_total + 1) * (b.q_total + 1) := by
        have : (b.q_total + 1) * (b.q_total + 1) =
            b.q_total * (b.q_total + 1) + (b.q_total + 1) := Nat.succ_mul _ _
        omega
      omega
    have h1 : 32637976576 * (mOn * (mOn + 1) + 1) ≤
        _root_.MainSecurity.RAMBound.ramTimeK * _root_.SignalPqxdh.Security.stepCostBudget S b := by
      change _ ≤ 65536 * _root_.SignalPqxdh.Security.stepCostBudget S b
      calc 32637976576 * (mOn * (mOn + 1) + 1)
          ≤ 32637976576 * ((b.q_total + 1) * (b.q_total + 1)) := Nat.mul_le_mul_left _ hsq
        _ = 65536 * (498016 * (b.q_total + 1) * (b.q_total + 1)) := by ring
        _ ≤ 65536 * _root_.SignalPqxdh.Security.stepCostBudget S b := Nat.mul_le_mul_left 65536 h0
    exact le_trans (Nat.add_le_add h1 hio2) (Nat.le_add_right _ _)
  · unfold pqxdhRAMTimeSplit ramTime
    have hd := stepCostBudgetSplitRAM_decomp S b b.q_ro
    dsimp only at hd
    have h1 : 32637976576 * (mOn * (mOn + 1) + 1) ≤
        _root_.MainSecurity.RAMBound.ramTimeK * stepCostBudgetSplitRAM S b b.q_ro := by
      change _ ≤ 65536 * stepCostBudgetSplitRAM S b b.q_ro
      calc 32637976576 * (mOn * (mOn + 1) + 1)
          ≤ 65536 * (587776 * (mOn * (mOn + 1)) + 587776) := by
            have e1 : 32637976576 * (mOn * (mOn + 1) + 1) =
                32637976576 * (mOn * (mOn + 1)) + 32637976576 := by ring
            have e2 : 65536 * (587776 * (mOn * (mOn + 1)) + 587776) =
                38520487936 * (mOn * (mOn + 1)) + 38520487936 := by ring
            rw [e1, e2]
            exact Nat.add_le_add
              (Nat.mul_le_mul_right _ (by norm_num))
              (by norm_num)
        _ ≤ 65536 * stepCostBudgetSplitRAM S b b.q_ro :=
            Nat.mul_le_mul_left 65536 ((Nat.le_add_right _ _).trans hd)
    exact le_trans (Nat.add_le_add h1 hio2) (Nat.le_add_right _ _)

private theorem setupFits32_sum_le {S : Setup} (hFit : SetupFits32 S) :
    S.N_id + S.N_recv + S.N_opk + S.N_no_opk + S.N_send_opk + S.N_send_no_opk ≤ 25769803776 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hFit
  have e : (2 : ℕ) ^ 32 = 4294967296 := rfl
  rw [e] at h1 h2 h3 h4 h5 h6
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add h1 h2) h3) h4) h5) h6) (by norm_num)

/-- **`kiSigNm S b n < 2 ^ w` unconditionally** for all `UnboundedSide S b w n`! -/
theorem kiSigNm_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    kiSigNm S b n < 2 ^ w := by
  obtain ⟨hW, _, hn, hFit, hRW⟩ := hs
  have hS := setupFits32_sum_le hFit
  have h65 := ramWidthOK_65_lt hW.1 hRW
  have hlb := pqxdhRAMTimeMin_quad_lin_lb S b n
  dsimp only at hlb
  have hKio := kiCloseKio_fits_w hW hn
  have hKio_le : kiCloseKio n ≤ opFitsK * w * (kiCloseKio n + 1) :=
    le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_left _ (by unfold opFitsK; have := hW.1; omega))
  refine Nat.max_lt.2 ⟨lt_of_le_of_lt hKio_le hKio, ?_⟩
  set mOn := min b.q_on b.q_total
  have h1 : KeyIndSigGdhHaltsClosed.sigNk0 S b (keyIndNIO n) + (b.q_total + 2) * sigδ + 100000 ≤
      2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 := by
    calc KeyIndSigGdhHaltsClosed.sigNk0 S b (keyIndNIO n) + (b.q_total + 2) * sigδ + 100000
        = (S.N_id + S.N_recv + S.N_opk + S.N_no_opk + S.N_send_opk + S.N_send_no_opk) +
            (8 + sigδ) * b.q_total + (25769803776 + 2 * sigδ + 100000) + keyIndNIO n := by
              unfold KeyIndSigGdhHaltsClosed.sigNk0; ring
      _ ≤ 25769803776 + (8 + sigδ) * b.q_total + (25769803776 + 2 * sigδ + 100000) +
            keyIndNIO n :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hS _) _) _
      _ = (67108872 * b.q_total + 51673925280 + 0) + keyIndNIO n := by unfold sigδ; ring
      _ ≤ (536872960 * b.q_total + 65812826113 + 65275953152 * (mOn * (mOn + 1))) +
            keyIndNIO n :=
            Nat.add_le_add_right
              (Nat.add_le_add
                (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
                (Nat.zero_le _)) _
      _ = 2 * (32637976576 * (mOn * (mOn + 1) + 1) + 268436480 * (b.q_total + 1)) +
            keyIndNIO n + 1 := by ring
      _ ≤ 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlb) _) 1
  exact lt_of_le_of_lt (le_trans h1 (Nat.le_mul_of_pos_left _ (by decide : 0 < 65))) h65

/-- **`kiGdhNm S b n < 2 ^ w` unconditionally** under `UnboundedSide S b w n` and
`KeyIndBudgetClamped b` (`b.q_on ≤ b.q_total`, so `min b.q_on b.q_total = b.q_on`)! -/
theorem kiGdhNm_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    kiGdhNm S b n < 2 ^ w := by
  obtain ⟨hW, _, hn, hFit, hRW⟩ := hs
  have hS := setupFits32_sum_le hFit
  have h65 := ramWidthOK_65_lt hW.1 hRW
  have hlb := pqxdhRAMTimeMin_quad_lin_lb S b n
  dsimp only at hlb
  rw [Nat.min_eq_left hb.2] at hlb
  have hIdx : gdhIdxCap S b.q_on ≤ 16 * (b.q_on * (b.q_on + 1)) + 4 :=
    le_trans (gdhIdxCap_le_sq S b.q_on)
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Nat.le_succ _))) 4)
  have hKio := kiCloseKio_fits_w hW hn
  have hKio_le : kiCloseKio n ≤ opFitsK * w * (kiCloseKio n + 1) :=
    le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_left _ (by unfold opFitsK; have := hW.1; omega))
  refine Nat.max_lt.2 ⟨lt_of_le_of_lt hKio_le hKio, ?_⟩
  have h1 : gdhNk0 S b (keyIndNIO n) + (b.q_total + 2) * sigδ + 100000 ≤
      2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 := by
    calc gdhNk0 S b (keyIndNIO n) + (b.q_total + 2) * sigδ + 100000
        = ((S.N_id + S.N_recv + S.N_opk + S.N_no_opk + S.N_send_opk + S.N_send_no_opk) +
            gdhIdxCap S b.q_on) +
            (8 + sigδ) * b.q_total + (25769803776 + 2 * sigδ + 100000) + keyIndNIO n := by
              unfold gdhNk0 KeyIndSigGdhHaltsClosed.sigNk0; ring
      _ ≤ (25769803776 + (16 * (b.q_on * (b.q_on + 1)) + 4)) +
            (8 + sigδ) * b.q_total + (25769803776 + 2 * sigδ + 100000) + keyIndNIO n :=
            Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hS hIdx) _) _) _
      _ = (67108872 * b.q_total + 51673925284 + 16 * (b.q_on * (b.q_on + 1))) + keyIndNIO n := by
            unfold sigδ; ring
      _ ≤ (536872960 * b.q_total + 65812826113 + 65275953152 * (b.q_on * (b.q_on + 1))) +
            keyIndNIO n :=
            Nat.add_le_add_right
              (Nat.add_le_add
                (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
                (Nat.mul_le_mul_right _ (by norm_num))) _
      _ = 2 * (32637976576 * (b.q_on * (b.q_on + 1) + 1) + 268436480 * (b.q_total + 1)) +
            keyIndNIO n + 1 := by ring
      _ ≤ 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlb) _) 1
  exact lt_of_le_of_lt (le_trans h1 (Nat.le_mul_of_pos_left _ (by decide : 0 < 65))) h65

/-- Generic constant-`Bk` `SigArmHyp` constructor from `Nm < 2 ^ w` and `Nk ≥ sigNk0`. -/
private theorem kiClose_sigArmHyp_of_nm {S : Setup} {b : QueryBudget} {w n Bp Np Nk Nm : ℕ}
    (hs : UnboundedSide S b w n)
    (hNm_lt : Nm < 2 ^ w)
    (hBN : kiCloseKio n ≤ Nm)
    (hNk0 : KeyIndSigGdhHaltsClosed.sigNk0 S b (keyIndNIO n) ≤ Nk)
    (hNkNm : Nk + sigδ + 100000 ≤ Nm)
    (hBp : Bp ≤ kiCloseBk n) (hNp : Np ≤ Nk) :
    SigArmHyp w pqCap 64 S b Bp Np (kiCloseBk n) Nk sigδ
      (kiCloseBm n) Nm (kiCloseKio n) := by
  obtain ⟨hW, _, hn, _, hRW⟩ := hs
  have hw64 := hW.1
  have hw192 := hW.2
  have hKio_lt := kiCloseKio_fits_w hW hn
  have hpow192 : (2 : ℕ) ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hNk_lt192 : Nk < 2 ^ 192 :=
    lt_of_le_of_lt (by omega) (lt_of_lt_of_le hNm_lt hpow192)
  have hbNk_le : bits Nk ≤ kiCloseBk n := by
    have hb := bits_le_of_lt_pow hNk_lt192 (by decide)
    unfold kiCloseBk keyIndNIO; omega
  have hbNp_le : bits Np ≤ kiCloseBk n :=
    (_root_.ReductionDsl.bits_mono hNp).trans hbNk_le
  have hkOn_le : (keyIndKFuelsOfBudget S b).kOn ≤ b.q_total := Nat.min_le_right _ _
  have hkOff_le : (keyIndKFuelsOfBudget S b).kOff ≤ b.q_total := Nat.min_le_right _ _
  have hkFg_le : (keyIndKFuelsOfBudget S b).kFg ≤ b.q_total := Nat.min_le_left _ _
  have hkAvl_le : (keyIndKFuelsOfBudget S b).kAvl ≤ 3 * b.q_total + 1 := by
    dsimp only [keyIndKFuelsOfBudget]
    have := Nat.min_le_right b.q_on b.q_total
    have := Nat.min_le_right b.q_ro b.q_total
    omega
  have hbAvl_le : bits (keyIndKFuelsOfBudget S b).kAvl ≤ 256 := by
    have h65 := ramWidthOK_65_lt hw64 hRW
    have hlb := pqxdhRAMTimeMin_quad_lin_lb S b n
    dsimp only at hlb
    have hkAvl_lt256 : (keyIndKFuelsOfBudget S b).kAvl < 2 ^ 256 := by
      have h192_256 : (2 : ℕ) ^ 192 < 2 ^ 256 := by norm_num
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (lt_of_lt_of_le h65 hpow192) h192_256.le)
      generalize pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) = T at hlb ⊢
      generalize min b.q_on b.q_total * (min b.q_on b.q_total + 1) = Qon at hlb
      omega
    exact bits_le_of_lt_pow hkAvl_lt256 (by decide)
  exact
    { hn := hNm_lt
      hw1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hw64)
      hm := pqCap_mono
      hBp := hBp
      hNp := hNp
      hδ := by unfold sigδ; decide
      hBk := by unfold kiCloseBm; omega
      hNk := hNkNm
      hBN := hBN
      hBk0 := by unfold kiCloseBk; omega
      hCM := caps_unif_le w pqCap (kiCloseBm n) Nm pbW 65536
        (pqCap_lt_of_kio hw64 hKio_lt) hNm_lt
      hL := fun j hj =>
        lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.succ_le_succ hj)) hKio_lt
      hKio := by unfold kiCloseKio; omega
      hBA := by unfold kiCloseBk; omega
      hBkNk := by
        unfold kiCloseBk
        unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0
        omega
      hNid := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hNrecv := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hNopk := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hNnoopk := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hNso := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hNsno := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hkTotal := by
        dsimp only [keyIndKFuelsOfBudget]
        unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hkOn := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hkOff := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hkFg := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hkAvl := by unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0; omega
      hAvlH := by
        dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
        unfold KeyIndSigGdhHaltsClosed.sigNk0 at hNk0
        omega
      hAvl512 := by
        dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
        omega
      hbAvl := hbAvl_le
      hbNp := hbNp_le
      hbNk := hbNk_le }

theorem kiSig_sigArmHyp_step {S : Setup} {b : QueryBudget} {w n Bp Np m : ℕ}
    (hs : UnboundedSide S b w n) (hm : m ≤ b.q_total)
    (hBp : Bp ≤ kiCloseBk n) (hNp : Np ≤ kiSigNk S b n m) :
    SigArmHyp w pqCap 64 S b Bp Np (kiCloseBk n) (kiSigNk S b n m) sigδ
      (kiCloseBm n) (kiSigNm S b n) (kiCloseKio n) := by
  have hm_mul : (m + 1) * sigδ ≤ (b.q_total + 2) * sigδ :=
    Nat.mul_le_mul_right sigδ (by omega)
  have hm_add : m * sigδ + sigδ = (m + 1) * sigδ := by ring
  exact kiClose_sigArmHyp_of_nm hs (kiSigNm_lt_two_pow_w hs)
    (Nat.le_max_left _ _)
    (Nat.le_add_right _ _)
    (le_trans (by unfold kiSigNk; omega) (Nat.le_max_right _ _)) hBp hNp

theorem kiGdh_sigArmHyp_step {S : Setup} {b : QueryBudget} {w n Bp Np m : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (hm : m ≤ b.q_total)
    (hBp : Bp ≤ kiCloseBk n) (hNp : Np ≤ kiGdhNk S b n m) :
    SigArmHyp w pqCap 64 S b Bp Np (kiCloseBk n) (kiGdhNk S b n m) sigδ
      (kiCloseBm n) (kiGdhNm S b n) (kiCloseKio n) := by
  have hm_mul : (m + 1) * sigδ ≤ (b.q_total + 2) * sigδ :=
    Nat.mul_le_mul_right sigδ (by omega)
  have hm_add : m * sigδ + sigδ = (m + 1) * sigδ := by ring
  exact kiClose_sigArmHyp_of_nm hs (kiGdhNm_lt_two_pow_w hs hb)
    (Nat.le_max_left _ _)
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (le_trans (by unfold kiGdhNk; omega) (Nat.le_max_right _ _)) hBp hNp

/-- Every encoded query `t : KeyIndQuery S` with `((keyIndGame S).encQ t).length ≤ n` satisfies
`Sat sEnc (pqKeyIndCodec S).Q (Shp.unif pqCap (kiCloseBk n) Nk (pqKeyIndCodec S).Q)` directly
(without detouring through `wordCodec`). -/
theorem keyIndQ_sat_unif_encQ {S : Setup} {n Nk : ℕ} (hS : SetupFits32 S)
    (hBN : kiCloseBk n ≤ Nk) {t : KeyIndQuery S} (hq : ((keyIndGame S).encQ t).length ≤ n) :
    Sat sEnc (pqKeyIndCodec S).Q (Shp.unif pqCap (kiCloseBk n) Nk (pqKeyIndCodec S).Q)
      ((pqKeyIndCodec S).qenc t) := by
  refine sat_unif_of_fits hBN (pqKeyIndCodec S).Q ((pqKeyIndCodec S).qenc t) ?_
    (keyIndQ_natsLe Nk S t)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have hB32 : 32 ≤ kiCloseBk n := by unfold kiCloseBk; omega
  have hBn : n ≤ kiCloseBk n := by unfold kiCloseBk keyIndNIO; omega
  have fin_fits : ∀ {M : ℕ}, M ≤ 2 ^ 32 → ∀ (i : Fin M),
      (Ty.base (.fin M) : Ty pqAtomicSig).Fits (kiCloseBk n) i := fun hM i => by
    change max 1 (bits i.val) ≤ kiCloseBk n
    have hb := bits_le_of_lt_pow (lt_of_lt_of_le i.isLt hM) (by decide)
    omega
  have pu32_fits : ∀ (x : UInt32), (Ty.base .pu32 : Ty pqAtomicSig).Fits (kiCloseBk n) x :=
    fun _ => by change 1 ≤ kiCloseBk n; omega
  have opt_pu32_fits : ∀ (o : Option UInt32),
      (Ty.opt (.base .pu32) : Ty pqAtomicSig).Fits (kiCloseBk n) o
    | none => trivial
    | some x => pu32_fits x
  have pb_fits : ∀ (m : ℕ+) (bs : Bytes), (BitCodec.encode bs).length ≤ n →
      (PB m).Fits (kiCloseBk n) bs := fun m bs hbs => by
    rw [bytes_encode_length] at hbs
    rw [fits_pbytes_iff]
    have hm1 : 1 ≤ (m : ℕ) := m.pos
    have hlen : bs.length ≤ kiCloseBk n := by omega
    exact le_trans hlen (Nat.le_mul_of_pos_right (kiCloseBk n) hm1)
  cases t with
  | initPrin u | corruptIK u => exact fin_fits h1 u
  | genSPK u j | revealSpkSk u j => exact ⟨fin_fits h1 u, fin_fits h2 j⟩
  | genOPK u j o => exact ⟨fin_fits h1 u, fin_fits h2 j, fin_fits h3 o⟩
  | initiateOPK u i bu =>
    rcases bu with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
    change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++
       BitCodec.encode spkSig ++ BitCodec.encode opkB? ++ BitCodec.encode pqspkId ++
       BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig)).length ≤ n at hq
    simp only [List.length_append] at hq
    refine ⟨fin_fits h1 u, fin_fits h5 i, pb_fits 32 ikB (by omega), pu32_fits spkId,
      pb_fits 32 spkB (by omega), pb_fits 64 spkSig (by omega), ?_, pu32_fits pqspkId,
      pb_fits 1568 pqspkB (by omega), pb_fits 64 pqspkSig (by omega)⟩
    rcases opkB? with _ | ⟨oid, opk⟩
    · trivial
    · have ho : (BitCodec.encode opk).length ≤ (BitCodec.encode (some (oid, opk))).length := by
        change (BitCodec.encode opk).length ≤
          (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length
        simp only [List.length_cons, List.length_append]; omega
      exact ⟨pu32_fits oid, pb_fits 32 opk (by omega)⟩
  | initiateNoOPK u i bu =>
    rcases bu with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++
       BitCodec.encode spkSig ++ BitCodec.encode opkB? ++ BitCodec.encode pqspkId ++
       BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig)).length ≤ n at hq
    simp only [List.length_append] at hq
    refine ⟨fin_fits h1 u, fin_fits h6 i, pb_fits 32 ikB (by omega), pu32_fits spkId,
      pb_fits 32 spkB (by omega), pb_fits 64 spkSig (by omega), ?_, pu32_fits pqspkId,
      pb_fits 1568 pqspkB (by omega), pb_fits 64 pqspkSig (by omega)⟩
    rcases opkB? with _ | ⟨oid, opk⟩
    · trivial
    · have ho : (BitCodec.encode opk).length ≤ (BitCodec.encode (some (oid, opk))).length := by
        change (BitCodec.encode opk).length ≤
          (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length
        simp only [List.length_cons, List.length_append]; omega
      exact ⟨pu32_fits oid, pb_fits 32 opk (by omega)⟩
  | acceptOPK k j o hd =>
    rcases hd with ⟨ik, ek, spkId, opkId?, pqspkId, ct⟩
    change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode o ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
      BitCodec.encode spkId ++ BitCodec.encode opkId? ++ BitCodec.encode pqspkId ++
      BitCodec.encode ct)).length ≤ n at hq
    simp only [List.length_append] at hq
    exact ⟨fin_fits h1 k, fin_fits h2 j, fin_fits h3 o, pb_fits 32 ik (by omega),
      pb_fits 32 ek (by omega), pu32_fits spkId, opt_pu32_fits opkId?, pu32_fits pqspkId,
      pb_fits 1568 ct (by omega)⟩
  | acceptNoOPK k j l hd =>
    rcases hd with ⟨ik, ek, spkId, opkId?, pqspkId, ct⟩
    change (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode l ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
      BitCodec.encode spkId ++ BitCodec.encode opkId? ++ BitCodec.encode pqspkId ++
      BitCodec.encode ct)).length ≤ n at hq
    simp only [List.length_append] at hq
    exact ⟨fin_fits h1 k, fin_fits h2 j, fin_fits h4 l, pb_fits 32 ik (by omega),
      pb_fits 32 ek (by omega), pu32_fits spkId, opt_pu32_fits opkId?, pu32_fits pqspkId,
      pb_fits 1568 ct (by omega)⟩
  | testSession sid | revealSessionKey sid =>
    rcases sid with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩
    · exact ⟨fin_fits h1 u, fin_fits h5 i⟩
    · exact ⟨fin_fits h1 u, fin_fits h6 i⟩
    · exact ⟨fin_fits h1 k, fin_fits h2 j, fin_fits h3 o⟩
    · exact ⟨fin_fits h1 k, fin_fits h2 j, fin_fits h4 l⟩
  | roQuery sec =>
    change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode sec).length ≤ n at hq
    simp only [List.length_append] at hq
    exact pb_fits 192 sec (by omega)
  | revealDhSecrets => trivial
  | registerKey sk =>
    change (BitCodec.encode (12 : ℕ) ++ BitCodec.encode sk).length ≤ n at hq
    simp only [List.length_append] at hq
    exact pb_fits 32 sk (by omega)

/-- One-step `SOK` for `(sigKeyInd1KeyKindAtomicProgH S b).handle` at `(kiCloseBk n, kiSigNk S b n m)`. -/
theorem sigH_step_sok_at {S : Setup} {b : QueryBudget} {w n m : ℕ}
    (hs : UnboundedSide S b w n) (hm : m < b.q_total) :
    let Bk := kiCloseBk n
    let Nk := kiSigNk S b n m
    SOK w sEnc kiCodShortAns
      (.cons (Shp.unif pqCap Bk Nk sig1KeyActiveKindStTy)
        (.cons (Shp.unif pqCap Bk Nk (pqKeyIndCodec S).Q) .nil))
      (sigKeyInd1KeyKindAtomicProgH S b).handle
      (Shp.unif pqCap (Bk + sigδ) (Nk + sigδ)
        (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)) := by
  dsimp only
  set Bk := kiCloseBk n
  set Nk := kiSigNk S b n m
  have hArm := kiSig_sigArmHyp_step hs (Nat.le_of_lt hm) le_rfl le_rfl
  have hH := pqOpHooks_pqCap_sound
  have hS := sigDdh_smpSound 64
  have hA := kiCodShortAns_ansSound (B_A := 64) (by decide)
  have hP : ∀ t, Shp.Le t (Shp.unif pqCap Bk Nk t) (Shp.unif pqCap Bk Nk t) :=
    fun t => le_refl t _
  have hU : Shp.Le (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)
      (Shp.unif pqCap (Bk + sigδ) (Nk + sigδ)
        (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy))
      (Shp.unif pqCap (Bk + sigδ) (Nk + sigδ)
        (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)) := le_refl _ _
  exact sig_stepSOKH (pqOpHooks pqCap) hH S b rfl _ _ trivial
    (sig_armGlueH (hP _) hU (sig_arm_c1 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c2 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c3H w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c4 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c5H w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c6H w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c7H w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c8H w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c9 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c10 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c11 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH _))
    (sig_armGlueH (hP _) hU (sig_arm_c12 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c13 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (sig_armGlueH (hP _) hU (sig_arm_c14 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))

/-- One-step `SOK` for `(fgKeyInd1KeyGapDhKindAtomicProgH S b).handle` at `(kiCloseBk n, kiGdhNk S b n m)`. -/
theorem gdhH_step_sok_at {S : Setup} {b : QueryBudget} {w n m : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (hm : m < b.q_total) :
    let Bk := kiCloseBk n
    let Nk := kiGdhNk S b n m
    SOK w sEnc kiCodShortAns
      (.cons (Shp.unif pqCap Bk Nk gdh1KeyActiveKindStateTy)
        (.cons (Shp.unif pqCap Bk Nk (pqKeyIndCodec S).Q) .nil))
      (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
      (Shp.unif pqCap (Bk + sigδ) (Nk + sigδ)
        (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)) := by
  dsimp only
  set Bk := kiCloseBk n
  set Nk := kiGdhNk S b n m
  have hArm := kiGdh_sigArmHyp_step hs hb (Nat.le_of_lt hm) le_rfl le_rfl
  have hH := pqOpHooks_pqCap_sound
  have hS := sigDdh_smpSound 64
  have hA := kiCodShortAns_ansSound (B_A := 64) (by decide)
  have hP : ∀ t, Shp.Le t (Shp.unif pqCap Bk Nk t) (Shp.unif pqCap Bk Nk t) :=
    fun t => le_refl t _
  have hU : Shp.Le (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)
      (Shp.unif pqCap (Bk + sigδ) (Nk + sigδ)
        (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy))
      (Shp.unif pqCap (Bk + sigδ) (Nk + sigδ)
        (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)) := le_refl _ _
  exact gdh_stepSOKH (pqOpHooks pqCap) hH S b rfl _ _ trivial
    (gdh_armGlueH (hP _) hU (gdh_arm_c1 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c2 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c3 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c4 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c5 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c6 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c7 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c8 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c9 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c10 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c11 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c12 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c13 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))
    (gdh_armGlueH (hP _) hU (gdh_arm_c14 w pqCap 64 S b Bk Nk sigδ _ _ _ kiCodShortAns hArm 1024 le_rfl (by unfold sigδ; decide) hH hS hA _))

/-- `exprFitsW` and `ValFitsW` on `clampFixedE (PB 32) (.var .zero)` for any `pk` with
`pk.length ≤ keyIndNIO n`. -/
private theorem clampFixed_pb32_fitsW {w n : ℕ} (hW : RAMWordWindow w) (hn : n ≤ ramWireMax)
    (pk : Bytes) (hpk : pk.length ≤ keyIndNIO n) :
    exprFitsW w sEnc (clampFixedE (PB 32) (.var .zero)) (.cons pk .nil) ∧
      ValFitsW w sEnc (PB 32) (pk.take 32) := by
  have hw64 := hW.1
  have hw192 := hW.2
  change n ≤ 2 ^ 20 at hn
  have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have htk : (pk.take 32).length ≤ 32 := List.length_take_le 32 pk
  have hvOut : Fits w (sEnc (S := pqAtomicSig) (.pbytes 32) (pk.take 32)).length := by
    rw [Computational.Proofs.WordRAM.Form1.ByteRange.sEnc_pbytes_length]
    exact lt_of_lt_of_le (by omega : 9 * (pk.take 32).length + 1 < 2 ^ 64) h64
  refine ⟨⟨trivial, hvOut, ?_⟩, hvOut⟩
  show opFitsK * w * (((pk.length + 31) / 32 + 1) + (((pk.take 32).length + 31) / 32 + 1) + 1) <
    2 ^ w
  refine lt_of_lt_of_le ?_ h64
  unfold opFitsK keyIndNIO at *
  have hd1 : (pk.length + 31) / 32 ≤ (2 ^ 20 + 2 ^ 18 + 31) / 32 :=
    Nat.div_le_div_right (by omega)
  have hd2 : ((pk.take 32).length + 31) / 32 ≤ 1 := by omega
  calc 16 * w * (((pk.length + 31) / 32 + 1) + (((pk.take 32).length + 31) / 32 + 1) + 1)
      ≤ 16 * 192 * (((2 ^ 20 + 2 ^ 18 + 31) / 32 + 1) + (1 + 1) + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    _ < 2 ^ 64 := by norm_num

/-- `exprFitsW` and `ValFitsW` on `clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)` for any `uv`
with `uv.1.length ≤ keyIndNIO n` and `uv.2.length ≤ keyIndNIO n`. -/
private theorem clampFixed_pb32_pair_fitsW {w n : ℕ} (hW : RAMWordWindow w) (hn : n ≤ ramWireMax)
    (uv : Bytes × Bytes) (hu : uv.1.length ≤ keyIndNIO n) (hv : uv.2.length ≤ keyIndNIO n) :
    exprFitsW w sEnc (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)) (.cons uv .nil) ∧
      ValFitsW w sEnc (.prod (PB 32) (PB 32)) (uv.1.take 32, uv.2.take 32) := by
  have h1 := clampFixed_pb32_fitsW hW hn uv.1 hu
  have h2 := clampFixed_pb32_fitsW hW hn uv.2 hv
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

private theorem clampPhase1_fits_and_gsupp {w : ℕ} {rIn out : Ty pqAtomicSig}
    (hn : needsClamp rIn = true)
    (c : Comp pqAtomicOps pqSigAndDdhIface [rIn] out) (x : rIn.denote)
    (hcf : exprFitsW w sEnc (clampFixedE rIn (.var .zero)) (.cons x .nil) ∧
      ValFitsW w sEnc rIn (clampFixedVal rIn x))
    (P : out.denote → Prop)
    (hBody : compFitsW w sEnc kiCodShortAns c (.cons (clampFixedVal rIn x) .nil) ∧
      ∀ v ∈ gsupp pqSigAndDdhIface kiCodShortAns
        (wireEval c (.cons (clampFixedVal rIn x) .nil)), P v) :
    compFitsW w sEnc kiCodShortAns (clampPhase1 c) (.cons x .nil) ∧
    ∀ v ∈ gsupp pqSigAndDdhIface kiCodShortAns (wireEval (clampPhase1 c) (.cons x .nil)), P v := by
  unfold clampPhase1
  simp only [hn, ↓reduceIte]
  have hw := wireEval_rename (I := pqSigAndDdhIface) c renClamp1
    (.cons (clampFixedVal rIn x) .nil) (.cons (clampFixedVal rIn x) (.cons x .nil))
    (fun u => by cases u with | zero => rfl | succ u' => cases u')
  have hf := compFitsW_rename w sEnc kiCodShortAns c renClamp1
    (.cons (clampFixedVal rIn x) .nil) (.cons (clampFixedVal rIn x) (.cons x .nil))
    (fun u => by cases u with | zero => rfl | succ u' => cases u')
  refine ⟨⟨hcf.1, fun y hy => ?_⟩, fun v hv => ?_⟩
  · have hy' : y = clampFixedVal rIn x := by
      have hp := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hy
      simpa [clampFixedE_eval, Expr.eval, Env.get] using hp
    subst hy'
    exact ⟨hcf.2, hf.symm ▸ hBody.1⟩
  · simp only [wireEval, pure_bind, clampFixedE_eval, Expr.eval, Env.get, hw] at hv
    exact hBody.2 v hv

/-- Combined `compFitsW` and `Sat` on `(clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).init` for ANY
`pk` with `|encode pk| ≤ keyIndNIO n`. -/
theorem sigH_clampInit_fits_and_sat {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (pk : Bytes)
    (hpk : ((sigWire (keyIndGame S)).cIn.encode pk).length ≤ keyIndNIO n) :
    compFitsW w sEnc kiCodShortAns (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).init
      (.cons pk .nil) ∧
    ∀ v ∈ gsupp pqSigAndDdhIface kiCodShortAns
        (wireEval (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).init (.cons pk .nil)),
      Sat sEnc sig1KeyActiveKindStTy
        (Shp.unif pqCap (kiCloseBk n) (kiSigNk S b n 0) sig1KeyActiveKindStTy) v.2 := by
  have hpkLen : pk.length ≤ keyIndNIO n := by
    change (BitCodec.encode pk).length ≤ keyIndNIO n at hpk
    rw [bytes_encode_length] at hpk; omega
  have hcf := clampFixed_pb32_fitsW hs.1 hs.2.2.1 pk hpkLen
  have hArm := kiSig_sigArmHyp_step hs (Nat.zero_le _)
    (show 1 ≤ kiCloseBk n by unfold kiCloseBk; omega)
    (show 1 ≤ kiSigNk S b n 0 by unfold kiSigNk KeyIndSigGdhHaltsClosed.sigNk0; omega)
  have hSent : keyIndSentinel S b ≤ kiSigNk S b n 0 := by
    have := keyIndSentinel_le S b
    unfold kiSigNk KeyIndSigGdhHaltsClosed.sigNk0; omega
  have hBud : activeSigBudget S b ≤ kiSigNk S b n 0 := by
    have : activeSigBudget S b ≤ b.q_total := Nat.min_le_left _ _
    unfold kiSigNk KeyIndSigGdhHaltsClosed.sigNk0; omega
  have hsok := sigInitSOK w pqCap 64 S b 1 1 (kiCloseBk n) (kiSigNk S b n 0) sigδ
    (kiCloseBm n) (kiSigNm S b n) (kiCloseKio n) kiCodShortAns hArm hSent hBud
    pqOpHooks_pqCap_sound
  set pkC : (PB 32).denote := pk.take 32
  have hSatC : Sat sEnc (PB 32) (Shp.unif pqCap 1 1 (PB 32)) pkC := by
    refine sat_unif_of_fits (Nat.le_refl 1) (PB 32) pkC ?_ trivial
    exact (fits_pbytes_iff 0 Empty 32 1 pkC).mpr (by simp [pkC])
  have hBody := hsok (.cons pkC .nil) (envSat_cons sEnc hSatC trivial)
  exact clampPhase1_fits_and_gsupp (rIn := PB 32) rfl (sig1KeyKindInitC S b) pk hcf
    (fun v => Sat sEnc sig1KeyActiveKindStTy
      (Shp.unif pqCap (kiCloseBk n) (kiSigNk S b n 0) sig1KeyActiveKindStTy) v.2)
    ⟨hBody.1, fun v hv => (hBody.2 v hv).2⟩

/-- Combined `compFitsW` and `Sat` on `(clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).init` for
ANY `uv` with `|encode uv| ≤ keyIndNIO n`. -/
theorem gdhH_clampInit_fits_and_sat {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (uv : Bytes × Bytes)
    (huv : ((gdhWire (keyIndGame S)).cIn.encode uv).length ≤ keyIndNIO n) :
    compFitsW w sEnc kiCodShortAns (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).init
      (.cons uv .nil) ∧
    ∀ v ∈ gsupp pqSigAndDdhIface kiCodShortAns
        (wireEval (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).init (.cons uv .nil)),
      Sat sEnc gdh1KeyActiveKindStateTy
        (Shp.unif pqCap (kiCloseBk n) (kiGdhNk S b n 0) gdh1KeyActiveKindStateTy) v.2 := by
  have huvLen : uv.1.length ≤ keyIndNIO n ∧ uv.2.length ≤ keyIndNIO n := by
    change (BitCodec.encode uv).length ≤ keyIndNIO n at huv
    rw [encode_prod_len, bytes_encode_length, bytes_encode_length] at huv
    omega
  have hcf := clampFixed_pb32_pair_fitsW hs.1 hs.2.2.1 uv huvLen.1 huvLen.2
  have hArm := kiGdh_sigArmHyp_step hs hb (Nat.zero_le _) le_rfl le_rfl
  have hBout : 256 + 64 ≤ kiCloseBk n := by unfold kiCloseBk; omega
  have hNout : kiGdhNin S b n + 64 ≤ kiGdhNk S b n 0 := by
    unfold kiGdhNin kiGdhNk gdhNk0 KeyIndSigGdhHaltsClosed.sigNk0; omega
  have hNin256 : 256 ≤ kiGdhNin S b n := by unfold kiGdhNin; omega
  have hTot : 2 ^ (bits (fgActiveTotalIndexCount S b.q_on) + 1) ≤ kiGdhNin S b n := by
    show gdhIdxCap S b.q_on ≤ kiGdhNin S b n
    unfold kiGdhNin; omega
  have hSent : keyIndSentinel S b ≤ kiGdhNin S b n := by
    have := keyIndSentinel_le S b
    unfold kiGdhNin; omega
  have hBud : activeSigBudget S b ≤ kiGdhNin S b n := by
    have : activeSigBudget S b ≤ b.q_total := Nat.min_le_left _ _
    unfold kiGdhNin; omega
  obtain ⟨U, hsok, hUle⟩ := gdhInit_sok w pqCap pqOpHooks_pqCap_sound 64 S b
    256 (kiGdhNin S b n) (kiCloseBk n) (kiGdhNk S b n 0) sigδ
    (kiCloseBm n) (kiGdhNm S b n) (kiCloseKio n) kiCodShortAns hArm hBout hNout hNin256
    hTot hSent hBud (sigDdh_smpSound 64) (kiCodShortAns_ansSound (by decide))
    (Shp.unif pqCap 256 (kiGdhNin S b n) (.prod (PB 32) (PB 32))) (le_refl _ _)
  have hEq : Computational.Proofs.WordRAM.Compile.GdhAssemblyH.gdhσA pqCap (kiCloseBk n)
      (kiGdhNk S b n 0) sigδ 0 =
      Shp.unif pqCap (kiCloseBk n) (kiGdhNk S b n 0) gdh1KeyActiveKindStateTy := by
    dsimp only [Computational.Proofs.WordRAM.Compile.GdhAssemblyH.gdhσA]
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  rw [hEq] at hUle
  set uvC : (Ty.prod (PB 32) (PB 32)).denote := (uv.1.take 32, uv.2.take 32)
  have hSatC : Sat sEnc (.prod (PB 32) (PB 32))
      (Shp.unif pqCap 256 (kiGdhNin S b n) (.prod (PB 32) (PB 32))) uvC := by
    refine sat_unif_of_fits (by unfold kiGdhNin; omega) (.prod (PB 32) (PB 32)) uvC ⟨?_, ?_⟩
      ⟨trivial, trivial⟩
    · exact (fits_pbytes_iff 0 Empty 32 256 uvC.1).mpr
        (le_trans (List.length_take_le 32 uv.1) (by decide))
    · exact (fits_pbytes_iff 0 Empty 32 256 uvC.2).mpr
        (le_trans (List.length_take_le 32 uv.2) (by decide))
  have hBody := hsok (.cons uvC .nil) (envSat_cons sEnc hSatC trivial)
  exact clampPhase1_fits_and_gsupp (rIn := .prod (PB 32) (PB 32)) rfl (gdh1KeyKindInitC S b) uv hcf
    (fun v => Sat sEnc gdh1KeyActiveKindStateTy
      (Shp.unif pqCap (kiCloseBk n) (kiGdhNk S b n 0) gdh1KeyActiveKindStateTy) v.2)
    ⟨hBody.1, fun v hv =>
      Computational.Proofs.WordRAM.Compile.NatRange.sat_mono sEnc
        gdh1KeyActiveKindStateTy _ _ v.2 hUle (hBody.2 v hv).2⟩

end ConstantBkSigArmHyp

/-! ## 3. Clamped `canonKiTGdh_init_short_any` & `.roQuery` Response Serializer Bound -/

public section RoRespAndGdhInitShort

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

set_option allowUnsafeReducibility true in
attribute [local irreducible] kiTSupp

private theorem kiTSupp_bind' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {c : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface Γ t}
    {body : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface (t :: Γ) u}
    {ρ : Env Γ} {y : u.denote}
    (hy : y ∈ kiTSupp w hw (.bind c body) ρ) :
    ∃ x ∈ kiTSupp w hw c ρ, y ∈ kiTSupp w hw body (.cons x ρ) :=
  mem_kiTSupp_bind hw c body ρ hy

private theorem kiTSupp_ret' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ kiTSupp w hw (.ret e) ρ) :
    y = e.eval ρ :=
  mem_kiTSupp_ret hw e ρ hy

private theorem kiTSupp_runAt2_eq {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    {e₁ : Expr pqAtomicOps Γ a} {e₂ : Expr pqAtomicOps Γ b}
    {c : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [a, b] t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ kiTSupp w hw (runAt2 e₁ e₂ c) ρ)
    {v₁ : a.denote} {v₂ : b.denote}
    (hv₁ : e₁.eval ρ = v₁) (hv₂ : e₂.eval ρ = v₂) :
    y ∈ kiTSupp w hw c (.cons v₁ (.cons v₂ .nil)) := by
  rw [← hv₁, ← hv₂]
  exact mem_kiTSupp_runAt2 hw e₁ e₂ c ρ hy

/-- **`canonKiTGdhR.init` establishes `GdhStepStateShort` unconditionally** for every `uv`
(via `clampIn1` clamping `uv` to `(uv.1.take 32, uv.2.take 32)`). -/
theorem canonKiTGdh_init_short_any (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (uv : Bytes × Bytes)
    {v : Unit × (canonKiTGdhR S b w hw).σ.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hw).init (.cons uv .nil))) :
    GdhStepStateShort v.2 := by
  have hv' : v ∈ kiTSupp w hw (clampPhase1 (gdh1KeyKindInitC S b)) (.cons uv .nil) := by
    rwa [← kiTComp_gsupp_eq_kiTSupp hw (clampPhase1 (gdh1KeyKindInitC S b)) (.cons uv .nil)]
  change v ∈ kiTSupp w hw
    (.bind (.ret (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)))
      (compRename renClamp1 (gdh1KeyKindInitC S b))) (.cons uv .nil) at hv'
  obtain ⟨uvC, huvC, hv1⟩ := mem_kiTSupp_bind hw _ _ _ hv'
  have euvC : uvC = (List.take 32 uv.1, List.take 32 uv.2) := mem_kiTSupp_ret hw _ _ huvC
  rw [kiTSupp_compRename hw (gdh1KeyKindInitC S b) renClamp1 (.cons uvC .nil)
    (.cons uvC (.cons uv .nil))
    (fun u => by cases u with | zero => rfl | succ u' => cases u')] at hv1
  exact mem_kiTSupp_gdh1KeyKindInitC S b hw uvC
    (by rw [euvC]; exact ⟨List.length_take_le 32 uv.1, List.length_take_le 32 uv.2⟩) hv1

/-- `SigStateShort s` directly implies `SigStateForgeryShort s` and `(sigTargetPk s).length ≤ kiArgLenPre`. -/
theorem sigStateShort_fg_and_pk {S : Setup} {b : QueryBudget}
    (s : sig1KeyActiveKindStTy.denote) (hs : SigStateShort s) :
    SigStateForgeryShort s ∧ (sigTargetPk (S := S) (b := b) s).length ≤ kiArgLenPre := by
  refine ⟨?_, hs.2.1.trans (by decide : 32 ≤ kiArgLenPre)⟩
  unfold SigStateForgeryShort PqCanonKiSigForgery.SigForgeryShort
    PqCanonKiSigForgery.sigForgeryOf PqCanonKiSigForgery.sigInnerForgeryOf
  have hfg := hs.2.2.1
  rcases hf : s.1.2.2.2.2.2 with _ | ⟨m, σ⟩
  · trivial
  · exact hfg (m, σ) (by simp [projVal, hf])

/-- Every output of `roRawFallbackShadowAtomicC` has first component `rDrKey dk`. -/
private theorem roRawFallback_is_rDrKey (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    {out : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy).denote ×
      simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roRawFallbackShadowAtomicC gdhLift1Key f)
      (.cons simSh (.cons sec .nil))) :
    ∃ dk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) := by
  unfold roRawFallbackShadowAtomicC at hy
  obtain ⟨sr, _, h1⟩ := mem_kiTSupp_bind hw _ _ _ hy
  rw [mem_kiTSupp_caseOpt_iff hw] at h1
  change sr.1.elim _ _ at h1
  rcases hsr1 : sr.1 with _ | hitV <;> rw [hsr1] at h1 <;> dsimp only [Option.elim] at h1
  · obtain ⟨dk, _, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
    obtain ⟨tbl', _, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
    obtain ⟨mr, hmr, h4⟩ := mem_kiTSupp_bind hw _ _ _ h3
    have er := mem_kiTSupp_ret hw _ _ h4
    have hrm3 := mem_kiTSupp_runAt3 hw .v1 (.fst .v3) (.var (.succ (.succ (.succ (.succ .zero)))))
      (.ret (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr rawMissRespSimE))
      (.cons tbl' (.cons dk (.cons sr (.cons simSh (.cons (t := PB 192) sec .nil))))) hmr
    have emr := mem_kiTSupp_ret hw _ _ hrm3
    change out = (mr.1, _) at er
    change mr = (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr rawMissRespSimE).eval
      (.cons dk (.cons simSh.1 (.cons sec .nil))) at emr
    have hemb : (.cons dk (.cons simSh.1 (.cons sec .nil)) :
        Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy,
          embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
          embedTy (_root_.SignalPqxdh.LegacyCosted.B 192)]) =
        embedEnv (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy dk)
          (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy simSh.1)
            (.cons sec .nil))) := by
      simp only [embedEnv,
        Computational.Proofs.SignalPqxdh.AtomicLift.embedVal_projVal]; rfl
    subst er; rw [emr, hemb, mapExpr_eval]
    exact ⟨_, rfl⟩
  · obtain ⟨hr0, hhr0, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
    have er := mem_kiTSupp_ret hw _ _ h2
    have hrh3 := mem_kiTSupp_runAt3 hw .v0 (.fst .v2) .v3
      (.ret (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr roHitRespSimE))
      (.cons hitV (.cons sr (.cons simSh (.cons (t := PB 192) sec .nil)))) hhr0
    have ehr := mem_kiTSupp_ret hw _ _ hrh3
    change out = (hr0.1, _) at er
    change hr0 = (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr roHitRespSimE).eval
      (.cons hitV (.cons simSh.1 (.cons sec .nil))) at ehr
    have hemb : (.cons hitV (.cons simSh.1 (.cons sec .nil)) :
        Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy,
          embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
          embedTy (_root_.SignalPqxdh.LegacyCosted.B 192)]) =
        embedEnv (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy hitV)
          (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy simSh.1)
            (.cons sec .nil))) := by
      simp only [embedEnv, Computational.Proofs.SignalPqxdh.AtomicLift.embedVal_projVal]; rfl
    subst er; rw [ehr, hemb, mapExpr_eval]
    exact ⟨_, rfl⟩

/-- Every output of `roParsedPostPosShadowAtomicC` has first component `rDrKey dk`. -/
private theorem roParsedPostPos_is_rDrKey (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (pack : (embedTy
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy).denote)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    {out : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy).denote ×
      simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roParsedPostPosShadowAtomicC gdhLift1Key f)
      (.cons pack (.cons simSh (.cons sec .nil)))) :
    ∃ dk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) := by
  unfold roParsedPostPosShadowAtomicC at hy
  obtain ⟨sr, _, h1⟩ := mem_kiTSupp_bind hw _ _ _ hy
  obtain ⟨scanRes, _, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
  rw [mem_kiTSupp_caseOpt_iff hw] at h2
  change scanRes.elim _ _ at h2
  rcases hsc : scanRes with _ | seHit <;> rw [hsc] at h2 <;> dsimp only [Option.elim] at h2
  · rw [mem_kiTSupp_caseOpt_iff hw] at h2
    change sr.1.elim _ _ at h2
    rcases hsr1 : sr.1 with _ | avlHit <;> rw [hsr1] at h2 <;> dsimp only [Option.elim] at h2
    · obtain ⟨dk, _, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
      obtain ⟨tbl', _, h4⟩ := mem_kiTSupp_bind hw _ _ _ h3
      obtain ⟨mr, hmr, h5⟩ := mem_kiTSupp_bind hw _ _ _ h4
      have er := mem_kiTSupp_ret hw _ _ h5
      have hpm4 := mem_kiTSupp_runAt4 hw .v1
        (.var (.succ (.succ (.succ (.succ .zero)))))
        (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.ret (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr parsedMissRespSimE))
        (.cons tbl' (.cons dk (.cons (t := embedTy (.opt
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.seqFgEntryTy))
          none (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))))))) hmr
      have emr := mem_kiTSupp_ret hw _ _ hpm4
      change out = (mr.1, _) at er
      change mr = (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr parsedMissRespSimE).eval
        (.cons dk (.cons pack (.cons simSh.1 (.cons sec .nil)))) at emr
      have hemb4 : (.cons dk (.cons pack (.cons simSh.1 (.cons sec .nil))) :
          Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy,
            embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy,
            embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
            embedTy (_root_.SignalPqxdh.LegacyCosted.B 192)]) =
          embedEnv (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy dk)
            (.cons (projVal Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy pack)
              (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy simSh.1)
                (.cons sec .nil)))) := by
        simp only [embedEnv, Computational.Proofs.SignalPqxdh.AtomicLift.embedVal_projVal]; rfl
      subst er; rw [emr, hemb4, mapExpr_eval]
      exact ⟨_, rfl⟩
    · obtain ⟨hr0, hhr0, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
      have er := mem_kiTSupp_ret hw _ _ h3
      have hrh3 := mem_kiTSupp_runAt3 hw (.fst .v0)
        (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.ret (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr roHitRespSimE))
        (.cons avlHit (.cons (t := embedTy (.opt
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.seqFgEntryTy))
          none (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil)))))) hhr0
      have ehr := mem_kiTSupp_ret hw _ _ hrh3
      change out = (hr0.1, _) at er
      change hr0 = (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr roHitRespSimE).eval
        (.cons avlHit.1 (.cons simSh.1 (.cons sec .nil))) at ehr
      have hemb3 : (.cons avlHit.1 (.cons simSh.1 (.cons sec .nil)) :
          Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy,
            embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
            embedTy (_root_.SignalPqxdh.LegacyCosted.B 192)]) =
          embedEnv (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy avlHit.1)
            (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy simSh.1)
              (.cons sec .nil))) := by
        simp only [embedEnv, Computational.Proofs.SignalPqxdh.AtomicLift.embedVal_projVal]; rfl
      subst er; rw [ehr, hemb3, mapExpr_eval]
      exact ⟨_, rfl⟩
  · obtain ⟨hr0, hhr0, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
    have er := mem_kiTSupp_ret hw _ _ h3
    have hrh3 := mem_kiTSupp_runAt3 hw
      (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.ren1
        (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.seqFgEntryDkE))
      (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.ret (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr roHitRespSimE))
      (.cons seHit (.cons (t := embedTy (.opt
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.seqFgEntryTy))
        (some seHit) (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil)))))) hhr0
    have ehr := mem_kiTSupp_ret hw _ _ hrh3
    set dkE := (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.ren1
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.seqFgEntryDkE)).eval
      (.cons seHit (.cons (t := embedTy (.opt
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.seqFgEntryTy))
        (some seHit) (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))))))
    change out = (hr0.1, _) at er
    change hr0 = (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr roHitRespSimE).eval
      (.cons dkE (.cons simSh.1 (.cons sec .nil))) at ehr
    have hemb3 : (.cons dkE (.cons simSh.1 (.cons sec .nil)) :
        Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy,
          embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
          embedTy (_root_.SignalPqxdh.LegacyCosted.B 192)]) =
        embedEnv (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy dkE)
          (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy simSh.1)
            (.cons sec .nil))) := by
      simp only [embedEnv, Computational.Proofs.SignalPqxdh.AtomicLift.embedVal_projVal]; rfl
    subst er; rw [ehr, hemb3, mapExpr_eval]
    exact ⟨_, rfl⟩

/-- Every output of `roParsedShadowAtomicC` has first component `rDrKey dk`. -/
private theorem roParsedShadow_is_rDrKey (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    {out : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy).denote ×
      simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roParsedShadowAtomicC gdhLift1Key f)
      (.cons simSh (.cons sec .nil))) :
    ∃ dk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) := by
  unfold roParsedShadowAtomicC at hy
  rcases mem_kiTSupp_ite' hw hy with ⟨_, hy⟩ | ⟨_, hy⟩
  · exact roRawFallback_is_rDrKey f hw simSh sec hy
  · rcases mem_kiTSupp_ite' hw hy with ⟨_, hy⟩ | ⟨_, hy⟩
    · obtain ⟨pack, _, hpost⟩ := mem_kiTSupp_bind hw _ _ _ hy
      exact roParsedPostPos_is_rDrKey f hw pack simSh sec
        (mem_kiTSupp_runAt3 hw .v0 .v1 .v2 (roParsedPostPosShadowAtomicC gdhLift1Key f)
          (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))) hpost)
    · rcases mem_kiTSupp_ite' hw hy with ⟨_, hy⟩ | ⟨_, hy⟩
      · obtain ⟨pack, _, hpost⟩ := mem_kiTSupp_bind hw _ _ _ hy
        exact roParsedPostPos_is_rDrKey f hw pack simSh sec
          (mem_kiTSupp_runAt3 hw .v0 .v1 .v2 (roParsedPostPosShadowAtomicC gdhLift1Key f)
            (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))) hpost)
      · exact roRawFallback_is_rDrKey f hw simSh sec hy

/-- When `v` is `rNone` (`.inl ()`) or `rDrKey dk` with `KeyIndRespShort v`, `keyIndRSer` runs in
`≤ 25,600` steps (`5 + time + 5 ≤ 25,610 ≤ 100,000`, `~4×` slack inside `tS = 100,000`). -/
private theorem rSer_time_le_100k_of_none_or_drKey {S : Setup} (w : ℕ) (t : KeyIndQuery S)
    {v : (pqKeyIndCodec S).R.denote}
    (hshape : v = .inl () ∨
      ∃ dk, v = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))))
    (hshort : KeyIndRespShort v) :
    5 + (keyIndRSer w []).time v + 5 ≤ 100000 := by
  have ht := keyIndRSer_time_le w (π := []) (by simp) t (noDhSecretsKeyInd_of_respShort hshort)
  have hlen : (BitCodec.encode ((pqKeyIndCodec S).rdec t v)).length ≤ 900 := by
    rcases hshape with rfl | ⟨⟨rk, ck, pqk⟩, rfl⟩
    · change (BitCodec.encode (0 : ℕ)).length ≤ 900
      simp [BitCodec.encode, _root_.MainSecurity.natToBits]
    · dsimp only [KeyIndRespShort, projVal, CanonKiSigStepXCore.LegacyRespShort, DrKeyShort,
        _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hshort
      obtain ⟨d1, d2, d3⟩ := hshort
      have c8 : (BitCodec.encode (8 : ℕ)).length ≤ 12 := by
        simp [BitCodec.encode, _root_.MainSecurity.natToBits]
      have er := bytes_encode_length rk
      have ec := bytes_encode_length ck
      have ep := bytes_encode_length pqk
      change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++
        BitCodec.encode pqk)).length ≤ 900
      simp only [List.length_append]; omega
  omega

/-- For `canonKiTSigR.handle` on `kind = 1` (`.roQuery`), `5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000`. -/
theorem canonKiTSig_ro_rSer_le_100k (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hk : (keyIndQueryKind t).val = 1)
    {v : (pqKeyIndCodec S).R.denote × sig1KeyActiveKindStTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTSigR S b w hw).handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    (hshort : KeyIndRespShort v.1) :
    5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000 := by
  have hv' : v ∈ kiTSupp w hw (sig1KeyKindHandleCH S b)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    rwa [← CanonKiSigStepX.kiTComp_gsupp_eq_kiTSupp hw (sig1KeyKindHandleCH S b) _]
  unfold sig1KeyKindHandleCH at hv'
  dsimp only at hv'
  rw [kiTSupp_dispatchKeyIndQ] at hv'
  cases t with
  | roQuery sec =>
    unfold sigKindRoArm at hv'
    rw [mem_kiTSupp_ite_iff] at hv'
    split_ifs at hv'
    · have e0 := kiTSupp_ret' hw hv'
      subst e0
      exact rSer_time_le_100k_of_none_or_drKey w (.roQuery sec) (Or.inl rfl) hshort
    · obtain ⟨r, hr0, hr⟩ := kiTSupp_bind' hw hv'
      have e0 := kiTSupp_ret' hw hr
      have hr2 := mem_kiTSupp_runAt2 hw
        (.pair (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigGetFgAtomicE
          (.fst .v1)) (.snd .v1))
        .v0
        (roParsedShadowAtomicC gdhLift1Key (keyIndKFuelsOfBudget S b))
        (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) hr0
      dsimp only [Expr.eval, Expr.v0, Env.get] at hr2
      obtain ⟨dk, hdk⟩ := roParsedShadow_is_rDrKey (keyIndKFuelsOfBudget S b) hw _ sec hr2
      subst e0
      exact rSer_time_le_100k_of_none_or_drKey w (.roQuery sec) (Or.inr ⟨dk, hdk⟩) hshort
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _ | revealDhSecrets | revealSessionKey _
  | registerKey _ | revealSpkSk _ _ => cases hk

/-- For `canonKiTGdhR.handle` on `kind = 1` (`.roQuery`), `5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000`. -/
theorem canonKiTGdh_ro_rSer_le_100k (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hk : (keyIndQueryKind t).val = 1)
    {v : (pqKeyIndCodec S).R.denote × gdh1KeyActiveKindStateTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hw).handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    (hshort : KeyIndRespShort v.1) :
    5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000 := by
  have hv' : v ∈ kiTSupp w hw (gdh1KeyKindHandleCH S b)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    rwa [← kiTComp_gsupp_eq_kiTSupp hw (gdh1KeyKindHandleCH S b) _]
  unfold gdh1KeyKindHandleCH at hv'
  dsimp only at hv'
  rw [kiTSupp_dispatchKeyIndQ] at hv'
  cases t with
  | roQuery sec =>
    unfold gdhKindRoArm at hv'
    obtain ⟨r, hr0, hret⟩ := mem_kiTSupp_bind hw _ _ _ hv'
    have e0 := mem_kiTSupp_ret hw _ _ hret
    have hr2 := mem_kiTSupp_runAt2 hw (.pair (.snd (.fst (.fst (.fst .v1)))) (.snd .v1)) .v0
      (roParsedShadowAtomicC gdhLift1Key (keyIndKFuelsOfBudget S b))
      (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) hr0
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hr2
    obtain ⟨dk, hdk⟩ := roParsedShadow_is_rDrKey (keyIndKFuelsOfBudget S b) hw _ sec hr2
    subst e0
    exact rSer_time_le_100k_of_none_or_drKey w (.roQuery sec) (Or.inr ⟨dk, hdk⟩) hshort
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _ | revealDhSecrets | revealSessionKey _
  | registerKey _ | revealSpkSk _ _ => cases hk

end RoRespAndGdhInitShort

/-! ## 4. Closed `KiTSigSimHooks`, `KiTGdhSimHooks`, `#11` & `#12` `KernelSim1`, and `KeyIndSimHoleHypsT` -/

public section ClosedHooksAndKernelSim

set_option allowUnsafeReducibility true in
attribute [local irreducible] kiTSupp

/-- Closed constant-`Bk` reachable-state invariant for `canonKiTSigR` (`#11`). -/
@[expose] def kiTSigCloseInv (S : Setup) (b : QueryBudget) (n : ℕ)
    (k : ℕ) (_rem : Fin 2 → ℕ) (s : sig1KeyActiveKindStTy.denote) : Prop :=
  k ≤ b.q_total ∧
  SigStateShort s ∧
  Sat sEnc sig1KeyActiveKindStTy
    (Shp.unif pqCap (kiCloseBk n) (kiSigNk S b n (b.q_total - k)) sig1KeyActiveKindStTy) s

/-- Closed constant-`Bk` reachable-state invariant for `canonKiTGdhR` (`#12`). -/
@[expose] def kiTGdhCloseInv (S : Setup) (b : QueryBudget) (n : ℕ)
    (k : ℕ) (_rem : Fin 2 → ℕ) (s : gdh1KeyActiveKindStateTy.denote) : Prop :=
  k ≤ b.q_total ∧
  GdhStepStateShort s ∧
  Sat sEnc gdh1KeyActiveKindStateTy
    (Shp.unif pqCap (kiCloseBk n) (kiGdhNk S b n (b.q_total - k)) gdh1KeyActiveKindStateTy) s

private structure SatUnif (B N : ℕ) (t : Ty pqAtomicSig) (v : t.denote) : Prop where
  sat : Sat sEnc t (Shp.unif pqCap B N t) v

private theorem gsupp_kiSdJ_congr_1 {w : ℕ} {hwJ hwR hw₂ : 0 < w}
    {tIn tOut : Ty pqAtomicSig}
    (c : ∀ hw : 0 < w, Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      [tIn] tOut)
    (A : AnsPred pqAuthSigAndDdhIface) (x : tIn.denote)
    (P : tOut.denote → Prop)
    (hAll : ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw₂)) A
      (wireEval (c hw₂) (.cons x .nil)), P v) :
    ∀ v ∈ gsupp (kiSdJ w hwJ) A (wireEval (c hwR) (.cons x .nil)), P v := by
  cases Subsingleton.elim hwJ hw₂
  cases Subsingleton.elim hwR hwJ
  exact hAll

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

private theorem canonKiTruncRed_init_P {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    {w : ℕ} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface)
    (P : (Ty.prod aIn R.σ).denote → Prop) (x : rIn.denote)
    (hraw : ∀ v ∈ gsupp pqSigAndDdhIface kiCodShortAns (wireEval R.init (.cons x .nil)), P v) :
    ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) A
      (wireEval (reSampR (pqBaseSampFn w hw) (canonKiTruncR tightWidths (pqSigDdhToAuthR R))).init
        (.cons x .nil)),
      P v := by
  intro v hv
  apply hraw
  rw [← authPullA_kiDeclAns_eq]
  exact gsupp_canonKiTruncReSamp_subset_declLe (pqBaseSampFn w hw)
    (pqBaseSampFn_support_subset w hw) tightWidths A R.init (.cons x .nil) hv

private theorem canonKiTSigR_init_P (S : Setup) (b : QueryBudget)
    {w : ℕ} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface)
    (P : (Ty.prod .unit sig1KeyActiveKindStTy).denote → Prop) (pk : (PB 32).denote)
    (hraw : ∀ v ∈ gsupp pqSigAndDdhIface kiCodShortAns
      (wireEval (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).init (.cons pk .nil)), P v) :
    ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) A
      (wireEval (canonKiTSigR S b w hw).init (.cons pk .nil)), P v :=
  canonKiTruncRed_init_P (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)) hw A P pk hraw

private theorem canonKiTGdhR_init_P (S : Setup) (b : QueryBudget)
    {w : ℕ} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface)
    (P : (Ty.prod .unit gdh1KeyActiveKindStateTy).denote → Prop)
    (uv : (Ty.prod (PB 32) (PB 32)).denote)
    (hraw : ∀ v ∈ gsupp pqSigAndDdhIface kiCodShortAns
      (wireEval (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).init (.cons uv .nil)), P v) :
    ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) A
      (wireEval (canonKiTGdhR S b w hw).init (.cons uv .nil)), P v :=
  canonKiTruncRed_init_P (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)) hw A P uv hraw

private theorem canonKiTruncRed_handle_gsupp_kiCodShort {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    {w : ℕ} {hwJ hwR : 0 < w} (A : AnsPred pqAuthSigAndDdhIface)
    (s : R.σ.denote) (q : Cd.Q.denote) {v : (Ty.prod Cd.R R.σ).denote}
    (hv : v ∈ gsupp (kiSdJ w hwJ) A
      (wireEval (reSampR (pqBaseSampFn w hwR) (canonKiTruncR tightWidths (pqSigDdhToAuthR R))).handle
        (.cons s (.cons q .nil)))) :
    v ∈ gsupp pqSigAndDdhIface kiCodShortAns (wireEval R.handle (.cons s (.cons q .nil))) := by
  cases Subsingleton.elim hwJ hwR
  rw [← authPullA_kiDeclAns_eq]
  exact gsupp_canonKiTruncReSamp_subset_declLe (pqBaseSampFn w hwJ)
    (pqBaseSampFn_support_subset w hwJ) tightWidths A R.handle (.cons s (.cons q .nil)) hv

end

private theorem canonKiTSig_init_kiSdJ_short (S : Setup) (b : QueryBudget) {w : ℕ}
    (hwJ hwR : 0 < w) (pk : (PB 32).denote)
    (v : (Ty.prod .unit (canonKiTSigR S b w hwR).σ).denote)
    (hv : v ∈ gsupp (kiSdJ w hwJ) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTSigR S b w hwR).init (.cons pk .nil))) :
    SigStateShort v.2 := by
  let P1 : (Ty.prod .unit (canonKiTSigR S b w hwR).σ).denote → Prop :=
    fun v0 => SigStateShort v0.2
  with_reducible
  exact gsupp_kiSdJ_congr_1 (fun hw => (canonKiTSigR S b w hw).init)
    (keyIndNativeSigDdhAns keyIndAnsCap) pk P1
    (fun _ hv' => canonKiTSig_init_short_any S b hwR pk hv') v hv

private theorem canonKiTSig_init_kiSdJ_satAll {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hwR : 0 < w) (pk : (PB 32).denote)
    (hpk : ((sigWire (keyIndGame S)).cIn.encode pk).length ≤ keyIndNIO n) :
    ∀ v0 ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hwR))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTSigR S b w hwR).init (.cons pk .nil)),
      SatUnif (kiCloseBk n) (kiSigNk S b n 0) sig1KeyActiveKindStTy v0.2 :=
  canonKiTSigR_init_P S b hwR (keyIndNativeSigDdhAns keyIndAnsCap)
    (fun v0 => SatUnif (kiCloseBk n) (kiSigNk S b n 0) sig1KeyActiveKindStTy v0.2) pk
    (fun v0 hv0 => ⟨(sigH_clampInit_fits_and_sat hs pk hpk).2 v0 hv0⟩)

private theorem canonKiTSig_init_kiSdJ_sat {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hwJ hwR : 0 < w) (pk : (PB 32).denote)
    (hpk : ((sigWire (keyIndGame S)).cIn.encode pk).length ≤ keyIndNIO n)
    (v : (Ty.prod .unit (canonKiTSigR S b w hwR).σ).denote)
    (hv : v ∈ gsupp (kiSdJ w hwJ) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTSigR S b w hwR).init (.cons pk .nil))) :
    SatUnif (kiCloseBk n) (kiSigNk S b n 0) sig1KeyActiveKindStTy v.2 := by
  let P2 : (Ty.prod .unit (canonKiTSigR S b w hwR).σ).denote → Prop :=
    fun v0 => SatUnif (kiCloseBk n) (kiSigNk S b n 0) sig1KeyActiveKindStTy v0.2
  with_reducible
  exact gsupp_kiSdJ_congr_1 (fun hw => (canonKiTSigR S b w hw).init)
    (keyIndNativeSigDdhAns keyIndAnsCap) pk P2
    (canonKiTSig_init_kiSdJ_satAll hs hwR pk hpk) v hv

private theorem canonKiTGdh_init_kiSdJ_short (S : Setup) (b : QueryBudget) {w : ℕ}
    (hwJ hwR : 0 < w) (uv : (Ty.prod (PB 32) (PB 32)).denote)
    (v : (Ty.prod .unit (canonKiTGdhR S b w hwR).σ).denote)
    (hv : v ∈ gsupp (kiSdJ w hwJ) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hwR).init (.cons uv .nil))) :
    GdhStepStateShort v.2 := by
  let P1 : (Ty.prod .unit (canonKiTGdhR S b w hwR).σ).denote → Prop :=
    fun v0 => GdhStepStateShort v0.2
  with_reducible
  exact gsupp_kiSdJ_congr_1 (fun hw => (canonKiTGdhR S b w hw).init)
    (keyIndNativeSigDdhAns keyIndAnsCap) uv P1
    (fun _ hv' => canonKiTGdh_init_short_any S b hwR uv hv') v hv

private theorem canonKiTGdh_init_kiSdJ_satAll {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (hwR : 0 < w)
    (uv : (Ty.prod (PB 32) (PB 32)).denote)
    (huv : ((gdhWire (keyIndGame S)).cIn.encode uv).length ≤ keyIndNIO n) :
    ∀ v0 ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hwR))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hwR).init (.cons uv .nil)),
      SatUnif (kiCloseBk n) (kiGdhNk S b n 0) gdh1KeyActiveKindStateTy v0.2 :=
  canonKiTGdhR_init_P S b hwR (keyIndNativeSigDdhAns keyIndAnsCap)
    (fun v0 => SatUnif (kiCloseBk n) (kiGdhNk S b n 0) gdh1KeyActiveKindStateTy v0.2) uv
    (fun v0 hv0 => ⟨(gdhH_clampInit_fits_and_sat hs hb uv huv).2 v0 hv0⟩)

private theorem canonKiTGdh_init_kiSdJ_sat {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (hwJ hwR : 0 < w)
    (uv : (Ty.prod (PB 32) (PB 32)).denote)
    (huv : ((gdhWire (keyIndGame S)).cIn.encode uv).length ≤ keyIndNIO n)
    (v : (Ty.prod .unit (canonKiTGdhR S b w hwR).σ).denote)
    (hv : v ∈ gsupp (kiSdJ w hwJ) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hwR).init (.cons uv .nil))) :
    SatUnif (kiCloseBk n) (kiGdhNk S b n 0) gdh1KeyActiveKindStateTy v.2 := by
  let P2 : (Ty.prod .unit (canonKiTGdhR S b w hwR).σ).denote → Prop :=
    fun v0 => SatUnif (kiCloseBk n) (kiGdhNk S b n 0) gdh1KeyActiveKindStateTy v0.2
  with_reducible
  exact gsupp_kiSdJ_congr_1 (fun hw => (canonKiTGdhR S b w hw).init)
    (keyIndNativeSigDdhAns keyIndAnsCap) uv P2
    (canonKiTGdh_init_kiSdJ_satAll hs hb hwR uv huv) v hv

/-- **Unconditional `KiTSigSimHooks`** across **ALL** `UnboundedSide S b w n` (`64 ≤ w ≤ 192`,
including `w = 64, q_total = 2 ^ 24`), with **zero residual hypotheses**! -/
@[expose] def kiTSig_simHooks_closed (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n) :
    KiTSigSimHooks S b hs where
  StateInv := kiTSigCloseInv S b n
  stateInit pk hpk v hv := by
    have hShort : SigStateShort v.2 := by
      with_reducible exact canonKiTSig_init_kiSdJ_short S b _ _ pk v hv
    have hSat0 : SatUnif (kiCloseBk n) (kiSigNk S b n 0) sig1KeyActiveKindStTy v.2 := by
      with_reducible exact canonKiTSig_init_kiSdJ_sat hs _ _ pk hpk v hv
    have hSat : SatUnif (kiCloseBk n) (kiSigNk S b n (b.q_total - b.q_total))
        sig1KeyActiveKindStTy v.2 := by
      rw [Nat.sub_self]; exact hSat0
    exact ⟨le_rfl, hShort, hSat.sat⟩
  stateStep k _ s t _ _ _ hq hSt v hv := by
    obtain ⟨hk, hShort, hSat⟩ := hSt
    set m := b.q_total - (k + 1)
    have hm : m < b.q_total := by omega
    have hsub : b.q_total - k = m + 1 := by omega
    have hShort' := (canonKiTSig_handle_short S b (by have := hs.1.1; omega) hs.2.2.1 s t hShort
      hq hv).2.2.2
    have hvRaw : v ∈ gsupp pqSigAndDdhIface kiCodShortAns
        (wireEval (sigKeyInd1KeyKindAtomicProgH S b).handle
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
      canonKiTruncRed_handle_gsupp_kiCodShort (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))
        (keyIndNativeSigDdhAns keyIndAnsCap) s ((pqKeyIndCodec S).qenc t) hv
    have hBN : kiCloseBk n ≤ kiSigNk S b n m := by
      unfold kiCloseBk kiSigNk KeyIndSigGdhHaltsClosed.sigNk0; omega
    have hQSat := keyIndQ_sat_unif_encQ hs.2.2.2.1 hBN hq
    have hStep := (sigH_step_sok_at hs hm (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (envSat_cons sEnc hSat (envSat_cons sEnc hQSat trivial))).2 v hvRaw
    have hBase : sig1KeyActiveKindStTy.BaseFits (kiCloseBk n) v.2 :=
      (Comp.baseFits_gsupp pq_opsBaseBoundedOn_noVar pq_sampBaseBounded
        (by unfold kiCloseBk; omega) (by unfold kiCloseBk; omega) kiCodShortAns
        (kiCodShortAns_baseFits (by unfold kiCloseBk; omega))
        (sigKeyInd1KeyKindAtomicProgH S b).handle (sigH_handle_compOps_noVar S b)
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
        ⟨baseFits_of_sat_unif _ s hSat, baseFits_of_sat_unif _ _ hQSat, trivial⟩ v hvRaw).2
    have hNkEq : kiSigNk S b n (b.q_total - k) = kiSigNk S b n m + sigδ := by
      rw [hsub]; unfold kiSigNk; ring
    refine ⟨by omega, hShort', ?_⟩
    rw [hNkEq]
    exact sat_unif_pull_base sig1KeyActiveKindStTy v.2 hStep.2 hBase
  fgShort _ _ s hSt := (sigStateShort_fg_and_pk (S := S) (b := b) s hSt.2.1).1
  pkShort _ _ s hSt := (sigStateShort_fg_and_pk (S := S) (b := b) s hSt.2.1).2
  fitsInitRaw pk hpk := (sigH_clampInit_fits_and_sat hs pk hpk).1
  fitsStepRaw k _ s t _ _ _ hq hSt := by
    obtain ⟨hk, _, hSat⟩ := hSt
    set m := b.q_total - (k + 1)
    have hm : m < b.q_total := by omega
    have hBN : kiCloseBk n ≤ kiSigNk S b n m := by
      unfold kiCloseBk kiSigNk KeyIndSigGdhHaltsClosed.sigNk0; omega
    have hQSat := keyIndQ_sat_unif_encQ hs.2.2.2.1 hBN hq
    exact (sigH_step_sok_at hs hm (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (envSat_cons sEnc hSat (envSat_cons sEnc hQSat trivial))).1
  fitsFinRaw k _ s c₀ hSt := by
    obtain ⟨_, _, hSat⟩ := hSt
    have hm : b.q_total - k ≤ b.q_total := Nat.sub_le _ _
    have hArm := kiSig_sigArmHyp_step hs hm le_rfl le_rfl
    exact (sigFinSOK w pqCap 64 S b (kiCloseBk n) (kiSigNk S b n (b.q_total - k)) sigδ
      (kiCloseBm n) (kiSigNm S b n) (kiCloseKio n) kiCodShortAns hArm pqOpHooks_pqCap_sound
      (.cons s (.cons c₀ .nil)) (envSat_cons sEnc hSat (envSat_cons sEnc trivial trivial))).1
  xStepUnif _ _ s t _ _ _ hq hSt :=
    (canonKiTSig_exactX_handle_unif S b hs.1.1 hs.1.2 hs.2.2.1 hs.2.2.2.1 s t hSt.2.1 hq).trans
      (Nat.le_add_right _ _)
  bodyStepKind0 _ _ s t hkind _ hq hSt := by
    have hk0 : keyIndQueryKind t = 0 := Fin.ext hkind
    have hb0 := canonKiTSig_body_le_kind0_canon S b hs.1.1 hs.1.2 hs.2.2.1 hs.2.2.2.1 s t hk0
      hSt.2.1 hq
    have hcOn : (canonKeyIndSplitNums S b).sig.cOn =
        (CanonKiSigStepX.sigCanonSplitNums S b).cOn := rfl
    have hcnt : keyIndKindCounts b 0 = min b.q_on b.q_total := rfl
    rw [hcOn, hcnt]; omega
  bodyStepKind1 _ _ s t hkind _ hq hSt := by
    have hk1 : keyIndQueryKind t = 1 := Fin.ext hkind
    have hb1 := canonKiTSig_body_le_kind1_canon S b hs.1.1 hs.1.2 hs.2.2.1 s t hk1 hSt.2.1 hq
    have hcOff : (canonKeyIndSplitNums S b).sig.cOff =
        (CanonKiSigStepX.sigCanonSplitNums S b).cOff := rfl
    rw [hcOff]; omega
  respStep _ _ s t kk hkind _ hq hSt v hv := by
    obtain ⟨hRShort, hNoDh, hTime0, _⟩ :=
      canonKiTSig_handle_short S b (by have := hs.1.1; omega) hs.2.2.1 s t hSt.2.1 hq hv
    exact ⟨hNoDh, fun _ => by omega,
      fun hkk1 => canonKiTSig_ro_rSer_le_100k S b (by have := hs.1.1; omega) s t
        (hkind.trans (congrArg Fin.val hkk1)) hv hRShort⟩

theorem gdhFinStateShort_of_stepStateShort {s : gdh1KeyActiveKindStateTy.denote}
    (h : GdhStepStateShort s) : GdhFinStateShort s :=
  ⟨h.1, ⟨⟨fun _ he => (h.2.1.1.1 _ (List.mem_map_of_mem he)).2.1,
          fun _ he => ⟨(h.2.1.1.2.1 _ (List.mem_map_of_mem he)).1, (h.2.1.1.2.1 _ (List.mem_map_of_mem he)).2.1⟩,
          fun _ hse => ⟨(h.2.1.1.2.2.2.1 _ (List.mem_map_of_mem hse)).2.1,
                        (h.2.1.1.2.2.2.1 _ (List.mem_map_of_mem hse)).2.2.2.2.2.2.2.1⟩,
          fun _ hre => (h.2.1.1.2.2.2.2 _ (List.mem_map_of_mem hre)).2.2.2.2.1.1⟩,
         fun _ hsec => h.2.2.1 _ (List.mem_map_of_mem hsec),
         fun _ hp => h.2.1.2.2 _ (List.mem_map_of_mem hp)⟩⟩

/-- **Unconditional `KiTGdhSimHooks`** across **ALL** `UnboundedSide S b w n` and
`KeyIndBudgetClamped b` (`64 ≤ w ≤ 192`, including `w = 64, q_total = 2 ^ 24`), with **zero
residual hypotheses**! -/
@[expose] def kiTGdh_simHooks_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    KiTGdhSimHooks S b hs where
  StateInv := kiTGdhCloseInv S b n
  finShort _ _ _ h := gdhFinStateShort_of_stepStateShort h.2.1
  stateInit uv huv v hv := by
    have hShort : GdhStepStateShort v.2 := by
      with_reducible exact canonKiTGdh_init_kiSdJ_short S b _ _ uv v hv
    have hSat0 : SatUnif (kiCloseBk n) (kiGdhNk S b n 0) gdh1KeyActiveKindStateTy v.2 := by
      with_reducible exact canonKiTGdh_init_kiSdJ_sat hs hb _ _ uv huv v hv
    have hSat : SatUnif (kiCloseBk n) (kiGdhNk S b n (b.q_total - b.q_total))
        gdh1KeyActiveKindStateTy v.2 := by
      rw [Nat.sub_self]; exact hSat0
    exact ⟨le_rfl, hShort, hSat.sat⟩
  stateStep k _ s t _ _ _ hq hSt v hv := by
    obtain ⟨hk, hShort, hSat⟩ := hSt
    set m := b.q_total - (k + 1)
    have hm : m < b.q_total := by omega
    have hsub : b.q_total - k = m + 1 := by omega
    have hShort' := (canonKiTGdh_handle_short S b (by have := hs.1.1; omega) hs.2.2.1 s t hShort
      hq hv).2.2.2
    have hvRaw : v ∈ gsupp pqSigAndDdhIface kiCodShortAns
        (wireEval (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
      canonKiTruncRed_handle_gsupp_kiCodShort (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))
        (keyIndNativeSigDdhAns keyIndAnsCap) s ((pqKeyIndCodec S).qenc t) hv
    have hBN : kiCloseBk n ≤ kiGdhNk S b n m := by
      unfold kiCloseBk kiGdhNk gdhNk0 KeyIndSigGdhHaltsClosed.sigNk0; omega
    have hQSat := keyIndQ_sat_unif_encQ hs.2.2.2.1 hBN hq
    have hStep := (gdhH_step_sok_at hs hb hm (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (envSat_cons sEnc hSat (envSat_cons sEnc hQSat trivial))).2 v hvRaw
    have hBase : gdh1KeyActiveKindStateTy.BaseFits (kiCloseBk n) v.2 :=
      (Comp.baseFits_gsupp pq_opsBaseBoundedOn_noVar pq_sampBaseBounded
        (by unfold kiCloseBk; omega) (by unfold kiCloseBk; omega) kiCodShortAns
        (kiCodShortAns_baseFits (by unfold kiCloseBk; omega))
        (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle (gdhH_handle_compOps_noVar S b)
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
        ⟨baseFits_of_sat_unif _ s hSat, baseFits_of_sat_unif _ _ hQSat, trivial⟩ v hvRaw).2
    have hNkEq : kiGdhNk S b n (b.q_total - k) = kiGdhNk S b n m + sigδ := by
      rw [hsub]; unfold kiGdhNk; ring
    refine ⟨by omega, hShort', ?_⟩
    rw [hNkEq]
    exact sat_unif_pull_base gdh1KeyActiveKindStateTy v.2 hStep.2 hBase
  fitsInitRaw uv huv := (gdhH_clampInit_fits_and_sat hs hb uv huv).1
  fitsStepRaw k _ s t _ _ _ hq hSt := by
    obtain ⟨hk, _, hSat⟩ := hSt
    set m := b.q_total - (k + 1)
    have hm : m < b.q_total := by omega
    have hBN : kiCloseBk n ≤ kiGdhNk S b n m := by
      unfold kiCloseBk kiGdhNk gdhNk0 KeyIndSigGdhHaltsClosed.sigNk0; omega
    have hQSat := keyIndQ_sat_unif_encQ hs.2.2.2.1 hBN hq
    exact (gdhH_step_sok_at hs hb hm (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (envSat_cons sEnc hSat (envSat_cons sEnc hQSat trivial))).1
  fitsFinRaw k _ s c₀ hSt := by
    obtain ⟨_, _, hSat⟩ := hSt
    have hm : b.q_total - k ≤ b.q_total := Nat.sub_le _ _
    have hArm := kiGdh_sigArmHyp_step hs hb hm le_rfl le_rfl
    exact (gdhFin_sok w pqCap pqOpHooks_pqCap_sound 64 S b (kiCloseBk n)
      (kiGdhNk S b n (b.q_total - k)) sigδ (kiCloseBm n) (kiGdhNm S b n) (kiCloseKio n)
      kiCodShortAns 1024 hArm le_rfl (by unfold sigδ; decide) (sigDdh_smpSound 64)
      (kiCodShortAns_ansSound (by decide)) ()
      (.cons s (.cons c₀ .nil)) (envSat_cons sEnc hSat (envSat_cons sEnc trivial trivial))).1
  xStepUnif _ _ s t _ _ _ hq hSt :=
    (canonKiTGdh_exactX_handle_unif S b hs.1.1 hs.1.2 hs.2.2.1 hs.2.2.2.1 s t hSt.2.1 hq).trans
      (Nat.le_add_right _ _)
  bodyStepKind0 _ _ s t hkind _ hq hSt := by
    have hk0 : keyIndQueryKind t = 0 := Fin.ext hkind
    have hb0 := canonKiTGdh_body_le_kind0_canon S b hs.1.1 hs.1.2 hs.2.2.1 hs.2.2.2.1 s t hk0
      hSt.2.1 hq
    have hcOn : (canonKeyIndSplitNums S b).gdh.cOn =
        (CanonKiGdhStepX.gdhCanonSplitNums S b).cOn := rfl
    have hcnt : keyIndKindCounts b 0 = min b.q_on b.q_total := rfl
    rw [hcOn, hcnt]; omega
  bodyStepKind1 _ _ s t hkind _ hq hSt := by
    have hk1 : keyIndQueryKind t = 1 := Fin.ext hkind
    have hb1 := canonKiTGdh_body_le_kind1_canon S b hs.1.1 hs.1.2 hs.2.2.1 s t hk1 hSt.2.1 hq
    have hcOff : (canonKeyIndSplitNums S b).gdh.cOff =
        (CanonKiGdhStepX.gdhCanonSplitNums S b).cOff := rfl
    rw [hcOff]; omega
  respStep _ _ s t kk hkind _ hq hSt v hv := by
    obtain ⟨hRShort, hNoDh, hTime0, _⟩ :=
      canonKiTGdh_handle_short S b (by have := hs.1.1; omega) hs.2.2.1 s t hSt.2.1 hq hv
    exact ⟨hNoDh, fun _ => by omega,
      fun hkk1 => canonKiTGdh_ro_rSer_le_100k S b (by have := hs.1.1; omega) s t
        (hkind.trans (congrArg Fin.val hkk1)) hv hRShort⟩

/-- **Closed `KiTSigPhaseFacts` (`#11`)** with zero residual hypotheses! -/
noncomputable def kiTSig_phaseFacts_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    KiTSigPhaseFacts S b hs.1.1 n sEnc (keyIndNativeSigDdhAns keyIndAnsCap) :=
  kiTSig_phaseFacts_of_simHooks hs (kiTSig_simHooks_closed S b hs)

/-- **Closed `KiTGdhPhaseFacts` (`#12`)** with zero residual hypotheses! -/
noncomputable def kiTGdh_phaseFacts_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    KiTGdhPhaseFacts S b hs.1.1 n sEnc (keyIndNativeSigDdhAns keyIndAnsCap) :=
  kiTGdh_phaseFacts_of_simHooks hs (kiTGdh_simHooks_closed S b hs hb)

/-- **`#11` (`PQ-KI-SIM-sig`) `KernelSim1` CLOSED UNCONDITIONALLY** across all `UnboundedSide S b w n`! -/
theorem kiTSig_kernelSim1_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (pk : Bytes) (hpk : SigInHonest pk) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (canonKiTruncR tightWidths
        (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig w b.q_total A.1.run pk :=
  kiTSig_kernelSim1_of_simHooks hs (kiTSig_simHooks_closed S b hs) A hFit pk hpk

/-- **`#12` (`PQ-KI-SIM-gdh`) `KernelSim1` CLOSED UNCONDITIONALLY** across all `UnboundedSide S b w n`
and `KeyIndBudgetClamped b`! -/
theorem kiTGdh_kernelSim1_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (U V : Bytes) (hUV : GdhInHonest (U, V)) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (canonKiTruncR tightWidths
        (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh w b.q_total A.1.run
      (U, V) :=
  kiTGdh_kernelSim1_of_simHooks hs (kiTGdh_simHooks_closed S b hs hb) A hFit U V hUV

/-- **`KeyIndSimHoleHypsT S` from `#13` (`shcr_kernel`) ALONE** — `#11` (`PQ-KI-SIM-sig`) and
`#12` (`PQ-KI-SIM-gdh`) are discharged unconditionally! -/
theorem keyIndSimHoleHypsT_of_shcr_closed {S : Setup}
    (hshcr : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
      ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
        KernelSim2 (pqAuthPrimWireSecW tightWidths)
          (pqBaseSampFn w (by have := hs.1.1; omega))
          (keyIndNativePrimAns keyIndAnsCap)
          (canonAuthPrimR2 tightWidths
            (pqPrimToAuthR2 (PqCanonClampIn.clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
          (shcrYOK P) (shcrWire (keyIndGame S))
          (canonKeyIndHeadlineReds S b w n).shcr w b.q_total A.1.run (pk, sk)) :
    KeyIndSimHoleHypsT S :=
  keyIndSimHoleHypsT_of_simHooks
    (fun b _ _ hs _ => kiTSig_simHooks_closed S b hs)
    (fun b _ _ hs hb => kiTGdh_simHooks_closed S b hs hb)
    hshcr

/-- Upgrades `kiTSig_simHooks_closed` to full `KiTSigDynHooks` (`#11` + `#1`) given only
`stepQueries` and `honRespLen`. -/
def kiTSig_dynHooks_of_runHon {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n)
    (hQ : let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
        (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
        kiTSigInv S b w n hw0 (k + 1) rem snap s →
        kiTSigCloseInv S b n (k + 1) rem s →
        ∀ {out : List Bool} {c : RAMCfg numRegs},
          some (out, c) ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget
            (ramRunPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none
              (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
                (canonKiTSigR S b w hw0)
                (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
              (stepFuel w
                (phaseFuel 35 (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
                  (canonKiTSigR S b w hw0).handle)
                (canonKeyIndHeadlineFuels S b n).sigKs (keyIndGame S) t)
              snap ((keyIndGame S).encQ t)) →
          c.queries ≤ pqCanonQKind S b b.q_ro kk)
    (hHon : let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
        (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
        kiTSigInv S b w n hw0 (k + 1) rem snap s →
        kiTSigCloseInv S b n (k + 1) rem s →
        ∀ (p : List Bool × RAMSnapshot numRegs),
          p ∈ supportHonest SigDdhAnsHonest
            (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none
              (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
                (canonKiTSigR S b w hw0)
                (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
              (stepFuel w
                (phaseFuel 35 (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
                  (canonKiTSigR S b w hw0).handle)
                (canonKeyIndHeadlineFuels S b n).sigKs (keyIndGame S) t)
              snap ((keyIndGame S).encQ t)) →
          p.1.length ≤ n) :
    KiTSigDynHooks S b hs :=
  { toKiTSigSimHooks := kiTSig_simHooks_closed S b hs
    stepQueries := hQ
    honRespLen := hHon }

/-- Upgrades `kiTGdh_simHooks_closed` to full `KiTGdhDynHooks` (`#12` + `#2`) given only
`stepQueries` and `honRespLen`. -/
def kiTGdh_dynHooks_of_runHon {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (hQ : let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
        (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
        kiTGdhInv S b w n hw0 (k + 1) rem snap s →
        kiTGdhCloseInv S b n (k + 1) rem s →
        ∀ {out : List Bool} {c : RAMCfg numRegs},
          some (out, c) ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget
            (ramRunPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none
              (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
                (canonKiTGdhR S b w hw0)
                (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
              (stepFuel w
                (phaseFuel 35 (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
                  (canonKiTGdhR S b w hw0).handle)
                (canonKeyIndHeadlineFuels S b n).gdhKs (keyIndGame S) t)
              snap ((keyIndGame S).encQ t)) →
          c.queries ≤ pqCanonQKind S b b.q_ro kk)
    (hHon : let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
        (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
        kiTGdhInv S b w n hw0 (k + 1) rem snap s →
        kiTGdhCloseInv S b n (k + 1) rem s →
        ∀ (p : List Bool × RAMSnapshot numRegs),
          p ∈ supportHonest SigDdhAnsHonest
            (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none
              (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
                (canonKiTGdhR S b w hw0)
                (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
              (stepFuel w
                (phaseFuel 35 (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
                  (canonKiTGdhR S b w hw0).handle)
                (canonKeyIndHeadlineFuels S b n).gdhKs (keyIndGame S) t)
              snap ((keyIndGame S).encQ t)) →
          p.1.length ≤ n) :
    KiTGdhDynHooks S b hs :=
  { toKiTGdhSimHooks := kiTGdh_simHooks_closed S b hs hb
    stepQueries := hQ
    honRespLen := hHon }

end ClosedHooksAndKernelSim

/-! ## 5. Machine-Checked Regime A (`w = 64`) & Regime B (`w = 192`) Witnesses -/

public section RegimeSatisfiabilityWitnesses

/-- **Regime B (`w = 192, n = 2 ^ 20, q_total = 2 ^ 30, q_on = 2 ^ 16`) Closed-Hook & `#11`/`#12`
`KernelSim1` Witness:** instantiates `kiTSig_simHooks_closed`, `kiTGdh_simHooks_closed`,
`kiTSig_phaseFacts_closed`, `kiTGdh_phaseFacts_closed`, `kiTSig_kernelSim1_closed` (`#11`), and
`kiTGdh_kernelSim1_closed` (`#12`) unconditionally at `w = 192, q_total = 2 ^ 30`. -/
theorem canonKiSimCloseT_witness_regimeB_w192_n20_q30 :
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetB
    let w := 192
    let n := 2 ^ 20
    ∃ (hs : UnboundedSide S b w n) (_ : KeyIndBudgetClamped b),
      Nonempty (KiTSigSimHooks S b hs) ∧
      Nonempty (KiTGdhSimHooks S b hs) ∧
      Nonempty (KiTSigPhaseFacts S b hs.1.1 n sEnc (keyIndNativeSigDdhAns keyIndAnsCap)) ∧
      Nonempty (KiTGdhPhaseFacts S b hs.1.1 n sEnc (keyIndNativeSigDdhAns keyIndAnsCap)) ∧
      (∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
        ∀ pk, SigInHonest pk →
          KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by decide))
            (keyIndNativeSigDdhAns keyIndAnsCap)
            (canonKiTruncR tightWidths
              (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
            (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig w b.q_total A.1.run pk) ∧
      (∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
        ∀ U V, GdhInHonest (U, V) →
          KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by decide))
            (keyIndNativeSigDdhAns keyIndAnsCap)
            (canonKiTruncR tightWidths
              (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
            (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh w b.q_total A.1.run
            (U, V)) ∧
      4 * kiSigNm S b n ≤ 2 ^ w ∧
      4 * kiGdhNm S b n ≤ 2 ^ w ∧
      4 * (opFitsK * w * (kiCloseKio n + 1)) ≤ 2 ^ w := by
  dsimp only
  have hs := CanonKiSimLeavesT.canonKiSimLeavesT_witness_regimeB_w192_n20_q30.1
  have hb := pqCanonWitnessBudgetB_clamped
  exact ⟨hs, hb, ⟨kiTSig_simHooks_closed _ _ hs⟩, ⟨kiTGdh_simHooks_closed _ _ hs hb⟩,
    ⟨kiTSig_phaseFacts_closed _ _ hs⟩, ⟨kiTGdh_phaseFacts_closed _ _ hs hb⟩,
    fun A hFit pk hpk => kiTSig_kernelSim1_closed hs A hFit pk hpk,
    fun A hFit U V hUV => kiTGdh_kernelSim1_closed hs hb A hFit U V hUV,
    by norm_num [pqCanonWitnessSetup, pqCanonWitnessBudgetB, kiSigNm,
      KeyIndSigGdhHaltsClosed.sigNk0, keyIndNIO, sigδ, kiCloseKio, kiCloseBm, kiCloseBk],
    by
      have hIdx := gdhIdxCap_le_sq pqCanonWitnessSetup pqCanonWitnessBudgetB.q_on
      have h192 : (2 : ℕ) ^ 192 = 6277101735386680763835789423207666416102355444464034512896 := by
        norm_num
      rw [h192]
      unfold kiGdhNm gdhNk0 KeyIndSigGdhHaltsClosed.sigNk0 kiCloseKio kiCloseBm kiCloseBk keyIndNIO
        sigδ
      generalize gdhIdxCap pqCanonWitnessSetup pqCanonWitnessBudgetB.q_on = I at hIdx ⊢
      have hqon : pqCanonWitnessBudgetB.q_on = 65536 := rfl
      have hqtot : pqCanonWitnessBudgetB.q_total = 1073741824 := rfl
      rw [hqon] at hIdx
      rw [hqtot]
      dsimp only [pqCanonWitnessSetup] at hIdx ⊢
      have hp20 : (2 : ℕ) ^ 20 = 1048576 := rfl
      have hp18 : (2 : ℕ) ^ 18 = 262144 := rfl
      rw [hp20, hp18]
      omega,
    by norm_num [opFitsK, kiCloseKio, kiCloseBm, kiCloseBk, keyIndNIO, sigδ]⟩

end RegimeSatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT
