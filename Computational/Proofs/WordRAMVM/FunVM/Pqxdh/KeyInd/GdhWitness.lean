/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import

import Computational.Proofs.WordRAMVM.Stdlib.Transducer
import Computational.Proofs.WordRAMVM.FunVM.Syntax
import Computational.Proofs.WordRAMVM.FunVM.Compile
import Computational.Proofs.WordRAMVM.FunVM.CompileOps
import Computational.Proofs.WordRAMVM.FunVM.WireCodec
import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
import Computational.Proofs.WordRAMVM.InterpreterBulk
import Computational.Proofs.WordRAMVM.FunVM.CoreLink
import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.Driver1
import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhQueryBounds
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEquiv
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessDriver

/-!
# Native Word-RAM GDH Witness (`gdh_ram_witness_27`)

Wires the verified 1-stage `FunDriver1Spec` (`GdhWitnessDriver.gdhDriver1Spec`) into
`Driver1.funVM_linked1_targetRAMWithin`, proves split-aware `Q10` time/address/descriptor
budget dominance against `pqxdhTimeH`, `pqxdhAddrBudget`, and `pqxdhDescH (2 ^ 27) D_A`,
and exports `gdh_ram_witness_27` matching `ShallowCombiner.pqxdhKeyIndAbstractδAt_of_ram_witnesses`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitness

open OracleComp OracleSpec
open MainSecurity
  (BitCodec LawfulBitCodec Fits RAMWordWindow RAMWidthOK ShortAnsAt
   ramWireMax wordsFor ramLinkFactor ramComposeD
   GameAdvRAMWithin GameAdvRAMWithinAt TargetRAMWithin
   restrictAnsAt specAnsAt ramTime linkOverhead)
open _root_.SignalPqxdh
  (Setup QueryBudget Primitives CryptoWellFormedPrimitivesδ
   Bytes DRKey HandshakeHdr PreKeyBundleInput
   KeyIndQuery KeyIndResponse KeyIndAdversary BoundedAdv keyIndSpec
   GapDhWithSignAdv GapDhWithSign gapDhWithSignExp
   primSpec sigAndDdhSpec sigOracleSpec gapDhOracleSpec
   isKeyIndRoQuery isKeyIndOnlineQuery isGameQuery
   gdhQueryBudget gdhPrimQueryBudget kyberPkLen kyberCtLen authMaxWireLen
   sampleScalar32 sampleRandom64 sampleCoins32 sampleBytes32 sampleDRKey96
   primImpl primBaseImpl PrimBaseSpec)
open _root_.SignalPqxdh.Security
  (stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.Abstract
  (SetupFits32 SpqrOutBounded ramWireMin GapDhNativeRAMWithin
   pqxdhTimeH pqxdhAddrBudget pqxdhDescH)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow
  (FgActiveParams FgKeyInd1KeyActiveSimState
   fgKeyInd1KeyActiveStep fgKeyInd1KeyActiveFinish fgKeyInd1KeyActiveRunWithParams
   fgKeyInd1KeyGapDhActiveAdv4 fgInitPrin1KeyActiveGdh fgGenSpkActiveGdh
   fgGenSPK1KeyActiveGdh fgGenOPKActiveGdh fgRunInitiateActiveGdh fgInitiateActiveGdh
   liftSimStep1KeyActive optNatMatches)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (runTransducer1 transducer1Impl QueryCostWithin)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FProg FFunc sampleBytes sampleBytes_length)
open Computational.Proofs.WordRAMVM.FunVM.Compile (progStepMult)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.InterpreterBulk (totalInstrs)
open Computational.Proofs.WordRAMVM.FunVM.CoreLink (bootLen dispatchOverhead)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
  (encStepBase encStepPerBit decStepBase decStepPerBit decHeapBase decHeapPerBit decHeapBound)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase
  (drvFP drvScratch drvDecodeSteps drvEncodeSteps drvEncodeAnsSteps drvCallSteps
   drvLoopIterBaseSteps drvLoopIterBaseBulk drvLoopIterBaseHeap
   drvLoopFinSteps drvLoopFinBulk drvLoopFinHeap)
open Computational.Proofs.WordRAMVM.FunVM.Driver1
  (FunDriver1Spec drv1Prog drv1MinLo drv1CodecRegs drv1Prog_size funVM_linked1_targetRAMWithin)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
  (SigDdhW sigDdhAnsBudget primSigDdhSpec_shortAnsAt_nonempty
   gapDhNativeRAMWithin_of_targetRAMWithin primSigDdhOp sigSignOp ddhOp
   gdhInSchema gdhOutSchema
   simulateQ_routeUnifAssoc_primSigDdhOp simulateQ_routeUnifAssoc_sigSignOp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
  (Q4 Q8 Q4_eq Q8_eq q4_add q4_scale q4_mono q4_of_const q4_of_m q4_of_m2 q4_of_S q4_le_lin
   q8_add q8_scale q8_mono q8_of_c q8_of_nIO q8_of_const q8_of_m q8_of_m2 q8_of_S
   q8_of_const_nIO q8_of_m_nIO q8_of_m2_nIO q8_of_S_nIO q8_norm
   pqxdhTimeH_ge pqxdhTimeH_le_pqxdhAddrBudget pqxdhAddrBudget_lt_pow_w_sub_6
   dispatchOverhead_le_650 wordsFor_le_div64_succ wordsFor_ramWireMin_le
   div64_add1_le_of_pow18 pow_sub_four_mul pow_sub_six_mul fits_and_wordsFor_of_le_nIO
   log2_le_L L_le_sumL_add_5 five_mul_qEff_le_sumL qEff_le_sumL dispatchOverhead_mul_qEff_q8
   keyInd_codec_bounds bytes_io_codec_bounds
   drvLoopIterBaseHeap_keyInd_le drvLoopIterBaseBulk_keyInd_le drvLoopIterBaseSteps_keyInd_le
   driver1_frameBase_q8
   isQueryBoundP_queryBind_iff isQueryBoundP_min isQueryBoundP_mono_pred isQueryBoundP_restrictAnsAt
   isQueryBoundP_map_inv
   ramRunHaltsAt_tighten_Q queryCostWithin_split gameAdvRAMWithin_tighten_Q
   guardRespImpl simulateQ_guardRespImpl_inl simulateQ_guardRespImpl_inr
   A_guarded guardResp_of_fits sigSign_length_eq_64
   sampleBytes32_length_of_mem_support sampleDRKey96_byteSum_of_mem_support
   respFitsGuard_initPrin respFitsGuard_corr respFitsGuard_pk respFitsGuard_spkSk
   respFitsGuard_drKey respFitsGuard_hdr respFitsGuard_initUnfresh respFitsGuard_bundle
   lawfulBitCodec_keyIndQuery lawfulBitCodec_bytes)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
  (keyIndQuerySchema keyIndRespSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
  (shcrMaxB shcrQMax shcrAMax shcrMaxAnsWords shcrRespMaxBits guardResp respFitsGuard
   shcrRespByteCap drKeyByteSum hdrByteSum bundleByteSum)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (sampleKemKeyGenSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
  (PartnerFields findPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (fgFindMatchSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers
  (gdhInitSpec gdhHandleInitPrinSpec gdhHandleCorruptIKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk (gdhHandleGenSPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers
  (gdhHandleGenOPKSpec gdhHandleRegisterKeySpec gdhHandleRevealSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail
  (gdhInitFinishSpec pushInitFgEntry applyOptFgEntry pushInitSessState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake (gdhHandleInitiateSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail
  (gdhAcceptFinishSpec pushAcceptRespState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake
  (gdhHandleAcceptSpec gdhAcceptPostSenderSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers
  (gdhHandleTestSessSpec gdhHandleRevealSessSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (pushParsedRoState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery (gdhHandleRoQuerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle (gdhHandleSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish (gdhFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhQueryBounds
  (runGdhFunVM gdhFunVMAdv runGdhFunVM_queryBound_right gdhFunVMAdv_bounded)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEquiv
  (exists_best_gdhFunVMAdv gapDhWithSign_gdhFunVMAdv_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessProg
  (gdhWitnessProg gdhWitnessProg_size gdhWitnessProg_progMaxLocals
   gdhWitnessProg_progStepMult gdhWitnessProg_progMaxOwnRegs
   gdhWitnessProg_get_wInit gdhWitnessProg_get_wHandle gdhWitnessProg_get_wFinish
   drv1Prog_gdhWitness_totalInstrs_le bootLen_drv1Prog_gdhWitness_le
   gdh_drv1CodecRegs_le gdhOutMaxBits idGdhWInit idGdhWHandle idGdhWFinish
   gdhWInitFn gdhWHandleFn gdhWFinishFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessDriver
  (GdhWSt gdhWInit gdhWHandle gdhWFinish gdhHMax gdhBInit gdhCallDepth
   gdhWInitCost gdhWRoCost gdhWOnCost gdhWHandleCost gdhWFinishCost
   gdhDriver1Spec gdhDriver1Spec_p gdhDriver1Spec_inS gdhDriver1Spec_advQS
   gdhDriver1Spec_advAS gdhDriver1Spec_outS gdhDriver1Spec_advAMaxBits
   gdhDriver1Spec_outMaxBits gdhDriver1Spec_maxAnsWords gdhDriver1Spec_initId
   gdhDriver1Spec_handleId gdhDriver1Spec_finishId gdhDriver1Spec_callDepth
   gdhDriver1Spec_initCost gdhDriver1Spec_handleCost gdhDriver1Spec_finishCost)

public section

-- ============================================================================
-- Section 1: Split Budget Dominance & `Q10` Algebra (Opaque `nIO`)
-- ============================================================================

private theorem lt_two_pow : ∀ k : Nat, k < 2 ^ k
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow n
    have hPos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by intro h; rw [h] at ih; cases ih)
    have h2 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    have hLt : (n + 1) + 0 < 2 ^ n + 2 ^ n := Nat.add_lt_add_of_le_of_lt ih hPos
    rw [Nat.add_zero, h2] at hLt
    exact hLt

private theorem log_two_three_add1_le (q : Nat) : Nat.log 2 (3 * q + 1) ≤ 3 * q := by
  have hLt : 3 * q + 1 < 2 ^ (3 * q + 1) := lt_two_pow _
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hLt)

private theorem stepCostBudget_split_ge_prod (S : Setup) (b : QueryBudget) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    let SumL := (M_off + M_on) * L
    let P := M_off * M_on
    489000 * (M_on + 1) ^ 2 + 8192 * SumL + 8192 * P ≤
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro) := by
  dsimp only
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  set L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  set SumL := (M_off + M_on) * L
  set P := M_off * M_on
  have hLead : 2 ^ 16 + 64 * ((authMaxWireLen : Nat) - 32) = 587776 :=
    Nat.eq_of_beq_eq_true (rfl : Nat.beq (2 ^ 16 + 64 * (8192 - 32)) 587776 = true)
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · -- Uniform `stepCostBudgetRAM S b`
    have hOnQ : M_on ≤ b.q_total := Nat.min_le_right _ _
    have hOffQ : M_off ≤ b.q_total := Nat.min_le_right _ _
    have hArg : M_off + 2 * M_on + 1 ≤ 3 * b.q_total + 1 := by
      have h1 : M_off + 2 * M_on ≤ b.q_total + 2 * b.q_total :=
        Nat.add_le_add hOffQ (Nat.mul_le_mul_left 2 hOnQ)
      have h3 : b.q_total + 2 * b.q_total = 3 * b.q_total := by
        rw [Nat.add_comm, Nat.mul_comm 2 b.q_total, Nat.mul_comm 3 b.q_total, ← Nat.mul_succ]
      exact Nat.add_le_add_right (h3 ▸ h1) 1
    have hLog : Nat.log 2 (M_off + 2 * M_on + 1) ≤ 3 * b.q_total :=
      Nat.le_trans (Nat.log_mono_right hArg) (log_two_three_add1_le b.q_total)
    have hL : L ≤ 5 * (b.q_total + 1) := by
      have h35 : 3 * b.q_total + 5 ≤ 5 * b.q_total + 5 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right b.q_total (by decide : 3 ≤ 5)) 5
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.le_trans (Nat.add_le_add_right hLog 5) h35
    have hSum : M_off + M_on ≤ 2 * (b.q_total + 1) := by
      have h1 : M_off + M_on ≤ b.q_total + b.q_total := Nat.add_le_add hOffQ hOnQ
      have h2 : b.q_total + b.q_total = 2 * b.q_total := (Nat.two_mul b.q_total).symm
      exact Nat.le_trans (h2 ▸ h1) (Nat.mul_le_mul_left 2 (Nat.le_succ _))
    have hSumL : SumL ≤ 10 * (b.q_total + 1) ^ 2 := by
      have h1 := Nat.mul_le_mul hSum hL
      have hEq : 2 * (b.q_total + 1) * (5 * (b.q_total + 1)) = 10 * (b.q_total + 1) ^ 2 := by
        calc 2 * (b.q_total + 1) * (5 * (b.q_total + 1))
            = (2 * 5) * ((b.q_total + 1) * (b.q_total + 1)) := by ac_rfl
          _ = 10 * (b.q_total + 1) ^ 2 := by rw [Nat.pow_two]
      exact hEq ▸ h1
    have hP : P ≤ (b.q_total + 1) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (Nat.le_trans hOffQ (Nat.le_succ _)) (Nat.le_trans hOnQ (Nat.le_succ _))
    have hOn2 : (M_on + 1) ^ 2 ≤ (b.q_total + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_le_mul (Nat.add_le_add_right hOnQ 1) (Nat.add_le_add_right hOnQ 1)
    have hLHS : 489000 * (M_on + 1) ^ 2 + 8192 * SumL + 8192 * P ≤ 579112 * (b.q_total + 1) ^ 2 := by
      have h1 := Nat.mul_le_mul_left 489000 hOn2
      have h2 : 8192 * SumL ≤ 81920 * (b.q_total + 1) ^ 2 := by
        have hEq : 8192 * (10 * (b.q_total + 1) ^ 2) = 81920 * (b.q_total + 1) ^ 2 := by
          rw [← Nat.mul_assoc]
        exact hEq ▸ Nat.mul_le_mul_left 8192 hSumL
      have h3 := Nat.mul_le_mul_left 8192 hP
      have hTot := Nat.add_le_add (Nat.add_le_add h1 h2) h3
      have hFact : 489000 * (b.q_total + 1) ^ 2 + 81920 * (b.q_total + 1) ^ 2 + 8192 * (b.q_total + 1) ^ 2 =
          579112 * (b.q_total + 1) ^ 2 := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      exact hFact ▸ hTot
    unfold stepCostBudgetRAM
    dsimp only
    rw [hLead]
    have hLeadSq : 587776 * (b.q_total + 1) * (b.q_total + 1) = 587776 * (b.q_total + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc]
    have hStep1 : 579112 * (b.q_total + 1) ^ 2 ≤ 587776 * (b.q_total + 1) * (b.q_total + 1) := by
      rw [hLeadSq]
      exact Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true (rfl : Nat.ble 579112 587776 = true))
    exact Nat.le_trans hLHS (Nat.le_trans hStep1
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
  · -- Split `stepCostBudgetSplitRAM S b b.q_ro`
    unfold stepCostBudgetSplitRAM
    dsimp only
    rw [hLead]
    have h1 : 489000 * (M_on + 1) ^ 2 ≤ 587776 * (M_on + 1) * (M_on + 1) := by
      rw [Nat.pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.le_of_ble_eq_true (rfl : Nat.ble 489000 587776 = true)))
    have h2 : 8192 * SumL = 2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) := by
      dsimp only [SumL, L]
      rw [Nat.mul_assoc, Nat.add_assoc]; rfl
    have h3 : 8192 * P = 2 ^ 13 * M_off * M_on := by
      dsimp only [P]; rw [Nat.mul_assoc]; rfl
    rw [h2, h3]
    have hPick : ∀ a b1 b2 d e f g : Nat, a + d + e ≤ a + b1 + b2 + d + e + f + g := by
      intro a b1 b2 d e f g
      have hSub : a + d + e ≤ a + b1 + b2 + d + e := by
        have hA : a ≤ a + b1 + b2 := Nat.le_trans (Nat.le_add_right a b1) (Nat.le_add_right _ b2)
        exact Nat.add_le_add_right (Nat.add_le_add_right hA d) e
      exact Nat.le_trans hSub (Nat.le_trans (Nat.le_add_right _ f) (Nat.le_add_right _ g))
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) (hPick ..)

private def Q10 (m S P nIO aI bI dI eI fI aC bC dC eC fC : Nat) : Nat :=
  Q8 m S nIO aI bI dI eI aC bC dC eC + fI * (P * nIO) + fC * P

private theorem q10_of_q8 {m S P nIO x aI bI dI eI aC bC dC eC : Nat}
    (hx : x ≤ Q8 m S nIO aI bI dI eI aC bC dC eC) :
    x ≤ Q10 m S P nIO aI bI dI eI 0 aC bC dC eC 0 := by
  unfold Q10; simp only [Nat.zero_mul, Nat.add_zero]; exact hx

private theorem q10_of_P {m S P nIO x fC : Nat} (hx : x ≤ fC * P) :
    x ≤ Q10 m S P nIO 0 0 0 0 0 0 0 0 0 fC := by
  unfold Q10; exact Nat.le_trans hx (Nat.le_add_left _ _)

private theorem q10_of_P_nIO {m S P nIO x fI : Nat} (hx : x ≤ fI * (P * nIO)) :
    x ≤ Q10 m S P nIO 0 0 0 0 fI 0 0 0 0 0 := by
  unfold Q10; exact Nat.le_trans hx (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

private theorem q10_add {m S P nIO x y aI1 bI1 dI1 eI1 fI1 aC1 bC1 dC1 eC1 fC1
    aI2 bI2 dI2 eI2 fI2 aC2 bC2 dC2 eC2 fC2 : Nat}
    (hx : x ≤ Q10 m S P nIO aI1 bI1 dI1 eI1 fI1 aC1 bC1 dC1 eC1 fC1)
    (hy : y ≤ Q10 m S P nIO aI2 bI2 dI2 eI2 fI2 aC2 bC2 dC2 eC2 fC2) :
    x + y ≤ Q10 m S P nIO (aI1 + aI2) (bI1 + bI2) (dI1 + dI2) (eI1 + eI2) (fI1 + fI2)
      (aC1 + aC2) (bC1 + bC2) (dC1 + dC2) (eC1 + eC2) (fC1 + fC2) := by
  have hSum := Nat.add_le_add hx hy
  unfold Q10 at hSum ⊢
  have hQ8 := q8_add (Nat.le_refl (Q8 m S nIO aI1 bI1 dI1 eI1 aC1 bC1 dC1 eC1))
    (Nat.le_refl (Q8 m S nIO aI2 bI2 dI2 eI2 aC2 bC2 dC2 eC2))
  have hRe : (Q8 m S nIO aI1 bI1 dI1 eI1 aC1 bC1 dC1 eC1 + fI1 * (P * nIO) + fC1 * P) +
      (Q8 m S nIO aI2 bI2 dI2 eI2 aC2 bC2 dC2 eC2 + fI2 * (P * nIO) + fC2 * P) =
      (Q8 m S nIO aI1 bI1 dI1 eI1 aC1 bC1 dC1 eC1 + Q8 m S nIO aI2 bI2 dI2 eI2 aC2 bC2 dC2 eC2) +
      (fI1 + fI2) * (P * nIO) + (fC1 + fC2) * P := by
    rw [Nat.add_mul fI1 fI2, Nat.add_mul fC1 fC2]; ac_rfl
  rw [hRe] at hSum
  exact Nat.le_trans hSum (Nat.add_le_add_right (Nat.add_le_add_right hQ8 _) _)

private theorem q10_scale {m S P nIO x k aI bI dI eI fI aC bC dC eC fC : Nat}
    (hx : x ≤ Q10 m S P nIO aI bI dI eI fI aC bC dC eC fC) :
    k * x ≤ Q10 m S P nIO (k * aI) (k * bI) (k * dI) (k * eI) (k * fI)
      (k * aC) (k * bC) (k * dC) (k * eC) (k * fC) := by
  have hSc := Nat.mul_le_mul_left k hx
  unfold Q10 at hSc ⊢
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc k fI (P * nIO), ← Nat.mul_assoc k fC P] at hSc
  have hQ8 := q8_scale (k := k) (Nat.le_refl (Q8 m S nIO aI bI dI eI aC bC dC eC))
  exact Nat.le_trans hSc (Nat.add_le_add_right (Nat.add_le_add_right hQ8 _) _)

private theorem q10_le_c_budget1 {m S P nIO c aI bI dI eI fI aC bC dC eC fC : Nat}
    (hC : 489000 * (m + 1) ^ 2 + 8192 * S + 8192 * P ≤ c)
    (haI : aI ≤ 489000) (hbI : bI ≤ 978000) (hdI : dI ≤ 489000) (heI : eI ≤ 8192) (hfI : fI ≤ 8192)
    (haC : aC ≤ 128188416000) (hbC : bC ≤ 256376832000) (hdC : dC ≤ 128188416000)
    (heC : eC ≤ 2147483648) (hfC : fC ≤ 2147483648) :
    Q10 m S P nIO aI bI dI eI fI aC bC dC eC fC ≤ 4 * (2 ^ 16 * c) + c * nIO := by
  unfold Q10
  rw [Q8_eq]
  have hI4 : Q4 m S aI bI dI eI ≤ 489000 * (m + 1) ^ 2 + 8192 * S :=
    q4_le_lin haI hbI hdI heI (Nat.le_refl _)
  have hI : Q4 m S aI bI dI eI + fI * P ≤ c :=
    Nat.le_trans (Nat.add_le_add hI4 (Nat.mul_le_mul_right P hfI)) hC
  have hInIO : Q4 m S aI bI dI eI * nIO + fI * (P * nIO) ≤ c * nIO := by
    have := Nat.mul_le_mul_right nIO hI
    rw [Nat.add_mul, Nat.mul_assoc] at this
    exact this
  have hC4 : Q4 m S aC bC dC eC ≤ 128188416000 * (m + 1) ^ 2 + 2147483648 * S :=
    q4_le_lin haC hbC hdC heC (Nat.le_refl _)
  have hC4P : Q4 m S aC bC dC eC + fC * P ≤ 262144 * (489000 * (m + 1) ^ 2 + 8192 * S + 8192 * P) := by
    have h1 := Nat.add_le_add hC4 (Nat.mul_le_mul_right P hfC)
    have hEq : 262144 * (489000 * (m + 1) ^ 2 + 8192 * S + 8192 * P) =
        128188416000 * (m + 1) ^ 2 + 2147483648 * S + 2147483648 * P := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact hEq ▸ h1
  have hCC : Q4 m S aC bC dC eC + fC * P ≤ 4 * (2 ^ 16 * c) := by
    have h4 : 4 * (2 ^ 16 * c) = 262144 * c := by
      rw [← Nat.mul_assoc]
      exact congrArg (· * c) (Nat.eq_of_beq_eq_true (rfl : Nat.beq (4 * 2 ^ 16) 262144 = true))
    rw [h4]
    exact Nat.le_trans hC4P (Nat.mul_le_mul_left 262144 hC)
  have hRe : Q4 m S aI bI dI eI * nIO + Q4 m S aC bC dC eC + fI * (P * nIO) + fC * P =
      (Q4 m S aC bC dC eC + fC * P) + (Q4 m S aI bI dI eI * nIO + fI * (P * nIO)) := by ac_rfl
  rw [hRe]
  exact Nat.add_le_add hCC hInIO

-- ============================================================================
-- Section 2: Concrete GDH Driver1 Budget & `hStepFit` Bounds (Opaque `nIO`)
-- ============================================================================

private theorem shcrMaxB_le_div9 {n nIO : Nat} (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO) :
    shcrMaxB n ≤ nIO / 9 := by
  unfold shcrMaxB
  refine Nat.max_le.mpr ⟨?_, Nat.div_le_div_right hn⟩
  have h1 : 16384 ≤ 2 ^ 18 / 9 := Nat.le_of_ble_eq_true (rfl : Nat.ble 16384 (2 ^ 18 / 9) = true)
  exact Nat.le_trans h1 (Nat.div_le_div_right hNIO)

private theorem mul_shcrMaxB_le {n nIO a k : Nat} (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO)
    (hak : a ≤ 9 * k) : a * shcrMaxB n ≤ k * nIO := by
  have h1 := Nat.mul_le_mul hak (shcrMaxB_le_div9 hn hNIO)
  have h2 : 9 * k * (nIO / 9) = k * (9 * (nIO / 9)) := by ac_rfl
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left k (Nat.mul_div_le nIO 9))

private theorem maxBInv_le_nIO {n nIO : Nat} (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO) :
    max (2 ^ 17) (n / 9) ≤ nIO :=
  Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble (2 ^ 17) (2 ^ 18) = true)) hNIO,
    Nat.le_trans (Nat.div_le_self n 9) hn⟩

private theorem shcrAMax_le_6nIO {n nIO : Nat} (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO) :
    shcrAMax n ≤ 6 * nIO := by
  unfold shcrAMax shcrQMax
  have hM : 45 * shcrMaxB n ≤ 5 * nIO := mul_shcrMaxB_le (a := 45) (k := 5) hn hNIO (by decide)
  have hC : 45 * 1 + 320 + 2 ^ 17 ≤ nIO :=
    Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble (45 * 1 + 320 + 2 ^ 17) (2 ^ 18) = true)) hNIO
  have hRe : 45 * (shcrMaxB n + 1) + 320 + 2 ^ 17 = 45 * shcrMaxB n + (45 * 1 + 320 + 2 ^ 17) := by
    rw [Nat.mul_add]; ac_rfl
  have h6 : 5 * nIO + nIO = 6 * nIO := by
    rw [Nat.mul_comm 5 nIO, Nat.mul_comm 6 nIO, ← Nat.mul_succ]
  rw [hRe]
  exact h6 ▸ Nat.add_le_add hM hC

private theorem shcrMaxAnsWords_le_nIO_add1 {n nIO : Nat} (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO) :
    shcrMaxAnsWords n ≤ nIO + 1 := by
  unfold shcrMaxAnsWords
  have hA := shcrAMax_le_6nIO hn hNIO
  have hDiv : shcrAMax n / 64 ≤ nIO :=
    Nat.le_trans (Nat.div_le_div_right hA)
      (Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right nIO (by decide : 6 ≤ 64)))
        (by rw [Nat.mul_div_right nIO (by decide : 0 < 64)]))
  exact Nat.le_trans (wordsFor_le_div64_succ (Nat.le_refl 64)) (Nat.add_le_add_right hDiv 1)

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_cases hb : b = 0
    · subst hb; cases Nat.eq_zero_of_le_zero h; exact Nat.le_refl _
    · rw [Nat.le_log2 hb]
      exact Nat.le_trans (Nat.log2_self_le ha) h

private theorem gdhHMax_add1_le_2L (b : QueryBudget) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    gdhHMax b + 1 ≤ 2 * L := by
  dsimp only
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  set L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  have hLog : Nat.log2 (M_off + 1) ≤ Nat.log 2 (M_off + 2 * M_on + 1) + 1 := by
    have h1 : Nat.log2 (M_off + 1) ≤ Nat.log2 (M_off + M_on + 2) :=
      nat_log2_mono (Nat.add_le_add (Nat.le_add_right M_off M_on) (by decide : 1 ≤ 2))
    -- Use `Nat.log2_eq_log_two`? Avoid naming dependency: `2 ^ log2 (k+1) ≤ k+1` gives `log2 ≤ log 2`.
    have hPow : 2 ^ Nat.log2 (M_off + 1) ≤ M_off + 2 * M_on + 1 :=
      Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero _))
        (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
    have hLe : Nat.log2 (M_off + 1) ≤ Nat.log 2 (M_off + 2 * M_on + 1) :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) hPow
    exact Nat.le_trans hLe (Nat.le_succ _)
  unfold gdhHMax
  change 2 * Nat.log2 (M_off + 1) + 1 + 1 ≤ 2 * (Nat.log 2 (M_off + 2 * M_on + 1) + 5)
  have h1 := Nat.mul_le_mul_left 2 hLog
  have h2 : 2 * (Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 2 ≤ 2 * (Nat.log 2 (M_off + 2 * M_on + 1) + 5) := by
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add_left (by decide : 2 * 1 + 2 ≤ 2 * 5) _
  have hEq : 2 * Nat.log2 (M_off + 1) + 1 + 1 = 2 * Nat.log2 (M_off + 1) + 2 := Nat.add_assoc _ 1 1
  rw [hEq]
  exact Nat.le_trans (Nat.add_le_add_right h1 2) h2

private theorem five_mul_mOff_le_sumL (b : QueryBudget) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    5 * M_off ≤ (M_off + M_on) * L := by
  dsimp only
  rw [Nat.mul_comm 5]
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left 5 _)

private theorem mul_mOff_le_sumL (b : QueryBudget) {k q : Nat} (hk : k ≤ 5 * q) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    k * M_off ≤ q * ((M_off + M_on) * L) := by
  dsimp only
  have h1 := Nat.mul_le_mul_right (min b.q_ro b.q_total) hk
  have h2 : 5 * q * min b.q_ro b.q_total = q * (5 * min b.q_ro b.q_total) := by ac_rfl
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left q (five_mul_mOff_le_sumL b))

private theorem mul_qEff_le_sumL (b : QueryBudget) {k q : Nat} (hk : k ≤ 5 * q) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    k * min b.q_total (M_off + M_on) ≤ q * ((M_off + M_on) * L) := by
  dsimp only
  have h1 := Nat.mul_le_mul_right (min b.q_total (min b.q_ro b.q_total + min b.q_on b.q_total)) hk
  have h2 : 5 * q * min b.q_total (min b.q_ro b.q_total + min b.q_on b.q_total) =
      q * (5 * min b.q_total (min b.q_ro b.q_total + min b.q_on b.q_total)) := by ac_rfl
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left q (five_mul_qEff_le_sumL b.q_total _ _))

private theorem mOff_mul_hAdd1_le_2sumL (b : QueryBudget) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    M_off * (gdhHMax b + 1) ≤ 2 * ((M_off + M_on) * L) := by
  dsimp only
  have h1 := Nat.mul_le_mul (Nat.le_add_right (min b.q_ro b.q_total) (min b.q_on b.q_total)) (gdhHMax_add1_le_2L b)
  have h2 : (min b.q_ro b.q_total + min b.q_on b.q_total) * (2 * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5)) =
      2 * ((min b.q_ro b.q_total + min b.q_on b.q_total) * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5)) := by
    ac_rfl
  exact h2 ▸ h1

private theorem gdhWOnCost_steps_q10 {n nIO : Nat} (b : QueryBudget)
    (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    let SumL := (M_off + M_on) * L
    let P := M_off * M_on
    (gdhWOnCost b n nIO).steps ≤
      Q10 M_on SumL P nIO 0 26 35 0 0 0 1670000 1410300 1100 0 := by
  dsimp only [gdhWOnCost]
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  set L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  set SumL := (M_off + M_on) * L
  set P := M_off * M_on
  have h1 : 228 * (M_on * shcrMaxB n) ≤ 26 * M_on * nIO := by
    have := Nat.mul_le_mul_left M_on (mul_shcrMaxB_le (a := 228) (k := 26) hn hNIO (by decide))
    have hL : 228 * (M_on * shcrMaxB n) = M_on * (228 * shcrMaxB n) := by ac_rfl
    have hR : M_on * (26 * nIO) = 26 * M_on * nIO := by ac_rfl
    rw [hL, ← hR]; exact this
  have h2 : 310 * shcrMaxB n ≤ 35 * nIO := mul_shcrMaxB_le (a := 310) (k := 35) hn hNIO (by decide)
  have h3 : 5500 * M_off ≤ 1100 * SumL := mul_mOff_le_sumL b (by decide : 5500 ≤ 5 * 1100)
  refine q10_of_q8 ?_
  have ht1 : 228 * (M_on * shcrMaxB n) + 310 * shcrMaxB n ≤ Q8 M_on SumL nIO 0 26 35 0 0 0 0 0 :=
    q8_add (q8_of_m_nIO h1) (q8_of_const_nIO h2)
  have ht2 : 1670000 * M_on + 5500 * M_off + 1410300 ≤ Q8 M_on SumL nIO 0 0 0 0 0 1670000 1410300 1100 :=
    q8_add (q8_add (q8_of_m (Nat.le_refl _)) (q8_of_S h3)) (q8_of_const (Nat.le_refl _))
  have hTot := q8_add ht1 ht2
  have hRe : 228 * (M_on * shcrMaxB n) + 310 * shcrMaxB n + 1670000 * M_on + 5500 * M_off + 1410300 =
      (228 * (M_on * shcrMaxB n) + 310 * shcrMaxB n) + (1670000 * M_on + 5500 * M_off + 1410300) := by ac_rfl
  rw [hRe]
  exact hTot

private theorem gdhWFinishCost_steps_q10 {n nIO : Nat} (b : QueryBudget)
    (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    let SumL := (M_off + M_on) * L
    let P := M_off * M_on
    (gdhWFinishCost b n nIO).steps ≤
      Q10 M_on SumL P nIO 0 11 0 0 0 180 533000 320 260 0 := by
  dsimp only [gdhWFinishCost]
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  set L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  set SumL := (M_off + M_on) * L
  set P := M_off * M_on
  have h1 : 96 * (M_on * shcrMaxB n) ≤ 11 * M_on * nIO := by
    have := Nat.mul_le_mul_left M_on (mul_shcrMaxB_le (a := 96) (k := 11) hn hNIO (by decide))
    have hL : 96 * (M_on * shcrMaxB n) = M_on * (96 * shcrMaxB n) := by ac_rfl
    have hR : M_on * (11 * nIO) = 11 * M_on * nIO := by ac_rfl
    rw [hL, ← hR]; exact this
  have h3 : 1300 * M_off ≤ 260 * SumL := mul_mOff_le_sumL b (by decide : 1300 ≤ 5 * 260)
  refine q10_of_q8 ?_
  have ht1 : 96 * (M_on * shcrMaxB n) + 180 * (M_on * M_on) ≤ Q8 M_on SumL nIO 0 11 0 0 180 0 0 0 :=
    q8_add (q8_of_m_nIO h1) (q8_of_m2 (Nat.le_refl _))
  have ht2 : 533000 * M_on + 1300 * M_off + 320 ≤ Q8 M_on SumL nIO 0 0 0 0 0 533000 320 260 :=
    q8_add (q8_add (q8_of_m (Nat.le_refl _)) (q8_of_S h3)) (q8_of_const (Nat.le_refl _))
  have hRe : 96 * (M_on * shcrMaxB n) + 180 * (M_on * M_on) + 533000 * M_on + 1300 * M_off + 320 =
      (96 * (M_on * shcrMaxB n) + 180 * (M_on * M_on)) + (533000 * M_on + 1300 * M_off + 320) := by ac_rfl
  rw [hRe]
  exact q8_add ht1 ht2

private theorem le_pqxdhTimeH_of_c_budget1 {S : Setup} {b : QueryBudget} {T_A nIO x : Nat}
    (hx : x ≤ 4 * (2 ^ 16 * min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)) +
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro) * nIO) :
    x ≤ pqxdhTimeH S b b.q_ro T_A nIO := by
  have hT := pqxdhTimeH_ge S b T_A nIO
  dsimp only at hT
  rw [Nat.add_assoc] at hT
  exact Nat.le_trans (Nat.le_trans hx (Nat.le_add_left _ T_A)) hT

private theorem gdh_hStepFit {S : Setup} {b : QueryBudget} {w n T_A nIO : Nat}
    (hWin : RAMWordWindow w) (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) :
    gdhBInit b n +
      32 * max (gdhWOnCost b n nIO).steps (gdhWFinishCost b n nIO).steps + 6 < 2 ^ w := by
  have hw : 64 ≤ w := hWin.1
  have hAddrLt : 16 * pqxdhAddrBudget S b T_A nIO + nIO + 1 < 2 ^ (w - 6) :=
    pqxdhAddrBudget_lt_pow_w_sub_6 hWin hOK
  have hC := stepCostBudget_split_ge_prod S b
  have hTimeLe : pqxdhTimeH S b b.q_ro T_A nIO ≤ pqxdhAddrBudget S b T_A nIO :=
    pqxdhTimeH_le_pqxdhAddrBudget S b T_A nIO
  have hOnLeT : (gdhWOnCost b n nIO).steps ≤ pqxdhTimeH S b b.q_ro T_A nIO :=
    le_pqxdhTimeH_of_c_budget1
      (Nat.le_trans (gdhWOnCost_steps_q10 b hn hNIO)
        (q10_le_c_budget1 hC
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))
          (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))))
  have hFinLeT : (gdhWFinishCost b n nIO).steps ≤ pqxdhTimeH S b b.q_ro T_A nIO :=
    le_pqxdhTimeH_of_c_budget1
      (Nat.le_trans (gdhWFinishCost_steps_q10 b hn hNIO)
        (q10_le_c_budget1 hC
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))
          (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))))
  have hMaxLeAddr : max (gdhWOnCost b n nIO).steps (gdhWFinishCost b n nIO).steps ≤
      pqxdhAddrBudget S b T_A nIO :=
    Nat.max_le.mpr ⟨Nat.le_trans hOnLeT hTimeLe, Nat.le_trans hFinLeT hTimeLe⟩
  have h32 : 32 * max (gdhWOnCost b n nIO).steps (gdhWFinishCost b n nIO).steps ≤
      2 * (16 * pqxdhAddrBudget S b T_A nIO) := by
    have := Nat.mul_le_mul_left 32 hMaxLeAddr
    have hEq : 32 * pqxdhAddrBudget S b T_A nIO = 2 * (16 * pqxdhAddrBudget S b T_A nIO) := by
      rw [← Nat.mul_assoc]
    exact hEq ▸ this
  have hQtLe : b.q_total + 1 ≤ pqxdhAddrBudget S b T_A nIO := by
    refine Nat.le_trans ?_ hTimeLe
    unfold pqxdhTimeH ramTime
    dsimp only [MainSecurity.ramTimeK, MainSecurity.ramQueryIOK, MainSecurity.ramTime0]
    set c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
    have h1 : b.q_total + 1 ≤ 1024 * ((b.q_total + 1) * (nIO + 1)) :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024))
        (Nat.mul_le_mul_left 1024 (Nat.le_mul_of_pos_right _ (Nat.succ_pos nIO)))
    have h2 : 1024 * ((b.q_total + 1) * (nIO + 1)) ≤
        2 ^ 16 * c + 1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 :=
      Nat.le_trans (Nat.le_add_left _ (2 ^ 16 * c)) (Nat.le_add_right _ 1024)
    have h3 := Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
    exact Nat.le_trans (Nat.le_trans h3 (Nat.le_add_left _ T_A))
      (Nat.le_trans (Nat.le_add_right _ (linkOverhead b.q_total nIO)) (Nat.le_add_right _ (c * (nIO + 64))))
  have hPow32 : 2 ^ 32 < 2 ^ (w - 6) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_lt_of_le (by decide : 32 < 64 - 6) (Nat.sub_le_sub_right hw 6))
  have hQtLt : b.q_total + 1 < 2 ^ (w - 6) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hQtLe (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
      (Nat.le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1)))) hAddrLt
  have hNIOLt : nIO < 2 ^ (w - 6) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left nIO _) (Nat.le_add_right _ 1)) hAddrLt
  have hBInit : gdhBInit b n ≤ 6 * 2 ^ (w - 6) := by
    unfold gdhBInit
    refine Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_lt hPow32) (Nat.le_mul_of_pos_left _ (by decide : 0 < 6)),
      Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_lt hQtLt) (Nat.le_mul_of_pos_left _ (by decide : 0 < 6)),
        Nat.le_trans (shcrAMax_le_6nIO hn hNIO) (Nat.mul_le_mul_left 6 (Nat.le_of_lt hNIOLt))⟩⟩
  have h32Lt : 32 * max (gdhWOnCost b n nIO).steps (gdhWFinishCost b n nIO).steps ≤ 2 * 2 ^ (w - 6) :=
    Nat.le_trans h32 (Nat.mul_le_mul_left 2 (Nat.le_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1)) hAddrLt)))
  have h6Lt : 6 < 2 ^ (w - 6) :=
    Nat.lt_of_lt_of_le (by decide : 6 < 2 ^ (64 - 6)) (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hw 6))
  have hSum : gdhBInit b n + 32 * max (gdhWOnCost b n nIO).steps (gdhWFinishCost b n nIO).steps + 6 <
      9 * 2 ^ (w - 6) := by
    have h8 : gdhBInit b n + 32 * max (gdhWOnCost b n nIO).steps (gdhWFinishCost b n nIO).steps ≤ 8 * 2 ^ (w - 6) := by
      have := Nat.add_le_add hBInit h32Lt
      have hEq : 6 * 2 ^ (w - 6) + 2 * 2 ^ (w - 6) = 8 * 2 ^ (w - 6) := by rw [← Nat.add_mul]
      exact hEq ▸ this
    have h9 : 8 * 2 ^ (w - 6) + 2 ^ (w - 6) = 9 * 2 ^ (w - 6) := by
      rw [Nat.mul_comm 8, Nat.mul_comm 9, ← Nat.mul_succ]
    exact h9 ▸ Nat.add_lt_add_of_le_of_lt h8 h6Lt
  have h9Pow : 9 * 2 ^ (w - 6) ≤ 2 ^ w := by
    have h64 : 64 * 2 ^ (w - 6) = 2 ^ w := by
      have hSub := pow_sub_six_mul hw
      have hSub4 := pow_sub_four_mul hw
      calc 64 * 2 ^ (w - 6) = (4 * 16) * 2 ^ (w - 6) := rfl
        _ = (2 ^ (w - 6) * 4) * 16 := by ac_rfl
        _ = 2 ^ (w - 4) * 16 := by rw [hSub]
        _ = 2 ^ w := hSub4
    exact h64 ▸ Nat.mul_le_mul_right _ (by decide : 9 ≤ 64)
  exact Nat.lt_of_lt_of_le hSum h9Pow

/-- Complete time, addressability, boot-length, and description bounds for `gdhDriver1Spec`
    with `nIO := n + 2 ^ 18` kept strictly opaque (`hNIO`, `hn`). -/
private theorem gdh_driver1_budgets {S : Setup} {b : QueryBudget} {w n T_A D_A nIO : Nat}
    (cfg : GdhCfg) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnHi : n ≤ ramWireMax)
    (hn : n ≤ nIO) (hNIO : 2 ^ 18 ≤ nIO) (hnEq : nIO = n + 2 ^ 18)
    (hS : SetupFits32 S) (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (hDA : Fits w D_A)
    (hStepFit : gdhBInit b n +
      32 * max (gdhWOnCost b n (n + 2 ^ 18)).steps (gdhWFinishCost b n (n + 2 ^ 18)).steps + 6 < 2 ^ w) :
    let M_off := min b.q_ro b.q_total
    let M_on := min b.q_on b.q_total
    let Q_eff := min b.q_total (M_off + M_on)
    let roC := gdhWRoCost b n (n + 2 ^ 18)
    let onC := gdhWOnCost b n (n + 2 ^ 18)
    let stepB := M_off * roC.steps + M_on * onC.steps
    let bulkB := M_off * roC.bulk + M_on * onC.bulk
    let qB := M_off * roC.q + M_on * onC.q
    let heapB := M_off * roC.heap + M_on * onC.heap
    let D := gdhDriver1Spec cfg S b w n Q_eff stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit
    Fits w (2 ^ (w - 4) + D.layout.frameBase + D.maxAddr) ∧
    bootLen D.prog < 2 ^ 32 ∧
    bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + T_A + D.budgetB +
      dispatchOverhead D_A * (Q_eff + 1) ≤ pqxdhTimeH S b b.q_ro T_A nIO ∧
    ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size +
      2 ^ 20 + (BitCodec.encode ([] : Bytes)).length ≤ pqxdhDescH (2 ^ 27) D_A := by
  dsimp only
  set M_off := min b.q_ro b.q_total
  set M_on := min b.q_on b.q_total
  set Q_eff := min b.q_total (M_off + M_on)
  set L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  set SumL := (M_off + M_on) * L
  set P := M_off * M_on
  set roC := gdhWRoCost b n (n + 2 ^ 18)
  set onC := gdhWOnCost b n (n + 2 ^ 18)
  set stepB := M_off * roC.steps + M_on * onC.steps
  set bulkB := M_off * roC.bulk + M_on * onC.bulk
  set qB := M_off * roC.q + M_on * onC.q
  set heapB := M_off * roC.heap + M_on * onC.heap
  set D := gdhDriver1Spec cfg S b w n Q_eff stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit
  have hw : 64 ≤ w := hWin.1
  have hDp : D.p = gdhWitnessProg cfg S b := gdhDriver1Spec_p ..
  have hDinS : D.inS = _ := gdhDriver1Spec_inS ..
  have hDadvQS : D.advQS = keyIndQuerySchema S := gdhDriver1Spec_advQS ..
  have hDadvAS : D.advAS = keyIndRespSchema := gdhDriver1Spec_advAS ..
  have hDoutS : D.outS = _ := gdhDriver1Spec_outS ..
  have hDadvA : D.advAMaxBits = n + shcrRespMaxBits := gdhDriver1Spec_advAMaxBits ..
  have hDoutMax : D.outMaxBits = gdhOutMaxBits := gdhDriver1Spec_outMaxBits ..
  have hDmaxW : D.maxAnsWords = shcrMaxAnsWords n := gdhDriver1Spec_maxAnsWords ..
  have hDinitId : D.initId = idGdhWInit := gdhDriver1Spec_initId ..
  have hDhandleId : D.handleId = idGdhWHandle := gdhDriver1Spec_handleId ..
  have hDfinishId : D.finishId = idGdhWFinish := gdhDriver1Spec_finishId ..
  have hDcd : D.callDepth = gdhCallDepth b := gdhDriver1Spec_callDepth ..
  have hDinitC : D.initCost = gdhWInitCost := gdhDriver1Spec_initCost ..
  have hDfinC : D.finishCost = gdhWFinishCost b n (n + 2 ^ 18) := gdhDriver1Spec_finishCost ..
  have hProgEq : D.prog = drv1Prog w D.lo (gdhWitnessProg cfg S b)
      D.inS (keyIndQuerySchema S) keyIndRespSchema D.outS (n + shcrRespMaxBits) gdhOutMaxBits
      idGdhWInit idGdhWHandle idGdhWFinish := by
    dsimp only [FunDriver1Spec.prog]; rw [hDp, hDadvQS, hDadvAS, hDadvA, hDoutMax, hDinitId, hDhandleId, hDfinishId]
  have hInstrs : totalInstrs D.prog ≤ 98000 := by
    rw [hProgEq, hDinS, hDoutS]; exact drv1Prog_gdhWitness_totalInstrs_le ..
  have hBoot : bootLen D.prog ≤ 1200000 := by
    rw [hProgEq, hDinS, hDoutS]; exact bootLen_drv1Prog_gdhWitness_le ..
  have hProgSize : D.prog.size = 95 := by
    rw [hProgEq, drv1Prog_size, gdhWitnessProg_size]
  have hWMin : wordsFor w ramWireMin ≤ 1025 := wordsFor_ramWireMin_le hw
  have hWOut : wordsFor w gdhOutMaxBits ≤ 2345 :=
    Nat.le_trans (wordsFor_le_div64_succ hw) (Nat.le_of_ble_eq_true (rfl : Nat.ble (150000 / 64 + 1) 2345 = true))
  have hMaxB : max (2 ^ 17) (n / 9) ≤ nIO := maxBInv_le_nIO hn hNIO
  have hC := stepCostBudget_split_ge_prod S b
  have hTimeGe := pqxdhTimeH_ge S b T_A nIO
  have hTimeLe : pqxdhTimeH S b b.q_ro T_A nIO ≤ pqxdhAddrBudget S b T_A nIO :=
    pqxdhTimeH_le_pqxdhAddrBudget S b T_A nIO
  -- 1. `stepB` in `Q10`
  have hRoStep : M_off * roC.steps ≤ Q10 M_on SumL P nIO 0 0 0 0 0 0 0 0 421912 28140 := by
    dsimp only [roC, gdhWRoCost]
    rw [Nat.mul_add, Nat.mul_add]
    have h1 : M_off * (M_on * 28140) ≤ 28140 * P := by
      have hEq : M_off * (M_on * 28140) = 28140 * P := by dsimp only [P]; ac_rfl
      exact Nat.le_of_eq hEq
    have h2 : M_off * (200 * (gdhHMax b + 1)) ≤ 400 * SumL := by
      have hEq : M_off * (200 * (gdhHMax b + 1)) = 200 * (M_off * (gdhHMax b + 1)) := by ac_rfl
      have hMulEq : 200 * (2 * SumL) = 400 * SumL := by rw [← Nat.mul_assoc]
      rw [hEq]; exact hMulEq ▸ Nat.mul_le_mul_left 200 (mOff_mul_hAdd1_le_2sumL b)
    have h3 : M_off * 2107560 ≤ 421512 * SumL := by
      rw [Nat.mul_comm]
      exact mul_mOff_le_sumL b (Nat.le_of_ble_eq_true (rfl : Nat.ble 2107560 (5 * 421512) = true))
    exact q10_add (q10_add (q10_of_P h1) (q10_of_q8 (q8_of_S h2))) (q10_of_q8 (q8_of_S h3))
  have hOnStep : M_on * onC.steps ≤ Q10 M_on SumL P nIO 26 35 0 0 0 1670000 1410300 0 0 5500 := by
    dsimp only [onC, gdhWOnCost]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : M_on * (228 * (M_on * shcrMaxB n)) ≤ 26 * (M_on * M_on) * nIO := by
      have := Nat.mul_le_mul_left (M_on * M_on) (mul_shcrMaxB_le (a := 228) (k := 26) hn hNIO (by decide))
      have hL : M_on * (228 * (M_on * shcrMaxB n)) = (M_on * M_on) * (228 * shcrMaxB n) := by ac_rfl
      have hR : (M_on * M_on) * (26 * nIO) = 26 * (M_on * M_on) * nIO := by ac_rfl
      rw [hL, ← hR]; exact this
    have h2 : M_on * (310 * shcrMaxB n) ≤ 35 * M_on * nIO := by
      have := Nat.mul_le_mul_left M_on (mul_shcrMaxB_le (a := 310) (k := 35) hn hNIO (by decide))
      have hL : M_on * (310 * shcrMaxB n) = M_on * (310 * shcrMaxB n) := rfl
      have hR : M_on * (35 * nIO) = 35 * M_on * nIO := by ac_rfl
      rw [← hR]; exact this
    have h3 : M_on * (1670000 * M_on) ≤ 1670000 * (M_on * M_on) := by
      have hEq : M_on * (1670000 * M_on) = 1670000 * (M_on * M_on) := by ac_rfl
      exact Nat.le_of_eq hEq
    have h4 : M_on * (5500 * M_off) ≤ 5500 * P := by
      have hEq : M_on * (5500 * M_off) = 5500 * P := by dsimp only [P]; ac_rfl
      exact Nat.le_of_eq hEq
    have h5 : M_on * 1410300 ≤ 1410300 * M_on := Nat.le_of_eq (Nat.mul_comm _ _)
    exact q10_add (q10_add (q10_add (q10_add (q10_of_q8 (q8_of_m2_nIO h1)) (q10_of_q8 (q8_of_m_nIO h2)))
      (q10_of_q8 (q8_of_m2 h3))) (q10_of_P h4)) (q10_of_q8 (q8_of_m h5))
  have hStepBQ10 := q10_add hRoStep hOnStep
  -- 2. `D.stepFuel` in `Q10`
  have hStepFuel : D.stepFuel ≤ Q10 M_on SumL P nIO 702 1242 0 16 0 45094860 52469100 3350000 11400169 908280 := by
    dsimp only [FunDriver1Spec.stepFuel]
    rw [hDp, hDinS, hDadvQS, hDadvAS, hDoutS, hDadvA, hDoutMax, hDinitId, hDhandleId, hDfinishId, hDinitC, hDfinC]
    dsimp only [gdhInSchema, gdhOutSchema]
    have hMult : progStepMult (gdhWitnessProg cfg S b) = 27 := gdhWitnessProg_progStepMult cfg S b
    have hB := bytes_io_codec_bounds
    have hDecIn : drvDecodeSteps (.pair .bytes .bytes) ramWireMin ≤ 917705 := by
      unfold drvDecodeSteps
      rw [hB.2.2.2.2.2.2.2.1]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hB.2.2.2.2.2.2.1 1) _)
        (Nat.le_of_ble_eq_true (rfl : Nat.ble (1 + 200 + 14 * ramWireMin) 917705 = true))
    have hCallInit : drvCallSteps (gdhWitnessProg cfg S b) idGdhWInit gdhWInitCost ≤ 2710 := by
      unfold drvCallSteps
      rw [hMult, gdhWitnessProg_get_wInit]; dsimp only [Option.map, Option.getD, gdhWInitFn, gdhWInitCost]
      exact Nat.le_of_ble_eq_true (rfl : Nat.ble (27 * 100 + 5 + 2) 2710 = true)
    have hIterSt : Q_eff * drvLoopIterBaseSteps w n (n + shcrRespMaxBits) (gdhWitnessProg cfg S b)
        idGdhWHandle (keyIndQuerySchema S) keyIndRespSchema ≤ Q10 M_on SumL P nIO 0 0 0 16 0 0 0 0 1525 0 := by
      have hLoc : ((gdhWitnessProg cfg S b)[idGdhWHandle]?.map FFunc.nLocals).getD 0 ≤ 12 := by
        rw [gdhWitnessProg_get_wHandle]; dsimp only [Option.map, Option.getD, gdhWHandleFn]; exact Nat.le_refl 12
      have hBase := drvLoopIterBaseSteps_keyInd_le (n := n) S (p := gdhWitnessProg cfg S b) (handleId := idGdhWHandle) (hLoc := 12) hw hLoc
      rw [← hnEq] at hBase
      have hMul := Nat.mul_le_mul_left Q_eff hBase
      rw [Nat.mul_add] at hMul
      have hA : Q_eff * (80 * nIO) ≤ 16 * SumL * nIO := by
        have h1 := mul_qEff_le_sumL b (k := 80) (q := 16) (by decide)
        have h2 := Nat.mul_le_mul_right nIO h1
        have hL : Q_eff * (80 * nIO) = (80 * Q_eff) * nIO := by ac_rfl
        have hR : 16 * SumL * nIO = 16 * SumL * nIO := rfl
        rw [hL]; exact h2
      have hB' : Q_eff * (7600 + 12) ≤ 1525 * SumL := by
        rw [Nat.mul_comm]
        exact mul_qEff_le_sumL b (by decide : 7600 + 12 ≤ 5 * 1525)
      exact q10_of_q8 (Nat.le_trans hMul (q8_add (q8_of_S_nIO hA) (q8_of_S hB')))
    have hMultStepB := q10_scale (k := 27) hStepBQ10
    have hFinSt : drvLoopFinSteps w gdhOutMaxBits (gdhWitnessProg cfg S b) idGdhWFinish .bytes
        (gdhWFinishCost b n (n + 2 ^ 18)) ≤ Q10 M_on SumL P nIO 0 297 0 0 0 4860 14391000 2429500 7020 0 := by
      unfold drvLoopFinSteps drvCallSteps drvDecodeSteps drvEncodeSteps
      rw [hMult, gdhWitnessProg_get_wFinish]
      dsimp only [Option.map, Option.getD, gdhWFinishFn]
      have hBool : 1 + decStepBase .bool + decStepPerBit .bool * 1 ≤ 41 := by
        rw [hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.add_le_add_right (Nat.add_le_add_left hB.2.2.2.2.2.2.2.2.2.2.2.2.1 1) 0
      have hEncOut : 5 * wordsFor w gdhOutMaxBits + 12 + encStepBase .bytes + encStepPerBit .bytes * gdhOutMaxBits ≤ 2411837 := by
        rw [hB.2.2.2.2.2.1]
        have := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hWOut) 12) hB.2.2.2.2.1
        exact Nat.le_trans (Nat.add_le_add_right this _)
          (Nat.le_of_ble_eq_true (rfl : Nat.ble (5 * 2345 + 12 + 100 + 16 * 150000) 2411837 = true))
      have hFinS27 := q10_scale (k := 27) (gdhWFinishCost_steps_q10 b hn hNIO)
      rw [← hnEq]
      have hFix : 14 + (1 + decStepBase .bool + decStepPerBit .bool * 1) + (5 + 2) +
          (5 * wordsFor w gdhOutMaxBits + 12 + encStepBase .bytes + encStepPerBit .bytes * gdhOutMaxBits) ≤ 2420860 :=
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hBool 14) 7) hEncOut)
          (Nat.le_of_ble_eq_true (rfl : Nat.ble (14 + 41 + 7 + 2411837) 2420860 = true))
      have hRe : 14 + (1 + decStepBase .bool + decStepPerBit .bool * 1) +
          (27 * (gdhWFinishCost b n nIO).steps + 5 + 2) +
          (5 * wordsFor w gdhOutMaxBits + 12 + encStepBase .bytes + encStepPerBit .bytes * gdhOutMaxBits) =
          27 * (gdhWFinishCost b n nIO).steps +
            (14 + (1 + decStepBase .bool + decStepPerBit .bool * 1) + (5 + 2) +
              (5 * wordsFor w gdhOutMaxBits + 12 + encStepBase .bytes + encStepPerBit .bytes * gdhOutMaxBits)) := by ac_rfl
      rw [hRe]
      have hAdd := q10_add hFinS27 (q10_of_q8 (q8_of_const hFix))
      -- `27 * 320 + 2420860 = 2429500`
      exact hAdd
    have hPre : 6 + drvDecodeSteps (.pair .bytes .bytes) ramWireMin +
        drvCallSteps (gdhWitnessProg cfg S b) idGdhWInit gdhWInitCost ≤ 920500 :=
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hDecIn 6) hCallInit)
        (Nat.le_of_ble_eq_true (rfl : Nat.ble (6 + 917705 + 2710) 920500 = true))
    rw [hMult]
    have hAll := q10_add (q10_add (q10_add (q10_of_q8 (q8_of_const hPre)) hIterSt) hMultStepB) hFinSt
    exact hAll
  -- 3. `D.bulkBound` in `Q10`
  have hBulkBound : D.bulkBound ≤ Q10 M_on SumL P nIO 1506 1414 0 9 18 41200 3392 2346 105761 14240 := by
    dsimp only [FunDriver1Spec.bulkBound]
    rw [hDadvA, hDoutMax, hDinitC, hDfinC]
    have hIterBk : Q_eff * drvLoopIterBaseBulk w n (n + shcrRespMaxBits) ≤ Q10 M_on SumL P nIO 0 0 0 1 0 0 0 0 0 0 := by
      have h1 := Nat.mul_le_mul_left Q_eff (drvLoopIterBaseBulk_keyInd_le (n := n) hw)
      rw [← hnEq] at h1
      have h2 : Q_eff * (2 * nIO) ≤ 1 * SumL * nIO := by
        have hQ := mul_qEff_le_sumL b (k := 2) (q := 1) (by decide)
        have := Nat.mul_le_mul_right nIO hQ
        have hL : Q_eff * (2 * nIO) = (2 * Q_eff) * nIO := by ac_rfl
        rw [hL]; exact this
      exact q10_of_q8 (q8_of_S_nIO (Nat.le_trans h1 h2))
    have hRoBk : M_off * roC.bulk ≤ Q10 M_on SumL P nIO 0 0 0 8 0 0 0 0 105413 7280 := by
      dsimp only [roC, gdhWRoCost]
      rw [Nat.mul_add, Nat.mul_add]
      have h1 : M_off * (M_on * 7280) ≤ 7280 * P := Nat.le_of_eq (by dsimp only [P]; ac_rfl)
      have h2 : M_off * (4 * (gdhHMax b + 1) * max (2 ^ 17) (n / 9)) ≤ 8 * SumL * nIO := by
        have hH := Nat.mul_le_mul (mOff_mul_hAdd1_le_2sumL b) hMaxB
        have h4 := Nat.mul_le_mul_left 4 hH
        have hL : M_off * (4 * (gdhHMax b + 1) * max (2 ^ 17) (n / 9)) =
            4 * (M_off * (gdhHMax b + 1) * max (2 ^ 17) (n / 9)) := by ac_rfl
        have hR : 4 * (2 * SumL * nIO) = 8 * SumL * nIO := by ac_rfl
        rw [hL, ← hR]; exact h4
      have h3 : M_off * 527065 ≤ 105413 * SumL := by
        rw [Nat.mul_comm]; exact mul_mOff_le_sumL b (Nat.le_of_ble_eq_true (rfl : Nat.ble 527065 (5 * 105413) = true))
      exact q10_add (q10_add (q10_of_P h1) (q10_of_q8 (q8_of_S_nIO h2))) (q10_of_q8 (q8_of_S h3))
    have hOnBk : M_on * onC.bulk ≤ Q10 M_on SumL P nIO 1506 1222 0 0 18 8432 1460 0 0 6960 := by
      dsimp only [onC, gdhWOnCost]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h1 : M_on * (1506 * (M_on * max (2 ^ 17) (n / 9))) ≤ 1506 * (M_on * M_on) * nIO := by
        have := Nat.mul_le_mul_left (1506 * (M_on * M_on)) hMaxB
        have hL : M_on * (1506 * (M_on * max (2 ^ 17) (n / 9))) = 1506 * (M_on * M_on) * max (2 ^ 17) (n / 9) := by ac_rfl
        rw [hL]; exact this
      have h2 : M_on * (1222 * max (2 ^ 17) (n / 9)) ≤ 1222 * M_on * nIO := by
        have := Nat.mul_le_mul_left (1222 * M_on) hMaxB
        have hL : M_on * (1222 * max (2 ^ 17) (n / 9)) = 1222 * M_on * max (2 ^ 17) (n / 9) := by ac_rfl
        rw [hL]; exact this
      have h3 : M_on * (18 * (M_off * max (2 ^ 17) (n / 9))) ≤ 18 * (P * nIO) := by
        have := Nat.mul_le_mul_left (18 * P) hMaxB
        have hL : M_on * (18 * (M_off * max (2 ^ 17) (n / 9))) = 18 * P * max (2 ^ 17) (n / 9) := by
          dsimp only [P]; ac_rfl
        have hR : 18 * P * nIO = 18 * (P * nIO) := Nat.mul_assoc ..
        rw [hL, ← hR]; exact this
      have h4 : M_on * (8432 * M_on) ≤ 8432 * (M_on * M_on) := Nat.le_of_eq (by ac_rfl)
      have h5 : M_on * (6960 * M_off) ≤ 6960 * P := Nat.le_of_eq (by dsimp only [P]; ac_rfl)
      have h6 : M_on * 1460 ≤ 1460 * M_on := Nat.le_of_eq (Nat.mul_comm _ _)
      exact q10_add (q10_add (q10_add (q10_add (q10_add (q10_of_q8 (q8_of_m2_nIO h1)) (q10_of_q8 (q8_of_m_nIO h2)))
        (q10_of_P_nIO h3)) (q10_of_q8 (q8_of_m2 h4))) (q10_of_P h5)) (q10_of_q8 (q8_of_m h6))
    have hFinBk : drvLoopFinBulk w gdhOutMaxBits (gdhWFinishCost b n (n + 2 ^ 18)) ≤
        Q10 M_on SumL P nIO 0 192 0 0 0 32768 1932 2346 348 0 := by
      unfold drvLoopFinBulk gdhWFinishCost; dsimp only
      have h2 : 192 * (M_on * max (2 ^ 17) (n / 9)) ≤ 192 * M_on * nIO := by
        have := Nat.mul_le_mul_left (192 * M_on) hMaxB
        have hL : 192 * (M_on * max (2 ^ 17) (n / 9)) = 192 * M_on * max (2 ^ 17) (n / 9) := by ac_rfl
        rw [hL]; exact this
      have h4 : 1740 * M_off ≤ 348 * SumL := mul_mOff_le_sumL b (by decide : 1740 ≤ 5 * 348)
      have hW : 1 + wordsFor w gdhOutMaxBits ≤ 2346 := Nat.add_le_add_left hWOut 1
      have hRe : 1 + (32768 * (M_on * M_on) + 192 * (M_on * max (2 ^ 17) (n / 9)) + 1932 * M_on + 1740 * M_off) +
          wordsFor w gdhOutMaxBits =
          32768 * (M_on * M_on) + 192 * (M_on * max (2 ^ 17) (n / 9)) + 1932 * M_on + 1740 * M_off +
            (1 + wordsFor w gdhOutMaxBits) := by ac_rfl
      rw [hRe]
      exact q10_of_q8 (q8_add (q8_add (q8_add (q8_add (q8_of_m2 (Nat.le_refl _)) (q8_of_m_nIO h2))
        (q8_of_m (Nat.le_refl _))) (q8_of_S h4)) (q8_of_const hW))
    dsimp only [gdhWInitCost]; rw [Nat.zero_add]
    exact q10_add (q10_add hIterBk (q10_add hRoBk hOnBk)) hFinBk
  -- 4. `D.maxAnsWords * D.qB` in `Q10`
  have hAnsQB : D.maxAnsWords * D.qB ≤ Q10 M_on SumL P nIO 21 20 0 1 8 21 20 0 1 8 := by
    dsimp only [FunDriver1Spec.qB]
    rw [hDmaxW, hDinitC, hDfinC]
    dsimp only [gdhWInitCost, qB, roC, onC, gdhWRoCost, gdhWOnCost, gdhWFinishCost]
    have hQBLe : 0 + (M_off * (4 * M_on + 4) + M_on * (4 * M_off + 21 * M_on + 16)) + (M_off + 4 * M_on) ≤
        Q4 M_on SumL 21 20 0 1 + 8 * P := by
      have hEq : 0 + (M_off * (4 * M_on + 4) + M_on * (4 * M_off + 21 * M_on + 16)) + (M_off + 4 * M_on) =
          21 * (M_on * M_on) + 20 * M_on + 5 * M_off + 8 * P := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have h4 : M_off * (4 * M_on) = 4 * P := by dsimp only [P]; ac_rfl
        have h4' : M_on * (4 * M_off) = 4 * P := by dsimp only [P]; ac_rfl
        have h21 : M_on * (21 * M_on) = 21 * (M_on * M_on) := by ac_rfl
        have h16 : M_on * 16 = 16 * M_on := Nat.mul_comm _ _
        have h4m : M_off * 4 = 4 * M_off := Nat.mul_comm _ _
        rw [h4, h4', h21, h16, h4m]
        have h8P : 4 * P + 4 * P = 8 * P := by rw [← Nat.add_mul]
        have h5O : 4 * M_off + M_off = 5 * M_off := by rw [Nat.mul_comm 4, Nat.mul_comm 5, ← Nat.mul_succ]
        have h20M : 16 * M_on + 4 * M_on = 20 * M_on := by rw [← Nat.add_mul]
        calc 0 + (4 * P + 4 * M_off + (4 * P + 21 * (M_on * M_on) + 16 * M_on)) + (M_off + 4 * M_on)
            = 21 * (M_on * M_on) + (16 * M_on + 4 * M_on) + (4 * M_off + M_off) + (4 * P + 4 * P) := by ac_rfl
          _ = 21 * (M_on * M_on) + 20 * M_on + 5 * M_off + 8 * P := by rw [h20M, h5O, h8P]
      rw [hEq, Q4_eq]; simp only [Nat.add_zero, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.add_le_add_left (five_mul_mOff_le_sumL b) _) _
    have hMul := Nat.mul_le_mul (shcrMaxAnsWords_le_nIO_add1 hn hNIO) hQBLe
    have hExp : (nIO + 1) * (Q4 M_on SumL 21 20 0 1 + 8 * P) =
        Q10 M_on SumL P nIO 21 20 0 1 8 21 20 0 1 8 := by
      unfold Q10; rw [Q8_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.one_mul, Nat.mul_comm nIO (Q4 ..)]
      have hP : nIO * (8 * P) = 8 * (P * nIO) := by ac_rfl
      rw [hP]; ac_rfl
    exact hExp ▸ hMul
  -- 5. Combine `D.budgetB` + boot + inWords + dispatchOverhead ≤ `pqxdhTimeH`
  have hBudgetB : D.budgetB ≤
      Q10 M_on SumL P nIO 137139 222606 0 2721 296 7260931681 8447579392 539387536 1837119386 146460928 := by
    dsimp only [FunDriver1Spec.budgetB]
    exact q10_add (q10_add (q10_scale (k := 161) hStepFuel) (q10_scale (k := 16) hBulkBound)) hAnsQB
  have hDisp : dispatchOverhead D_A * (Q_eff + 1) ≤ Q10 M_on SumL P nIO 0 0 0 0 0 0 0 650 650 0 :=
    q10_of_q8 (dispatchOverhead_mul_qEff_q8 hWin hDA (qEff_le_sumL b.q_total _ _))
  have hConstBoot : bootLen D.prog + (12 * wordsFor w ramWireMin + 39) ≤ 1212339 :=
    Nat.le_trans (Nat.add_le_add hBoot (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hWMin) 39))
      (Nat.le_of_ble_eq_true (rfl : Nat.ble (1200000 + (12 * 1025 + 39)) 1212339 = true))
  have hTimePre : bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + D.budgetB +
      dispatchOverhead D_A * (Q_eff + 1) ≤
      4 * (2 ^ 16 * min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)) +
        min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro) * nIO := by
    have hAll := q10_add (q10_add (q10_of_q8 (q8_of_const hConstBoot)) hBudgetB) hDisp
    exact Nat.le_trans hAll (q10_le_c_budget1 hC
      (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))
      (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))
      (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))
      (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl)))
  have hTime : bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + T_A + D.budgetB +
      dispatchOverhead D_A * (Q_eff + 1) ≤ pqxdhTimeH S b b.q_ro T_A nIO := by
    have hRe : bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + T_A + D.budgetB +
        dispatchOverhead D_A * (Q_eff + 1) =
        T_A + (bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + D.budgetB +
          dispatchOverhead D_A * (Q_eff + 1)) := by ac_rfl
    rw [hRe]
    have hT := hTimeGe; dsimp only at hT; rw [Nat.add_assoc] at hT
    exact Nat.le_trans (Nat.add_le_add_left hTimePre T_A) hT
  -- 6. `D.layout.frameBase + D.maxAddr` in `Q10` → `Fits w (2 ^ (w - 4) + frameBase + maxAddr)`
  have hCDQ4 : D.callDepth ≤ Q4 M_on SumL 0 0 24 2 := by
    rw [hDcd]; unfold gdhCallDepth
    have h1 : gdhHMax b + 14 ≤ (gdhHMax b + 1) + 14 := Nat.add_le_add_right (Nat.le_succ _) 14
    have h2 : gdhHMax b + 1 ≤ 2 * (SumL + 5) := Nat.le_trans (gdhHMax_add1_le_2L b)
      (Nat.mul_le_mul_left 2 (L_le_sumL_add_5 M_off M_on))
    have h3 : 2 * (SumL + 5) + 14 = 24 + 2 * SumL := by
      calc 2 * (SumL + 5) + 14 = (2 * 5 + 14) + 2 * SumL := by rw [Nat.mul_add]; ac_rfl
        _ = 24 + 2 * SumL := rfl
    rw [Q4_eq]; simp only [Nat.zero_mul, Nat.zero_add]
    exact h3 ▸ Nat.le_trans h1 (Nat.add_le_add_right h2 14)
  have hFrameQ10 : D.layout.frameBase ≤ Q10 M_on SumL P nIO 0 0 0 0 0 0 0 392189 6 0 :=
    q10_of_q8 (driver1_frameBase_q8 D (Nat.le_of_eq hProgSize) hInstrs hCDQ4)
  have hLoQ10 : D.lo ≤ Q10 M_on SumL P nIO 0 0 0 0 0 0 0 1000 64 0 := by
    dsimp only [FunDriver1Spec.lo, drv1MinLo]
    rw [hDp, hDinS, hDadvQS, hDadvAS, hDoutS, hDcd]
    have hMax : max (Computational.Proofs.WordRAMVM.FunVM.Compile.progMaxOwnRegs (gdhWitnessProg cfg S b) +
        gdhCallDepth b * (Computational.Proofs.WordRAMVM.FunVM.Compile.progMaxLocals (gdhWitnessProg cfg S b) + 8))
        (drv1CodecRegs gdhInSchema (keyIndQuerySchema S) keyIndRespSchema gdhOutSchema) ≤ 900 + 64 * SumL := by
      refine Nat.max_le.mpr ⟨?_, Nat.le_trans (gdh_drv1CodecRegs_le S) (Nat.le_trans (by decide : 100 ≤ 900) (Nat.le_add_right _ _))⟩
      rw [gdhWitnessProg_progMaxLocals]
      have hOwn := gdhWitnessProg_progMaxOwnRegs cfg S b
      have hCD' : gdhCallDepth b ≤ 24 + 2 * SumL := by
        have := hCDQ4; rw [hDcd, Q4_eq] at this; simpa using this
      have hMul := Nat.mul_le_mul_right 32 hCD'
      rw [Nat.add_mul 24 (2 * SumL) 32] at hMul
      have hTot := Nat.add_le_add hOwn hMul
      have hEq : 80 + (24 * 32 + 2 * SumL * 32) = 848 + 64 * SumL := by
        calc 80 + (24 * 32 + 2 * SumL * 32) = (80 + 24 * 32) + (2 * 32) * SumL := by ac_rfl
          _ = 848 + 64 * SumL := rfl
      rw [hEq] at hTot
      exact Nat.le_trans hTot (Nat.add_le_add_right (by decide : 848 ≤ 900) _)
    have hSum := Nat.add_le_add_left hMax (drvFP + drvScratch)
    have hEq : drvFP + drvScratch + (900 + 64 * SumL) ≤ 1000 + 64 * SumL := by
      dsimp only [drvFP, drvScratch]
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right (by decide : 4 + 18 + 900 ≤ 1000) _
    exact q10_of_q8 (Nat.le_trans (Nat.le_trans hSum hEq)
      (q8_add (q8_of_const (Nat.le_refl 1000)) (q8_of_S (Nat.le_refl (64 * SumL)))))
  have hMaxAddrQ10 : D.maxAddr ≤
      Q10 M_on SumL P nIO 16192 15490 0 1 0 57928 17344 70500 846095 112008 := by
    dsimp only [FunDriver1Spec.maxAddr]
    rw [hDinS, hDadvQS, hDadvA, hDoutMax, hDinitC, hDfinC]
    dsimp only [gdhInSchema]
    have hB := bytes_io_codec_bounds
    have hDecInHp : decHeapBound (.pair .bytes .bytes) ramWireMin ≤ 65556 := by
      unfold decHeapBound; rw [hB.2.2.2.2.2.2.2.2.2.1]
      exact Nat.le_trans (Nat.add_le_add_right hB.2.2.2.2.2.2.2.2.1 _)
        (Nat.le_of_ble_eq_true (rfl : Nat.ble (20 + 1 * ramWireMin) 65556 = true))
    have hIterHp : Q_eff * drvLoopIterBaseHeap w n (n + shcrRespMaxBits) (keyIndQuerySchema S) ≤
        Q10 M_on SumL P nIO 0 0 0 1 0 0 0 0 0 0 := by
      have h1 := Nat.mul_le_mul_left Q_eff (drvLoopIterBaseHeap_keyInd_le (n := n) S hw)
      rw [← hnEq] at h1
      have h2 : Q_eff * (2 * nIO) ≤ 1 * SumL * nIO := by
        have hQ := mul_qEff_le_sumL b (k := 2) (q := 1) (by decide)
        have := Nat.mul_le_mul_right nIO hQ
        have hL : Q_eff * (2 * nIO) = (2 * Q_eff) * nIO := by ac_rfl
        rw [hL]; exact this
      exact q10_of_q8 (q8_of_S_nIO (Nat.le_trans h1 h2))
    have hRoHp : M_off * roC.heap ≤ Q10 M_on SumL P nIO 0 0 0 0 0 0 0 0 843231 56004 := by
      dsimp only [roC, gdhWRoCost]
      rw [Nat.mul_add, Nat.mul_add]
      have h1 : M_off * (M_on * 56004) ≤ 56004 * P := Nat.le_of_eq (by dsimp only [P]; ac_rfl)
      have h2 : M_off * (140 * (gdhHMax b + 1)) ≤ 280 * SumL := by
        have hEq : M_off * (140 * (gdhHMax b + 1)) = 140 * (M_off * (gdhHMax b + 1)) := by ac_rfl
        have hMulEq : 140 * (2 * SumL) = 280 * SumL := by rw [← Nat.mul_assoc]
        rw [hEq]; exact hMulEq ▸ Nat.mul_le_mul_left 140 (mOff_mul_hAdd1_le_2sumL b)
      have h3 : M_off * 4214755 ≤ 842951 * SumL := by
        rw [Nat.mul_comm]; exact mul_mOff_le_sumL b (Nat.le_of_ble_eq_true (rfl : Nat.ble 4214755 (5 * 842951) = true))
      exact q10_add (q10_add (q10_of_P h1) (q10_of_q8 (q8_of_S h2))) (q10_of_q8 (q8_of_S h3))
    have hOnHp : M_on * onC.heap ≤ Q10 M_on SumL P nIO 16192 13378 0 0 0 57906 3100 0 0 56004 := by
      dsimp only [onC, gdhWOnCost]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h1 : M_on * (16192 * (M_on * max (2 ^ 17) (n / 9))) ≤ 16192 * (M_on * M_on) * nIO := by
        have := Nat.mul_le_mul_left (16192 * (M_on * M_on)) hMaxB
        have hL : M_on * (16192 * (M_on * max (2 ^ 17) (n / 9))) = 16192 * (M_on * M_on) * max (2 ^ 17) (n / 9) := by ac_rfl
        rw [hL]; exact this
      have h2 : M_on * (13378 * max (2 ^ 17) (n / 9)) ≤ 13378 * M_on * nIO := by
        have := Nat.mul_le_mul_left (13378 * M_on) hMaxB
        have hL : M_on * (13378 * max (2 ^ 17) (n / 9)) = 13378 * M_on * max (2 ^ 17) (n / 9) := by ac_rfl
        rw [hL]; exact this
      have h3 : M_on * (57906 * M_on) ≤ 57906 * (M_on * M_on) := Nat.le_of_eq (by ac_rfl)
      have h4 : M_on * (56004 * M_off) ≤ 56004 * P := Nat.le_of_eq (by dsimp only [P]; ac_rfl)
      have h5 : M_on * 3100 ≤ 3100 * M_on := Nat.le_of_eq (Nat.mul_comm _ _)
      exact q10_add (q10_add (q10_add (q10_add (q10_of_q8 (q8_of_m2_nIO h1)) (q10_of_q8 (q8_of_m_nIO h2)))
        (q10_of_q8 (q8_of_m2 h3))) (q10_of_P h4)) (q10_of_q8 (q8_of_m h5))
    have hFinHp : drvLoopFinHeap w gdhOutMaxBits (gdhWFinishCost b n (n + 2 ^ 18)) ≤
        Q10 M_on SumL P nIO 0 2112 0 0 0 22 14244 2500 2800 0 := by
      unfold drvLoopFinHeap gdhWFinishCost decHeapBound; dsimp only
      have h2 : 2112 * (M_on * max (2 ^ 17) (n / 9)) ≤ 2112 * M_on * nIO := by
        have := Nat.mul_le_mul_left (2112 * M_on) hMaxB
        have hL : 2112 * (M_on * max (2 ^ 17) (n / 9)) = 2112 * M_on * max (2 ^ 17) (n / 9) := by ac_rfl
        rw [hL]; exact this
      have h4 : 13980 * M_off ≤ 2800 * SumL := mul_mOff_le_sumL b (by decide : 13980 ≤ 5 * 2800)
      have hFix : 1 + (decHeapBase .bool + decHeapPerBit .bool * 1) + 140 + wordsFor w gdhOutMaxBits ≤ 2500 := by
        rw [hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0) 1) 140) hWOut)
          (Nat.le_of_ble_eq_true (rfl : Nat.ble (1 + (10 + 0) + 140 + 2345) 2500 = true))
      have hRe : 1 + (decHeapBase .bool + decHeapPerBit .bool * 1) +
          (22 * (M_on * M_on) + 2112 * (M_on * max (2 ^ 17) (n / 9)) + 14244 * M_on + 13980 * M_off + 140) +
          wordsFor w gdhOutMaxBits =
          22 * (M_on * M_on) + 2112 * (M_on * max (2 ^ 17) (n / 9)) + 14244 * M_on + 13980 * M_off +
            (1 + (decHeapBase .bool + decHeapPerBit .bool * 1) + 140 + wordsFor w gdhOutMaxBits) := by ac_rfl
      rw [hRe]
      exact q10_of_q8 (q8_add (q8_add (q8_add (q8_add (q8_of_m2 (Nat.le_refl _)) (q8_of_m_nIO h2))
        (q8_of_m (Nat.le_refl _))) (q8_of_S h4)) (q8_of_const hFix))
    have hPreHp : 1 + wordsFor w ramWireMin + decHeapBound (.pair .bytes .bytes) ramWireMin + gdhWInitCost.heap ≤ 67000 := by
      dsimp only [gdhWInitCost]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hWMin 1) hDecInHp) 160)
        (Nat.le_of_ble_eq_true (rfl : Nat.ble (1 + 1025 + 65556 + 160) 67000 = true))
    have hRe : D.lo + 1 + wordsFor w ramWireMin + decHeapBound (.pair .bytes .bytes) ramWireMin + gdhWInitCost.heap +
        Q_eff * drvLoopIterBaseHeap w n (n + shcrRespMaxBits) (keyIndQuerySchema S) + heapB +
        drvLoopFinHeap w gdhOutMaxBits (gdhWFinishCost b n (n + 2 ^ 18)) =
        D.lo + (1 + wordsFor w ramWireMin + decHeapBound (.pair .bytes .bytes) ramWireMin + gdhWInitCost.heap) +
          Q_eff * drvLoopIterBaseHeap w n (n + shcrRespMaxBits) (keyIndQuerySchema S) +
          (M_off * roC.heap + M_on * onC.heap) +
          drvLoopFinHeap w gdhOutMaxBits (gdhWFinishCost b n (n + 2 ^ 18)) := by
      dsimp only [heapB]; ac_rfl
    rw [hRe]
    exact q10_add (q10_add (q10_add (q10_add hLoQ10 (q10_of_q8 (q8_of_const hPreHp))) hIterHp)
      (q10_add hRoHp hOnHp)) hFinHp
  have hAddrLe : D.layout.frameBase + D.maxAddr ≤ pqxdhAddrBudget S b T_A nIO :=
    Nat.le_trans (le_pqxdhTimeH_of_c_budget1 (Nat.le_trans (q10_add hFrameQ10 hMaxAddrQ10)
      (q10_le_c_budget1 hC
        (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))
        (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))
        (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))
        (Nat.le_of_ble_eq_true (rfl)) (Nat.le_of_ble_eq_true (rfl))))) hTimeLe
  have hFitAddr : Fits w (2 ^ (w - 4) + D.layout.frameBase + D.maxAddr) := by
    have hAddrLt : pqxdhAddrBudget S b T_A nIO < 2 ^ (w - 6) :=
      Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
          (Nat.le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1)))
        (pqxdhAddrBudget_lt_pow_w_sub_6 hWin hOK)
    have hLt2 : 2 ^ (w - 4) + (D.layout.frameBase + D.maxAddr) < 2 ^ (w - 4) + 2 ^ (w - 6) :=
      Nat.add_lt_add_left (Nat.lt_of_le_of_lt hAddrLe hAddrLt) _
    have hPow : 2 ^ (w - 4) + 2 ^ (w - 6) ≤ 2 ^ w := by
      have hSub6 := pow_sub_six_mul hw
      have hSub4 := pow_sub_four_mul hw
      have h64 : 2 ^ (w - 6) ≤ 2 ^ (w - 4) := hSub6 ▸ Nat.le_mul_of_pos_right _ (by decide : 0 < 4)
      have h2 : 2 ^ (w - 4) + 2 ^ (w - 4) ≤ 2 ^ (w - 4) * 16 := by
        rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by decide : 2 ≤ 16)
      exact Nat.le_trans (Nat.add_le_add_left h64 _) (hSub4 ▸ h2)
    rw [Nat.add_assoc]
    exact Nat.lt_of_lt_of_le hLt2 hPow
  -- 7. Descriptor bound (`≤ 2 ^ 27`)
  have hDesc : ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size +
      2 ^ 20 + (BitCodec.encode ([] : Bytes)).length ≤ pqxdhDescH (2 ^ 27) D_A := by
    unfold pqxdhDescH
    have hEncNil : (BitCodec.encode ([] : Bytes)).length = 1 := rfl
    rw [hProgSize, hEncNil]
    have hRed : 1312 * totalInstrs D.prog + 1000 * 95 + 2 ^ 20 + 1 ≤ 2 ^ 27 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left 1312 hInstrs) _) _) _)
        (Nat.le_of_ble_eq_true (rfl : Nat.ble (1312 * 98000 + 1000 * 95 + 2 ^ 20 + 1) (2 ^ 27) = true))
    have hRe : ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * 95 + 2 ^ 20 + 1 =
        ramLinkFactor * D_A + (1312 * totalInstrs D.prog + 1000 * 95 + 2 ^ 20 + 1) := by ac_rfl
    rw [hRe]
    exact Nat.le_trans (Nat.add_le_add_left hRed _) (Nat.le_add_right _ _)
  exact ⟨hFitAddr, Nat.lt_of_le_of_lt hBoot (Nat.le_of_ble_eq_true (rfl : Nat.ble 1200001 (2 ^ 32) = true)),
    hTime, hDesc⟩

-- ============================================================================
-- Section 3: Transducer Equivalence (`gdhW*` ↔ `runGdhFunVM` on `A_guarded`)
-- ============================================================================

private theorem isRoQuery_iff_isKeyIndRoQuery {S : Setup} (gq : KeyIndQuery S) :
    isRoQuery gq = true ↔ isKeyIndRoQuery (.inr gq) := by
  cases gq <;> simp [isRoQuery, isKeyIndRoQuery]

private theorem isRoQuery_false_iff_isKeyIndOnlineQuery {S : Setup} (gq : KeyIndQuery S) :
    isRoQuery gq = false ↔ isKeyIndOnlineQuery (.inr gq) := by
  cases gq <;> simp [isRoQuery, isKeyIndOnlineQuery]

private theorem transducer1Impl_gdhWHandle_eq_guarded {S : Setup} (cfg : GdhCfg) (b : QueryBudget) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (vs : GdhVMState S) (mOn mOff : Nat),
      oa.IsQueryBoundP isKeyIndOnlineQuery (min b.q_on b.q_total - mOn) →
      oa.IsQueryBoundP isKeyIndRoQuery (min b.q_ro b.q_total - mOff) →
      (fun p => (p.1, p.2.1)) <$>
        (simulateQ (transducer1Impl (gdhWHandle cfg S b)) oa).run (vs, (mOn, mOff)) =
      (simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
        (simulateQ (guardRespImpl S) oa)).run vs
  | .pure a, vs, mOn, mOff, _, _ => by
    change (fun p => (p.1, p.2.1)) <$> pure (a, (vs, (mOn, mOff))) = pure (a, vs)
    simp only [map_pure]
  | .queryBind (.inl u) k, vs, mOn, mOff, hOn, hOff => by
    rw [isQueryBoundP_queryBind_iff] at hOn hOff
    have hOn' : ∀ v, (k v).IsQueryBoundP isKeyIndOnlineQuery (min b.q_on b.q_total - mOn) := fun v => by
      have := hOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at this; exact this
    have hOff' : ∀ v, (k v).IsQueryBoundP isKeyIndRoQuery (min b.q_ro b.q_total - mOff) := fun v => by
      have := hOff.2 v; simp only [isKeyIndRoQuery, ↓reduceIte] at this; exact this
    rw [simulateQ_guardRespImpl_inl]
    change (fun p => (p.1, p.2.1)) <$>
      (OracleComp.queryBind (.inl u) fun v =>
        (simulateQ (transducer1Impl (gdhWHandle cfg S b)) (k v)).run (vs, (mOn, mOff))) =
      OracleComp.queryBind (.inl u) fun v =>
        (simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
          (simulateQ (guardRespImpl S) (k v))).run vs
    change OracleComp.queryBind (.inl u) (fun v => (fun p => (p.1, p.2.1)) <$>
      (simulateQ (transducer1Impl (gdhWHandle cfg S b)) (k v)).run (vs, (mOn, mOff))) = _
    congr 1; funext v
    exact transducer1Impl_gdhWHandle_eq_guarded cfg b (k v) vs mOn mOff (hOn' v) (hOff' v)
  | .queryBind (.inr gq) k, vs, mOn, mOff, hOn, hOff => by
    rw [isQueryBoundP_queryBind_iff] at hOn hOff
    rw [simulateQ_guardRespImpl_inr]
    change (fun p => (p.1, p.2.1)) <$>
      (gdhWHandle cfg S b (vs, (mOn, mOff)) gq >>= fun r =>
        (simulateQ (transducer1Impl (gdhWHandle cfg S b)) (k r.1)).run r.2) =
      (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq >>= fun r =>
        (simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
          (simulateQ (guardRespImpl S) (k (guardResp r.1)))).run r.2)
    cases hRo : isRoQuery gq
    · -- Online query
      have hIsOn : isKeyIndOnlineQuery (.inr gq) := (isRoQuery_false_iff_isKeyIndOnlineQuery gq).mp hRo
      have hNotOff : ¬ isKeyIndRoQuery (.inr gq) := by
        intro h; have := (isRoQuery_iff_isKeyIndRoQuery gq).mpr h; rw [hRo] at this; cases this
      have hPos : 0 < min b.q_on b.q_total - mOn := Or.elim hOn.1 (fun h => False.elim (h hIsOn)) id
      have hLt : mOn < min b.q_on b.q_total := Nat.lt_of_sub_pos hPos
      unfold gdhWHandle
      simp only [hRo, Bool.false_eq_true, ↓reduceIte, hLt, bind_assoc, pure_bind, map_bind]
      congr 1; funext r
      have hOnNext : (k (guardResp r.1)).IsQueryBoundP isKeyIndOnlineQuery (min b.q_on b.q_total - (mOn + 1)) := by
        have := hOn.2 (guardResp r.1)
        simp only [hIsOn, ↓reduceIte] at this
        rwa [Nat.sub_sub] at this
      have hOffNext : (k (guardResp r.1)).IsQueryBoundP isKeyIndRoQuery (min b.q_ro b.q_total - mOff) := by
        have := hOff.2 (guardResp r.1)
        simp only [hNotOff, ↓reduceIte] at this
        exact this
      exact transducer1Impl_gdhWHandle_eq_guarded cfg b (k (guardResp r.1)) r.2 (mOn + 1) mOff hOnNext hOffNext
    · -- RO query
      have hIsOff : isKeyIndRoQuery (.inr gq) := (isRoQuery_iff_isKeyIndRoQuery gq).mp hRo
      have hNotOn : ¬ isKeyIndOnlineQuery (.inr gq) := by
        intro h; have := (isRoQuery_false_iff_isKeyIndOnlineQuery gq).mpr h; rw [hRo] at this; cases this
      have hPos : 0 < min b.q_ro b.q_total - mOff := Or.elim hOff.1 (fun h => False.elim (h hIsOff)) id
      have hLt : mOff < min b.q_ro b.q_total := Nat.lt_of_sub_pos hPos
      unfold gdhWHandle
      simp only [hRo, ↓reduceIte, hLt, bind_assoc, pure_bind, map_bind]
      congr 1; funext r
      have hOnNext : (k (guardResp r.1)).IsQueryBoundP isKeyIndOnlineQuery (min b.q_on b.q_total - mOn) := by
        have := hOn.2 (guardResp r.1)
        simp only [hNotOn, ↓reduceIte] at this
        exact this
      have hOffNext : (k (guardResp r.1)).IsQueryBoundP isKeyIndRoQuery (min b.q_ro b.q_total - (mOff + 1)) := by
        have := hOff.2 (guardResp r.1)
        simp only [hIsOff, ↓reduceIte] at this
        rwa [Nat.sub_sub] at this
      exact transducer1Impl_gdhWHandle_eq_guarded cfg b (k (guardResp r.1)) r.2 mOn (mOff + 1) hOnNext hOffNext

private theorem runTransducer1_gdhW_eq_runGdhFunVM_guarded {S : Setup} (cfg : GdhCfg) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (x : Bytes × Bytes) :
    runTransducer1 (gdhWInit cfg S b) (gdhWHandle cfg S b) (gdhWFinish cfg) A.1.run x =
      runGdhFunVM cfg S b (A_guarded A).1.run x := by
  have hOnTot : A.1.run.IsQueryBoundP isKeyIndOnlineQuery b.q_total :=
    isQueryBoundP_mono_pred (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) _ _ A.2.2.2.2.1
  have hOffTot : A.1.run.IsQueryBoundP isKeyIndRoQuery b.q_total :=
    isQueryBoundP_mono_pred (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) _ _ A.2.2.2.2.1
  have hOn : A.1.run.IsQueryBoundP isKeyIndOnlineQuery (min b.q_on b.q_total - 0) :=
    isQueryBoundP_min A.2.2.2.2.2 hOnTot
  have hOff : A.1.run.IsQueryBoundP isKeyIndRoQuery (min b.q_ro b.q_total - 0) :=
    isQueryBoundP_min A.2.1 hOffTot
  unfold runTransducer1 runGdhFunVM gdhWInit gdhWFinish A_guarded
  simp only [bind_assoc, pure_bind]
  congr 1; funext vs0
  have hLoop := transducer1Impl_gdhWHandle_eq_guarded cfg b A.1.run vs0 0 0 hOn hOff
  calc ((simulateQ (transducer1Impl (gdhWHandle cfg S b)) A.1.run).run (vs0, (0, 0)) >>=
          fun p => gdhFinishSpec primSigDdhOp ddhOp cfg p.2.1)
      = ((fun p => (p.1, p.2.1)) <$>
          (simulateQ (transducer1Impl (gdhWHandle cfg S b)) A.1.run).run (vs0, (0, 0)) >>=
          fun p => gdhFinishSpec primSigDdhOp ddhOp cfg p.2) := by
          rw [map_eq_bind_pure_comp, bind_assoc]; simp [Function.comp]
    _ = ((simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
          (simulateQ (guardRespImpl S) A.1.run)).run vs0 >>=
          fun p => gdhFinishSpec primSigDdhOp ddhOp cfg p.2) := by
          rw [hLoop]

-- ============================================================================
-- Section 4: `A_guarded` Advantage Preservation on `GapDhWithSign`
-- ============================================================================

private theorem respFitsGuard_corr_le {a b : Bytes} (ha : a.length ≤ 32) (hb : b.length ≤ 32) :
    respFitsGuard (.corrResp a b) = true := by
  unfold respFitsGuard shcrRespByteCap
  exact decide_eq_true (Nat.le_trans (Nat.add_le_add ha hb) (by decide : 32 + 32 ≤ 4096))

private theorem respFitsGuard_spkSk_le {sk : Bytes} (h : sk.length ≤ 32) :
    respFitsGuard (.spkSkResp sk) = true := by
  unfold respFitsGuard shcrRespByteCap
  exact decide_eq_true (Nat.le_trans h (by decide : 32 ≤ 4096))

private theorem bind_congr_support_aux {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (m : OracleComp spec α) (k1 k2 : α → OracleComp spec β)
    (h : ∀ a ∈ support m, k1 a = k2 a) : (m >>= k1) = (m >>= k2) := by
  induction m with
  | pure a => exact h a (by simp)
  | queryBind q f ih =>
    change OracleComp.queryBind q (fun u => f u >>= k1) = OracleComp.queryBind q (fun u => f u >>= k2)
    congr 1; funext u
    exact ih u fun a ha => h a (PFunctor.FreeM.mem_support_liftBind.mpr ⟨u, ha⟩)

private def gdhSigImpl (P : Primitives) (u : Bytes) : QueryImpl sigOracleSpec ProbComp :=
  QueryImpl.mk fun (.sign m) => do let r ← sampleRandom64; return P.sigSign u m r

private def gdhDdhImpl (P : Primitives) : QueryImpl gapDhOracleSpec ProbComp :=
  QueryImpl.mk fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)

private def gdhBaseImpl (P : Primitives) (u : Bytes) :
    QueryImpl (PrimBaseSpec + sigAndDdhSpec) ProbComp :=
  primBaseImpl P + (gdhSigImpl P u + gdhDdhImpl P)

private def gdhWImpl (P : Primitives) (u : Bytes) :
    QueryImpl (unifSpec + SigDdhW) ProbComp :=
  QueryImpl.mk fun q => simulateQ (gdhBaseImpl P u) (MainSecurity.routeUnifAssoc primSpec sigAndDdhSpec q)

private theorem simulateQ_gdhBaseImpl_route {α : Type} (P : Primitives) (u : Bytes) :
    ∀ (mx : OracleComp (unifSpec + SigDdhW) α),
      simulateQ (gdhBaseImpl P u) (simulateQ (MainSecurity.routeUnifAssoc primSpec sigAndDdhSpec) mx) =
        simulateQ (gdhWImpl P u) mx
  | .pure _ => rfl
  | .queryBind q k => by
      change simulateQ (gdhBaseImpl P u)
          (MainSecurity.routeUnifAssoc primSpec sigAndDdhSpec q >>= fun r =>
            simulateQ (MainSecurity.routeUnifAssoc primSpec sigAndDdhSpec) (k r)) =
        gdhWImpl P u q >>= fun r => simulateQ (gdhWImpl P u) (k r)
      rw [simulateQ_bind]
      congr 1; funext r; exact simulateQ_gdhBaseImpl_route P u (k r)

private theorem mem_support_of_mem_support_simulateQ {ι : Type} {spec : OracleSpec ι} {α : Type}
    (impl : QueryImpl spec ProbComp) :
    ∀ {mx : OracleComp spec α} {a : α}, a ∈ support (simulateQ impl mx) → a ∈ support mx
  | .pure b, a, ha => by simpa using ha
  | .queryBind q k, a, ha => by
      change a ∈ support (impl q >>= fun r => simulateQ impl (k r)) at ha
      rw [mem_support_bind_iff] at ha
      rcases ha with ⟨r, _, hkr⟩
      exact PFunctor.FreeM.mem_support_liftBind.mpr ⟨r, mem_support_of_mem_support_simulateQ impl hkr⟩

private theorem simulateQ_gdhWImpl_primSigDdhOp (P : Primitives) (u : Bytes) (q : SignalPqxdh.PrimQuery) :
    simulateQ (gdhWImpl P u) (primSigDdhOp q) = primImpl P q := by
  rw [← simulateQ_gdhBaseImpl_route, simulateQ_routeUnifAssoc_primSigDdhOp]
  simp [SignalPqxdh.Security.primSigDdhQ, gdhBaseImpl, primBaseImpl]

private theorem mem_support_gdhWImpl_x25519Base {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (u sk pk : Bytes) (h : pk ∈ support (simulateQ (gdhWImpl P u) (primSigDdhOp (.x25519Base sk)))) :
    pk.length = 32 := by
  rw [simulateQ_gdhWImpl_primSigDdhOp] at h
  simp only [primImpl, mem_support_pure_iff] at h; subst h; exact hP.x25519Base_len sk

private theorem mem_support_gdhWImpl_sigSign {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (u sk msg r sig : Bytes) (h : sig ∈ support (simulateQ (gdhWImpl P u) (primSigDdhOp (.sigSign sk msg r)))) :
    sig.length = 64 := by
  rw [simulateQ_gdhWImpl_primSigDdhOp] at h
  simp only [primImpl, mem_support_pure_iff] at h; subst h; exact sigSign_length_eq_64 hP sk msg r

private theorem mem_support_gdhWImpl_kemEncaps {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (u pk r ss ct : Bytes)
    (h : some (ss, ct) ∈ support (simulateQ (gdhWImpl P u) (primSigDdhOp (.kemEncaps pk r)))) :
    ct.length = kyberCtLen := by
  rw [simulateQ_gdhWImpl_primSigDdhOp] at h
  simp only [primImpl, mem_support_pure_iff] at h
  exact (hP.kemEncaps_len pk r ss ct h.symm).2

private theorem simulateQ_gdhWImpl_kemKeyGen (P : Primitives) (u seed : Bytes) :
    simulateQ (gdhWImpl P u) (primSigDdhOp (.kemKeyGen seed)) = pure (P.kemKeyGen seed) :=
  simulateQ_gdhWImpl_primSigDdhOp P u (.kemKeyGen seed)

private theorem simulateQ_gdhWImpl_sigSignOp_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (u msg sig : Bytes) (hMem : sig ∈ support (simulateQ (gdhWImpl P u) (sigSignOp (.sign msg)))) :
    sig.length = 64 := by
  rw [← simulateQ_gdhBaseImpl_route, simulateQ_routeUnifAssoc_sigSignOp] at hMem
  change sig ∈ support (gdhSigImpl P u (.sign msg)) at hMem
  simp only [gdhSigImpl, QueryImpl.mk_apply, mem_support_bind_iff, mem_support_pure_iff] at hMem
  rcases hMem with ⟨r, _, rfl⟩
  exact sigSign_length_eq_64 hP u msg r

private theorem simulateQ_gdhWImpl_sampleBytes_len (P : Primitives) (u : Bytes) (k : Nat) {bs : Bytes}
    (hMem : bs ∈ support (simulateQ (gdhWImpl P u) (sampleBytes k))) : bs.length = k :=
  sampleBytes_length k (mem_support_of_mem_support_simulateQ _ hMem)

private theorem simulateQ_gdhWImpl_sampleDRKey96_sum (P : Primitives) (u : Bytes) {dk : DRKey}
    (hMem : dk ∈ support (simulateQ (gdhWImpl P u) sampleDRKey96VM)) : drKeyByteSum dk = 96 := by
  have h := mem_support_of_mem_support_simulateQ _ hMem
  simp only [sampleDRKey96VM, mem_support_bind_iff, mem_support_pure_iff] at h
  rcases h with ⟨rk, hrk, ck, hck, pk, hpk, rfl⟩
  simp only [drKeyByteSum, sampleBytes_length 32 hrk, sampleBytes_length 32 hck, sampleBytes_length 32 hpk]

private theorem simulateQ_gdhWImpl_sampleKemKeyGen_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (u : Bytes) {kp : Bytes × Bytes}
    (hMem : kp ∈ support (simulateQ (gdhWImpl P u) (sampleKemKeyGenSpec primSigDdhOp))) :
    kp.1.length = kyberPkLen := by
  simp only [sampleKemKeyGenSpec, simulateQ_bind, mem_support_bind_iff] at hMem
  rcases hMem with ⟨seed, _, hkp⟩
  rw [simulateQ_gdhWImpl_kemKeyGen, mem_support_pure_iff] at hkp
  subst hkp
  exact (hP.kemKeyGen_valid seed).1

private theorem fgFindMatchSpec_mem_support {ι : Type} {W : OracleSpec ι}
    (emitDdh : (q : SignalPqxdh.DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : SignalPqxdh.Security.FgGapDh.FgPoS)
    (pos4? : Option SignalPqxdh.Security.FgGapDh.FgPoS) (ss : Bytes) :
    ∀ (L : List SignalPqxdh.Security.FgGapDh.FgPatchEntry) {dk : DRKey},
      some dk ∈ support (fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss L) → ∃ e ∈ L, e.dk = dk
  | [], _, h => by simp [fgFindMatchSpec] at h
  | e :: rest, dk, h => by
      simp only [fgFindMatchSpec, mem_support_bind_iff] at h
      rcases h with ⟨b, _, hb⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        rcases fgFindMatchSpec_mem_support emitDdh pos1 pos2 pos3 pos4? ss rest hb with ⟨e', he', hdk⟩
        exact ⟨e', List.mem_cons_of_mem e he', hdk⟩
      · simp only [↓reduceIte, mem_support_pure_iff, Option.some.injEq] at hb
        exact ⟨e, List.mem_cons_self .., hb.symm⟩

private theorem findPartnerSpec_mem_support {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : SignalPqxdh.PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    {α : Type} (pfOf : α → PartnerFields) (target : PartnerFields) :
    ∀ (xs : List α) {x : α},
      some x ∈ support (findPartnerSpec emitPrim pfOf xs target) → x ∈ xs
  | [], _, h => by simp [findPartnerSpec] at h
  | hd :: tl, x, h => by
      simp only [findPartnerSpec, mem_support_bind_iff] at h
      rcases h with ⟨eq, _, heq⟩
      cases eq
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        exact List.mem_cons_of_mem hd (findPartnerSpec_mem_support emitPrim pfOf target tl heq)
      · simp only [↓reduceIte, mem_support_pure_iff, Option.some.injEq] at heq
        exact heq ▸ List.mem_cons_self ..

private def GdhVMSmall {S : Setup} (vs : GdhVMState S) : Prop :=
  vs.U.length = 32 ∧ vs.V.length = 32 ∧ vs.Up.length = 32 ∧
  (∀ p ∈ vs.stA.st1.sim.base.principals, p.2.ikAPk.length = 32 ∧ p.2.secIKA0.length ≤ 32) ∧
  (∀ s ∈ vs.stA.st1.sim.base.spkBundles, s.2.spkSk.length ≤ 32) ∧
  (∀ s ∈ vs.stA.st1.sim.base.sessions, drKeyByteSum s.drKeyReal = 96 ∧ drKeyByteSum s.drKeyRand = 96) ∧
  (∀ r ∈ vs.stA.st1.sim.base.respSessions, drKeyByteSum r.drKeyReal = 96 ∧ drKeyByteSum r.drKeyRand = 96) ∧
  (∀ p ∈ vs.roCache, drKeyByteSum p.2 = 96) ∧
  (∀ e ∈ vs.stA.st1.sim.fgL, drKeyByteSum e.dk = 96) ∧
  (∀ e ∈ vs.fgSessL, drKeyByteSum e.dk = 96)

private theorem gdhVMSmall_init {S : Setup} (cfg : GdhCfg) (b : QueryBudget) {U V : Bytes}
    (hU : U.length = 32) (hV : V.length = 32) (P : Primitives) (u : Bytes)
    {vs0 : GdhVMState S} (hMem : vs0 ∈ support (simulateQ (gdhWImpl P u) (gdhInitSpec cfg S b U V))) :
    GdhVMSmall vs0 := by
  have h := mem_support_of_mem_support_simulateQ _ hMem
  simp only [gdhInitSpec, mem_support_bind_iff, mem_support_pure_iff] at h
  rcases h with ⟨secb, _, rfl⟩
  refine ⟨?_, ?_, hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases cfg.swapUV <;> assumption
  · cases cfg.swapUV <;> assumption
  all_goals (intro _ h'; cases h')

private theorem gdhInitFinishSpec_small {S : Setup} (P : Primitives) (u : Bytes)
    {vs : GdhVMState S} (hSm : GdhVMSmall vs)
    {hasOpk : Bool} {sid : SignalPqxdh.SessionId S} {pe : SignalPqxdh.PrincipalEntry}
    {bundle : PreKeyBundleInput} {ekASk ekAPk ss kemCt : Bytes} {isHonest fresh : Bool}
    (hIkLen : pe.ikAPk.length = 32) (hEkLen : ekAPk.length = 32) (hCtLen : kemCt.length = kyberCtLen)
    {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (simulateQ (gdhWImpl P u)
      (gdhInitFinishSpec primSigDdhOp ddhOp vs hasOpk sid pe bundle ekASk ekAPk ss kemCt isHonest fresh))) :
    respFitsGuard res.1 = true ∧ GdhVMSmall res.2 := by
  rcases hSm with ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
  have hPushFg : ∀ (e : SignalPqxdh.Security.FgGapDh.FgPatchEntry),
      drKeyByteSum e.dk = 96 → GdhVMSmall (pushInitFgEntry vs e) := by
    intro e he
    refine ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact he
      · exact hFgL x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact he
      · exact hFgSL x hx'
  let hdr0 : HandshakeHdr :=
    { ikAPk := pe.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  have hHdr : hdrByteSum hdr0 = 1632 := by
    simp only [hdr0, hdrByteSum, hIkLen, hEkLen, hCtLen, kyberCtLen]
  have hClose : ∀ (vs1 : GdhVMState S) (dk drKeyRand : DRKey),
      GdhVMSmall vs1 → drKeyByteSum dk = 96 → drKeyByteSum drKeyRand = 96 →
      res ∈ support (simulateQ (gdhWImpl P u)
        (if isHonest = true then
          pure (.hdrResp hdr0,
            pushInitSessState vs1 hasOpk
              { sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                spkHonest := false, opkHonest := false, pqspkHonest := false, ekASk := ekASk,
                fresh := fresh, drKeyReal := dk, drKeyRand := drKeyRand,
                hdr := hdr0, tested := false, revealed := false })
         else
          pure (.initUnfreshResp dk hdr0,
            pushInitSessState vs1 hasOpk
              { sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                spkHonest := false, opkHonest := false, pqspkHonest := false, ekASk := ekASk,
                fresh := fresh, drKeyReal := dk, drKeyRand := drKeyRand,
                hdr := hdr0, tested := false, revealed := false }))) →
      respFitsGuard res.1 = true ∧ GdhVMSmall res.2 := by
    intro vs1 dk drKeyRand ⟨hU1, hV1, hUp1, hPrins1, hSpks1, hSess1, hResp1, hRoC1, hFgL1, hFgSL1⟩ hDk hDkR hEnd
    have hSm2 : GdhVMSmall (pushInitSessState vs1 hasOpk
        { sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
          peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
          spkHonest := false, opkHonest := false, pqspkHonest := false, ekASk := ekASk,
          fresh := fresh, drKeyReal := dk, drKeyRand := drKeyRand,
          hdr := hdr0, tested := false, revealed := false }) := by
      refine ⟨hU1, hV1, hUp1, hPrins1, hSpks1, ?_, hResp1, hRoC1, hFgL1, hFgSL1⟩
      intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨hDk, hDkR⟩
      · exact hSess1 s hs'
    cases isHonest
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hEnd
      subst hEnd; exact ⟨respFitsGuard_initUnfresh hDk hHdr, hSm2⟩
    · simp only [↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hEnd
      subst hEnd; exact ⟨respFitsGuard_hdr hHdr, hSm2⟩
  unfold gdhInitFinishSpec at hMem
  simp only [simulateQ_bind, mem_support_bind_iff] at hMem
  rcases hMem with ⟨_, _, pos1, _, pos2, _, pos3, _, hMem⟩
  split at hMem
  all_goals
    simp only [simulateQ_bind, pure_bind, mem_support_bind_iff] at hMem
    first
      | (rcases hMem with ⟨_, _, hit?, hHit, hMem⟩)
      | (rcases hMem with ⟨hit?, hHit, hMem⟩)
    cases hit? with
    | some dk =>
      simp only [simulateQ_bind, mem_support_bind_iff] at hMem
      rcases hMem with ⟨p?, hP, hMem⟩
      have hDk : drKeyByteSum dk = 96 := by
        rcases fgFindMatchSpec_mem_support _ _ _ _ _ _ _
          (mem_support_of_mem_support_simulateQ _ hHit) with ⟨e, he, hdk⟩
        exact hdk ▸ hFgL e he
      cases p? with
      | some r =>
        exact hClose vs dk r.drKeyRand ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩ hDk
          (hResp r (findPartnerSpec_mem_support _ _ _ _ (mem_support_of_mem_support_simulateQ _ hP))).2 hMem
      | none =>
        simp only [simulateQ_bind, mem_support_bind_iff] at hMem
        rcases hMem with ⟨dkR, hDkR, hMem⟩
        exact hClose vs dk dkR ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩ hDk
          (simulateQ_gdhWImpl_sampleDRKey96_sum P u hDkR) hMem
    | none =>
      simp only [simulateQ_bind, mem_support_bind_iff] at hMem
      rcases hMem with ⟨dk, hDk0, p?, hP, hMem⟩
      have hDk : drKeyByteSum dk = 96 := simulateQ_gdhWImpl_sampleDRKey96_sum P u hDk0
      cases p? with
      | some r =>
        exact hClose _ dk r.drKeyRand (hPushFg _ hDk) hDk
          (hResp r (findPartnerSpec_mem_support _ _ _ _ (mem_support_of_mem_support_simulateQ _ hP))).2 hMem
      | none =>
        simp only [simulateQ_bind, mem_support_bind_iff] at hMem
        rcases hMem with ⟨dkR, hDkR, hMem⟩
        exact hClose _ dk dkR (hPushFg _ hDk) hDk
          (simulateQ_gdhWImpl_sampleDRKey96_sum P u hDkR) hMem

private theorem gdhAcceptFinishSpec_small {S : Setup} (P : Primitives) (u : Bytes)
    {vs : GdhVMState S} (hSm : GdhVMSmall vs)
    {opkMode isOpk senderHonest : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat}
    {sid : SignalPqxdh.SessionId S} {kEntry : SignalPqxdh.PrincipalEntry}
    {bEntry : SignalPqxdh.SpkBundleEntry} {oEntry? : Option SignalPqxdh.OpkEntry}
    {hdr : HandshakeHdr} {ss dh4Check : Bytes}
    {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (simulateQ (gdhWImpl P u)
      (gdhAcceptFinishSpec primSigDdhOp ddhOp opkMode vs isOpk k j thirdVal sid
        kEntry bEntry oEntry? hdr ss dh4Check senderHonest))) :
    respFitsGuard res.1 = true ∧ GdhVMSmall res.2 := by
  rcases hSm with ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
  have hPushOpt : ∀ (e? : Option SignalPqxdh.Security.FgGapDh.FgPatchEntry),
      (∀ e, e? = some e → drKeyByteSum e.dk = 96) → GdhVMSmall (applyOptFgEntry vs e?) := by
    intro e? he?
    cases e? with
    | none => exact ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    | some e =>
      have he := he? e rfl
      refine ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact he
        · exact hFgL x hx'
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact he
        · exact hFgSL x hx'
  have hClose : ∀ (e? : Option SignalPqxdh.Security.FgGapDh.FgPatchEntry) (dk : DRKey)
      (rEntry : SignalPqxdh.KeyIndRespEntry S),
      GdhVMSmall (applyOptFgEntry vs e?) → drKeyByteSum dk = 96 →
      drKeyByteSum rEntry.drKeyReal = 96 → drKeyByteSum rEntry.drKeyRand = 96 →
      res = (if senderHonest = true then KeyIndResponse.acceptFreshResp else KeyIndResponse.drKeyResp dk,
        pushAcceptRespState (applyOptFgEntry vs e?) isOpk k j thirdVal hdr rEntry) →
      respFitsGuard res.1 = true ∧ GdhVMSmall res.2 := by
    intro e? dk rEntry ⟨hU1, hV1, hUp1, hPrins1, hSpks1, hSess1, hResp1, hRoC1, hFgL1, hFgSL1⟩ hDk hReal hRand hr
    subst hr
    refine ⟨?_, hU1, hV1, hUp1, hPrins1, hSpks1, hSess1, ?_, hRoC1, hFgL1, hFgSL1⟩
    · cases senderHonest
      · exact respFitsGuard_drKey hDk
      · rfl
    · intro r hr; rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨hReal, hRand⟩
      · exact hResp1 r hr'
  unfold gdhAcceptFinishSpec at hMem
  simp only [simulateQ_bind, mem_support_bind_iff] at hMem
  rcases hMem with ⟨pos1, _, pos2, _, pos3, _, hMem⟩
  split at hMem
  focus
    split at hMem
  all_goals
    simp only [simulateQ_bind, pure_bind, mem_support_bind_iff] at hMem
    first
      | (rcases hMem with ⟨_, _, hit?, hHit, hMem⟩)
      | (rcases hMem with ⟨hit?, hHit, hMem⟩)
    cases hit? with
    | some dk =>
      simp only [simulateQ_bind, mem_support_bind_iff] at hMem
      rcases hMem with ⟨partner?, hPartner, hMem⟩
      have hDk : drKeyByteSum dk = 96 := by
        rcases fgFindMatchSpec_mem_support _ _ _ _ _ _ _
          (mem_support_of_mem_support_simulateQ _ hHit) with ⟨e, he, hdk⟩
        exact hdk ▸ hFgL e he
      cases partner? with
      | some s =>
        simp only [simulateQ_pure, mem_support_pure_iff] at hMem
        exact hClose none dk _ (hPushOpt none (by simp)) hDk hDk
          (hSess s (findPartnerSpec_mem_support _ _ _ _ (mem_support_of_mem_support_simulateQ _ hPartner))).2 hMem
      | none =>
        simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hMem
        rcases hMem with ⟨dkRand, hDkRand, hMem⟩
        exact hClose none dk _ (hPushOpt none (by simp)) hDk hDk
          (simulateQ_gdhWImpl_sampleDRKey96_sum P u hDkRand) hMem
    | none =>
      simp only [simulateQ_bind, mem_support_bind_iff] at hMem
      rcases hMem with ⟨dk, hDk0, partner?, hPartner, hMem⟩
      have hDk : drKeyByteSum dk = 96 := simulateQ_gdhWImpl_sampleDRKey96_sum P u hDk0
      cases partner? with
      | some s =>
        simp only [simulateQ_pure, mem_support_pure_iff] at hMem
        exact hClose _ dk _
          (hPushOpt (some ⟨pos1, pos2, pos3, _, ss, dk⟩) (fun _ h => by cases h; exact hDk)) hDk hDk
          (hSess s (findPartnerSpec_mem_support _ _ _ _ (mem_support_of_mem_support_simulateQ _ hPartner))).2 hMem
      | none =>
        simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hMem
        rcases hMem with ⟨dkRand, hDkRand, hMem⟩
        exact hClose _ dk _
          (hPushOpt (some ⟨pos1, pos2, pos3, _, ss, dk⟩) (fun _ h => by cases h; exact hDk)) hDk hDk
          (simulateQ_gdhWImpl_sampleDRKey96_sum P u hDkRand) hMem

private theorem gdhHandleSpec_small {S : Setup} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (u : Bytes) (cfg : GdhCfg) (b : QueryBudget) {vs : GdhVMState S} (hSm : GdhVMSmall vs)
    (gq : KeyIndQuery S) {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (simulateQ (gdhWImpl P u) (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))) :
    respFitsGuard res.1 = true ∧ GdhVMSmall res.2 := by
  rcases hSm with ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
  cases gq with
  | initPrin pid =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleInitPrinSpec at hMem
    cases hFind : vs.stA.st1.sim.base.principals.find? (fun e => e.1 == pid.val) with
    | some _ =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    | none =>
      simp only [hFind, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hMem
      rcases hMem with ⟨sk0, hsk0, pk0, hpk0, rfl⟩
      have hSkLen : sk0.length = 32 := simulateQ_gdhWImpl_sampleBytes_len P u 32 hsk0
      have hPk0Len : pk0.length = 32 := mem_support_gdhWImpl_x25519Base hP u sk0 pk0 hpk0
      have hPkLen : (if (cfg.prinFlag && (vs.stA.st1.sim.base.principals.length == GdhProg.effIdx cfg.prinIdx b)) = true
          then vs.Up else pk0).length = 32 := by
        split <;> [exact hUp; exact hPk0Len]
      have hSecLe : (if (cfg.prinFlag && (vs.stA.st1.sim.base.principals.length == GdhProg.effIdx cfg.prinIdx b)) = true
          then ([] : Bytes) else sk0).length ≤ 32 := by
        split <;> [exact Nat.zero_le 32; exact Nat.le_of_eq hSkLen]
      refine ⟨respFitsGuard_initPrin hPkLen hPkLen, hU, hV, hUp, ?_, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hPkLen, hSecLe⟩
      · exact hPrins p hp'
  | corruptIK pid =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleCorruptIKSpec at hMem
    cases hFind : vs.stA.st1.sim.base.principals.find? (fun e => e.1 == pid.val) with
    | none =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    | some pe =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      have hPe := hPrins pe (List.mem_of_find?_eq_some hFind)
      refine ⟨respFitsGuard_corr_le hPe.2 hPe.2, hU, hV, hUp, ?_, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      split <;> exact hPrins q hq
  | genSPK pid j =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleGenSPKSpec at hMem
    cases hSpkF : vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (pid.val, j.val)) with
    | some _ =>
      simp only [hSpkF, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    | none =>
      simp only [hSpkF] at hMem
      cases hPrinF : vs.stA.st1.sim.base.principals.find? (fun e => e.1 == pid.val) with
      | none =>
        simp only [hPrinF, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      | some pe =>
        simp only [hPrinF] at hMem
        by_cases hBud : (optNatMatches vs.stA.resolvedPrin? pid.val && (vs.stA.st1.sigBudget == 0)) = true
        · simp only [hBud, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
          exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
        · simp only [hBud, Bool.false_eq_true, ↓reduceIte] at hMem
          have hPe := hPrins pe (List.mem_of_find?_eq_some hPrinF)
          by_cases hT : optNatMatches vs.stA.resolvedPrin? pid.val = true
          · simp only [hT, ↓reduceIte, simulateQ_bind, simulateQ_pure,
              mem_support_bind_iff, mem_support_pure_iff] at hMem
            rcases hMem with ⟨spkSkRaw, hSkRaw, spkPkRaw, hPkRaw, spkSig, hSpkSig, kp, hKp, pqspkSig, hPqSig, rfl⟩
            have hSkLen := simulateQ_gdhWImpl_sampleBytes_len P u 32 hSkRaw
            have hPkRawLen := mem_support_gdhWImpl_x25519Base hP u spkSkRaw spkPkRaw hPkRaw
            have hSpkPkLen : (if (vs.stA.st1.sim.base.spkBundles.length == GdhProg.effIdx cfg.spkIdx b) = true
                then vs.V else spkPkRaw).length = 32 := by
              split <;> [exact hV; exact hPkRawLen]
            have hSpkSkLe : (if (vs.stA.st1.sim.base.spkBundles.length == GdhProg.effIdx cfg.spkIdx b) = true
                then ([] : Bytes) else spkSkRaw).length ≤ 32 := by
              split <;> [exact Nat.zero_le 32; exact Nat.le_of_eq hSkLen]
            refine ⟨respFitsGuard_bundle hPe.1 hSpkPkLen (simulateQ_gdhWImpl_sigSignOp_len hP u _ spkSig hSpkSig)
              (Or.inl rfl) (simulateQ_gdhWImpl_sampleKemKeyGen_len hP u hKp)
              (simulateQ_gdhWImpl_sigSignOp_len hP u _ pqspkSig hPqSig),
              hU, hV, hUp, hPrins, ?_, hSess, hResp, hRoC, hFgL, hFgSL⟩
            intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
            · exact hSpkSkLe
            · exact hSpks s hs'
          · simp only [hT, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_pure,
              mem_support_bind_iff, mem_support_pure_iff] at hMem
            rcases hMem with ⟨spkSkRaw, hSkRaw, spkPkRaw, hPkRaw, r1, _, spkSig, hSpkSig, kp, hKp, r2, _, pqspkSig, hPqSig, rfl⟩
            have hSkLen := simulateQ_gdhWImpl_sampleBytes_len P u 32 hSkRaw
            have hPkRawLen := mem_support_gdhWImpl_x25519Base hP u spkSkRaw spkPkRaw hPkRaw
            have hSpkPkLen : (if (vs.stA.st1.sim.base.spkBundles.length == GdhProg.effIdx cfg.spkIdx b) = true
                then vs.V else spkPkRaw).length = 32 := by
              split <;> [exact hV; exact hPkRawLen]
            have hSpkSkLe : (if (vs.stA.st1.sim.base.spkBundles.length == GdhProg.effIdx cfg.spkIdx b) = true
                then ([] : Bytes) else spkSkRaw).length ≤ 32 := by
              split <;> [exact Nat.zero_le 32; exact Nat.le_of_eq hSkLen]
            refine ⟨respFitsGuard_bundle hPe.1 hSpkPkLen (mem_support_gdhWImpl_sigSign hP u _ _ r1 spkSig hSpkSig)
              (Or.inl rfl) (simulateQ_gdhWImpl_sampleKemKeyGen_len hP u hKp)
              (mem_support_gdhWImpl_sigSign hP u _ _ r2 pqspkSig hPqSig),
              hU, hV, hUp, hPrins, ?_, hSess, hResp, hRoC, hFgL, hFgSL⟩
            intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
            · exact hSpkSkLe
            · exact hSpks s hs'
  | genOPK pid j o =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleGenOPKSpec at hMem
    cases hFind : vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (pid.val, j.val, o.val)) with
    | some _ =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    | none =>
      simp only [hFind, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hMem
      rcases hMem with ⟨sk, _, pk, hpk, rfl⟩
      have hPkLen : (if (cfg.opkMode && (vs.stA.st1.sim.base.opkEntries.length == GdhProg.effIdx cfg.opkIdx b)) = true
          then vs.V else pk).length = 32 := by
        split <;> [exact hV; exact mem_support_gdhWImpl_x25519Base hP u sk pk hpk]
      exact ⟨respFitsGuard_pk hPkLen, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
  | initiateOPK pid i bundle | initiateNoOPK pid i bundle =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleInitiateSpec at hMem; dsimp only at hMem
    split at hMem
    · split at hMem
      · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      · cases hPF : vs.stA.st1.sim.base.principals.find? (fun p => p.1 == pid.val) with
        | none =>
          simp only [hPF, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
          exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
        | some pe =>
          simp only [hPF, simulateQ_bind, mem_support_bind_iff] at hMem
          rcases hMem with ⟨koskOk, _, hMem⟩
          cases koskOk
          · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
            exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
          · simp only [↓reduceIte, simulateQ_bind, mem_support_bind_iff] at hMem
            rcases hMem with ⟨ekASk0, _, kemSeed, _, peer?, _, sigOk, _, hMem⟩
            cases sigOk
            · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
              exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
            · simp only [↓reduceIte, simulateQ_bind, mem_support_bind_iff] at hMem
              rcases hMem with ⟨enc?, hEnc, hMem⟩
              cases enc? with
              | none =>
                simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
                exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
              | some pair =>
                simp only [simulateQ_bind, mem_support_bind_iff] at hMem
                rcases hMem with ⟨ekAPk0, hEkPk0, hMem⟩
                have hCtLen : pair.2.length = kyberCtLen := mem_support_gdhWImpl_kemEncaps hP u _ kemSeed pair.1 pair.2 hEnc
                have hIkLen : pe.2.ikAPk.length = 32 := (hPrins pe (List.mem_of_find?_eq_some hPF)).1
                have hEkLen : ∀ c : Bool, (if c = true then (([] : Bytes), vs.U) else (ekASk0, ekAPk0)).2.length = 32 :=
                  fun c => by cases c <;> [exact mem_support_gdhWImpl_x25519Base hP u ekASk0 ekAPk0 hEkPk0; exact hU]
                exact gdhInitFinishSpec_small P u
                  ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
                  hIkLen (hEkLen _) hCtLen hMem
    · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
  | acceptOPK k j o hdr | acceptNoOPK k j l hdr =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleAcceptSpec at hMem
    simp only [Bool.false_eq_true, ↓reduceIte] at hMem
    split at hMem
    · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    · split at hMem
      · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      · simp only [simulateQ_bind, mem_support_bind_iff] at hMem
        rcases hMem with ⟨hon?, _, hMem⟩
        have hPostGoal : ∀ (isOpk : Bool) (thirdVal : Nat) (sid : SignalPqxdh.SessionId S) (senderOk : Bool),
            res ∈ support (simulateQ (gdhWImpl P u)
              (gdhAcceptPostSenderSpec primSigDdhOp ddhOp cfg.opkMode vs isOpk k j thirdVal sid hdr hon?.isSome senderOk)) →
            respFitsGuard res.1 = true ∧ GdhVMSmall res.2 := by
          intro isOpk thirdVal sid senderOk hPost
          unfold gdhAcceptPostSenderSpec at hPost
          split at hPost
          · simp only [simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
            exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
          · cases hPF : vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.val) with
            | none =>
              simp only [hPF, simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
              exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
            | some ke =>
              simp only [hPF] at hPost
              cases hSF : vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.val, j.val)) with
              | none =>
                simp only [hSF, simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
                exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
              | some be =>
                simp only [hSF] at hPost
                split at hPost
                · simp only [simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
                  exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
                · split at hPost
                  · simp only [simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
                    exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
                  · simp only [simulateQ_bind, mem_support_bind_iff] at hPost
                    rcases hPost with ⟨cEk, _, hPost⟩
                    split at hPost
                    · simp only [simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
                      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
                    · simp only [simulateQ_bind, mem_support_bind_iff] at hPost
                      rcases hPost with ⟨zIk, _, hPost⟩
                      split at hPost
                      · simp only [simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
                        exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
                      · simp only [simulateQ_bind, mem_support_bind_iff] at hPost
                        rcases hPost with ⟨zEk, _, hPost⟩
                        split at hPost
                        · simp only [simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
                          exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
                        · split at hPost
                          focus
                            split at hPost
                          all_goals
                            first
                              | (simp only [simulateQ_bind, pure_bind, mem_support_bind_iff] at hPost;
                                 rcases hPost with ⟨d4, _, hPost⟩)
                              | simp only [pure_bind] at hPost
                            split at hPost
                            · simp only [simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
                              exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
                            · simp only [simulateQ_bind, mem_support_bind_iff] at hPost
                              rcases hPost with ⟨ss?, _, hPost⟩
                              cases ss? with
                              | none =>
                                simp only [simulateQ_pure, mem_support_pure_iff] at hPost; subst hPost
                                exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
                              | some ss =>
                                exact gdhAcceptFinishSpec_small P u
                                  ⟨hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩ hPost
        split at hMem
        · simp only [pure_bind] at hMem
          exact hPostGoal _ _ _ true hMem
        · simp only [simulateQ_bind, pure_bind, mem_support_bind_iff] at hMem
          rcases hMem with ⟨_, _, hPost⟩
          exact hPostGoal _ _ _ _ hPost
  | testSession sid =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleTestSessSpec at hMem
    cases hSF : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [hSF] at hMem
      have hE := hSess e (List.mem_of_find?_eq_some hSF)
      split at hMem
      · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        refine ⟨respFitsGuard_drKey (by cases vs.stA.st1.sim.base.secb <;> [exact hE.2; exact hE.1]),
          hU, hV, hUp, hPrins, hSpks, ?_, hResp, hRoC, hFgL, hFgSL⟩
        intro s hs; rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
        split <;> exact hSess s0 hs0
      · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    | none =>
      simp only [hSF] at hMem
      cases hRF : vs.stA.st1.sim.base.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [hRF, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      | some r =>
        simp only [hRF] at hMem
        have hR := hResp r (List.mem_of_find?_eq_some hRF)
        split at hMem
        · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
          refine ⟨respFitsGuard_drKey (by cases vs.stA.st1.sim.base.secb <;> [exact hR.2; exact hR.1]),
            hU, hV, hUp, hPrins, hSpks, hSess, ?_, hRoC, hFgL, hFgSL⟩
          intro x hx; rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
          split <;> exact hResp x0 hx0
        · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
          exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
  | roQuery secrets =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleRoQuerySpec at hMem
    split at hMem
    · cases hCF : vs.roCache.find? (fun p => p.1 == secrets) with
      | some p =>
        simp only [hCF, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨respFitsGuard_drKey (hRoC p (List.mem_of_find?_eq_some hCF)),
          hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      | none =>
        simp only [hCF, simulateQ_bind, mem_support_bind_iff] at hMem
        rcases hMem with ⟨_, _, _, _, _, _, hMem⟩
        split at hMem
        · simp only [simulateQ_bind, pure_bind, mem_support_bind_iff] at hMem
          rcases hMem with ⟨hit?, hHit, hRet⟩
          cases hit? with
          | some dk =>
            simp only [simulateQ_pure, mem_support_pure_iff] at hRet; subst hRet
            rcases fgFindMatchSpec_mem_support _ _ _ _ _ _ _
              (mem_support_of_mem_support_simulateQ _ hHit) with ⟨e, he, rfl⟩
            exact ⟨respFitsGuard_drKey (hFgSL e he),
              hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
          | none =>
            simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hRet
            rcases hRet with ⟨dk, hdk, rfl⟩
            have hSum := simulateQ_gdhWImpl_sampleDRKey96_sum P u hdk
            refine ⟨respFitsGuard_drKey hSum, hU, hV, hUp, hPrins, hSpks, hSess, hResp, ?_, ?_, hFgSL⟩
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              · exact hSum
              · exact hRoC p hp'
            · intro e he; rcases List.mem_cons.mp he with rfl | he'
              · exact hSum
              · exact hFgL e he'
        · simp only [simulateQ_bind, pure_bind, mem_support_bind_iff] at hMem
          rcases hMem with ⟨_, _, hit?, hHit, hRet⟩
          cases hit? with
          | some dk =>
            simp only [simulateQ_pure, mem_support_pure_iff] at hRet; subst hRet
            rcases fgFindMatchSpec_mem_support _ _ _ _ _ _ _
              (mem_support_of_mem_support_simulateQ _ hHit) with ⟨e, he, rfl⟩
            exact ⟨respFitsGuard_drKey (hFgSL e he),
              hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
          | none =>
            simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hRet
            rcases hRet with ⟨dk, hdk, rfl⟩
            have hSum := simulateQ_gdhWImpl_sampleDRKey96_sum P u hdk
            refine ⟨respFitsGuard_drKey hSum, hU, hV, hUp, hPrins, hSpks, hSess, hResp, ?_, ?_, hFgSL⟩
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              · exact hSum
              · exact hRoC p hp'
            · intro e he; rcases List.mem_cons.mp he with rfl | he'
              · exact hSum
              · exact hFgL e he'
    · cases hCF : vs.roCache.find? (fun p => p.1 == secrets) with
      | some p =>
        simp only [hCF, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨respFitsGuard_drKey (hRoC p (List.mem_of_find?_eq_some hCF)),
          hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      | none =>
        simp only [hCF, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hMem
        rcases hMem with ⟨dk, hdk, rfl⟩
        have hSum := simulateQ_gdhWImpl_sampleDRKey96_sum P u hdk
        refine ⟨respFitsGuard_drKey hSum, hU, hV, hUp, hPrins, hSpks, hSess, hResp, ?_, hFgL, hFgSL⟩
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact hSum
        · exact hRoC p hp'
  | revealDhSecrets =>
    dsimp only [gdhHandleSpec] at hMem
    simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
    exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
  | revealSessionKey sid =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleRevealSessSpec at hMem
    cases hSF : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [hSF] at hMem
      have hE := hSess e (List.mem_of_find?_eq_some hSF)
      split at hMem
      · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        refine ⟨respFitsGuard_drKey hE.1, hU, hV, hUp, hPrins, hSpks, ?_, hResp, hRoC, hFgL, hFgSL⟩
        intro s hs; rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
        split <;> exact hSess s0 hs0
    | none =>
      simp only [hSF] at hMem
      cases hRF : vs.stA.st1.sim.base.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [hRF, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
        exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
      | some r =>
        simp only [hRF] at hMem
        have hR := hResp r (List.mem_of_find?_eq_some hRF)
        split at hMem
        · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
          exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
        · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
          refine ⟨respFitsGuard_drKey hR.1, hU, hV, hUp, hPrins, hSpks, hSess, ?_, hRoC, hFgL, hFgSL⟩
          intro x hx; rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
          split <;> exact hResp x0 hx0
  | registerKey sk =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleRegisterKeySpec at hMem
    split at hMem
    · simp only [simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hMem
      rcases hMem with ⟨pk, hpk, _, _, rfl⟩
      exact ⟨respFitsGuard_pk (mem_support_gdhWImpl_x25519Base hP u sk pk hpk),
        hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
  | revealSpkSk pid j =>
    dsimp only [gdhHandleSpec] at hMem; unfold gdhHandleRevealSpkSkSpec at hMem
    cases hFind : vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (pid.val, j.val)) with
    | none =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      exact ⟨rfl, hU, hV, hUp, hPrins, hSpks, hSess, hResp, hRoC, hFgL, hFgSL⟩
    | some be =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hMem; subst hMem
      have hBe := hSpks be (List.mem_of_find?_eq_some hFind)
      refine ⟨respFitsGuard_spkSk_le hBe, hU, hV, hUp, hPrins, ?_, hSess, hResp, hRoC, hFgL, hFgSL⟩
      intro s hs; rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
      split <;> exact hSpks s0 hs0

private theorem simulateQ_transducer1_gdhHandle_guarded {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (u : Bytes) (cfg : GdhCfg) (b : QueryBudget) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (vs : GdhVMState S),
      GdhVMSmall vs →
      simulateQ (gdhWImpl P u)
        ((simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
          (simulateQ (guardRespImpl S) oa)).run vs) =
      simulateQ (gdhWImpl P u)
        ((simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
          oa).run vs)
  | .pure _, _, _ => rfl
  | .queryBind (.inl n) k, vs, hSm => by
      rw [simulateQ_guardRespImpl_inl]
      change gdhWImpl P u (.inl n) >>= (fun v => simulateQ (gdhWImpl P u)
          ((simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
            (simulateQ (guardRespImpl S) (k v))).run vs)) =
        gdhWImpl P u (.inl n) >>= (fun v => simulateQ (gdhWImpl P u)
          ((simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
            (k v)).run vs))
      congr 1; funext v
      exact simulateQ_transducer1_gdhHandle_guarded hP u cfg b (k v) vs hSm
  | .queryBind (.inr gq) k, vs, hSm => by
      rw [simulateQ_guardRespImpl_inr]
      change simulateQ (gdhWImpl P u)
        (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq >>= fun r =>
          (simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
            (simulateQ (guardRespImpl S) (k (guardResp r.1)))).run r.2) =
        simulateQ (gdhWImpl P u)
          (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq >>= fun r =>
            (simulateQ (transducer1Impl (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
              (k r.1)).run r.2)
      simp only [simulateQ_bind]
      refine bind_congr_support_aux _ _ _ fun r hr => ?_
      rcases gdhHandleSpec_small hP u cfg b hSm gq hr with ⟨hFits, hSm'⟩
      rw [guardResp_of_fits hFits]
      exact simulateQ_transducer1_gdhHandle_guarded hP u cfg b (k r.1) r.2 hSm'

private theorem gapDhWithSign_gdhFunVMAdv_guarded_eq {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (cfg : GdhCfg) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    GapDhWithSign P P.isValidDhTriple P.pow8 (gdhFunVMAdv cfg S b (A_guarded A)) =
      GapDhWithSign P P.isValidDhTriple P.pow8 (gdhFunVMAdv cfg S b A) := by
  unfold GapDhWithSign
  congr 2
  unfold gapDhWithSignExp
  congr 1; funext u; congr 1; funext v
  have hRun : simulateQ (gdhBaseImpl P u) ((gdhFunVMAdv cfg S b (A_guarded A)).run (P.x25519Base u) (P.x25519Base v)) =
      simulateQ (gdhBaseImpl P u) ((gdhFunVMAdv cfg S b A).run (P.x25519Base u) (P.x25519Base v)) := by
    dsimp only [gdhFunVMAdv]
    rw [simulateQ_gdhBaseImpl_route, simulateQ_gdhBaseImpl_route]
    unfold runGdhFunVM runTransducer1 A_guarded
    dsimp only
    simp only [simulateQ_bind]
    refine bind_congr_support_aux _ _ _ fun vs0 hvs0 => ?_
    have hSm0 := gdhVMSmall_init cfg b (hP.x25519Base_len u) (hP.x25519Base_len v) P u hvs0
    rw [simulateQ_transducer1_gdhHandle_guarded hP u cfg b A.1.run vs0 hSm0]
  change (simulateQ (gdhBaseImpl P u) ((gdhFunVMAdv cfg S b (A_guarded A)).run (P.x25519Base u) (P.x25519Base v)) >>= _) =
    (simulateQ (gdhBaseImpl P u) ((gdhFunVMAdv cfg S b A).run (P.x25519Base u) (P.x25519Base v)) >>= _)
  rw [hRun]

private theorem targetRAMWithin_tighten_Q_local {ι : Type} {W : OracleSpec ι} {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in T Q_big Q_tight D : Nat} {ansB : W.Domain → Nat}
    {f : In → OracleComp (unifSpec + W) Out}
    (hTR : TargetRAMWithin W w n_in ansB T Q_big D f)
    (hQB : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      (f x).IsQueryBoundP (fun q => q.isRight = true) Q_tight) :
    TargetRAMWithin W w n_in ansB T Q_tight D f := by
  rcases hTR with ⟨Sp, r, p, dOut, hD, hExec⟩
  refine ⟨Sp, r, p, dOut, hD, fun x hx => ?_⟩
  rcases hExec x hx with ⟨⟨c₀, hLoad, hHalts⟩, hEq⟩
  refine ⟨⟨c₀, hLoad, ?_⟩, hEq⟩
  have hc0Q : c₀.queries = 0 := by
    unfold MainSecurity.ramLoad at hLoad; dsimp only at hLoad; split at hLoad <;> cases hLoad; rfl
  have hQBf : (simulateQ (restrictAnsAt (spec := W) ansB) (f x)).IsQueryBoundP (fun q => q.isRight = true) Q_tight :=
    isQueryBoundP_restrictAnsAt ansB (f x) Q_tight (hQB x hx)
  have hQBe : (simulateQ (restrictAnsAt (spec := W) ansB)
      (MainSecurity.evalOracleRAM w MainSecurity.RAMMacros.none p dOut T x)).IsQueryBoundP
      (fun q => q.isRight = true) Q_tight := hEq ▸ hQBf
  let dec : Option (List Bool × MainSecurity.RAMCfg r) → Out := fun
    | some (out, _) => match BitCodec.decode (α := Out) out with | some (y, _) => y | none => dOut
    | none => dOut
  have hEvalEq : MainSecurity.evalOracleRAM w MainSecurity.RAMMacros.none p dOut T x =
      dec <$> MainSecurity.ramRunWithin (spec := W) w MainSecurity.RAMMacros.none p T T c₀ := by
    unfold MainSecurity.evalOracleRAM MainSecurity.ramRunPhase
    rw [hLoad, map_eq_bind_pure_comp]
    congr 1; funext res; cases res with
    | none => rfl
    | some p' =>
      dsimp only [Function.comp, dec]
      cases BitCodec.decode (α := Out) p'.1 with
      | none => rfl
      | some q => rfl
  rw [hEvalEq, simulateQ_map] at hQBe
  have hQBr := isQueryBoundP_map_inv dec _ Q_tight hQBe
  exact ramRunHaltsAt_tighten_Q T c₀ Q_tight hHalts hQBr (by rw [hc0Q, Nat.zero_add])

/-- Native word-RAM `GapDhWithSign` reduction witness at `D_red = 2 ^ 27`, matching
    `ShallowCombiner.pqxdhKeyIndAbstractδAt_of_ram_witnesses (2 ^ 27) S`. -/
public theorem gdh_ram_witness_27 (S : Setup) :
    SetupFits32 S →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := n + 2 ^ 18
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
          ∃ gdhAdv : GapDhWithSignAdv,
            (gdhAdv.Bounded ∧
              gdhAdv.q_ddh ≤ gdhQueryBudget S b ∧
              gdhAdv.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              gdhAdv.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapDhNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH (2 ^ 27) D_A) gdhAdv ∧
            GapDhWithSign P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A) ≤
              GapDhWithSign P P.isValidDhTriple P.pow8 gdhAdv := by
  intro hS P hP _hSpqr b w n T_A D_A nIO hWin hnMin hnHi hOK hDA A hAdv
  rcases exists_best_gdhFunVMAdv P hP S b A with ⟨idx, _, hBest⟩
  set cfg := GdhCfg.ofFlat S b idx
  refine ⟨gdhFunVMAdv cfg S b (A_guarded A), gdhFunVMAdv_bounded cfg S b (A_guarded A), ?_, ?_⟩
  · -- 1. Native Word-RAM bound
    have hNIO : 2 ^ 18 ≤ nIO := Nat.le_add_left (2 ^ 18) n
    have hn : n ≤ nIO := Nat.le_add_right n (2 ^ 18)
    have hStepFit : gdhBInit b n +
        32 * max (gdhWOnCost b n (n + 2 ^ 18)).steps (gdhWFinishCost b n (n + 2 ^ 18)).steps + 6 < 2 ^ w :=
      gdh_hStepFit hWin hn hNIO hOK
    set M_off := min b.q_ro b.q_total
    set M_on := min b.q_on b.q_total
    set Q_eff := min b.q_total (M_off + M_on)
    set roC := gdhWRoCost b n (n + 2 ^ 18)
    set onC := gdhWOnCost b n (n + 2 ^ 18)
    set stepB := M_off * roC.steps + M_on * onC.steps
    set bulkB := M_off * roC.bulk + M_on * onC.bulk
    set qB := M_off * roC.q + M_on * onC.q
    set heapB := M_off * roC.heap + M_on * onC.heap
    set D := gdhDriver1Spec cfg S b w n Q_eff stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit
    have hAdv' : GameAdvRAMWithinAt (keyIndSpec S) (2 ^ (w - 4)) w n (fun _ => n) T_A Q_eff D_A A.1.run :=
      gameAdvRAMWithin_tighten_Q A hAdv
    have hHCost : D.handleCost = gdhWHandleCost b n (n + 2 ^ 18) := gdhDriver1Spec_handleCost ..
    have hSplit := queryCostWithin_split (ansBG := fun _ => n)
      (handleCost := D.handleCost) (roCost := roC) (onCost := onC) A
      (fun q hq => by
        rw [hHCost]; unfold gdhWHandleCost
        have hR := (isRoQuery_iff_isKeyIndRoQuery q).mpr hq
        simp only [hR, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩)
      (fun q hq => by
        rw [hHCost]; unfold gdhWHandleCost
        have hR := (isRoQuery_false_iff_isKeyIndOnlineQuery q).mpr hq
        simp only [hR, Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩)
    rcases hSplit with ⟨hQStep, hQBulk, hQQ, hQHeap⟩
    have hFitN := fits_and_wordsFor_of_le_nIO hWin hOK hn
    have hFitIn := fits_and_wordsFor_of_le_nIO hWin hOK (Nat.le_trans hnMin hn)
    rcases gdh_driver1_budgets cfg hWin hnMin hnHi hn hNIO rfl hS hOK hDA hStepFit with
      ⟨hFitAddr, hBootLt, hTime, hDesc⟩
    have hTRRaw : TargetRAMWithin SigDdhW w ramWireMin sigDdhAnsBudget
        (pqxdhTimeH S b b.q_ro T_A nIO) D.qB (pqxdhDescH (2 ^ 27) D_A)
        (runTransducer1 (gdhWInit cfg S b) (gdhWHandle cfg S b) (gdhWFinish cfg) A.1.run) :=
      funVM_linked1_targetRAMWithin (vmBase := 2 ^ (w - 4))
        (lawfulBitCodec_keyIndQuery S) lawfulBitCodec_bytes ([] : Bytes) D hAdv' hQStep hQBulk hQQ hQHeap
        hWin.1 hWin.2 (Nat.le_refl _) primSigDdhSpec_shortAnsAt_nonempty
        hFitN.1 hFitIn.1 hFitIn.2 hDA hFitAddr hBootLt hTime (Nat.le_refl _) hDesc
    have hTREq : TargetRAMWithin SigDdhW w ramWireMin sigDdhAnsBudget
        (pqxdhTimeH S b b.q_ro T_A nIO) D.qB (pqxdhDescH (2 ^ 27) D_A)
        (runGdhFunVM cfg S b (A_guarded A).1.run) := by
      have hFun : runTransducer1 (gdhWInit cfg S b) (gdhWHandle cfg S b) (gdhWFinish cfg) A.1.run =
          runGdhFunVM cfg S b (A_guarded A).1.run :=
        funext (runTransducer1_gdhW_eq_runGdhFunVM_guarded cfg b A)
      exact hFun ▸ hTRRaw
    have hTRTight : TargetRAMWithin SigDdhW w ramWireMin sigDdhAnsBudget
        (pqxdhTimeH S b b.q_ro T_A nIO)
        ((gdhFunVMAdv cfg S b (A_guarded A)).q_ddh + (gdhFunVMAdv cfg S b (A_guarded A)).q_sig +
          (gdhFunVMAdv cfg S b (A_guarded A)).q_prim)
        (pqxdhDescH (2 ^ 27) D_A)
        (runGdhFunVM cfg S b (A_guarded A).1.run) := by
      refine targetRAMWithin_tighten_Q_local hTREq (fun x _ => ?_)
      have hQB := runGdhFunVM_queryBound_right cfg S b (A_guarded A) x
      have hComm : 2 * min S.N_spk_tot S.N_recv + gdhQueryBudget S b + gdhPrimQueryBudget S b =
          gdhQueryBudget S b + 2 * min S.N_spk_tot S.N_recv + gdhPrimQueryBudget S b := by ac_rfl
      exact hComm ▸ hQB
    exact gapDhNativeRAMWithin_of_targetRAMWithin hTRTight (fun U V _ => rfl)
  · -- 2. Advantage preservation across `A_guarded`
    rw [gapDhWithSign_gdhFunVMAdv_guarded_eq hP cfg b A]
    exact hBest

end
end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitness
