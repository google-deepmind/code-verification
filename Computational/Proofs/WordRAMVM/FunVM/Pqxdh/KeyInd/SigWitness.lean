/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import

import Computational.Proofs.WordRAMVM.FunVM.Driver1
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessDriver
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigQueryBounds
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEquiv

/-!
# Native word-RAM witness for the `KeyInd` `GapSigEufCma` reduction (`2 ^ 27` advice)

Compiles the verified FunVM `GapSigEufCma` reduction (`SigWitnessProg` / `SigWitnessDriver`)
via `Driver1.funVM_linked1_targetRAMWithin`, bridges the counter-wrapped transducer to
`runSigFunVM` on `BudgetDom.A_guarded A`, tightens target query counts to
`2 * min S.N_spk_tot S.N_recv + gdhQueryBudget S b + gdhPrimQueryBudget S b`, proves
`GapSigEufCma` invariance under response guarding, and exports `sig_ram_witness_27` matching
`ShallowCombiner.pqxdhKeyIndAbstractδAt_of_ram_witnesses (2 ^ 27) S`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitness

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits GameAdvRAMWithin RAMMacros RAMSnapshot RAMWordWindow
  RAMWidthOK TargetRAMWithin eqOnAnsAt evalOracleRAM ramComposeD ramLinkFactor ramLoad
  ramRunPhase ramRunWithin ramWireMax restrictAnsAt wordsFor)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey GapSigEufCma
  GapSigEufCmaAdv HandshakeHdr KeyIndAdversary KeyIndQuery KeyIndResponse PreKeyBundleInput
  PrimBaseSpec Primitives QueryBudget Setup authMaxWireLen gapSigEufCmaExp
  gdhPrimQueryBudget gdhQueryBudget isKeyIndOnlineQuery isKeyIndRoQuery keyIndSpec kyberPkLen
  primBaseImpl primImpl sampleDRKey96 sampleRandom64 sampleScalar32)
open _root_.SignalPqxdh.Security (FgKeyIndSimState FgPatchEntry GdhSimSpec SigDdhSimSpec
  chooseInitPartnerDrKeyRandGdh choosePartnerDrKeyRandGdh embedGdhSigDdh embedPrim
  fgKeyIndStep fgPatch fgRoQueryGdh fgRunAcceptNoOPKGdh fgRunAcceptOPKGdh fgRunInitiateGdh
  findMGdh findMPrim primGdhQ primSigDdhQ runWithSigDdhStep stepCostBudgetRAM
  stepCostBudgetSplitRAM unifGdh unifSigDdh)
open _root_.SignalPqxdh.Security.Sig1Key (sigChalQ)
open _root_.SignalPqxdh.Security.Abstract (GapSigNativeRAMWithin SetupFits32 SpqrOutBounded
  pqxdhAddrBudget pqxdhDescH pqxdhTimeH ramWireMin)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (Sig1KeyActiveSimState
  sig1KeyActiveStep sig1KeyTargetGenSpk sigReductionKeyInd1KeyActive
  sigReductionKeyInd1KeyActiveAt sigReductionKeyInd1KeyActiveRunAt)
open Computational.Proofs.WordRAMVM.InterpreterBulk (totalInstrs)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (runTransducer1 transducer1Impl)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FFunc)
open Computational.Proofs.WordRAMVM.FunVM.Compile (progMaxLocals progMaxOwnRegs progStepMult)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.FunVM.CoreLink (bootLen dispatchOverhead)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (decHeapBound)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (drvCallSteps drvDecodeSteps drvEncodeSteps
  drvFP drvLoopFinBulk drvLoopFinHeap drvLoopFinSteps drvScratch)
open Computational.Proofs.WordRAMVM.FunVM.Driver1 (drv1MinLo drv1Prog drv1Prog_size
  funVM_linked1_targetRAMWithin)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom (A_guarded L_le_sumL_add_5
  Q4 Q8 Q8_eq bytes_io_codec_bounds dispatchOverhead_mul_qEff_q8 driver1_frameBase_q8
  drvLoopIterBaseBulk_keyInd_le drvLoopIterBaseHeap_keyInd_le drvLoopIterBaseSteps_keyInd_le
  fits_and_wordsFor_of_le_nIO five_mul_qEff_le_sumL gameAdvRAMWithin_tighten_Q guardRespImpl
  guardResp_of_fits isQueryBoundP_map_inv isQueryBoundP_min isQueryBoundP_mono_pred
  isQueryBoundP_queryBind_iff isQueryBoundP_restrictAnsAt lawfulBitCodec_bytesPair
  lawfulBitCodec_keyIndQuery log2_le_L maxAnsWords_mul_q4_q8 pow_sub_four_mul pow_sub_six_mul
  pqxdhAddrBudget_lt_pow_w_sub_6 pqxdhTimeH_ge pqxdhTimeH_le_pqxdhAddrBudget q4_add q4_le_lin
  q4_mono q4_of_S q4_of_const q4_of_m q4_of_m2 q8_add q8_mono q8_of_S q8_of_S_nIO q8_of_const
  q8_of_const_nIO q8_of_m q8_of_m2 q8_of_m2_nIO q8_of_m_nIO q8_scale qEff_le_sumL
  queryBind_eq_query_bind queryCostWithin_split ramRunHaltsAt_tighten_Q respFitsGuard_bundle
  respFitsGuard_drKey respFitsGuard_initPrin respFitsGuard_pk
  sampleBytes32_length_of_mem_support sampleDRKey96_byteSum_of_mem_support sigSign_length_eq_64
  simulateQ_guardRespImpl_inl simulateQ_guardRespImpl_inr simulateQ_queryBind'
  two_pqxdhTimeH_ge wordsFor_le_div64_succ wordsFor_ramWireMin_le)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (SigDdhW ddhOp
  gapSigNativeRAMWithin_of_targetRAMWithin primSigDdhOp primSigDdhSpec_shortAnsAt_nonempty
  sigDdhAnsBudget sigInSchema sigOutSchema sigSignOp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (keyIndQuerySchema
  keyIndRespSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg (drKeyByteSum
  guardResp hdrByteSum respFitsGuard shcrAMax shcrMaxAnsWords shcrMaxB shcrQMax
  shcrRespByteCap shcrRespMaxBits)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (SigVMState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (effTargetOrd)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessProg
  (drv1Prog_sigWitness_totalInstrs_le idSigWFinish idSigWHandle idSigWInit sigOutMaxBits
  sigWFinishFn sigWHandleFn sigWInitFn sigWitnessProg sigWitnessProg_get_wFinish
  sigWitnessProg_get_wHandle sigWitnessProg_get_wInit sigWitnessProg_progMaxLocals
  sigWitnessProg_progMaxOwnRegs sigWitnessProg_progStepMult sigWitnessProg_size
  sig_drv1CodecRegs_le)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (sigFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval (sigHandleSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigQueryBounds (runSigFunVM
  runSigFunVM_queryBound_right sigFunVMAdv sigFunVMAdv_bounded)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEquiv (exists_best_targetOrd
  gapSigEufCma_sigFunVMAdv_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessDriver (sigBInit
  sigCallDepth sigDriver1Spec sigDriver1Spec_advAMaxBits sigDriver1Spec_advAS
  sigDriver1Spec_advQS sigDriver1Spec_callDepth sigDriver1Spec_finishCost
  sigDriver1Spec_finishId sigDriver1Spec_handleCost sigDriver1Spec_handleId
  sigDriver1Spec_inS sigDriver1Spec_initCost sigDriver1Spec_initId sigDriver1Spec_maxAnsWords
  sigDriver1Spec_outMaxBits sigDriver1Spec_outS sigDriver1Spec_p sigHMax sigWFinish
  sigWFinishCost sigWHandle sigWHandleCost sigWInit sigWInitCost sigWOnCost sigWRoCost)

/-! ## Section 1: Arithmetic and Budget Dominance -/

private theorem lead_coeff_eq :
    2 ^ 16 + 64 * ((authMaxWireLen : Nat) - 32) = 587776 := by decide

private theorem stepCostBudget_split_ge_sig (S : Setup) (b : QueryBudget) (q_off : Nat) :
    let M_on := min b.q_on b.q_total
    let M_off := min q_off b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    let S_sig := (M_off + M_on) * L + M_off * M_on
    480000 * (M_on + 1) ^ 2 + 8192 * S_sig ≤
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off) := by
  intro M_on M_off L S_sig
  have hLead := lead_coeff_eq
  apply le_min
  · have hOnQ : M_on ≤ b.q_total := Nat.min_le_right _ _
    have hOffQ : M_off ≤ b.q_total := Nat.min_le_right _ _
    have hOn1 : M_on + 1 ≤ b.q_total + 1 := Nat.add_le_add_right hOnQ 1
    have hT1 : 480000 * (M_on + 1) ^ 2 ≤ 480000 * (b.q_total + 1) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hOn1 hOn1)
    have hSum : M_off + M_on ≤ 2 * (b.q_total + 1) :=
      Nat.le_trans (Nat.add_le_add hOffQ hOnQ)
        (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_left 2 (Nat.le_succ _))
    have hArg : M_off + 2 * M_on + 1 ≤ 3 * b.q_total + 1 := by
      have h3 : b.q_total + 2 * b.q_total = 3 * b.q_total := by
        rw [Nat.add_comm]; exact (Nat.succ_mul 2 b.q_total).symm
      rw [← h3]
      exact Nat.add_le_add_right (Nat.add_le_add hOffQ (Nat.mul_le_mul_left 2 hOnQ)) 1
    have hL : L ≤ 6 * (b.q_total + 1) := by
      have hLog := Nat.le_trans (Nat.log_le_self 2 _) hArg
      calc L ≤ (3 * b.q_total + 1) + 5 := Nat.add_le_add_right hLog 5
        _ = 3 * b.q_total + 6 := Nat.add_assoc _ _ _
        _ ≤ 6 * b.q_total + 6 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) 6
        _ = 6 * (b.q_total + 1) := (Nat.mul_succ 6 b.q_total).symm
    have hSumL : (M_off + M_on) * L ≤ 12 * (b.q_total + 1) ^ 2 := by
      calc (M_off + M_on) * L ≤ (2 * (b.q_total + 1)) * (6 * (b.q_total + 1)) :=
            Nat.mul_le_mul hSum hL
        _ = 12 * (b.q_total + 1) ^ 2 := by
            simp only [Nat.pow_two]
            rw [Nat.mul_assoc 2, Nat.mul_left_comm (b.q_total + 1) 6, ← Nat.mul_assoc 2 6]
    have hCross : M_off * M_on ≤ (b.q_total + 1) ^ 2 := by
      simp only [Nat.pow_two]
      exact Nat.mul_le_mul (Nat.le_trans hOffQ (Nat.le_succ _)) (Nat.le_trans hOnQ (Nat.le_succ _))
    have hS : 8192 * S_sig ≤ 106496 * (b.q_total + 1) ^ 2 := by
      calc 8192 * S_sig = 8192 * ((M_off + M_on) * L) + 8192 * (M_off * M_on) :=
            Nat.mul_add 8192 _ _
        _ ≤ 8192 * (12 * (b.q_total + 1) ^ 2) + 8192 * (b.q_total + 1) ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left 8192 hSumL) (Nat.mul_le_mul_left 8192 hCross)
        _ = 106496 * (b.q_total + 1) ^ 2 := by
            rw [← Nat.mul_assoc 8192 12, ← Nat.add_mul]
    have hRAM : 587776 * (b.q_total + 1) ^ 2 ≤ stepCostBudgetRAM S b := by
      unfold stepCostBudgetRAM; dsimp only; rw [hLead, Nat.pow_two, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    calc 480000 * (M_on + 1) ^ 2 + 8192 * S_sig
        ≤ 480000 * (b.q_total + 1) ^ 2 + 106496 * (b.q_total + 1) ^ 2 := Nat.add_le_add hT1 hS
      _ = 586496 * (b.q_total + 1) ^ 2 := (Nat.add_mul 480000 106496 _).symm
      _ ≤ 587776 * (b.q_total + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ stepCostBudgetRAM S b := hRAM
  · unfold stepCostBudgetSplitRAM; dsimp only; rw [hLead]
    have h1 : 480000 * (M_on + 1) ^ 2 ≤ 587776 * (M_on + 1) * (M_on + 1) := by
      rw [Nat.pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have h45 : 8192 * S_sig =
        2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) +
          2 ^ 13 * M_off * M_on := by
      have hPow : (2 : Nat) ^ 13 = 8192 := by decide
      have hL' : (Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4 = L := Nat.add_assoc _ 1 4
      rw [hPow, hL', Nat.mul_assoc 8192 (M_off + M_on) L, Nat.mul_assoc 8192 M_off M_on,
        ← Nat.mul_add 8192]
    rw [h45]
    have hBase :
        587776 * (M_on + 1) * (M_on + 1) +
          (2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) +
            2 ^ 13 * M_off * M_on) ≤
          587776 * (M_on + 1) * (M_on + 1) +
            2 ^ 15 * (M_on + 1) * (min M_on S.N_dh + min M_on S.N_sess_tot) +
            2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
            2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) +
            2 ^ 13 * M_off * M_on := by
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _) _
    exact Nat.le_trans (Nat.add_le_add_right h1 _)
      (Nat.le_trans hBase (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private theorem q8_le_c_budget_480k
    {m S nIO c aI bI dI eI aC bC dC eC : Nat}
    (hC : 480000 * (m + 1) ^ 2 + 8192 * S ≤ c)
    (haI : aI ≤ 480000) (hbI : bI ≤ 960000) (hdI : dI ≤ 480000) (heI : eI ≤ 8192)
    (haC : aC ≤ 125829120000) (hbC : bC ≤ 251658240000)
    (hdC : dC ≤ 125829120000) (heC : eC ≤ 2147483648) :
    Q8 m S nIO aI bI dI eI aC bC dC eC ≤ 4 * (2 ^ 16 * c) + c * nIO := by
  rw [Q8_eq, Nat.add_comm (4 * (2 ^ 16 * c))]
  have hC4 : 125829120000 * (m + 1) ^ 2 + 2147483648 * S ≤ 4 * (2 ^ 16 * c) := by
    have hK : 4 * (2 ^ 16 * c) = 262144 * c := by rw [← Nat.mul_assoc]; rfl
    rw [hK]
    calc 125829120000 * (m + 1) ^ 2 + 2147483648 * S
        = 262144 * (480000 * (m + 1) ^ 2 + 8192 * S) := by
          rw [Nat.mul_add, ← Nat.mul_assoc 262144 480000, ← Nat.mul_assoc 262144 8192]
      _ ≤ 262144 * c := Nat.mul_le_mul_left _ hC
  exact Nat.add_le_add (Nat.mul_le_mul_right nIO (q4_le_lin haI hbI hdI heI hC))
    (q4_le_lin haC hbC hdC heC hC4)

private theorem q8_le_two_c_budget_480k
    {m S nIO c aI bI dI eI aC bC dC eC : Nat}
    (hC : 480000 * (m + 1) ^ 2 + 8192 * S ≤ c)
    (haI : aI ≤ 960000) (hbI : bI ≤ 1920000) (hdI : dI ≤ 960000) (heI : eI ≤ 16384)
    (haC : aC ≤ 251658240000) (hbC : bC ≤ 503316480000)
    (hdC : dC ≤ 251658240000) (heC : eC ≤ 4294967296) :
    Q8 m S nIO aI bI dI eI aC bC dC eC ≤ 8 * (2 ^ 16 * c) + 2 * c * nIO := by
  rw [Q8_eq, Nat.add_comm (8 * (2 ^ 16 * c))]
  have hC2 : 960000 * (m + 1) ^ 2 + 16384 * S ≤ 2 * c := by
    calc 960000 * (m + 1) ^ 2 + 16384 * S
        = 2 * (480000 * (m + 1) ^ 2 + 8192 * S) := by
          rw [Nat.mul_add, ← Nat.mul_assoc 2 480000, ← Nat.mul_assoc 2 8192]
      _ ≤ 2 * c := Nat.mul_le_mul_left _ hC
  have hC8 : 251658240000 * (m + 1) ^ 2 + 4294967296 * S ≤ 8 * (2 ^ 16 * c) := by
    have hK : 8 * (2 ^ 16 * c) = 524288 * c := by rw [← Nat.mul_assoc]; rfl
    rw [hK]
    calc 251658240000 * (m + 1) ^ 2 + 4294967296 * S
        = 524288 * (480000 * (m + 1) ^ 2 + 8192 * S) := by
          rw [Nat.mul_add, ← Nat.mul_assoc 524288 480000, ← Nat.mul_assoc 524288 8192]
      _ ≤ 524288 * c := Nat.mul_le_mul_left _ hC
  exact Nat.add_le_add (Nat.mul_le_mul_right nIO (q4_le_lin haI hbI hdI heI hC2))
    (q4_le_lin haC hbC hdC heC hC8)

private theorem mul_on_q8 {m o S nIO a b c d e : Nat} (hCross : o * m ≤ S) :
    m * (a * m * nIO + b * nIO + c * m + d * o + e) ≤ Q8 m S nIO a b 0 0 c e 0 d := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have h1 : m * (a * m * nIO) = a * (m * m) * nIO := by
    rw [Nat.mul_assoc a, ← Nat.mul_assoc m a, Nat.mul_comm m a,
      Nat.mul_assoc a, ← Nat.mul_assoc m m, ← Nat.mul_assoc a]
  have h2 : m * (b * nIO) = b * m * nIO := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  have h3 : m * (c * m) = c * (m * m) := Nat.mul_left_comm m c m
  have h4 : m * (d * o) ≤ d * S := by
    rw [Nat.mul_left_comm, Nat.mul_comm m o]; exact Nat.mul_le_mul_left d hCross
  have hSum := q8_add (q8_add (q8_add (q8_add (q8_of_m2_nIO (Nat.le_of_eq h1))
    (q8_of_m_nIO (Nat.le_of_eq h2))) (q8_of_m2 (Nat.le_of_eq h3))) (q8_of_S h4))
    (q8_of_m (Nat.le_of_eq (Nat.mul_comm m e)))
  simp only [Nat.add_zero, Nat.zero_add] at hSum
  exact hSum

private theorem mul_ro_q8 {m o h S nIO a b c5 : Nat}
    (hCross : o * m ≤ S) (hH : o * h ≤ 3 * S) (h5 : 5 * o ≤ S) :
    o * (a * m + b * h + 5 * c5) ≤ Q8 m S nIO 0 0 0 0 0 0 0 (a + 3 * b + c5) := by
  rw [Nat.mul_add, Nat.mul_add]
  have h1 : o * (a * m) ≤ a * S := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left a hCross
  have h2 : o * (b * h) ≤ (3 * b) * S := by
    rw [Nat.mul_left_comm, Nat.mul_comm 3 b, Nat.mul_assoc b 3 S]
    exact Nat.mul_le_mul_left b hH
  have h3 : o * (5 * c5) ≤ c5 * S := by
    rw [Nat.mul_comm 5 c5, Nat.mul_left_comm, Nat.mul_comm o 5]; exact Nat.mul_le_mul_left c5 h5
  have hSum := q8_add (q8_add (q8_of_S (m := m) (nIO := nIO) h1) (q8_of_S (m := m) (nIO := nIO) h2))
    (q8_of_S (m := m) (nIO := nIO) h3)
  simp only [Nat.add_zero] at hSum
  exact hSum

private theorem shcrMaxB_le_div9 {n nIO : Nat} (hn : n ≤ nIO) (h218 : 2 ^ 18 ≤ nIO) :
    shcrMaxB n ≤ nIO / 9 := by
  unfold shcrMaxB
  refine max_le ?_ (Nat.div_le_div_right hn)
  have h1 : 9 * 16384 ≤ nIO := Nat.le_trans (by decide : 9 * 16384 ≤ 2 ^ 18) h218
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr (by rw [Nat.mul_comm]; exact h1)

private theorem sigOutMaxBits_le {n nIO : Nat} (hn : n ≤ nIO) (h218 : 2 ^ 18 ≤ nIO) :
    sigOutMaxBits n ≤ 2 * nIO + 64 := by
  unfold sigOutMaxBits
  have h18 : 18 * (nIO / 9) ≤ 2 * nIO := by
    calc 18 * (nIO / 9) = 2 * (9 * (nIO / 9)) := Nat.mul_assoc 2 9 _
      _ ≤ 2 * nIO := Nat.mul_le_mul_left 2 (Nat.mul_div_le nIO 9)
  exact Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 18 (shcrMaxB_le_div9 hn h218)) h18) 64

private theorem wordsFor_sigOutMaxBits_le {w n nIO : Nat}
    (hw : 64 ≤ w) (hn : n ≤ nIO) (h218 : 2 ^ 18 ≤ nIO) :
    wordsFor w (sigOutMaxBits n) ≤ nIO + 2 := by
  have hDiv : (2 * nIO + 64) / 64 ≤ nIO + 1 := by
    rw [Nat.add_div_right _ (by decide : 0 < 64)]
    exact Nat.add_le_add_right
      (Nat.div_le_of_le_mul (Nat.mul_le_mul_right nIO (by decide : 2 ≤ 64))) 1
  exact Nat.le_trans (wordsFor_le_div64_succ hw)
    (Nat.add_le_add_right (Nat.le_trans (Nat.div_le_div_right (sigOutMaxBits_le hn h218)) hDiv) 1)

private theorem shcrMaxAnsWords_le {n nIO : Nat} (hn : n ≤ nIO) (h218 : 2 ^ 18 ≤ nIO) :
    shcrMaxAnsWords n ≤ nIO + 1 := by
  unfold shcrMaxAnsWords shcrAMax shcrQMax
  have h45 : 45 * (nIO / 9) ≤ 5 * nIO := by
    calc 45 * (nIO / 9) = 5 * (9 * (nIO / 9)) := Nat.mul_assoc 5 9 _
      _ ≤ 5 * nIO := Nat.mul_le_mul_left 5 (Nat.mul_div_le nIO 9)
  have hConst : 45 + 320 + 2 ^ 17 ≤ nIO :=
    Nat.le_trans (by decide : 45 + 320 + 2 ^ 17 ≤ 2 ^ 18) h218
  have hAMax : 45 * (shcrMaxB n + 1) + 320 + 2 ^ 17 ≤ 6 * nIO := by
    calc 45 * (shcrMaxB n + 1) + 320 + 2 ^ 17
        = 45 * shcrMaxB n + (45 + 320 + 2 ^ 17) := by
          rw [Nat.mul_succ, Nat.add_assoc (45 * shcrMaxB n), Nat.add_assoc (45 * shcrMaxB n),
            Nat.add_assoc 45 320]
      _ ≤ 5 * nIO + nIO :=
          Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left 45 (shcrMaxB_le_div9 hn h218)) h45) hConst
      _ = 6 * nIO := (Nat.succ_mul 5 nIO).symm
  have hDiv : (6 * nIO) / 64 ≤ nIO :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right nIO (by decide : 6 ≤ 64))
  exact Nat.le_trans (wordsFor_le_div64_succ (Nat.le_refl 64))
    (Nat.add_le_add_right (Nat.le_trans (Nat.div_le_div_right hAMax) hDiv) 1)

private theorem sigHMax_bounds (b : QueryBudget) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    let S_sig := (M_off + M_on) * L + M_off * M_on
    5 * M_off ≤ S_sig ∧ M_off * (sigHMax b + 1) ≤ 3 * S_sig ∧ sigHMax b + 1 ≤ 2 * S_sig + 12 := by
  intro M_on M_off L S_sig
  have hLog : Nat.log2 (M_off + M_on + 1) ≤ L := by
    have hMono : (M_off + M_on + 1).log2 ≤ (M_off + M_on + 2).log2 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (Nat.le_succ _)
    exact Nat.le_trans hMono (log2_le_L M_off M_on)
  have h5Moff : 5 * M_off ≤ S_sig := by
    calc 5 * M_off = M_off * 5 := Nat.mul_comm _ _
      _ ≤ (M_off + M_on) * L := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left 5 _)
      _ ≤ S_sig := Nat.le_add_right _ _
  have hH3L : sigHMax b + 1 ≤ 3 * L := by
    have h2L : 2 ≤ L := Nat.le_trans (by decide : 2 ≤ 5) (Nat.le_add_left 5 _)
    calc sigHMax b + 1 = 2 * Nat.log2 (M_off + M_on + 1) + 2 := rfl
      _ ≤ 2 * L + L := Nat.add_le_add (Nat.mul_le_mul_left 2 hLog) h2L
      _ = 3 * L := (Nat.succ_mul 2 L).symm
  have hMH : M_off * (sigHMax b + 1) ≤ 3 * S_sig := by
    calc M_off * (sigHMax b + 1) ≤ M_off * (3 * L) := Nat.mul_le_mul_left M_off hH3L
      _ = 3 * (M_off * L) := Nat.mul_left_comm M_off 3 L
      _ ≤ 3 * S_sig := Nat.mul_le_mul_left 3
          (Nat.le_trans (Nat.mul_le_mul_right L (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
  have hHS : sigHMax b + 1 ≤ 2 * S_sig + 12 := by
    have hL : L ≤ S_sig + 5 :=
      Nat.le_trans (L_le_sumL_add_5 M_off M_on) (Nat.add_le_add_right (Nat.le_add_right _ _) 5)
    calc sigHMax b + 1 = 2 * Nat.log2 (M_off + M_on + 1) + 2 := rfl
      _ ≤ 2 * (S_sig + 5) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_trans hLog hL)) 2
      _ = 2 * S_sig + 12 := by rw [Nat.mul_add, Nat.add_assoc]
  exact ⟨h5Moff, hMH, hHS⟩

private theorem q_le_pqxdhTimeH_body (c q T_A nIO : Nat) :
    q ≤ T_A + 4 * MainSecurity.ramTime c q nIO + MainSecurity.linkOverhead q nIO + c * (nIO + 64) := by
  have h1 : q ≤ MainSecurity.ramQueryIOK * ((q + 1) * (nIO + 1)) := by
    have hq1 : q ≤ (q + 1) * (nIO + 1) := by
      calc q ≤ q + 1 := Nat.le_succ _
        _ = (q + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (q + 1) * (nIO + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
    have h1k : (q + 1) * (nIO + 1) ≤ MainSecurity.ramQueryIOK * ((q + 1) * (nIO + 1)) := by
      have h := Nat.mul_le_mul_right ((q + 1) * (nIO + 1)) (by decide : 1 ≤ MainSecurity.ramQueryIOK)
      rwa [Nat.one_mul] at h
    exact Nat.le_trans hq1 h1k
  have h2 : MainSecurity.ramQueryIOK * ((q + 1) * (nIO + 1)) ≤ MainSecurity.ramTime c q nIO := by
    unfold MainSecurity.ramTime
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have h3 : MainSecurity.ramTime c q nIO ≤ 4 * MainSecurity.ramTime c q nIO := by
    have h14 := Nat.mul_le_mul_right (MainSecurity.ramTime c q nIO) (by decide : 1 ≤ 4)
    rwa [Nat.one_mul] at h14
  have h4 : 4 * MainSecurity.ramTime c q nIO ≤
      T_A + 4 * MainSecurity.ramTime c q nIO + MainSecurity.linkOverhead q nIO + c * (nIO + 64) :=
    Nat.le_trans (Nat.le_add_left _ T_A) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))

private theorem q_total_le_pqxdhAddrBudget (S : Setup) (b : QueryBudget) (T_A nIO : Nat) :
    b.q_total ≤ pqxdhAddrBudget S b T_A nIO :=
  q_le_pqxdhTimeH_body _ b.q_total T_A nIO

private theorem sig_stepFit_onSteps {S : Setup} {b : QueryBudget} {T_A nIO : Nat} :
    (sigWOnCost b nIO).steps ≤ pqxdhAddrBudget S b T_A nIO := by
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  set L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  set S_sig := (M_off + M_on) * L + M_off * M_on
  set c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
  have hC : 480000 * (M_on + 1) ^ 2 + 8192 * S_sig ≤ c := stepCostBudget_split_ge_sig S b b.q_ro
  have hMoffS : M_off ≤ S_sig := by
    have h1 := Nat.mul_le_mul_right M_off (by decide : 1 ≤ 5)
    rw [Nat.one_mul] at h1
    exact Nat.le_trans h1 (sigHMax_bounds b).1
  have hOnStepsQ8 : (sigWOnCost b nIO).steps ≤ Q8 M_on S_sig nIO 0 19 72 0 0 1107000 820000 3800 := by
    unfold sigWOnCost; dsimp only
    exact q8_mono (q8_add (q8_add (q8_add (q8_add
      (q8_of_m_nIO (m := M_on) (S := S_sig) (nIO := nIO) (Nat.le_refl (19 * M_on * nIO)))
      (q8_of_const_nIO (m := M_on) (S := S_sig) (nIO := nIO) (Nat.le_refl (72 * nIO))))
      (q8_of_m (m := M_on) (S := S_sig) (nIO := nIO) (Nat.le_refl (1107000 * M_on))))
      (q8_of_S (m := M_on) (S := S_sig) (nIO := nIO) (Nat.mul_le_mul_left 3800 hMoffS)))
      (q8_of_const (m := M_on) (S := S_sig) (nIO := nIO) (Nat.le_refl 820000)))
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hLeC : (sigWOnCost b nIO).steps ≤ 4 * (2 ^ 16 * c) + c * nIO :=
    Nat.le_trans hOnStepsQ8 (q8_le_c_budget_480k hC (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
  have hAdd : 4 * (2 ^ 16 * c) + c * nIO ≤ T_A + 4 * (2 ^ 16 * c) + c * nIO := by
    rw [Nat.add_assoc T_A]; exact Nat.le_add_left _ T_A
  exact Nat.le_trans (Nat.le_trans hLeC (Nat.le_trans hAdd (pqxdhTimeH_ge S b T_A nIO)))
    (pqxdhTimeH_le_pqxdhAddrBudget S b T_A nIO)

private theorem sig_stepFit_b1 {w : Nat} (hw64 : 64 ≤ w) :
    2 ^ 33 ≤ 6 * 2 ^ (w - 6) := by
  have hPow58 : 2 ^ 58 ≤ 2 ^ (w - 6) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_sub_of_add_le hw64)
  have h16 : 2 ^ (w - 6) ≤ 6 * 2 ^ (w - 6) := by
    have h := Nat.mul_le_mul_right (2 ^ (w - 6)) (by decide : 1 ≤ 6); rwa [Nat.one_mul] at h
  have h3358 : 2 ^ 33 ≤ 2 ^ 58 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 33 ≤ 58)
  exact Nat.le_trans h3358 (Nat.le_trans hPow58 h16)

private theorem sig_stepFit_b2 {w nIO qTot addr : Nat}
    (hLt6 : 16 * addr + nIO + 1 < 2 ^ (w - 6)) (hQTot : qTot ≤ addr) :
    2 * qTot + 1 ≤ 6 * 2 ^ (w - 6) := by
  have h16 : 2 ^ (w - 6) ≤ 6 * 2 ^ (w - 6) := by
    have h := Nat.mul_le_mul_right (2 ^ (w - 6)) (by decide : 1 ≤ 6); rwa [Nat.one_mul] at h
  have h216 : 2 * qTot ≤ 16 * addr := Nat.mul_le_mul (by decide : 2 ≤ 16) hQTot
  have hLe : 2 * qTot + 1 ≤ 16 * addr + nIO + 1 :=
    Nat.add_le_add_right (Nat.le_trans h216 (Nat.le_add_right _ nIO)) 1
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt hLe hLt6)) h16

private theorem sig_stepFit_b3_cst : 45 + 131392 ≤ 2 ^ 18 :=
  Nat.le_of_ble_eq_true rfl

private theorem sig_stepFit_b3_eq (a x c : Nat) :
    a * (x + 1) + c = a * x + (a + c) :=
  Eq.trans (congrArg (· + c) (Nat.mul_succ a x)) (Nat.add_assoc (a * x) a c)

private theorem sig_stepFit_b3_h45 (nIO : Nat) : 45 * (nIO / 9) ≤ 5 * nIO := by
  calc 45 * (nIO / 9) = 5 * (9 * (nIO / 9)) := Nat.mul_assoc 5 9 _
    _ ≤ 5 * nIO := Nat.mul_le_mul_left 5 (Nat.mul_div_le nIO 9)

private theorem sig_stepFit_b3 {w n nIO addr : Nat}
    (hn : n ≤ nIO) (h218 : 2 ^ 18 ≤ nIO) (hLt6 : 16 * addr + nIO + 1 < 2 ^ (w - 6)) :
    45 * (shcrMaxB n + 1) + 131392 ≤ 6 * 2 ^ (w - 6) := by
  have hnIOLt : nIO < 2 ^ (w - 6) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hLt6
  calc 45 * (shcrMaxB n + 1) + 131392
      = 45 * shcrMaxB n + (45 + 131392) := sig_stepFit_b3_eq 45 (shcrMaxB n) 131392
    _ ≤ 5 * nIO + nIO :=
        Nat.add_le_add
          (Nat.le_trans (Nat.mul_le_mul_left 45 (shcrMaxB_le_div9 hn h218)) (sig_stepFit_b3_h45 nIO))
          (Nat.le_trans sig_stepFit_b3_cst h218)
    _ = 6 * nIO := (Nat.succ_mul 5 nIO).symm
    _ ≤ 6 * 2 ^ (w - 6) := Nat.mul_le_mul_left 6 (Nat.le_of_lt hnIOLt)

private theorem sig_stepFit_bInit {w n nIO qTot addr : Nat}
    (hw64 : 64 ≤ w) (hn : n ≤ nIO) (h218 : 2 ^ 18 ≤ nIO)
    (hLt6 : 16 * addr + nIO + 1 < 2 ^ (w - 6))
    (hQTot : qTot ≤ addr) :
    max (2 ^ 33) (max (2 * qTot + 1) (45 * (shcrMaxB n + 1) + 131392)) ≤ 6 * 2 ^ (w - 6) :=
  Nat.max_le.mpr ⟨sig_stepFit_b1 hw64,
    Nat.max_le.mpr ⟨sig_stepFit_b2 hLt6 hQTot, sig_stepFit_b3 hn h218 hLt6⟩⟩

private theorem sig_stepFit_2on {w nIO addr onSteps : Nat}
    (hw64 : 64 ≤ w) (hLt6 : 16 * addr + nIO + 1 < 2 ^ (w - 6)) (hOn : onSteps ≤ addr) :
    2 * onSteps + 6 < 3 * 2 ^ (w - 6) := by
  have hPow58 : 2 ^ 58 ≤ 2 ^ (w - 6) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_sub_of_add_le hw64)
  have hAddrLt : addr < 2 ^ (w - 6) := by
    have h1 := Nat.mul_le_mul_right addr (by decide : 1 ≤ 16)
    rw [Nat.one_mul] at h1
    exact Nat.lt_of_le_of_lt
      (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hLt6
  have h6 : 6 < 2 ^ (w - 6) :=
    Nat.lt_of_lt_of_le (by decide : 6 < 2 ^ 3)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 3 ≤ 58)) hPow58)
  have h2 : 2 * onSteps ≤ 2 * 2 ^ (w - 6) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans hOn (Nat.le_of_lt hAddrLt))
  calc 2 * onSteps + 6 < 2 * 2 ^ (w - 6) + 2 ^ (w - 6) := Nat.add_lt_add_of_le_of_lt h2 h6
    _ = 3 * 2 ^ (w - 6) := (Nat.succ_mul 2 _).symm

private theorem sig_stepFit_core {w n nIO qTot addr onSteps : Nat}
    (hw64 : 64 ≤ w) (hn : n ≤ nIO) (h218 : 2 ^ 18 ≤ nIO)
    (hLt6 : 16 * addr + nIO + 1 < 2 ^ (w - 6))
    (hQTot : qTot ≤ addr) (hOn : onSteps ≤ addr) :
    max (2 ^ 33) (max (2 * qTot + 1) (45 * (shcrMaxB n + 1) + 131392)) +
      2 * onSteps + 6 < 2 ^ w := by
  have hMul64 : 64 * 2 ^ (w - 6) = 2 ^ w := by
    rw [Nat.mul_comm 64]
    calc 2 ^ (w - 6) * 64 = (2 ^ (w - 6) * 4) * 16 := (Nat.mul_assoc _ 4 16).symm
      _ = 2 ^ (w - 4) * 16 := by rw [pow_sub_six_mul hw64]
      _ = 2 ^ w := pow_sub_four_mul hw64
  calc max (2 ^ 33) (max (2 * qTot + 1) (45 * (shcrMaxB n + 1) + 131392)) + 2 * onSteps + 6
      = max (2 ^ 33) (max (2 * qTot + 1) (45 * (shcrMaxB n + 1) + 131392)) + (2 * onSteps + 6) :=
          Nat.add_assoc _ _ _
    _ < 6 * 2 ^ (w - 6) + 3 * 2 ^ (w - 6) :=
          Nat.add_lt_add_of_le_of_lt (sig_stepFit_bInit hw64 hn h218 hLt6 hQTot)
            (sig_stepFit_2on hw64 hLt6 hOn)
    _ = 9 * 2 ^ (w - 6) := (Nat.add_mul 6 3 _).symm
    _ ≤ 64 * 2 ^ (w - 6) := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ w := hMul64

private theorem sig_stepFit {S : Setup} {b : QueryBudget} {w n T_A nIO : Nat}
    (hWin : RAMWordWindow w) (hn : n ≤ nIO) (h218 : 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) :
    sigBInit b n + 2 * (sigWOnCost b nIO).steps + 6 < 2 ^ w :=
  sig_stepFit_core hWin.1 hn h218 (pqxdhAddrBudget_lt_pow_w_sub_6 hWin hOK)
    (q_total_le_pqxdhAddrBudget S b T_A nIO) sig_stepFit_onSteps

private theorem sig_driver1_bounds
    {targetOrd : Nat} {S : Setup} {b : QueryBudget} {w n T_A D_A nIO : Nat}
    (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnEq : nIO = n + 2 ^ 18)
    (hS : SetupFits32 S)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hStepFit : sigBInit b n + 2 * (sigWOnCost b (n + 2 ^ 18)).steps + 6 < 2 ^ w) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let Q_eff := min b.q_total (M_off + M_on)
    let stepB := M_off * (sigWRoCost b nIO).steps + M_on * (sigWOnCost b nIO).steps
    let bulkB := M_off * (sigWRoCost b nIO).bulk + M_on * (sigWOnCost b nIO).bulk
    let qB := M_off * (sigWRoCost b nIO).q + M_on * (sigWOnCost b nIO).q
    let heapB := M_off * (sigWRoCost b nIO).heap + M_on * (sigWOnCost b nIO).heap
    let D := sigDriver1Spec targetOrd S b w n Q_eff stepB bulkB qB heapB
               hWin.1 hWin.2 hnMin hS hStepFit
    bootLen D.prog < 2 ^ 32 ∧
    Fits w (2 ^ (w - 4) + D.layout.frameBase + D.maxAddr) ∧
    bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + T_A + D.budgetB +
      dispatchOverhead D_A * (Q_eff + 1) ≤ pqxdhTimeH S b b.q_ro T_A nIO ∧
    ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size + 2 ^ 20 +
      (BitCodec.encode (([], []) : Bytes × Bytes)).length ≤ pqxdhDescH (2 ^ 27) D_A := by
  intro M_on M_off Q_eff stepB bulkB qB heapB D
  have hn : n ≤ nIO := by rw [hnEq]; exact Nat.le_add_right n _
  have h218 : 2 ^ 18 ≤ nIO := by rw [hnEq]; exact Nat.le_add_left _ n
  set L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  set S_sig := (M_off + M_on) * L + M_off * M_on
  set c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
  have hC : 480000 * (M_on + 1) ^ 2 + 8192 * S_sig ≤ c := stepCostBudget_split_ge_sig S b b.q_ro
  have ⟨h5Moff, hMoffH1, hH1S⟩ := sigHMax_bounds b
  have h5Qeff : 5 * Q_eff ≤ S_sig :=
    Nat.le_trans (five_mul_qEff_le_sumL b.q_total M_off M_on) (Nat.le_add_right _ _)
  have hQeffS : Q_eff ≤ S_sig :=
    Nat.le_trans (qEff_le_sumL b.q_total M_off M_on) (Nat.le_add_right _ _)
  have hCrossS : M_off * M_on ≤ S_sig := Nat.le_add_left _ _
  have hDp : D.p = sigWitnessProg targetOrd S b := sigDriver1Spec_p ..
  have hDinS : D.inS = sigInSchema := sigDriver1Spec_inS ..
  have hDadvQS : D.advQS = keyIndQuerySchema S := sigDriver1Spec_advQS ..
  have hDadvAS : D.advAS = keyIndRespSchema := sigDriver1Spec_advAS ..
  have hDoutS : D.outS = sigOutSchema := sigDriver1Spec_outS ..
  have hDadvAMax : D.advAMaxBits = n + shcrRespMaxBits := sigDriver1Spec_advAMaxBits ..
  have hDoutMax : D.outMaxBits = sigOutMaxBits n := sigDriver1Spec_outMaxBits ..
  have hDmaxAns : D.maxAnsWords = shcrMaxAnsWords n := sigDriver1Spec_maxAnsWords ..
  have hDinitId : D.initId = idSigWInit := sigDriver1Spec_initId ..
  have hDhandleId : D.handleId = idSigWHandle := sigDriver1Spec_handleId ..
  have hDfinishId : D.finishId = idSigWFinish := sigDriver1Spec_finishId ..
  have hDcd : D.callDepth = sigCallDepth b := sigDriver1Spec_callDepth ..
  have hDinitC : D.initCost = sigWInitCost := sigDriver1Spec_initCost ..
  have hDfinC : D.finishCost = sigWFinishCost := sigDriver1Spec_finishCost ..
  have hProgSize : D.prog.size = 94 := by
    show (drv1Prog w D.lo D.p D.inS D.advQS D.advAS D.outS D.advAMaxBits D.outMaxBits
      D.initId D.handleId D.finishId).size = 94
    rw [drv1Prog_size, hDp, sigWitnessProg_size]
  have hTotalInstrs : totalInstrs D.prog ≤ 99000 := by
    show totalInstrs (drv1Prog w D.lo D.p D.inS D.advQS D.advAS D.outS D.advAMaxBits D.outMaxBits
      D.initId D.handleId D.finishId) ≤ 99000
    rw [hDp, hDinS, hDadvQS, hDadvAS, hDoutS, hDinitId, hDhandleId, hDfinishId]
    exact drv1Prog_sigWitness_totalInstrs_le w D.lo targetOrd S b D.advAMaxBits D.outMaxBits
  have hBoot : bootLen D.prog ≤ 1188328 := by
    unfold bootLen; rw [hProgSize]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 12 hTotalInstrs) _
  have hBootLt : bootLen D.prog < 2 ^ 32 := Nat.lt_of_le_of_lt hBoot (by decide : 1188328 < 2 ^ 32)
  have hCodec := bytes_io_codec_bounds
  have hWFin := wordsFor_sigOutMaxBits_le hWin.1 hn h218
  have hLocInit : ((sigWitnessProg targetOrd S b)[idSigWInit]?.map FFunc.nLocals).getD 0 ≤ 29 := by
    rw [sigWitnessProg_get_wInit]; exact by decide
  have hLocHandle : ((sigWitnessProg targetOrd S b)[idSigWHandle]?.map FFunc.nLocals).getD 0 ≤ 29 := by
    rw [sigWitnessProg_get_wHandle]
    simp only [sigWHandleFn, Option.map_some, Option.getD_some]
    exact by decide
  have hLocFinish : ((sigWitnessProg targetOrd S b)[idSigWFinish]?.map FFunc.nLocals).getD 0 ≤ 29 := by
    rw [sigWitnessProg_get_wFinish]; exact by decide
  -- 1. `D.stepFuel`
  have hStepB : stepB ≤ Q8 M_on S_sig nIO 19 72 0 0 1107000 820000 0 54800 :=
    q8_mono (q8_add (mul_ro_q8 (c5 := 46600) hCrossS hMoffH1 h5Moff)
      (mul_on_q8 (nIO := nIO) hCrossS))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide)
  have hStepFuel : D.stepFuel ≤ Q8 M_on S_sig nIO 608 2304 37 16 35424000 26240000 1005000 1755126 := by
    show 6 + drvDecodeSteps D.inS ramWireMin + drvCallSteps D.p D.initId D.initCost +
        Q_eff * DriverBase.drvLoopIterBaseSteps w n D.advAMaxBits D.p D.handleId D.advQS D.advAS +
        progStepMult D.p * stepB +
        drvLoopFinSteps w D.outMaxBits D.p D.finishId D.outS D.finishCost ≤ _
    rw [hDp, hDinS, hDadvQS, hDadvAS, hDoutS, hDadvAMax, hDoutMax, hDinitId, hDhandleId, hDfinishId,
      hDinitC, hDfinC, sigWitnessProg_progStepMult]
    have hPre : 6 + drvDecodeSteps sigInSchema ramWireMin +
        drvCallSteps (sigWitnessProg targetOrd S b) idSigWInit sigWInitCost ≤ 1002006 := by
      have hD : drvDecodeSteps sigInSchema ramWireMin ≤ 1000000 := by
        unfold drvDecodeSteps sigInSchema ramWireMin; rw [hCodec.2.1]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hCodec.1 1) _) (by decide)
      have hC0 : drvCallSteps (sigWitnessProg targetOrd S b) idSigWInit sigWInitCost ≤ 2000 := by
        unfold drvCallSteps sigWInitCost; rw [sigWitnessProg_progStepMult]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hLocInit _) 2) (by decide)
      exact Nat.add_le_add (Nat.add_le_add_left hD 6) hC0
    have hIter : Q_eff * DriverBase.drvLoopIterBaseSteps w n (n + shcrRespMaxBits)
        (sigWitnessProg targetOrd S b) idSigWHandle (keyIndQuerySchema S) keyIndRespSchema ≤
        Q8 M_on S_sig nIO 0 0 0 16 0 0 0 1526 := by
      have hBase := drvLoopIterBaseSteps_keyInd_le (n := n) S hWin.1 hLocHandle
      rw [← hnEq] at hBase
      have hA : Q_eff * (80 * nIO) ≤ 16 * S_sig * nIO := by
        calc Q_eff * (80 * nIO) = (80 * Q_eff) * nIO := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
          _ = 16 * (5 * Q_eff) * nIO := by rw [Nat.mul_assoc 16 5 Q_eff]
          _ ≤ 16 * S_sig * nIO := Nat.mul_le_mul_right nIO (Nat.mul_le_mul_left 16 h5Qeff)
      have hB : Q_eff * 7629 ≤ 1526 * S_sig := by
        calc Q_eff * 7629 ≤ Q_eff * 7630 := Nat.mul_le_mul_left Q_eff (by decide)
          _ = 1526 * (5 * Q_eff) := by rw [Nat.mul_comm Q_eff, ← Nat.mul_assoc 1526 5]
          _ ≤ 1526 * S_sig := Nat.mul_le_mul_left 1526 h5Qeff
      exact Nat.le_trans (Nat.mul_le_mul_left Q_eff hBase)
        (by rw [Nat.mul_add]; exact q8_add (q8_of_S_nIO hA) (q8_of_S hB))
    have hFin : drvLoopFinSteps w (sigOutMaxBits n) (sigWitnessProg targetOrd S b)
        idSigWFinish sigOutSchema sigWFinishCost ≤ Q8 M_on S_sig nIO 0 0 37 0 0 0 2292 0 := by
      unfold drvLoopFinSteps drvDecodeSteps drvCallSteps drvEncodeSteps sigOutSchema sigWFinishCost
      rw [sigWitnessProg_progStepMult, hCodec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hCodec.2.2.2.2.2.2.2.2.2.2.2.1]
      have hDecBool : 1 + WireCodecRT.decStepBase .bool + 0 * 1 ≤ 41 :=
        Nat.add_le_add_left hCodec.2.2.2.2.2.2.2.2.2.2.2.2.1 1
      have hCallFin : 32 * 30 + ((sigWitnessProg targetOrd S b)[idSigWFinish]?.map FFunc.nLocals).getD 0 + 2 ≤ 991 :=
        Nat.add_le_add_right (Nat.add_le_add_left hLocFinish _) 2
      have h1 : 5 * wordsFor w (sigOutMaxBits n) ≤ 5 * nIO + 10 :=
        Nat.le_trans (Nat.mul_le_mul_left 5 hWFin) (Nat.le_of_eq (Nat.mul_add 5 nIO 2))
      have h2 : 16 * sigOutMaxBits n ≤ 32 * nIO + 1024 :=
        Nat.le_trans (Nat.mul_le_mul_left 16 (sigOutMaxBits_le hn h218))
          (by rw [Nat.mul_add, ← Nat.mul_assoc 16 2])
      have hEnc : 5 * wordsFor w (sigOutMaxBits n) + 12 +
          WireCodecRT.encStepBase (.pair .bytes .bytes) + 16 * sigOutMaxBits n ≤ 37 * nIO + 1246 := by
        calc _ ≤ (5 * nIO + 10) + 12 + 200 + (32 * nIO + 1024) :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right h1 12)
                hCodec.2.2.2.2.2.2.2.2.2.2.1) h2
          _ = (5 * nIO + 32 * nIO) + (10 + 12 + 200 + 1024) := by ac_rfl
          _ = 37 * nIO + 1246 := by rw [← Nat.add_mul 5 32 nIO]
      have hTot : 14 + (1 + WireCodecRT.decStepBase .bool + 0 * 1) +
          (32 * 30 + ((sigWitnessProg targetOrd S b)[idSigWFinish]?.map FFunc.nLocals).getD 0 + 2) +
          (5 * wordsFor w (sigOutMaxBits n) + 12 + WireCodecRT.encStepBase (.pair .bytes .bytes) +
            16 * sigOutMaxBits n) ≤ 37 * nIO + 2292 := by
        calc _ ≤ 14 + 41 + 991 + (37 * nIO + 1246) :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hDecBool 14) hCallFin) hEnc
          _ = 37 * nIO + (14 + 41 + 991 + 1246) := by ac_rfl
          _ = 37 * nIO + 2292 := rfl
      exact Nat.le_trans hTot (q8_add (q8_of_const_nIO (Nat.le_refl _)) (q8_of_const (Nat.le_refl _)))
    exact q8_mono (q8_add (q8_add (q8_add (q8_of_const hPre) hIter) (q8_scale hStepB)) hFin)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- 2. `D.bulkBound`
  have hBulkB : bulkB ≤ Q8 M_on S_sig nIO 20 5 0 2 280500 5200 0 281224 := by
    have hRo : M_off * (sigWRoCost b nIO).bulk ≤ Q8 M_on S_sig nIO 0 0 0 2 0 0 0 2624 := by
      unfold sigWRoCost; dsimp only
      have h12 : 12 * (nIO / 9) ≤ 2 * nIO := by
        calc 12 * (nIO / 9) ≤ 18 * (nIO / 9) := Nat.mul_le_mul_right _ (by decide)
          _ = 2 * (9 * (nIO / 9)) := Nat.mul_assoc 2 9 _
          _ ≤ 2 * nIO := Nat.mul_le_mul_left 2 (Nat.mul_div_le nIO 9)
      have h1 : M_off * (4 * (sigHMax b + 1) * (nIO / 9)) ≤ 2 * S_sig * nIO := by
        calc M_off * (4 * (sigHMax b + 1) * (nIO / 9))
            = 4 * (M_off * (sigHMax b + 1)) * (nIO / 9) := by
              rw [← Nat.mul_assoc M_off, Nat.mul_left_comm M_off 4]
          _ ≤ 4 * (3 * S_sig) * (nIO / 9) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hMoffH1)
          _ = S_sig * (12 * (nIO / 9)) := by
              rw [← Nat.mul_assoc 4 3, Nat.mul_comm 12 S_sig, Nat.mul_assoc S_sig 12]
          _ ≤ S_sig * (2 * nIO) := Nat.mul_le_mul_left S_sig h12
          _ = 2 * S_sig * nIO := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      have hRest := mul_ro_q8 (m := M_on) (nIO := nIO) (a := 220) (b := 768) (c5 := 100)
        hCrossS hMoffH1 h5Moff
      have hSplit :
          M_off * (4 * (sigHMax b + 1) * (nIO / 9) + 220 * M_on + 768 * (sigHMax b + 1) + 500) =
          M_off * (4 * (sigHMax b + 1) * (nIO / 9)) +
            M_off * (220 * M_on + 768 * (sigHMax b + 1) + 5 * 100) := by
        have h500 : (500 : Nat) = 5 * 100 := rfl
        rw [h500, ← Nat.mul_add, Nat.add_assoc (4 * (sigHMax b + 1) * (nIO / 9)),
          Nat.add_assoc (4 * (sigHMax b + 1) * (nIO / 9))]
      rw [hSplit]
      exact q8_mono (q8_add (q8_of_S_nIO h1) hRest)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide)
    exact q8_mono (q8_add hRo (mul_on_q8 (nIO := nIO) hCrossS))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide)
  have hBulkBound : D.bulkBound ≤ Q8 M_on S_sig nIO 20 5 1 3 280500 5200 3 281224 := by
    show D.initCost.bulk + Q_eff * DriverBase.drvLoopIterBaseBulk w n D.advAMaxBits + bulkB +
      drvLoopFinBulk w D.outMaxBits D.finishCost ≤ _
    rw [hDinitC, hDadvAMax, hDoutMax, hDfinC]
    have hIter : Q_eff * DriverBase.drvLoopIterBaseBulk w n (n + shcrRespMaxBits) ≤ 1 * S_sig * nIO := by
      have hBase := drvLoopIterBaseBulk_keyInd_le (n := n) hWin.1
      rw [← hnEq] at hBase
      calc Q_eff * _ ≤ Q_eff * (2 * nIO) := Nat.mul_le_mul_left Q_eff hBase
        _ = (2 * Q_eff) * nIO := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
        _ ≤ (5 * Q_eff) * nIO := Nat.mul_le_mul_right nIO (Nat.mul_le_mul_right Q_eff (by decide))
        _ ≤ 1 * S_sig * nIO := by rw [Nat.one_mul]; exact Nat.mul_le_mul_right nIO h5Qeff
    have hFin : drvLoopFinBulk w (sigOutMaxBits n) sigWFinishCost ≤ Q8 M_on S_sig nIO 0 0 1 0 0 0 3 0 := by
      unfold drvLoopFinBulk sigWFinishCost; dsimp only
      have h1 : 1 + 0 + wordsFor w (sigOutMaxBits n) ≤ 1 * nIO + 3 := by
        rw [Nat.add_zero, Nat.one_mul, Nat.add_comm 1]; exact Nat.add_le_add_right hWFin 1
      exact Nat.le_trans h1 (q8_add (q8_of_const_nIO (Nat.le_refl _)) (q8_of_const (Nat.le_refl _)))
    have hIZ : sigWInitCost.bulk = 0 := rfl
    rw [hIZ, Nat.zero_add]
    exact q8_mono (q8_add (q8_add (q8_of_S_nIO hIter) hBulkB) hFin)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- 3. `D.maxAnsWords * D.qB` and `dispatchOverhead`
  have hAnsQB : D.maxAnsWords * D.qB ≤ Q8 M_on S_sig nIO 23 18 0 9 23 18 0 9 := by
    have hQB4 : D.qB ≤ Q4 M_on S_sig 23 18 0 9 := by
      show D.initCost.q + qB + D.finishCost.q ≤ _
      rw [hDinitC, hDfinC]
      have hIZ : sigWInitCost.q = 0 := rfl
      have hFZ : sigWFinishCost.q = 0 := rfl
      rw [hIZ, hFZ, Nat.zero_add, Nat.add_zero]
      have hRo : M_off * (sigWRoCost b nIO).q ≤ Q4 M_on S_sig 0 0 0 5 := by
        unfold sigWRoCost; dsimp only; rw [Nat.mul_add]
        have h1 : M_off * (4 * M_on) ≤ 4 * S_sig := by
          rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 4 hCrossS
        have h2 : M_off * 4 ≤ 1 * S_sig := by
          rw [Nat.one_mul, Nat.mul_comm]
          exact Nat.le_trans (Nat.mul_le_mul_right M_off (by decide : 4 ≤ 5)) h5Moff
        exact q4_add (q4_of_S h1) (q4_of_S h2)
      have hOn : M_on * (sigWOnCost b nIO).q ≤ Q4 M_on S_sig 23 18 0 4 := by
        unfold sigWOnCost; dsimp only; rw [Nat.mul_add, Nat.mul_add]
        have h1 : M_on * (4 * M_off) ≤ 4 * S_sig := by
          rw [Nat.mul_left_comm, Nat.mul_comm M_on M_off]; exact Nat.mul_le_mul_left 4 hCrossS
        exact q4_mono (q4_add (q4_add (q4_of_m2 (Nat.le_of_eq (Nat.mul_left_comm M_on 23 M_on)))
          (q4_of_S h1)) (q4_of_m (Nat.le_of_eq (Nat.mul_comm M_on 18))))
          (by decide) (by decide) (by decide) (by decide)
      exact q4_mono (q4_add hRo hOn) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide)
    rw [hDmaxAns]
    exact maxAnsWords_mul_q4_q8 (shcrMaxAnsWords_le hn h218) hQB4
  have hDisp := dispatchOverhead_mul_qEff_q8 (M_on := M_on) (nIO := nIO) hWin hDA hQeffS
  -- 4. Total time bound
  have hTime : bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + T_A + D.budgetB +
      dispatchOverhead D_A * (Q_eff + 1) ≤ pqxdhTimeH S b b.q_ro T_A nIO := by
    have hPre : bootLen D.prog + (12 * wordsFor w ramWireMin + 39) ≤ 1200667 :=
      Nat.add_le_add hBoot (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (wordsFor_ramWireMin_le hWin.1)) 39)
    have hNonTA : bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + D.budgetB +
        dispatchOverhead D_A * (Q_eff + 1) ≤ 4 * (2 ^ 16 * c) + c * nIO := by
      have hB := q8_add (q8_add (q8_scale (k := 161) hStepFuel) (q8_scale (k := 16) hBulkBound)) hAnsQB
      have hSumQ8 :
          bootLen D.prog + (12 * wordsFor w ramWireMin + 39) +
            (161 * D.stepFuel + 16 * D.bulkBound + D.maxAnsWords * D.qB) +
            dispatchOverhead D_A * (Q_eff + 1) ≤
          Q8 M_on S_sig nIO 98231 371042 5973 2633 5707752023 4224723218 163006365 287075529 :=
        q8_mono (q8_add (q8_add (q8_of_const hPre) hB) hDisp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact Nat.le_trans hSumQ8
        (q8_le_c_budget_480k hC (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide))
    have hRearr :
        bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + T_A + D.budgetB +
          dispatchOverhead D_A * (Q_eff + 1) =
        T_A + (bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + D.budgetB +
          dispatchOverhead D_A * (Q_eff + 1)) := by
      rw [Nat.add_right_comm (bootLen D.prog + _) T_A D.budgetB,
        Nat.add_right_comm _ T_A (dispatchOverhead D_A * (Q_eff + 1)), Nat.add_comm _ T_A]
    rw [hRearr]
    exact Nat.le_trans (Nat.add_le_add_left hNonTA T_A)
      (by rw [← Nat.add_assoc]; exact pqxdhTimeH_ge S b T_A nIO)
  -- 5. `D.layout.frameBase + D.maxAddr` and addressability
  have hFitAddr : Fits w (2 ^ (w - 4) + D.layout.frameBase + D.maxAddr) := by
    have hCD1 : sigCallDepth b ≤ 2 * S_sig + 19 := by
      unfold sigCallDepth
      exact Nat.le_trans (Nat.add_le_add_right hH1S 7) (Nat.le_of_eq (Nat.add_assoc _ 12 7))
    have hCDQ4 : D.callDepth ≤ Q4 M_on S_sig 0 0 19 2 := by
      rw [hDcd]
      have hSum := Nat.le_trans hCD1 (q4_add (q4_of_S (m := M_on) (Nat.le_refl (2 * S_sig)))
        (q4_of_const (m := M_on) (S := S_sig) (Nat.le_refl 19)))
      simp only [Nat.add_zero, Nat.zero_add] at hSum
      exact hSum
    have hFrame : D.layout.frameBase ≤ Q8 M_on S_sig nIO 0 0 0 0 0 0 396173 6 :=
      driver1_frameBase_q8 D (Nat.le_of_eq hProgSize) hTotalInstrs hCDQ4
    have hHeapB : heapB ≤ Q8 M_on S_sig nIO 3900 3600 0 0 2560000 1900000 0 116420 :=
      q8_mono (q8_add (mul_ro_q8 (c5 := 107600) hCrossS hMoffH1 h5Moff)
        (mul_on_q8 (nIO := nIO) hCrossS))
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide)
    have hMaxAddr : D.maxAddr ≤ Q8 M_on S_sig nIO 3900 3600 1 1 2560000 1900000 67600 116494 := by
      show D.lo + 1 + wordsFor w ramWireMin + decHeapBound D.inS ramWireMin + D.initCost.heap +
          Q_eff * DriverBase.drvLoopIterBaseHeap w n D.advAMaxBits D.advQS + heapB +
          drvLoopFinHeap w D.outMaxBits D.finishCost ≤ _
      have hLo : D.lo ≤ Q8 M_on S_sig nIO 0 0 0 0 0 0 882 74 := by
        show drv1MinLo D.p D.callDepth D.inS D.advQS D.advAS D.outS ≤ _
        unfold drv1MinLo drvFP drvScratch
        rw [hDp, hDcd, hDinS, hDadvQS, hDadvAS, hDoutS, sigWitnessProg_progMaxOwnRegs,
          sigWitnessProg_progMaxLocals]
        have hMax : max (57 + sigCallDepth b * (29 + 8))
            (Driver1.drv1CodecRegs sigInSchema (keyIndQuerySchema S) keyIndRespSchema sigOutSchema) ≤
            860 + 74 * S_sig := by
          refine max_le ?_ (Nat.le_trans (sig_drv1CodecRegs_le S)
            (Nat.le_trans (by decide : 100 ≤ 860) (Nat.le_add_right 860 _)))
          calc 57 + sigCallDepth b * (29 + 8) ≤ 57 + (2 * S_sig + 19) * 37 :=
                Nat.add_le_add_left (Nat.mul_le_mul_right 37 hCD1) 57
            _ = 57 + (74 * S_sig + 703) := by
                rw [Nat.add_mul, Nat.mul_comm (2 * S_sig) 37, ← Nat.mul_assoc 37 2]
            _ = 760 + 74 * S_sig := by
                rw [Nat.add_comm (74 * S_sig) 703, ← Nat.add_assoc 57 703]
            _ ≤ 860 + 74 * S_sig := Nat.add_le_add_right (by decide) _
        have hTot : 4 + 18 + max _ _ ≤ 882 + 74 * S_sig :=
          Nat.le_trans (Nat.add_le_add_left hMax 22) (Nat.le_of_eq (Nat.add_assoc 22 860 _).symm)
        exact Nat.le_trans hTot (q8_add (q8_of_const (Nat.le_refl _)) (q8_of_S (Nat.le_refl _)))
      rw [hDinS, hDadvQS, hDadvAMax, hDoutMax, hDinitC, hDfinC]
      have hMid : 1 + wordsFor w ramWireMin + decHeapBound sigInSchema ramWireMin + sigWInitCost.heap ≤ 66652 := by
        have hDecH : decHeapBound sigInSchema ramWireMin ≤ 65546 := by
          unfold decHeapBound sigInSchema ramWireMin; rw [hCodec.2.2.2.1]
          exact Nat.le_trans (Nat.add_le_add_right hCodec.2.2.1 _) (by decide)
        exact Nat.le_trans (Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add_left (wordsFor_ramWireMin_le hWin.1) 1) hDecH) 80) (by decide)
      have hIter : Q_eff * DriverBase.drvLoopIterBaseHeap w n (n + shcrRespMaxBits)
          (keyIndQuerySchema S) ≤ 1 * S_sig * nIO := by
        have hBase := drvLoopIterBaseHeap_keyInd_le S (n := n) hWin.1
        rw [← hnEq] at hBase
        calc Q_eff * _ ≤ Q_eff * (2 * nIO) := Nat.mul_le_mul_left Q_eff hBase
          _ = (2 * Q_eff) * nIO := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
          _ ≤ (5 * Q_eff) * nIO := Nat.mul_le_mul_right nIO (Nat.mul_le_mul_right Q_eff (by decide))
          _ ≤ 1 * S_sig * nIO := by rw [Nat.one_mul]; exact Nat.mul_le_mul_right nIO h5Qeff
      have hFin : drvLoopFinHeap w (sigOutMaxBits n) sigWFinishCost ≤
          Q8 M_on S_sig nIO 0 0 1 0 0 0 53 0 := by
        unfold drvLoopFinHeap decHeapBound sigWFinishCost; dsimp only
        rw [hCodec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, Nat.zero_mul, Nat.add_zero]
        have h1 : 1 + WireCodecRT.decHeapBase .bool + 40 + wordsFor w (sigOutMaxBits n) ≤ 1 * nIO + 53 := by
          rw [Nat.one_mul]
          calc _ ≤ 1 + 10 + 40 + (nIO + 2) :=
                Nat.add_le_add (Nat.add_le_add_right
                  (Nat.add_le_add_left hCodec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1) 40) hWFin
            _ = nIO + 53 := by rw [Nat.add_left_comm 51 nIO 2]
        exact Nat.le_trans h1 (q8_add (q8_of_const_nIO (Nat.le_refl _)) (q8_of_const (Nat.le_refl _)))
      have hRearr : D.lo + 1 + wordsFor w ramWireMin + decHeapBound sigInSchema ramWireMin +
          sigWInitCost.heap =
          D.lo + (1 + wordsFor w ramWireMin + decHeapBound sigInSchema ramWireMin + sigWInitCost.heap) := by
        rw [Nat.add_assoc D.lo 1, Nat.add_assoc D.lo (1 + _), Nat.add_assoc D.lo (1 + _ + _)]
      rw [hRearr]
      exact q8_mono
        (q8_add (q8_add (q8_add (q8_add hLo (q8_of_const hMid)) (q8_of_S_nIO hIter)) hHeapB) hFin)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hAddrLe : D.layout.frameBase + D.maxAddr ≤ 2 * pqxdhAddrBudget S b T_A nIO := by
      have hQ8 : D.layout.frameBase + D.maxAddr ≤ 8 * (2 ^ 16 * c) + 2 * c * nIO :=
        Nat.le_trans (q8_add hFrame hMaxAddr)
          (q8_le_two_c_budget_480k hC (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide))
      have h2T : 8 * (2 ^ 16 * c) + 2 * c * nIO ≤ 2 * pqxdhTimeH S b b.q_ro T_A nIO :=
        Nat.le_trans (Nat.le_add_left _ (2 * T_A)) (two_pqxdhTimeH_ge S b T_A nIO)
      exact Nat.le_trans hQ8
        (Nat.le_trans h2T (Nat.mul_le_mul_left 2 (pqxdhTimeH_le_pqxdhAddrBudget S b T_A nIO)))
    have h2AddrLt : 2 * pqxdhAddrBudget S b T_A nIO < 2 ^ (w - 4) := by
      have h1 : 2 * pqxdhAddrBudget S b T_A nIO ≤ 16 * pqxdhAddrBudget S b T_A nIO + nIO + 1 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16))
          (Nat.le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1))
      have hPow : 2 ^ (w - 6) ≤ 2 ^ (w - 4) := by
        rw [← pow_sub_six_mul hWin.1]
        have h := Nat.mul_le_mul_left (2 ^ (w - 6)) (by decide : 1 ≤ 4); rwa [Nat.mul_one] at h
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 (pqxdhAddrBudget_lt_pow_w_sub_6 hWin hOK)) hPow
    unfold Fits
    calc 2 ^ (w - 4) + D.layout.frameBase + D.maxAddr
        = 2 ^ (w - 4) + (D.layout.frameBase + D.maxAddr) := Nat.add_assoc _ _ _
      _ < 2 ^ (w - 4) + 2 ^ (w - 4) := Nat.add_lt_add_left (Nat.lt_of_le_of_lt hAddrLe h2AddrLt) _
      _ = 2 ^ (w - 4) * 2 := (Nat.mul_two _).symm
      _ ≤ 2 ^ (w - 4) * 16 := Nat.mul_le_mul_left _ (by decide)
      _ = 2 ^ w := pow_sub_four_mul hWin.1
  -- 6. Description bound (`2 ^ 27`)
  have hDesc : ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size + 2 ^ 20 +
      (BitCodec.encode (([], []) : Bytes × Bytes)).length ≤ pqxdhDescH (2 ^ 27) D_A := by
    unfold pqxdhDescH ramComposeD; rw [hProgSize]
    have hCode : 1312 * totalInstrs D.prog + 1000 * 94 +
        (BitCodec.encode (([], []) : Bytes × Bytes)).length ≤ 2 ^ 27 :=
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 1312 hTotalInstrs) _)
        (by decide : (BitCodec.encode (([], []) : Bytes × Bytes)).length ≤ 16))
        (by decide : 1312 * 99000 + 1000 * 94 + 16 ≤ 2 ^ 27)
    have hRearr :
        ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * 94 + 2 ^ 20 +
          (BitCodec.encode (([], []) : Bytes × Bytes)).length =
        ramLinkFactor * D_A +
          (1312 * totalInstrs D.prog + 1000 * 94 +
            (BitCodec.encode (([], []) : Bytes × Bytes)).length) + 2 ^ 20 := by
      rw [Nat.add_assoc (ramLinkFactor * D_A), Nat.add_right_comm (ramLinkFactor * D_A + _) (2 ^ 20),
        Nat.add_assoc (ramLinkFactor * D_A)]
    rw [hRearr]
    exact Nat.add_le_add_right (Nat.add_le_add_left hCode _) (2 ^ 20)
  exact ⟨hBootLt, hFitAddr, hTime, hDesc⟩

/-! ## Section 2: Driver1 Compilation, Transducer Bridge, and Query Tightening -/

private theorem sigWHandleCost_ro {S : Setup} (b : QueryBudget) (nIO : Nat)
    (q : KeyIndQuery S) (h : isKeyIndRoQuery (.inr q)) :
    costLe (sigWHandleCost b nIO q) (sigWRoCost b nIO) := by
  have hRo : isRoQuery q = true := by cases q <;> simp_all [isKeyIndRoQuery, isRoQuery]
  unfold sigWHandleCost; rw [hRo]; simp only [↓reduceIte]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem sigWHandleCost_on {S : Setup} (b : QueryBudget) (nIO : Nat)
    (q : KeyIndQuery S) (h : isKeyIndOnlineQuery (.inr q)) :
    costLe (sigWHandleCost b nIO q) (sigWOnCost b nIO) := by
  have hRo : isRoQuery q = false := by cases q <;> simp_all [isKeyIndOnlineQuery, isRoQuery]
  unfold sigWHandleCost; rw [hRo]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem transducer1Impl_inl {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {St : Type} (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (u : unifSpec.Domain) :
    transducer1Impl handle (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u)) := rfl

private theorem transducer1Impl_inr {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {St : Type} (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (q : G.Domain) (s : St) :
    (transducer1Impl handle (.inr q)).run s = handle s q := rfl

private theorem runTransducer1_sigW_loop_eq (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (vs : SigVMState S) (mOn mOff remOn remOff : Nat),
      oa.IsQueryBoundP isKeyIndOnlineQuery remOn →
      oa.IsQueryBoundP isKeyIndRoQuery remOff →
      mOn + remOn ≤ min b.q_on b.q_total →
      mOff + remOff ≤ min b.q_ro b.q_total →
      ((simulateQ (transducer1Impl (sigWHandle targetOrd S b)) oa).run (vs, mOn, mOff) >>=
        fun p => sigWFinish p.2 p.1) =
      ((simulateQ (transducer1Impl (fun vs' gq =>
          Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp
            (effTargetOrd targetOrd b) vs' gq))
        (simulateQ (guardRespImpl S) oa)).run vs >>=
        fun p => sigFinishSpec p.2 p.1)
  | .pure aOut, vs, mOn, mOff, _, _, _, _, _, _ => by
    change ((simulateQ (transducer1Impl (sigWHandle targetOrd S b)) (pure aOut)).run (vs, mOn, mOff) >>=
      fun p => sigWFinish p.2 p.1) =
      ((simulateQ (transducer1Impl (fun vs' gq =>
          Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp
            (effTargetOrd targetOrd b) vs' gq))
        (simulateQ (guardRespImpl S) (pure aOut))).run vs >>=
        fun p => sigFinishSpec p.2 p.1)
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, sigWFinish]
  | .queryBind (.inl u) k, vs, mOn, mOff, remOn, remOff, hOn, hOff, hCapOn, hCapOff => by
    rw [simulateQ_guardRespImpl_inl]; rw [isQueryBoundP_queryBind_iff] at hOn hOff
    simp only [simulateQ_queryBind', transducer1Impl_inl, StateT.run_bind,
      StateT.run_lift, bind_assoc]
    congr 1; funext v
    exact runTransducer1_sigW_loop_eq targetOrd S b (k v) vs mOn mOff remOn remOff
      (by simpa [isKeyIndOnlineQuery] using hOn.2 v)
      (by simpa [isKeyIndRoQuery] using hOff.2 v) hCapOn hCapOff
  | .queryBind (.inr gq) k, vs, mOn, mOff, remOn, remOff, hOn, hOff, hCapOn, hCapOff => by
    rw [simulateQ_guardRespImpl_inr]; rw [isQueryBoundP_queryBind_iff] at hOn hOff
    cases hRo : isRoQuery gq with
    | true =>
      have hIsRo : isKeyIndRoQuery (.inr gq) := by cases gq <;> simp_all [isRoQuery, isKeyIndRoQuery]
      have hNotOn : ¬ isKeyIndOnlineQuery (.inr gq) := by cases gq <;> simp_all [isRoQuery, isKeyIndOnlineQuery]
      have hPos : 0 < remOff := hOff.1.resolve_left (not_not.mpr hIsRo)
      have hLt : mOff < min b.q_ro b.q_total := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) hCapOff
      have hCap' : mOff + 1 + (remOff - 1) ≤ min b.q_ro b.q_total := by
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hPos]; exact hCapOff
      simp only [simulateQ_queryBind', StateT.run_bind, transducer1Impl_inr]
      dsimp only [sigWHandle]
      simp only [hRo, hLt, ↓reduceIte, map_eq_pure_bind, bind_assoc]
      congr 1; funext ⟨vs', r⟩
      simp only [pure_bind, Prod.swap]
      simpa only [map_eq_pure_bind, Prod.swap] using
        runTransducer1_sigW_loop_eq targetOrd S b (k (guardResp r)) vs' mOn (mOff + 1)
          remOn (remOff - 1) (by simpa [hNotOn] using hOn.2 _) (by simpa [hIsRo] using hOff.2 _)
          hCapOn hCap'
    | false =>
      have hIsOn : isKeyIndOnlineQuery (.inr gq) := by cases gq <;> simp_all [isRoQuery, isKeyIndOnlineQuery]
      have hNotRo : ¬ isKeyIndRoQuery (.inr gq) := by cases gq <;> simp_all [isRoQuery, isKeyIndRoQuery]
      have hPos : 0 < remOn := hOn.1.resolve_left (not_not.mpr hIsOn)
      have hLt : mOn < min b.q_on b.q_total := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) hCapOn
      have hCap' : mOn + 1 + (remOn - 1) ≤ min b.q_on b.q_total := by
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hPos]; exact hCapOn
      simp only [simulateQ_queryBind', StateT.run_bind, transducer1Impl_inr]
      dsimp only [sigWHandle]
      simp only [hRo, Bool.false_eq_true, hLt, ↓reduceIte, map_eq_pure_bind, bind_assoc]
      congr 1; funext ⟨vs', r⟩
      simp only [pure_bind, Prod.swap]
      simpa only [map_eq_pure_bind, Prod.swap] using
        runTransducer1_sigW_loop_eq targetOrd S b (k (guardResp r)) vs' (mOn + 1) mOff
          (remOn - 1) remOff (by simpa [hIsOn] using hOn.2 _) (by simpa [hNotRo] using hOff.2 _)
          hCap' hCapOff

private theorem runTransducer1_sigW_eq_guarded (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    runTransducer1 (sigWInit targetOrd S b) (sigWHandle targetOrd S b) sigWFinish A.1.run pk =
      runSigFunVM primSigDdhOp sigSignOp ddhOp targetOrd S b (A_guarded A).1.run pk := by
  have hRoTot := isQueryBoundP_mono_pred (P := isKeyIndRoQuery)
    (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) A.1.run b.q_total A.2.2.2.2.1
  have hOnTot := isQueryBoundP_mono_pred (P := isKeyIndOnlineQuery)
    (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) A.1.run b.q_total A.2.2.2.2.1
  unfold runTransducer1 runSigFunVM sigWInit A_guarded; dsimp only
  simp only [bind_assoc, pure_bind]
  congr 1; funext vs
  exact runTransducer1_sigW_loop_eq targetOrd S b A.1.run vs 0 0
    (min b.q_on b.q_total) (min b.q_ro b.q_total)
    (isQueryBoundP_min A.2.2.2.2.2 hOnTot) (isQueryBoundP_min A.2.1 hRoTot)
    (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))

private theorem targetRAMWithin_tighten_Q {w n_in T Q_big Q_tight D : Nat}
    {f : Bytes → OracleComp (unifSpec + SigDdhW) (Bytes × Bytes)}
    (hBig : TargetRAMWithin SigDdhW w n_in sigDdhAnsBudget T Q_big D f)
    (hQB : ∀ pk : Bytes, (BitCodec.encode pk).length ≤ n_in →
      (f pk).IsQueryBoundP (fun q => q.isRight = true) Q_tight) :
    TargetRAMWithin SigDdhW w n_in sigDdhAnsBudget T Q_tight D f := by
  rcases hBig with ⟨Sp, r, p, dOut, hD, hRun⟩
  refine ⟨Sp, r, p, dOut, hD, fun pk hEnc => ?_⟩
  rcases hRun pk hEnc with ⟨⟨c₀, hLoad, hHalts⟩, hEq⟩
  refine ⟨⟨c₀, hLoad, ?_⟩, hEq⟩
  have hEvalEq :
      evalOracleRAM (spec := SigDdhW) w RAMMacros.none p dOut T pk =
      (fun res => match res with
        | some (out, _) => match BitCodec.decode out with | some (y, _) => y | none => dOut
        | none => dOut) <$>
      ramRunWithin (spec := SigDdhW) w RAMMacros.none p T T c₀ := by
    unfold evalOracleRAM ramRunPhase; rw [hLoad, map_eq_pure_bind]
    dsimp only; congr 1; funext res
    rcases res with _ | ⟨out, _⟩
    · rfl
    · cases hDec : BitCodec.decode (α := Bytes × Bytes) out with
      | none => simp only [hDec]
      | some y => simp only [hDec]
  have hMapQB :
      ((fun res => match res with
        | some (out, _) => match BitCodec.decode out with | some (y, _) => y | none => dOut
        | none => dOut) <$>
        simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
          (ramRunWithin (spec := SigDdhW) w RAMMacros.none p T T c₀)).IsQueryBoundP
        (fun q => q.isRight = true) Q_tight := by
    rw [← simulateQ_map, ← hEvalEq]
    unfold eqOnAnsAt at hEq; rw [hEq]
    exact isQueryBoundP_restrictAnsAt sigDdhAnsBudget (f pk) Q_tight (hQB pk hEnc)
  have hQ0 : c₀.queries = 0 := by
    dsimp only [ramLoad] at hLoad; split at hLoad
    · cases hLoad; rfl
    · nomatch hLoad
  exact ramRunHaltsAt_tighten_Q T c₀ Q_tight hHalts (isQueryBoundP_map_inv _ _ Q_tight hMapQB)
    (by simp only [hQ0, Nat.zero_add, Nat.le_refl])

private theorem sigFunVMAdv_ram_within
    (targetOrd : Nat) (S : Setup) (hS : SetupFits32 S)
    (b : QueryBudget) (w n T_A D_A : Nat)
    (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (n + 2 ^ 18)) (n + 2 ^ 18))
    (hDA : Fits w D_A) (A : BoundedAdv (KeyIndAdversary S) b)
    (hAdv : GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run) :
    GapSigNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A (n + 2 ^ 18)) (pqxdhDescH (2 ^ 27) D_A)
      (sigFunVMAdv targetOrd S b (A_guarded A)) := by
  set nIO := n + 2 ^ 18
  have hn : n ≤ nIO := Nat.le_add_right n _
  have hStepFit := sig_stepFit hWin hn (Nat.le_add_left _ n) hOK
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  set Q_eff := min b.q_total (M_off + M_on)
  let D := sigDriver1Spec targetOrd S b w n Q_eff
    (M_off * (sigWRoCost b nIO).steps + M_on * (sigWOnCost b nIO).steps)
    (M_off * (sigWRoCost b nIO).bulk + M_on * (sigWOnCost b nIO).bulk)
    (M_off * (sigWRoCost b nIO).q + M_on * (sigWOnCost b nIO).q)
    (M_off * (sigWRoCost b nIO).heap + M_on * (sigWOnCost b nIO).heap)
    hWin.1 hWin.2 hnMin hS hStepFit
  have ⟨hBootLt, hFitAddr, hTime, hDesc⟩ :=
    sig_driver1_bounds (targetOrd := targetOrd) hWin hnMin rfl hS hOK hDA hStepFit
  have hQC := queryCostWithin_split (ansBG := fun _ => n) A
    (sigWHandleCost_ro b nIO) (sigWHandleCost_on b nIO)
  have hHC : D.handleCost = sigWHandleCost b nIO := sigDriver1Spec_handleCost ..
  have hFitIn := fits_and_wordsFor_of_le_nIO hWin hOK (Nat.le_trans hnMin hn)
  have hTgtW :
      TargetRAMWithin SigDdhW w ramWireMin sigDdhAnsBudget
        (pqxdhTimeH S b b.q_ro T_A nIO) D.qB (pqxdhDescH (2 ^ 27) D_A)
        (runTransducer1 (sigWInit targetOrd S b) (sigWHandle targetOrd S b) sigWFinish A.1.run) :=
    funVM_linked1_targetRAMWithin (vmBase := 2 ^ (w - 4))
      (lawfulBitCodec_keyIndQuery S) lawfulBitCodec_bytesPair ([], []) D
      (gameAdvRAMWithin_tighten_Q A hAdv)
      (by rw [hHC]; exact hQC.1) (by rw [hHC]; exact hQC.2.1)
      (by rw [hHC]; exact hQC.2.2.1) (by rw [hHC]; exact hQC.2.2.2)
      hWin.1 hWin.2 (Nat.le_refl _) primSigDdhSpec_shortAnsAt_nonempty
      (fits_and_wordsFor_of_le_nIO hWin hOK hn).1 hFitIn.1 hFitIn.2 hDA hFitAddr hBootLt hTime
      (Nat.le_refl _) hDesc
  rw [show runTransducer1 (sigWInit targetOrd S b) (sigWHandle targetOrd S b) sigWFinish A.1.run =
        runSigFunVM primSigDdhOp sigSignOp ddhOp targetOrd S b (A_guarded A).1.run from
      funext (runTransducer1_sigW_eq_guarded targetOrd S b A)] at hTgtW
  exact gapSigNativeRAMWithin_of_targetRAMWithin
    (A := sigFunVMAdv targetOrd S b (A_guarded A))
    (targetRAMWithin_tighten_Q hTgtW
      (fun pk _ => runSigFunVM_queryBound_right targetOrd S b (A_guarded A) pk))
    (fun _ _ => rfl)

/-! ## Section 3: `GapSigEufCma` Invariance Under Response Guarding -/

private def sigFullImpl (P : Primitives) (sk : Bytes) :
    QueryImpl SigDdhSimSpec (StateT (List Bytes) ProbComp) :=
  let sigImpl : QueryImpl _root_.SignalPqxdh.sigOracleSpec (StateT (List Bytes) ProbComp) :=
    QueryImpl.mk fun | .sign m => do
      let r ← StateT.lift sampleRandom64
      modify (fun xs => m :: xs)
      pure (P.sigSign sk m r)
  let ddhImpl : QueryImpl _root_.SignalPqxdh.gapDhOracleSpec (StateT (List Bytes) ProbComp) :=
    QueryImpl.mk fun | (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  QueryImpl.liftTarget (StateT (List Bytes) ProbComp) (primBaseImpl P) + (sigImpl + ddhImpl)

private def gdhFullImpl (P : Primitives) : QueryImpl GdhSimSpec ProbComp :=
  let ddhImpl : QueryImpl _root_.SignalPqxdh.gapDhOracleSpec ProbComp :=
    QueryImpl.mk fun | (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  primBaseImpl P + ddhImpl

private theorem run_stateT_liftM {α : Type} (mx : ProbComp α) (logs : List Bytes) :
    ((liftM mx : StateT (List Bytes) ProbComp α)).run logs = (fun a => (a, logs)) <$> mx := by
  change (StateT.lift mx).run logs = _
  simp only [StateT.run_lift, map_eq_pure_bind]

private theorem sigFullImpl_inl (P : Primitives) (sk : Bytes) (pq : PrimBaseSpec.Domain)
    (logs : List Bytes) :
    (sigFullImpl P sk (.inl pq)).run logs = (fun a => (a, logs)) <$> primBaseImpl P pq := by
  unfold sigFullImpl
  simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, run_stateT_liftM]
  rfl

private theorem sigFullImpl_inr_inr (P : Primitives) (sk : Bytes) (X Y Z : Bytes)
    (logs : List Bytes) :
    (sigFullImpl P sk (.inr (.inr (X, Y, Z)))).run logs = pure (P.isValidDhTriple X Y Z, logs) := by
  unfold sigFullImpl
  simp only [QueryImpl.add_apply_inr, StateT.run_pure]

private theorem gdhFullImpl_inl (P : Primitives) (pq : PrimBaseSpec.Domain) :
    gdhFullImpl P (.inl pq) = primBaseImpl P pq := by
  unfold gdhFullImpl; simp only [QueryImpl.add_apply_inl]

private theorem gdhFullImpl_inr (P : Primitives) (X Y Z : Bytes) :
    gdhFullImpl P (.inr (X, Y, Z)) = pure (P.isValidDhTriple X Y Z) := by
  unfold gdhFullImpl; simp only [QueryImpl.add_apply_inr]

private theorem run_sigFull_embedGdh (P : Primitives) (sk : Bytes) {α : Type} :
    ∀ (mx : OracleComp GdhSimSpec α) (logs : List Bytes),
      (simulateQ (sigFullImpl P sk) (embedGdhSigDdh mx)).run logs =
      (fun a => (a, logs)) <$> simulateQ (gdhFullImpl P) mx
  | .pure _, _ => by simp [embedGdhSigDdh, simulateQ_pure, StateT.run_pure]
  | .queryBind (.inl pq) k, logs => by
    change (simulateQ (sigFullImpl P sk)
        (OracleComp.queryBind (spec := SigDdhSimSpec) (.inl pq) pure >>=
          fun u => embedGdhSigDdh (k u))).run logs = _
    simp only [simulateQ_bind, simulateQ_queryBind', simulateQ_pure, StateT.run_bind,
      sigFullImpl_inl, gdhFullImpl_inl, map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1; funext a
    simpa only [map_eq_pure_bind] using run_sigFull_embedGdh P sk (k a) logs
  | .queryBind (.inr (X, Y, Z)) k, logs => by
    change (simulateQ (sigFullImpl P sk)
        (OracleComp.queryBind (spec := SigDdhSimSpec) (.inr (.inr (X, Y, Z))) pure >>=
          fun b => embedGdhSigDdh (k b))).run logs = _
    simp only [simulateQ_bind, simulateQ_queryBind', simulateQ_pure, StateT.run_bind,
      sigFullImpl_inr_inr, gdhFullImpl_inr, map_eq_pure_bind, bind_assoc,
      pure_bind]
    simpa only [map_eq_pure_bind] using run_sigFull_embedGdh P sk (k (P.isValidDhTriple X Y Z)) logs

private theorem sim_gdhFull_embedPrimFg (P : Primitives) {α : Type} :
    ∀ (mx : OracleComp PrimBaseSpec α),
      simulateQ (gdhFullImpl P) (_root_.SignalPqxdh.Security.FgGapDh.embedPrim mx) =
      simulateQ (primBaseImpl P) mx
  | .pure _ => by simp [_root_.SignalPqxdh.Security.FgGapDh.embedPrim, simulateQ_pure]
  | .queryBind pq k => by
    change simulateQ (gdhFullImpl P)
      (OracleComp.queryBind (spec := GdhSimSpec) (.inl pq) pure >>=
        fun u => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (k u)) = _
    simp only [simulateQ_bind, simulateQ_queryBind', simulateQ_pure, bind_pure,
      gdhFullImpl, QueryImpl.add_apply_inl]
    congr 1; funext u; exact sim_gdhFull_embedPrimFg P (k u)

private theorem sim_primBase_embedUnif (P : Primitives) {α : Type} :
    ∀ (mx : ProbComp α), simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.embedUnif mx) = mx
  | .pure _ => by simp [_root_.SignalPqxdh.Security.embedUnif, simulateQ_pure]
  | .queryBind u k => by
    change simulateQ (primBaseImpl P)
      (OracleComp.queryBind (spec := PrimBaseSpec) (.inl u) pure >>=
        fun v => _root_.SignalPqxdh.Security.embedUnif (k v)) = _
    simp only [simulateQ_bind, simulateQ_queryBind', simulateQ_pure, primBaseImpl,
      QueryImpl.add_apply_inl]
    change (OracleComp.queryBind u pure >>=
      fun v => simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.embedUnif (k v))) =
      OracleComp.queryBind u k
    rw [queryBind_eq_query_bind]
    change (OracleComp.queryBind u pure >>= _) = (OracleComp.queryBind u pure >>= k)
    congr 1; funext v; exact sim_primBase_embedUnif P (k v)

private theorem sim_primBase_embedUnifFg (P : Primitives) {α : Type} :
    ∀ (mx : ProbComp α),
      simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.FgGapDh.embedUnif mx) = mx
  | .pure _ => by simp [_root_.SignalPqxdh.Security.FgGapDh.embedUnif, simulateQ_pure]
  | .queryBind u k => by
    change simulateQ (primBaseImpl P)
      (OracleComp.queryBind (spec := PrimBaseSpec) (.inl u) pure >>=
        fun v => _root_.SignalPqxdh.Security.FgGapDh.embedUnif (k v)) = _
    simp only [simulateQ_bind, simulateQ_queryBind', simulateQ_pure, primBaseImpl,
      QueryImpl.add_apply_inl]
    change (OracleComp.queryBind u pure >>=
      fun v => simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.FgGapDh.embedUnif (k v))) =
      OracleComp.queryBind u k
    rw [queryBind_eq_query_bind]
    change (OracleComp.queryBind u pure >>= _) = (OracleComp.queryBind u pure >>= k)
    congr 1; funext v; exact sim_primBase_embedUnifFg P (k v)

private theorem sim_gdhFull_unifGdh (P : Primitives) {α : Type} (mx : ProbComp α) :
    simulateQ (gdhFullImpl P) (unifGdh mx) = mx := by
  unfold unifGdh; rw [sim_gdhFull_embedPrimFg]; exact sim_primBase_embedUnifFg P mx

private theorem sim_gdhFull_primGdhQ (P : Primitives) (q : _root_.SignalPqxdh.PrimQuery) :
    simulateQ (gdhFullImpl P) (primGdhQ q) = primImpl P q := by
  change simulateQ (gdhFullImpl P) (OracleComp.queryBind (spec := GdhSimSpec) (.inl (.inr q)) pure) = _
  simp only [simulateQ_queryBind', simulateQ_pure, bind_pure, gdhFullImpl, QueryImpl.add_apply_inl,
    primBaseImpl, QueryImpl.add_apply_inr]

private theorem sim_gdhFull_primGdhQ_kemEncaps (P : Primitives) (pk coins : Bytes) :
    simulateQ (α := Option (Bytes × Bytes)) (gdhFullImpl P) (primGdhQ (.kemEncaps pk coins)) =
      pure (P.kemEncaps pk coins) := sim_gdhFull_primGdhQ P (.kemEncaps pk coins)

private theorem sim_gdhFull_primGdhQ_x25519Base (P : Primitives) (sk : Bytes) :
    simulateQ (α := Bytes) (gdhFullImpl P) (primGdhQ (.x25519Base sk)) =
      pure (P.x25519Base sk) := sim_gdhFull_primGdhQ P (.x25519Base sk)

private theorem sim_gdhFull_primGdhQ_sigPkGen (P : Primitives) (sk : Bytes) :
    simulateQ (α := Bytes) (gdhFullImpl P) (primGdhQ (.sigPkGen sk)) =
      pure (P.sigPkGen sk) := sim_gdhFull_primGdhQ P (.sigPkGen sk)

private theorem sim_gdhFull_primGdhQ_sigSign (P : Primitives) (sk msg r : Bytes) :
    simulateQ (α := Bytes) (gdhFullImpl P) (primGdhQ (.sigSign sk msg r)) =
      pure (P.sigSign sk msg r) := sim_gdhFull_primGdhQ P (.sigSign sk msg r)

private theorem sim_gdhFull_primGdhQ_kemKeyGen (P : Primitives) (seed : Bytes) :
    simulateQ (α := Bytes × Bytes) (gdhFullImpl P) (primGdhQ (.kemKeyGen seed)) =
      pure (P.kemKeyGen seed) := sim_gdhFull_primGdhQ P (.kemKeyGen seed)

private theorem run_sigFull_unifSigDdh (P : Primitives) (sk : Bytes) {α : Type}
    (mx : ProbComp α) (logs : List Bytes) :
    (simulateQ (sigFullImpl P sk) (unifSigDdh mx)).run logs = (fun a => (a, logs)) <$> mx := by
  have hEmbed : ∀ (my : OracleComp PrimBaseSpec α),
      (simulateQ (sigFullImpl P sk) (embedPrim my)).run logs =
      (fun a => (a, logs)) <$> simulateQ (primBaseImpl P) my := by
    intro my; induction my with
    | pure _ => simp [embedPrim, simulateQ_pure, StateT.run_pure]
    | queryBind pq k ih =>
      change (simulateQ (sigFullImpl P sk)
        (OracleComp.queryBind (spec := SigDdhSimSpec) (.inl pq) pure >>=
          fun u => embedPrim (k u))).run logs = _
      simp only [simulateQ_bind, simulateQ_queryBind', simulateQ_pure, StateT.run_bind,
        sigFullImpl_inl, map_eq_pure_bind, bind_assoc, pure_bind]
      congr 1; funext u
      simpa only [map_eq_pure_bind] using ih u
  unfold unifSigDdh; rw [hEmbed, sim_primBase_embedUnif]

private theorem run_sigFull_primSigDdhQ (P : Primitives) (sk : Bytes)
    (q : _root_.SignalPqxdh.PrimQuery) (logs : List Bytes) :
    (simulateQ (sigFullImpl P sk) (primSigDdhQ q)).run logs = (fun a => (a, logs)) <$> primImpl P q := by
  change (simulateQ (sigFullImpl P sk) (OracleComp.queryBind (spec := SigDdhSimSpec) (.inl (.inr q)) pure)).run logs = _
  simp only [simulateQ_queryBind', simulateQ_pure, StateT.run_bind, StateT.run_pure,
    sigFullImpl_inl, primBaseImpl, QueryImpl.add_apply_inr, map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

private theorem run_sigFull_primSigDdhQ_x25519Base (P : Primitives) (sk s : Bytes)
    (logs : List Bytes) :
    (simulateQ (α := Bytes) (sigFullImpl P sk) (primSigDdhQ (.x25519Base s))).run logs =
      pure (P.x25519Base s, logs) := by
  rw [run_sigFull_primSigDdhQ]; simp only [primImpl, map_pure]

private theorem run_sigFull_primSigDdhQ_kemKeyGen (P : Primitives) (sk seed : Bytes)
    (logs : List Bytes) :
    (simulateQ (α := Bytes × Bytes) (sigFullImpl P sk) (primSigDdhQ (.kemKeyGen seed))).run logs =
      pure (P.kemKeyGen seed, logs) := by
  rw [run_sigFull_primSigDdhQ]; simp only [primImpl, map_pure]

private theorem run_sigFull_sigChalQ (P : Primitives) (sk : Bytes) (m : Bytes) (logs : List Bytes) :
    (simulateQ (sigFullImpl P sk) (sigChalQ m)).run logs =
      (fun r => (P.sigSign sk m r, m :: logs)) <$> sampleRandom64 := by
  change (simulateQ (sigFullImpl P sk) (OracleComp.queryBind (spec := SigDdhSimSpec) (.inr (.inl (.sign m))) pure)).run logs = _
  simp only [simulateQ_queryBind', simulateQ_pure, sigFullImpl, QueryImpl.add_apply_inr,
    QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_lift, StateT.run_modify,
    StateT.run_pure, map_eq_pure_bind, bind_assoc, pure_bind]

private theorem mem_support_findMGdh_some {α : Type} (impl : QueryImpl GdhSimSpec ProbComp)
    (p : α → OracleComp GdhSimSpec Bool) :
    ∀ (L : List α) {e : α}, some e ∈ support (simulateQ impl (findMGdh p L)) → e ∈ L
  | [], _, h => by simp [findMGdh] at h
  | x :: xs, _, h => by
    simp only [findMGdh, simulateQ_bind] at h
    rcases (mem_support_bind_iff _ _ _).mp h with ⟨b, _, hb⟩
    cases b with
    | true =>
      simp only [↓reduceIte, simulateQ_pure, mem_support_pure_iff, Option.some.injEq] at hb
      subst hb; exact List.mem_cons_self
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      exact List.mem_cons_of_mem x (mem_support_findMGdh_some impl p xs hb)

private theorem mem_support_findMPrimFg_some {α : Type} (impl : QueryImpl PrimBaseSpec ProbComp)
    (p : α → OracleComp PrimBaseSpec Bool) :
    ∀ (L : List α) {e : α},
      some e ∈ support (simulateQ impl (_root_.SignalPqxdh.Security.FgGapDh.findMPrim p L)) → e ∈ L
  | [], _, h => by simp [_root_.SignalPqxdh.Security.FgGapDh.findMPrim] at h
  | x :: xs, _, h => by
    simp only [_root_.SignalPqxdh.Security.FgGapDh.findMPrim, simulateQ_bind] at h
    rcases (mem_support_bind_iff _ _ _).mp h with ⟨b, _, hb⟩
    cases b with
    | true =>
      simp only [↓reduceIte, simulateQ_pure, mem_support_pure_iff, Option.some.injEq] at hb
      subst hb; exact List.mem_cons_self
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      exact List.mem_cons_of_mem x (mem_support_findMPrimFg_some impl p xs hb)

private theorem fgPatch_support_inv (P : Primitives) (maxLen : Nat)
    (pos1 pos2 pos3 : _root_.SignalPqxdh.Security.FgGapDh.FgPoS)
    (pos4? : Option _root_.SignalPqxdh.Security.FgGapDh.FgPoS) (ss : Bytes)
    {fgL : List FgPatchEntry} (hL : ∀ e ∈ fgL, drKeyByteSum e.dk = 96)
    {dk : DRKey} {fgL' : List FgPatchEntry}
    (hMem : (dk, fgL') ∈ support (simulateQ (gdhFullImpl P) (fgPatch maxLen pos1 pos2 pos3 pos4? ss fgL))) :
    drKeyByteSum dk = 96 ∧ ∀ e ∈ fgL', drKeyByteSum e.dk = 96 := by
  unfold fgPatch at hMem; simp only [simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨found, hFound, hRest⟩
  cases found with
  | some e =>
    simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hRest
    rcases hRest with ⟨rfl, rfl⟩
    exact ⟨hL e (List.mem_of_mem_take (mem_support_findMGdh_some _ _ _ hFound)), hL⟩
  | none =>
    simp only [simulateQ_bind, sim_gdhFull_unifGdh, simulateQ_pure] at hRest
    rcases (mem_support_bind_iff _ _ _).mp hRest with ⟨dk0, hDk0, hEq⟩
    simp only [mem_support_pure_iff, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    have h96 := sampleDRKey96_byteSum_of_mem_support hDk0
    exact ⟨h96, fun e he => (List.mem_cons.mp he).elim (· ▸ h96) (hL e)⟩

private theorem chooseInitPartnerDrKeyRandGdh_support (P : Primitives) {S : Setup}
    {rs : List (_root_.SignalPqxdh.KeyIndRespEntry S)} (hRs : ∀ r ∈ rs, drKeyByteSum r.drKeyRand = 96)
    (s : _root_.SignalPqxdh.KeyIndInitiatorEntry S) {dk : DRKey}
    (hMem : dk ∈ support (simulateQ (gdhFullImpl P) (chooseInitPartnerDrKeyRandGdh rs s))) :
    drKeyByteSum dk = 96 := by
  unfold chooseInitPartnerDrKeyRandGdh at hMem
  simp only [simulateQ_bind, sim_gdhFull_embedPrimFg] at hMem
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨found, hFound, hRest⟩
  cases found with
  | some r =>
    simp only [simulateQ_pure, mem_support_pure_iff] at hRest; subst hRest
    exact hRs r (List.mem_of_mem_take (mem_support_findMPrimFg_some _ _ _ hFound))
  | none =>
    rw [sim_gdhFull_unifGdh] at hRest; exact sampleDRKey96_byteSum_of_mem_support hRest

private theorem choosePartnerDrKeyRandGdh_support (P : Primitives) {S : Setup}
    {ss : List (_root_.SignalPqxdh.KeyIndInitiatorEntry S)} (hSs : ∀ e ∈ ss, drKeyByteSum e.drKeyRand = 96)
    (r : _root_.SignalPqxdh.KeyIndRespEntry S) {dk : DRKey}
    (hMem : dk ∈ support (simulateQ (gdhFullImpl P) (choosePartnerDrKeyRandGdh ss r))) :
    drKeyByteSum dk = 96 := by
  unfold choosePartnerDrKeyRandGdh at hMem
  simp only [simulateQ_bind, sim_gdhFull_embedPrimFg] at hMem
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨found, hFound, hRest⟩
  cases found with
  | some e =>
    simp only [simulateQ_pure, mem_support_pure_iff] at hRest; subst hRest
    exact hSs e (List.mem_of_mem_take (mem_support_findMPrimFg_some _ _ _ hFound))
  | none =>
    rw [sim_gdhFull_unifGdh] at hRest; exact sampleDRKey96_byteSum_of_mem_support hRest

private structure FgStateLenInv {S : Setup} (fg : FgKeyIndSimState S) : Prop where
  principals : ∀ p ∈ fg.base.principals,
    p.2.secIKA0.length ≤ 32 ∧ p.2.secIKAsign.length ≤ 32 ∧
      p.2.ikAPk.length = 32 ∧ p.2.ikSignPk.length = 32
  spkBundles : ∀ p ∈ fg.base.spkBundles, p.2.spkSk.length ≤ 32
  sessions : ∀ e ∈ fg.base.sessions, drKeyByteSum e.drKeyReal = 96 ∧ drKeyByteSum e.drKeyRand = 96
  respSessions : ∀ r ∈ fg.base.respSessions,
    drKeyByteSum r.drKeyReal = 96 ∧ drKeyByteSum r.drKeyRand = 96
  fgL : ∀ e ∈ fg.fgL, drKeyByteSum e.dk = 96
  rawRoCache : ∀ p ∈ fg.rawRoCache, drKeyByteSum p.2 = 96

private structure SigStateLenInv {S : Setup} (st : Sig1KeyActiveSimState S) : Prop where
  targetPk_len : st.inner.targetPk.length = 32
  fg : FgStateLenInv st.inner.fg

private theorem fg_pure_none {P : Primitives} {S : Setup} {fg fg' : FgKeyIndSimState S}
    {r : KeyIndResponse} (hInv : FgStateLenInv fg)
    (h : (r, fg') ∈ support (simulateQ (gdhFullImpl P) (pure (.noneResp, fg)))) :
    respFitsGuard r = true ∧ FgStateLenInv fg' := by
  simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, hInv⟩

private theorem respFitsGuard_corr_le {a b : Bytes} (ha : a.length ≤ 32) (hb : b.length ≤ 32) :
    respFitsGuard (.corrResp a b) = true :=
  decide_eq_true (Nat.le_trans (Nat.add_le_add ha hb) (by decide : 32 + 32 ≤ shcrRespByteCap))

private theorem respFitsGuard_spkSk_le {sk : Bytes} (h : sk.length ≤ 32) :
    respFitsGuard (.spkSkResp sk) = true :=
  decide_eq_true (Nat.le_trans h (by decide : 32 ≤ shcrRespByteCap))

private theorem respFitsGuard_hdr_le {hdr : HandshakeHdr} (h : hdrByteSum hdr ≤ 1632) :
    respFitsGuard (.hdrResp hdr) = true :=
  decide_eq_true (Nat.le_trans h (by decide : 1632 ≤ shcrRespByteCap))

private theorem respFitsGuard_initUnfresh_le {dk : DRKey} {hdr : HandshakeHdr}
    (hk : drKeyByteSum dk = 96) (hh : hdrByteSum hdr ≤ 1632) :
    respFitsGuard (.initUnfreshResp dk hdr) = true := by
  unfold respFitsGuard; dsimp only; rw [hk]
  exact decide_eq_true (Nat.le_trans (Nat.add_le_add_left hh 96) (by decide : 96 + 1632 ≤ shcrRespByteCap))

private theorem fgRunInitiateGdh_support_inv {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {S : Setup} (maxLen : Nat) (sid : _root_.SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) {fg : FgKeyIndSimState S} (hInv : FgStateLenInv fg)
    {r : KeyIndResponse} {fg' : FgKeyIndSimState S}
    (hMem : (r, fg') ∈ support (simulateQ (gdhFullImpl P)
      (fgRunInitiateGdh false S.N_send_tot S maxLen [] sid u bundle fg))) :
    respFitsGuard r = true ∧ FgStateLenInv fg' := by
  unfold fgRunInitiateGdh at hMem
  split at hMem
  · exact fg_pure_none hInv hMem
  · split at hMem
    · rename_i idx uEntry hFind
      have hU := hInv.principals (idx, uEntry) (List.mem_of_find?_eq_some hFind)
      simp only [simulateQ_bind] at hMem
      rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨bOk, _, hMem⟩
      split at hMem
      · exact fg_pure_none hInv hMem
      · simp only [simulateQ_bind, sim_gdhFull_unifGdh] at hMem
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
        split at hMem
        · exact fg_pure_none hInv hMem
        · simp only [simulateQ_bind, sim_gdhFull_primGdhQ_kemEncaps] at hMem
          rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨encRes, hEnc, hMem⟩
          cases encRes with
          | none => exact fg_pure_none hInv hMem
          | some ssCt =>
            rcases ssCt with ⟨ss, kemCt⟩
            simp only [mem_support_pure_iff] at hEnc
            have hCtLen : kemCt.length = 1568 := (hP.kemEncaps_len _ _ ss kemCt hEnc.symm).2
            dsimp only at hMem
            simp only [simulateQ_bind, sim_gdhFull_primGdhQ_x25519Base] at hMem
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨ekAPkRaw, hEkPk, hMem⟩
            simp only [mem_support_pure_iff] at hEkPk
            have hEkRawLen : ekAPkRaw.length = 32 := hEkPk ▸ hP.x25519Base_len _
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos1, _, hMem⟩
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos2, _, hMem⟩
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos3, _, hMem⟩
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos4?, _, hMem⟩
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨⟨drKeyReal, fgL'⟩, hPatch, hMem⟩
            have ⟨hReal96, hFgL'⟩ := fgPatch_support_inv P maxLen pos1 pos2 pos3 pos4? ss hInv.fgL hPatch
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨⟨_, _, _⟩, _, hMem⟩
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨drKeyRand, hRand, hMem⟩
            have hRand96 := chooseInitPartnerDrKeyRandGdh_support P (fun x hx => (hInv.respSessions x hx).2) _ hRand
            rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨honOpt, _, hMem⟩
            have hHdrLe : ∀ (c : Bool), uEntry.ikAPk.length +
                (if c = true then ([] : Bytes) else ekAPkRaw).length + kemCt.length ≤ 1632 := by
              intro c
              have hEkLe : (if c = true then ([] : Bytes) else ekAPkRaw).length ≤ 32 := by
                cases c <;> simp [hEkRawLen]
              rw [hU.2.2.1, hCtLen]
              exact Nat.add_le_add_right (Nat.add_le_add_left hEkLe 32) 1568
            cases honOpt <;>
            · simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem
              rcases hMem with ⟨rfl, rfl⟩
              refine ⟨?_, hInv.principals, hInv.spkBundles, ?_, hInv.respSessions, hFgL', hInv.rawRoCache⟩
              · first | exact respFitsGuard_hdr_le (hHdrLe _) | exact respFitsGuard_initUnfresh_le hReal96 (hHdrLe _)
              · intro e he
                exact (List.mem_cons.mp he).elim (· ▸ ⟨hReal96, hRand96⟩) (hInv.sessions e)
    · exact fg_pure_none hInv hMem

private theorem fgRunAcceptOPKGdh_support_inv (P : Primitives)
    {S : Setup} (maxLen : Nat) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : HandshakeHdr) {fg : FgKeyIndSimState S} (hInv : FgStateLenInv fg)
    {r : KeyIndResponse} {fg' : FgKeyIndSimState S}
    (hMem : (r, fg') ∈ support (simulateQ (gdhFullImpl P) (fgRunAcceptOPKGdh S maxLen k j o hdr fg))) :
    respFitsGuard r = true ∧ FgStateLenInv fg' := by
  unfold fgRunAcceptOPKGdh at hMem
  split at hMem; · exact fg_pure_none hInv hMem
  split at hMem; · exact fg_pure_none hInv hMem
  simp only [simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  split at hMem; · exact fg_pure_none hInv hMem
  split at hMem; swap; · exact fg_pure_none hInv hMem
  split at hMem; swap; · exact fg_pure_none hInv hMem
  split at hMem; swap; · exact fg_pure_none hInv hMem
  split at hMem; · exact fg_pure_none hInv hMem
  simp only [simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨ss?, _, hMem⟩
  split at hMem; · exact fg_pure_none hInv hMem
  cases ss? with
  | none => exact fg_pure_none hInv hMem
  | some ss =>
    simp only [simulateQ_bind] at hMem
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos1, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos2, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos3, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos4, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨⟨drKey, fgL'⟩, hPatch, hMem⟩
    have ⟨hDk96, hFgL'⟩ := fgPatch_support_inv P maxLen pos1 pos2 pos3 (some pos4) ss hInv.fgL hPatch
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨honOpt, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨drKeyRand, hRand, hMem⟩
    have hRand96 := choosePartnerDrKeyRandGdh_support P (fun e he => (hInv.sessions e he).2) _ hRand
    cases honOpt <;>
    · simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      refine ⟨?_, hInv.principals, hInv.spkBundles, hInv.sessions, ?_, hFgL', hInv.rawRoCache⟩
      · first | rfl | exact respFitsGuard_drKey hDk96
      · intro x hx; exact (List.mem_cons.mp hx).elim (· ▸ ⟨hDk96, hRand96⟩) (hInv.respSessions x)

private theorem fgRunAcceptNoOPKGdh_support_inv (P : Primitives)
    {S : Setup} (maxLen : Nat) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : HandshakeHdr) {fg : FgKeyIndSimState S} (hInv : FgStateLenInv fg)
    {r : KeyIndResponse} {fg' : FgKeyIndSimState S}
    (hMem : (r, fg') ∈ support (simulateQ (gdhFullImpl P) (fgRunAcceptNoOPKGdh S maxLen k j l hdr fg))) :
    respFitsGuard r = true ∧ FgStateLenInv fg' := by
  unfold fgRunAcceptNoOPKGdh at hMem
  split at hMem; · exact fg_pure_none hInv hMem
  split at hMem; · exact fg_pure_none hInv hMem
  simp only [simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  split at hMem; · exact fg_pure_none hInv hMem
  split at hMem; swap; · exact fg_pure_none hInv hMem
  split at hMem; swap; · exact fg_pure_none hInv hMem
  simp only [simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
  rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨ss?, _, hMem⟩
  split at hMem; · exact fg_pure_none hInv hMem
  cases ss? with
  | none => exact fg_pure_none hInv hMem
  | some ss =>
    simp only [simulateQ_bind] at hMem
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos1, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos2, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos3, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨⟨drKey, fgL'⟩, hPatch, hMem⟩
    have ⟨hDk96, hFgL'⟩ := fgPatch_support_inv P maxLen pos1 pos2 pos3 none ss hInv.fgL hPatch
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨honOpt, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨drKeyRand, hRand, hMem⟩
    have hRand96 := choosePartnerDrKeyRandGdh_support P (fun e he => (hInv.sessions e he).2) _ hRand
    cases honOpt <;>
    · simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      refine ⟨?_, hInv.principals, hInv.spkBundles, hInv.sessions, ?_, hFgL', hInv.rawRoCache⟩
      · first | rfl | exact respFitsGuard_drKey hDk96
      · intro x hx; exact (List.mem_cons.mp hx).elim (· ▸ ⟨hDk96, hRand96⟩) (hInv.respSessions x)

private theorem fgKeyIndStep_support_inv {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {S : Setup} (maxLen : Nat) {V : Bytes} (hV : V.length = 32)
    (gq : KeyIndQuery S) {fg : FgKeyIndSimState S} (hInv : FgStateLenInv fg)
    {r : KeyIndResponse} {fg' : FgKeyIndSimState S}
    (hMem : (r, fg') ∈ support (simulateQ (gdhFullImpl P)
      (fgKeyIndStep false S.N_send_tot S.N_spk_tot S maxLen [] V gq fg))) :
    respFitsGuard r = true ∧ FgStateLenInv fg' := by
  cases gq with
  | initPrin u =>
    unfold fgKeyIndStep at hMem; dsimp only at hMem; split at hMem; · exact fg_pure_none hInv hMem
    simp only [simulateQ_bind, sim_gdhFull_unifGdh, simulateQ_pure] at hMem
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨sk0, hSk0, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pk0, hPk0, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨skS, hSkS, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pkS, hPkS, hMem⟩
    simp only [sim_gdhFull_primGdhQ_x25519Base, sim_gdhFull_primGdhQ_sigPkGen,
      mem_support_pure_iff, Prod.mk.injEq] at hPk0 hPkS hMem
    rcases hMem with ⟨rfl, rfl⟩
    have hPk0L : pk0.length = 32 := hPk0 ▸ hP.x25519Base_len _
    have hPkSL : pkS.length = 32 := hPkS ▸ hP.sigPkGen_eq_x25519Base ▸ hP.x25519Base_len _
    refine ⟨respFitsGuard_initPrin (by simpa using hPk0L) hPkSL,
      ?_, hInv.spkBundles, hInv.sessions, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩
    intro p hp
    exact (List.mem_cons.mp hp).elim
      (· ▸ ⟨by simpa using Nat.le_of_eq (sampleBytes32_length_of_mem_support hSk0),
        Nat.le_of_eq (sampleBytes32_length_of_mem_support hSkS), by simpa using hPk0L, hPkSL⟩)
      (hInv.principals p)
  | corruptIK u =>
    simp only [fgKeyIndStep] at hMem
    split at hMem; · exact fg_pure_none hInv hMem
    rename_i idx entry hFind
    simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩
    have hE := hInv.principals (idx, entry) (List.mem_of_find?_eq_some hFind)
    refine ⟨respFitsGuard_corr_le hE.1 hE.2.1,
      ?_, hInv.spkBundles, hInv.sessions, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩
    intro q hq; rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    have hX := hInv.principals x hx; split_ifs <;> exact hX
  | genSPK u j =>
    unfold fgKeyIndStep at hMem; dsimp only at hMem; split at hMem; · exact fg_pure_none hInv hMem
    split at hMem; swap; · exact fg_pure_none hInv hMem
    rename_i idx uEntry hFind
    have hU := hInv.principals (idx, uEntry) (List.mem_of_find?_eq_some hFind)
    simp only [simulateQ_bind, sim_gdhFull_unifGdh, simulateQ_pure] at hMem
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨spkSkRaw, hSkRaw, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨spkPkRaw, hPkRaw, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨spkSig, hSpkSig, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨seedKem, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨⟨pqPk, pqSk⟩, hKem, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pqSig, hPqSig, hMem⟩
    simp only [sim_gdhFull_primGdhQ_x25519Base, sim_gdhFull_primGdhQ_sigSign,
      sim_gdhFull_primGdhQ_kemKeyGen, mem_support_pure_iff, Prod.mk.injEq] at hPkRaw hSpkSig hKem hPqSig hMem
    rcases hMem with ⟨rfl, rfl⟩
    have hSpkPkL : (if (_root_.SignalPqxdh.Security.FgGapDh.spkBundleFlatIdx S u j == S.N_spk_tot) = true
        then V else spkPkRaw).length = 32 := by
      split_ifs <;> [exact hV; exact hPkRaw ▸ hP.x25519Base_len _]
    have hSpkSkL : (if (_root_.SignalPqxdh.Security.FgGapDh.spkBundleFlatIdx S u j == S.N_spk_tot) = true
        then [] else spkSkRaw).length ≤ 32 := by
      split_ifs <;> [exact Nat.zero_le 32; exact Nat.le_of_eq (sampleBytes32_length_of_mem_support hSkRaw)]
    have hPqPkL : pqPk.length = kyberPkLen := by
      have hEq : pqPk = (P.kemKeyGen seedKem).1 := congrArg Prod.fst hKem
      rw [hEq]; exact (hP.kemKeyGen_valid seedKem).1
    refine ⟨respFitsGuard_bundle hU.2.2.1 hSpkPkL (hSpkSig ▸ sigSign_length_eq_64 hP _ _ _)
      (Or.inl rfl) hPqPkL (hPqSig ▸ sigSign_length_eq_64 hP _ _ _),
      hInv.principals, ?_, hInv.sessions, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩
    intro q hq; exact (List.mem_cons.mp hq).elim (· ▸ hSpkSkL) (hInv.spkBundles q)
  | genOPK u j o =>
    unfold fgKeyIndStep at hMem; dsimp only at hMem; split at hMem; · exact fg_pure_none hInv hMem
    simp only [simulateQ_bind, sim_gdhFull_unifGdh, simulateQ_pure] at hMem
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨opkPk, hOpkPk, hMem⟩
    simp only [sim_gdhFull_primGdhQ_x25519Base, mem_support_pure_iff, Prod.mk.injEq] at hOpkPk hMem; rcases hMem with ⟨rfl, rfl⟩
    exact ⟨respFitsGuard_pk (hOpkPk ▸ hP.x25519Base_len _),
      hInv.principals, hInv.spkBundles, hInv.sessions, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩
  | initiateOPK u i bundle =>
    unfold fgKeyIndStep at hMem; dsimp only at hMem; split at hMem; · exact fg_pure_none hInv hMem
    exact fgRunInitiateGdh_support_inv hP maxLen (.sendOPK u i) u bundle hInv hMem
  | initiateNoOPK u i bundle =>
    unfold fgKeyIndStep at hMem; dsimp only at hMem; split at hMem; · exact fg_pure_none hInv hMem
    exact fgRunInitiateGdh_support_inv hP maxLen (.sendNoOPK u i) u bundle hInv hMem
  | acceptOPK k j o hdr => exact fgRunAcceptOPKGdh_support_inv P maxLen k j o hdr hInv hMem
  | acceptNoOPK k j l hdr => exact fgRunAcceptNoOPKGdh_support_inv P maxLen k j l hdr hInv hMem
  | testSession sid =>
    unfold fgKeyIndStep at hMem; dsimp only at hMem; split at hMem; · exact fg_pure_none hInv hMem
    split at hMem
    · rename_i e hS1
      simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
      have hE := hInv.sessions e (List.mem_of_find?_eq_some hS1)
      refine ⟨respFitsGuard_drKey (by split_ifs <;> [exact hE.1; exact hE.2]),
        hInv.principals, hInv.spkBundles, ?_, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩
      intro s hs; rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
      have hX := hInv.sessions x hx; split_ifs <;> exact hX
    · split at hMem; · exact fg_pure_none hInv hMem
      rename_i re hR1
      simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
      have hR := hInv.respSessions re (List.mem_of_find?_eq_some hR1)
      refine ⟨respFitsGuard_drKey (by split_ifs <;> [exact hR.1; exact hR.2]),
        hInv.principals, hInv.spkBundles, hInv.sessions, ?_, hInv.fgL, hInv.rawRoCache⟩
      intro s hs; rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
      have hX := hInv.respSessions x hx; split_ifs <;> exact hX
  | revealSessionKey sid =>
    unfold fgKeyIndStep at hMem; dsimp only at hMem
    split at hMem
    · rename_i e hS1
      split at hMem; · exact fg_pure_none hInv hMem
      simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
      refine ⟨respFitsGuard_drKey (hInv.sessions e (List.mem_of_find?_eq_some hS1)).1,
        hInv.principals, hInv.spkBundles, ?_, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩
      intro s hs; rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
      have hX := hInv.sessions x hx; split_ifs <;> exact hX
    · split at hMem; · exact fg_pure_none hInv hMem
      rename_i re hR1
      split at hMem; · exact fg_pure_none hInv hMem
      simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
      refine ⟨respFitsGuard_drKey (hInv.respSessions re (List.mem_of_find?_eq_some hR1)).1,
        hInv.principals, hInv.spkBundles, hInv.sessions, ?_, hInv.fgL, hInv.rawRoCache⟩
      intro s hs; rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
      have hX := hInv.respSessions x hx; split_ifs <;> exact hX
  | roQuery secrets =>
    unfold fgKeyIndStep fgRoQueryGdh at hMem; dsimp only at hMem
    split at hMem
    · rename_i dh1 dh2 dh3 dh4? ss _
      simp only [simulateQ_bind] at hMem
      rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos1, _, hMem⟩
      rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos2, _, hMem⟩
      rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos3, _, hMem⟩
      cases dh4? with
      | none =>
        simp only [simulateQ_pure, pure_bind, simulateQ_bind] at hMem
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨⟨dk, fgL'⟩, hPatch, hMem⟩
        simp only [mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
        have ⟨hDk96, hFgL'⟩ := fgPatch_support_inv P maxLen pos1 pos2 pos3 none ss hInv.fgL hPatch
        exact ⟨respFitsGuard_drKey hDk96,
          hInv.principals, hInv.spkBundles, hInv.sessions, hInv.respSessions, hFgL', hInv.rawRoCache⟩
      | some dh4 =>
        simp only [map_eq_pure_bind, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] at hMem
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pos4, _, hMem⟩
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨⟨dk, fgL'⟩, hPatch, hMem⟩
        simp only [mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
        have ⟨hDk96, hFgL'⟩ := fgPatch_support_inv P maxLen pos1 pos2 pos3 (some pos4) ss hInv.fgL hPatch
        exact ⟨respFitsGuard_drKey hDk96,
          hInv.principals, hInv.spkBundles, hInv.sessions, hInv.respSessions, hFgL', hInv.rawRoCache⟩
    · split at hMem
      · rename_i s0 dk hCache
        simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
        exact ⟨respFitsGuard_drKey (hInv.rawRoCache (s0, dk) (List.mem_of_find?_eq_some hCache)),
          hInv.principals, hInv.spkBundles, hInv.sessions, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩
      · simp only [simulateQ_bind, sim_gdhFull_unifGdh, simulateQ_pure] at hMem
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨dk, hDk, hMem⟩
        simp only [mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
        have hDk96 := sampleDRKey96_byteSum_of_mem_support hDk
        exact ⟨respFitsGuard_drKey hDk96,
          hInv.principals, hInv.spkBundles, hInv.sessions, hInv.respSessions, hInv.fgL,
          fun q hq => (List.mem_cons.mp hq).elim (· ▸ hDk96) (hInv.rawRoCache q)⟩
  | revealDhSecrets => exact fg_pure_none hInv hMem
  | revealSpkSk u j =>
    simp only [fgKeyIndStep] at hMem; split at hMem; · exact fg_pure_none hInv hMem
    rename_i idx bEntry hFind
    simp only [simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
    refine ⟨respFitsGuard_spkSk_le (hInv.spkBundles (idx, bEntry) (List.mem_of_find?_eq_some hFind)),
      hInv.principals, ?_, hInv.sessions, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩
    intro q hq; rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    have hX := hInv.spkBundles x hx; split_ifs <;> exact hX
  | registerKey sk =>
    unfold fgKeyIndStep at hMem; dsimp only at hMem; split at hMem; · exact fg_pure_none hInv hMem
    simp only [simulateQ_bind, simulateQ_pure] at hMem
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨pk, hPk, hMem⟩
    rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
    simp only [sim_gdhFull_primGdhQ_x25519Base, mem_support_pure_iff, Prod.mk.injEq] at hPk hMem; rcases hMem with ⟨rfl, rfl⟩
    exact ⟨respFitsGuard_pk (hPk ▸ hP.x25519Base_len _),
      hInv.principals, hInv.spkBundles, hInv.sessions, hInv.respSessions, hInv.fgL, hInv.rawRoCache⟩

private theorem sig1KeyActiveStep_support_inv {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} (maxLen : Nat) (gq : KeyIndQuery S)
    {st : Sig1KeyActiveSimState S} (hInv : SigStateLenInv st) (logs : List Bytes)
    {r : KeyIndResponse} {st' : Sig1KeyActiveSimState S} {logs' : List Bytes}
    (hMem : ((r, st'), logs') ∈ support ((simulateQ (sigFullImpl P sk)
      (sig1KeyActiveStep S maxLen gq st)).run logs)) :
    respFitsGuard r = true ∧ SigStateLenInv st' := by
  have liftGdh : ∀ {gq' : KeyIndQuery S} {r0 : KeyIndResponse} {st0 : Sig1KeyActiveSimState S}
      {logs0 logs1 : List Bytes},
      ((r0, st0), logs1) ∈ support ((simulateQ (sigFullImpl P sk) (do
        let x ← embedGdhSigDdh (fgKeyIndStep false S.N_send_tot S.N_spk_tot S maxLen []
          st.inner.targetPk gq' st.inner.fg)
        pure (x.1, { resolvedPrin? := st.resolvedPrin?, inner := { st.inner with fg := x.2 } }))).run logs0) →
      respFitsGuard r0 = true ∧ SigStateLenInv st0 := by
    intro gq' r0 st0 logs0 logs1 hM
    simp only [simulateQ_bind, StateT.run_bind, run_sigFull_embedGdh, map_eq_pure_bind, bind_assoc,
      pure_bind, simulateQ_pure, StateT.run_pure] at hM
    rcases (mem_support_bind_iff _ _ _).mp hM with ⟨⟨r1, fg1⟩, hStep, hEq⟩
    simp only [mem_support_pure_iff, Prod.mk.injEq] at hEq; rcases hEq with ⟨⟨rfl, rfl⟩, _⟩
    have ⟨hR, hFg⟩ := fgKeyIndStep_support_inv hP maxLen hInv.targetPk_len gq' hInv.fg hStep
    exact ⟨hR, hInv.targetPk_len, hFg⟩
  unfold sig1KeyActiveStep at hMem
  split at hMem
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem
    rcases hMem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, hInv⟩
  · cases gq with
    | initPrin u =>
      dsimp only at hMem
      split at hMem
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem
        rcases hMem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, hInv⟩
      · simp only [simulateQ_bind, StateT.run_bind, run_sigFull_unifSigDdh,
          run_sigFull_primSigDdhQ_x25519Base, map_eq_pure_bind, bind_assoc, pure_bind,
          simulateQ_pure, StateT.run_pure] at hMem
        rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨skRaw, hSkRaw, hMem⟩
        simp only [mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨⟨rfl, rfl⟩, _⟩
        have hPkLen : (if (st.inner.fg.base.principals.length == st.inner.targetParty) = true
            then st.inner.targetPk else P.x25519Base skRaw).length = 32 := by
          split_ifs <;> [exact hInv.targetPk_len; exact hP.x25519Base_len _]
        have hSecLe : (if (st.inner.fg.base.principals.length == st.inner.targetParty) = true
            then [] else skRaw).length ≤ 32 := by
          split_ifs <;> [exact Nat.zero_le 32; exact Nat.le_of_eq (sampleBytes32_length_of_mem_support hSkRaw)]
        refine ⟨respFitsGuard_initPrin hPkLen hPkLen, hInv.targetPk_len,
          ?_, hInv.fg.spkBundles, hInv.fg.sessions, hInv.fg.respSessions, hInv.fg.fgL, hInv.fg.rawRoCache⟩
        intro p hp; exact (List.mem_cons.mp hp).elim (· ▸ ⟨hSecLe, hSecLe, hPkLen, hPkLen⟩) (hInv.fg.principals p)
    | genSPK u j =>
      dsimp only at hMem
      split at hMem; swap; · exact liftGdh hMem
      unfold sig1KeyTargetGenSpk at hMem
      split at hMem
      · simp only [simulateQ_pure, StateT.run_pure, pure_bind,
          mem_support_pure_iff, Prod.mk.injEq] at hMem
        rcases hMem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, hInv⟩
      · split at hMem
        swap
        · simp only [simulateQ_pure, StateT.run_pure, pure_bind,
            mem_support_pure_iff, Prod.mk.injEq] at hMem
          rcases hMem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, hInv⟩
        rename_i idx uEntry hFind
        have hU := hInv.fg.principals (idx, uEntry) (List.mem_of_find?_eq_some hFind)
        cases hBud : st.inner.signBudget with
        | zero =>
          rw [hBud] at hMem
          simp only [simulateQ_pure, StateT.run_pure, pure_bind,
            mem_support_pure_iff, Prod.mk.injEq] at hMem
          rcases hMem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, hInv⟩
        | succ b' =>
          rw [hBud] at hMem
          simp only [simulateQ_bind, StateT.run_bind, run_sigFull_unifSigDdh,
            run_sigFull_primSigDdhQ_x25519Base, run_sigFull_primSigDdhQ_kemKeyGen,
            run_sigFull_sigChalQ, map_eq_pure_bind, bind_assoc, pure_bind, simulateQ_pure,
            StateT.run_pure] at hMem
          rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨spkSk, hSpkSk, hMem⟩
          rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
          rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨seedKem, _, hMem⟩
          rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨_, _, hMem⟩
          simp only [mem_support_pure_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨⟨rfl, rfl⟩, _⟩
          refine ⟨respFitsGuard_bundle hU.2.2.1 (hP.x25519Base_len _)
            (sigSign_length_eq_64 hP _ _ _) (Or.inl rfl) (hP.kemKeyGen_valid seedKem).1
            (sigSign_length_eq_64 hP _ _ _), hInv.targetPk_len,
            hInv.fg.principals, ?_, hInv.fg.sessions, hInv.fg.respSessions, hInv.fg.fgL, hInv.fg.rawRoCache⟩
          intro q hq
          exact (List.mem_cons.mp hq).elim
            (· ▸ Nat.le_of_eq (sampleBytes32_length_of_mem_support hSpkSk)) (hInv.fg.spkBundles q)
    | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
      dsimp only at hMem; simp only [simulateQ_bind, StateT.run_bind] at hMem
      rcases (mem_support_bind_iff _ _ _).mp hMem with ⟨⟨_, _⟩, _, hMem⟩
      split at hMem
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hMem
        rcases hMem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, hInv.targetPk_len, hInv.fg⟩
      · exact liftGdh hMem
    | corruptIK _ | genOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
    | testSession _ | revealSessionKey _ | roQuery _ | revealDhSecrets
    | revealSpkSk _ _ | registerKey _ =>
      exact liftGdh hMem

private theorem runWithSigDdhStep_guarded_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} (maxLen : Nat) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (st : Sig1KeyActiveSimState S) (logs : List Bytes),
      SigStateLenInv st →
      (simulateQ (sigFullImpl P sk)
        (runWithSigDdhStep (sig1KeyActiveStep S maxLen) (simulateQ (guardRespImpl S) oa) st)).run logs =
      (simulateQ (sigFullImpl P sk)
        (runWithSigDdhStep (sig1KeyActiveStep S maxLen) oa st)).run logs
  | .pure _, _, _, _ => by simp [runWithSigDdhStep, simulateQ_pure, StateT.run_pure]
  | .queryBind (.inl u) k, st, logs, hInv => by
    rw [simulateQ_guardRespImpl_inl]
    change (simulateQ (sigFullImpl P sk)
        (OracleComp.queryBind (spec := SigDdhSimSpec) (.inl (.inl u)) pure >>= fun v =>
          runWithSigDdhStep (sig1KeyActiveStep S maxLen) (simulateQ (guardRespImpl S) (k v)) st)).run logs =
      (simulateQ (sigFullImpl P sk)
        (OracleComp.queryBind (spec := SigDdhSimSpec) (.inl (.inl u)) pure >>= fun v =>
          runWithSigDdhStep (sig1KeyActiveStep S maxLen) (k v) st)).run logs
    simp only [simulateQ_bind, simulateQ_queryBind', simulateQ_pure, sigFullImpl,
      QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, primBaseImpl, 
      StateT.run_bind, run_stateT_liftM, map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1; funext v
    exact runWithSigDdhStep_guarded_eq hP sk maxLen (k v) st logs hInv
  | .queryBind (.inr gq) k, st, logs, hInv => by
    rw [simulateQ_guardRespImpl_inr]
    change (simulateQ (sigFullImpl P sk)
        (sig1KeyActiveStep S maxLen gq st >>= fun p =>
          runWithSigDdhStep (sig1KeyActiveStep S maxLen)
            (simulateQ (guardRespImpl S) (k (guardResp p.1))) p.2)).run logs =
      (simulateQ (sigFullImpl P sk)
        (sig1KeyActiveStep S maxLen gq st >>= fun p =>
          runWithSigDdhStep (sig1KeyActiveStep S maxLen) (k p.1) p.2)).run logs
    simp only [simulateQ_bind, StateT.run_bind]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro ⟨⟨r, st'⟩, logs'⟩ hMem
    have ⟨hFits, hInv'⟩ := sig1KeyActiveStep_support_inv hP sk maxLen gq hInv logs hMem
    rw [guardResp_of_fits hFits]
    exact runWithSigDdhStep_guarded_eq hP sk maxLen (k r) st' logs' hInv'

private theorem gapSigEufCma_sigReduction_guarded_eq
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (targetOrd : Nat) (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt targetOrd S b (A_guarded A)) =
      GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt targetOrd S b A) := by
  unfold GapSigEufCma gapSigEufCmaExp
  congr 2
  apply OracleComp.bind_congr_of_forall_mem_support
  intro sk _
  have hPkLen : (P.sigPkGen sk).length = 32 := by
    rw [hP.sigPkGen_eq_x25519Base]; exact hP.x25519Base_len sk
  have hEqRun :
      (simulateQ (sigFullImpl P sk)
        (sigReductionKeyInd1KeyActiveRunAt targetOrd S b (A_guarded A) (P.sigPkGen sk))).run [] =
      (simulateQ (sigFullImpl P sk)
        (sigReductionKeyInd1KeyActiveRunAt targetOrd S b A (P.sigPkGen sk))).run [] := by
    unfold sigReductionKeyInd1KeyActiveRunAt A_guarded; dsimp only
    simp only [simulateQ_bind, StateT.run_bind, run_sigFull_unifSigDdh,
      map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1; funext secb
    have hInv0 : SigStateLenInv (Sig1KeyActiveSimState.empty S b secb targetOrd (P.sigPkGen sk)) := by
      refine ⟨hPkLen, ?_⟩
      unfold Sig1KeyActiveSimState.empty _root_.SignalPqxdh.Security.Sig1Key.Sig1KeySimState.empty
        _root_.SignalPqxdh.Security.FgGapDh.FgKeyIndSimState.empty _root_.SignalPqxdh.KeyIndState.empty
      exact ⟨fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h)⟩
    have hLoop := runWithSigDdhStep_guarded_eq hP sk b.q_total A.1.run
      (Sig1KeyActiveSimState.empty S b secb targetOrd (P.sigPkGen sk)) [] hInv0
    simpa only [StateT.run_bind, bind_assoc] using congrArg (· >>= _) hLoop
  change (simulateQ (sigFullImpl P sk)
      (sigReductionKeyInd1KeyActiveRunAt targetOrd S b (A_guarded A) (P.sigPkGen sk))).run [] >>= _ =
    (simulateQ (sigFullImpl P sk)
      (sigReductionKeyInd1KeyActiveRunAt targetOrd S b A (P.sigPkGen sk))).run [] >>= _
  rw [hEqRun]

/-! ## Section 4: Exported Witness Theorem -/

/-- Native word-RAM witness for the `KeyInd` `GapSigEufCma` reduction at advice budget `2 ^ 27`,
matching `ShallowCombiner.pqxdhKeyIndAbstractδAt_of_ram_witnesses (2 ^ 27) S`. -/
public theorem sig_ram_witness_27 (S : Setup) :
    SetupFits32 S →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := n + 2 ^ 18
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
          ∃ sigAdv : GapSigEufCmaAdv,
            (sigAdv.Bounded ∧
              sigAdv.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              sigAdv.q_ddh ≤ gdhQueryBudget S b ∧
              sigAdv.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapSigNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH (2 ^ 27) D_A) sigAdv ∧
            GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) ≤
              GapSigEufCma P P.isValidDhTriple sigAdv := by
  intro hS P hP _hSpqr b w n T_A D_A nIO hWin hnMin _hnMax hOK hDA A hAdv
  rcases exists_best_targetOrd P S b A with ⟨targetOrd, _, hBest⟩
  refine ⟨sigFunVMAdv targetOrd S b (A_guarded A),
    sigFunVMAdv_bounded targetOrd S b (A_guarded A),
    sigFunVMAdv_ram_within targetOrd S hS b w n T_A D_A hWin hnMin hOK hDA A hAdv, ?_⟩
  rw [gapSigEufCma_sigFunVMAdv_eq P hP targetOrd S b (A_guarded A),
    gapSigEufCma_sigReduction_guarded_eq hP targetOrd S b A]
  exact hBest

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitness
