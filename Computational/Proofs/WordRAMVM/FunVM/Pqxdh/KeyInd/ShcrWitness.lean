/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
-- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow

import VCVio.OracleComp.SimSemantics.SimulateQ
import Computational.Proofs.WordRAMVM.Stdlib.Transducer
import Computational.Proofs.WordRAMVM.FunVM.Syntax
import Computational.Proofs.WordRAMVM.FunVM.WireCodec
import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
import Computational.Proofs.WordRAMVM.FunVM.Compile
import Computational.Proofs.WordRAMVM.FunVM.CoreLink
import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.Driver2
import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEquiv
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessOracle
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessDriver

/-!
# FunVM PQXDH `KemShCr` Native Word-RAM Witness (`shcr_ram_witness_27`)

Compiles the 6-entry guarded SH-CR transducer (`shcrWitnessProg` in `ShcrWitnessProg`) through
`FunVM.Driver2.funVM_linked2_targetRAMWithin2` and proves `public theorem shcr_ram_witness_27`,
matching the `hShcr` hypothesis of `ShallowCombiner.pqxdhKeyIndAbstractδAt_of_ram_witnesses (2^27) S`
verbatim with zero imports from `WordRAMVM/Pqxdh/KeyInd/*` or `WordRAM/Form1/*`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitness

open OracleComp OracleSpec
open _root_.SignalPqxdh (Bytes Setup QueryBudget PrimQuery primSpec Primitives PrimBaseSpec
  primBaseImpl DRKey PreKeyBundleInput HandshakeHdr SessionId KeyIndQuery KeyIndResponse
  keyIndSpec KeyIndAdversary BoundedAdv isGameQuery isKeyIndRoQuery isKeyIndOnlineQuery
  CryptoWellFormedPrimitivesδ xeddsaVerifyRef kyberPkLen kyberCtLen
  KemShCrAdv KemShCr sampleKemKeyGen sampleCoins32 sampleScalar32 sampleRandom64)
open _root_.SignalPqxdh.Security (primQueryBudget embedUnif stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded primAnsBudget ramWireMin
  KemShCrNativeRAMWithin pqxdhTimeH pqxdhDescH pqxdhAddrBudget)
open _root_.MainSecurity (BitCodec LawfulBitCodec Fits ShortAnsAt specAnsAt restrictAnsAt
  eqOnAnsAt supportAnsAt wordsFor ramWireMax RAMWordWindow RAMWidthOK GameAdvRAMWithin
  GameAdvRAMWithinAt TargetRAMWithin2 RAMPhaseHaltsStepAt ramRunHaltsAt ramQueryPreOK
  ramStepWithin evalRAMPhase RAMSnapshot decodeOrDefault ramLinkFactor ramComposeD
  linkOverhead ramTime ramTimeK ramTime0 ramQueryIOK
  RAMProgram RAMCfg RAMStep RAMMacros ramStep ramRunWithin ramLoad ramRunPhase
  evalOracleRAM unpackWords)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow
  (shcrReductionKeyInd1KeyActive shcrReductionKeyInd1KeyActiveAt)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer
  (CoupledOnAns QueryCostWithin PausedAdv runStage1Loop runTransducer2Stage1
   runTransducer2Stage2 transducer1Impl)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FFunc)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (bitCodec_encode_bytes_length)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
  (decStepBase decStepPerBit encStepBase encStepPerBit decHeapBound)
open Computational.Proofs.WordRAMVM.FunVM.Compile
  (oracleSteps oracleHeap progMaxLocals progStepMult progMaxOwnRegs)
open Computational.Proofs.WordRAMVM.FunVM.CoreLink (bootLen dispatchOverhead)
open Computational.Proofs.WordRAMVM.InterpreterBulk (totalInstrs)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase
  (drvFP drvScratch mkFunVMLayout drvDecodeSteps drvEncodeSteps drvEncodeAnsSteps drvCallSteps
   drvLoopIterBaseSteps drvLoopIterBaseBulk drvLoopIterBaseHeap drvLoopFinSteps drvLoopFinBulk
   drvLoopFinHeap)
open Computational.Proofs.WordRAMVM.FunVM.Driver2
  (FunDriver2Spec drv2Prog drv2CodecRegs drv2MinLo drv2Prog_size drvStage1IterBaseSteps
   drvStage1IterBaseBulk drvStage1IterBaseHeap drvStage1EarlyPauseSteps drvStage1EarlyPauseBulk
   drvStage1EarlyPauseHeap funVM_linked2_targetRAMWithin2)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
  (primQueryOp primQuerySchema primRespSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
  (Q4 Q8 q4_add q4_scale q4_of_const q4_of_m q4_of_m2 q4_of_S q4_le_lin q4_mul_nIO_add1 q4_norm
   q8_add q8_scale q8_of_c q8_of_nIO q8_of_const q8_of_m q8_of_S q8_of_const_nIO q8_of_m_nIO
   q8_of_S_nIO lin_mul_lin_q8 q8_mul_m q8_const_nIO_elim q8_le_c_budget q8_norm
   maxAnsWords_mul_q4_q8 stepCostBudget_split_ge_sumL pqxdhTimeH_le_pqxdhAddrBudget
   two_pqxdhTimeH_ge pqxdhAddrBudget_lt_pow_w_sub_6 dispatchOverhead_le_650
   wordsFor_le_div64_succ wordsFor_ramWireMin_le div64_add1_le_of_pow18
   pow_sub_four_mul pow_sub_six_mul fits_and_wordsFor_of_le_nIO
   log2_le_L L_le_sumL_add_5 five_mul_qEff_le_sumL qEff_le_sumL dispatchOverhead_mul_qEff_q8
   prim_codec_bounds keyInd_codec_bounds bytes_io_codec_bounds
   drvLoopIterBaseSteps_keyInd_le drvLoopIterBaseHeap_keyInd_le drvLoopIterBaseBulk_keyInd_le
   capTargetQueries capTargetQueriesP isQueryBoundP_capTargetQueries eqOnAnsAt_capTargetQueries
   queryBind_eq_query_bind simulateQ_queryBind' mem_support_map_iff'
   isQueryBoundP_queryBind_iff isQueryBoundP_min isQueryBoundP_pure isQueryBoundP_mono_pred
   isQueryBoundP_map isQueryBoundP_map_inv isQueryBoundP_bind_zero_right isQueryBoundP_bind_zero
   simulateQ_restrictAnsAt_queryBind_inl simulateQ_restrictAnsAt_queryBind_inr
   mem_support_of_restrictAnsAt isQueryBoundP_restrictAnsAt
   isQueryBoundP_restrictAnsAt_of_coupledOnAns_right ramRunHaltsAt_tighten_Q
   queryCostWithin_split gameAdvRAMWithin_tighten_Q
   guardRespImpl simulateQ_guardRespImpl_inl simulateQ_guardRespImpl_inr
   A_guarded guardResp_of_fits sigSign_length_eq_64
   sampleBytes32_length_of_mem_support sampleDRKey96_byteSum_of_mem_support
   respFitsGuard_initPrin respFitsGuard_corr respFitsGuard_pk respFitsGuard_spkSk
   respFitsGuard_drKey respFitsGuard_hdr respFitsGuard_initUnfresh respFitsGuard_bundle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (primImpl_shortAnsAt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
  (shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema keyIndQuerySchema keyIndRespSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
  (ShcrPureState isRoQuery shcrInitSpec shcrHandle1Spec shcrOnHalt1Spec
   shcrResumePausedSpec shcrEarlyFinishSpec shcrHandle2Spec shcrFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEquiv
  (ShcrPausedAdv runShcrStage1Loop runShcrStage1 runShcrStage2Loop runShcrStage2
   shcrFunVMAdv kemShCr_shcrFunVMAdv_eq shcrFunVMAdv_bounded exists_best_tb_sIdx
   shcrMaxB_ge_stage2_chal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
  (shcrMaxB shcrQMax shcrAMax shcrRespByteCap shcrRespMaxBits shcrChMaxBits shcrOutMaxBits
   shcrStepPerQ shcrBulkPerQ shcrHeapPerQ shcrMaxAnsWords bundleByteSum hdrByteSum drKeyByteSum
   respFitsGuard guardResp idWInit idWHandle1 idWOnHalt1 idWResume idWHandle2 idWFinish
   shcrWitnessProg shcrWitnessProg_size shcrWitnessProg_get_74 shcrWitnessProg_get_75
   shcrWitnessProg_get_76 shcrWitnessProg_get_77 shcrWitnessProg_get_78 shcrWitnessProg_get_79
   shcrWitnessProg_progMaxLocals shcrWitnessProg_progStepMult shcrWitnessProg_progMaxOwnRegs
   drv2Prog_shcrWitness_totalInstrs_le)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessOracle
  (primSpec_shortAnsAt_nonempty)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessDriver
  (lawfulBitCodec_bytes lawfulBitCodec_keyIndQuery ShcrWSt shcrWInit shcrWHandle1 shcrWOnHalt1
   shcrWResume shcrWEarlyFinish shcrWHandle2 shcrWFinish shcrHMax shcrBInit shcrCallDepth
   shcrWInitCost shcrWOnHalt1Cost shcrWRoCost shcrWOnCost shcrWHandleCost shcrWResumeCost
   shcrWFinishCost shcr_drv2CodecRegs_le shcrDriver2Spec eq_roQuery_of_isRoQuery)

public section

/-! ## Section 3: Query Tightening, `QueryCostWithin`, & Resource Domination -/

private theorem nat_add_one_add_sub_one_le {a b c : Nat} (hb : 0 < b) (h : a + b ≤ c) :
    a + 1 + (b - 1) ≤ c := by
  rw [Nat.add_assoc, Nat.add_comm 1 (b - 1), Nat.sub_add_cancel hb]; exact h

private theorem isKeyIndRoQuery_iff_isRoQuery {S : Setup} (gq : KeyIndQuery S) :
    isKeyIndRoQuery (.inr gq) ↔ isRoQuery gq = true := by
  cases gq <;> simp [isKeyIndRoQuery, isRoQuery]

private theorem isKeyIndOnlineQuery_iff_isRoQuery {S : Setup} (gq : KeyIndQuery S) :
    isKeyIndOnlineQuery (.inr gq) ↔ isRoQuery gq = false := by
  cases gq <;> simp [isKeyIndOnlineQuery, isRoQuery]

private theorem add2_regroup (x1 y1 x2 y2 : Nat) :
    (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := by
  rw [Nat.add_assoc x1 y1, Nat.add_left_comm y1 x2, ← Nat.add_assoc x1 x2]

private def ShcrNIOCaps (n nIO : Nat) : Prop :=
  ((shcrQMax n ≤ 5 * nIO ∧ shcrAMax n ≤ 5 * nIO) ∧ 32 * shcrStepPerQ n ≤ 151 * nIO + 900) ∧
  ((shcrBulkPerQ n ≤ nIO + 1 ∧ shcrMaxAnsWords n ≤ nIO + 1) ∧ shcrHeapPerQ n ≤ 6 * nIO + 60)

private theorem shcr_nIO_caps (n : Nat) : ShcrNIOCaps n (n + 2 ^ 18) := by
  have hC := prim_codec_bounds
  have hMaxLe : shcrMaxB n ≤ 16384 + n / 9 := Nat.max_le.2 ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have h45Div : 45 * (n / 9) ≤ 5 * n := by
    rw [show (45 : Nat) = 5 * 9 from rfl, Nat.mul_assoc]; exact Nat.mul_le_mul_left 5 (Nat.mul_div_le n 9)
  have hQRaw : shcrQMax n ≤ 5 * n + 737645 := by
    unfold shcrQMax
    have h1 := Nat.mul_le_mul_left 45 (Nat.add_le_add_right hMaxLe 1)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add 45 16384 (n / 9)] at h1
    refine Nat.le_trans (Nat.add_le_add_right h1 320) ?_
    rw [Nat.add_assoc, Nat.add_comm (45 * 16384), Nat.add_assoc]; exact Nat.add_le_add_right h45Div _
  have hA : shcrAMax n ≤ 5 * (n + 2 ^ 18) := by
    unfold shcrAMax; rw [Nat.mul_add]
    refine Nat.le_trans (Nat.add_le_add_right hQRaw (2 ^ 17)) ?_
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : 737645 + 2 ^ 17 ≤ 5 * 2 ^ 18) _
  have hQ : shcrQMax n ≤ 5 * (n + 2 ^ 18) := Nat.le_trans (Nat.le_add_right _ _) hA
  have hW64Q : wordsFor 64 (shcrQMax n) ≤ shcrQMax n / 64 + 1 := wordsFor_le_div64_succ (Nat.le_refl 64)
  have hW64A : wordsFor 64 (shcrAMax n) ≤ shcrAMax n / 64 + 1 := wordsFor_le_div64_succ (Nat.le_refl 64)
  have hDivLeN : ∀ k, k ≤ 5 * (n + 2 ^ 18) → 5 * (k / 64) ≤ n + 2 ^ 18 := fun k hk =>
    Nat.le_of_mul_le_mul_right (by
      rw [Nat.mul_assoc 5 _ 64, Nat.mul_comm (n + 2 ^ 18) 64]
      exact Nat.le_trans (Nat.mul_le_mul_left 5 (Nat.le_trans (Nat.div_mul_le_self k 64) hk))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl))) (Nat.zero_lt_succ 63)
  have h5WQ := hDivLeN _ hQ
  have hWQ : shcrBulkPerQ n ≤ (n + 2 ^ 18) + 1 :=
    Nat.le_trans hW64Q (Nat.add_le_add_right (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 4)) h5WQ) 1)
  have hWA : shcrMaxAnsWords n ≤ (n + 2 ^ 18) + 1 :=
    Nat.le_trans hW64A (Nat.add_le_add_right (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 4)) (hDivLeN _ hA)) 1)
  have hStep : 32 * shcrStepPerQ n ≤ 151 * (n + 2 ^ 18) + 900 := by
    unfold shcrStepPerQ; refine Nat.le_trans (Nat.mul_div_le _ 32) ?_
    unfold Computational.Proofs.WordRAMVM.FunVM.Compile.oracleSteps; rw [hC.2.1, hC.2.2.2.1]
    have hT1 : 5 * wordsFor 64 (shcrQMax n) + 17 ≤ (n + 2 ^ 18) + 22 := by
      have h1 := Nat.mul_le_mul_left 5 hW64Q; rw [Nat.mul_add, Nat.mul_one] at h1
      exact Nat.le_trans (Nat.add_le_add_right h1 17) (by rw [Nat.add_assoc]; exact Nat.add_le_add_right h5WQ 22)
    have hT2 := Nat.add_le_add hC.1 (show 16 * shcrQMax n ≤ 80 * (n + 2 ^ 18) by
      rw [show (80 : Nat) = 16 * 5 from rfl, Nat.mul_assoc]; exact Nat.mul_le_mul_left 16 hQ)
    have hT3 := Nat.add_le_add hC.2.2.1 (show 14 * shcrAMax n ≤ 70 * (n + 2 ^ 18) by
      rw [show (70 : Nat) = 14 * 5 from rfl, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hA)
    have hSum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hT1 hT2) (Nat.le_refl 8)) hT3) (Nat.le_refl 31)
    refine Nat.le_trans hSum (Nat.le_trans (Nat.le_of_eq
      ((fun k : Nat => show ((((k + 22) + (200 + 80 * k)) + 8) + (600 + 70 * k)) + 31 = 151 * k + 861 by
        rw [show 151 * k = k + 80 * k + 70 * k by rw [show (151 : Nat) = 1 + 80 + 70 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul],
          show (861 : Nat) = 22 + 200 + 8 + 600 + 31 from rfl]; ac_rfl) (n + 2 ^ 18)))
      (Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : 861 ≤ 900) _))
  have hHeap : shcrHeapPerQ n ≤ 6 * (n + 2 ^ 18) + 60 := by
    unfold shcrHeapPerQ Computational.Proofs.WordRAMVM.FunVM.Compile.oracleHeap Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.decHeapBound
    rw [hC.2.2.2.2.2, Nat.one_mul]
    have hSumDiv : shcrQMax n / 64 + shcrAMax n / 64 ≤ n + 2 ^ 18 :=
      Nat.le_of_mul_le_mul_right (by
        rw [Nat.add_mul, Nat.mul_comm (n + 2 ^ 18) 64]
        exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.div_mul_le_self _ 64) hQ) (Nat.le_trans (Nat.div_mul_le_self _ 64) hA))
          (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl))) (Nat.zero_lt_succ 63)
    have hW2 : wordsFor 64 (shcrQMax n) + wordsFor 64 (shcrAMax n) ≤ (n + 2 ^ 18) + 2 := by
      refine Nat.le_trans (Nat.add_le_add hW64Q hW64A) ?_; rw [add2_regroup]; exact Nat.add_le_add_right hSumDiv 2
    refine Nat.le_trans (Nat.add_le_add hW2 (Nat.add_le_add hC.2.2.2.2.1 hA)) ?_
    rw [Nat.add_comm 50, add2_regroup, show (n + 2 ^ 18) + 5 * (n + 2 ^ 18) = 6 * (n + 2 ^ 18) by
      rw [show (6 : Nat) = 1 + 5 from rfl, Nat.add_mul, Nat.one_mul]]
    exact Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : 2 + 50 ≤ 60) _
  exact ⟨⟨⟨hQ, hA⟩, hStep⟩, ⟨⟨hWQ, hWA⟩, hHeap⟩⟩

private theorem shcr_hMax_le_two_L (b : QueryBudget) :
    shcrHMax b + 1 ≤ 2 * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5) := by
  dsimp only [shcrHMax]; rw [Nat.log2_eq_log_two]
  have hLe : min b.q_ro b.q_total + min b.q_on b.q_total + 2 ≤
      2 * (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.two_mul (min b.q_ro b.q_total), Nat.mul_one, ← Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 3))) 2
  have h2 : Nat.log 2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) ≤
      Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 1 := by
    refine Nat.le_trans (Nat.log_mono_right hLe) (Nat.le_of_eq ?_)
    rw [Nat.mul_comm, Nat.log_mul_base (Nat.lt_succ_self 1) (Nat.succ_ne_zero _)]
  rw [Nat.mul_add, Nat.add_assoc]
  have h2m := Nat.mul_le_mul_left 2 h2; rw [Nat.mul_add] at h2m
  exact Nat.le_trans (Nat.add_le_add_right h2m 2)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : 2 * 1 + 2 ≤ 2 * 5) _)

private theorem q8_hMax_mul {k M_on M_off L nIO hMax : Nat}
    (hH : hMax + 1 ≤ 2 * L) (hL : L ≤ (M_off + M_on) * L + 5) :
    k * (hMax + 1) ≤ Q8 M_on ((M_off + M_on) * L) nIO 0 0 0 0 0 0 (10 * k) (2 * k) := by
  refine Nat.le_trans (Nat.mul_le_mul_left k hH) ?_
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left (k * 2) hL) ?_
  rw [Nat.mul_add, Nat.mul_comm k 2, show 2 * k * 5 = 10 * k by rw [Nat.mul_right_comm]]
  exact q8_norm (q8_add (q8_of_S (Nat.le_refl _)) (q8_of_const (Nat.le_refl _)))
    rfl rfl rfl rfl rfl rfl (Nat.zero_add _) rfl

private theorem q8_mOff_lin {a c M_on M_off L nIO hMax : Nat}
    (hLPos : 0 < L) (hH : hMax + 1 ≤ 2 * L) :
    M_off * (a * (hMax + 1) + c) ≤ Q8 M_on ((M_off + M_on) * L) nIO 0 0 0 0 0 0 0 (2 * a + c) := by
  have h1 : a * (hMax + 1) ≤ (2 * a) * L := by
    rw [Nat.mul_comm 2 a, Nat.mul_assoc]; exact Nat.mul_le_mul_left a hH
  refine Nat.le_trans (Nat.mul_le_mul_left M_off (Nat.add_le_add_right h1 c)) ?_
  rw [Nat.mul_add, Nat.mul_left_comm M_off (2 * a) L, Nat.mul_comm M_off c]
  have hOffL : M_off * L ≤ (M_off + M_on) * L := Nat.mul_le_mul_right L (Nat.le_add_right _ _)
  have hOff : M_off ≤ (M_off + M_on) * L := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hLPos)
  exact q8_norm (q8_add (q8_of_S (Nat.mul_le_mul_left (2 * a) hOffL)) (q8_of_S (Nat.mul_le_mul_left c hOff)))

private theorem q8_mOn_hMax {a M_on M_off L nIO hMax : Nat} (hH : hMax + 1 ≤ 2 * L) :
    M_on * (a * (hMax + 1)) ≤ Q8 M_on ((M_off + M_on) * L) nIO 0 0 0 0 0 0 0 (2 * a) := by
  refine Nat.le_trans (Nat.mul_le_mul_left M_on (Nat.mul_le_mul_left a hH)) ?_
  rw [← Nat.mul_assoc a 2 L, Nat.mul_comm a 2, Nat.mul_left_comm M_on (2 * a) L]
  exact q8_of_S (Nat.mul_le_mul_left (2 * a) (Nat.mul_le_mul_right L (Nat.le_add_left _ _)))

private theorem q8_m1_lin {c d M_on SumL nIO : Nat} :
    (M_on + 1) * (c * nIO + d) ≤ Q8 M_on SumL nIO 0 c c 0 0 d d 0 := by
  have h := q8_norm (aI' := 0) (bI' := c) (dI' := c) (eI' := 0)
    (aC' := 0) (bC' := d) (dC' := d) (eC' := 0)
    (lin_mul_lin_q8 (m := M_on) (S := SumL) (nIO := nIO) (a := 1) (b := 1) (c := c) (d := d))
    rfl (Nat.one_mul c) (Nat.one_mul c) rfl rfl (Nat.one_mul d) (Nat.one_mul d) rfl
  rwa [Nat.one_mul] at h

private theorem q8_add_const {M_on SumL nIO x y a b c d e f g h k : Nat}
    (hx : x ≤ Q8 M_on SumL nIO a b c d e f g h) (hy : y ≤ k) :
    x + y ≤ Q8 M_on SumL nIO a b c d e f (g + k) h :=
  Nat.le_trans (q8_add hx (q8_of_const hy)) (Nat.le_of_eq (by simp only [Nat.add_zero]))

private theorem q8_const_add {M_on SumL nIO x y a b c d e f g h k : Nat}
    (hx : x ≤ k) (hy : y ≤ Q8 M_on SumL nIO a b c d e f g h) :
    x + y ≤ Q8 M_on SumL nIO a b c d e f (k + g) h := by
  rw [Nat.add_comm x y, Nat.add_comm k g]; exact q8_add_const hy hx

private theorem q8_add_const_nIO {M_on SumL nIO x y a b c d e f g h k : Nat}
    (hx : x ≤ Q8 M_on SumL nIO a b c d e f g h) (hy : y ≤ k * nIO) :
    x + y ≤ Q8 M_on SumL nIO a b (c + k) d e f g h :=
  Nat.le_trans (q8_add hx (q8_of_const_nIO hy)) (Nat.le_of_eq (by simp only [Nat.add_zero]))

private theorem q8_add_m {M_on SumL nIO x y a b c d e f g h k : Nat}
    (hx : x ≤ Q8 M_on SumL nIO a b c d e f g h) (hy : y ≤ k * M_on) :
    x + y ≤ Q8 M_on SumL nIO a b c d e (f + k) g h :=
  Nat.le_trans (q8_add hx (q8_of_m hy)) (Nat.le_of_eq (by simp only [Nat.add_zero]))

private theorem shcr_on32_le {M_on nIO hMax spq : Nat} (hSpq : 32 * spq ≤ 151 * nIO + 900) :
    32 * ((18 * M_on + 11) * (64 + spq) + 200 * (hMax + 1) + 310 * M_on + 1500) ≤
      (18 * M_on + 11) * (151 * nIO + 3000) + 6400 * (hMax + 1) + 9920 * M_on + 48000 := by
  have hS64 : 32 * (64 + spq) ≤ 151 * nIO + 3000 := by
    rw [Nat.mul_add]; exact Nat.le_trans (Nat.add_le_add_left hSpq _)
      (by rw [Nat.add_comm (32 * 64), Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl) _)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 32 (18 * M_on + 11), ← Nat.mul_assoc 32 200, ← Nat.mul_assoc 32 310]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hS64) (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)

private theorem shcr_onS_q8_bound {M_on M_off L nIO hMax spq : Nat}
    (hL_le : L ≤ (M_off + M_on) * L + 5) (hH : hMax + 1 ≤ 2 * L) (hSpq : 32 * spq ≤ 151 * nIO + 900) :
    32 * ((18 * M_on + 11) * (64 + spq) + 200 * (hMax + 1) + 310 * M_on + 1500) ≤
      Q8 M_on ((M_off + M_on) * L) nIO 0 2718 1661 0 0 63920 145000 12800 :=
  Nat.le_trans (shcr_on32_le hSpq) (q8_norm (q8_add_const (q8_add_m
    (q8_add lin_mul_lin_q8 (q8_hMax_mul hH hL_le)) (Nat.le_refl _)) (Nat.le_refl 48000)))

private def ShcrCostQ8Bounds (M_on M_off L nIO hMax spq bpq hpq : Nat) : Prop :=
  let SumL := (M_off + M_on) * L
  ((32 * ((10 * M_on + 5) * (64 + spq) + 200 * (hMax + 1) + 120 * M_on + 900) + 12 + 2 ≤
      Q8 M_on SumL nIO 0 1510 755 0 0 33840 108000 12800 ∧
    32 * ((M_on + 1) * (89 + spq) + 80) + 5 + 2 ≤ Q8 M_on SumL nIO 0 151 151 0 0 3800 6400 0) ∧
   32 * (M_off * (200 * (hMax + 1) + 400) +
      M_on * ((18 * M_on + 11) * (64 + spq) + 200 * (hMax + 1) + 310 * M_on + 1500)) ≤
      Q8 M_on SumL nIO 2718 1661 0 0 63920 81000 0 38400) ∧
  (((M_off * (4 * (hMax + 1) * nIO + 20) +
      M_on * ((18 * M_on + 11) * (64 + bpq) + (4 * (hMax + 1) + 15 * M_on + 30) * nIO + 550) ≤
      Q8 M_on SumL nIO 33 41 0 16 1188 1276 0 20 ∧
     (10 * M_on + 5) * (64 + bpq) + (4 * (hMax + 1) + 8 * M_on + 25) * nIO + 160 ≤
      Q8 M_on SumL nIO 0 18 70 8 0 660 490 0) ∧
    (M_on + 1) * (64 + 2 * nIO + bpq) + nIO ≤ Q8 M_on SumL nIO 0 3 4 0 0 66 66 0) ∧
   ((M_off * (140 * (hMax + 1) + 350) +
      M_on * ((18 * M_on + 11) * (64 + hpq) + 140 * (hMax + 1) + 330 * M_on + 30 * nIO + 1700) ≤
      Q8 M_on SumL nIO 108 96 0 0 2562 3064 0 910 ∧
     (10 * M_on + 5) * (64 + hpq) + 140 * (hMax + 1) + 120 * M_on + 25 * nIO + 900 ≤
      Q8 M_on SumL nIO 0 60 55 0 0 1360 2920 280) ∧
    (M_on + 1) * (89 + hpq) + 80 ≤ Q8 M_on SumL nIO 0 6 6 0 0 149 229 0))

private theorem shcr_cost_q8_bounds_aux (M_on M_off L nIO hMax spq bpq hpq : Nat)
    (hLPos : 0 < L) (hL_le : L ≤ (M_off + M_on) * L + 5) (hH : hMax + 1 ≤ 2 * L)
    (hSpq : 32 * spq ≤ 151 * nIO + 900) (hBpq : bpq ≤ nIO + 1) (hHpq : hpq ≤ 6 * nIO + 60) :
    ShcrCostQ8Bounds M_on M_off L nIO hMax spq bpq hpq := by
  let SumL := (M_off + M_on) * L
  have hML : M_on * L ≤ SumL := Nat.mul_le_mul_right L (Nat.le_add_left _ _)
  have hOffL : M_off * L ≤ SumL := Nat.mul_le_mul_right L (Nat.le_add_right _ _)
  have hOff : M_off ≤ SumL := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hLPos)
  have hS64 : 32 * (64 + spq) ≤ 151 * nIO + 3000 := by
    rw [Nat.mul_add]; exact Nat.le_trans (Nat.add_le_add_left hSpq _)
      (by rw [Nat.add_comm (32 * 64), Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl) _)
  have hS89 : 32 * (89 + spq) ≤ 151 * nIO + 3800 := by
    rw [Nat.mul_add]; exact Nat.le_trans (Nat.add_le_add_left hSpq _)
      (by rw [Nat.add_comm (32 * 89), Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl) _)
  have hB64 : 64 + bpq ≤ 1 * nIO + 66 := by
    rw [Nat.one_mul]; exact Nat.le_trans (Nat.add_le_add_left hBpq 64)
      (by rw [Nat.add_comm 64, Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl) _)
  have hH64 : 64 + hpq ≤ 6 * nIO + 124 := Nat.le_trans (Nat.add_le_add_left hHpq 64) (by rw [Nat.add_comm 64, Nat.add_assoc])
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
  · rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 32 (10 * M_on + 5), ← Nat.mul_assoc 32 200, ← Nat.mul_assoc 32 120]
    exact q8_norm (q8_add_const (q8_add_const (q8_add_const (q8_add_m (q8_add
      (Nat.le_trans (Nat.mul_le_mul_left (10 * M_on + 5) hS64) (lin_mul_lin_q8 (m := M_on) (S := SumL) (nIO := nIO)))
      (q8_hMax_mul hH hL_le)) (Nat.le_refl _)) (Nat.le_refl (32 * 900))) (Nat.le_refl 12)) (Nat.le_of_sub_eq_zero rfl : 2 ≤ 188))
  · rw [Nat.mul_add, Nat.mul_left_comm 32 (M_on + 1)]
    exact q8_norm (q8_add_const (q8_add_const (q8_add_const (Nat.le_trans (Nat.mul_le_mul_left _ hS89) q8_m1_lin)
      (Nat.le_refl (32 * 80))) (Nat.le_refl 5)) (Nat.le_of_sub_eq_zero rfl : 2 ≤ 35))
  · rw [Nat.mul_add, Nat.mul_left_comm 32 M_off, Nat.mul_left_comm 32 M_on]
    have hRo := Nat.le_trans (Nat.le_of_eq (show M_off * (32 * (200 * (hMax + 1) + 400)) = M_off * (32 * 200 * (hMax + 1) + 32 * 400) by
      rw [Nat.mul_add, ← Nat.mul_assoc 32 200])) (q8_mOff_lin (M_on := M_on) (nIO := nIO) hLPos hH)
    have hOn := Nat.le_trans (Nat.mul_le_mul_left M_on (shcr_on32_le hSpq))
      (Nat.le_trans (Nat.le_of_eq (show M_on * ((18 * M_on + 11) * (151 * nIO + 3000) + 6400 * (hMax + 1) + 9920 * M_on + 48000) =
          M_on * ((18 * M_on + 11) * (151 * nIO + 3000)) + M_on * (6400 * (hMax + 1)) + 9920 * (M_on * M_on) + 48000 * M_on by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm M_on 9920 M_on, Nat.mul_comm M_on 48000]))
        (q8_add_m (q8_add (q8_add (q8_mul_m (lin_mul_lin_q8 (m := M_on) (S := SumL) (nIO := nIO))) (q8_mOn_hMax hH))
          (q8_of_c (q4_of_m2 (Nat.le_refl (9920 * (M_on * M_on)))))) (Nat.le_refl (48000 * M_on))))
    exact q8_norm (q8_add hRo hOn)
  · have h4h : 4 * (hMax + 1) ≤ 8 * L := Nat.le_trans (Nat.mul_le_mul_left 4 hH) (Nat.le_of_eq (Nat.mul_assoc 4 2 L).symm)
    have hRo := Nat.le_trans (Nat.mul_le_mul_left M_off (Nat.add_le_add_right (Nat.mul_le_mul_right nIO h4h) 20))
      (Nat.le_trans (Nat.le_of_eq (show M_off * (8 * L * nIO + 20) = 8 * (M_off * L) * nIO + 20 * M_off by
        rw [Nat.mul_add, ← Nat.mul_assoc M_off (8 * L) nIO, Nat.mul_left_comm M_off 8 L, Nat.mul_comm M_off 20]))
        (q8_add (q8_of_S_nIO (m := M_on) (Nat.mul_le_mul_right nIO (Nat.mul_le_mul_left 8 hOffL))) (q8_of_S (m := M_on) (nIO := nIO) (Nat.mul_le_mul_left 20 hOff))))
    have hA := Nat.le_trans (Nat.mul_le_mul_left M_on (Nat.mul_le_mul_left (18 * M_on + 11) hB64))
      (q8_mul_m (lin_mul_lin_q8 (m := M_on) (S := SumL) (nIO := nIO)))
    have hB := Nat.le_trans (Nat.mul_le_mul_left M_on (Nat.mul_le_mul_right nIO (Nat.add_le_add_right (Nat.add_le_add_right h4h _) 30)))
      (Nat.le_trans (Nat.le_of_eq (show M_on * ((8 * L + 15 * M_on + 30) * nIO) = 8 * (M_on * L) * nIO + 15 * (M_on * M_on) * nIO + 30 * M_on * nIO by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc M_on (8 * L) nIO, Nat.mul_left_comm M_on 8 L,
          ← Nat.mul_assoc M_on (15 * M_on) nIO, Nat.mul_left_comm M_on 15 M_on, ← Nat.mul_assoc M_on 30 nIO, Nat.mul_comm M_on 30]))
        (q8_add (q8_add (q8_of_S_nIO (Nat.mul_le_mul_right nIO (Nat.mul_le_mul_left 8 hML)))
          (q8_of_nIO (Nat.mul_le_mul_right nIO (q4_of_m2 (Nat.le_refl (15 * (M_on * M_on))))))) (q8_of_m_nIO (Nat.le_refl (30 * M_on * nIO)))))
    have hOn := Nat.le_trans (Nat.le_of_eq (show M_on * ((18 * M_on + 11) * (64 + bpq) + (4 * (hMax + 1) + 15 * M_on + 30) * nIO + 550) =
        M_on * ((18 * M_on + 11) * (64 + bpq)) + M_on * ((4 * (hMax + 1) + 15 * M_on + 30) * nIO) + 550 * M_on by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm M_on 550])) (q8_add_m (q8_add hA hB) (Nat.le_refl (550 * M_on)))
    exact q8_norm (q8_add hRo hOn)
  · have hA := Nat.le_trans (Nat.mul_le_mul_left (10 * M_on + 5) hB64) (lin_mul_lin_q8 (m := M_on) (S := SumL) (nIO := nIO))
    have h4h : 4 * (hMax + 1) ≤ 8 * SumL + 40 :=
      Nat.le_trans (Nat.mul_le_mul_left 4 hH) (by rw [← Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 8 hL_le) (Nat.le_of_eq (Nat.mul_add 8 SumL 5)))
    have hB := Nat.le_trans (Nat.mul_le_mul_right nIO (Nat.add_le_add_right (Nat.add_le_add_right h4h _) 25))
      (Nat.le_trans (Nat.le_of_eq (show (8 * SumL + 40 + 8 * M_on + 25) * nIO = 8 * SumL * nIO + 40 * nIO + 8 * M_on * nIO + 25 * nIO by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]))
        (q8_add_const_nIO (q8_add (q8_add_const_nIO (q8_of_S_nIO (m := M_on) (Nat.le_refl (8 * SumL * nIO))) (Nat.le_refl (40 * nIO)))
          (q8_of_m_nIO (S := SumL) (Nat.le_refl (8 * M_on * nIO)))) (Nat.le_refl (25 * nIO))))
    exact q8_norm (q8_add_const (q8_add hA hB) (Nat.le_refl 160))
  · have h1 : 64 + 2 * nIO + bpq ≤ 3 * nIO + 66 := by
      refine Nat.le_trans (Nat.add_le_add_left hBpq _) ?_
      rw [show 3 * nIO = 2 * nIO + nIO by rw [Nat.add_comm, show (3 : Nat) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul]]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : 64 + 1 ≤ 66) _)
    exact q8_norm (q8_add_const_nIO (Nat.le_trans (Nat.mul_le_mul_left (M_on + 1) h1) q8_m1_lin) (Nat.le_of_eq (Nat.one_mul nIO).symm))
  · have hOn := Nat.le_trans (Nat.le_of_eq (show M_on * ((18 * M_on + 11) * (64 + hpq) + 140 * (hMax + 1) + 330 * M_on + 30 * nIO + 1700) =
        M_on * ((18 * M_on + 11) * (64 + hpq)) + M_on * (140 * (hMax + 1)) + 330 * (M_on * M_on) + 30 * M_on * nIO + 1700 * M_on by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm M_on 330 M_on,
        ← Nat.mul_assoc M_on 30 nIO, Nat.mul_comm M_on 30, Nat.mul_comm M_on 1700]))
      (q8_add_m (q8_add (q8_add (q8_add
        (Nat.le_trans (Nat.mul_le_mul_left M_on (Nat.mul_le_mul_left _ hH64)) (q8_mul_m (lin_mul_lin_q8 (m := M_on) (S := SumL) (nIO := nIO))))
        (q8_mOn_hMax hH)) (q8_of_c (q4_of_m2 (Nat.le_refl (330 * (M_on * M_on)))))) (q8_of_m_nIO (Nat.le_refl (30 * M_on * nIO)))) (Nat.le_refl (1700 * M_on)))
    exact q8_norm (q8_add (q8_mOff_lin hLPos hH) hOn)
  · exact q8_norm (q8_add_const (q8_add_const_nIO (q8_add_m (q8_add
      (Nat.le_trans (Nat.mul_le_mul_left _ hH64) (lin_mul_lin_q8 (m := M_on) (S := SumL) (nIO := nIO)))
      (q8_hMax_mul hH hL_le)) (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl 900))
  · exact q8_norm (q8_add_const (Nat.le_trans (Nat.mul_le_mul_left (M_on + 1)
      (Nat.le_trans (Nat.add_le_add_left hHpq 89) (by rw [Nat.add_comm 89, Nat.add_assoc]))) q8_m1_lin) (Nat.le_refl 80))

private theorem shcr_time_combine
    {M_on SumL nIO c T_A bootL wMin bkLen dispQ sf1 sf2 bb1 bb2 qb1 qb2 maxAnsW : Nat}
    (hCGe : 489000 * (M_on + 1) ^ 2 + 8192 * SumL ≤ c)
    (hBootLen : bootL ≤ 1176319) (hWMin : wMin ≤ 1025) (hBkLen : bkLen ≤ 1026)
    (hDispQ : dispQ ≤ Q8 M_on SumL nIO 0 0 0 0 0 0 650 650)
    (hSF1 : sf1 ≤ Q8 M_on SumL nIO 2718 1661 17 17 63920 81000 1003893 38400)
    (hSF2 : sf2 ≤ Q8 M_on SumL nIO 2718 3322 985 17 63920 118640 1119723 51200)
    (hBB1 : bb1 ≤ Q8 M_on SumL nIO 33 41 1 18 1188 1276 1 20)
    (hBB2 : bb2 ≤ Q8 M_on SumL nIO 33 62 76 26 1188 2002 557 20)
    (hAnsQ : maxAnsW * qb1 + maxAnsW * qb2 ≤ Q8 M_on SumL nIO 36 33 6 0 36 33 6 0) :
    (bootL + (12 * wMin + 39) + T_A + (161 * sf1 + 16 * bb1 + maxAnsW * qb1) + dispQ + (7 * bkLen + 6)) +
      ((7 * wMin + 7 * bkLen + 40) + T_A + (161 * sf2 + 16 * bb2 + maxAnsW * qb2) + dispQ) ≤
      2 * T_A + (8 * (2 ^ 16 * c) + 2 * c * nIO) := by
  let b1 := 161 * sf1 + 16 * bb1 + maxAnsW * qb1
  let b2 := 161 * sf2 + 16 * bb2 + maxAnsW * qb2
  have hBudgetSum := Nat.le_trans (Nat.le_of_eq (show b1 + b2 = 161 * (sf1 + sf2) + 16 * (bb1 + bb2) + (maxAnsW * qb1 + maxAnsW * qb2) by
    dsimp only [b1, b2]
    rw [add2_regroup (161 * sf1 + 16 * bb1) _ (161 * sf2 + 16 * bb2) _,
      add2_regroup (161 * sf1) _ (161 * sf2) _, ← Nat.mul_add 161, ← Nat.mul_add 16]))
    (q8_add (q8_add (q8_scale (q8_add hSF1 hSF2)) (q8_scale (q8_add hBB1 hBB2))) hAnsQ)
  have hC1 : bootL + (12 * wMin + 39) ≤ 1188658 :=
    Nat.add_le_add hBootLen (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hWMin) 39)
  have hC2 : 7 * bkLen + 6 ≤ 7188 := Nat.add_le_add_right (Nat.mul_le_mul_left 7 hBkLen) 6
  have hC3 : 7 * wMin + 7 * bkLen + 40 ≤ 14397 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 7 hWMin) (Nat.mul_le_mul_left 7 hBkLen)) 40
  rw [show (bootL + (12 * wMin + 39) + T_A + b1 + dispQ + (7 * bkLen + 6)) +
      ((7 * wMin + 7 * bkLen + 40) + T_A + b2 + dispQ) =
      2 * T_A + (((bootL + (12 * wMin + 39)) + (7 * bkLen + 6) + (7 * wMin + 7 * bkLen + 40)) +
        ((b1 + b2) + (dispQ + dispQ))) by rw [Nat.two_mul]; ac_rfl]
  refine Nat.add_le_add_left (Nat.le_trans
    (q8_add (q8_of_const (Nat.add_le_add (Nat.add_le_add hC1 hC2) hC3))
      (q8_add hBudgetSum (q8_add hDispQ hDispQ)))
    (q8_le_c_budget hCGe
      (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl)
      (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl))) _

private theorem shcr_maxAddr_combine
    {M_on SumL nIO c frameB lo wMin decIn1H decIn2H decBoolH qIterH heapB resH finH wCh wAdvA : Nat}
    (hCGe : 489000 * (M_on + 1) ^ 2 + 8192 * SumL ≤ c)
    (hFrame : frameB ≤ Q8 M_on SumL nIO 0 0 0 0 0 3 400096 6)
    (hLoQ : lo ≤ Q8 M_on SumL nIO 0 0 0 0 0 37 1684 74)
    (hWMin : wMin ≤ 1025) (hDecInH : decIn1H ≤ 70000) (hDecIn2H : decIn2H ≤ 70000) (hDecBoolH : decBoolH ≤ 20)
    (hQIterH : qIterH ≤ Q8 M_on SumL nIO 0 0 0 2 0 0 0 0)
    (hHeapB : heapB ≤ Q8 M_on SumL nIO 108 96 0 0 2562 3064 0 910)
    (hResH : resH ≤ Q8 M_on SumL nIO 0 60 55 0 0 1360 2920 280)
    (hFinH : finH ≤ Q8 M_on SumL nIO 0 6 6 0 0 149 229 0)
    (hWChQ : wCh ≤ Q8 M_on SumL nIO 0 0 1 0 0 0 0 0)
    (hWAdvAQ : wAdvA ≤ Q8 M_on SumL nIO 0 0 1 0 0 0 0 0) :
    frameB + ((lo + 1 + wMin + decIn1H + 90 + qIterH + heapB + (1 + decBoolH + 40 + wCh)) +
      (wMin + decIn2H + resH + wAdvA + qIterH + heapB + (1 + decBoolH + finH + wCh))) ≤
      8 * (2 ^ 16 * c) + 2 * c * nIO := by
  have hM1 := q8_add (q8_add (q8_add (q8_add_const (q8_add_const (q8_add_const (q8_add_const hLoQ (Nat.le_refl 1))
    hWMin) hDecInH) (Nat.le_refl 90)) hQIterH) hHeapB)
    (q8_const_add (Nat.add_le_add_right (Nat.add_le_add_left hDecBoolH 1) 40) hWChQ)
  have hM2 := q8_add (q8_add (q8_add (q8_add (q8_const_add (Nat.add_le_add hWMin hDecIn2H)
    hResH) hWAdvAQ) hQIterH) hHeapB)
    (q8_add (q8_const_add (Nat.add_le_add_left hDecBoolH 1) hFinH) hWChQ)
  exact Nat.le_trans (q8_add hFrame (q8_add hM1 hM2))
    (q8_le_c_budget hCGe
      (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl)
      (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl))

private theorem shcr_budget_domination_nat
    {S : Setup} {b : QueryBudget} {w n T_A D_A nIO : Nat}
    {bootL progSize progInstrs stepMult lo callInit callHalt callRes callFin iter1 iter2 : Nat}
    (hWin : RAMWordWindow w) (hFitDA : Fits w D_A)
    (hnIOGe : 2 ^ 18 ≤ nIO) (hNLe : n ≤ nIO)
    (hNA : n + shcrRespMaxBits ≤ nIO) (hChMaxLe : shcrChMaxBits n ≤ nIO)
    (hIterB : drvStage1IterBaseBulk w n (n + shcrRespMaxBits) ≤ 2 * nIO)
    (hIterH : drvStage1IterBaseHeap w n (n + shcrRespMaxBits) (keyIndQuerySchema S) ≤ 2 * nIO)
    (h2TimeLt : 2 * pqxdhTimeH S b b.q_ro T_A nIO < 2 ^ (w - 6))
    (hCaps : ShcrNIOCaps n nIO)
    (hProgSize : progSize = 91) (hTotalI : progInstrs ≤ 98000)
    (hBootLen : bootL ≤ 1176319) (hStepMult : stepMult = 32)
    (hCallInit : callInit ≤ 2300) (hCallHalt : callHalt ≤ 1300)
    (hCallRes : callRes = 32 * (shcrWResumeCost b n nIO).steps + 12 + 2)
    (hCallFin : callFin = 32 * (shcrWFinishCost b n nIO).steps + 5 + 2)
    (hIter1 : iter1 ≤ 85 * nIO) (hIter2 : iter2 ≤ 85 * nIO)
    (hLoLe : lo ≤ 500 + 37 * (min b.q_on b.q_total + 2 * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5) + 22)) :
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let Q_eff := min b.q_total (M_off + M_on)
    let stepB := M_off * (shcrWRoCost b nIO).steps + M_on * (shcrWOnCost b n nIO).steps
    let bulkB := M_off * (shcrWRoCost b nIO).bulk + M_on * (shcrWOnCost b n nIO).bulk
    let qB := M_off * (shcrWRoCost b nIO).q + M_on * (shcrWOnCost b n nIO).q
    let heapB := M_off * (shcrWRoCost b nIO).heap + M_on * (shcrWOnCost b n nIO).heap
    let bkLen := wordsFor w ramWireMin + 1
    let sf1 := 6 + drvDecodeSteps shcrIn1Schema ramWireMin + callInit + Q_eff * iter1 + stepMult * stepB +
      (20 + drvDecodeSteps .bool 1 + callHalt + drvEncodeSteps (wordsFor w (shcrChMaxBits n)) shcrChSchema (shcrChMaxBits n))
    let sf2 := 25 + drvDecodeSteps shcrIn2Schema ramWireMin + callRes +
      drvEncodeAnsSteps (wordsFor w (n + shcrRespMaxBits)) (keyIndQuerySchema S) keyIndRespSchema n (n + shcrRespMaxBits) +
      Q_eff * iter2 + stepMult * stepB +
      (14 + drvDecodeSteps .bool 1 + callFin + drvEncodeSteps (wordsFor w (shcrOutMaxBits n)) shcrOutSchema (shcrOutMaxBits n))
    let bb1 := shcrWInitCost.bulk + Q_eff * drvStage1IterBaseBulk w n (n + shcrRespMaxBits) + bulkB +
      (1 + shcrWOnHalt1Cost.bulk + wordsFor w (shcrChMaxBits n))
    let bb2 := (shcrWResumeCost b n nIO).bulk + wordsFor w (n + shcrRespMaxBits) +
      Q_eff * drvLoopIterBaseBulk w n (n + shcrRespMaxBits) + bulkB +
      (1 + (shcrWFinishCost b n nIO).bulk + wordsFor w (shcrOutMaxBits n))
    let qb1 := shcrWInitCost.q + qB + shcrWOnHalt1Cost.q
    let qb2 := (shcrWResumeCost b n nIO).q + qB + (shcrWFinishCost b n nIO).q
    let frameB := 16 + bkLen + progSize + 4 * progInstrs + 3 * (shcrCallDepth b + 2)
    let maxAddr :=
      (lo + 1 + wordsFor w ramWireMin + decHeapBound shcrIn1Schema ramWireMin + shcrWInitCost.heap +
        Q_eff * drvStage1IterBaseHeap w n (n + shcrRespMaxBits) (keyIndQuerySchema S) + heapB +
        (1 + decHeapBound .bool 1 + shcrWOnHalt1Cost.heap + wordsFor w (shcrChMaxBits n))) +
      (wordsFor w ramWireMin + decHeapBound shcrIn2Schema ramWireMin + (shcrWResumeCost b n nIO).heap +
        wordsFor w (n + shcrRespMaxBits) +
        Q_eff * drvLoopIterBaseHeap w n (n + shcrRespMaxBits) (keyIndQuerySchema S) + heapB +
        (1 + decHeapBound .bool 1 + (shcrWFinishCost b n nIO).heap + wordsFor w (shcrOutMaxBits n)))
    bootL < 2 ^ 32 ∧
    Fits w (2 ^ (w - 4) + frameB + maxAddr) ∧
    (bootL + (12 * wordsFor w ramWireMin + 39) + T_A + (161 * sf1 + 16 * bb1 + shcrMaxAnsWords n * qb1) +
      dispatchOverhead D_A * (Q_eff + 1) + (7 * bkLen + 6)) +
    ((7 * wordsFor w ramWireMin + 7 * bkLen + 40) + T_A + (161 * sf2 + 16 * bb2 + shcrMaxAnsWords n * qb2) +
      dispatchOverhead D_A * (Q_eff + 1)) ≤ 2 * pqxdhTimeH S b b.q_ro T_A nIO ∧
    ramLinkFactor * D_A + 1312 * progInstrs + 1000 * progSize + 2 ^ 21 +
      (BitCodec.encode ([] : Bytes)).length + (BitCodec.encode ([] : Bytes)).length ≤
      pqxdhDescH (2 ^ 27) D_A := by
  extract_lets M_on M_off Q_eff stepB bulkB qB heapB bkLen sf1 sf2 bb1 bb2 qb1 qb2 frameB maxAddr
  let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  let SumL := (M_off + M_on) * L
  let c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
  have hw64 : 64 ≤ w := hWin.1
  have hCGe : 489000 * (M_on + 1) ^ 2 + 8192 * SumL ≤ c := stepCostBudget_split_ge_sumL S b b.q_ro
  have hLPos : 0 < L := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) (Nat.le_add_left 5 _)
  have hL_le : L ≤ SumL + 5 := L_le_sumL_add_5 M_off M_on
  have h5Q_le : 5 * Q_eff ≤ SumL := five_mul_qEff_le_sumL b.q_total M_off M_on
  have hQ_le_S : Q_eff ≤ SumL := qEff_le_sumL b.q_total M_off M_on
  rcases hCaps with ⟨⟨_, hSpq⟩, ⟨hBpq, hMaxAnsW⟩, hHpq⟩
  rcases shcr_cost_q8_bounds_aux M_on M_off L nIO (shcrHMax b) (shcrStepPerQ n) (shcrBulkPerQ n) (shcrHeapPerQ n)
    hLPos hL_le (shcr_hMax_le_two_L b) hSpq hBpq hHpq with
    ⟨⟨⟨hResS, hFinS⟩, hStepB⟩, ⟨⟨⟨hBulkB, hResB⟩, hFinB⟩, ⟨⟨hHeapB, hResH⟩, hFinH⟩⟩⟩
  have hBootLenB : bootL < 2 ^ 32 := Nat.lt_of_le_of_lt hBootLen (Nat.le_of_sub_eq_zero rfl)
  have hD : ramLinkFactor * D_A + 1312 * progInstrs + 1000 * progSize + 2 ^ 21 +
      (BitCodec.encode ([] : Bytes)).length + (BitCodec.encode ([] : Bytes)).length ≤ pqxdhDescH (2 ^ 27) D_A := by
    rw [hProgSize, bitCodec_encode_bytes_length, List.length_nil]; unfold pqxdhDescH ramComposeD
    rw [Nat.add_assoc (ramLinkFactor * D_A), Nat.add_assoc (ramLinkFactor * D_A), Nat.add_assoc (ramLinkFactor * D_A),
      Nat.add_assoc (ramLinkFactor * D_A), Nat.add_assoc (ramLinkFactor * D_A)]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 1312 hTotalI) _) _) _) _) (Nat.le_of_sub_eq_zero rfl)) _
  have hG4 := (keyInd_codec_bounds S).2.2.2.2; have hG6 := hG4.2.2
  have hB4 := bytes_io_codec_bounds.2.2.2.2; have hB6 := hB4.2.2
  have hB8 := hB6.2.2; have hB12 := hB8.2.2.2.2; have hB14 := hB12.2.2
  have hWMin : wordsFor w ramWireMin ≤ 1025 := wordsFor_ramWireMin_le hw64
  have hBkLen : bkLen ≤ 1026 := Nat.add_le_add_right hWMin 1
  have hWLe : ∀ k, k ≤ nIO → wordsFor w k ≤ nIO / 64 + 1 := fun k hk =>
    Nat.le_trans (wordsFor_le_div64_succ hw64) (Nat.add_le_add_right (Nat.div_le_div_right hk) 1)
  have hWAdvA := hWLe _ hNA; have hWCh := hWLe _ hChMaxLe
  have hDiv1 : nIO / 64 + 1 ≤ nIO := div64_add1_le_of_pow18 hnIOGe
  have hWAdvALeN := Nat.le_trans hWAdvA hDiv1; have hWChLeN := Nat.le_trans hWCh hDiv1
  have h5W_le : ∀ x, x ≤ nIO / 64 + 1 → 5 * x ≤ Q8 M_on SumL nIO 0 0 1 0 0 0 5 0 := fun x hx => by
    have h1 := Nat.mul_le_mul_left 5 hx; rw [Nat.mul_add, Nat.mul_one] at h1
    exact Nat.le_trans (Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl : 5 ≤ 64)) (Nat.mul_div_le nIO 64)) 5))
      (q8_add_const (q8_of_const_nIO (by rw [Nat.one_mul])) (Nat.le_refl 5))
  have hTimeHGe := two_pqxdhTimeH_ge S b T_A nIO
  have hTime := by
    have hDecIn1 : drvDecodeSteps shcrIn1Schema ramWireMin ≤ 1000000 := by
      unfold drvDecodeSteps; change 1 + decStepBase (.pair .bytes .bytes) + decStepPerBit (.pair .bytes .bytes) * ramWireMin ≤ _
      rw [hB6.2.1]; exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hB6.1 1) _) (Nat.le_of_sub_eq_zero rfl)
    have hEncCh := (show drvEncodeSteps (wordsFor w (shcrChMaxBits n)) shcrChSchema (shcrChMaxBits n) ≤ Q8 M_on SumL nIO 0 0 (1 + 16) 0 0 0 (5 + 12 + 200) 0 by
      unfold drvEncodeSteps; change 5 * wordsFor w (shcrChMaxBits n) + 12 + encStepBase .bytes + encStepPerBit .bytes * shcrChMaxBits n ≤ _
      rw [hB4.2.1]; exact q8_add_const_nIO (q8_add_const (q8_add_const (h5W_le _ hWCh) (Nat.le_refl 12))
        (Nat.le_trans hB4.1 (Nat.le_of_sub_eq_zero rfl : 100 ≤ 200))) (Nat.mul_le_mul_left 16 hChMaxLe))
    have hDecBool : drvDecodeSteps .bool 1 ≤ 50 := by
      unfold drvDecodeSteps; rw [hB12.2.1]; exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hB12.1 1) _) (Nat.le_of_sub_eq_zero rfl)
    have hEncAns := (show drvEncodeAnsSteps (wordsFor w (n + shcrRespMaxBits)) (keyIndQuerySchema S) keyIndRespSchema n (n + shcrRespMaxBits) ≤
        Q8 M_on SumL nIO 0 0 (1 + 16 + 45) 0 0 0 (5 + 12 + 2500 + 2500) 0 by
      unfold drvEncodeAnsSteps; rw [hG4.2.1, hG6.2]
      exact q8_add_const_nIO (q8_add_const (q8_add_const_nIO (q8_add_const (q8_add_const (h5W_le _ hWAdvA) (Nat.le_refl 12))
        hG4.1) (Nat.mul_le_mul_left 16 hNLe)) hG6.1) (Nat.mul_le_mul_left 45 hNA))
    have hQIter : ∀ x, x ≤ 85 * nIO → Q_eff * x ≤ Q8 M_on SumL nIO 0 0 0 17 0 0 0 0 := fun x hx =>
      q8_of_S_nIO (Nat.le_trans (Nat.mul_le_mul_left Q_eff hx)
        (by rw [← Nat.mul_assoc, Nat.mul_comm Q_eff 85, show (85 : Nat) = 17 * 5 from rfl, Nat.mul_assoc 17 5 Q_eff]
            exact Nat.mul_le_mul_right nIO (Nat.mul_le_mul_left 17 h5Q_le)))
    have hSF1 : sf1 ≤ Q8 M_on SumL nIO 2718 1661 17 17 63920 81000 1003893 38400 := by
      dsimp only [sf1, stepB]; rw [hStepMult]
      exact q8_norm (q8_add (q8_add (q8_const_add (Nat.add_le_add (Nat.add_le_add_left hDecIn1 6) hCallInit)
        (hQIter _ hIter1)) hStepB) (q8_const_add (Nat.add_le_add (Nat.add_le_add_left hDecBool 20) hCallHalt) hEncCh))
    have hSF2 : sf2 ≤ Q8 M_on SumL nIO 2718 3322 985 17 63920 118640 1119723 51200 := by
      dsimp only [sf2, stepB]; rw [hStepMult, hCallRes, hCallFin]
      exact q8_norm (q8_add (q8_add (q8_add (q8_add (q8_const_add (Nat.add_le_add_left hDecIn1 25) hResS)
        hEncAns) (hQIter _ hIter2)) hStepB) (q8_add (q8_const_add (Nat.add_le_add_left hDecBool 14) hFinS) hEncCh))
    have hQIterB' : Q_eff * drvStage1IterBaseBulk w n (n + shcrRespMaxBits) ≤ Q8 M_on SumL nIO 0 0 0 2 0 0 0 0 :=
      q8_of_S_nIO (Nat.le_trans (Nat.mul_le_mul_left Q_eff hIterB)
        (by rw [← Nat.mul_assoc, Nat.mul_comm Q_eff 2]; exact Nat.mul_le_mul_right nIO (Nat.mul_le_mul_left 2 hQ_le_S)))
    have hBB1 : bb1 ≤ Q8 M_on SumL nIO 33 41 1 18 1188 1276 1 20 := by
      change 0 + Q_eff * drvStage1IterBaseBulk w n (n + shcrRespMaxBits) + bulkB + (1 + 0 + wordsFor w (shcrChMaxBits n)) ≤ _
      rw [Nat.zero_add, Nat.add_zero]
      exact q8_norm (q8_add (q8_add hQIterB' hBulkB) (q8_const_add (Nat.le_refl 1) (q8_of_const_nIO (d := 1) (by rw [Nat.one_mul]; exact hWChLeN))))
    have hBB2 : bb2 ≤ Q8 M_on SumL nIO 33 62 76 26 1188 2002 557 20 :=
      q8_norm (q8_add (q8_add (q8_add (q8_add_const_nIO hResB (Nat.le_trans hWAdvALeN (Nat.le_of_eq (Nat.one_mul nIO).symm)))
        hQIterB') hBulkB) (q8_add_const_nIO (q8_const_add (Nat.le_refl 1) hFinB) (Nat.le_trans hWChLeN (Nat.le_of_eq (Nat.one_mul nIO).symm))))
    have hQB12 : qb1 + qb2 ≤ Q4 M_on SumL 36 33 6 0 := by
      change 0 + (M_off * 0 + M_on * (18 * M_on + 11)) + 0 + ((10 * M_on + 5) + (M_off * 0 + M_on * (18 * M_on + 11)) + (M_on + 1)) ≤ _
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      have hM := (show M_on * (18 * M_on + 11) ≤ Q4 M_on SumL (18 + 0) (0 + 11) (0 + 0) (0 + 0) by
        rw [Nat.mul_add, Nat.mul_left_comm M_on 18 M_on, Nat.mul_comm M_on 11]
        exact q4_add (q4_of_m2 (Nat.le_refl _)) (q4_of_m (Nat.le_refl _)))
      exact q4_norm (q4_add hM (q4_add (q4_add (q4_add (q4_of_m (Nat.le_refl _)) (q4_of_const (Nat.le_refl _))) hM)
        (q4_add (q4_of_m (by rw [Nat.one_mul])) (q4_of_const (Nat.le_refl _)))))
    exact Nat.le_trans (shcr_time_combine hCGe hBootLen hWMin hBkLen (dispatchOverhead_mul_qEff_q8 hWin hFitDA hQ_le_S)
      hSF1 hSF2 hBB1 hBB2 (by rw [← Nat.mul_add]; exact maxAnsWords_mul_q4_q8 hMaxAnsW hQB12)) hTimeHGe
  have hFitAddr : Fits w (2 ^ (w - 4) + frameB + maxAddr) := by
    have hFrame : frameB ≤ Q8 M_on SumL nIO 0 0 0 0 0 3 400096 6 := by
      change 16 + bkLen + progSize + 4 * progInstrs + 3 * (M_on + 2 * Nat.log2 (M_off + M_on + 2) + 20 + 2) ≤ _
      have hPre : 16 + bkLen + progSize + 4 * progInstrs ≤ 400000 := by
        rw [hProgSize]; exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hBkLen 16) 91)
          (Nat.mul_le_mul_left 4 hTotalI)) (Nat.le_of_sub_eq_zero rfl)
      have h6L := Nat.le_trans (Nat.mul_le_mul_left 6 (Nat.le_trans (log2_le_L M_off M_on) hL_le))
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_add 6 SumL 5)) (q8_add_const (q8_of_S (m := M_on) (nIO := nIO) (Nat.le_refl (6 * SumL))) (Nat.le_refl (6 * 5))))
      have hCall := Nat.le_trans (Nat.le_of_eq (show 3 * (M_on + 2 * Nat.log2 (M_off + M_on + 2) + 20 + 2) = 3 * M_on + 6 * Nat.log2 (M_off + M_on + 2) + 60 + 6 by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]))
        (q8_add_const (q8_add_const (q8_add (q8_of_m (S := SumL) (nIO := nIO) (Nat.le_refl (3 * M_on))) h6L) (Nat.le_refl 60)) (Nat.le_refl 6))
      exact q8_norm (q8_const_add hPre hCall)
    have hLoQ : lo ≤ Q8 M_on SumL nIO 0 0 0 0 0 37 1684 74 := by
      refine Nat.le_trans hLoLe ?_
      have h74L := Nat.le_trans (Nat.mul_le_mul_left 74 hL_le)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_add 74 SumL 5)) (q8_add_const (q8_of_S (m := M_on) (nIO := nIO) (Nat.le_refl (74 * SumL))) (Nat.le_refl (74 * 5))))
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
      exact q8_norm (q8_const_add (Nat.le_refl 500) (q8_add_const (q8_add (q8_of_m (Nat.le_refl _)) h74L) (Nat.le_refl (37 * 22))))
    have hDecInH : decHeapBound shcrIn1Schema ramWireMin ≤ 70000 := by
      unfold decHeapBound; change WireCodecRT.decHeapBase (.pair .bytes .bytes) + WireCodecRT.decHeapPerBit (.pair .bytes .bytes) * ramWireMin ≤ _
      rw [hB8.2.1]; exact Nat.le_trans (Nat.add_le_add_right hB8.1 _) (Nat.le_of_sub_eq_zero rfl)
    have hDecBoolH : decHeapBound .bool 1 ≤ 20 := by
      unfold decHeapBound; rw [hB14.2]; exact Nat.le_trans (Nat.add_le_add_right hB14.1 _) (Nat.le_of_sub_eq_zero rfl)
    have hQIterH' : Q_eff * drvStage1IterBaseHeap w n (n + shcrRespMaxBits) (keyIndQuerySchema S) ≤ Q8 M_on SumL nIO 0 0 0 2 0 0 0 0 :=
      q8_of_S_nIO (Nat.le_trans (Nat.mul_le_mul_left Q_eff hIterH)
        (by rw [← Nat.mul_assoc, Nat.mul_comm Q_eff 2]; exact Nat.mul_le_mul_right nIO (Nat.mul_le_mul_left 2 hQ_le_S)))
    have hMaxAddrLe := Nat.le_trans (shcr_maxAddr_combine hCGe hFrame hLoQ hWMin hDecInH hDecInH hDecBoolH hQIterH'
      hHeapB hResH hFinH (q8_of_const_nIO (x := wordsFor w (shcrChMaxBits n)) (d := 1) (by rw [Nat.one_mul]; exact hWChLeN))
      (q8_of_const_nIO (x := wordsFor w (n + shcrRespMaxBits)) (d := 1) (by rw [Nat.one_mul]; exact hWAdvALeN)))
      (Nat.le_trans (Nat.le_add_left _ (2 * T_A)) hTimeHGe)
    show 2 ^ (w - 4) + frameB + maxAddr < 2 ^ w
    have h6to4 : 2 ^ (w - 6) ≤ 2 ^ (w - 4) := by rw [← pow_sub_six_mul hw64]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ 3)
    rw [Nat.add_assoc]
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hMaxAddrLe (Nat.lt_of_lt_of_le h2TimeLt h6to4)) (2 ^ (w - 4))) ?_
    rw [← Nat.mul_two, ← pow_sub_four_mul hw64]; exact Nat.mul_le_mul_left _ (Nat.le_of_sub_eq_zero rfl)
  exact ⟨hBootLenB, hFitAddr, hTime, hD⟩

private theorem shcr_budget_domination {S : Setup} {b : QueryBudget} {w n T_A D_A : Nat}
    {tb? : Option Nat} {sIdx : Nat}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S) (hnLo : ramWireMin ≤ n) (hnHi : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (n + 2 ^ 18)) (n + 2 ^ 18))
    (hFitDA : Fits w D_A) :
    let nIO := n + 2 ^ 18
    let M_on := min b.q_on b.q_total
    let M_off := min b.q_ro b.q_total
    let Q_eff := min b.q_total (M_off + M_on)
    let stepB := M_off * (shcrWRoCost b nIO).steps + M_on * (shcrWOnCost b n nIO).steps
    let bulkB := M_off * (shcrWRoCost b nIO).bulk + M_on * (shcrWOnCost b n nIO).bulk
    let qB := M_off * (shcrWRoCost b nIO).q + M_on * (shcrWOnCost b n nIO).q
    let heapB := M_off * (shcrWRoCost b nIO).heap + M_on * (shcrWOnCost b n nIO).heap
    ∃ (hQ : Fits w (b.q_total + 1))
      (hFit : shcrBInit b n + 2 * (shcrWOnCost b n nIO).steps + shcrAMax n < 2 ^ w),
      let D := shcrDriver2Spec (Q_eff := Q_eff) (stepB := stepB) (bulkB := bulkB)
        (qB := qB) (heapB := heapB) (tb? := tb?) (sIdx := sIdx) (S := S) (b := b)
        hWin.1 hS hnLo hnHi hQ hFit
      bootLen D.prog < 2 ^ 32 ∧
      Fits w (2 ^ (w - 4) + D.layout.frameBase + D.maxAddr) ∧
      (bootLen D.prog + (12 * wordsFor w ramWireMin + 39) + T_A + D.budgetB1 +
        dispatchOverhead D_A * (Q_eff + 1) + (7 * D.backupLen + 6)) +
      ((7 * wordsFor w ramWireMin + 7 * D.backupLen + 40) + T_A + D.budgetB2 +
        dispatchOverhead D_A * (Q_eff + 1)) ≤ 2 * pqxdhTimeH S b b.q_ro T_A nIO ∧
      ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size + 2 ^ 21 +
        (BitCodec.encode ([] : Bytes)).length + (BitCodec.encode ([] : Bytes)).length ≤
        pqxdhDescH (2 ^ 27) D_A := by
  dsimp only
  let nIO := n + 2 ^ 18
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let Q_eff := min b.q_total (M_off + M_on)
  let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  let SumL := (M_off + M_on) * L
  have hw64 : 64 ≤ w := hWin.1
  have hQ : Fits w (b.q_total + 1) := ShcrProg.fits_qTotal_succ_of_ramWidthOK hWin hOK
  have h2TimeLt : 2 * pqxdhTimeH S b b.q_ro T_A nIO < 2 ^ (w - 6) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 (pqxdhTimeH_le_pqxdhAddrBudget S b T_A nIO))
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl : 2 ≤ 16))
        (Nat.le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1))))
      (pqxdhAddrBudget_lt_pow_w_sub_6 hWin hOK)
  have hCaps := shcr_nIO_caps n
  have hFit : shcrBInit b n + 2 * (shcrWOnCost b n nIO).steps + shcrAMax n < 2 ^ w := by
    have h2w58 : 2 ^ 58 ≤ 2 ^ (w - 6) := Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_sub_of_add_le hw64)
    have hAMaxLt : shcrAMax n < 2 ^ (w - 6) :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans hCaps.1.1.2 (Nat.mul_le_mul_left 5 (Nat.add_le_add_right hnHi _)))
        (Nat.le_of_sub_eq_zero rfl : 5 * (ramWireMax + 2 ^ 18) < 2 ^ 25))
        (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_of_sub_eq_zero rfl : 25 ≤ 58)) h2w58)
    have hQT1 : b.q_total + 1 ≤ 2 * pqxdhTimeH S b b.q_ro T_A nIO :=
      Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos nIO)) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 1023)))
        (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)))
    have hBLe : shcrBInit b n < 2 ^ (w - 6) :=
      Nat.max_lt.2 ⟨Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (Nat.lt_succ_self 1) (Nat.le_of_sub_eq_zero rfl : 33 ≤ 58)) h2w58,
        Nat.max_lt.2 ⟨Nat.lt_of_le_of_lt hQT1 h2TimeLt, hAMaxLt⟩⟩
    have hOnQ := shcr_onS_q8_bound (L_le_sumL_add_5 M_off M_on) (shcr_hMax_le_two_L b) hCaps.1.2
    have hOnSmall : 2 * (shcrWOnCost b n nIO).steps ≤ 2 * pqxdhTimeH S b b.q_ro T_A nIO :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl : 2 ≤ 32)) (Nat.le_trans hOnQ
        (Nat.le_trans (q8_le_c_budget (stepCostBudget_split_ge_sumL S b b.q_ro)
          (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl)
          (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl))
          (Nat.le_trans (Nat.le_add_left _ (2 * T_A)) (two_pqxdhTimeH_ge S b T_A nIO))))
    have h3Le : 2 ^ (w - 6) + 2 ^ (w - 6) + 2 ^ (w - 6) ≤ 2 ^ w :=
      Nat.le_trans (show 2 ^ (w - 6) + 2 ^ (w - 6) + 2 ^ (w - 6) ≤ 2 ^ (w - 6) * 4 by
        rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; exact Nat.le_add_right _ _)
        (by rw [pow_sub_six_mul hw64, ← pow_sub_four_mul hw64]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ 15))
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add hBLe (Nat.lt_of_le_of_lt hOnSmall h2TimeLt)) hAMaxLt) h3Le
  have hnIOGe : 2 ^ 18 ≤ nIO := Nat.le_add_left _ _
  have hChMaxLe : shcrChMaxBits n ≤ nIO := by
    change 9 * max 16384 (n / 9) + 1 ≤ n + 2 ^ 18
    have h1 := Nat.mul_le_mul_left 9 (Nat.max_le.2 ⟨Nat.le_add_right 16384 (n / 9), Nat.le_add_left (n / 9) 16384⟩)
    rw [Nat.mul_add, Nat.add_comm (9 * 16384)] at h1
    refine Nat.le_trans (Nat.add_le_add_right h1 1) ?_
    rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_div_le n 9) (Nat.le_of_sub_eq_zero rfl)
  let p := shcrWitnessProg tb? sIdx S b
  let lo := drv2MinLo p (shcrCallDepth b) shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema (keyIndQuerySchema S) keyIndRespSchema
  let prog := drv2Prog w lo p shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema (keyIndQuerySchema S) keyIndRespSchema
    (n + shcrRespMaxBits) (shcrChMaxBits n) (shcrOutMaxBits n) idWInit idWHandle1 idWOnHalt1 idWResume idWHandle2 idWFinish
  have hProgSize : prog.size = 91 := by dsimp only [prog, p]; rw [drv2Prog_size, shcrWitnessProg_size]
  have hTotalI : totalInstrs prog ≤ 98000 :=
    drv2Prog_shcrWitness_totalInstrs_le w lo tb? sIdx S b (n + shcrRespMaxBits) (shcrChMaxBits n) (shcrOutMaxBits n)
  have hBootLen : bootLen prog ≤ 1176319 := by unfold bootLen; rw [hProgSize]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 12 hTotalI) _
  have hStepMult := shcrWitnessProg_progStepMult tb? sIdx S b
  have hIter2 : drvLoopIterBaseSteps w n (n + shcrRespMaxBits) p idWHandle2 (keyIndQuerySchema S) keyIndRespSchema ≤ 85 * nIO := by
    have hNLoc78 : (p[idWHandle2]?.map FFunc.nLocals).getD 0 ≤ 12 := by dsimp only [p]; rw [shcrWitnessProg_get_78]; exact Nat.le_refl _
    refine Nat.le_trans (drvLoopIterBaseSteps_keyInd_le S hw64 hNLoc78) ?_
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 7612 ≤ 2 ^ 18)
      (Nat.le_trans hnIOGe (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 4)))) _) (by rw [← Nat.add_mul])
  have hIter1 : drvStage1IterBaseSteps w n (n + shcrRespMaxBits) p idWHandle1 (keyIndQuerySchema S) keyIndRespSchema ≤ 85 * nIO := by
    have hNLoc75 : (p[idWHandle1]?.map FFunc.nLocals).getD 0 ≤ 12 := by dsimp only [p]; rw [shcrWitnessProg_get_75]; exact Nat.le_refl _
    have hDiff : drvStage1IterBaseSteps w n (n + shcrRespMaxBits) p idWHandle1 (keyIndQuerySchema S) keyIndRespSchema =
        drvLoopIterBaseSteps w n (n + shcrRespMaxBits) p idWHandle1 (keyIndQuerySchema S) keyIndRespSchema + 4 := by
      unfold drvStage1IterBaseSteps drvLoopIterBaseSteps
      rw [show (36 : Nat) = 32 + 4 from rfl, Nat.add_right_comm 32 4, Nat.add_right_comm _ 4, Nat.add_right_comm _ 4]
    rw [hDiff]
    exact Nat.le_trans (Nat.add_le_add_right (drvLoopIterBaseSteps_keyInd_le S hw64 hNLoc75) 4)
      (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 7616 ≤ 2 ^ 18)
        (Nat.le_trans hnIOGe (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 4)))) _) (by rw [← Nat.add_mul]))
  have hLoLe : lo ≤ 500 + 37 * (M_on + 2 * L + 22) := by
    dsimp only [lo, drv2MinLo, p]; rw [shcrWitnessProg_progMaxOwnRegs, shcrWitnessProg_progMaxLocals]
    have hLeft : 53 + (M_on + 2 * Nat.log2 (M_off + M_on + 2) + 20) * (29 + 8) ≤ 200 + 37 * (M_on + 2 * L + 22) := by
      rw [Nat.mul_comm _ 37]
      exact Nat.add_le_add (Nat.le_of_sub_eq_zero rfl : 53 ≤ 200) (Nat.mul_le_mul_left 37 (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (log2_le_L M_off M_on)) M_on) (Nat.le_of_sub_eq_zero rfl : 20 ≤ 22)))
    have hMax := Nat.max_le.2 ⟨hLeft, Nat.le_trans (shcr_drv2CodecRegs_le S) (Nat.le_add_right 200 _)⟩
    dsimp only [drvFP, drvScratch, shcrCallDepth]
    exact Nat.le_trans (Nat.add_le_add_left hMax _) (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.le_of_sub_eq_zero rfl : 4 + 18 + 200 ≤ 500) _)
  have hCallInit : drvCallSteps p idWInit shcrWInitCost ≤ 2300 := by unfold drvCallSteps; dsimp only [p]; rw [hStepMult, shcrWitnessProg_get_74]; exact Nat.le_of_sub_eq_zero rfl
  have hCallHalt : drvCallSteps p idWOnHalt1 shcrWOnHalt1Cost ≤ 1300 := by unfold drvCallSteps; dsimp only [p]; rw [hStepMult, shcrWitnessProg_get_76]; exact Nat.le_of_sub_eq_zero rfl
  have hCallRes : drvCallSteps p idWResume (shcrWResumeCost b n nIO) = 32 * (shcrWResumeCost b n nIO).steps + 12 + 2 := by unfold drvCallSteps; dsimp only [p]; rw [hStepMult, shcrWitnessProg_get_77]; rfl
  have hCallFin : drvCallSteps p idWFinish (shcrWFinishCost b n nIO) = 32 * (shcrWFinishCost b n nIO).steps + 5 + 2 := by unfold drvCallSteps; dsimp only [p]; rw [hStepMult, shcrWitnessProg_get_79]; rfl
  exact ⟨hQ, hFit, shcr_budget_domination_nat hWin hFitDA hnIOGe (Nat.le_add_right _ _)
    (Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : shcrRespMaxBits ≤ 2 ^ 18) n) hChMaxLe
    (drvLoopIterBaseBulk_keyInd_le hw64) (drvLoopIterBaseHeap_keyInd_le S hw64) h2TimeLt hCaps
    hProgSize hTotalI hBootLen hStepMult hCallInit hCallHalt hCallRes hCallFin hIter1 hIter2 hLoLe⟩

/-! ## Section 4: Transducer Equivalence, Guard Preservation, `TargetRAMWithin2` Tightening, & `shcr_ram_witness_27` -/

/-! ### 4.2 Exact Transducer Equivalence to `ShcrEquiv.{runShcrStage1, runShcrStage2}` -/

private def mapPausedAdv {S : Setup} : PausedAdv (keyIndSpec S) Bool → ShcrPausedAdv S
  | .halted => .halted
  | .paused q k => .paused q (fun r => simulateQ (guardRespImpl S) (k (guardResp r)))

private theorem shcrHandle1Spec_roQuery_ne_inr {S : Setup}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (st : ShcrPureState S)
    {gq : KeyIndQuery S} (hRo : isRoQuery gq = true) {ch : Bytes} {st' : ShcrPureState S} :
    Sum.inr (ch, st') ∉ support (shcrHandle1Spec primQueryOp tb? sIdx b st gq) := by
  rcases eq_roQuery_of_isRoQuery hRo with ⟨secrets, rfl⟩
  intro hMem; dsimp only [shcrHandle1Spec, ShcrEntryEval.dispatchSpec] at hMem
  rcases (mem_support_map_iff' _ _ _).mp hMem with ⟨_, hMid, hEq⟩
  rcases (mem_support_map_iff' _ _ _).mp hMid with ⟨⟨dk, rc⟩, _, rfl⟩; cases hEq

private theorem keyInd_query_step {S : Setup} {b : QueryBudget}
    {gq : KeyIndQuery S} {k : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool}
    {mOn mOff qOn qOff : Nat}
    (hBOn : (OracleComp.queryBind (spec := unifSpec + keyIndSpec S) (.inr gq) k).IsQueryBoundP
      isKeyIndOnlineQuery qOn)
    (hBOff : (OracleComp.queryBind (spec := unifSpec + keyIndSpec S) (.inr gq) k).IsQueryBoundP
      isKeyIndRoQuery qOff)
    (hLeOn : mOn + qOn ≤ min b.q_on b.q_total) (hLeOff : mOff + qOff ≤ min b.q_ro b.q_total) :
    (isRoQuery gq = false →
      mOn < min b.q_on b.q_total ∧ mOn + 1 + (qOn - 1) ≤ min b.q_on b.q_total ∧
      (∀ r, (k r).IsQueryBoundP isKeyIndOnlineQuery (qOn - 1)) ∧
      (∀ r, (k r).IsQueryBoundP isKeyIndRoQuery qOff)) ∧
    (isRoQuery gq = true →
      mOff < min b.q_ro b.q_total ∧ mOff + 1 + (qOff - 1) ≤ min b.q_ro b.q_total ∧
      (∀ r, (k r).IsQueryBoundP isKeyIndOnlineQuery qOn) ∧
      (∀ r, (k r).IsQueryBoundP isKeyIndRoQuery (qOff - 1))) := by
  rw [isQueryBoundP_queryBind_iff] at hBOn hBOff
  constructor
  · intro hR
    have hOnQ := (isKeyIndOnlineQuery_iff_isRoQuery gq).mpr hR
    have hNotRo : ¬ isKeyIndRoQuery (.inr gq) := fun h =>
      Bool.noConfusion (hR.symm.trans ((isKeyIndRoQuery_iff_isRoQuery gq).mp h))
    simp only [hOnQ, hNotRo, not_true_eq_false, false_or, not_false_eq_true, true_or, ↓reduceIte] at hBOn hBOff
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hBOn.1) hLeOn,
      nat_add_one_add_sub_one_le hBOn.1 hLeOn, hBOn.2, hBOff.2⟩
  · intro hR
    have hRoQ := (isKeyIndRoQuery_iff_isRoQuery gq).mpr hR
    have hNotOn : ¬ isKeyIndOnlineQuery (.inr gq) := fun h =>
      Bool.noConfusion (hR.symm.trans ((isKeyIndOnlineQuery_iff_isRoQuery gq).mp h))
    simp only [hRoQ, hNotOn, not_true_eq_false, false_or, not_false_eq_true, true_or, ↓reduceIte] at hBOn hBOff
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hBOff.1) hLeOff,
      nat_add_one_add_sub_one_le hBOff.1 hLeOff, hBOn.2, hBOff.2⟩

private theorem keyInd_adv_bounds {S : Setup} {b : QueryBudget}
    (A : BoundedAdv (KeyIndAdversary S) b) :
    A.1.run.IsQueryBoundP isKeyIndOnlineQuery (min b.q_on b.q_total) ∧
    A.1.run.IsQueryBoundP isKeyIndRoQuery (min b.q_ro b.q_total) :=
  ⟨isQueryBoundP_min A.2.2.2.2.2
      (isQueryBoundP_mono_pred (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) _ _ A.2.2.2.2.1),
   isQueryBoundP_min A.2.1
      (isQueryBoundP_mono_pred (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) _ _ A.2.2.2.2.1)⟩

private theorem runStage2Loop_wHandle2_eq {S : Setup} (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (st : ShcrPureState S) (mOn mOff qOn qOff : Nat),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
      oa.IsQueryBoundP isKeyIndRoQuery qOff →
      mOn + qOn ≤ min b.q_on b.q_total →
      mOff + qOff ≤ min b.q_ro b.q_total →
      (fun p : Bool × ShcrWSt S => (p.1, p.2.1)) <$>
        (simulateQ (transducer1Impl (shcrWHandle2 tb? sIdx S b)) oa).run (st, mOn, mOff) =
        runShcrStage2Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) oa) st := by
  intro oa
  induction oa with
  | pure _ => intro _ _ _ _ _ _ _ _ _; rfl
  | queryBind q k ih =>
      intro st mOn mOff qOn qOff hBOn hBOff hLeOn hLeOff
      cases q with
      | inl u =>
          rw [isQueryBoundP_queryBind_iff] at hBOn hBOff
          simp only [isKeyIndOnlineQuery, isKeyIndRoQuery, not_false_eq_true, true_or, ↓reduceIte] at hBOn hBOff
          rw [simulateQ_guardRespImpl_inl]
          change (fun p : Bool × ShcrWSt S => (p.1, p.2.1)) <$>
              (OracleComp.queryBind (spec := unifSpec + primSpec) (.inl u) fun v =>
                (simulateQ (transducer1Impl (shcrWHandle2 tb? sIdx S b)) (k v)).run (st, mOn, mOff)) =
            OracleComp.queryBind (spec := unifSpec + primSpec) (.inl u) fun v =>
              runShcrStage2Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) (k v)) st
          rw [queryBind_eq_query_bind, queryBind_eq_query_bind, map_bind]
          congr 1; funext v
          exact ih v st mOn mOff qOn qOff (hBOn.2 v) (hBOff.2 v) hLeOn hLeOff
      | inr gq =>
          have hStep := keyInd_query_step hBOn hBOff hLeOn hLeOff
          have hArm : ∀ mOn' mOff',
              shcrWHandle2 tb? sIdx S b (st, mOn, mOff) gq =
                (fun p => (guardResp p.1, (p.2, mOn', mOff'))) <$> shcrHandle2Spec primQueryOp tb? sIdx b st gq →
              (∀ r st', (fun p : Bool × ShcrWSt S => (p.1, p.2.1)) <$>
                  (simulateQ (transducer1Impl (shcrWHandle2 tb? sIdx S b)) (k (guardResp r))).run (st', mOn', mOff') =
                runShcrStage2Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) (k (guardResp r))) st') →
              (fun p : Bool × ShcrWSt S => (p.1, p.2.1)) <$>
                (simulateQ (transducer1Impl (shcrWHandle2 tb? sIdx S b)) (.queryBind (.inr gq) k)).run (st, mOn, mOff) =
              runShcrStage2Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) (.queryBind (.inr gq) k)) st := by
            intro mOn' mOff' hH2 hRec
            rw [simulateQ_guardRespImpl_inr]
            change (fun p : Bool × ShcrWSt S => (p.1, p.2.1)) <$>
                (shcrWHandle2 tb? sIdx S b (st, mOn, mOff) gq >>= fun p =>
                  (simulateQ (transducer1Impl (shcrWHandle2 tb? sIdx S b)) (k p.1)).run p.2) =
              shcrHandle2Spec primQueryOp tb? sIdx b st gq >>= fun p =>
                runShcrStage2Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) (k (guardResp p.1))) p.2
            rw [map_bind, hH2]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
            congr 1; funext p; simpa only [map_eq_bind_pure_comp, Function.comp_def] using hRec p.1 p.2
          cases hR : isRoQuery gq
          · have hS := hStep.1 hR
            exact hArm (mOn + 1) mOff (by unfold shcrWHandle2; simp only [hR, Bool.false_eq_true, ↓reduceIte, hS.1])
              fun r st' => ih (guardResp r) st' (mOn + 1) mOff (qOn - 1) qOff (hS.2.2.1 _) (hS.2.2.2 _) hS.2.1 hLeOff
          · have hS := hStep.2 hR
            exact hArm mOn (mOff + 1) (by unfold shcrWHandle2; simp only [hR, ↓reduceIte, hS.1])
              fun r st' => ih (guardResp r) st' mOn (mOff + 1) qOn (qOff - 1) (hS.2.2.1 _) (hS.2.2.2 _) hLeOn hS.2.1

private def ShcrWStage2Ready (S : Setup) (b : QueryBudget)
    (pst : ShcrWSt S × PausedAdv (keyIndSpec S) Bool) : Prop :=
  match pst.2 with
  | .halted => True
  | .paused _ k =>
      ∃ qOn qOff,
        pst.1.2.1 + 1 + qOn ≤ min b.q_on b.q_total ∧
        pst.1.2.2 + qOff ≤ min b.q_ro b.q_total ∧
        (∀ r, (k r).IsQueryBoundP isKeyIndOnlineQuery qOn) ∧
        (∀ r, (k r).IsQueryBoundP isKeyIndRoQuery qOff)

private theorem runStage1Loop_pure {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {OutA Ch St : Type}
    (h1 : St → (q : G.Domain) → OracleComp (unifSpec + W) ((G.Range q × St) ⊕ (Ch × St)))
    (ep : St → OutA → OracleComp (unifSpec + W) (Ch × St)) (aOut : OutA) (s : St) :
    runStage1Loop h1 ep (.pure aOut) s = (do let (ch, s') ← ep s aOut; pure (ch, (s', .halted))) := rfl

private theorem runStage1Loop_inr {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {OutA Ch St : Type}
    (h1 : St → (q : G.Domain) → OracleComp (unifSpec + W) ((G.Range q × St) ⊕ (Ch × St)))
    (ep : St → OutA → OracleComp (unifSpec + W) (Ch × St))
    (q : G.Domain) (k : G.Range q → OracleComp (unifSpec + G) OutA) (s : St) :
    runStage1Loop h1 ep (.queryBind (.inr q) k) s =
      (do match ← h1 s q with
          | .inl (ans, s') => runStage1Loop h1 ep (k ans) s'
          | .inr (ch, s') => pure (ch, (s', .paused q k))) := by
  rw [Computational.Proofs.WordRAMVM.Stdlib.Transducer.runStage1Loop_eq_splitBurst,
    show Computational.Proofs.WordRAMVM.Stdlib.Transducer.splitBurst (.queryBind (.inr q) k) =
      pure (.query q k) from rfl, simulateQ_pure, pure_bind]
  congr 1

private theorem runShcrStage1Loop_inr {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emit : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (q : KeyIndQuery S) (k : KeyIndResponse → OracleComp (unifSpec + keyIndSpec S) Bool)
    (st : ShcrPureState S) :
    runShcrStage1Loop emit tb? sIdx b (.queryBind (.inr q) k) st =
      (do match ← shcrHandle1Spec emit tb? sIdx b st q with
          | .inl (ans, st') => runShcrStage1Loop emit tb? sIdx b (k ans) st'
          | .inr (ch, st') => pure (ch, (st', .paused q k))) := by
  rw [runShcrStage1Loop.eq_3]
  congr 1

private theorem runStage1Loop_wHandle1_eq_and_ready {S : Setup} (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (st : ShcrPureState S) (mOn mOff qOn qOff : Nat),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
      oa.IsQueryBoundP isKeyIndRoQuery qOff →
      mOn + qOn ≤ min b.q_on b.q_total →
      mOff + qOff ≤ min b.q_ro b.q_total →
      ((fun p : Bytes × (ShcrWSt S × PausedAdv (keyIndSpec S) Bool) =>
          (p.1, (p.2.1.1, mapPausedAdv p.2.2))) <$>
          runStage1Loop (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 oa (st, mOn, mOff) =
        runShcrStage1Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) oa) st) ∧
      (∀ p ∈ support (runStage1Loop (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 oa (st, mOn, mOff)),
        ShcrWStage2Ready S b p.2) := by
  intro oa
  induction oa with
  | pure aOut =>
      intro st mOn mOff _ _ _ _ _ _
      exact ⟨rfl, fun p hp => by
        rw [runStage1Loop_pure] at hp
        dsimp only [shcrWOnHalt1, shcrOnHalt1Spec] at hp
        rw [map_pure, pure_bind, mem_support_pure_iff] at hp; subst hp; trivial⟩
  | queryBind q k ih =>
      intro st mOn mOff qOn qOff hBOn hBOff hLeOn hLeOff
      cases q with
      | inl u =>
          rw [isQueryBoundP_queryBind_iff] at hBOn hBOff
          simp only [isKeyIndOnlineQuery, isKeyIndRoQuery, not_false_eq_true, true_or, ↓reduceIte] at hBOn hBOff
          have hIH := fun v => ih v st mOn mOff qOn qOff (hBOn.2 v) (hBOff.2 v) hLeOn hLeOff
          refine ⟨?_, fun p hp => ?_⟩
          · rw [simulateQ_guardRespImpl_inl]
            change (fun p : Bytes × (ShcrWSt S × PausedAdv (keyIndSpec S) Bool) =>
                (p.1, (p.2.1.1, mapPausedAdv p.2.2))) <$>
                (OracleComp.queryBind (spec := unifSpec + primSpec) (.inl u) fun v =>
                  runStage1Loop (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 (k v) (st, mOn, mOff)) =
              OracleComp.queryBind (spec := unifSpec + primSpec) (.inl u) fun v =>
                runShcrStage1Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) (k v)) st
            rw [queryBind_eq_query_bind, queryBind_eq_query_bind, map_bind]
            congr 1; funext v; exact (hIH v).1
          · change p ∈ support (OracleComp.queryBind (spec := unifSpec + primSpec) (.inl u) fun v =>
                runStage1Loop (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 (k v) (st, mOn, mOff)) at hp
            rw [queryBind_eq_query_bind, mem_support_bind_iff] at hp
            rcases hp with ⟨v, _, hkv⟩; exact (hIH v).2 p hkv
      | inr gq =>
          have hStep := keyInd_query_step hBOn hBOff hLeOn hLeOff
          have hArm : ∀ mOn' mOff',
              shcrWHandle1 tb? sIdx S b (st, mOn, mOff) gq =
                (fun out => match out with | .inl (r, st') => .inl (guardResp r, (st', mOn', mOff')) | .inr (pk, st') => .inr (pk, (st', mOn, mOff))) <$>
                  shcrHandle1Spec primQueryOp tb? sIdx b st gq →
              (∀ r st',
                ((fun p : Bytes × (ShcrWSt S × PausedAdv (keyIndSpec S) Bool) => (p.1, (p.2.1.1, mapPausedAdv p.2.2))) <$>
                  runStage1Loop (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 (k (guardResp r)) (st', mOn', mOff') =
                  runShcrStage1Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) (k (guardResp r))) st') ∧
                (∀ p ∈ support (runStage1Loop (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 (k (guardResp r)) (st', mOn', mOff')),
                  ShcrWStage2Ready S b p.2)) →
              (∀ pk st', Sum.inr (pk, st') ∈ support (shcrHandle1Spec primQueryOp tb? sIdx b st gq) →
                ShcrWStage2Ready S b ((st', mOn, mOff), .paused gq k)) →
              ((fun p : Bytes × (ShcrWSt S × PausedAdv (keyIndSpec S) Bool) => (p.1, (p.2.1.1, mapPausedAdv p.2.2))) <$>
                runStage1Loop (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 (.queryBind (.inr gq) k) (st, mOn, mOff) =
                runShcrStage1Loop primQueryOp tb? sIdx b (simulateQ (guardRespImpl S) (.queryBind (.inr gq) k)) st) ∧
              (∀ p ∈ support (runStage1Loop (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 (.queryBind (.inr gq) k) (st, mOn, mOff)),
                ShcrWStage2Ready S b p.2) := by
            intro mOn' mOff' hH1 hRec hInr
            refine ⟨?_, fun p hp => ?_⟩
            · rw [simulateQ_guardRespImpl_inr, runStage1Loop_inr, runShcrStage1Loop_inr, hH1]
              simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
              congr 1; funext out; cases out with
              | inl rSt => simpa only [map_eq_bind_pure_comp, Function.comp_def] using (hRec rSt.1 rSt.2).1
              | inr _ => rfl
            · rw [runStage1Loop_inr, hH1] at hp
              simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, mem_support_bind_iff] at hp
              rcases hp with ⟨out, hMemOut, hOut⟩; cases out with
              | inl rSt => exact (hRec rSt.1 rSt.2).2 p hOut
              | inr pkSt => rw [mem_support_pure_iff] at hOut; subst hOut; exact hInr pkSt.1 pkSt.2 hMemOut
          cases hR : isRoQuery gq
          · have hS := hStep.1 hR
            exact hArm (mOn + 1) mOff (by unfold shcrWHandle1; simp only [hR, Bool.false_eq_true, ↓reduceIte, hS.1]; rfl)
              (fun r st' => ih (guardResp r) st' (mOn + 1) mOff (qOn - 1) qOff (hS.2.2.1 _) (hS.2.2.2 _) hS.2.1 hLeOff)
              (fun _ _ _ => ⟨qOn - 1, qOff, hS.2.1, hLeOff, hS.2.2.1, hS.2.2.2⟩)
          · have hS := hStep.2 hR
            exact hArm mOn (mOff + 1) (by unfold shcrWHandle1; simp only [hR, ↓reduceIte, hS.1]; rfl)
              (fun r st' => ih (guardResp r) st' mOn (mOff + 1) qOn (qOff - 1) (hS.2.2.1 _) (hS.2.2.2 _) hLeOn hS.2.1)
              (fun _ _ hMemOut => False.elim (shcrHandle1Spec_roQuery_ne_inr tb? sIdx b st hR hMemOut))

private theorem runTransducer2Stage1_w_eq {S : Setup} (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) (x1 : Bytes × Bytes) :
    (fun p : Bytes × (ShcrWSt S × PausedAdv (keyIndSpec S) Bool) =>
        (p.1, (p.2.1.1, mapPausedAdv p.2.2))) <$>
      runTransducer2Stage1 (shcrWInit S tb?) (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1 A.1.run x1 =
      runShcrStage1 primQueryOp tb? sIdx b (A_guarded A).1.run x1 := by
  obtain ⟨hBOn, hBOff⟩ := keyInd_adv_bounds A
  simp only [runTransducer2Stage1, runShcrStage1, shcrWInit, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def, A_guarded]
  congr 1; funext st0
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    (runStage1Loop_wHandle1_eq_and_ready tb? sIdx b A.1.run st0 0 0
      (min b.q_on b.q_total) (min b.q_ro b.q_total) hBOn hBOff
      (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))).1

private theorem runTransducer2Stage1_w_ready {S : Setup} (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) (x1 : Bytes × Bytes)
    {p : Bytes × (ShcrWSt S × PausedAdv (keyIndSpec S) Bool)}
    (hp : p ∈ support (runTransducer2Stage1 (shcrWInit S tb?) (shcrWHandle1 tb? sIdx S b)
      shcrWOnHalt1 A.1.run x1)) :
    ShcrWStage2Ready S b p.2 := by
  obtain ⟨hBOn, hBOff⟩ := keyInd_adv_bounds A
  simp only [runTransducer2Stage1, shcrWInit, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def, mem_support_bind_iff] at hp
  rcases hp with ⟨st0, _, hLoop⟩
  exact (runStage1Loop_wHandle1_eq_and_ready tb? sIdx b A.1.run st0 0 0
    (min b.q_on b.q_total) (min b.q_ro b.q_total) hBOn hBOff
    (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))).2 p hLoop

private theorem runTransducer2Stage2_w_eq {S : Setup} (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) {pst : ShcrWSt S × PausedAdv (keyIndSpec S) Bool}
    (hReady : ShcrWStage2Ready S b pst) (x2 : Bytes × Bytes) :
    runTransducer2Stage2 shcrWResume (shcrWHandle2 tb? sIdx S b) (shcrWFinish b)
      (shcrWEarlyFinish b) pst x2 =
      runShcrStage2 primQueryOp tb? sIdx b (pst.1.1, mapPausedAdv pst.2) x2 := by
  rcases pst with ⟨⟨st, mOn, mOff⟩, pa⟩
  cases pa with
  | halted => rfl
  | paused q k =>
      rcases hReady with ⟨qOn, qOff, hLeOn, hLeOff, hBOn, hBOff⟩
      simp only [runTransducer2Stage2, runShcrStage2, mapPausedAdv, shcrWResume,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      congr 1; funext rSt
      have hLoop := runStage2Loop_wHandle2_eq tb? sIdx b (k (guardResp rSt.1)) rSt.2
        (mOn + 1) mOff qOn qOff (hBOn _) (hBOff _) hLeOn hLeOff
      have hBind : ((simulateQ (transducer1Impl (shcrWHandle2 tb? sIdx S b))
            (k (guardResp rSt.1))).run (rSt.2, mOn + 1, mOff)) >>=
            (fun x => shcrWFinish b x.2 x.1) =
          ((fun p : Bool × ShcrWSt S => (p.1, p.2.1)) <$>
            (simulateQ (transducer1Impl (shcrWHandle2 tb? sIdx S b))
              (k (guardResp rSt.1))).run (rSt.2, mOn + 1, mOff)) >>=
            (fun x => shcrFinishSpec primQueryOp b x.2 x.1) := by
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, shcrWFinish]
      rw [hBind, hLoop]

private theorem runTransducer2Stage1_w_queryBound {S : Setup} (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) (x1 : Bytes × Bytes) :
    (runTransducer2Stage1 (shcrWInit S tb?) (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1
      A.1.run x1).IsQueryBoundP (fun q => q.isRight = true) (primQueryBudget S b) := by
  have hB := (shcrFunVMAdv_bounded tb? sIdx S b (A_guarded A)).1.1 x1.1 x1.2
  simp only [shcrFunVMAdv] at hB
  have hB' : (ShcrEquiv.attachSupport (runShcrStage1 primQueryOp tb? sIdx b
      (A_guarded A).1.run x1)).IsQueryBoundP (fun q => _root_.SignalPqxdh.isPrimQuery₀ q = true)
      (primQueryBudget S b) := isQueryBoundP_map_inv _ _ _ hB
  rw [ShcrEquiv.isQueryBoundP_attachSupport_iff] at hB'
  have hB'' : (runShcrStage1 primQueryOp tb? sIdx b (A_guarded A).1.run x1).IsQueryBoundP
      (fun q => q.isRight = true) (primQueryBudget S b) :=
    isQueryBoundP_mono_pred (fun q hq => by cases q <;> simp [_root_.SignalPqxdh.isPrimQuery₀] at hq ⊢) _ _ hB'
  rw [← runTransducer2Stage1_w_eq tb? sIdx b A x1] at hB''
  exact isQueryBoundP_map_inv _ _ _ hB''

private theorem runTransducer2Stage2_w_queryBound {S : Setup} (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) (x1 : Bytes × Bytes)
    {p : Bytes × (ShcrWSt S × PausedAdv (keyIndSpec S) Bool)}
    (hp : p ∈ support (runTransducer2Stage1 (shcrWInit S tb?) (shcrWHandle1 tb? sIdx S b)
      shcrWOnHalt1 A.1.run x1))
    (x2 : Bytes × Bytes) :
    (runTransducer2Stage2 shcrWResume (shcrWHandle2 tb? sIdx S b) (shcrWFinish b)
      (shcrWEarlyFinish b) p.2 x2).IsQueryBoundP (fun q => q.isRight = true) (primQueryBudget S b) := by
  have hReady := runTransducer2Stage1_w_ready tb? sIdx b A x1 hp
  rw [runTransducer2Stage2_w_eq tb? sIdx b hReady x2]
  have hMem1 : (p.1, (p.2.1.1, mapPausedAdv p.2.2)) ∈
      support (runShcrStage1 primQueryOp tb? sIdx b (A_guarded A).1.run x1) := by
    rw [← runTransducer2Stage1_w_eq tb? sIdx b A x1]
    exact (mem_support_map_iff' _ _ _).mpr ⟨p, hp, rfl⟩
  have hMid := ShcrEquiv.runShcrStage1_mem_support_midInv tb? sIdx b (A_guarded A) x1 hMem1
  have hB := (shcrFunVMAdv_bounded tb? sIdx S b (A_guarded A)).1.2
    ⟨(p.2.1.1, mapPausedAdv p.2.2), hMid⟩ x2.1 x2.2
  simp only [shcrFunVMAdv] at hB
  exact isQueryBoundP_mono_pred
    (fun q hq => by cases q <;> simp [_root_.SignalPqxdh.isPrimQuery₀] at hq ⊢) _ _ hB

/-! ### 4.3 Honest Response Guard Preservation -/

private theorem probComp_bind_congr_support {α β : Type} :
    ∀ {m : ProbComp α} {f g : α → ProbComp β}, (∀ x ∈ support m, f x = g x) → (m >>= f) = (m >>= g) := by
  intro m; induction m with
  | pure a => intro _ _ h; exact h a (by simp)
  | liftBind u k ih =>
      intro f g h; change OracleComp.queryBind u (fun v => k v >>= f) = OracleComp.queryBind u (fun v => k v >>= g)
      congr 1; funext v; exact ih v fun x hx => h x (PFunctor.FreeM.mem_support_liftBind.mpr ⟨v, hx⟩)

private theorem simulateQ_primBaseImpl_embedUnif {α : Type} (P : Primitives) :
    ∀ (mx : ProbComp α), simulateQ (primBaseImpl P) (embedUnif mx) = mx := by
  intro mx; induction mx with
  | pure _ => rfl
  | liftBind u k ih =>
      change OracleComp.queryBind u (fun v => simulateQ (primBaseImpl P) (embedUnif (k v))) = OracleComp.queryBind u k
      congr 1; funext v; exact ih v

private theorem primBaseImpl_apply_inr (P : Primitives) (q : PrimQuery) :
    primBaseImpl P (.inr q) = _root_.SignalPqxdh.primImpl P q := rfl
private theorem stateT_run_liftM_pure {σ α : Type} (mx : OracleComp PrimBaseSpec α) (s : σ) :
    (liftM mx : StateT σ (OracleComp PrimBaseSpec) α).run s = mx >>= fun a => pure (a, s) := by
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run]
private theorem liftShCrBasePrim_run {S : Setup} {Base α : Type}
    (m : StateT Base (OracleComp PrimBaseSpec) α) (hst : _root_.SignalPqxdh.Security.RoKem.ShCrState S Base) :
    (_root_.SignalPqxdh.Security.RoKem.liftShCrBasePrim m).run hst =
      m.run hst.base >>= fun (a, b') => pure (a, { hst with base := b' }) := rfl

private theorem findMPrim_mem_list {α : Type} (P : Primitives) (p : α → OracleComp PrimBaseSpec Bool) :
    ∀ (xs : List α) {x : α}, some x ∈ support (simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.findMPrim p xs)) → x ∈ xs := by
  intro xs; induction xs with
  | nil => intro _ hx; simp [_root_.SignalPqxdh.Security.findMPrim] at hx
  | cons a as ih =>
      intro x hx; simp only [_root_.SignalPqxdh.Security.findMPrim, simulateQ_bind, mem_support_bind_iff] at hx
      rcases hx with ⟨b, _, hb⟩; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb; exact List.mem_cons_of_mem a (ih hb)
      · simp only [↓reduceIte, simulateQ_pure, mem_support_pure_iff, Option.some.injEq] at hb; subst hb; exact List.mem_cons_self

private theorem simulateQ_primBaseImpl_primQ (P : Primitives) (q : PrimQuery) :
    simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.primQ q) = _root_.SignalPqxdh.primImpl P q := by
  simp [_root_.SignalPqxdh.Security.primQ, primBaseImpl]

private def primEval (P : Primitives) : (q : PrimQuery) → primSpec.Range q
  | .x25519 sk pk => P.x25519 sk pk | .x25519Base sk => P.x25519Base sk | .isCanonical pk => P.isCanonical pk
  | .pow8 pk => P.pow8 pk | .sigPkGen sk => P.sigPkGen sk | .sigSign sk m r => P.sigSign sk m r
  | .sigVerify pk m s => P.sigVerify pk m s | .kemKeyGen s => P.kemKeyGen s | .kemEncaps pk c => P.kemEncaps pk c
  | .kemDecaps sk ct => P.kemDecaps sk ct | .hkdfDerive96 ikm => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh | .chainKdfSeed ck => P.chainKdfSeed ck
  | .chainKdfNext ck => P.chainKdfNext ck | .spqrInitSend p c => P.spqrInitSend p c
  | .spqrInitRecv p m => P.spqrInitRecv p m | .deriveMsgKeys s salt? => P.deriveMsgKeys s salt?
  | .aeadEnc mk ad pt => P.aeadEnc mk ad pt | .aeadDec mk ad ct => P.aeadDec mk ad ct

private theorem primImpl_eq_pure (P : Primitives) (q : PrimQuery) :
    _root_.SignalPqxdh.primImpl P q = pure (primEval P q) := by cases q <;> rfl

private theorem mem_support_stateT_pure {σ α : Type} {P : Primitives} {s : σ} {a : α} {out : α × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((pure a : StateT σ (OracleComp PrimBaseSpec) α).run s))) : out = (a, s) := by
  simpa only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] using h
private theorem mem_support_stateT_bind {σ α β : Type} {P : Primitives} {s : σ}
    {m : StateT σ (OracleComp PrimBaseSpec) α} {f : α → StateT σ (OracleComp PrimBaseSpec) β} {out : β × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((m >>= f).run s))) :
    ∃ x ∈ support (simulateQ (primBaseImpl P) (m.run s)), out ∈ support (simulateQ (primBaseImpl P) ((f x.1).run x.2)) := by
  simpa only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] using h
private theorem mem_support_stateT_liftM_bind {σ α β : Type} {P : Primitives} {s : σ}
    {m : OracleComp PrimBaseSpec α} {f : α → StateT σ (OracleComp PrimBaseSpec) β} {out : β × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((liftM m >>= f).run s))) :
    ∃ a ∈ support (simulateQ (primBaseImpl P) m), out ∈ support (simulateQ (primBaseImpl P) ((f a).run s)) := by
  simpa only [StateT.run_bind, stateT_run_liftM_pure, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] using h
private theorem mem_support_stateT_embedUnif_bind {σ α β : Type} {P : Primitives} {s : σ}
    {m : ProbComp α} {f : α → StateT σ (OracleComp PrimBaseSpec) β} {out : β × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((liftM (embedUnif m) >>= f).run s))) :
    ∃ a ∈ support m, out ∈ support (simulateQ (primBaseImpl P) ((f a).run s)) := by
  rcases mem_support_stateT_liftM_bind h with ⟨a, ha, hRest⟩; rw [simulateQ_primBaseImpl_embedUnif] at ha; exact ⟨a, ha, hRest⟩
private theorem mem_support_stateT_primQ_bind {σ β : Type} {P : Primitives} {s : σ}
    {q : PrimQuery} {f : primSpec.Range q → StateT σ (OracleComp PrimBaseSpec) β} {out : β × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((liftM (_root_.SignalPqxdh.Security.primQ q) >>= f).run s))) :
    out ∈ support (simulateQ (primBaseImpl P) ((f (primEval P q)).run s)) := by
  rcases mem_support_stateT_liftM_bind h with ⟨a, ha, hRest⟩
  rw [simulateQ_primBaseImpl_primQ, primImpl_eq_pure, mem_support_pure_iff] at ha; exact ha ▸ hRest
private theorem mem_support_stateT_set_bind {σ β : Type} {P : Primitives} {s s' : σ}
    {f : PUnit → StateT σ (OracleComp PrimBaseSpec) β} {out : β × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((set s' >>= f).run s))) :
    out ∈ support (simulateQ (primBaseImpl P) ((f ()).run s')) := by
  simpa only [StateT.run_bind, StateT.run_set, pure_bind] using h
private theorem mem_support_stateT_set_pure {σ α : Type} {P : Primitives} {s s' : σ} {r : α} {out : α × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((set s' >>= fun _ => (pure r : StateT σ (OracleComp PrimBaseSpec) α)).run s))) :
    out = (r, s') := by
  simpa only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, mem_support_pure_iff] using h
private theorem mem_support_stateT_get_bind {σ α : Type} {P : Primitives} {s : σ}
    {f : σ → StateT σ (OracleComp PrimBaseSpec) α} {out : α × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((get >>= f).run s))) :
    out ∈ support (simulateQ (primBaseImpl P) ((f s).run s)) := by
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using h
private theorem mem_support_pure {α : Type} {P : Primitives} {a out : α}
    (h : out ∈ support (simulateQ (primBaseImpl P) (pure a))) : out = a := by rwa [simulateQ_pure, mem_support_pure_iff] at h
private theorem mem_support_bind {α β : Type} {P : Primitives}
    {m : OracleComp PrimBaseSpec α} {f : α → OracleComp PrimBaseSpec β} {out : β}
    (h : out ∈ support (simulateQ (primBaseImpl P) (m >>= f))) :
    ∃ a ∈ support (simulateQ (primBaseImpl P) m), out ∈ support (simulateQ (primBaseImpl P) (f a)) := by
  rwa [simulateQ_bind, mem_support_bind_iff] at h
private theorem mem_support_embedUnif_bind {α β : Type} {P : Primitives}
    {m : ProbComp α} {f : α → OracleComp PrimBaseSpec β} {out : β}
    (h : out ∈ support (simulateQ (primBaseImpl P) (embedUnif m >>= f))) :
    ∃ a ∈ support m, out ∈ support (simulateQ (primBaseImpl P) (f a)) := by
  rcases mem_support_bind h with ⟨a, ha, hRest⟩; rw [simulateQ_primBaseImpl_embedUnif] at ha; exact ⟨a, ha, hRest⟩
private theorem mem_support_primQ_bind {α : Type} {P : Primitives}
    {q : PrimQuery} {f : primSpec.Range q → OracleComp PrimBaseSpec α} {out : α}
    (h : out ∈ support (simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.primQ q >>= f))) :
    out ∈ support (simulateQ (primBaseImpl P) (f (primEval P q))) := by
  rwa [simulateQ_bind, simulateQ_primBaseImpl_primQ, primImpl_eq_pure, pure_bind] at h
private theorem mem_support_primQ5_bind {α : Type} {P : Primitives} {q1 q2 q3 q4 q5 : PrimQuery}
    {f : primSpec.Range q1 → primSpec.Range q2 → primSpec.Range q3 → primSpec.Range q4 → primSpec.Range q5 → OracleComp PrimBaseSpec α} {out : α}
    (h : out ∈ support (simulateQ (primBaseImpl P)
      (_root_.SignalPqxdh.Security.primQ q1 >>= fun a1 => _root_.SignalPqxdh.Security.primQ q2 >>= fun a2 =>
       _root_.SignalPqxdh.Security.primQ q3 >>= fun a3 => _root_.SignalPqxdh.Security.primQ q4 >>= fun a4 =>
       _root_.SignalPqxdh.Security.primQ q5 >>= fun a5 => f a1 a2 a3 a4 a5))) :
    out ∈ support (simulateQ (primBaseImpl P) (f (primEval P q1) (primEval P q2) (primEval P q3) (primEval P q4) (primEval P q5))) :=
  mem_support_primQ_bind (mem_support_primQ_bind (mem_support_primQ_bind (mem_support_primQ_bind (mem_support_primQ_bind h))))
private theorem mem_support_bind3 {α β γ δ : Type} {P : Primitives}
    {m1 : OracleComp PrimBaseSpec α} {m2 : α → OracleComp PrimBaseSpec β} {m3 : α → β → OracleComp PrimBaseSpec γ}
    {f : α → β → γ → OracleComp PrimBaseSpec δ} {out : δ}
    (h : out ∈ support (simulateQ (primBaseImpl P) (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c))) :
    ∃ a, ∃ b, ∃ c ∈ support (simulateQ (primBaseImpl P) (m3 a b)), out ∈ support (simulateQ (primBaseImpl P) (f a b c)) := by
  rcases mem_support_bind h with ⟨a, _, h1⟩; rcases mem_support_bind h1 with ⟨b, _, h2⟩
  rcases mem_support_bind h2 with ⟨c, hc, h3⟩; exact ⟨a, b, c, hc, h3⟩
private theorem mem_support_unif2_bind {α β γ δ : Type} {P : Primitives}
    {m1 : ProbComp α} {m2 : α → ProbComp β} {m3 : α → β → OracleComp PrimBaseSpec γ}
    {f : α → β → γ → OracleComp PrimBaseSpec δ} {out : δ}
    (h : out ∈ support (simulateQ (primBaseImpl P) (embedUnif m1 >>= fun a => embedUnif (m2 a) >>= fun b => m3 a b >>= fun c => f a b c))) :
    ∃ a ∈ support m1, ∃ b ∈ support (m2 a), ∃ c, out ∈ support (simulateQ (primBaseImpl P) (f a b c)) := by
  rcases mem_support_embedUnif_bind h with ⟨a, ha, h1⟩; rcases mem_support_embedUnif_bind h1 with ⟨b, hb, h2⟩
  rcases mem_support_bind h2 with ⟨c, _, h3⟩; exact ⟨a, ha, b, hb, c, h3⟩
private theorem mem_support_unif_primQ_bind {α β : Type} {P : Primitives}
    {m : ProbComp α} {q : α → PrimQuery} {f : (a : α) → primSpec.Range (q a) → OracleComp PrimBaseSpec β} {out : β}
    (h : out ∈ support (simulateQ (primBaseImpl P) (embedUnif m >>= fun a => _root_.SignalPqxdh.Security.primQ (q a) >>= fun r => f a r))) :
    ∃ a ∈ support m, out ∈ support (simulateQ (primBaseImpl P) (f a (primEval P (q a)))) := by
  rcases mem_support_embedUnif_bind h with ⟨a, ha, h1⟩; exact ⟨a, ha, mem_support_primQ_bind h1⟩
private theorem mem_support_stateT_unif_primQ_bind {σ α β : Type} {P : Primitives} {s : σ}
    {m : ProbComp α} {q : α → PrimQuery} {f : (a : α) → primSpec.Range (q a) → StateT σ (OracleComp PrimBaseSpec) β} {out : β × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((liftM (embedUnif m) >>= fun a => liftM (_root_.SignalPqxdh.Security.primQ (q a)) >>= fun r => f a r).run s))) :
    ∃ a ∈ support m, out ∈ support (simulateQ (primBaseImpl P) ((f a (primEval P (q a))).run s)) := by
  rcases mem_support_stateT_embedUnif_bind h with ⟨a, ha, h1⟩; exact ⟨a, ha, mem_support_stateT_primQ_bind h1⟩
private theorem mem_support_stateT_primQ3_bind {σ β : Type} {P : Primitives} {s : σ} {q1 q2 q3 : PrimQuery}
    {f : primSpec.Range q1 → primSpec.Range q2 → primSpec.Range q3 → StateT σ (OracleComp PrimBaseSpec) β} {out : β × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P)
      ((liftM (_root_.SignalPqxdh.Security.primQ q1) >>= fun a1 => liftM (_root_.SignalPqxdh.Security.primQ q2) >>= fun a2 =>
        liftM (_root_.SignalPqxdh.Security.primQ q3) >>= fun a3 => f a1 a2 a3).run s))) :
    out ∈ support (simulateQ (primBaseImpl P) ((f (primEval P q1) (primEval P q2) (primEval P q3)).run s)) :=
  mem_support_stateT_primQ_bind (mem_support_stateT_primQ_bind (mem_support_stateT_primQ_bind h))
private theorem mem_support_stateT_primQ4_bind {σ β : Type} {P : Primitives} {s : σ} {q1 q2 q3 q4 : PrimQuery}
    {f : primSpec.Range q1 → primSpec.Range q2 → primSpec.Range q3 → primSpec.Range q4 → StateT σ (OracleComp PrimBaseSpec) β} {out : β × σ}
    (h : out ∈ support (simulateQ (primBaseImpl P)
      ((liftM (_root_.SignalPqxdh.Security.primQ q1) >>= fun a1 => liftM (_root_.SignalPqxdh.Security.primQ q2) >>= fun a2 =>
        liftM (_root_.SignalPqxdh.Security.primQ q3) >>= fun a3 => liftM (_root_.SignalPqxdh.Security.primQ q4) >>= fun a4 => f a1 a2 a3 a4).run s))) :
    out ∈ support (simulateQ (primBaseImpl P) ((f (primEval P q1) (primEval P q2) (primEval P q3) (primEval P q4)).run s)) :=
  mem_support_stateT_primQ_bind (mem_support_stateT_primQ3_bind h)
private theorem mem_support_ite_none_some {α : Type} {P : Primitives} {c : Bool}
    {k : OracleComp PrimBaseSpec (Option α)} {d : α}
    (h : some d ∈ support (simulateQ (primBaseImpl P) (if c then pure none else k))) :
    c = false ∧ some d ∈ support (simulateQ (primBaseImpl P) k) := by
  cases c with | true => cases mem_support_pure h | false => exact ⟨rfl, h⟩
private theorem forall_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y :=
  fun _ h => (List.mem_cons.mp h).elim (· ▸ hx) (hxs _)

private theorem forall_map {α : Type} {P : α → Prop} {f : α → α} {xs : List α}
    (hf : ∀ x, P x → P (f x)) (hxs : ∀ x ∈ xs, P x) : ∀ y ∈ xs.map f, P y :=
  fun _ h => (List.mem_map.mp h).elim fun x hx => hx.2 ▸ hf x (hxs x hx.1)

private theorem forall_map_ite {α : Type} {P : α → Prop} {p : α → Bool} {f : α → α} {xs : List α}
    (hf : ∀ x, P x → P (f x)) (hxs : ∀ x ∈ xs, P x) :
    ∀ y ∈ xs.map (fun x => if p x then f x else x), P y :=
  forall_map (fun x h => by cases p x <;> [exact h; exact hf x h]) hxs

private def BaseLengthsOk {S : Setup} (st : _root_.SignalPqxdh.KeyIndState S) : Prop :=
  ((∀ p ∈ st.principals,
      p.2.secIKA0.length = 32 ∧ p.2.ikAPk.length = 32 ∧
      p.2.secIKAsign.length = 32 ∧ p.2.ikSignPk.length = 32) ∧
    (∀ b ∈ st.spkBundles, b.2.spkSk.length = 32)) ∧
  ((∀ e ∈ st.roCache, drKeyByteSum e.2 = 96) ∧
    ((∀ s ∈ st.sessions, drKeyByteSum s.drKeyReal = 96 ∧ drKeyByteSum s.drKeyRand = 96) ∧
     (∀ r ∈ st.respSessions, drKeyByteSum r.drKeyReal = 96 ∧ drKeyByteSum r.drKeyRand = 96)))

private abbrev ShCrRespLengthsOk {S : Setup}
    (hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S) : Prop :=
  hst.targetPk.length = kyberPkLen ∧ BaseLengthsOk hst.base

private theorem shcr_ite_none_ok {S : Setup} {P : Primitives}
    {hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S} (hOk : ShCrRespLengthsOk hst)
    {c : Bool} {k : OracleComp PrimBaseSpec (KeyIndResponse × _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S)}
    {out : KeyIndResponse × _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S}
    (h : out ∈ support (simulateQ (primBaseImpl P) (if c then pure (KeyIndResponse.noneResp, hst) else k)))
    (hk : out ∈ support (simulateQ (primBaseImpl P) k) → respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2) :
    respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2 := by
  cases c with
  | true => rw [mem_support_pure h]; exact ⟨rfl, hOk⟩
  | false => exact hk h

private theorem evalHkdfOrRoPrim_true_ok (P : Primitives)
    (rc : List (Bytes × DRKey)) (hRc : ∀ e ∈ rc, drKeyByteSum e.2 = 96) (secrets : Bytes)
    {out : DRKey × List (Bytes × DRKey)}
    (hMem : out ∈ support (simulateQ (primBaseImpl P)
      (_root_.SignalPqxdh.Security.evalHkdfOrRoPrim true rc secrets))) :
    drKeyByteSum out.1 = 96 ∧ ∀ e ∈ out.2, drKeyByteSum e.2 = 96 := by
  dsimp only [_root_.SignalPqxdh.Security.evalHkdfOrRoPrim] at hMem
  cases hF : rc.find? (fun p => p.1 == secrets) with
  | some p =>
      rw [hF] at hMem; rw [mem_support_pure hMem]
      exact ⟨hRc p (List.mem_of_find?_eq_some hF), hRc⟩
  | none =>
      rw [hF] at hMem
      rcases mem_support_embedUnif_bind hMem with ⟨dk, hdk, hPure⟩
      rw [mem_support_pure hPure]
      have hLen := sampleDRKey96_byteSum_of_mem_support hdk
      exact ⟨hLen, forall_cons hLen hRc⟩

private theorem preCheckKeyIndPrim_ok {S : Setup} {P : Primitives}
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    {uEntry : _root_.SignalPqxdh.PrincipalEntry}
    (hPre : some uEntry ∈ support (simulateQ (primBaseImpl P)
      (_root_.SignalPqxdh.Security.RoKem.preCheckKeyIndPrim S sid u bundle st))) :
    uEntry.ikAPk.length = 32 := by
  dsimp only [_root_.SignalPqxdh.Security.RoKem.preCheckKeyIndPrim] at hPre
  have h1 := (mem_support_ite_none_some hPre).2
  cases hF : st.principals.find? (fun p => p.1 == u.val) with
  | none => rw [hF] at h1; cases mem_support_pure h1
  | some pe =>
      rw [hF] at h1
      rcases mem_support_bind h1 with ⟨kOk, _, h2⟩
      cases Option.some.inj (mem_support_pure (mem_support_ite_none_some h2).2)
      exact (hOk.1.1 pe (List.mem_of_find?_eq_some hF)).2.1

private theorem finish_tail_ok {S : Setup} {P : Primitives}
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    {hdr0 : HandshakeHdr} (hHdr : hdrByteSum hdr0 = 1632)
    {drKeyReal : DRKey} (hDkReal : drKeyByteSum drKeyReal = 96)
    {roCache' : List (Bytes × DRKey)} (hRc' : ∀ e ∈ roCache', drKeyByteSum e.2 = 96)
    {entry0 : _root_.SignalPqxdh.KeyIndInitiatorEntry S}
    (hEntry : drKeyByteSum entry0.drKeyReal = 96 ∧ drKeyByteSum entry0.drKeyRand = 96)
    {mPeer : OracleComp PrimBaseSpec (Option (Nat × _root_.SignalPqxdh.PrincipalEntry))}
    {out : KeyIndResponse × Option (_root_.SignalPqxdh.KeyIndState S)}
    (hMem : out ∈ support (simulateQ (primBaseImpl P)
      (mPeer >>= fun peerPrin? => pure (
        (match peerPrin? with | some _ => KeyIndResponse.hdrResp hdr0 | none => KeyIndResponse.initUnfreshResp drKeyReal hdr0),
        some { st with sessions := entry0 :: st.sessions, roCache := roCache' })))) :
    respFitsGuard out.1 = true ∧ ∀ base', out.2 = some base' → BaseLengthsOk base' := by
  rcases mem_support_bind hMem with ⟨peerPrin?, _, hPure⟩
  rw [mem_support_pure hPure]
  refine ⟨by cases peerPrin? <;> [exact respFitsGuard_initUnfresh hDkReal hHdr; exact respFitsGuard_hdr hHdr],
    fun _ hEq => Option.some.inj hEq ▸ ⟨hOk.1, hRc', forall_cons hEntry hOk.2.2.1, hOk.2.2.2⟩⟩

private theorem finishKeyIndBasePrim_ok {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (bundle : PreKeyBundleInput)
    {uEntry : _root_.SignalPqxdh.PrincipalEntry} (hU : uEntry.ikAPk.length = 32)
    (ekASk ss kemCt : Bytes) (hCt : kemCt.length = kyberCtLen)
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    {out : KeyIndResponse × Option (_root_.SignalPqxdh.KeyIndState S)}
    (hMem : out ∈ support (simulateQ (primBaseImpl P)
      (_root_.SignalPqxdh.Security.RoKem.finishKeyIndBasePrim S sid bundle uEntry ekASk ss kemCt st))) :
    respFitsGuard out.1 = true ∧ ∀ base', out.2 = some base' → BaseLengthsOk base' := by
  dsimp only [_root_.SignalPqxdh.Security.RoKem.finishKeyIndBasePrim] at hMem
  rcases mem_support_bind (mem_support_primQ5_bind hMem) with ⟨⟨drKeyReal, roCache'⟩, hRo, h1⟩
  rcases mem_support_bind3 h1 with ⟨_, _, found, hFound, hRest⟩
  have hRoOk := evalHkdfOrRoPrim_true_ok P st.roCache hOk.2.1 _ hRo
  let hdr0 : HandshakeHdr := { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  have hHdrLen : hdrByteSum hdr0 = 1632 := by simp only [hdr0, hdrByteSum, hU, hP.x25519Base_len, hCt, kyberCtLen]
  cases found with
  | none =>
      rcases mem_support_embedUnif_bind hRest with ⟨drKeyRand, hR, hTail⟩
      exact finish_tail_ok hOk hHdrLen hRoOk.1 hRoOk.2 ⟨hRoOk.1, sampleDRKey96_byteSum_of_mem_support hR⟩ hTail
  | some r =>
      rcases mem_support_bind hRest with ⟨drKeyRand, hR, hTail⟩
      rw [mem_support_pure hR] at hTail
      exact finish_tail_ok hOk hHdrLen hRoOk.1 hRoOk.2
        ⟨hRoOk.1, (hOk.2.2.2 r (List.mem_of_mem_take (findMPrim_mem_list P _ _ hFound))).2⟩ hTail

private theorem postKemKeyIndPrim_ok {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (bundle : PreKeyBundleInput)
    {uEntry : _root_.SignalPqxdh.PrincipalEntry} (hU : uEntry.ikAPk.length = 32)
    {hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S} (hOk : ShCrRespLengthsOk hst)
    (ss kemCt : Bytes) (hCt : kemCt.length = kyberCtLen)
    {out : KeyIndResponse × _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S}
    (hMem : out ∈ support (simulateQ (primBaseImpl P)
      (_root_.SignalPqxdh.Security.RoKem.postKemKeyIndPrim S sid bundle uEntry hst ss kemCt))) :
    respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2 := by
  dsimp only [_root_.SignalPqxdh.Security.RoKem.postKemKeyIndPrim] at hMem
  rcases mem_support_embedUnif_bind hMem with ⟨ekASk, _, h1⟩
  rcases mem_support_bind h1 with ⟨⟨resp, base?⟩, hFin, hPure⟩
  rw [mem_support_pure hPure]
  have hF := finishKeyIndBasePrim_ok hP sid bundle hU ekASk ss kemCt hCt hOk.2 hFin
  cases base? with
  | none => exact ⟨hF.1, hOk⟩
  | some b' => exact ⟨hF.1, hOk.1, hF.2 b' rfl⟩

private theorem recordKeyIndRespPrim_ok {S : Setup} {P : Primitives}
    {st' : _root_.SignalPqxdh.KeyIndState S} (hSt : BaseLengthsOk st')
    {r : _root_.SignalPqxdh.KeyIndRespEntry S} (hDrReal : drKeyByteSum r.drKeyReal = 96)
    {u : Unit × _root_.SignalPqxdh.KeyIndState S}
    (hMem : u ∈ support (simulateQ (primBaseImpl P)
      ((_root_.SignalPqxdh.Security.recordKeyIndRespPrim S r).run st'))) :
    BaseLengthsOk u.2 := by
  dsimp only [_root_.SignalPqxdh.Security.recordKeyIndRespPrim] at hMem
  rcases mem_support_stateT_liftM_bind (mem_support_stateT_get_bind hMem) with ⟨found, hFound, hRest⟩
  cases found with
  | none =>
      rcases mem_support_stateT_embedUnif_bind hRest with ⟨drKeyRand, hRand, hSet⟩
      rw [mem_support_pure hSet]
      exact ⟨hSt.1, hSt.2.1, hSt.2.2.1, forall_cons ⟨hDrReal, sampleDRKey96_byteSum_of_mem_support hRand⟩ hSt.2.2.2⟩
  | some s =>
      rw [mem_support_pure hRest]
      exact ⟨hSt.1, hSt.2.1, hSt.2.2.1,
        forall_cons ⟨hDrReal, (hSt.2.2.1 s (List.mem_of_mem_take (findMPrim_mem_list P _ _ hFound))).2⟩ hSt.2.2.2⟩

private theorem recordAcceptKemGenericPrim_ok {S : Setup} {P : Primitives}
    (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr)
    {r1 : KeyIndResponse} (hResp : respFitsGuard r1 = true)
    {hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S} (hSt : ShCrRespLengthsOk hst)
    {out : KeyIndResponse × _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S}
    (hRec : out ∈ support (simulateQ (primBaseImpl P)
      ((_root_.SignalPqxdh.Security.RoKem.recordAcceptKemGenericPrim
        _root_.SignalPqxdh.KeyIndState.spkBundles
        _root_.SignalPqxdh.Security.RoKem.isNoneKeyIndResp k j hdr r1).run hst))) :
    respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2 := by
  dsimp only [_root_.SignalPqxdh.Security.RoKem.recordAcceptKemGenericPrim, StateT.run] at hRec
  cases hN : _root_.SignalPqxdh.Security.RoKem.isNoneKeyIndResp r1
  · rw [hN] at hRec
    cases hFB : hst.base.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
    | none => rw [hFB] at hRec; rw [mem_support_pure hRec]; exact ⟨hResp, hSt⟩
    | some bEntry =>
        rw [hFB] at hRec
        have h1 := mem_support_primQ_bind hRec; dsimp only [primEval] at h1
        cases hDec : P.kemDecaps bEntry.2.pqspkSk hdr.kemCt <;>
          (rw [hDec] at h1; rw [mem_support_pure h1]; exact ⟨hResp, hSt⟩)
  · rw [hN] at hRec; rw [mem_support_pure hRec]; exact ⟨hResp, hSt⟩

private theorem st_pure_none_ok {S : Setup} {P : Primitives}
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    {out : KeyIndResponse × _root_.SignalPqxdh.KeyIndState S}
    (h : out ∈ support (simulateQ (primBaseImpl P)
      ((pure .noneResp : StateT (_root_.SignalPqxdh.KeyIndState S) (OracleComp PrimBaseSpec) KeyIndResponse).run st))) :
    respFitsGuard out.1 = true ∧ BaseLengthsOk out.2 := by
  rw [mem_support_stateT_pure h]; exact ⟨rfl, hOk⟩

private theorem st_ite_noneResp_ok {S : Setup} {P : Primitives}
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    {c : Bool} {k : StateT (_root_.SignalPqxdh.KeyIndState S) (OracleComp PrimBaseSpec) KeyIndResponse}
    {out : KeyIndResponse × _root_.SignalPqxdh.KeyIndState S}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((if c then pure .noneResp else k).run st)))
    (hk : out ∈ support (simulateQ (primBaseImpl P) (k.run st)) →
      respFitsGuard out.1 = true ∧ BaseLengthsOk out.2) :
    respFitsGuard out.1 = true ∧ BaseLengthsOk out.2 := by
  cases c with | true => exact st_pure_none_ok hOk h | false => exact hk h

private theorem st_set_pure_ok {S : Setup} {P : Primitives}
    {st s' : _root_.SignalPqxdh.KeyIndState S} {r : KeyIndResponse}
    {out : KeyIndResponse × _root_.SignalPqxdh.KeyIndState S}
    (h : out ∈ support (simulateQ (primBaseImpl P)
      ((set s' >>= fun _ => (pure r : StateT (_root_.SignalPqxdh.KeyIndState S) (OracleComp PrimBaseSpec) KeyIndResponse)).run st)))
    (hr : respFitsGuard r = true) (hs : BaseLengthsOk s') :
    respFitsGuard out.1 = true ∧ BaseLengthsOk out.2 := by
  rw [mem_support_stateT_set_pure h]; exact ⟨hr, hs⟩

private theorem st_accept_tail_ok {S : Setup} {P : Primitives}
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    (secrets : Bytes) (hdr : HandshakeHdr)
    (mkBase : List (Bytes × DRKey) → _root_.SignalPqxdh.KeyIndState S)
    (hMkBase : ∀ rc', (∀ e ∈ rc', drKeyByteSum e.2 = 96) → BaseLengthsOk (mkBase rc'))
    (mkEntry : DRKey → Bool → _root_.SignalPqxdh.KeyIndRespEntry S)
    (hMkEntry : ∀ dk sh, drKeyByteSum dk = 96 → drKeyByteSum (mkEntry dk sh).drKeyReal = 96)
    {out : KeyIndResponse × _root_.SignalPqxdh.KeyIndState S}
    (hMem : out ∈ support (simulateQ (primBaseImpl P)
      ((do
        let (drKey, roCache') ← liftM (_root_.SignalPqxdh.Security.evalHkdfOrRoPrim true st.roCache secrets)
        set (mkBase roCache')
        let senderHonest := (← liftM (_root_.SignalPqxdh.Security.findHonestPrincipalPrim S st.principals hdr.ikAPk)).isSome
        _root_.SignalPqxdh.Security.recordKeyIndRespPrim S (mkEntry drKey senderHonest)
        match ← liftM (_root_.SignalPqxdh.Security.findHonestPrincipalPrim S st.principals hdr.ikAPk) with
        | some _ => return KeyIndResponse.acceptFreshResp
        | none   => return KeyIndResponse.drKeyResp drKey).run st))) :
    respFitsGuard out.1 = true ∧ BaseLengthsOk out.2 := by
  rcases mem_support_stateT_liftM_bind hMem with ⟨⟨drKey, roCache'⟩, hRo, h1⟩
  have hRoOk := evalHkdfOrRoPrim_true_ok P st.roCache hOk.2.1 _ hRo
  rcases mem_support_stateT_liftM_bind (mem_support_stateT_set_bind h1) with ⟨peer1?, _, h3⟩
  rcases mem_support_stateT_bind h3 with ⟨u, hu, h4⟩
  have hStRec := recordKeyIndRespPrim_ok (hMkBase roCache' hRoOk.2) (hMkEntry drKey peer1?.isSome hRoOk.1) hu
  rcases mem_support_stateT_liftM_bind h4 with ⟨peer2?, _, hPure⟩
  cases peer2?
  · rw [mem_support_stateT_pure hPure]; exact ⟨respFitsGuard_drKey hRoOk.1, hStRec⟩
  · rw [mem_support_stateT_pure hPure]; exact ⟨rfl, hStRec⟩

private theorem st_get_ite2_liftM_ite_ok {S : Setup} {P : Primitives} {α : Type}
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    {c1 c2 : _root_.SignalPqxdh.KeyIndState S → Bool}
    {m : _root_.SignalPqxdh.KeyIndState S → OracleComp PrimBaseSpec α}
    {c3 : _root_.SignalPqxdh.KeyIndState S → α → Bool}
    {k : _root_.SignalPqxdh.KeyIndState S → α → StateT (_root_.SignalPqxdh.KeyIndState S) (OracleComp PrimBaseSpec) KeyIndResponse}
    {out : KeyIndResponse × _root_.SignalPqxdh.KeyIndState S}
    (h : out ∈ support (simulateQ (primBaseImpl P)
      ((get >>= fun s => if c1 s then pure .noneResp else if c2 s then pure .noneResp
        else liftM (m s) >>= fun a => if c3 s a then pure .noneResp else k s a).run st)))
    (hk : ∀ a, out ∈ support (simulateQ (primBaseImpl P) ((k st a).run st)) →
      respFitsGuard out.1 = true ∧ BaseLengthsOk out.2) :
    respFitsGuard out.1 = true ∧ BaseLengthsOk out.2 := by
  refine st_ite_noneResp_ok hOk (mem_support_stateT_get_bind h) fun h1 =>
    st_ite_noneResp_ok hOk h1 fun h2 => ?_
  rcases mem_support_stateT_liftM_bind h2 with ⟨a, _, h3⟩
  exact st_ite_noneResp_ok hOk h3 (hk a)

private theorem st_ite_liftM_bind_ok {S : Setup} {P : Primitives} {α : Type}
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    {c : Bool} {m : OracleComp PrimBaseSpec α}
    {k : α → StateT (_root_.SignalPqxdh.KeyIndState S) (OracleComp PrimBaseSpec) KeyIndResponse}
    {out : KeyIndResponse × _root_.SignalPqxdh.KeyIndState S}
    (h : out ∈ support (simulateQ (primBaseImpl P) ((if c then pure .noneResp else liftM m >>= k).run st)))
    (hk : ∀ a, out ∈ support (simulateQ (primBaseImpl P) ((k a).run st)) →
      respFitsGuard out.1 = true ∧ BaseLengthsOk out.2) :
    respFitsGuard out.1 = true ∧ BaseLengthsOk out.2 := by
  refine st_ite_noneResp_ok hOk h fun h1 => ?_
  rcases mem_support_stateT_liftM_bind h1 with ⟨a, _, h2⟩
  exact hk a h2

private theorem pqxdhKeyIndImplPrim_true_ok {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : _root_.SignalPqxdh.KeyIndState S} (hOk : BaseLengthsOk st)
    (gq : KeyIndQuery S)
    (hNotInit : (∀ u i b, gq ≠ .initiateOPK u i b) ∧ (∀ u i b, gq ≠ .initiateNoOPK u i b))
    {out : KeyIndResponse × _root_.SignalPqxdh.KeyIndState S}
    (hMem : out ∈ support (simulateQ (primBaseImpl P)
      ((_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim true S gq).run st))) :
    respFitsGuard out.1 = true ∧ BaseLengthsOk out.2 := by
  cases gq with
  | initPrin u =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      refine st_ite_noneResp_ok hOk (mem_support_stateT_get_bind hMem) fun h1 => ?_
      rcases mem_support_stateT_unif_primQ_bind h1 with ⟨s1, hs1, h2⟩
      rcases mem_support_stateT_unif_primQ_bind h2 with ⟨s2, hs2, h4⟩
      have hp1 := hP.x25519Base_len s1
      have hp2 : (P.sigPkGen s2).length = 32 := by rw [hP.sigPkGen_eq_x25519Base]; exact hP.x25519Base_len s2
      exact st_set_pure_ok h4 (respFitsGuard_initPrin hp1 hp2)
        ⟨⟨forall_cons ⟨sampleBytes32_length_of_mem_support hs1, hp1,
          sampleBytes32_length_of_mem_support hs2, hp2⟩ hOk.1.1, hOk.1.2⟩, hOk.2⟩
  | corruptIK u =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      have h0 := mem_support_stateT_get_bind hMem
      generalize hF : st.principals.find? (fun p => p.1 == u.val) = oP at h0
      cases oP with
      | none => exact st_pure_none_ok hOk h0
      | some pe =>
          have hP' := hOk.1.1 _ (List.mem_of_find?_eq_some hF)
          exact st_set_pure_ok h0 (respFitsGuard_corr hP'.1 hP'.2.2.1) ⟨⟨forall_map_ite (fun _ h => h) hOk.1.1, hOk.1.2⟩, hOk.2⟩
  | genSPK u j =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      refine st_ite_noneResp_ok hOk (mem_support_stateT_get_bind hMem) fun h1 => ?_
      generalize hF : st.principals.find? (fun p => p.1 == u.val) = oP at h1
      cases oP with
      | none => exact st_pure_none_ok hOk h1
      | some pe =>
          rcases mem_support_stateT_unif_primQ_bind h1 with ⟨spkSk, hSpkSk, h2⟩
          rcases mem_support_stateT_unif_primQ_bind h2 with ⟨rSpk, _, h4⟩
          rcases mem_support_stateT_liftM_bind h4 with ⟨⟨pqPk, pqSk⟩, hKem, h6⟩
          dsimp only [_root_.SignalPqxdh.Security.sampleKemKeyGenPrim] at hKem
          rcases mem_support_embedUnif_bind hKem with ⟨seed, _, hKemEq⟩
          rw [simulateQ_primBaseImpl_primQ, primImpl_eq_pure, mem_support_pure_iff] at hKemEq
          rcases Prod.mk.inj hKemEq with ⟨rfl, rfl⟩
          rcases mem_support_stateT_unif_primQ_bind h6 with ⟨rPq, _, h7⟩
          exact st_set_pure_ok h7
            (respFitsGuard_bundle (hOk.1.1 _ (List.mem_of_find?_eq_some hF)).2.1
              (hP.x25519Base_len spkSk) (sigSign_length_eq_64 hP _ _ rSpk)
              (Or.inl rfl) (hP.kemKeyGen_valid seed).1 (sigSign_length_eq_64 hP _ _ rPq))
            ⟨⟨hOk.1.1, forall_cons (sampleBytes32_length_of_mem_support hSpkSk) hOk.1.2⟩, hOk.2⟩
  | genOPK u j o =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      refine st_ite_noneResp_ok hOk (mem_support_stateT_get_bind hMem) fun h1 => ?_
      rcases mem_support_stateT_unif_primQ_bind h1 with ⟨opkSk, _, h2⟩
      exact st_set_pure_ok h2 (respFitsGuard_pk (hP.x25519Base_len opkSk)) hOk
  | initiateOPK u i bundle => exact absurd rfl (hNotInit.1 u i bundle)
  | initiateNoOPK u i bundle => exact absurd rfl (hNotInit.2 u i bundle)
  | acceptOPK k j o hdr =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      refine st_get_ite2_liftM_ite_ok hOk hMem fun _ h4 => ?_
      generalize st.principals.find? (fun p => p.1 == k.val) = oK at h4
      cases oK with | none => exact st_pure_none_ok hOk h4 | some _ =>
      generalize st.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = oB at h4
      cases oB with | none => exact st_pure_none_ok hOk h4 | some bEntry =>
      generalize st.opkEntries.find? (fun p => p.1 == (k.val, j.val, o.val)) = oO at h4
      cases oO with | none => exact st_pure_none_ok hOk h4 | some _ =>
      refine st_ite_liftM_bind_ok hOk h4 fun accOpt h6 => ?_
      cases accOpt with | none => exact st_pure_none_ok hOk h6 | some _ =>
      have h7 := mem_support_stateT_primQ_bind h6; dsimp only [primEval] at h7
      generalize P.kemDecaps bEntry.2.pqspkSk hdr.kemCt = oDec at h7
      cases oDec with | none => exact st_pure_none_ok hOk h7 | some _ =>
      exact st_accept_tail_ok hOk _ hdr
        (fun rc' => { st with
          opkEntries := st.opkEntries.map (fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
          usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK,
          seenKyberBaseKeys :=
            (_root_.SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2,
          roCache := rc' })
        (fun _ hRc' => ⟨hOk.1, hRc', hOk.2.2⟩)
        (fun drKey sh => {
          sid := .recvOPK k j o, respIkPk := _, spkPk := _, opkPk? := some _, pqspkPk := _,
          hdr := hdr, senderHonest := sh, drKeyReal := drKey, drKeyRand := drKey })
        (fun _ _ h => h) (mem_support_stateT_primQ4_bind h7)
  | acceptNoOPK k j l hdr =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      refine st_get_ite2_liftM_ite_ok hOk hMem fun _ h4 => ?_
      generalize st.principals.find? (fun p => p.1 == k.val) = oK at h4
      cases oK with | none => exact st_pure_none_ok hOk h4 | some _ =>
      generalize st.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = oB at h4
      cases oB with | none => exact st_pure_none_ok hOk h4 | some bEntry =>
      rcases mem_support_stateT_liftM_bind h4 with ⟨accOpt, _, h5⟩
      cases accOpt with | none => exact st_pure_none_ok hOk h5 | some _ =>
      have h6 := mem_support_stateT_primQ_bind h5; dsimp only [primEval] at h6
      generalize P.kemDecaps bEntry.2.pqspkSk hdr.kemCt = oDec at h6
      cases oDec with | none => exact st_pure_none_ok hOk h6 | some _ =>
      exact st_accept_tail_ok hOk _ hdr
        (fun rc' => { st with
          usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK,
          seenKyberBaseKeys :=
            (_root_.SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2,
          roCache := rc' })
        (fun _ hRc' => ⟨hOk.1, hRc', hOk.2.2⟩)
        (fun drKey sh => {
          sid := .recvNoOPK k j l, respIkPk := _, spkPk := _, opkPk? := none, pqspkPk := _,
          hdr := hdr, senderHonest := sh, drKeyReal := drKey, drKeyRand := drKey })
        (fun _ _ h => h) (mem_support_stateT_primQ3_bind h6)
  | testSession sid =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      refine st_ite_noneResp_ok hOk (mem_support_stateT_get_bind hMem) fun h1 => ?_
      generalize hFS : st.sessions.find? (fun e => e.sid == sid) = oS at h1
      cases oS with
      | some e =>
          have hE := hOk.2.2.1 _ (List.mem_of_find?_eq_some hFS)
          exact st_set_pure_ok h1 (by cases st.secb <;> exact respFitsGuard_drKey (by first | exact hE.2 | exact hE.1))
            ⟨hOk.1, hOk.2.1, forall_map_ite (fun _ h => h) hOk.2.2.1, hOk.2.2.2⟩
      | none =>
          generalize hFR : st.respSessions.find? (fun r => r.sid == sid) = oR at h1
          cases oR with
          | none => exact st_pure_none_ok hOk h1
          | some r =>
              have hR := hOk.2.2.2 _ (List.mem_of_find?_eq_some hFR)
              exact st_set_pure_ok h1 (by cases st.secb <;> exact respFitsGuard_drKey (by first | exact hR.2 | exact hR.1))
                ⟨hOk.1, hOk.2.1, hOk.2.2.1, forall_map_ite (fun _ h => h) hOk.2.2.2⟩
  | revealSessionKey sid =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      have h0 := mem_support_stateT_get_bind hMem
      generalize hFS : st.sessions.find? (fun e => e.sid == sid) = oS at h0
      cases oS with
      | some e =>
          exact st_ite_noneResp_ok hOk h0 fun h1 =>
            st_set_pure_ok h1 (respFitsGuard_drKey (hOk.2.2.1 _ (List.mem_of_find?_eq_some hFS)).1)
              ⟨hOk.1, hOk.2.1, forall_map_ite (fun _ h => h) hOk.2.2.1, hOk.2.2.2⟩
      | none =>
          generalize hFR : st.respSessions.find? (fun r => r.sid == sid) = oR at h0
          cases oR with
          | none => exact st_pure_none_ok hOk h0
          | some r =>
              exact st_ite_noneResp_ok hOk h0 fun h1 =>
                st_set_pure_ok h1 (respFitsGuard_drKey (hOk.2.2.2 _ (List.mem_of_find?_eq_some hFR)).1)
                  ⟨hOk.1, hOk.2.1, hOk.2.2.1, forall_map_ite (fun _ h => h) hOk.2.2.2⟩
  | roQuery secrets =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      rcases mem_support_stateT_liftM_bind (mem_support_stateT_get_bind hMem) with ⟨⟨dk, rc'⟩, hRo, h1⟩
      have hEval := evalHkdfOrRoPrim_true_ok P st.roCache hOk.2.1 _ hRo
      exact st_set_pure_ok h1 (respFitsGuard_drKey hEval.1) ⟨hOk.1, hEval.2, hOk.2.2⟩
  | revealDhSecrets =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      exact st_pure_none_ok hOk (mem_support_stateT_get_bind hMem)
  | registerKey sk =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      refine st_ite_noneResp_ok hOk (mem_support_stateT_get_bind hMem) fun h1 =>
        st_set_pure_ok (mem_support_stateT_primQ_bind (mem_support_stateT_primQ_bind h1))
          (respFitsGuard_pk (hP.x25519Base_len sk)) hOk
  | revealSpkSk u j =>
      dsimp only [_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim] at hMem
      have h0 := mem_support_stateT_get_bind hMem
      generalize hFB : st.spkBundles.find? (fun p => p.1 == (u.val, j.val)) = oB at h0
      cases oB with
      | none => exact st_pure_none_ok hOk h0
      | some be =>
          exact st_set_pure_ok h0 (respFitsGuard_spkSk (hOk.1.2 _ (List.mem_of_find?_eq_some hFB)))
            ⟨⟨hOk.1.1, forall_map_ite (fun _ h => h) hOk.1.2⟩, hOk.2⟩

private theorem runKeyIndShCrInitiatePrim_ok {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    {hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S} (hOk : ShCrRespLengthsOk hst)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    {out : KeyIndResponse × _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S}
    (hMem : out ∈ support (simulateQ (primBaseImpl P)
      ((_root_.SignalPqxdh.Security.RoKem.runKeyIndShCrInitiatePrim S sid u bundle).run hst))) :
    respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2 := by
  dsimp only [_root_.SignalPqxdh.Security.RoKem.runKeyIndShCrInitiatePrim, StateT.run] at hMem
  rcases mem_support_bind hMem with ⟨uOpt, hPre, h1⟩
  cases uOpt with
  | none => rw [mem_support_pure h1]; exact ⟨rfl, hOk⟩
  | some uEntry =>
      have hU := preCheckKeyIndPrim_ok hOk.2 sid u bundle hPre
      rcases mem_support_unif2_bind h1 with ⟨ekASk, _, kemCoins, _, _, h4⟩
      refine shcr_ite_none_ok hOk h4 fun h5 => ?_
      have h5 := mem_support_primQ_bind h5; dsimp only [primEval] at h5
      cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
      | none => rw [hEnc] at h5; rw [mem_support_pure h5]; exact ⟨rfl, hOk⟩
      | some ssCt =>
          rw [hEnc] at h5
          rcases mem_support_bind h5 with ⟨⟨resp, base?⟩, hFin, hPure⟩
          rw [mem_support_pure hPure]
          have hF := finishKeyIndBasePrim_ok hP sid bundle hU ekASk ssCt.1 ssCt.2
            (hP.kemEncaps_len _ _ ssCt.1 ssCt.2 hEnc).2 hOk.2 hFin
          cases base? with
          | none => exact ⟨hF.1, hOk⟩
          | some b' => exact ⟨hF.1, hOk.1, hF.2 b' rfl⟩

private theorem pqxdhKeyIndShCrActivePrimImpl1Key_ok {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    {hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S} (hOk : ShCrRespLengthsOk hst)
    (gq : KeyIndQuery S)
    {out : KeyIndResponse × _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S}
    (hMem : out ∈ support (simulateQ (primBaseImpl P)
      ((Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.pqxdhKeyIndShCrActivePrimImpl1Key
        true S gq).run hst))) :
    respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2 := by
  have hLift : ∀ {m : StateT (_root_.SignalPqxdh.KeyIndState S) (OracleComp PrimBaseSpec) KeyIndResponse},
      out ∈ support (simulateQ (primBaseImpl P)
        ((_root_.SignalPqxdh.Security.RoKem.liftShCrBasePrim m).run hst)) →
      (∀ y ∈ support (simulateQ (primBaseImpl P) (m.run hst.base)),
        respFitsGuard y.1 = true ∧ BaseLengthsOk y.2) →
      respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2 := by
    intro m hm hAll; rcases mem_support_bind hm with ⟨y, hy, hPure⟩
    rw [mem_support_pure hPure]; have hA := hAll y hy; exact ⟨hA.1, hOk.1, hA.2⟩
  have hDefault : ∀ {q : KeyIndQuery S},
      out ∈ support (simulateQ (primBaseImpl P)
        ((_root_.SignalPqxdh.Security.RoKem.liftShCrBasePrim
          (_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim true S q)).run hst)) →
      ((∀ u i b, q ≠ .initiateOPK u i b) ∧ (∀ u i b, q ≠ .initiateNoOPK u i b)) →
      respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2 := fun {q} hm hNI =>
    hLift hm fun _ hy => pqxdhKeyIndImplPrim_true_ok hP hOk.2 q hNI hy
  have hAccept : ∀ (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr) {q : KeyIndQuery S},
      out ∈ support (simulateQ (primBaseImpl P)
        ((_root_.SignalPqxdh.Security.RoKem.liftShCrBasePrim
            (_root_.SignalPqxdh.Security.pqxdhKeyIndImplPrim true S q) >>= fun r1 =>
          _root_.SignalPqxdh.Security.RoKem.recordAcceptKemGenericPrim
            _root_.SignalPqxdh.KeyIndState.spkBundles _root_.SignalPqxdh.Security.RoKem.isNoneKeyIndResp
            k j hdr r1).run hst)) →
      ((∀ u i b, q ≠ .initiateOPK u i b) ∧ (∀ u i b, q ≠ .initiateNoOPK u i b)) →
      respFitsGuard out.1 = true ∧ ShCrRespLengthsOk out.2 := by
    intro k j hdr q hm hNI
    rcases mem_support_stateT_bind hm with ⟨⟨r1, hst'⟩, hLiftMem, hRec⟩
    rcases mem_support_bind hLiftMem with ⟨⟨r1', base'⟩, hBase, hPure⟩
    rcases Prod.mk.inj (mem_support_pure hPure) with ⟨rfl, rfl⟩
    have hPQ := pqxdhKeyIndImplPrim_true_ok hP hOk.2 q hNI hBase
    exact recordAcceptKemGenericPrim_ok k j hdr hPQ.1 (⟨hOk.1, hPQ.2⟩ : ShCrRespLengthsOk { hst with base := base' }) hRec
  cases gq with
  | initPrin u =>
      refine hLift hMem fun y hBase => ?_
      dsimp only [_root_.SignalPqxdh.Security.RoKem.pqxdhKeyIndImpl1KeyRoPrim] at hBase
      refine st_ite_noneResp_ok hOk.2 (mem_support_stateT_get_bind hBase) fun h1 => ?_
      rcases mem_support_stateT_unif_primQ_bind h1 with ⟨s, hs, h2⟩
      have h1 := sampleBytes32_length_of_mem_support hs; have h2' := hP.x25519Base_len s
      exact st_set_pure_ok h2 (respFitsGuard_initPrin h2' h2')
        ⟨⟨forall_cons ⟨h1, h2', h1, h2'⟩ hOk.2.1.1, hOk.2.1.2⟩, hOk.2.2⟩
  | genSPK u j =>
      dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.pqxdhKeyIndShCrActivePrimImpl1Key,
        StateT.run, Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.runKeyIndShCrActiveGenSPKPrim] at hMem
      have hBase := fun hm => hDefault (q := .genSPK u j) hm ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      generalize hst.targetBIdx? = oTb at hMem
      cases oTb with
      | none => exact hBase hMem
      | some spkOrd =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hMem
          generalize (hst.base.spkBundles.length == spkOrd) = c at hMem
          cases c
          · exact hBase hMem
          · dsimp only [_root_.SignalPqxdh.Security.RoKem.genSpkTargetKeyIndPrim, StateT.run] at hMem
            refine shcr_ite_none_ok hOk hMem fun h1 => ?_
            generalize hF : hst.base.principals.find? (fun p => p.1 == u.val) = oP at h1
            cases oP with
            | none => rw [mem_support_pure h1]; exact ⟨rfl, hOk⟩
            | some pe =>
                rcases mem_support_unif_primQ_bind h1 with ⟨spkSk, hSpkSk, h2⟩
                rcases mem_support_unif_primQ_bind h2 with ⟨rSpk, _, h3⟩
                rcases mem_support_unif_primQ_bind h3 with ⟨rPq, _, h5⟩
                rw [mem_support_pure h5]
                exact ⟨respFitsGuard_bundle (hOk.2.1.1 pe (List.mem_of_find?_eq_some hF)).2.1
                    (hP.x25519Base_len spkSk) (sigSign_length_eq_64 hP _ _ rSpk)
                    (Or.inl rfl) hOk.1 (sigSign_length_eq_64 hP _ _ rPq),
                  hOk.1, ⟨⟨hOk.2.1.1, forall_cons (sampleBytes32_length_of_mem_support hSpkSk) hOk.2.1.2⟩, hOk.2.2⟩⟩
  | initiateOPK u i bundle =>
      dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.pqxdhKeyIndShCrActivePrimImpl1Key,
        _root_.SignalPqxdh.Security.RoKem.pqxdhKeyIndShCrPrimImpl] at hMem
      generalize bundle.opkB?.isNone = c at hMem; cases c
      · exact runKeyIndShCrInitiatePrim_ok hP hOk _ u bundle hMem
      · rw [mem_support_stateT_pure hMem]; exact ⟨rfl, hOk⟩
  | initiateNoOPK u i bundle =>
      dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.pqxdhKeyIndShCrActivePrimImpl1Key,
        _root_.SignalPqxdh.Security.RoKem.pqxdhKeyIndShCrPrimImpl] at hMem
      generalize bundle.opkB?.isSome = c at hMem; cases c
      · exact runKeyIndShCrInitiatePrim_ok hP hOk _ u bundle hMem
      · rw [mem_support_stateT_pure hMem]; exact ⟨rfl, hOk⟩
  | acceptOPK k j o hdr =>
      dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.pqxdhKeyIndShCrActivePrimImpl1Key,
        _root_.SignalPqxdh.Security.RoKem.pqxdhKeyIndShCrPrimImpl, _root_.SignalPqxdh.Security.RoKem.runKeyIndShCrAcceptPrim] at hMem
      exact hAccept k j hdr hMem ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | acceptNoOPK k j l hdr =>
      dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.pqxdhKeyIndShCrActivePrimImpl1Key,
        _root_.SignalPqxdh.Security.RoKem.pqxdhKeyIndShCrPrimImpl, _root_.SignalPqxdh.Security.RoKem.runKeyIndShCrAcceptPrim] at hMem
      exact hAccept k j hdr hMem ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | corruptIK _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
      exact hDefault hMem ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private def mapPausedShCrData (S : Setup)
    (d : _root_.SignalPqxdh.Security.RoKem.PausedShCrData S) :
    _root_.SignalPqxdh.Security.RoKem.PausedShCrData S :=
  { d with cont := fun r => simulateQ (guardRespImpl S) (d.cont (guardResp r)) }

private theorem tryPause_init_or_none {S : Setup} (gq : KeyIndQuery S) :
    (∃ u i b, gq = .initiateOPK u i b) ∨ (∃ u i b, gq = .initiateNoOPK u i b) ∨
    ∀ sIdx k hst, _root_.SignalPqxdh.Security.RoKem.tryPauseKeyIndQueryPrim S sIdx gq k hst = pure none := by
  cases gq <;> first
    | exact Or.inl ⟨_, _, _, rfl⟩
    | exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
    | exact Or.inr (Or.inr fun _ _ _ => rfl)

private theorem tryPause_ite_bind_guard {α β : Type} {c : Bool} {m : OracleComp PrimBaseSpec (Option α)}
    {g : β → β} {f₁ f₂ : Option α → OracleComp PrimBaseSpec (Option β)}
    (hN1 : f₁ none = pure none) (hN2 : f₂ none = pure none)
    (hS : ∀ a, f₁ (some a) = Option.map g <$> f₂ (some a)) :
    (if c then pure none else m >>= f₁) = Option.map g <$> (if c then pure none else m >>= f₂) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, map_bind]; congr 1; funext o
    cases o with
    | none => rw [hN1, hN2]; simp only [map_pure, Option.map_none]
    | some a => exact hS a
  · simp only [↓reduceIte, map_pure, Option.map_none]

private theorem tryPause_sig_guard {β : Type} {cSend : Bool} {mSig : OracleComp PrimBaseSpec Bool}
    {g : β → β} {d₁ d₂ : β} (hd : g d₂ = d₁) :
    (mSig >>= fun sigOk => if !sigOk then pure none else if cSend then pure (some d₁) else pure none) =
    Option.map g <$> (mSig >>= fun sigOk => if !sigOk then pure none else if cSend then pure (some d₂) else pure none) := by
  rw [map_bind]; congr 1; funext sigOk; cases sigOk
  · simp only [Bool.not_false, ↓reduceIte, map_pure, Option.map_none]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases cSend <;> simp only [↓reduceIte, Bool.false_eq_true, map_pure, Option.map_none, Option.map_some, hd]

private theorem tryPause_ite_bind_mem_ok {P : Primitives} {α β : Type} {c : Bool}
    {m : OracleComp PrimBaseSpec (Option α)} {f : Option α → OracleComp PrimBaseSpec (Option β)} {d : β}
    (hMem : some d ∈ support (simulateQ (primBaseImpl P) (if c then pure none else m >>= f))) (hN : f none = pure none) :
    ∃ a, some a ∈ support (simulateQ (primBaseImpl P) m) ∧ some d ∈ support (simulateQ (primBaseImpl P) (f (some a))) := by
  rcases mem_support_bind (mem_support_ite_none_some hMem).2 with ⟨o, ho, h1⟩
  cases o with
  | none => rw [hN] at h1; cases mem_support_pure h1
  | some a => exact ⟨a, ho, h1⟩

private theorem tryPause_sig_mem_ok {P : Primitives} {β : Type} {cSend : Bool}
    {mSig : OracleComp PrimBaseSpec Bool} {d₀ d : β}
    (hMem : some d ∈ support (simulateQ (primBaseImpl P)
      (mSig >>= fun sigOk => if !sigOk then pure none else if cSend then pure (some d₀) else pure none))) : d = d₀ := by
  rcases mem_support_bind hMem with ⟨_, _, h3⟩; have h4 := (mem_support_ite_none_some h3).2
  cases cSend
  · cases mem_support_pure h4
  · exact Option.some.inj (mem_support_pure h4)

private theorem tryPauseKeyIndQueryPrim_guard (S : Setup) (sIdx : Nat) (gq : KeyIndQuery S) :
    ∀ (k : KeyIndResponse → OracleComp (unifSpec + keyIndSpec S) Bool)
      (hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S),
    _root_.SignalPqxdh.Security.RoKem.tryPauseKeyIndQueryPrim S sIdx gq
        (fun r => simulateQ (guardRespImpl S) (k (guardResp r))) hst =
      Option.map (mapPausedShCrData S) <$>
        _root_.SignalPqxdh.Security.RoKem.tryPauseKeyIndQueryPrim S sIdx gq k hst := by
  rcases tryPause_init_or_none gq with ⟨u, i, bundle, rfl⟩ | ⟨u, i, bundle, rfl⟩ | hNone
  · intro k hst; dsimp only [_root_.SignalPqxdh.Security.RoKem.tryPauseKeyIndQueryPrim]
    exact tryPause_ite_bind_guard rfl rfl fun _ => tryPause_sig_guard rfl
  · intro k hst; dsimp only [_root_.SignalPqxdh.Security.RoKem.tryPauseKeyIndQueryPrim]
    exact tryPause_ite_bind_guard rfl rfl fun _ => tryPause_sig_guard rfl
  · intro k hst; rw [hNone, hNone]; simp only [map_pure, Option.map_none]

private theorem tryPauseKeyIndQueryPrim_mem_support_ok {S : Setup} (P : Primitives)
    (sIdx : Nat) (gq : KeyIndQuery S) :
    ∀ (k : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
      {hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S}, ShCrRespLengthsOk hst →
      ∀ {d : _root_.SignalPqxdh.Security.RoKem.PausedShCrData S},
      some d ∈ support (simulateQ (primBaseImpl P)
        (_root_.SignalPqxdh.Security.RoKem.tryPauseKeyIndQueryPrim S sIdx gq k hst)) →
      ShCrRespLengthsOk d.hst ∧ d.uEntry.ikAPk.length = 32 := by
  rcases tryPause_init_or_none gq with ⟨u, i, bundle, rfl⟩ | ⟨u, i, bundle, rfl⟩ | hNone
  · intro k hst hOk d hMem; dsimp only [_root_.SignalPqxdh.Security.RoKem.tryPauseKeyIndQueryPrim] at hMem
    rcases tryPause_ite_bind_mem_ok hMem rfl with ⟨uEntry, hPre, h1⟩
    rw [tryPause_sig_mem_ok h1]; exact ⟨hOk, preCheckKeyIndPrim_ok hOk.2 _ u bundle hPre⟩
  · intro k hst hOk d hMem; dsimp only [_root_.SignalPqxdh.Security.RoKem.tryPauseKeyIndQueryPrim] at hMem
    rcases tryPause_ite_bind_mem_ok hMem rfl with ⟨uEntry, hPre, h1⟩
    rw [tryPause_sig_mem_ok h1]; exact ⟨hOk, preCheckKeyIndPrim_ok hOk.2 _ u bundle hPre⟩
  · intro k hst _ d hMem; rw [hNone] at hMem; cases mem_support_pure hMem

private theorem runWithFuelKeyInd1KeyActiveShCrPrim_guard_eq {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S) (fuel : Nat),
      ShCrRespLengthsOk hst →
      simulateQ (primBaseImpl P)
        (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.runWithFuelKeyInd1KeyActiveShCrPrim
          S (simulateQ (guardRespImpl S) oa) hst fuel) =
      simulateQ (primBaseImpl P)
        (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.runWithFuelKeyInd1KeyActiveShCrPrim
          S oa hst fuel) := by
  intro oa
  induction oa with
  | pure aOut =>
      intro hst fuel _
      change simulateQ (primBaseImpl P)
          (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.runWithFuelKeyInd1KeyActiveShCrPrim
            S (simulateQ (guardRespImpl S) (pure aOut)) hst fuel) =
        simulateQ (primBaseImpl P)
          (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.runWithFuelKeyInd1KeyActiveShCrPrim
            S (pure aOut) hst fuel)
      rw [simulateQ_pure]
  | queryBind q k ih =>
      intro hst fuel hOk
      cases q with
      | inl u =>
          rw [simulateQ_guardRespImpl_inl, queryBind_eq_query_bind, queryBind_eq_query_bind]
          simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.runWithFuelKeyInd1KeyActiveShCrPrim,
            OracleComp.construct_query_bind, simulateQ_bind, simulateQ_primBaseImpl_embedUnif]
          congr 1; funext v; exact ih v hst fuel hOk
      | inr gq =>
          rw [simulateQ_guardRespImpl_inr, queryBind_eq_query_bind, queryBind_eq_query_bind]
          cases fuel with
          | zero =>
              simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.runWithFuelKeyInd1KeyActiveShCrPrim,
                OracleComp.construct_query_bind]
          | succ f =>
              simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.runWithFuelKeyInd1KeyActiveShCrPrim,
                OracleComp.construct_query_bind, simulateQ_bind]
              refine probComp_bind_congr_support fun x hx => ?_
              have hA := pqxdhKeyIndShCrActivePrimImpl1Key_ok hP hOk gq hx
              rw [guardResp_of_fits hA.1]; exact ih x.1 x.2 f hA.2

private theorem stepUntilShCrFuelKeyInd1KeyActivePrim_guard_eq_and_ok {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx : Nat) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (hst : _root_.SignalPqxdh.Security.RoKem.KeyIndShCrState S) (fuel : Nat),
      ShCrRespLengthsOk hst →
      (simulateQ (primBaseImpl P)
        (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim
          S sIdx (simulateQ (guardRespImpl S) oa) hst fuel) =
      Sum.map id (mapPausedShCrData S) <$>
        simulateQ (primBaseImpl P)
          (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim
            S sIdx oa hst fuel)) ∧
      (∀ d, Sum.inr d ∈ support (simulateQ (primBaseImpl P)
        (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim
          S sIdx oa hst fuel)) →
        ShCrRespLengthsOk d.hst ∧ d.uEntry.ikAPk.length = 32) := by
  intro oa
  induction oa with
  | pure aOut =>
      intro hst fuel _
      constructor
      · change simulateQ (primBaseImpl P)
            (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim
              S sIdx (simulateQ (guardRespImpl S) (pure aOut)) hst fuel) =
          Sum.map id (mapPausedShCrData S) <$>
            simulateQ (primBaseImpl P)
              (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim
                S sIdx (pure aOut) hst fuel)
        simp only [simulateQ_pure,
          Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
          OracleComp.construct_pure, map_pure, Sum.map_inl, id_eq]
      · intro d hd
        change Sum.inr d ∈ support (simulateQ (primBaseImpl P)
            (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim
              S sIdx (pure aOut) hst fuel)) at hd
        simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
          OracleComp.construct_pure, simulateQ_pure, mem_support_pure_iff, reduceCtorEq] at hd
  | queryBind q k ih =>
      intro hst fuel hOk
      cases q with
      | inl u =>
          have hIH := fun v => ih v hst fuel hOk
          constructor
          · rw [simulateQ_guardRespImpl_inl, queryBind_eq_query_bind, queryBind_eq_query_bind]
            simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
              OracleComp.construct_query_bind, simulateQ_bind, simulateQ_primBaseImpl_embedUnif, map_bind]
            congr 1; funext v; exact (hIH v).1
          · intro d hd
            rw [queryBind_eq_query_bind] at hd
            simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
              OracleComp.construct_query_bind, simulateQ_bind, simulateQ_primBaseImpl_embedUnif,
              mem_support_bind_iff] at hd
            rcases hd with ⟨v, _, hdv⟩; exact (hIH v).2 d hdv
      | inr gq =>
          cases fuel with
          | zero =>
              constructor
              · rw [simulateQ_guardRespImpl_inr, queryBind_eq_query_bind, queryBind_eq_query_bind]
                simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
                  OracleComp.construct_query_bind, simulateQ_pure, map_pure, Sum.map_inl, id_eq]
              · intro d hd
                rw [queryBind_eq_query_bind] at hd
                simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
                  OracleComp.construct_query_bind, simulateQ_pure, mem_support_pure_iff, reduceCtorEq] at hd
          | succ f =>
              constructor
              · rw [simulateQ_guardRespImpl_inr, queryBind_eq_query_bind, queryBind_eq_query_bind]
                simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
                  OracleComp.construct_query_bind]
                erw [tryPauseKeyIndQueryPrim_guard S sIdx gq k hst]
                simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
                refine probComp_bind_congr_support fun opt _ => ?_
                cases opt with
                | some d => simp only [Option.map_some, simulateQ_pure, pure_bind, Sum.map_inr]
                | none =>
                    simp only [Option.map_none, simulateQ_bind, bind_assoc]
                    refine probComp_bind_congr_support fun x hx => ?_
                    have hA := pqxdhKeyIndShCrActivePrimImpl1Key_ok hP hOk gq hx
                    rw [guardResp_of_fits hA.1]
                    simpa only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
                      map_eq_bind_pure_comp, Function.comp_def] using (ih x.1 x.2 f hA.2).1
              · intro d hd
                rw [queryBind_eq_query_bind] at hd
                simp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.stepUntilShCrFuelKeyInd1KeyActivePrim,
                  OracleComp.construct_query_bind, simulateQ_bind, mem_support_bind_iff] at hd
                rcases hd with ⟨opt, hOpt, hRest⟩
                cases opt with
                | some d' =>
                    simp only [simulateQ_pure, mem_support_pure_iff, Sum.inr.injEq] at hRest; subst hRest
                    exact tryPauseKeyIndQueryPrim_mem_support_ok P sIdx gq k hOk hOpt
                | none =>
                    simp only [simulateQ_bind, mem_support_bind_iff] at hRest
                    rcases hRest with ⟨x, hx, hRec⟩
                    exact (ih x.1 x.2 f (pqxdhKeyIndShCrActivePrimImpl1Key_ok hP hOk gq hx).2).2 d hRec

private theorem bind_map_eq {α β γ : Type} (f : α → β) (m : ProbComp α) (g : β → ProbComp γ) :
    ((f <$> m) >>= g) = (m >>= fun x => g (f x)) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private def kemShCrPhase2 (P : Primitives) (pk sk pk' : Bytes)
    (findM : Bytes → Bytes → ProbComp Bytes) : ProbComp Bool := do
  let r ← sampleCoins32
  let some (ss, ct) := P.kemEncaps pk' r | return false
  let ct' ← findM ss ct
  return (decide (P.kemDecaps sk ct' = some ss) && decide (ct' ≠ ct ∨ pk' ≠ pk) &&
          decide (ct'.length = kyberCtLen ∧ pk'.length = kyberPkLen))

private theorem kemShCr_eq_of_phase1 {P : Primitives} {adv₁ adv₂ : KemShCrAdv}
    (hBody : ∀ pkSk ∈ support (sampleKemKeyGen P),
      (simulateQ (primBaseImpl P) (adv₁.choosePk pkSk.1 pkSk.2) >>= fun p =>
        kemShCrPhase2 P pkSk.1 pkSk.2 p.1 (fun ss ct => simulateQ (primBaseImpl P) (adv₁.findCollision p.2 ss ct))) =
      (simulateQ (primBaseImpl P) (adv₂.choosePk pkSk.1 pkSk.2) >>= fun p =>
        kemShCrPhase2 P pkSk.1 pkSk.2 p.1 (fun ss ct => simulateQ (primBaseImpl P) (adv₂.findCollision p.2 ss ct)))) :
    KemShCr P adv₁ = KemShCr P adv₂ := by
  unfold KemShCr; congr 2; unfold _root_.SignalPqxdh.kemShCrExp
  exact probComp_bind_congr_support hBody

private theorem kemShCrPhase2_congr {P : Primitives} {pk sk pk' : Bytes}
    {f₁ f₂ : Bytes → Bytes → ProbComp Bytes}
    (h : ∀ r ss ct, P.kemEncaps pk' r = some (ss, ct) → f₁ ss ct = f₂ ss ct) :
    kemShCrPhase2 P pk sk pk' f₁ = kemShCrPhase2 P pk sk pk' f₂ := by
  refine probComp_bind_congr_support fun r _ => ?_
  cases hEnc : P.kemEncaps pk' r with
  | none => rfl
  | some ssCt => rcases ssCt with ⟨ss, ct⟩; dsimp only; rw [h r ss ct hEnc]

private theorem kemShCr_A_guarded_eq {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    KemShCr P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b (A_guarded A)) =
      KemShCr P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b A) := by
  refine kemShCr_eq_of_phase1 fun pkSk hPkSk => ?_
  have hPkLen : pkSk.1.length = kyberPkLen := by
    simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hPkSk
    rcases hPkSk with ⟨seed, _, rfl⟩; exact (hP.kemKeyGen_valid seed).1
  let mapSt : SignalPqxdh.Security.ShCrFinishState S → SignalPqxdh.Security.ShCrFinishState S :=
    fun s => (s.1, s.2.1, s.2.2.1, Sum.map id (mapPausedShCrData S) s.2.2.2)
  have hNil : ∀ {α : Type} {P : α → Prop}, ∀ x ∈ ([] : List α), P x := fun _ h => False.elim (List.not_mem_nil h)
  have hOk0 : ∀ secb, ShCrRespLengthsOk
      { base := _root_.SignalPqxdh.KeyIndState.empty S secb, targetBIdx? := tb?, targetPk := pkSk.1, targetSk := pkSk.2 } := fun _ =>
    ⟨hPkLen, ⟨hNil, hNil⟩, hNil, hNil, hNil⟩
  have hChoose :
      simulateQ (primBaseImpl P) (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.choosePkKeyInd1KeyActivePrimAt
          S b tb? sIdx (A_guarded A).1 pkSk.1 pkSk.2) =
      (fun p => (p.1, mapSt p.2)) <$> simulateQ (primBaseImpl P)
          (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.choosePkKeyInd1KeyActivePrimAt S b tb? sIdx A.1 pkSk.1 pkSk.2) := by
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.choosePkKeyInd1KeyActivePrimAt, A_guarded]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_primBaseImpl_embedUnif, map_bind]
    refine probComp_bind_congr_support fun secb _ => ?_
    have hStepEq := (stepUntilShCrFuelKeyInd1KeyActivePrim_guard_eq_and_ok hP sIdx A.1.run _ b.q_total (hOk0 secb)).1
    rw [simulateQ_bind, simulateQ_bind, hStepEq, bind_map_eq, map_bind]
    refine probComp_bind_congr_support fun res _ => ?_
    cases res with
    | inl _ => simp only [Sum.map_inl, id_eq, simulateQ_pure, map_pure, mapSt]
    | inr d => simp only [Sum.map_inr, simulateQ_pure, map_pure, mapSt, mapPausedShCrData]
  have hChooseOk : ∀ p ∈ support (simulateQ (primBaseImpl P)
        (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.choosePkKeyInd1KeyActivePrimAt S b tb? sIdx A.1 pkSk.1 pkSk.2)),
      ∀ d, p.2.2.2.2 = .inr d → ShCrRespLengthsOk d.hst ∧ d.uEntry.ikAPk.length = 32 := by
    intro p hp d hEq
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.choosePkKeyInd1KeyActivePrimAt] at hp
    rw [simulateQ_bind, simulateQ_primBaseImpl_embedUnif, mem_support_bind_iff] at hp
    rcases hp with ⟨secb, _, h1⟩; rw [simulateQ_bind, mem_support_bind_iff] at h1
    rcases h1 with ⟨res, hRes, hPure⟩; rw [simulateQ_pure, mem_support_pure_iff] at hPure; subst hPure
    cases res with
    | inl _ => cases hEq
    | inr d' =>
        cases Sum.inr.inj hEq
        exact (stepUntilShCrFuelKeyInd1KeyActivePrim_guard_eq_and_ok hP sIdx A.1.run _ b.q_total (hOk0 secb)).2 d hRes
  dsimp only [shcrReductionKeyInd1KeyActiveAt]; rw [hChoose, bind_map_eq]
  refine probComp_bind_congr_support fun p hp => ?_
  rcases p with ⟨pk', a, b0, c, res⟩
  cases res with
  | inl _ => rfl
  | inr d =>
      have hOk := hChooseOk _ hp d rfl
      refine kemShCrPhase2_congr fun r ss ct hEnc => ?_
      dsimp only [mapSt, Sum.map_inr, mapPausedShCrData,
        Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.findCollisionKeyInd1KeyActivePrim,
        Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.resumePausedKeyInd1KeyActivePrim]
      rw [simulateQ_bind, simulateQ_bind, simulateQ_bind, simulateQ_bind]
      refine congrArg (fun (m : ProbComp _) => m >>= _) (probComp_bind_congr_support fun x hx => ?_)
      have hPost := postKemKeyIndPrim_ok hP d.sid d.bundle hOk.2 hOk.1 ss ct (hP.kemEncaps_len _ _ ss ct hEnc).2 hx
      rw [guardResp_of_fits hPost.1, runWithFuelKeyInd1KeyActiveShCrPrim_guard_eq hP (d.cont x.1) x.2 b.q_total hPost.2]

/-! ### 4.4 `primBaseImpl` Short-Answer Satisfaction & `eqOnAnsAt`/`CoupledOnAns` Transfer -/

private theorem bitCodec_encode_prod_length {α β : Type} [BitCodec α] [BitCodec β] (p : α × β) :
    (BitCodec.encode p).length = (BitCodec.encode p.1).length + (BitCodec.encode p.2).length :=
  List.length_append

private theorem primEval_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) (q : PrimQuery) :
    ShortAnsAt primSpec primAnsBudget q (primEval P q) :=
  primImpl_shortAnsAt hP hSpqr q (by rw [primImpl_eq_pure]; simp)

private def primAnsImpl {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) :
    QueryImpl (unifSpec + specAnsAt primSpec primAnsBudget) ProbComp where
  toFun
  | .inl u => query (spec := unifSpec) u
  | .inr q => pure ⟨primEval P q, primEval_shortAnsAt hP hSpqr q⟩

private theorem primAnsImpl_apply_inr {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) (q : (specAnsAt primSpec primAnsBudget).Domain) :
    primAnsImpl hP hSpqr (.inr q) = pure ⟨primEval P q, primEval_shortAnsAt hP hSpqr q⟩ := rfl

private theorem simulateQ_primAnsImpl_restrictAnsAt {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {α : Type} :
    ∀ (mx : OracleComp (unifSpec + primSpec) α),
      simulateQ (primAnsImpl hP hSpqr) (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) mx) =
      simulateQ (primBaseImpl P) mx := by
  intro mx; induction mx with
  | pure _ => rfl
  | queryBind q k ih =>
      cases q with
      | inl u =>
          rw [simulateQ_restrictAnsAt_queryBind_inl, queryBind_eq_query_bind, queryBind_eq_query_bind, simulateQ_bind, simulateQ_bind]
          change (query (spec := unifSpec) u >>= fun v => simulateQ (primAnsImpl hP hSpqr)
              (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (k v))) =
            (query (spec := unifSpec) u >>= fun v => simulateQ (primBaseImpl P) (k v))
          congr 1; funext v; exact ih v
      | inr q =>
          rw [simulateQ_restrictAnsAt_queryBind_inr, simulateQ_queryBind', simulateQ_queryBind']
          simp only [primAnsImpl_apply_inr, primBaseImpl_apply_inr, primImpl_eq_pure, pure_bind]; exact ih (primEval P q)

private theorem simulateQ_primBaseImpl_of_eqOnAnsAt {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {α : Type}
    {m₁ m₂ : OracleComp (unifSpec + primSpec) α} (hEq : eqOnAnsAt (spec := primSpec) primAnsBudget m₁ m₂) :
    simulateQ (primBaseImpl P) m₁ = simulateQ (primBaseImpl P) m₂ := by
  rw [← simulateQ_primAnsImpl_restrictAnsAt hP hSpqr m₁, ← simulateQ_primAnsImpl_restrictAnsAt hP hSpqr m₂, hEq]

private theorem mem_support_of_primAnsImpl {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {α : Type} :
    ∀ {m : OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) α} {x : α},
      x ∈ support (simulateQ (primAnsImpl hP hSpqr) m) → x ∈ support m := by
  intro m; induction m with
  | pure _ => intro _ hx; simpa using hx
  | queryBind q k ih =>
      intro x hx; cases q with
      | inl u =>
          rw [queryBind_eq_query_bind, simulateQ_bind] at hx
          change x ∈ support (query (spec := unifSpec) u >>= fun v => simulateQ (primAnsImpl hP hSpqr) (k v)) at hx
          rw [mem_support_bind_iff] at hx; rcases hx with ⟨v, _, hv⟩; exact PFunctor.FreeM.mem_support_liftBind.mpr ⟨v, ih v hv⟩
      | inr q =>
          rw [queryBind_eq_query_bind, simulateQ_bind] at hx
          change x ∈ support (pure ⟨primEval P q, primEval_shortAnsAt hP hSpqr q⟩ >>= fun a => simulateQ (primAnsImpl hP hSpqr) (k a)) at hx
          rw [pure_bind] at hx; exact PFunctor.FreeM.mem_support_liftBind.mpr ⟨⟨primEval P q, primEval_shortAnsAt hP hSpqr q⟩, ih _ hx⟩

private theorem mem_supportAnsAt_of_mem_support_primBaseImpl {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {α : Type}
    {mx : OracleComp (unifSpec + primSpec) α} {x : α} (hx : x ∈ support (simulateQ (primBaseImpl P) mx)) :
    x ∈ supportAnsAt (spec := primSpec) primAnsBudget mx := by
  rw [← simulateQ_primAnsImpl_restrictAnsAt hP hSpqr mx] at hx; exact mem_support_of_primAnsImpl hP hSpqr hx

/-! ### 4.5 `TargetRAMWithin2` Tightening, Unconditional Query Cap, & Per-`(tb?, sIdx)` Witness -/

private theorem supportAnsAt_nonempty {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {ansB : spec.Domain → Nat}
    (hNE : ∀ q : spec.Domain, ∃ a : spec.Range q, ShortAnsAt spec ansB q a) {α : Type} :
    ∀ (mx : OracleComp (unifSpec + spec) α), (supportAnsAt (spec := spec) ansB mx).Nonempty := by
  intro mx; induction mx with
  | pure a => exact ⟨a, by simp [supportAnsAt]⟩
  | queryBind q k ih =>
      cases q with
      | inl u =>
          obtain ⟨x, hx⟩ := ih ⟨0, Nat.succ_pos u⟩
          exact ⟨x, by rw [supportAnsAt, simulateQ_restrictAnsAt_queryBind_inl, PFunctor.FreeM.mem_support_liftBind]; exact ⟨⟨0, Nat.succ_pos u⟩, hx⟩⟩
      | inr q =>
          obtain ⟨a, ha⟩ := hNE q; obtain ⟨x, hx⟩ := ih a
          exact ⟨x, by rw [supportAnsAt, simulateQ_restrictAnsAt_queryBind_inr, PFunctor.FreeM.mem_support_liftBind]; exact ⟨⟨a, ha⟩, hx⟩⟩

private theorem ramRunHaltsAt_strengthen_post {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q Sp : Nat} {p : RAMProgram r} {ansB : spec.Domain → Nat}
    {memOK : Finset Nat → Prop} {post post' : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel : Nat) (c : RAMCfg r),
      ramRunHaltsAt spec w p maxTime Q Sp ansB memOK post fuel c →
      (∀ out (c' : RAMCfg r),
        some (out, c') ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB)
          (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)) →
        post out ⟨c'.data, c'.touched⟩ → post' out ⟨c'.data, c'.touched⟩) →
      ramRunHaltsAt spec w p maxTime Q Sp ansB memOK post' fuel c := by
  intro fuel; induction fuel with
  | zero => intro _ hH _; exact hH
  | succ fuel ih =>
      intro c hH hImp; rcases hH with ⟨hTm, hQ, hSp, hMem, hPre, hStep⟩
      refine ⟨hTm, hQ, hSp, hMem, hPre, fun st hStMem => ?_⟩
      have hSt := hStep st hStMem; cases st with
      | fault => exact hSt
      | halt out c' =>
          refine ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hImp out c' ?_ hSt.2.2.2.2⟩
          simp only [ramRunWithin, simulateQ_bind, mem_support_bind_iff]; exact ⟨.halt out c', hStMem, by simp⟩
      | next c' =>
          exact ih c' hSt fun out c'' hMemSub hPost =>
            hImp out c'' (by simp only [ramRunWithin, simulateQ_bind, mem_support_bind_iff]; exact ⟨.next c', hStMem, hMemSub⟩) hPost

private theorem evalRAMPhase_eq_map_ramRunWithin {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : Nat} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs =
      (fun o => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty r)) <$>
      ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ := by
  unfold evalRAMPhase ramRunPhase; rw [hLoad]; simp only [map_eq_bind_pure_comp, Function.comp_def]; congr 1; funext o; cases o <;> rfl

private theorem mem_support_capTargetQueries {α : Type} {P : α → Prop} (d : α) (hd : P d) :
    ∀ (rem : Nat) (mx : OracleComp (unifSpec + primSpec) α),
      (∀ x ∈ supportAnsAt (spec := primSpec) primAnsBudget mx, P x) →
      ∀ {x}, x ∈ support (capTargetQueries primAnsBudget d rem mx) → P x := by
  intro rem mx; induction mx generalizing rem with
  | pure a => intro hP _ hx; change _ ∈ support (pure a) at hx; rw [mem_support_pure_iff] at hx; exact hx ▸ hP a (by simp [supportAnsAt])
  | queryBind q k ih =>
      intro hP _ hx; cases q with
      | inl u =>
          change _ ∈ support (OracleComp.queryBind (spec := unifSpec + primSpec) (.inl u) fun v => capTargetQueries primAnsBudget d rem (k v)) at hx
          rw [PFunctor.FreeM.mem_support_liftBind] at hx; rcases hx with ⟨v, hv⟩
          exact ih v rem (fun y hy => hP y (by rw [supportAnsAt, simulateQ_restrictAnsAt_queryBind_inl, PFunctor.FreeM.mem_support_liftBind]; exact ⟨v, hy⟩)) hv
      | inr q =>
          cases rem with
          | zero => change _ ∈ support (pure d) at hx; rw [mem_support_pure_iff] at hx; exact hx ▸ hd
          | succ rem =>
              change _ ∈ support (OracleComp.queryBind (spec := unifSpec + primSpec) (.inr q) fun a =>
                if ShortAnsAt primSpec primAnsBudget q a then capTargetQueries primAnsBudget d rem (k a) else pure d) at hx
              rw [PFunctor.FreeM.mem_support_liftBind] at hx; rcases hx with ⟨a, ha⟩
              by_cases hS : ShortAnsAt primSpec primAnsBudget q a
              · simp only [hS, ↓reduceIte] at ha
                exact ih a rem (fun y hy => hP y (by rw [supportAnsAt, simulateQ_restrictAnsAt_queryBind_inr, PFunctor.FreeM.mem_support_liftBind]; exact ⟨⟨a, hS⟩, hy⟩)) ha
              · simp only [hS, ↓reduceIte, mem_support_pure_iff] at ha; exact ha ▸ hd

private theorem encode_kemKeyGen_le_ramWireMin {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {pk sk : Bytes}
    (hMem : (pk, sk) ∈ support (sampleKemKeyGen P)) : (BitCodec.encode (pk, sk)).length ≤ ramWireMin := by
  simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hMem; rcases hMem with ⟨seed, _, hEq⟩
  have hV := hP.kemKeyGen_valid seed
  rw [bitCodec_encode_prod_length, bitCodec_encode_bytes_length, bitCodec_encode_bytes_length,
    congrArg Prod.fst hEq, congrArg Prod.snd hEq, hV.1, hV.2]; exact Nat.le_of_sub_eq_zero rfl
private theorem encode_kemEncaps_le_ramWireMin {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {pk r ss ct : Bytes}
    (hEnc : P.kemEncaps pk r = some (ss, ct)) : (BitCodec.encode (ss, ct)).length ≤ ramWireMin := by
  have hL := hP.kemEncaps_len pk r ss ct hEnc
  rw [bitCodec_encode_prod_length, bitCodec_encode_bytes_length, bitCodec_encode_bytes_length, hL.1, hL.2]; exact Nat.le_of_sub_eq_zero rfl
private theorem isPrimQuery₀_of_isRight {α : Type} {m : OracleComp (unifSpec + primSpec) α} {n : Nat}
    (h : m.IsQueryBoundP (fun q => q.isRight = true) n) : m.IsQueryBoundP (fun q => _root_.SignalPqxdh.isPrimQuery₀ q = true) n :=
  isQueryBoundP_mono_pred (fun q hq => by cases q <;> simp [_root_.SignalPqxdh.isPrimQuery₀] at hq ⊢) _ _ h
private theorem ramLoad_queries_zero {r w : Nat} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c) : c.queries = 0 := by
  unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
private theorem probComp_bind_coupled_eq {α₁ α₂ β₁ β₂ γ δ : Type} {m₁ : ProbComp α₁} {m₂ : ProbComp α₂}
    {c : ProbComp (β₁ × β₂)} {f₁ : α₁ → β₁} {f₂ : α₂ → γ} {fMap : β₂ → γ} {g₁ : β₁ → ProbComp δ} {g₂ : γ → ProbComp δ}
    (h₁ : f₁ <$> m₁ = Prod.fst <$> c) (h₂ : f₂ <$> m₂ = fMap <$> (Prod.snd <$> c))
    (hEq : ∀ ab ∈ support c, g₁ ab.1 = g₂ (fMap ab.2)) :
    (m₁ >>= fun p => g₁ (f₁ p)) = (m₂ >>= fun p => g₂ (f₂ p)) := by
  rw [← bind_map_eq f₁ m₁ g₁, h₁, bind_map_eq, ← bind_map_eq f₂ m₂ g₂, h₂, bind_map_eq, bind_map_eq]
  exact probComp_bind_congr_support hEq

private theorem ramPhase_tighten_Q {r w T Q_big Q_tight Sp : Nat} {p : RAMProgram r}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {post : List Bool → RAMSnapshot r → Prop}
    {β : Type} {f : List Bool × RAMSnapshot r → β} {rhs : OracleComp (unifSpec + primSpec) β}
    (hLoad : ramLoad w snap bs = some c₀)
    (hRun : ramRunHaltsAt primSpec w p T Q_big Sp primAnsBudget (fun _ => True) post T c₀)
    (hEq : eqOnAnsAt (spec := primSpec) primAnsBudget (f <$> evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs) rhs)
    (hQB : (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) rhs).IsQueryBoundP (fun q => q.isRight = true) Q_tight) :
    RAMPhaseHaltsStepAt primSpec w p T Q_tight Sp primAnsBudget (fun _ => True) post snap bs := by
  rw [← hEq, evalRAMPhase_eq_map_ramRunWithin hLoad, simulateQ_map, simulateQ_map] at hQB
  exact ⟨c₀, hLoad, ramRunHaltsAt_tighten_Q T c₀ Q_tight hRun
    (isQueryBoundP_map_inv _ _ Q_tight (isQueryBoundP_map_inv _ _ Q_tight hQB))
    (Nat.le_of_eq (by rw [ramLoad_queries_zero hLoad, Nat.zero_add]))⟩

private theorem targetRAMWithin2_shcr_package {S : Setup} {b : QueryBudget}
    {w T_out Q_big D_out : Nat} (tb? : Option Nat) (sIdx : Nat)
    (A : BoundedAdv (KeyIndAdversary S) b)
    {MidSt : Type}
    {choose : (Bytes × Bytes) → OracleComp (unifSpec + primSpec) (Bytes × MidSt)}
    {find : MidSt → (Bytes × Bytes) → OracleComp (unifSpec + primSpec) Bytes}
    (hTR : TargetRAMWithin2 primSpec w ramWireMin ramWireMin primAnsBudget T_out Q_big D_out
      choose find)
    (hCoup : ∀ x₁ : Bytes × Bytes, (BitCodec.encode x₁).length ≤ ramWireMin →
      CoupledOnAns (W := primSpec) primAnsBudget
        (choose x₁)
        (runTransducer2Stage1 (shcrWInit S tb?) (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1
          A.1.run x₁)
        (fun a bOut => a.1 = bOut.1 ∧
          ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
            eqOnAnsAt (spec := primSpec) primAnsBudget (find a.2 x₂)
              (runTransducer2Stage2 shcrWResume (shcrWHandle2 tb? sIdx S b) (shcrWFinish b)
                (shcrWEarlyFinish b) bOut.2 x₂))) :
    ∃ shcrAdv : KemShCrAdv,
      (shcrAdv.Bounded ∧ shcrAdv.q_prim ≤ primQueryBudget S b) ∧
      KemShCrNativeRAMWithin w T_out D_out shcrAdv ∧
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
        KemShCr P shcrAdv = KemShCr P (shcrFunVMAdv tb? sIdx S b (A_guarded A)) := by
  let Q_tight := primQueryBudget S b
  let StInv : MidSt → Prop := fun st =>
    ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (find st x₂)).IsQueryBoundP
        (fun q => q.isRight = true) Q_tight
  let St' := { st : MidSt // StInv st }
  have hPairOk : ∀ (x₁ : Bytes × Bytes), (BitCodec.encode x₁).length ≤ ramWireMin →
      ∀ p ∈ supportAnsAt (spec := primSpec) primAnsBudget (choose x₁), StInv p.2 := by
    intro x₁ hx₁ p hp
    rcases hCoup x₁ hx₁ with ⟨c, hC⟩
    rw [supportAnsAt, hC.1, simulateQ_map] at hp
    rcases (mem_support_map_iff' _ _ _).mp hp with ⟨ab, hab, rfl⟩
    have hMem2 : ab.2 ∈ support (runTransducer2Stage1 (shcrWInit S tb?) (shcrWHandle1 tb? sIdx S b)
        shcrWOnHalt1 A.1.run x₁) :=
      mem_support_of_restrictAnsAt primAnsBudget
        (by rw [hC.2.1, simulateQ_map]; exact (mem_support_map_iff' _ _ _).mpr ⟨ab, hab, rfl⟩)
    intro x₂ hx₂; rw [(hC.2.2 ab hab).2 x₂ hx₂]
    exact isQueryBoundP_restrictAnsAt primAnsBudget _ Q_tight
      (runTransducer2Stage2_w_queryBound tb? sIdx b A x₁ hMem2 x₂)
  have hQB1 : ∀ (x₁ : Bytes × Bytes), (BitCodec.encode x₁).length ≤ ramWireMin →
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (choose x₁)).IsQueryBoundP
        (fun q => q.isRight = true) Q_tight := fun x₁ hx₁ =>
    isQueryBoundP_restrictAnsAt_of_coupledOnAns_right (hCoup x₁ hx₁)
      (isQueryBoundP_restrictAnsAt primAnsBudget _ _ (runTransducer2Stage1_w_queryBound tb? sIdx b A x₁))
  have hEmptyLen : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ ramWireMin := by
    rw [bitCodec_encode_prod_length, bitCodec_encode_bytes_length]; simp [ramWireMin]
  obtain ⟨p0, hp0⟩ := supportAnsAt_nonempty primSpec_shortAnsAt_nonempty (choose ([], []))
  have hp0Ok : StInv p0.2 := hPairOk ([], []) hEmptyLen p0 hp0
  let findFn : MidSt → Bytes → Bytes → OracleComp (unifSpec + primSpec) Bytes := fun st ss ct =>
    if (BitCodec.encode (ss, ct)).length ≤ ramWireMin then
      capTargetQueries primAnsBudget ([] : Bytes) Q_tight (find st (ss, ct))
    else pure []
  let shcrAdv : KemShCrAdv := {
    State := St'
    q_prim := Q_tight
    choosePk := fun pk sk =>
      if h : (BitCodec.encode (pk, sk)).length ≤ ramWireMin then
        (fun p => (p.1.1, ⟨p.1.2,
            mem_support_capTargetQueries (P := fun q : Bytes × MidSt => StInv q.2)
              p0 hp0Ok Q_tight (choose (pk, sk)) (hPairOk (pk, sk) h) p.2⟩)) <$>
          ShcrEquiv.attachSupport (capTargetQueries primAnsBudget p0 Q_tight (choose (pk, sk)))
      else pure ([], ⟨p0.2, hp0Ok⟩)
    findCollision := fun st ss ct => findFn st.1 ss ct
  }
  have hBnd : shcrAdv.Bounded ∧ shcrAdv.q_prim ≤ Q_tight := by
    refine ⟨⟨fun pk sk => ?_, fun st ss ct => ?_⟩, le_refl _⟩
    · dsimp only [shcrAdv]; by_cases h : (BitCodec.encode (pk, sk)).length ≤ ramWireMin
      · simp only [h, ↓reduceDIte]; exact isQueryBoundP_map _ ((ShcrEquiv.isQueryBoundP_attachSupport_iff ..).mpr
          (isPrimQuery₀_of_isRight (isQueryBoundP_capTargetQueries primAnsBudget p0 Q_tight _)))
      · simp only [h, ↓reduceDIte]; exact isQueryBoundP_pure _
    · dsimp only [shcrAdv, findFn]; by_cases h : (BitCodec.encode (ss, ct)).length ≤ ramWireMin
      · simp only [h, ↓reduceIte]; exact isPrimQuery₀_of_isRight (isQueryBoundP_capTargetQueries primAnsBudget [] Q_tight _)
      · simp only [h, ↓reduceIte]; exact isQueryBoundP_pure _
  have hChooseEq : ∀ (x₁ : Bytes × Bytes) (hx₁ : (BitCodec.encode x₁).length ≤ ramWireMin),
      eqOnAnsAt (spec := primSpec) primAnsBudget
        ((fun p : Bytes × St' => (p.1, p.2.1)) <$> shcrAdv.choosePk x₁.1 x₁.2) (choose x₁) := by
    intro x₁ hx₁; dsimp only [shcrAdv]; simp only [hx₁, ↓reduceDIte]
    rw [Functor.map_map]
    change eqOnAnsAt (spec := primSpec) primAnsBudget
      (Subtype.val <$> ShcrEquiv.attachSupport (capTargetQueries primAnsBudget p0 Q_tight (choose x₁))) (choose x₁)
    rw [ShcrEquiv.map_val_attachSupport]
    exact eqOnAnsAt_capTargetQueries primAnsBudget p0 Q_tight (choose x₁) (hQB1 x₁ hx₁)
  have hFindEq : ∀ (st : St') (x₂ : Bytes × Bytes) (hx₂ : (BitCodec.encode x₂).length ≤ ramWireMin),
      eqOnAnsAt (spec := primSpec) primAnsBudget (shcrAdv.findCollision st x₂.1 x₂.2) (find st.1 x₂) := by
    intro st x₂ hx₂; dsimp only [shcrAdv, findFn]; simp only [hx₂, ↓reduceIte]
    exact eqOnAnsAt_capTargetQueries primAnsBudget [] Q_tight (find st.1 x₂) (st.2 x₂ hx₂)
  have hNative : KemShCrNativeRAMWithin w T_out D_out shcrAdv := by
    rcases hTR with ⟨r, p₁, p₂, dCh, dOut, enc, T₁, T₂, Sp, hTRr⟩
    refine ⟨fun x₁ => shcrAdv.choosePk x₁.1 x₁.2, fun st x₂ => shcrAdv.findCollision st x₂.1 x₂.2,
      ⟨r, p₁, p₂, dCh, dOut, fun st : St' => enc st.1, T₁, T₂, Sp, hTRr.1, hTRr.2.1, ?_, ?_⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro x₁ hx₁
      have hS1 := hTRr.2.2.1 x₁ hx₁
      rcases hS1.1 with ⟨c₀, hLoad₁, hRun₁⟩
      have hEq₁ := hS1.2
      refine ⟨?_, ?_⟩
      · have hRun₁Post : ramRunHaltsAt primSpec w p₁ T₁ Q_big Sp primAnsBudget (fun _ => True)
            (fun out σ =>
              (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
              ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
                RAMPhaseHaltsStepAt primSpec w p₂ T₂ Q_tight Sp primAnsBudget (fun _ => True)
                  (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
                  σ (BitCodec.encode x₂))
            T₁ c₀ := by
          refine ramRunHaltsAt_strengthen_post T₁ c₀ hRun₁ fun out c' hMemRun hPost => ⟨hPost.1, fun x₂ hx₂ => ?_⟩
          rcases hPost.2 x₂ hx₂ with ⟨c₂, hLoad₂, hRun₂⟩
          have hMemEval₁ : (decodeOrDefault dCh out, ⟨c'.data, c'.touched⟩) ∈
              supportAnsAt (spec := primSpec) primAnsBudget
                ((fun o => (decodeOrDefault dCh o.1, o.2)) <$>
                  evalRAMPhase (spec := primSpec) w RAMMacros.none p₁ T₁ (RAMSnapshot.empty r) (BitCodec.encode x₁)) := by
            rw [evalRAMPhase_eq_map_ramRunWithin hLoad₁, supportAnsAt, simulateQ_map, simulateQ_map]
            exact (mem_support_map_iff' _ _ _).mpr ⟨(out, ⟨c'.data, c'.touched⟩),
              (mem_support_map_iff' _ _ _).mpr ⟨some (out, c'), hMemRun, rfl⟩, rfl⟩
          rw [supportAnsAt, hEq₁, simulateQ_map] at hMemEval₁
          rcases (mem_support_map_iff' _ _ _).mp hMemEval₁ with ⟨cs, hcs, hEqPair⟩
          have hQB2 := hPairOk x₁ hx₁ cs hcs x₂ hx₂
          have hEq2C := hTRr.2.2.2 cs.2 x₂ hx₂
          have hEncEq : enc cs.2 = ⟨c'.data, c'.touched⟩ := congrArg Prod.snd hEqPair
          rw [hEncEq] at hEq2C
          exact ramPhase_tighten_Q hLoad₂ hRun₂ hEq2C hQB2
        have h1 : (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            ((fun cs => (cs.1, enc cs.2)) <$> choose x₁)).IsQueryBoundP (fun q => q.isRight = true) Q_tight := by
          rw [simulateQ_map]; exact isQueryBoundP_map _ (hQB1 x₁ hx₁)
        exact ramPhase_tighten_Q hLoad₁ hRun₁Post hEq₁ h1
      · unfold eqOnAnsAt at hEq₁ ⊢; rw [hEq₁]
        rw [show (fun cs : Bytes × St' => (cs.1, enc cs.2.1)) <$> shcrAdv.choosePk x₁.1 x₁.2 =
            (fun cs : Bytes × MidSt => (cs.1, enc cs.2)) <$>
              ((fun p : Bytes × St' => (p.1, p.2.1)) <$> shcrAdv.choosePk x₁.1 x₁.2) by simp [Functor.map_map],
          simulateQ_map, simulateQ_map, hChooseEq x₁ hx₁]
    · intro st x₂ hx₂; unfold eqOnAnsAt; rw [hTRr.2.2.2 st.1 x₂ hx₂, ← hFindEq st x₂ hx₂]
  have hAdvEq : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      KemShCr P shcrAdv = KemShCr P (shcrFunVMAdv tb? sIdx S b (A_guarded A)) := fun P hP hSpqr => by
    refine kemShCr_eq_of_phase1 fun pkSk hPkSk => ?_
    have hLen1 := encode_kemKeyGen_le_ramWireMin hP hPkSk
    rcases hCoup pkSk hLen1 with ⟨c, hC⟩
    have hLhsChoose : (fun p : Bytes × St' => (p.1, p.2.1)) <$>
        simulateQ (primBaseImpl P) (shcrAdv.choosePk pkSk.1 pkSk.2) =
        Prod.fst <$> simulateQ (primBaseImpl P) c := by
      rw [← simulateQ_map, simulateQ_primBaseImpl_of_eqOnAnsAt hP hSpqr (hChooseEq pkSk hLen1),
        simulateQ_primBaseImpl_of_eqOnAnsAt hP hSpqr hC.1, simulateQ_map]
    have hRhsChoose : (fun p : Bytes × ShcrEquiv.ShcrMidState S b => (p.1, p.2.1)) <$>
        simulateQ (primBaseImpl P) ((shcrFunVMAdv tb? sIdx S b (A_guarded A)).choosePk pkSk.1 pkSk.2) =
        (fun p : Bytes × (ShcrWSt S × PausedAdv (keyIndSpec S) Bool) =>
          (p.1, (p.2.1.1, mapPausedAdv p.2.2))) <$> (Prod.snd <$> simulateQ (primBaseImpl P) c) := by
      have hFun1 : (fun p : Bytes × ShcrEquiv.ShcrMidState S b => (p.1, p.2.1)) <$>
          (shcrFunVMAdv tb? sIdx S b (A_guarded A)).choosePk pkSk.1 pkSk.2 =
          runShcrStage1 primQueryOp tb? sIdx b (A_guarded A).1.run pkSk := by
        dsimp only [shcrFunVMAdv]; rw [Functor.map_map]; exact ShcrEquiv.map_val_attachSupport _
      have hPull : (fun p : Bytes × ShcrEquiv.ShcrMidState S b => (p.1, p.2.1)) <$>
          simulateQ (primBaseImpl P) ((shcrFunVMAdv tb? sIdx S b (A_guarded A)).choosePk pkSk.1 pkSk.2) =
          simulateQ (primBaseImpl P) ((fun p : Bytes × ShcrEquiv.ShcrMidState S b => (p.1, p.2.1)) <$>
            (shcrFunVMAdv tb? sIdx S b (A_guarded A)).choosePk pkSk.1 pkSk.2) := (simulateQ_map _ _ _).symm
      rw [hPull, hFun1, ← runTransducer2Stage1_w_eq tb? sIdx b A pkSk,
        simulateQ_map, simulateQ_primBaseImpl_of_eqOnAnsAt hP hSpqr hC.2.1, simulateQ_map]
    refine probComp_bind_coupled_eq
      (g₁ := fun p => kemShCrPhase2 P pkSk.1 pkSk.2 p.1 (fun ss ct => simulateQ (primBaseImpl P) (findFn p.2 ss ct)))
      (g₂ := fun p => kemShCrPhase2 P pkSk.1 pkSk.2 p.1 (fun ss ct => simulateQ (primBaseImpl P) (runShcrStage2 primQueryOp tb? sIdx b p.2 (ss, ct))))
      hLhsChoose hRhsChoose fun ab hab => ?_
    have habAns := mem_supportAnsAt_of_mem_support_primBaseImpl hP hSpqr hab
    have hCR := hC.2.2 ab habAns
    have hStInv : StInv ab.1.2 := hPairOk pkSk hLen1 ab.1
      (by rw [supportAnsAt, hC.1, simulateQ_map]; exact (mem_support_map_iff' _ _ _).mpr ⟨ab, habAns, rfl⟩)
    have hReady := runTransducer2Stage1_w_ready tb? sIdx b A pkSk
      (mem_support_of_restrictAnsAt primAnsBudget
        (by rw [hC.2.1, simulateQ_map]; exact (mem_support_map_iff' _ _ _).mpr ⟨ab, habAns, rfl⟩))
    rw [hCR.1]
    refine kemShCrPhase2_congr fun r ss ct hEnc => ?_
    have hLen2 := encode_kemEncaps_le_ramWireMin hP hEnc
    dsimp only [findFn]; simp only [hLen2, ↓reduceIte]
    rw [simulateQ_primBaseImpl_of_eqOnAnsAt hP hSpqr
          (eqOnAnsAt_capTargetQueries primAnsBudget [] Q_tight (find ab.1.2 (ss, ct)) (hStInv (ss, ct) hLen2)),
      simulateQ_primBaseImpl_of_eqOnAnsAt hP hSpqr (hCR.2 (ss, ct) hLen2),
      runTransducer2Stage2_w_eq tb? sIdx b hReady (ss, ct)]
  exact ⟨shcrAdv, hBnd, hNative, hAdvEq⟩

/-! ### 4.6 Headline Theorem: `shcr_ram_witness_27` -/

theorem shcr_ram_witness_27 (S : Setup) :
    SetupFits32 S →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := n + 2 ^ 18
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b),
        GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
        ∃ shcrAdv : KemShCrAdv,
          (shcrAdv.Bounded ∧ shcrAdv.q_prim ≤ primQueryBudget S b) ∧
          KemShCrNativeRAMWithin w (2 * pqxdhTimeH S b b.q_ro T_A nIO)
            (pqxdhDescH (2 ^ 27) D_A) shcrAdv ∧
          KemShCr P (shcrReductionKeyInd1KeyActive S b A) ≤ KemShCr P shcrAdv := by
  intro hS P hP hSpqr b w n T_A D_A nIO hWin hnLo hnHi hOK hFitDA A hAdv
  rcases exists_best_tb_sIdx S P b A with ⟨tb?, sIdx, hBest⟩
  rcases shcr_budget_domination (tb? := tb?) (sIdx := sIdx) hWin hS hnLo hnHi hOK hFitDA with ⟨hQ, hFit, hDom⟩
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let Q_eff := min b.q_total (M_off + M_on)
  let D := shcrDriver2Spec (Q_eff := Q_eff)
    (stepB := M_off * (shcrWRoCost b nIO).steps + M_on * (shcrWOnCost b n nIO).steps)
    (bulkB := M_off * (shcrWRoCost b nIO).bulk + M_on * (shcrWOnCost b n nIO).bulk)
    (qB := M_off * (shcrWRoCost b nIO).q + M_on * (shcrWOnCost b n nIO).q)
    (heapB := M_off * (shcrWRoCost b nIO).heap + M_on * (shcrWOnCost b n nIO).heap)
    (tb? := tb?) (sIdx := sIdx) (S := S) (b := b) hWin.1 hS hnLo hnHi hQ hFit
  have hQCosts := queryCostWithin_split (ansBG := fun _ => n) (handleCost := D.handleCost)
    (roCost := shcrWRoCost b nIO) (onCost := shcrWOnCost b n nIO) A
    (fun q hq => by
      have hR := (isKeyIndRoQuery_iff_isRoQuery q).mp hq
      change CompileOps.costLe (if isRoQuery q then shcrWRoCost b nIO else shcrWOnCost b n nIO) _
      simp [hR, CompileOps.costLe])
    (fun q hq => by
      have hR := (isKeyIndOnlineQuery_iff_isRoQuery q).mp hq
      change CompileOps.costLe (if isRoQuery q then shcrWRoCost b nIO else shcrWOnCost b n nIO) _
      simp [hR, CompileOps.costLe])
  have hFitN := (fits_and_wordsFor_of_le_nIO hWin hOK (Nat.le_add_right n (2 ^ 18))).1
  have hIn := fits_and_wordsFor_of_le_nIO hWin hOK (Nat.le_trans hnLo (Nat.le_add_right n (2 ^ 18)))
  rcases funVM_linked2_targetRAMWithin2
    (lawfulBitCodec_keyIndQuery S) lawfulBitCodec_bytes lawfulBitCodec_bytes
    ([] : Bytes) ([] : Bytes) D
    (gameAdvRAMWithin_tighten_Q A hAdv)
    hQCosts.1 hQCosts.2.1 hQCosts.2.2.1 hQCosts.2.2.2
    hWin.1 hWin.2 (le_refl _) primSpec_shortAnsAt_nonempty
    hFitN hIn.1 hIn.1 hIn.2 hIn.2 hFitDA hDom.2.1 hDom.1
    (le_refl _) (le_refl _) hDom.2.2.1 (le_refl _) hDom.2.2.2 with ⟨MidSt, choose, find, hRes⟩
  rcases targetRAMWithin2_shcr_package tb? sIdx A hRes.1 hRes.2 with ⟨shcrAdv, hPkg⟩
  refine ⟨shcrAdv, hPkg.1, hPkg.2.1, ?_⟩
  calc KemShCr P (shcrReductionKeyInd1KeyActive S b A)
      ≤ KemShCr P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b A) := hBest
    _ = KemShCr P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b (A_guarded A)) :=
        (kemShCr_A_guarded_eq hP tb? sIdx b A).symm
    _ = KemShCr P (shcrFunVMAdv tb? sIdx S b (A_guarded A)) :=
        (kemShCr_shcrFunVMAdv_eq P tb? sIdx S b (A_guarded A)).symm
    _ = KemShCr P shcrAdv := (hPkg.2.2 P hP hSpqr).symm

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitness
