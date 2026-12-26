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
public import Computational.Proofs.WordRAMVM.FunVM.Driver2
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessOracle

import VCVio.OracleComp.SimSemantics.SimulateQ
import Computational.Proofs.WordRAMVM.FunVM.WireCodec
import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
import Computational.Proofs.WordRAMVM.FunVM.Compile
import Computational.Proofs.WordRAMVM.FunVM.CompileOps
import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval

/-!
# FunVM PQXDH `KemShCr` Guarded Transducer & `FunDriver2Spec` (`ShcrWitnessDriver`)

Provides the lawful codecs, `FValNatOnly`/`FValSmall` bridges, guarded 6-entry pure transducer
(`shcrWInit`, `shcrWHandle1`, `shcrWOnHalt1`, `shcrWResume`, `shcrWEarlyFinish`, `shcrWHandle2`,
`shcrWFinish`), all six `FunCallOk` proofs, schema register/size bounds, and `shcrDriver2Spec`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessDriver

open OracleComp OracleSpec
open _root_.SignalPqxdh (Bytes Setup QueryBudget PrimQuery primSpec DRKey PreKeyBundleInput
  HandshakeHdr SessionId KeyIndQuery KeyIndResponse keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 primAnsBudget ramWireMin)
open _root_.MainSecurity (BitCodec LawfulBitCodec Fits ShortAnsAt restrictAnsAt wordsFor ramWireMax)
open Computational.Proofs.WordRAMVM.FunVM.Syntax
  (FVal FVar FStmt FFunc FProg FCost FEnv OracleHandler mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec
  (encode decodeW_encode bitCodec_encode_bytes_length)
open Computational.Proofs.WordRAMVM.FunVM.Compile
  (restrictOracleHandler simulateQ_restrictAnsAt_evalFStmt)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (FunCallOk drvScratch)
open Computational.Proofs.WordRAMVM.FunVM.Driver2 (FunDriver2Spec drv2CodecRegs)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
  (primQueryOp optToFVal bytesPairToFVal drKeyToFVal handlesPrimOracle_with seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
  (bytesPair_div9_of_encode_le keyIndQuery_tag9_bytes FValSmallLike
   fvalSmall_bytesPair_of_encode fvalSmall_sessionId fvalSmall_keyIndQuery_of_encode
   mem_support_of_restrictAnsAt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
  (shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema keyIndQuerySchema keyIndRespSchema
   shcrIn1Schema_fitsW shcrChSchema_fitsW shcrIn2Schema_fitsW shcrOutSchema_fitsW
   keyIndQuerySchema_fitsW keyIndRespSchema_fitsW
   encode_shcrIn1 encode_shcrCh encode_shcrIn2 encode_shcrOut
   encode_keyIndQuery encode_keyIndResp
   keyIndQueryToFVal keyIndRespToFVal preKeyBundleToFVal handshakeHdrToFVal sessionIdToFVal
   idShcrInit idShcrHandle1 idShcrOnHalt1 idShcrResume idShcrHandle2 idShcrFinish
   shcrFProg shcrFProg_array_size shcrFProg_wf)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
  (EvalOk evalPureBlock evalPurePrefix ShcrVMState shcrVMStateToFVal ShcrVMInv
   prinEntryToFVal spkEntryToFVal opkEntryToFVal initSessToFVal respSessToFVal
   tripleToFVal seenKyberToFVal pausedToFVal bundleBytesLe hdrBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (primUnitStep primUnitBulk primUnitHeap
   fcost_add_steps fcost_add_bulk fcost_add_q fcost_add_heap)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (ShcrVMStructInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval (PausedFresh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval (RespUsedInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
  (ShcrPureState toPure isRoQuery queryBytesLe queryBytesLe_of_encode_le
   bytesPairToFVal_fitsW keyIndQueryToFVal_fitsW
   dispatchSpec shcrInitSpec shcrHandle1Spec shcrOnHalt1Spec
   shcrResumePausedSpec shcrEarlyFinishSpec shcrHandle2Spec shcrFinishSpec
   shcrFProg_get_init shcrFProg_get_handle1 shcrFProg_get_onHalt1 shcrFProg_get_resume
   shcrFProg_get_handle2 shcrFProg_get_finish
   eval_initFn eval_handle1Fn eval_onHalt1Fn eval_resumeFn_halted eval_resumeFn_paused
   eval_handle2Fn eval_finishFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
  (shcrMaxB shcrAMax shcrRespMaxBits shcrChMaxBits shcrOutMaxBits
   shcrStepPerQ shcrBulkPerQ shcrHeapPerQ shcrMaxAnsWords
   guardResp bitCodec_encode_guardResp_le guardResp_shortAnsAt
   idGuardResp idWInit idWHandle1 idWOnHalt1 idWResume idWHandle2 idWFinish
   wInitFn wHandle1Fn wOnHalt1Fn wResumeFn wHandle2Fn wFinishFn shcrWitnessProg
   eval_guardRespFn shcrWitnessProg_size shcrWitnessProg_get_lt shcrWitnessProg_get_73
   shcrWitnessProg_get_74 shcrWitnessProg_get_75 shcrWitnessProg_get_76 shcrWitnessProg_get_77
   shcrWitnessProg_get_78 shcrWitnessProg_get_79 shcrWitnessProg_progMaxLocals
   shcrWitnessProg_progStepMult shcrWitnessProg_progMaxOwnRegs shcrWitnessProg_codeFit
   shcrWitnessProg_wf)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessOracle
  (shcrOracleHandler addQCost oracleHandlerSoundOnAns_shcrOracleHandler
   primOracleHandlerZero emitShort_emitPrimShort handlesPrimOracle_zero_restrict
   primCostBounded_zero stmtCallsLt stmtCallsLt_of_wf evalFStmt_append_prefix
   FValNatOnly FValNatOnlyList FValSmall FValSmallList FValTree15 FValVmState
   FValPairVmSmall funCallOk_of_evalOk_zero avlTree_toFVal_inj fvalVmState_of_natOnly
   evalOk_shcrInner_ret)

public section

/-! ## 0. Direct `Nat` Arithmetic & Indexing Helpers -/

private theorem two_pos : 0 < 2 := Nat.succ_pos 1
private theorem pow2_le_pow32 : 2 ^ 5 ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos (Nat.le_of_sub_eq_zero rfl)
private theorem one_le_of_pow32 {B : Nat} (hB : 2 ^ 32 ≤ B) : 1 ≤ B :=
  Nat.le_trans (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 1 ≤ 2 ^ 5) pow2_le_pow32) hB
private theorem lt_pow32_le {x n B : Nat} (hx : x < n) (hn : n ≤ 2 ^ 32) (hB : 2 ^ 32 ≤ B) : x ≤ B :=
  Nat.le_trans (Nat.le_trans (Nat.le_of_lt hx) hn) hB
private theorem fin1_cases {P : (i : Nat) → i < 1 → Prop} (h0 : P 0 (Nat.zero_lt_one)) :
    ∀ (i : Nat) (hi : i < 1), P i hi
  | 0, _ => h0 | _ + 1, h => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
private theorem fin2_cases {P : (i : Nat) → i < 2 → Prop} (h0 : P 0 (Nat.succ_pos 1)) (h1 : P 1 (Nat.lt_succ_self 1)) :
    ∀ (i : Nat) (hi : i < 2), P i hi
  | 0, _ => h0 | 1, _ => h1 | _ + 2, h => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
private theorem and12_pick {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12) :
    (a1 ∧ a2 ∧ a3) ∧ (a5 ∧ a12) :=
  ⟨⟨h.1, h.2.1, h.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩⟩
private theorem and12_last {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13) : a13 := h.2.2.2.2.2.2.2.2.2.2.2.2
private theorem and13_last {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13 ∧ a14) : a14 := h.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem and13_12 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13 ∧ a14) : a13 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem and13_pick {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13) :
    (a1 ∧ a2 ∧ a3) ∧ (a5 ∧ a12) :=
  ⟨⟨h.1, h.2.1, h.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
private theorem and13_pick1_13 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13) : a1 ∧ a13 :=
  ⟨h.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem and14_pick {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13 ∧ a14) :
    ((a1 ∧ a2) ∧ (a3 ∧ a4)) ∧ ((a5 ∧ a6) ∧ (a12 ∧ a13)) :=
  ⟨⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩,
   ⟨⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩, ⟨h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩⟩
private theorem and14_pick1_14 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13 ∧ a14) : a1 ∧ a14 :=
  ⟨h.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem and15_14 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Prop}
    (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13 ∧ a14 ∧ a15 ∧ a16) : a15 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nat_add_le_add4 {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Nat} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) :
    a₁ + a₂ + a₃ + a₄ ≤ b₁ + b₂ + b₃ + b₄ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
private theorem nat_add_le_add3 {a₁ a₂ a₃ b₁ b₂ b₃ : Nat} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) :
    a₁ + a₂ + a₃ ≤ b₁ + b₂ + b₃ := Nat.add_le_add (Nat.add_le_add h1 h2) h3
private theorem pow_le_pow_of_le_64 {w : Nat} (hw : 64 ≤ w) : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hw
private theorem pow63_le_pow_pred {w : Nat} (hw : 64 ≤ w) : 2 ^ 63 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right two_pos (Nat.le_sub_of_add_le hw)
private theorem one_le_of_le64 {w : Nat} (hw : 64 ≤ w) : 1 ≤ w := Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 1 ≤ 64) hw
private theorem fits_of_lt_pow64 {w k x : Nat} (hw : 64 ≤ w) (hk : k ≤ 64) (hx : x < 2 ^ k) : Fits w x :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.pow_le_pow_right two_pos hk) (pow_le_pow_of_le_64 hw))
private theorem lt_pow32_of_lt_pow {k x : Nat} (hk : k ≤ 32) (hx : x < 2 ^ k) : x < 2 ^ 32 :=
  Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos hk)
theorem prog_idx_lt {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} {id : Nat} (h : id < 80) :
    id < Array.size (shcrWitnessProg tb? sIdx S b) := by rw [shcrWitnessProg_size]; exact h
private theorem primUnitStep_zero (maxB : Nat) : primUnitStep 0 maxB = 64 := by simp only [primUnitStep, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
private theorem primUnitBulk_zero (maxB : Nat) : primUnitBulk 0 maxB = 64 := by simp only [primUnitBulk, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
private theorem primUnitHeap_zero (maxB : Nat) : primUnitHeap 0 maxB = 64 := by simp only [primUnitHeap, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]

/-! ## 1. Lawful Codecs, `FValNatOnly`/`FValSmall` Bridges, & `EvalOk` Support Transfer -/

theorem lawfulBitCodec_bytes : LawfulBitCodec Bytes := Common.BudgetDom.lawfulBitCodec_bytes
theorem lawfulBitCodec_keyIndQuery (S : Setup) : LawfulBitCodec (KeyIndQuery S) := Common.BudgetDom.lawfulBitCodec_keyIndQuery S

private theorem fvalSmallList_of_forall {B M : Nat} {vs : List FVal} (h : ∀ v ∈ vs, FValSmall B M v) : FValSmallList B M vs := by
  induction vs with | nil => exact trivial | cons v vs ih => exact ⟨h v (.head _), ih fun y hy => h y (.tail _ hy)⟩
private theorem fvalSmallLike_shcr (B M : Nat) : FValSmallLike B M (FValSmall B M) :=
  ⟨trivial, fun _ => trivial, fun _ hk => hk, fun _ h => h, fun _ _ ht hv => ⟨ht, hv⟩,
   fun _ h => fvalSmallList_of_forall h, fun _ h => fvalSmallList_of_forall h⟩
private theorem fvalNatOnlyList_of_forall {B : Nat} {vs : List FVal} (h : ∀ v ∈ vs, FValNatOnly B v) : FValNatOnlyList B vs := by
  induction vs with | nil => exact trivial | cons v vs ih => exact ⟨h v (.head _), ih fun y hy => h y (.tail _ hy)⟩
private theorem fvalSmallLike_natOnly (B M : Nat) : FValSmallLike B M (FValNatOnly B) :=
  ⟨trivial, fun _ => trivial, fun _ hk => hk, fun _ _ => trivial, fun _ _ ht hv => ⟨ht, hv⟩,
   fun _ h => fvalNatOnlyList_of_forall h, fun _ h => fvalNatOnlyList_of_forall h⟩
private theorem fvalNatOnlyList_map {α : Type} {B : Nat} {f : α → FVal} {xs : List α} (h : ∀ x ∈ xs, FValNatOnly B (f x)) : FValNatOnlyList B (xs.map f) := by
  induction xs with | nil => exact trivial | cons x xs ih => exact ⟨h x (.head _), ih fun y hy => h y (.tail _ hy)⟩
private theorem fvalNatOnly_sessionId {S : Setup} {B : Nat} (hS : SetupFits32 S) (hB : 2 ^ 32 ≤ B) (sid : SessionId S) :
    FValNatOnly B (sessionIdToFVal sid) := fvalSmall_sessionId (fvalSmallLike_natOnly B 0) hS hB sid
private theorem fvalNatOnly_drKey {B : Nat} (dk : DRKey) : FValNatOnly B (drKeyToFVal dk) := ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
private theorem fvalNatOnly_bundle {B : Nat} (hB : 2 ^ 32 ≤ B) (b : PreKeyBundleInput) : FValNatOnly B (preKeyBundleToFVal b) := by
  have hu : ∀ x : UInt32, x.toNat ≤ B := fun x => Nat.le_trans (Nat.le_of_lt x.toFin.isLt) hB
  refine ⟨trivial, ⟨hu _, ⟨trivial, ⟨trivial, ⟨?_, ⟨hu _, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩
  cases b.opkB? with | none => exact ⟨Nat.zero_le B, trivial⟩ | some p => exact ⟨one_le_of_pow32 hB, hu p.1, trivial, trivial⟩
private theorem fvalNatOnly_avl {B : Nat} (hB : 1 ≤ B) {t : AvlTree} (hWf : t.wf) (hH : t.height ≤ B)
    (hAll : t.AllKV (fun _ v => FValNatOnly B v)) : FValNatOnly B t.toFVal := by
  induction t with
  | empty => exact ⟨Nat.zero_le B, trivial⟩
  | node k v h l r ihl ihr =>
      dsimp only [AvlTree.wf] at hWf; have hH' : 1 + max l.height r.height ≤ B := by rw [← hWf.2.2.2.2.1]; exact hH
      exact ⟨hB, trivial, hAll.1, hH, ihl hWf.1 (Nat.le_trans (Nat.le_trans (Nat.le_max_left l.height r.height) (Nat.le_add_left _ 1)) hH') hAll.2.1,
        ihr hWf.2.1 (Nat.le_trans (Nat.le_trans (Nat.le_max_right l.height r.height) (Nat.le_add_left _ 1)) hH') hAll.2.2, trivial⟩
private theorem avl_allKV_natOnly_of_drKey {B : Nat} {t : AvlTree}
    (h : t.AllKV (fun _ v => ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)) :
    t.AllKV (fun _ v => FValNatOnly B v) := by
  induction t with | empty => exact trivial | node _ _ _ _ _ ihl ihr => rcases h.1 with ⟨dk, rfl, _⟩; exact ⟨fvalNatOnly_drKey dk, ihl h.2.1, ihr h.2.2⟩
private theorem fvalNatOnly_optBytes {B : Nat} (hB1 : 1 ≤ B) : ∀ o : Option Bytes, FValNatOnly B (optToFVal FVal.bytes o)
  | none => ⟨Nat.zero_le B, trivial⟩ | some _ => ⟨hB1, trivial⟩

private theorem fvalNatOnly_shcrVMState {S : Setup} {mOn mOff B : Nat} {vs : ShcrVMState S}
    (hS : SetupFits32 S) (hB32 : 2 ^ 32 ≤ B) (hBm : mOn ≤ B)
    (hSt : ShcrVMStructInv S mOn mOff vs) (hH : vs.roTree.height ≤ B) :
    FValNatOnly B (shcrVMStateToFVal vs) := by
  have hB1 := one_le_of_pow32 hB32
  have hu : ∀ x : UInt32, x.toNat ≤ B := fun x => Nat.le_trans (Nat.le_of_lt x.toFin.isLt) hB32
  refine ⟨trivial,
    fvalNatOnlyList_map fun p hp => ⟨lt_pow32_le (hSt.prinKeys.2 p hp) hS.1 hB32, trivial, trivial, trivial, trivial⟩,
    fvalNatOnlyList_map fun p hp => ⟨lt_pow32_le (hSt.spkKeys.2 p hp).1 hS.1 hB32,
      lt_pow32_le (hSt.spkKeys.2 p hp).2 hS.2.1 hB32, trivial, trivial, trivial, trivial, trivial⟩,
    fvalNatOnlyList_map fun p hp => ⟨lt_pow32_le (hSt.opkKeys.2 p hp).1 hS.1 hB32,
      lt_pow32_le (hSt.opkKeys.2 p hp).2.1 hS.2.1 hB32, lt_pow32_le (hSt.opkKeys.2 p hp).2.2 hS.2.2.1 hB32,
      trivial, trivial, trivial, trivial⟩,
    fvalNatOnlyList_map fun s _ => ⟨fvalNatOnly_sessionId hS hB32 s.sid, trivial, trivial,
      fvalNatOnly_optBytes hB1 s.peerOpkPk?, trivial, trivial, trivial, trivial, trivial,
      fvalNatOnly_drKey s.drKeyReal, fvalNatOnly_drKey s.drKeyRand, trivial, trivial, trivial⟩,
    fvalNatOnlyList_map fun r _ => ⟨fvalNatOnly_sessionId hS hB32 r.sid, trivial, trivial,
      fvalNatOnly_optBytes hB1 r.opkPk?, trivial, trivial, trivial, trivial, trivial,
      fvalNatOnly_drKey r.drKeyReal, fvalNatOnly_drKey r.drKeyRand, trivial, trivial, trivial⟩,
    fvalNatOnlyList_map fun t ht => ⟨lt_pow32_le (hSt.usedOpkKeys t ht).1 hS.1 hB32,
      lt_pow32_le (hSt.usedOpkKeys t ht).2.1 hS.2.1 hB32, lt_pow32_le (hSt.usedOpkKeys t ht).2.2 hS.2.2.1 hB32, trivial⟩,
    fvalNatOnlyList_map fun t ht => ⟨lt_pow32_le (hSt.usedNoKeys t ht).1 hS.1 hB32,
      lt_pow32_le (hSt.usedNoKeys t ht).2.1 hS.2.1 hB32, lt_pow32_le (hSt.usedNoKeys t ht).2.2 hS.2.2.2.1 hB32, trivial⟩,
    fvalNatOnlyList_map fun t ht => ⟨lt_pow32_le (hSt.seenKeys t ht) hS.1 hB32, hu _, hu _, trivial, trivial⟩,
    fvalNatOnly_avl hB1 hSt.roWf hH (avl_allKV_natOnly_of_drKey hSt.roAllDRKey),
    fvalNatOnlyList_map fun _ _ => trivial, Nat.le_trans hSt.spkLen hBm, Nat.le_trans hSt.sendLe hBm,
    fvalNatOnlyList_map fun _ _ => trivial, ⟨trivial, trivial, trivial, ?_, trivial, trivial, trivial⟩, trivial⟩
  cases hp : vs.paused? with
  | none => exact ⟨Nat.zero_le B, trivial⟩
  | some p => exact ⟨hB1, fvalNatOnly_sessionId hS hB32 p.1, fvalNatOnly_bundle hB32 p.2.1,
      ⟨lt_pow32_le (hSt.pausedStruct p hp).1 hS.1 hB32, trivial, trivial, trivial, trivial⟩, trivial⟩

private theorem evalOk_restrictAnsAt {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + primSpec) α} {post : α → FEnv → FCost → Prop}
    (hEv : EvalOk primOracleHandlerZero p fuel s env comp post) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) p fuel s env
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) comp) post := by
  rcases hEv with ⟨m, hmComp, hmPost, hmEv⟩
  refine ⟨simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) m, ?_, ?_, ?_⟩
  · rw [← simulateQ_map, hmComp]
  · intro t ht; exact hmPost t (mem_support_of_restrictAnsAt primAnsBudget ht)
  · rw [← simulateQ_restrictAnsAt_evalFStmt, hmEv, simulateQ_map]

private theorem evalOk_transfer_env_cost {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α β : Type}
    {comp1 : OracleComp (unifSpec + W) α} {comp2 : OracleComp (unifSpec + W) β}
    {post1 : α → FEnv → FCost → Prop} {post2 : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s env comp1 post1)
    (h2 : EvalOk oracleSem p fuel s env comp2 post2) :
    EvalOk oracleSem p fuel s env comp1 (fun a e' c => post1 a e' c ∧ ∃ b, post2 b e' c) := by
  rcases h1 with ⟨m1, hm1c, hm1p, hm1e⟩
  rcases h2 with ⟨m2, _, hm2p, hm2e⟩
  refine ⟨m1, hm1c, fun t ht => ⟨hm1p t ht, ?_⟩, hm1e⟩
  have hMem : some (t.2.1, t.2.2) ∈ support ((fun u => some (u.2.1, u.2.2)) <$> m2) := by
    rw [← hm2e, hm1e]
    simp only [map_eq_bind_pure_comp, mem_support_bind_iff, mem_support_pure_iff, Function.comp_def]
    exact ⟨t, ht, rfl⟩
  simp only [map_eq_bind_pure_comp, mem_support_bind_iff, mem_support_pure_iff, Function.comp_def,
    Option.some.injEq, Prod.mk.injEq] at hMem
  rcases hMem with ⟨t2, ht2, he, hc⟩
  exact ⟨t2.1, he ▸ hc ▸ hm2p t2 ht2⟩

private theorem mem_of_map_eq {α β : Type} {f : α → β} {xs ys : List α} (h : xs.map f = ys.map f) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, f x = f y := by
  rcases List.mem_map.mp (h ▸ List.mem_map_of_mem hx) with ⟨y, hy, hfy⟩; exact ⟨y, hy, hfy.symm⟩
private def fvalTupleProj (i : Nat) : FVal → Option FVal | .tuple xs => xs[i]? | _ => none
private theorem fval_proj_elem_eq (i : Nat) {v1 v2 a b : FVal} (h : v1 = v2)
    (ha : fvalTupleProj i v1 = some a) (hb : fvalTupleProj i v2 = some b) : a = b := by cases h; exact Option.some.inj (ha.symm.trans hb)
private theorem fval_proj_bytes_eq (i : Nat) {v1 v2 : FVal} {a b : Bytes} (h : v1 = v2)
    (ha : fvalTupleProj i v1 = some (.bytes a)) (hb : fvalTupleProj i v2 = some (.bytes b)) : a = b := FVal.bytes.inj (fval_proj_elem_eq i h ha hb)
private theorem fval_proj_list_eq (i : Nat) {v1 v2 : FVal} {a b : List FVal} (h : v1 = v2)
    (ha : fvalTupleProj i v1 = some (.list a)) (hb : fvalTupleProj i v2 = some (.list b)) : a = b := FVal.list.inj (fval_proj_elem_eq i h ha hb)
private theorem optToFVal_some_eq {α : Type} {f : α → FVal} {o1 o2 : Option α} {a : α}
    (h : optToFVal f o1 = optToFVal f o2) (ha : o1 = some a) : ∃ b, o2 = some b ∧ f a = f b := by
  rw [ha] at h; cases o2 with | none => exact Nat.noConfusion (FVal.tagged.inj h).1 | some b => exact ⟨b, rfl, (FVal.tagged.inj h).2⟩
private theorem drKey_toFVal_inj {k1 k2 : DRKey} (h : drKeyToFVal k1 = drKeyToFVal k2) : k1 = k2 := by
  cases k1; cases k2; have h0 := fval_proj_bytes_eq 0 h rfl rfl; have hR := fval_proj_elem_eq 1 h rfl rfl
  cases h0; cases fval_proj_bytes_eq 0 hR rfl rfl; cases fval_proj_bytes_eq 1 hR rfl rfl; rfl

private theorem sessResp_bytes_transfer {M : Nat}
    {b1 b2 b4 b5 b6 b7 c1 c2 c4 c5 c6 c7 : Bytes} {o1 o2 : Option Bytes} {k1 k2 l1 l2 : DRKey}
    (h1 : b1 = c1) (h2 : b2 = c2) (ho : optToFVal FVal.bytes o1 = optToFVal FVal.bytes o2)
    (h4 : b4 = c4) (h5 : b5 = c5) (h6 : b6 = c6) (h7 : b7 = c7) (hk1 : k1 = l1) (hk2 : k2 = l2)
    (hb : c1.length ≤ M ∧ c2.length ≤ M ∧ (∀ pk, o2 = some pk → pk.length ≤ M) ∧
      c4.length ≤ M ∧ c5.length ≤ M ∧ c6.length ≤ M ∧ c7.length ≤ M ∧
      l1.rootKey.length ≤ M ∧ l1.chainKey.length ≤ M ∧ l1.pqrKey.length ≤ M ∧
      l2.rootKey.length ≤ M ∧ l2.chainKey.length ≤ M ∧ l2.pqrKey.length ≤ M) :
    b1.length ≤ M ∧ b2.length ≤ M ∧ (∀ pk, o1 = some pk → pk.length ≤ M) ∧
    b4.length ≤ M ∧ b5.length ≤ M ∧ b6.length ≤ M ∧ b7.length ≤ M ∧
    k1.rootKey.length ≤ M ∧ k1.chainKey.length ≤ M ∧ k1.pqrKey.length ≤ M ∧
    k2.rootKey.length ≤ M ∧ k2.chainKey.length ≤ M ∧ k2.pqrKey.length ≤ M := by
  subst h1 h2 h4 h5 h6 h7 hk1 hk2
  refine ⟨hb.1, hb.2.1, fun pk hpk => ?_, hb.2.2.2⟩
  obtain ⟨pk2, hto, hEqPk⟩ := optToFVal_some_eq ho hpk
  exact FVal.bytes.inj hEqPk ▸ hb.2.2.1 pk2 hto

private theorem shcrVMInv_of_struct_eq_fval {S : Setup} {mOn mOff maxB : Nat}
    {vs1 vs2 : ShcrVMState S}
    (hSt : ShcrVMStructInv S mOn mOff vs1) (hInv2 : ShcrVMInv S mOn mOff maxB vs2)
    (hEq : shcrVMStateToFVal vs1 = shcrVMStateToFVal vs2) :
    ShcrVMInv S mOn mOff maxB vs1 := by
  have hRoEq : vs1.roTree = vs2.roTree := avlTree_toFVal_inj (fval_proj_elem_eq 9 hEq rfl rfl)
  have hMeta := fval_proj_elem_eq 14 hEq rfl rfl
  refine ⟨hInv2.maxBGe, hSt.roWf, hSt.roSync, hSt.roSize, hRoEq ▸ hInv2.roAllKV, hSt.oneKey,
    hSt.prinKeys, hSt.spkKeys, hSt.opkKeys, hSt.sessKeys, hSt.respKeys,
    hSt.prinLen, hSt.spkLen, hSt.opkLen, hSt.sessLen, hSt.respLen,
    hSt.usedOpkLen, hSt.usedNoLen, hSt.seenLen, hSt.advLen, hSt.recvLen, hSt.sendLe,
    ?_, ?_, ?_, ?_, ?_, hSt.usedOpkKeys, hSt.usedNoKeys, hSt.seenKeys, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨q, hq, hf⟩ := mem_of_map_eq (fval_proj_list_eq 1 hEq rfl rfl) hp; have hb := hInv2.prinBytes q hq
    exact ⟨fval_proj_bytes_eq 1 hf rfl rfl ▸ hb.1, fval_proj_bytes_eq 2 hf rfl rfl ▸ hb.2⟩
  · intro p hp; obtain ⟨q, hq, hf⟩ := mem_of_map_eq (fval_proj_list_eq 2 hEq rfl rfl) hp; have hb := hInv2.spkBytes q hq
    exact ⟨fval_proj_bytes_eq 2 hf rfl rfl ▸ hb.1, fval_proj_bytes_eq 3 hf rfl rfl ▸ hb.2.1,
      fval_proj_bytes_eq 4 hf rfl rfl ▸ hb.2.2.1, fval_proj_bytes_eq 5 hf rfl rfl ▸ hb.2.2.2⟩
  · intro p hp; obtain ⟨q, hq, hf⟩ := mem_of_map_eq (fval_proj_list_eq 3 hEq rfl rfl) hp; have hb := hInv2.opkBytes q hq
    exact ⟨fval_proj_bytes_eq 3 hf rfl rfl ▸ hb.1, fval_proj_bytes_eq 4 hf rfl rfl ▸ hb.2⟩
  · intro s hs; obtain ⟨t, ht, hf⟩ := mem_of_map_eq (fval_proj_list_eq 4 hEq rfl rfl) hs
    exact sessResp_bytes_transfer (fval_proj_bytes_eq 1 hf rfl rfl) (fval_proj_bytes_eq 2 hf rfl rfl)
      (fval_proj_elem_eq 3 hf rfl rfl) (fval_proj_bytes_eq 4 hf rfl rfl) (fval_proj_bytes_eq 5 hf rfl rfl)
      (fval_proj_bytes_eq 6 hf rfl rfl) (fval_proj_bytes_eq 7 hf rfl rfl)
      (drKey_toFVal_inj (fval_proj_elem_eq 9 hf rfl rfl)) (drKey_toFVal_inj (fval_proj_elem_eq 10 hf rfl rfl))
      (hInv2.sessBytes t ht)
  · intro r hr; obtain ⟨t, ht, hf⟩ := mem_of_map_eq (fval_proj_list_eq 5 hEq rfl rfl) hr
    exact sessResp_bytes_transfer (fval_proj_bytes_eq 1 hf rfl rfl) (fval_proj_bytes_eq 2 hf rfl rfl)
      (fval_proj_elem_eq 3 hf rfl rfl) (fval_proj_bytes_eq 4 hf rfl rfl) (fval_proj_bytes_eq 5 hf rfl rfl)
      (fval_proj_bytes_eq 6 hf rfl rfl) (fval_proj_bytes_eq 7 hf rfl rfl)
      (drKey_toFVal_inj (fval_proj_elem_eq 9 hf rfl rfl)) (drKey_toFVal_inj (fval_proj_elem_eq 10 hf rfl rfl))
      (hInv2.respBytes t ht)
  · intro t ht; obtain ⟨q, hq, hf⟩ := mem_of_map_eq (fval_proj_list_eq 8 hEq rfl rfl) ht
    exact fval_proj_bytes_eq 3 hf rfl rfl ▸ hInv2.seenBytes q hq
  · intro p hp; obtain ⟨q, hq, hf⟩ := mem_of_map_eq (fval_proj_list_eq 10 hEq rfl rfl) hp
    exact FVal.bytes.inj hf ▸ hInv2.advBytes q hq
  · intro r hr; obtain ⟨q, hq, hf⟩ := mem_of_map_eq (fval_proj_list_eq 13 hEq rfl rfl) hr
    exact FVal.bytes.inj hf ▸ hInv2.recvBytes q hq
  · have hm := hInv2.metaBytes
    exact ⟨fval_proj_bytes_eq 0 hMeta rfl rfl ▸ hm.1, fval_proj_bytes_eq 1 hMeta rfl rfl ▸ hm.2.1,
      fval_proj_bytes_eq 2 hMeta rfl rfl ▸ hm.2.2.1, fval_proj_bytes_eq 4 hMeta rfl rfl ▸ hm.2.2.2.1,
      fval_proj_bytes_eq 5 hMeta rfl rfl ▸ hm.2.2.2.2⟩
  · intro p hp
    obtain ⟨p2, hp2, hPau⟩ := optToFVal_some_eq (fval_proj_elem_eq 3 hMeta rfl rfl) hp
    have hB := fval_proj_elem_eq 1 hPau rfl rfl; have hB1 := fval_proj_elem_eq 1 hB rfl rfl
    have hB2 := fval_proj_elem_eq 1 hB1 rfl rfl; have hB3 := fval_proj_elem_eq 1 hB2 rfl rfl
    have hB4 := fval_proj_elem_eq 1 hB3 rfl rfl; have hB5 := fval_proj_elem_eq 1 hB4 rfl rfl
    have hB6 := fval_proj_elem_eq 1 hB5 rfl rfl; have hU := fval_proj_elem_eq 2 hPau rfl rfl
    have hP := hInv2.pausedOk p2 hp2; have hS' := hSt.pausedStruct p hp
    refine ⟨⟨fval_proj_bytes_eq 0 hB rfl rfl ▸ hP.1.1, fval_proj_bytes_eq 0 hB2 rfl rfl ▸ hP.1.2.1,
      fval_proj_bytes_eq 0 hB3 rfl rfl ▸ hP.1.2.2.1, fun q hq => ?_,
      fval_proj_bytes_eq 0 hB6 rfl rfl ▸ hP.1.2.2.2.2.1, fval_proj_bytes_eq 1 hB6 rfl rfl ▸ hP.1.2.2.2.2.2⟩,
      hS'.1, fval_proj_bytes_eq 1 hU rfl rfl ▸ hP.2.2.1, fval_proj_bytes_eq 2 hU rfl rfl ▸ hP.2.2.2.1, hS'.2.1, hS'.2.2⟩
    obtain ⟨q2, hq2, hEqQ⟩ := optToFVal_some_eq (fval_proj_elem_eq 0 hB4 rfl rfl) hq
    exact fval_proj_bytes_eq 1 hEqQ rfl rfl ▸ hP.1.2.2.2.1 q2 hq2

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_cases hb : b = 0
    · subst hb; exact False.elim (ha (Nat.eq_zero_of_le_zero h))
    · by_contra hGt
      have hGe : Nat.log2 b + 1 ≤ Nat.log2 a := Nat.gt_of_not_le hGt
      have hP1 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right two_pos hGe
      have hP2 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
      have hP3 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans hP1 hP2) h) hP3

private theorem avl_height_le_log (t : AvlTree) (hwf : t.wf) {m : Nat} (hsz : t.size ≤ m) :
    t.height ≤ 2 * Nat.log2 (m + 1) + 1 :=
  Nat.le_trans (t.height_bound hwf)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_log2_mono (Nat.add_le_add_right hsz 1))) 1)

private theorem four_mul_add_four_lt_pow2 : ∀ k, 8 ≤ k → 4 * k + 4 < 2 ^ k := by
  intro k
  induction k with
  | zero => intro hk; exact False.elim (Nat.not_le_of_gt (Nat.succ_pos 7) hk)
  | succ k ih =>
      intro hk
      by_cases h8 : 8 ≤ k
      · have hstep : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by rw [Nat.mul_succ, Nat.add_right_comm]
        rw [hstep, Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left 4 _) _) (Nat.add_lt_add (ih h8) (ih h8))
      · have hk7 : k = 7 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge h8)) (Nat.le_of_succ_le_succ hk)
        subst hk7; exact Nat.le_of_sub_eq_zero rfl

private theorem hMax_le_b0 (b : QueryBudget) (n : Nat) :
    2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 1 ≤
      max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n)) := by
  have h1 : min b.q_ro b.q_total + min b.q_on b.q_total + 2 ≤ 2 * b.q_total + 2 := by
    rw [Nat.two_mul]; exact Nat.add_le_add_right (Nat.add_le_add (Nat.min_le_right _ _) (Nat.min_le_right _ _)) 2
  have hNe0 : min b.q_ro b.q_total + min b.q_on b.q_total + 2 ≠ 0 := Nat.succ_ne_zero _
  by_cases hq : b.q_total < 2 ^ 32
  · have hpow : 2 * 2 ^ 32 + 2 < 2 ^ 34 := by
      rw [show 2 ^ 34 = 2 * 2 ^ 32 + 2 * 2 ^ 32 by rw [show 34 = 32 + 2 from rfl, Nat.pow_add, show 2 ^ 2 = 2 + 2 from rfl, Nat.mul_add, Nat.mul_comm]]
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_sub_eq_zero rfl : 2 < 2 * 2 ^ 5) (Nat.mul_le_mul_left 2 pow2_le_pow32)) _
    have hLogLt := (Nat.log2_lt hNe0).mpr (Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt hq)) 2) hpow))
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hLogLt)) 1)
      (Nat.le_trans (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 67 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right two_pos (Nat.le_of_sub_eq_zero rfl : 7 ≤ 32))) (Nat.le_max_left _ _))
  · have hk8 : 8 ≤ b.q_total / 2 := (Nat.le_div_iff_mul_le two_pos).mpr
      (Nat.le_trans (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 8 * 2 ≤ 2 ^ 5) pow2_le_pow32) (Nat.le_of_not_lt hq))
    have hDivMod : 2 * b.q_total + 2 ≤ 4 * (b.q_total / 2) + 4 := by
      have hmod : b.q_total % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt b.q_total two_pos)
      rw [show 2 * b.q_total + 2 = 4 * (b.q_total / 2) + (2 * (b.q_total % 2) + 2) by
        rw [show 4 * (b.q_total / 2) = 2 * (2 * (b.q_total / 2)) from Nat.mul_assoc 2 2 _,
          ← Nat.add_assoc, ← Nat.mul_add, Nat.div_add_mod]]
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmod) 2) _
    have hLogLt := (Nat.log2_lt hNe0).mpr (Nat.lt_of_le_of_lt (Nat.le_trans h1 hDivMod) (four_mul_add_four_lt_pow2 _ hk8))
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt hLogLt)) (Nat.mul_div_le b.q_total 2)) 1)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

private theorem prog_callsLt_of_wf {w : Nat} (p : FProg) (hwf : FProg.wf w p) :
    ∀ (i : Nat) (hi : i < Array.size p), stmtCallsLt (Array.size p) (p[i]'hi).body = true := by
  intro i hi
  have hfi := hwf.2 i hi
  have hMap := stmtCallsLt_of_wf hfi.2.2.2
  rw [Array.size_map] at hMap
  exact hMap

private theorem evalOk_append_prefix {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} {w fuel : Nat}
    (hw : 64 ≤ w) (hQ : Fits w (b.q_total + 1)) {i : Nat} (hi : i < 73)
    {fn : FFunc} (hGet : (shcrFProg tb? sIdx S b)[i]? = some fn)
    {env : FEnv} {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hEv : EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel fn.body env comp post) :
    EvalOk oracleSem (shcrWitnessProg tb? sIdx S b) fuel fn.body env comp post := by
  have hwf := shcrFProg_wf (w := w) hw tb? sIdx S b hQ
  have hsz : Array.size (shcrFProg tb? sIdx S b) = 73 := shcrFProg_array_size tb? sIdx S b
  rw [shcrWitnessProg]
  generalize shcrFProg tb? sIdx S b = p at hwf hsz hGet hEv ⊢
  have hi' : i < Array.size p := hsz ▸ hi
  have hPre := prog_callsLt_of_wf p hwf
  have hEqFn : (p[i]'hi') = fn := Option.some.inj ((Array.getElem?_eq_getElem hi').symm.trans hGet)
  rcases hEv with ⟨m, hm1, hm2, hm3⟩
  refine ⟨m, hm1, hm2, ?_⟩
  rw [evalFStmt_append_prefix oracleSem hPre fuel fn.body env (hEqFn ▸ hPre i hi')]
  exact hm3

/-! ## 2. Guarded Pure Transducer, Six `FunCallOk` Proofs, & `shcrDriver2Spec` -/

abbrev ShcrWSt (S : Setup) : Type := ShcrPureState S × Nat × Nat

@[expose] def shcrWInit (S : Setup) (tb? : Option Nat) (x1 : Bytes × Bytes) :
    OracleComp (unifSpec + primSpec) (ShcrWSt S) :=
  (fun st => (st, 0, 0)) <$> shcrInitSpec (W := primSpec) S tb? x1

@[expose] def shcrWHandle1 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    (s : ShcrWSt S) (gq : KeyIndQuery S) :
    OracleComp (unifSpec + primSpec) ((KeyIndResponse × ShcrWSt S) ⊕ (Bytes × ShcrWSt S)) :=
  let (st, mOn, mOff) := s
  if isRoQuery gq then
    if mOff < min b.q_ro b.q_total then
      (fun out => match out with
        | .inl (r, st') => .inl (guardResp r, (st', mOn, mOff + 1))
        | .inr (pk, st') => .inr (pk, (st', mOn, mOff))) <$>
      shcrHandle1Spec primQueryOp tb? sIdx b st gq
    else pure (.inl (.noneResp, (st, mOn, mOff)))
  else
    if mOn < min b.q_on b.q_total then
      (fun out => match out with
        | .inl (r, st') => .inl (guardResp r, (st', mOn + 1, mOff))
        | .inr (pk, st') => .inr (pk, (st', mOn, mOff))) <$>
      shcrHandle1Spec primQueryOp tb? sIdx b st gq
    else pure (.inl (.noneResp, (st, mOn, mOff)))

@[expose] def shcrWOnHalt1 {S : Setup} (s : ShcrWSt S) (aOut : Bool) :
    OracleComp (unifSpec + primSpec) (Bytes × ShcrWSt S) :=
  (fun p => (p.1, (p.2, s.2.1, s.2.2))) <$> shcrOnHalt1Spec (W := primSpec) s.1 aOut

@[expose] def shcrWResume {S : Setup} (_gq : KeyIndQuery S) (s : ShcrWSt S) (x2 : Bytes × Bytes) :
    OracleComp (unifSpec + primSpec) (KeyIndResponse × ShcrWSt S) :=
  (fun p => (guardResp p.1, (p.2, s.2.1 + 1, s.2.2))) <$> shcrResumePausedSpec primQueryOp s.1 x2

@[expose] def shcrWEarlyFinish {S : Setup} (b : QueryBudget) (s : ShcrWSt S) (x2 : Bytes × Bytes) :
    OracleComp (unifSpec + primSpec) Bytes :=
  shcrEarlyFinishSpec primQueryOp b s.1 x2

@[expose] def shcrWHandle2 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    (s : ShcrWSt S) (gq : KeyIndQuery S) :
    OracleComp (unifSpec + primSpec) (KeyIndResponse × ShcrWSt S) :=
  let (st, mOn, mOff) := s
  if isRoQuery gq then
    if mOff < min b.q_ro b.q_total then
      (fun p => (guardResp p.1, (p.2, mOn, mOff + 1))) <$> shcrHandle2Spec primQueryOp tb? sIdx b st gq
    else pure (.noneResp, (st, mOn, mOff))
  else
    if mOn < min b.q_on b.q_total then
      (fun p => (guardResp p.1, (p.2, mOn + 1, mOff))) <$> shcrHandle2Spec primQueryOp tb? sIdx b st gq
    else pure (.noneResp, (st, mOn, mOff))

@[expose] def shcrWFinish {S : Setup} (b : QueryBudget) (s : ShcrWSt S) (aOut : Bool) :
    OracleComp (unifSpec + primSpec) Bytes :=
  shcrFinishSpec primQueryOp b s.1 aOut

abbrev shcrHMax (b : QueryBudget) : Nat :=
  2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 1

abbrev shcrBInit (b : QueryBudget) (n : Nat) : Nat :=
  max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n))

abbrev shcrCallDepth (b : QueryBudget) : Nat :=
  min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 20

@[expose] def shcrWInitCost : FCost := { steps := 70, bulk := 0, q := 0, heap := 90 }
@[expose] def shcrWOnHalt1Cost : FCost := { steps := 40, bulk := 0, q := 0, heap := 40 }

@[expose] def shcrWRoCost (b : QueryBudget) (nIO : Nat) : FCost :=
  let h := shcrHMax b
  { steps := 200 * (h + 1) + 400
    bulk := 4 * (h + 1) * nIO + 20
    q := 0
    heap := 140 * (h + 1) + 350 }

@[expose] def shcrWOnCost (b : QueryBudget) (n nIO : Nat) : FCost :=
  let mOn := min b.q_on b.q_total
  let h := shcrHMax b
  { steps := (18 * mOn + 11) * (64 + shcrStepPerQ n) + 200 * (h + 1) + 310 * mOn + 1500
    bulk := (18 * mOn + 11) * (64 + shcrBulkPerQ n) + (4 * (h + 1) + 15 * mOn + 30) * nIO + 550
    q := 18 * mOn + 11
    heap := (18 * mOn + 11) * (64 + shcrHeapPerQ n) + 140 * (h + 1) + 330 * mOn + 30 * nIO + 1700 }

@[expose] def shcrWHandleCost {S : Setup} (b : QueryBudget) (n nIO : Nat) (gq : KeyIndQuery S) : FCost :=
  if isRoQuery gq then shcrWRoCost b nIO else shcrWOnCost b n nIO

@[expose] def shcrWResumeCost (b : QueryBudget) (n nIO : Nat) : FCost :=
  let mOn := min b.q_on b.q_total
  let h := shcrHMax b
  { steps := (10 * mOn + 5) * (64 + shcrStepPerQ n) + 200 * (h + 1) + 120 * mOn + 900
    bulk := (10 * mOn + 5) * (64 + shcrBulkPerQ n) + (4 * (h + 1) + 8 * mOn + 25) * nIO + 160
    q := 10 * mOn + 5
    heap := (10 * mOn + 5) * (64 + shcrHeapPerQ n) + 140 * (h + 1) + 120 * mOn + 25 * nIO + 900 }

@[expose] def shcrWFinishCost (b : QueryBudget) (n nIO : Nat) : FCost :=
  let mOn := min b.q_on b.q_total + 1
  { steps := mOn * (89 + shcrStepPerQ n) + 80
    bulk := mOn * (64 + 2 * nIO + shcrBulkPerQ n) + nIO
    q := mOn
    heap := mOn * (89 + shcrHeapPerQ n) + 80 }

private def shcrCoreInv (S : Setup) (b : QueryBudget) (n : Nat) (st : ShcrPureState S)
    (mOnInv mOnVal mOff : Nat) (stVal : FVal) : Prop :=
  ∃ t : AvlTree,
    let vs := st.toVM t
    stVal = .tuple [shcrVMStateToFVal vs, .tuple [.nat mOnVal, .nat mOff]] ∧
    ShcrVMInv S mOnInv mOff (n + 2 ^ 18) vs ∧ RespUsedInv vs ∧
    FValVmState (shcrBInit b n) (shcrMaxB n) (shcrHMax b) (shcrVMStateToFVal vs)

def shcrStInv1 (S : Setup) (b : QueryBudget) (n : Nat) (s : ShcrWSt S) (stVal : FVal) : Prop :=
  s.2.1 ≤ min b.q_on b.q_total ∧ s.2.2 ≤ min b.q_ro b.q_total ∧
  s.1.paused? = none ∧ shcrCoreInv S b n s.1 s.2.1 s.2.1 s.2.2 stVal

def shcrStInvPausedQ (S : Setup) (b : QueryBudget) (n : Nat) (s : ShcrWSt S)
    (_gq : KeyIndQuery S) (stVal : FVal) : Prop :=
  s.2.1 < min b.q_on b.q_total ∧ s.2.2 ≤ min b.q_ro b.q_total ∧
  (∃ p, s.1.paused? = some p) ∧ PausedFresh (s.1.toVM .empty) ∧
  shcrCoreInv S b n s.1 (s.2.1 + 1) s.2.1 s.2.2 stVal

def shcrStInvPausedH (S : Setup) (b : QueryBudget) (n : Nat) (s : ShcrWSt S) (stVal : FVal) : Prop :=
  s.2.1 ≤ min b.q_on b.q_total ∧ s.2.2 ≤ min b.q_ro b.q_total ∧
  s.1.paused? = none ∧ shcrCoreInv S b n s.1 s.2.1 s.2.1 s.2.2 stVal

def shcrStInv2 (S : Setup) (b : QueryBudget) (n : Nat) (s : ShcrWSt S) (stVal : FVal) : Prop :=
  s.2.1 ≤ min b.q_on b.q_total ∧ s.2.2 ≤ min b.q_ro b.q_total ∧
  s.1.paused? = none ∧ shcrCoreInv S b n s.1 (s.2.1 + 1) s.2.1 s.2.2 stVal

private theorem shcrHMax_add_9_le_callDepth (b : QueryBudget) : shcrHMax b + 9 ≤ shcrCallDepth b := by
  rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_of_sub_eq_zero rfl : 10 ≤ 20)
private theorem shcrHMax_add_8_le_callDepth (b : QueryBudget) : shcrHMax b + 8 ≤ shcrCallDepth b :=
  Nat.le_trans (Nat.le_succ _) (shcrHMax_add_9_le_callDepth b)
private theorem ramWireMin_div9_le_shcrMaxB (n : Nat) : ramWireMin / 9 ≤ shcrMaxB n :=
  Nat.le_trans (Nat.le_of_sub_eq_zero rfl : ramWireMin / 9 ≤ 16384) (Nat.le_max_left _ _)
private theorem ramWireMin_div9_le_nIO (n : Nat) : ramWireMin / 9 ≤ n + 2 ^ 18 :=
  Nat.le_trans (Nat.le_of_sub_eq_zero rfl : ramWireMin / 9 ≤ 2 ^ 18) (Nat.le_add_left _ _)
private theorem ramWireMin_div9_plus_le_nIO (n : Nat) : ramWireMin / 9 + 2 ^ 16 + 32 ≤ n + 2 ^ 18 :=
  Nat.le_trans (Nat.le_of_sub_eq_zero rfl : ramWireMin / 9 + 2 ^ 16 + 32 ≤ 2 ^ 18) (Nat.le_add_left _ _)
private theorem bitCodec_bytes_le_shcrChMaxBits {n : Nat} {bs : Bytes} (h : bs.length ≤ shcrMaxB n) :
    (BitCodec.encode bs).length ≤ shcrChMaxBits n := by
  rw [bitCodec_encode_bytes_length]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 h) 1

private theorem fvalVmState_reset_of_struct {S : Setup} {b : QueryBudget} {n mOn mOff B' H' : Nat}
    {vs : ShcrVMState S} (hS : SetupFits32 S)
    (hmOn : mOn ≤ min b.q_on b.q_total + 1) (hmOff : mOff ≤ min b.q_ro b.q_total)
    (hSt : ShcrVMStructInv S mOn mOff vs)
    (hVm : FValVmState B' (shcrMaxB n) H' (shcrVMStateToFVal vs)) :
    FValVmState (shcrBInit b n) (shcrMaxB n) (shcrHMax b) (shcrVMStateToFVal vs) := by
  have hSzLe : mOff + mOn ≤ min b.q_ro b.q_total + min b.q_on b.q_total + 1 := by
    rw [Nat.add_assoc]; exact Nat.add_le_add hmOff hmOn
  have hHmax : vs.roTree.height ≤ shcrHMax b :=
    avl_height_le_log vs.roTree hSt.roWf (Nat.le_trans hSt.roSize hSzLe)
  have hHB0 : vs.roTree.height ≤ shcrBInit b n := Nat.le_trans hHmax (hMax_le_b0 b n)
  have hB32 : 2 ^ 32 ≤ shcrBInit b n := Nat.le_max_left _ _
  have hBm : mOn ≤ shcrBInit b n :=
    Nat.le_trans (Nat.le_trans hmOn (Nat.add_le_add_right (Nat.min_le_right b.q_on b.q_total) 1))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  refine fvalVmState_of_natOnly hVm (fvalNatOnly_shcrVMState hS hB32 hBm hSt hHB0) ?_
  intro xs hxs t ht
  simp only [shcrVMStateToFVal, FVal.tuple.injEq] at hxs
  subst hxs
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht
  have hTeq : vs.roTree = t := avlTree_toFVal_inj ht
  subst hTeq
  exact ⟨hHmax, hHB0, avl_allKV_natOnly_of_drKey hSt.roAllDRKey⟩

private theorem shcrCoreInv_pairVmSmall {S : Setup} {b : QueryBudget} {n mOnInv mOnVal mOff : Nat}
    {st : ShcrPureState S} {stVal : FVal}
    (hmOn : mOnVal ≤ min b.q_on b.q_total) (hmOff : mOff ≤ min b.q_ro b.q_total)
    (hCore : shcrCoreInv S b n st mOnInv mOnVal mOff stVal) :
    FValPairVmSmall (shcrBInit b n) (shcrMaxB n) (shcrHMax b) stVal := by
  rcases hCore with ⟨t, rfl, _, _, hVm⟩
  have h1 : mOnVal ≤ shcrBInit b n :=
    Nat.le_trans (Nat.le_trans hmOn (Nat.le_trans (Nat.min_le_right b.q_on b.q_total) (Nat.le_succ _)))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have h2 : mOff ≤ shcrBInit b n :=
    Nat.le_trans (Nat.le_trans hmOff (Nat.le_trans (Nat.min_le_right b.q_ro b.q_total) (Nat.le_succ _)))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  exact ⟨_, _, rfl, hVm, h1, h2, trivial⟩

private theorem evalOk_guardResp_call {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    {fuel : Nat} (hFuel : 1 ≤ fuel) (dst src : FVar) (env : FEnv) (r : KeyIndResponse)
    (hSrc : env src = keyIndRespToFVal r) :
    EvalOk oracleSem (shcrWitnessProg tb? sIdx S b) fuel (.call dst idGuardResp [src]) env
      (pure (guardResp r))
      (fun _ e' c => e' = Function.update env dst (keyIndRespToFVal (guardResp r)) ∧
        c.steps ≤ 145 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 100) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, (Nat.sub_add_cancel hFuel).symm⟩
  obtain ⟨eg, cg, heg0, hcs, hcb, hcq, hch, hEval⟩ :=
    eval_guardRespFn oracleSem (shcrWitnessProg tb? sIdx S b) f r
  refine EvalOk.call (dst := dst) (fnId := idGuardResp) (args := [src])
    (shcrWitnessProg_get_73 tb? sIdx S b) rfl ?_
  rw [show ([src] : List FVar).map env = [keyIndRespToFVal r] by simp only [List.map_cons, List.map_nil, hSrc]]
  refine ⟨pure (guardResp r, eg, cg), by simp only [map_pure], fun t ht => ?_, by simpa using hEval⟩
  simp only [mem_support_pure_iff] at ht; subst ht; dsimp only
  rcases cg with ⟨cs, cb, cq, ch⟩
  dsimp only at hcs hcb hcq hch
  refine ⟨by rw [heg0], ?_, ?_, ?_, ?_⟩
  · change 1 + 2 + cs ≤ 145; exact Nat.le_trans (Nat.add_le_add_left hcs 3) (Nat.le_of_sub_eq_zero rfl)
  · change 0 + cb = 0; rw [Nat.zero_add]; exact hcb
  · change 0 + cq = 0; rw [Nat.zero_add]; exact hcq
  · change 0 + ch ≤ 100; rw [Nat.zero_add]; exact hch

theorem eq_roQuery_of_isRoQuery {S : Setup} {gq : KeyIndQuery S} (hRo : isRoQuery gq = true) :
    ∃ s, gq = .roQuery s := by
  cases gq <;> first | exact ⟨_, rfl⟩ | exact Bool.noConfusion hRo

private theorem isRoQuery_handle1_inl {S : Setup} {tb? : Option Nat} {sIdx : Nat} {b : QueryBudget}
    {st : ShcrPureState S} {gq : KeyIndQuery S} (hRo : isRoQuery gq = true)
    {out : (KeyIndResponse × ShcrPureState S) ⊕ (Bytes × ShcrPureState S)} :
    out ∈ support (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
      (shcrHandle1Spec primQueryOp tb? sIdx b st gq)) →
    ∃ r st', out = .inl (r, st') := by
  rcases eq_roQuery_of_isRoQuery hRo with ⟨s, rfl⟩; intro hMem
  have hM := mem_support_of_restrictAnsAt primAnsBudget hMem
  simp only [shcrHandle1Spec, dispatchSpec, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def, mem_support_bind_iff, mem_support_pure_iff] at hM
  rcases hM with ⟨⟨dk, rc⟩, _, rfl⟩
  exact ⟨.drKeyResp dk, _, rfl⟩

private theorem evalOk_add_support {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop} {P : α → Prop}
    (hEv : EvalOk oracleSem p fuel s env comp post) (hSup : ∀ a ∈ support comp, P a) :
    EvalOk oracleSem p fuel s env comp (fun a e' c => P a ∧ post a e' c) := by
  rcases hEv with ⟨m, hm1, hm2, hm3⟩
  refine ⟨m, hm1, fun t ht => ⟨?_, hm2 t ht⟩, hm3⟩
  apply hSup t.1
  rw [← hm1]
  simp only [map_eq_bind_pure_comp, mem_support_bind_iff, mem_support_pure_iff, Function.comp_def]
  exact ⟨t, ht, rfl⟩

private theorem evalOk_call_wrap {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {dst fnId : Nat} {args : List FVar} {fn : FFunc}
    (hGet : p[fnId]? = some fn) (hAr : args.length = fn.arity) {env envArg : FEnv}
    (hEnv : mkCalleeEnv (args.map env) = envArg) {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hBody : EvalOk oracleSem p fuel fn.body envArg comp post) :
    EvalOk oracleSem p (fuel + 1) (.call dst fnId args) env comp
      (fun a e' c => ∃ e0 c0, e' = Function.update env dst (e0 0) ∧
        c = { steps := args.length + 2 } + c0 ∧ post a e0 c0) :=
  EvalOk.call hGet hAr ((hEnv ▸ hBody).conseq rfl fun _ e0 c0 hp => ⟨e0, c0, rfl, rfl, hp⟩)

private theorem evalOk_peel_exists {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel n : Nat} {s sRest : FStmt} {env : FEnv} {cPre : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    {P : FEnv → Prop}
    (hPre : ∃ e1, evalPurePrefix n s env {} = some (sRest, e1, cPre) ∧ P e1)
    (hCont : ∀ e1, P e1 → EvalOk oh p fuel sRest e1 comp (fun a e' c => post a e' (cPre + c))) :
    EvalOk oh p fuel s env comp post := by
  rcases hPre with ⟨e1, h1, hP⟩
  exact EvalOk.peel_prefix h1 (hCont e1 hP)

private theorem toPure_toVM {S : Setup} (st : ShcrPureState S) (t : AvlTree) :
    toPure (st.toVM t) = st := by
  cases st; rfl

private theorem evalOk_seq_conseq {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv} {α β : Type}
    {c1 : OracleComp (unifSpec + W) α} {c2 : α → OracleComp (unifSpec + W) β}
    {comp : OracleComp (unifSpec + W) β}
    {p1 : α → FEnv → FCost → Prop} {post : β → FEnv → FCost → Prop}
    (hEq : (c1 >>= c2) = comp)
    (h1 : EvalOk oh p fuel s1 env c1 p1)
    (h2 : ∀ a e1 c1', p1 a e1 c1' → EvalOk oh p fuel s2 e1 (c2 a) (fun b e2 c2' => post b e2 (c1' + c2'))) :
    EvalOk oh p fuel (.seq s1 s2) env comp post := by
  refine (EvalOk.seq h1 h2).conseq hEq fun _ _ _ h => ?_
  rcases h with ⟨_, _, _, _, _, hok, hc⟩
  exact hc ▸ hok

private theorem shcrVMStructInv_ite_false {S : Setup} {c : Bool} {a1 a2 b1 b2 : Nat} {vs : ShcrVMState S}
    (hc : c = false) (h : ShcrVMStructInv S (if c then a1 else a2) (if c then b1 else b2) vs) :
    ShcrVMStructInv S a2 b2 vs := by
  cases hc; exact h

private theorem shcrVMStructInv_ite_true {S : Setup} {c : Bool} {a1 a2 b1 b2 : Nat} {vs : ShcrVMState S}
    (hc : c = true) (h : ShcrVMStructInv S (if c then a1 else a2) (if c then b1 else b2) vs) :
    ShcrVMStructInv S a1 b1 vs := by
  cases hc; exact h

private theorem shcrVMInv_ite_false {S : Setup} {c : Bool} {a1 a2 b1 b2 maxB : Nat} {vs : ShcrVMState S}
    (hc : c = false) (h : ShcrVMInv S (if c then a1 else a2) (if c then b1 else b2) maxB vs) :
    ShcrVMInv S a2 b2 maxB vs := by
  cases hc; exact h

private theorem shcrVMInv_ite_true {S : Setup} {c : Bool} {a1 a2 b1 b2 maxB : Nat} {vs : ShcrVMState S}
    (hc : c = true) (h : ShcrVMInv S (if c then a1 else a2) (if c then b1 else b2) maxB vs) :
    ShcrVMInv S a1 b1 maxB vs := by
  cases hc; exact h

private theorem fval_tuple2_fst_eq {a1 b1 a2 b2 : FVal}
    (h : FVal.tuple [a1, b1] = FVal.tuple [a2, b2]) : a1 = a2 :=
  (List.cons.inj (FVal.tuple.inj h)).1

private theorem fval_tagged_tuple2_fst_eq {t : Nat} {a1 b1 a2 b2 : FVal}
    (h : FVal.tagged t (.tuple [a1, b1]) = FVal.tagged t (.tuple [a2, b2])) : a1 = a2 :=
  fval_tuple2_fst_eq (FVal.tagged.inj h).2

private theorem fval_tagged_eq_inl_sum {S : Setup} {v1 r1 : FVal} {val : FVal}
    {out2 : (KeyIndResponse × ShcrPureState S) ⊕ (Bytes × ShcrPureState S)} {t2 : AvlTree}
    (h1 : val = .tagged 0 (.tuple [v1, r1]))
    (h2 : val = match out2, t2 with
      | .inl (resp, st'), t' => .tagged 0 (.tuple [shcrVMStateToFVal (st'.toVM t'), keyIndRespToFVal resp])
      | .inr (pk, st'), t' => .tagged 1 (.tuple [shcrVMStateToFVal (st'.toVM t'), .bytes pk])) :
    v1 = shcrVMStateToFVal (match out2 with | .inl (_, st') => st'.toVM t2 | .inr (_, st') => st'.toVM t2) := by
  have h := h1.symm.trans h2
  cases out2 with
  | inl p => exact fval_tagged_tuple2_fst_eq h
  | inr p => exact Nat.noConfusion (FVal.tagged.inj h).1

private theorem fval_tagged_eq_inr_sum {S : Setup} {v1 r1 : FVal} {val : FVal}
    {out2 : (KeyIndResponse × ShcrPureState S) ⊕ (Bytes × ShcrPureState S)} {t2 : AvlTree}
    (h1 : val = .tagged 1 (.tuple [v1, r1]))
    (h2 : val = match out2, t2 with
      | .inl (resp, st'), t' => .tagged 0 (.tuple [shcrVMStateToFVal (st'.toVM t'), keyIndRespToFVal resp])
      | .inr (pk, st'), t' => .tagged 1 (.tuple [shcrVMStateToFVal (st'.toVM t'), .bytes pk])) :
    v1 = shcrVMStateToFVal (match out2 with | .inl (_, st') => st'.toVM t2 | .inr (_, st') => st'.toVM t2) := by
  have h := h1.symm.trans h2
  cases out2 with
  | inl p => exact Nat.noConfusion (FVal.tagged.inj h).1
  | inr p => exact fval_tagged_tuple2_fst_eq h

private theorem fvalRet_tuple2_vm {B maxB H : Nat} {v1 v2 val : FVal}
    (hEq : val = .tuple [v1, v2]) (hTP : FValPairVmSmall B maxB H val) :
    FValVmState B maxB H v1 ∧ FValSmall B maxB v2 := by
  rcases hTP with ⟨a, b, h2, hVm, hSm⟩
  have hL := FVal.tuple.inj (hEq.symm.trans h2)
  exact ⟨(List.cons.inj hL).1 ▸ hVm, (List.cons.inj (List.cons.inj hL).2).1 ▸ hSm⟩

private theorem fvalRet_tagged_tuple2_vm {B maxB H tag : Nat} {v1 v2 val : FVal}
    (hEq : val = .tagged tag (.tuple [v1, v2]))
    (hTP : ShcrWitnessOracle.FValTaggedPairVm B maxB H val) :
    FValVmState B maxB H v1 ∧ FValSmall B maxB v2 := by
  rcases hTP with ⟨_, _, _, h1, a, b, h2, hVm, hSm⟩
  exact fvalRet_tuple2_vm rfl ⟨a, b, (FVal.tagged.inj (hEq.symm.trans h1)).2.trans h2, hVm, hSm⟩

private theorem fvalRet_tagged0_tuple2_vm {B maxB H : Nat} {v1 v2 val : FVal}
    (hEq : val = .tagged 0 (.tuple [v1, v2]))
    (hTP : ShcrWitnessOracle.FValResumeRet B maxB H val) :
    FValVmState B maxB H v1 ∧ FValSmall B maxB v2 := by
  rcases hTP with ⟨t, p, _, h1, h0, _⟩
  have hti := FVal.tagged.inj (hEq.symm.trans h1)
  exact fvalRet_tuple2_vm hti.2.symm (h0 hti.1.symm)

private theorem fvalRet_tagged1_bytes_len {B maxB H : Nat} {y : Bytes} {val : FVal}
    (hEq : val = .tagged 1 (.bytes y))
    (hTP : ShcrWitnessOracle.FValResumeRet B maxB H val) :
    y.length ≤ maxB := by
  rcases hTP with ⟨t, p, _, h1, _, hnz⟩
  have hti := FVal.tagged.inj (hEq.symm.trans h1)
  exact show FValSmall B maxB (.bytes y) from hti.2.symm ▸ hnz (hti.1 ▸ Nat.succ_ne_zero 0)

private theorem shcrWHandleCost_on_steps {b : QueryBudget} {n nIO : Nat} {S : Setup} {gq : KeyIndQuery S}
    (hRo : isRoQuery gq = false) :
    (shcrWHandleCost b n nIO gq).steps =
      (18 * min b.q_on b.q_total + 11) * (64 + shcrStepPerQ n) + 200 * (shcrHMax b + 1) +
        310 * min b.q_on b.q_total + 1500 := by
  simp only [shcrWHandleCost, hRo, Bool.false_eq_true, ↓reduceIte, shcrWOnCost]

private theorem keyIndQueryToFVal_tag {S : Setup} (gq : KeyIndQuery S) :
    ∃ t p, keyIndQueryToFVal gq = .tagged t p ∧ decide (t = 9) = isRoQuery gq := by
  cases gq <;> exact ⟨_, _, rfl, rfl⟩

private theorem shcrWHandleCost_ro_steps {b : QueryBudget} {n nIO : Nat} {S : Setup} {gq : KeyIndQuery S}
    (hRo : isRoQuery gq = true) :
    (shcrWHandleCost b n nIO gq).steps = 200 * (shcrHMax b + 1) + 400 := by
  simp only [shcrWHandleCost, hRo, ↓reduceIte, shcrWRoCost]

private theorem evalOk_of_pureBlock_0 {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type} {a : α} {v0 : FVal} {c : FCost}
    {post : α → FEnv → FCost → Prop}
    (hpb : ∃ e', evalPureBlock s env = some (e', c) ∧ e' 0 = v0)
    (hp : ∀ e', e' 0 = v0 → post a e' c) :
    EvalOk oh p fuel s env (pure a) post := by
  rcases hpb with ⟨e', he', hv0⟩
  exact EvalOk.of_evalPureBlock he' (hp e' hv0)

private theorem list_map_env2 {e : FEnv} {a b : FVar} {va vb : FVal}
    (ha : e a = va) (hb : e b = vb) : ([a, b] : List FVar).map e = [va, vb] := by
  simp only [List.map_cons, List.map_nil, ha, hb]

private theorem evalPureBlock_seq {a b : FStmt} {e e1 e2 : FEnv} {c1 c2 c : FCost}
    (ha : evalPureBlock a e = some (e1, c1)) (hb : evalPureBlock b e1 = some (e2, c2))
    (hc : c1 + c2 = c) : evalPureBlock (.seq a b) e = some (e2, c) := by
  subst hc; unfold evalPureBlock; rw [ha]; dsimp only; rw [hb]

private theorem evalPurePrefix_step {n : Nat} {a b rest : FStmt} {e e1 e2 : FEnv} {acc c1 c2 : FCost}
    (ha : evalPureBlock a e = some (e1, c1))
    (hb : evalPurePrefix n b e1 (acc + c1) = some (rest, e2, c2)) :
    evalPurePrefix (n + 1) (.seq a b) e acc = some (rest, e2, c2) := by
  unfold evalPurePrefix; rw [ha]; exact hb

private theorem pb_wInit_post {e : FEnv} {v1 : FVal} (h1 : e 1 = v1) :
    ∃ e', evalPureBlock (.seq (.constNat 2 0) (.seq (.constNat 3 0)
        (.seq (.mkTuple 4 [2, 3]) (.seq (.mkTuple 0 [1, 4]) .skip)))) e =
      some (e', { steps := 8, heap := 12 }) ∧ e' 0 = .tuple [v1, .tuple [.nat 0, .nat 0]] :=
  ⟨_, rfl, by change FVal.tuple [e 1, .tuple [.nat 0, .nat 0]] = _; rw [h1]⟩

private theorem pb_wOnHalt1_pre {e : FEnv} {vSt vCnt : FVal} {rest : FStmt}
    (h0 : e 0 = .tuple [vSt, vCnt]) :
    ∃ e', evalPurePrefix 2 (.seq (.getField 1 0 0) (.seq (.getField 2 0 1) rest)) e {} =
      some (rest, e', { steps := 2 }) ∧ e' 1 = vSt ∧ e' 2 = vCnt :=
  ⟨_, evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [h0]; rfl)
    (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; change (match e 0 with | .tuple vs => Option.map _ vs[1]? | _ => none) = _; rw [h0]; rfl) rfl),
   rfl, rfl⟩

private theorem pb_wOnHalt1_post {e : FEnv} {vSt vCh vCnt : FVal}
    (h3 : e 3 = .tuple [vSt, vCh]) (h2 : e 2 = vCnt) :
    ∃ e', evalPureBlock (.seq (.getField 4 3 0) (.seq (.getField 5 3 1)
        (.seq (.mkTuple 4 [4, 2]) (.seq (.mkTuple 0 [4, 5]) .skip)))) e =
      some (e', { steps := 8, heap := 8 }) ∧ e' 0 = .tuple [.tuple [vSt, vCnt], vCh] :=
  ⟨_, evalPureBlock_seq (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [h3]; rfl)
    (evalPureBlock_seq (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; change (match e 3 with | .tuple vs => Option.map _ vs[1]? | _ => none) = _; rw [h3]; rfl) rfl rfl) rfl,
   by change FVal.tuple [.tuple [vSt, e 2], vCh] = _; rw [h2]⟩

private theorem pb_wResume_pre {e : FEnv} {vSt vX2 : FVal} {mOn mOff : Nat} {rest : FStmt}
    (h0 : e 0 = .tuple [vSt, .tuple [.nat mOn, .nat mOff]]) (h1 : e 1 = vX2) :
    ∃ e', evalPurePrefix 4 (.seq (.getField 2 0 0) (.seq (.getField 3 0 1)
        (.seq (.getField 4 3 0) (.seq (.getField 5 3 1) rest)))) e {} =
      some (rest, e', { steps := 4 }) ∧
      e' 2 = vSt ∧ e' 1 = vX2 ∧ e' 4 = .nat mOn ∧ e' 5 = .nat mOff :=
  ⟨_, evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [h0]; rfl)
    (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; change (match e 0 with | .tuple vs => Option.map _ vs[1]? | _ => none) = _; rw [h0]; rfl)
      (evalPurePrefix_step rfl (evalPurePrefix_step rfl rfl))),
   rfl, by exact h1, rfl, rfl⟩

private theorem pb_tag0 {e : FEnv} {src t0 t1 dst t : Nat} {p : FVal} {rest : FStmt}
    (h01 : t0 ≠ t1) (hSrc : e src = .tagged t p) :
    ∃ e', evalPurePrefix 3 (.seq (.getTag t0 src) (.seq (.constNat t1 0) (.seq (.natOp dst .eq t0 t1) rest))) e {} =
      some (rest, e', { steps := 3, heap := 6 }) ∧
      e' dst = .bool (decide (t = 0)) ∧ ∀ k, k ≠ t0 → k ≠ t1 → k ≠ dst → e' k = e k :=
  ⟨_, evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [hSrc])
    (evalPurePrefix_step rfl
      (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval]; rw [Function.update_of_ne h01, Function.update_self, Function.update_self]) rfl)),
   Function.update_self _ _ _,
   fun _ ht0 ht1 hdst => by rw [Function.update_of_ne hdst, Function.update_of_ne ht1, Function.update_of_ne ht0]⟩

private theorem pb_wResume_halted_post {e : FEnv} {v6 : FVal} (h6 : e 6 = v6) :
    ∃ e', evalPureBlock (.mov 0 6) e = some (e', { steps := 1 }) ∧ e' 0 = v6 :=
  ⟨_, rfl, h6⟩

private theorem pb_unpack_tagged {e : FEnv} {src t : Nat} {vSt vR : FVal} {rest : FStmt}
    (hS2 : src ≠ 2) (hSrc : e src = .tagged t (.tuple [vSt, vR])) :
    ∃ e', evalPurePrefix 3 (.seq (.getPay src src) (.seq (.getField 2 src 0) (.seq (.getField 10 src 1) rest))) e {} =
      some (rest, e', { steps := 3 }) ∧
      e' 2 = vSt ∧ e' 10 = vR ∧ ∀ k, k ≠ src → k ≠ 2 → k ≠ 10 → e' k = e k :=
  ⟨_, evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [hSrc])
    (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [Function.update_self]; rfl)
      (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [Function.update_of_ne hS2, Function.update_self]; rfl) rfl)),
   rfl, rfl, fun _ hs h2 h10 => by rw [Function.update_of_ne h10, Function.update_of_ne h2, Function.update_of_ne hs]⟩

private theorem pb_repack_inc {e : FEnv} {cReg : FVar} {vSt vR : FVal} {mOn mOff : Nat}
    {sTail : FStmt} {cTail : FCost} {vOut : FVal} (isRo : Bool)
    (hc2 : (2 : Nat) ≠ cReg) (hc4 : (4 : Nat) ≠ cReg) (hc5 : (5 : Nat) ≠ cReg) (hc10 : (10 : Nat) ≠ cReg)
    (h2 : e 2 = vSt) (h4 : e 4 = .nat mOn) (h5 : e 5 = .nat mOff) (h10 : e 10 = vR)
    (hTail : ∀ e1 : FEnv,
      e1 2 = .tuple [vSt, .tuple [.nat (cond isRo mOn (mOn + 1)), .nat (cond isRo (mOff + 1) mOff)]] →
      e1 10 = vR → ∃ e2, evalPureBlock sTail e1 = some (e2, cTail) ∧ e2 0 = vOut) :
    ∃ e2, evalPureBlock (.seq (.constNat cReg 1) (.seq (.natOp (cond isRo 5 4) .add (cond isRo 5 4) cReg)
        (.seq (.mkTuple 3 [4, 5]) (.seq (.mkTuple 2 [2, 3]) sTail)))) e =
      some (e2, { steps := 8, heap := 12 } + cTail) ∧ e2 0 = vOut := by
  have hCost : { steps := 1, heap := 2 } + ({ steps := 1, heap := 2 } + ({ steps := 3, heap := 4 } + ({ steps := 3, heap := 4 } + cTail))) =
      { steps := 8, heap := 12 } + cTail := by
    cases cTail; change FCost.mk (1 + (1 + (3 + (3 + _)))) (0 + (0 + (0 + (0 + _)))) (0 + (0 + (0 + (0 + _)))) (2 + (2 + (4 + (4 + _)))) = _
    simp only [← Nat.add_assoc]; rfl
  cases isRo
  · let e0 := Function.update (Function.update e cReg (.nat 1)) 4 (.nat (mOn + 1))
    let e1 := Function.update (Function.update e0 3 (.tuple [.nat (mOn + 1), e0 5])) 2 (.tuple [e0 2, .tuple [.nat (mOn + 1), e0 5]])
    obtain ⟨e2, hEv, he20⟩ := hTail e1
      (by change FVal.tuple [Function.update e cReg (.nat 1) 2, .tuple [.nat (mOn + 1), Function.update e cReg (.nat 1) 5]] = _
          rw [Function.update_of_ne hc2, h2, Function.update_of_ne hc5, h5]; rfl)
      (by change Function.update e cReg (.nat 1) 10 = vR; rw [Function.update_of_ne hc10, h10])
    exact ⟨e2, evalPureBlock_seq rfl (evalPureBlock_seq
      (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, MainSecurity.RAMBinOp.eval, cond]; rw [Function.update_of_ne hc4, h4, Function.update_self])
      (evalPureBlock_seq rfl (evalPureBlock_seq rfl hEv rfl) rfl) rfl) hCost, he20⟩
  · let e0 := Function.update (Function.update e cReg (.nat 1)) 5 (.nat (mOff + 1))
    let e1 := Function.update (Function.update e0 3 (.tuple [e0 4, .nat (mOff + 1)])) 2 (.tuple [e0 2, .tuple [e0 4, .nat (mOff + 1)]])
    obtain ⟨e2, hEv, he20⟩ := hTail e1
      (by change FVal.tuple [Function.update e cReg (.nat 1) 2, .tuple [Function.update e cReg (.nat 1) 4, .nat (mOff + 1)]] = _
          rw [Function.update_of_ne hc2, h2, Function.update_of_ne hc4, h4]; rfl)
      (by change Function.update e cReg (.nat 1) 10 = vR; rw [Function.update_of_ne hc10, h10])
    exact ⟨e2, evalPureBlock_seq rfl (evalPureBlock_seq
      (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, MainSecurity.RAMBinOp.eval, cond]; rw [Function.update_of_ne hc5, h5, Function.update_self])
      (evalPureBlock_seq rfl (evalPureBlock_seq rfl hEv rfl) rfl) rfl) hCost, he20⟩

private theorem pb_repack_tagged_on {e : FEnv} {cReg tmpReg : FVar} {vSt vR : FVal} {mOn mOff : Nat}
    (hc2 : (2 : Nat) ≠ cReg) (hc4 : (4 : Nat) ≠ cReg) (hc5 : (5 : Nat) ≠ cReg) (hc10 : (10 : Nat) ≠ cReg)
    (h2 : e 2 = vSt) (h4 : e 4 = .nat mOn) (h5 : e 5 = .nat mOff) (h10 : e 10 = vR) :
    ∃ e', evalPureBlock (.seq (.constNat cReg 1) (.seq (.natOp 4 .add 4 cReg)
        (.seq (.mkTuple 3 [4, 5]) (.seq (.mkTuple 2 [2, 3]) (.seq (.mkTuple tmpReg [2, 10]) (.mkTag 0 0 tmpReg)))))) e =
      some (e', { steps := 12, heap := 19 }) ∧
      e' 0 = .tagged 0 (.tuple [.tuple [vSt, .tuple [.nat (mOn + 1), .nat mOff]], vR]) :=
  pb_repack_inc (cTail := { steps := 4, heap := 7 }) false hc2 hc4 hc5 hc10 h2 h4 h5 h10 fun e1 h2' h10' =>
    ⟨_, rfl, by change FVal.tagged 0 (Function.update e1 tmpReg (.tuple [e1 2, e1 10]) tmpReg) = _; rw [Function.update_self, h2', h10']; rfl⟩

private def PbHdrPost (vSt pq : FVal) (mOn mOff tq : Nat) (e' : FEnv) : Prop :=
  ((e' 0 = .tuple [vSt, .tuple [.nat mOn, .nat mOff]] ∧ e' 1 = .tagged tq pq) ∧
   (e' 2 = vSt ∧ e' 3 = .tuple [.nat mOn, .nat mOff])) ∧
  ((e' 4 = .nat mOn ∧ e' 5 = .nat mOff) ∧ e' 8 = .bool (decide (tq = 9)))

private theorem pb_wHandle_hdr {e : FEnv} {vSt pq : FVal} {mOn mOff tq : Nat} {rest : FStmt}
    (h0 : e 0 = .tuple [vSt, .tuple [.nat mOn, .nat mOff]]) (h1 : e 1 = .tagged tq pq) :
    ∃ e', evalPurePrefix 7 (.seq (.getField 2 0 0) (.seq (.getField 3 0 1)
        (.seq (.getField 4 3 0) (.seq (.getField 5 3 1) (.seq (.getTag 6 1)
          (.seq (.constNat 7 9) (.seq (.natOp 8 .eq 6 7) rest))))))) e {} =
      some (rest, e', { steps := 7, heap := 6 }) ∧ PbHdrPost vSt pq mOn mOff tq e' :=
  ⟨_, evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [h0]; rfl)
    (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; change (match e 0 with | .tuple vs => Option.map _ vs[1]? | _ => none) = _; rw [h0]; rfl)
      (evalPurePrefix_step rfl (evalPurePrefix_step rfl
        (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; change (match e 1 with | .tagged t _ => _ | _ => none) = _; rw [h1])
          (evalPurePrefix_step rfl (evalPurePrefix_step rfl rfl)))))),
   ⟨⟨⟨by exact h0, by exact h1⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩⟩

private theorem pb_wHandle_cap {e : FEnv} {r : FVar} {m cap : Nat} {rest : FStmt} (hr7 : r ≠ 7) (hr : e r = .nat m) :
    ∃ e', evalPurePrefix 2 (.seq (.constNat 7 cap) (.seq (.natOp 8 .lt r 7) rest)) e {} =
      some (rest, e', { steps := 2, heap := 4 }) ∧
      e' 8 = .bool (decide (m < cap)) ∧ ∀ k, k ≠ 7 → k ≠ 8 → e' k = e k :=
  ⟨_, evalPurePrefix_step rfl
    (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval]; rw [Function.update_self, Function.update_of_ne hr7, hr]) rfl),
   rfl, fun _ h7 h8 => by rw [Function.update_of_ne h8, Function.update_of_ne h7]⟩

private theorem pb_wHandle1_repack_ro {e : FEnv} {vSt vR : FVal} {mOn mOff : Nat}
    (h2 : e 2 = vSt) (h4 : e 4 = .nat mOn) (h5 : e 5 = .nat mOff) (h10 : e 10 = vR) :
    ∃ e', evalPureBlock (.seq (.constNat 7 1) (.seq (.natOp 5 .add 5 7)
        (.seq (.mkTuple 3 [4, 5]) (.seq (.mkTuple 2 [2, 3]) (.seq (.mkTuple 9 [2, 10]) (.mkTag 0 0 9)))))) e =
      some (e', { steps := 12, heap := 19 }) ∧
      e' 0 = .tagged 0 (.tuple [.tuple [vSt, .tuple [.nat mOn, .nat (mOff + 1)]], vR]) :=
  pb_repack_inc (cTail := { steps := 4, heap := 7 }) true (by decide) (by decide) (by decide) (by decide) h2 h4 h5 h10 fun e1 h2' h10' =>
    ⟨_, rfl, by change FVal.tagged 0 (.tuple [e1 2, e1 10]) = _; rw [h2', h10']; rfl⟩

private theorem pb_wHandle1_inr_post {e : FEnv} {t : Nat} {vSt vPk v3 : FVal}
    (h9 : e 9 = .tagged t (.tuple [vSt, vPk])) (h3 : e 3 = v3) :
    ∃ e', evalPureBlock (.seq (.getPay 9 9) (.seq (.getField 2 9 0) (.seq (.getField 10 9 1)
        (.seq (.mkTuple 2 [2, 3]) (.seq (.mkTuple 9 [2, 10]) (.mkTag 0 1 9)))))) e =
      some (e', { steps := 10, heap := 11 }) ∧ e' 0 = .tagged 1 (.tuple [.tuple [vSt, v3], vPk]) :=
  ⟨_, evalPureBlock_seq (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [h9]) rfl rfl,
   by change FVal.tagged 1 (.tuple [.tuple [vSt, e 3], vPk]) = _; rw [h3]⟩

private theorem pb_wHandle1_short_post {e : FEnv} {v0 : FVal} (h0 : e 0 = v0) :
    ∃ e', evalPureBlock (.seq (.constUnit 8) (.seq (.mkTag 8 0 8) (.seq (.mkTuple 9 [0, 8]) (.mkTag 0 0 9)))) e =
      some (e', { steps := 6, heap := 11 }) ∧ e' 0 = .tagged 0 (.tuple [v0, .tagged 0 .unit]) :=
  ⟨_, rfl, by change FVal.tagged 0 (.tuple [e 0, .tagged 0 .unit]) = _; rw [h0]⟩

private theorem pb_wHandle2_unpack {e : FEnv} {vSt vR : FVal} {rest : FStmt} (h9 : e 9 = .tuple [vSt, vR]) :
    ∃ e', evalPurePrefix 2 (.seq (.getField 2 9 0) (.seq (.getField 10 9 1) rest)) e {} =
      some (rest, e', { steps := 2 }) ∧ e' 2 = vSt ∧ e' 10 = vR ∧ ∀ k, k ≠ 2 → k ≠ 10 → e' k = e k :=
  ⟨_, evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; rw [h9]; rfl)
    (evalPurePrefix_step (by dsimp only [evalPureBlock, FunVM.Syntax.evalPureAtom]; change (match e 9 with | .tuple vs => Option.map _ vs[1]? | _ => none) = _; rw [h9]; rfl) rfl),
   rfl, rfl, fun _ h2 h10 => by rw [Function.update_of_ne h10, Function.update_of_ne h2]⟩

private theorem pb_wHandle2_repack_on {e : FEnv} {vSt vR : FVal} {mOn mOff : Nat}
    (h2 : e 2 = vSt) (h4 : e 4 = .nat mOn) (h5 : e 5 = .nat mOff) (h10 : e 10 = vR) :
    ∃ e', evalPureBlock (.seq (.constNat 7 1) (.seq (.natOp 4 .add 4 7)
        (.seq (.mkTuple 3 [4, 5]) (.seq (.mkTuple 2 [2, 3]) (.mkTuple 0 [2, 10]))))) e =
      some (e', { steps := 11, heap := 16 }) ∧ e' 0 = .tuple [.tuple [vSt, .tuple [.nat (mOn + 1), .nat mOff]], vR] :=
  pb_repack_inc (cTail := { steps := 3, heap := 4 }) false (by decide) (by decide) (by decide) (by decide) h2 h4 h5 h10 fun e1 h2' h10' =>
    ⟨_, rfl, by change FVal.tuple [e1 2, e1 10] = _; rw [h2', h10']; rfl⟩

private theorem pb_wHandle2_repack_ro {e : FEnv} {vSt vR : FVal} {mOn mOff : Nat}
    (h2 : e 2 = vSt) (h4 : e 4 = .nat mOn) (h5 : e 5 = .nat mOff) (h10 : e 10 = vR) :
    ∃ e', evalPureBlock (.seq (.constNat 7 1) (.seq (.natOp 5 .add 5 7)
        (.seq (.mkTuple 3 [4, 5]) (.seq (.mkTuple 2 [2, 3]) (.mkTuple 0 [2, 10]))))) e =
      some (e', { steps := 11, heap := 16 }) ∧ e' 0 = .tuple [.tuple [vSt, .tuple [.nat mOn, .nat (mOff + 1)]], vR] :=
  pb_repack_inc (cTail := { steps := 3, heap := 4 }) true (by decide) (by decide) (by decide) (by decide) h2 h4 h5 h10 fun e1 h2' h10' =>
    ⟨_, rfl, by change FVal.tuple [e1 2, e1 10] = _; rw [h2', h10']; rfl⟩

private theorem pb_wHandle2_short_post {e : FEnv} {v0 : FVal} (h0 : e 0 = v0) :
    ∃ e', evalPureBlock (.seq (.constUnit 8) (.seq (.mkTag 8 0 8) (.mkTuple 0 [0, 8]))) e =
      some (e', { steps := 5, heap := 8 }) ∧ e' 0 = .tuple [v0, .tagged 0 .unit] :=
  ⟨_, rfl, by change FVal.tuple [e 0, .tagged 0 .unit] = _; rw [h0]⟩

/-! ### 2.1 Pure-`Nat` Cost Arithmetic Helpers for `w*_funCallOk` -/

private theorem costLe_addQCost_zero {n s h : Nat} {c : FCost} (hs : s ≤ c.steps) (hh : h ≤ c.heap) :
    costLe (addQCost n { steps := s, bulk := 0, q := 0, heap := h }) c := by
  refine ⟨?_, ?_, Nat.zero_le _, ?_⟩
  · change s + 0 * shcrStepPerQ n ≤ c.steps; rw [Nat.zero_mul, Nat.add_zero]; exact hs
  · change 0 + 0 * shcrBulkPerQ n ≤ c.bulk; rw [Nat.zero_mul, Nat.add_zero]; exact Nat.zero_le _
  · change h + 0 * shcrHeapPerQ n ≤ c.heap; rw [Nat.zero_mul, Nat.add_zero]; exact hh

private theorem add_regroup3 (a b c d : Nat) : a + b + c + d = a + d + b + c := by
  rw [Nat.add_right_comm (a + b) c d, Nat.add_right_comm a b d]

private theorem add_regroup4 (a b c d e : Nat) : a + b + c + d + e = a + e + b + c + d := by
  rw [Nat.add_right_comm (a + b + c) d e, add_regroup3 a b c e]

private theorem add_regroup5 (a b c d e f : Nat) : a + b + c + d + e + f = a + f + b + c + d + e := by
  rw [Nat.add_right_comm (a + b + c + d) e f, add_regroup4 a b c d f]

private theorem wFinish_cost_ok {m M nIO spq bpq hpq c0s c0b c0q c0h : Nat}
    (hm : m ≤ M) (hq : c0q ≤ m) (hs : c0s ≤ m * (64 + 25) + 50)
    (hb : c0b ≤ m * (64 + 2 * nIO) + nIO) (hh : c0h ≤ m * (64 + 25) + 50) :
    1 + (4 + c0s) + c0q * spq ≤ M * (89 + spq) + 80 ∧
    c0b + c0q * bpq ≤ M * (64 + 2 * nIO + bpq) + nIO ∧ c0q ≤ M ∧
    c0h + c0q * hpq ≤ M * (89 + hpq) + 80 := by
  have hqM : c0q ≤ M := Nat.le_trans hq hm
  refine ⟨?_, ?_, hqM, ?_⟩
  · rw [← Nat.add_assoc 1 4 c0s, Nat.add_comm 5 c0s, Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hs 5) (Nat.mul_le_mul_right spq hqM))
      (by rw [Nat.add_assoc (m * 89) 50 5, Nat.add_right_comm (m * 89) (50 + 5) (M * spq)]
          exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right 89 hm) _) (Nat.le_of_sub_eq_zero rfl))
  · rw [Nat.mul_add M (64 + 2 * nIO) bpq]
    exact Nat.le_trans (Nat.add_le_add hb (Nat.mul_le_mul_right bpq hqM))
      (by rw [Nat.add_right_comm (m * (64 + 2 * nIO)) nIO (M * bpq)]
          exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _) nIO)
  · rw [Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add hh (Nat.mul_le_mul_right hpq hqM))
      (by rw [Nat.add_right_comm (m * 89) 50 (M * hpq)]
          exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right 89 hm) _) (Nat.le_of_sub_eq_zero rfl))

private theorem wResumeHalted_slim_ok {m M h spq : Nat} (hm : m ≤ M) :
    m * (64 + 25) + 60 ≤ (10 * M + 5) * (64 + spq) + 200 * (h + 1) + 120 * M + 900 :=
  Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right 89 hm)
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (Nat.le_of_sub_eq_zero rfl)))
    (Nat.le_of_sub_eq_zero rfl : 60 ≤ 900)) (Nat.add_le_add_right (Nat.le_add_left _ _) 900)

private theorem wResumeHalted_cost_ok {m M h nIO spq bpq hpq c0s c0b c0q c0h exS : Nat}
    (hm : m ≤ M) (hq : c0q ≤ m) (hs : c0s ≤ m * (64 + 25) + 60)
    (hb : c0b ≤ m * (64 + 2 * nIO) + nIO) (hh : c0h ≤ m * (64 + 25) + 60) (hexS : 60 + exS ≤ 900) :
    c0s + exS + c0q * spq ≤ (10 * M + 5) * (64 + spq) + 200 * (h + 1) + 120 * M + 900 ∧
    c0b + c0q * bpq ≤ (10 * M + 5) * (64 + bpq) + (4 * (h + 1) + 8 * M + 25) * nIO + 160 ∧
    c0q ≤ 10 * M + 5 ∧
    c0h + 6 + c0q * hpq ≤ (10 * M + 5) * (64 + hpq) + 140 * (h + 1) + 120 * M + 25 * nIO + 900 := by
  have hM10 : M ≤ 10 * M + 5 := Nat.le_trans (Nat.le_mul_of_pos_left M (Nat.succ_pos 9)) (Nat.le_add_right _ 5)
  have hqM : c0q ≤ 10 * M + 5 := Nat.le_trans (Nat.le_trans hq hm) hM10
  have hm89 : m * 89 ≤ 120 * M := Nat.le_trans (Nat.mul_le_mul_right 89 hm)
    (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (Nat.le_of_sub_eq_zero rfl))
  refine ⟨?_, ?_, hqM, ?_⟩
  · rw [Nat.add_assoc ((10 * M + 5) * (64 + spq) + 200 * (h + 1)) (120 * M) 900, Nat.add_comm (c0s + exS)]
    exact Nat.add_le_add
      (Nat.le_trans (Nat.mul_le_mul_right spq hqM) (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left spq 64)) (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.add_le_add_right hs exS) (by rw [Nat.add_assoc]; exact Nat.add_le_add hm89 hexS))
  · have hSplit : m * (64 + 2 * nIO) + nIO = m * 64 + (2 * m + 1) * nIO := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm, ← Nat.mul_assoc]
    have hcb : c0b + c0q * bpq ≤ (m * 64 + c0q * bpq) + (2 * m + 1) * nIO := by
      have h' := Nat.add_le_add_right hb (c0q * bpq); rw [hSplit, Nat.add_right_comm] at h'; exact h'
    exact Nat.le_trans hcb (Nat.le_trans (Nat.add_le_add
      (by rw [Nat.mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right 64 (Nat.le_trans hm hM10)) (Nat.mul_le_mul_right bpq hqM))
      (Nat.mul_le_mul_right nIO (Nat.le_trans (Nat.add_le_add
          (Nat.le_trans (Nat.mul_le_mul_left 2 hm) (Nat.mul_le_mul_right M (Nat.le_of_sub_eq_zero rfl)))
          (Nat.le_of_sub_eq_zero rfl : 1 ≤ 25)) (Nat.add_le_add_right (Nat.le_add_left _ _) 25))))
      (Nat.le_add_right _ 160))
  · rw [Nat.add_assoc ((10 * M + 5) * (64 + hpq) + 140 * (h + 1)) (120 * M) (25 * nIO),
        Nat.add_assoc ((10 * M + 5) * (64 + hpq) + 140 * (h + 1)) _ 900, Nat.add_comm (c0h + 6)]
    exact Nat.add_le_add
      (Nat.le_trans (Nat.mul_le_mul_right hpq hqM) (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left hpq 64)) (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.add_le_add_right hh 6)
        (by rw [Nat.add_assoc]
            exact Nat.le_trans (Nat.add_le_add hm89 (Nat.le_of_sub_eq_zero rfl : 60 + 6 ≤ 900))
              (Nat.add_le_add_right (Nat.le_add_right _ _) 900)))

private theorem wLinear_slim_ok {a b0 cS limS m M h H spq kS : Nat}
    (hm : m ≤ M) (hH : h ≤ H) (hk : kS ≤ limS) :
    (a * m + b0) * 64 + 200 * (h + 1) + cS * m + kS ≤
      (a * M + b0) * (64 + spq) + 200 * (H + 1) + cS * M + limS :=
  nat_add_le_add4
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b0) (Nat.le_add_right 64 spq))
    (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hH 1)) (Nat.mul_le_mul_left cS hm) hk

private theorem wLinear_cost_core
    {a b0 cS cB cH dB dH eB limS limH m M h H nIO spq bpq hpq c0s c0b c0q c0h kS kH exS exH : Nat}
    (hm : m ≤ M) (hH : h ≤ H) (hq : c0q ≤ a * m + b0)
    (hs : c0s ≤ (a * m + b0) * 64 + 200 * (h + 1) + cS * m + kS)
    (hb : c0b ≤ (a * m + b0) * 64 + (4 * (h + 1) + cB * m + dB) * nIO + eB)
    (hh : c0h ≤ (a * m + b0) * 64 + 140 * (h + 1) + cH * m + dH * nIO + kH)
    (hkS : kS + exS ≤ limS) (hkH : kH + exH ≤ limH) :
    c0s + exS + c0q * spq ≤ (a * M + b0) * (64 + spq) + 200 * (H + 1) + cS * M + limS ∧
    c0b + c0q * bpq ≤ (a * M + b0) * (64 + bpq) + (4 * (H + 1) + cB * M + dB) * nIO + eB ∧
    c0q ≤ a * M + b0 ∧
    c0h + exH + c0q * hpq ≤ (a * M + b0) * (64 + hpq) + 140 * (H + 1) + cH * M + dH * nIO + limH := by
  have haM : a * m + b0 ≤ a * M + b0 := Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b0
  have hqM : c0q ≤ a * M + b0 := Nat.le_trans hq haM
  refine ⟨?_, ?_, hqM, ?_⟩
  · refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hs exS) (Nat.mul_le_mul_right spq hqM)) ?_
    rw [Nat.add_assoc ((a * m + b0) * 64 + 200 * (h + 1) + cS * m) kS exS,
      add_regroup4 ((a * m + b0) * 64) _ _ (kS + exS) ((a * M + b0) * spq), Nat.mul_add (a * M + b0) 64 spq]
    exact nat_add_le_add4 (Nat.add_le_add_right (Nat.mul_le_mul_right 64 haM) _)
      (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hH 1)) (Nat.mul_le_mul_left cS hm) hkS
  · refine Nat.le_trans (Nat.add_le_add hb (Nat.mul_le_mul_right bpq hqM)) ?_
    rw [add_regroup3 ((a * m + b0) * 64) _ eB ((a * M + b0) * bpq), Nat.mul_add (a * M + b0) 64 bpq]
    exact nat_add_le_add3 (Nat.add_le_add_right (Nat.mul_le_mul_right 64 haM) _)
      (Nat.mul_le_mul_right nIO (nat_add_le_add3 (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hH 1))
        (Nat.mul_le_mul_left cB hm) (Nat.le_refl dB))) (Nat.le_refl eB)
  · refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hh exH) (Nat.mul_le_mul_right hpq hqM)) ?_
    rw [Nat.add_assoc ((a * m + b0) * 64 + 140 * (h + 1) + cH * m + dH * nIO) kH exH,
      add_regroup5 ((a * m + b0) * 64) _ _ _ (kH + exH) ((a * M + b0) * hpq), Nat.mul_add (a * M + b0) 64 hpq]
    exact Nat.add_le_add (nat_add_le_add4 (Nat.add_le_add_right (Nat.mul_le_mul_right 64 haM) _)
      (Nat.mul_le_mul_left 140 (Nat.add_le_add_right hH 1)) (Nat.mul_le_mul_left cH hm) (Nat.le_refl _)) hkH

private theorem wHandle_ro_cost_core {h H nIO c0s c0b c0h kS kH exS exH : Nat}
    (hH : h ≤ H) (hs : c0s ≤ 200 * (h + 1) + kS) (hb : c0b ≤ 4 * (h + 1) * nIO + 20)
    (hh : c0h ≤ 140 * (h + 1) + kH) (hkS : kS + exS ≤ 400) (hkH : kH + exH ≤ 350) :
    c0s + exS ≤ 200 * (H + 1) + 400 ∧ c0b ≤ 4 * (H + 1) * nIO + 20 ∧ c0h + exH ≤ 140 * (H + 1) + 350 :=
  ⟨Nat.le_trans (Nat.add_le_add_right hs exS)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hH 1)) hkS),
   Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul_right nIO (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hH 1))) 20),
   Nat.le_trans (Nat.add_le_add_right hh exH)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_left 140 (Nat.add_le_add_right hH 1)) hkH)⟩

private theorem fcost_add3_eq (a b c d : FCost) : a + (b + (c + d)) = (a + b + c) + d := by
  cases a; cases b; cases c; cases d
  change FCost.mk (_ + (_ + (_ + _))) (_ + (_ + (_ + _))) (_ + (_ + (_ + _))) (_ + (_ + (_ + _))) =
    FCost.mk (_ + _ + _ + _) (_ + _ + _ + _) (_ + _ + _ + _) (_ + _ + _ + _)
  simp only [Nat.add_assoc]

private theorem fcost_wHandle_prefix (e : FCost) :
    { steps := 7, heap := 6 } + ({ steps := 1 } + ({ steps := 2, heap := 4 } + ({ steps := 1 } + e))) =
      { steps := 11, heap := 10 } + e := by
  cases e
  change FCost.mk (7 + (1 + (2 + (1 + _)))) (0 + (0 + (0 + (0 + _)))) (0 + (0 + (0 + (0 + _))))
      (6 + (0 + (4 + (0 + _)))) =
    FCost.mk (11 + _) (0 + _) (0 + _) (10 + _)
  simp only [← Nat.add_assoc]

private theorem add_nest_c1 (a b c d : Nat) : a + (b + c + d) = c + (a + b + d) := by
  rw [Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d), Nat.add_comm a c,
    Nat.add_assoc c a (b + d), ← Nat.add_assoc a b d]

private theorem add_nest_c2 (a b c0 c2 d : Nat) : a + (b + c0 + (c2 + d)) = c0 + (c2 + (a + b + d)) := by
  rw [add_nest_c1 a b c0 (c2 + d), Nat.add_comm c2 d, ← Nat.add_assoc (a + b) d c2, Nat.add_comm (a + b + d) c2]

private theorem add_nest_s_c2 (a b c0 d c2 e : Nat) : a + (b + c0 + (d + (c2 + e))) = c0 + (c2 + (a + b + d + e)) := by
  rw [Nat.add_comm d (c2 + e), Nat.add_assoc c2 e d, add_nest_c2 a b c0 c2 (e + d),
    Nat.add_comm e d, ← Nat.add_assoc (a + b) d e]

private theorem fcost_wrap2_extract {s0 h0 sA hA sB hB : Nat} {c0 c2 : FCost}
    (hb2 : c2.bulk = 0) (hq2 : c2.q = 0) :
    let cTot : FCost := { steps := s0, heap := h0 } + (({ steps := 4 } + c0) + ({ steps := sA, heap := hA } + (c2 + { steps := sB, heap := hB })))
    cTot.steps = c0.steps + (c2.steps + (s0 + 4 + sA + sB)) ∧
    cTot.bulk = c0.bulk ∧ cTot.q = c0.q ∧
    cTot.heap = c0.heap + (c2.heap + (h0 + hA + hB)) := by
  cases c0; cases c2; dsimp only at hb2 hq2; subst hb2; subst hq2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s0 + (4 + _ + (sA + (_ + sB))) = _; exact add_nest_s_c2 s0 4 _ sA _ sB
  · change 0 + (0 + _ + (0 + (0 + 0))) = _; simp only [Nat.zero_add, Nat.add_zero]
  · change 0 + (0 + _ + (0 + (0 + 0))) = _; simp only [Nat.zero_add, Nat.add_zero]
  · change h0 + (0 + _ + (hA + (_ + hB))) = _; rw [add_nest_s_c2 h0 0 _ hA _ hB, Nat.add_zero]

private theorem wHandle_on_wrap2_cost_ok {S : Setup} {b : QueryBudget} {n m h kS kH sA hA sB hB : Nat}
    {gq : KeyIndQuery S} {c0 c2 : FCost} (hRo : isRoQuery gq = false)
    (hm : m ≤ min b.q_on b.q_total) (hH : h ≤ shcrHMax b) (hq : c0.q ≤ 18 * m + 11)
    (hs : c0.steps ≤ (18 * m + 11) * 64 + 200 * (h + 1) + 310 * m + kS)
    (hb : c0.bulk ≤ (18 * m + 11) * 64 + (4 * (h + 1) + 15 * m + 30) * (n + 2 ^ 18) + 550)
    (hh : c0.heap ≤ (18 * m + 11) * 64 + 140 * (h + 1) + 330 * m + 30 * (n + 2 ^ 18) + kH)
    (hc2s : c2.steps ≤ 145) (hc2b : c2.bulk = 0) (hc2q : c2.q = 0) (hc2h : c2.heap ≤ 100)
    (hkS : kS + (145 + (11 + 4 + sA + sB)) ≤ 1500) (hkH : kH + (100 + (10 + hA + hB)) ≤ 1700) :
    costLe (addQCost n ({ steps := 11, heap := 10 } +
      (({ steps := 4 } + c0) + ({ steps := sA, heap := hA } + (c2 + { steps := sB, heap := hB })))))
      (shcrWHandleCost b n (n + 2 ^ 18) gq) := by
  have hE := fcost_wrap2_extract (s0 := 11) (h0 := 10) (sA := sA) (hA := hA) (sB := sB) (hB := hB) (c0 := c0) hc2b hc2q
  simp only [costLe, addQCost, shcrWHandleCost, hRo, Bool.false_eq_true, ↓reduceIte, shcrWOnCost,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2]
  exact wLinear_cost_core hm hH hq hs hb hh
    (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hc2s _) kS) hkS)
    (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hc2h _) kH) hkH)

private theorem wHandle_on_wrap1_cost_ok {S : Setup} {b : QueryBudget} {n m h : Nat}
    {gq : KeyIndQuery S} {c0 : FCost} (hRo : isRoQuery gq = false)
    (hm : m ≤ min b.q_on b.q_total) (hH : h ≤ shcrHMax b) (hq : c0.q ≤ 18 * m + 11)
    (hs : c0.steps ≤ (18 * m + 11) * 64 + 200 * (h + 1) + 310 * m + 1260)
    (hb : c0.bulk ≤ (18 * m + 11) * 64 + (4 * (h + 1) + 15 * m + 30) * (n + 2 ^ 18) + 550)
    (hh : c0.heap ≤ (18 * m + 11) * 64 + 140 * (h + 1) + 330 * m + 30 * (n + 2 ^ 18) + 1510) :
    costLe (addQCost n ({ steps := 11, heap := 10 } +
      (({ steps := 4 } + c0) + ({ steps := 3, heap := 6 } + ({ steps := 1 } + { steps := 10, heap := 11 })))))
      (shcrWHandleCost b n (n + 2 ^ 18) gq) := by
  cases c0 with | mk c0s c0b c0q c0h =>
  simp only [costLe, addQCost, shcrWHandleCost, hRo, Bool.false_eq_true, ↓reduceIte, shcrWOnCost,
    fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap, Nat.zero_add, Nat.add_zero]
  rw [add_nest_c1 11 4 c0s (3 + (1 + 10)), Nat.add_comm 10 (c0h + (6 + 11)), Nat.add_assoc c0h (6 + 11) 10]
  exact wLinear_cost_core hm hH hq hs hb hh (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl)

private theorem wHandle_ro_wrap2_cost_ok {S : Setup} {b : QueryBudget} {n h kS sA sB hB : Nat}
    {gq : KeyIndQuery S} {c0 c2 : FCost} (hRo : isRoQuery gq = true) (hH : h ≤ shcrHMax b) (hq0 : c0.q = 0)
    (hs : c0.steps ≤ 200 * (h + 1) + kS) (hb : c0.bulk ≤ 4 * (h + 1) * (n + 2 ^ 18) + 20)
    (hh : c0.heap ≤ 140 * (h + 1) + 185)
    (hc2s : c2.steps ≤ 145) (hc2b : c2.bulk = 0) (hc2q : c2.q = 0) (hc2h : c2.heap ≤ 100)
    (hkS : kS + (145 + (11 + 4 + sA + sB)) ≤ 400) (hkH : 185 + (100 + (10 + hB)) ≤ 350) :
    costLe (addQCost n ({ steps := 11, heap := 10 } +
      (({ steps := 4 } + c0) + ({ steps := sA } + (c2 + { steps := sB, heap := hB })))))
      (shcrWHandleCost b n (n + 2 ^ 18) gq) := by
  have hE := fcost_wrap2_extract (s0 := 11) (h0 := 10) (sA := sA) (hA := 0) (sB := sB) (hB := hB) (c0 := c0) hc2b hc2q
  simp only [costLe, addQCost, shcrWHandleCost, hRo, ↓reduceIte, shcrWRoCost,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2, hq0, Nat.zero_mul, Nat.add_zero]
  have hC := wHandle_ro_cost_core hH hs hb hh
    (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hc2s _) kS) hkS)
    (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hc2h _) 185) hkH)
  exact ⟨hC.1, hC.2.1, Nat.zero_le _, hC.2.2⟩

private theorem wResumePaused_wrap2_cost_ok {b : QueryBudget} {n m h : Nat} {c0 c2 : FCost}
    (hm : m + 1 ≤ min b.q_on b.q_total) (hH : h ≤ shcrHMax b) (hq : c0.q ≤ 10 * (m + 1) + 5)
    (hs : c0.steps ≤ (10 * (m + 1) + 5) * 64 + 200 * (h + 1) + 120 * (m + 1) + 670)
    (hb : c0.bulk ≤ (10 * (m + 1) + 5) * 64 + (4 * (h + 1) + 8 * (m + 1) + 25) * (n + 2 ^ 18) + 160)
    (hh : c0.heap ≤ (10 * (m + 1) + 5) * 64 + 140 * (h + 1) + 120 * (m + 1) + 25 * (n + 2 ^ 18) + 720)
    (hc2s : c2.steps ≤ 145) (hc2b : c2.bulk = 0) (hc2q : c2.q = 0) (hc2h : c2.heap ≤ 100) :
    costLe (addQCost n ({ steps := 4 } + (({ steps := 4 } + c0) + ({ steps := 7, heap := 6 } + (c2 + { steps := 12, heap := 19 })))))
      (shcrWResumeCost b n (n + 2 ^ 18)) := by
  have hE := fcost_wrap2_extract (s0 := 4) (h0 := 0) (sA := 7) (hA := 6) (sB := 12) (hB := 19) (c0 := c0) hc2b hc2q
  simp only [costLe, addQCost, shcrWResumeCost, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2]
  exact wLinear_cost_core hm hH hq hs hb hh
    (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hc2s _) 670) (Nat.le_of_sub_eq_zero rfl))
    (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hc2h _) 720) (Nat.le_of_sub_eq_zero rfl))

private def wInitPost (S : Setup) (b : QueryBudget) (n : Nat) (s : ShcrWSt S) (e' : FEnv) (c : FCost) : Prop :=
  costLe (addQCost n c) shcrWInitCost ∧ shcrStInv1 S b n s (e' 0)

private def wOnHalt1Post (S : Setup) (b : QueryBudget) (n : Nat) (res : Bytes × ShcrWSt S) (e' : FEnv) (c : FCost) : Prop :=
  costLe (addQCost n c) shcrWOnHalt1Cost ∧
    ∃ stVal' chVal, e' 0 = .tuple [stVal', chVal] ∧ shcrStInvPausedH S b n res.2 stVal' ∧
      encode shcrChSchema chVal = some (BitCodec.encode res.1) ∧
      (BitCodec.encode res.1).length ≤ shcrChMaxBits n

private def wFinishPost (b : QueryBudget) (n : Nat) (y : Bytes) (e' : FEnv) (c : FCost) : Prop :=
  costLe (addQCost n c) (shcrWFinishCost b n (n + 2 ^ 18)) ∧
    encode shcrOutSchema (e' 0) = some (BitCodec.encode y) ∧ (BitCodec.encode y).length ≤ shcrOutMaxBits n

private def wResumeHaltedPost (b : QueryBudget) (n : Nat) (y : Bytes) (e' : FEnv) (c : FCost) : Prop :=
  costLe (addQCost n c) (shcrWResumeCost b n (n + 2 ^ 18)) ∧
    ∃ tag outVal, tag ≠ 0 ∧ e' 0 = .tagged tag outVal ∧
      encode shcrOutSchema outVal = some (BitCodec.encode y) ∧ (BitCodec.encode y).length ≤ shcrOutMaxBits n

private def wResumePausedPost (S : Setup) (b : QueryBudget) (n : Nat) (gq : KeyIndQuery S)
    (res : KeyIndResponse × ShcrWSt S) (e' : FEnv) (c : FCost) : Prop :=
  costLe (addQCost n c) (shcrWResumeCost b n (n + 2 ^ 18)) ∧
    ∃ stVal' aVal aBits, e' 0 = .tagged 0 (.tuple [stVal', aVal]) ∧ shcrStInv2 S b n res.2 stVal' ∧
      ShortAnsAt (keyIndSpec S) (fun _ => n) gq res.1 ∧ encode keyIndRespSchema aVal = some aBits ∧
      BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, res.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
      (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits

private def wHandle1PostBody (S : Setup) (b : QueryBudget) (n : Nat) (gq : KeyIndQuery S)
    (res : (KeyIndResponse × ShcrWSt S) ⊕ (Bytes × ShcrWSt S)) (v : FVal) : Prop :=
  Sum.elim
    (fun p => ∃ stVal' aVal aBits, v = .tagged 0 (.tuple [stVal', aVal]) ∧
      shcrStInv1 S b n p.2 stVal' ∧ ShortAnsAt (keyIndSpec S) (fun _ => n) gq p.1 ∧
      encode keyIndRespSchema aVal = some aBits ∧
      BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, p.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
      (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits)
    (fun p => ∃ tag stVal' chVal, tag ≠ 0 ∧ v = .tagged tag (.tuple [stVal', chVal]) ∧
      shcrStInvPausedQ S b n p.2 gq stVal' ∧ encode shcrChSchema chVal = some (BitCodec.encode p.1) ∧
      (BitCodec.encode p.1).length ≤ shcrChMaxBits n) res

private def wHandle1Post (S : Setup) (b : QueryBudget) (n : Nat) (gq : KeyIndQuery S)
    (res : (KeyIndResponse × ShcrWSt S) ⊕ (Bytes × ShcrWSt S)) (e' : FEnv) (c : FCost) : Prop :=
  costLe (addQCost n c) (shcrWHandleCost b n (n + 2 ^ 18) gq) ∧ wHandle1PostBody S b n gq res (e' 0)

private def wHandle2Post (S : Setup) (b : QueryBudget) (n : Nat) (gq : KeyIndQuery S)
    (res : KeyIndResponse × ShcrWSt S) (e' : FEnv) (c : FCost) : Prop :=
  costLe (addQCost n c) (shcrWHandleCost b n (n + 2 ^ 18) gq) ∧
    ∃ stVal' aVal aBits, e' 0 = .tuple [stVal', aVal] ∧ shcrStInv2 S b n res.2 stVal' ∧
      ShortAnsAt (keyIndSpec S) (fun _ => n) gq res.1 ∧ encode keyIndRespSchema aVal = some aBits ∧
      BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, res.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
      (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits

/-! ### 2.2 Six `FunCallOk` Proofs -/

private theorem guardResp_post_pack {S : Setup} {n : Nat} {gq : KeyIndQuery S}
    (hn : ramWireMin ≤ n) (hgq : (BitCodec.encode gq).length ≤ n) (r : KeyIndResponse) :
    ShortAnsAt (keyIndSpec S) (fun _ => n) gq (guardResp r) ∧
    encode keyIndRespSchema (keyIndRespToFVal (guardResp r)) = some (BitCodec.encode (guardResp r)) ∧
    BitCodec.encode gq ++ BitCodec.encode (guardResp r) =
      BitCodec.encode (⟨gq, guardResp r⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
    (BitCodec.encode gq).length + (BitCodec.encode (guardResp r)).length ≤ n + shcrRespMaxBits :=
  ⟨guardResp_shortAnsAt hn gq r, encode_keyIndResp _, rfl, Nat.add_le_add hgq (bitCodec_encode_guardResp_le r)⟩

private theorem evalOk_guardResp_repack
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} {fuel : Nat}
    {e : FEnv} {vSt : FVal} {mOn mOff : Nat} {r : KeyIndResponse} {sRepack : FStmt} {cRep : FCost}
    {α : Type} {a : α} {v0 : FVal} {post : α → FEnv → FCost → Prop}
    (hFuel : 1 ≤ fuel) (he2 : e 2 = vSt) (he4 : e 4 = .nat mOn) (he5 : e 5 = .nat mOff)
    (he10 : e 10 = keyIndRespToFVal r)
    (hRep : ∀ e2, e2 2 = vSt → e2 4 = .nat mOn → e2 5 = .nat mOff → e2 10 = keyIndRespToFVal (guardResp r) →
      ∃ e3, evalPureBlock sRepack e2 = some (e3, cRep) ∧ e3 0 = v0)
    (hPost : ∀ e3 c2, e3 0 = v0 → c2.steps ≤ 145 → c2.bulk = 0 → c2.q = 0 → c2.heap ≤ 100 →
      post a e3 (c2 + cRep)) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
      (.seq (.call 10 idGuardResp [10]) sRepack) e (pure a) post := by
  refine evalOk_seq_conseq (c2 := fun _ => pure a) (pure_bind _ _)
    (evalOk_guardResp_call (oracleSem := restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (tb? := tb?) (sIdx := sIdx) (S := S) (b := b) hFuel 10 10 _ r he10) (fun _ e2 c2 hg => ?_)
  exact evalOk_of_pureBlock_0 (hRep e2
    (by rw [hg.1, Function.update_of_ne (by decide : (2 : Nat) ≠ 10)]; exact he2)
    (by rw [hg.1, Function.update_of_ne (by decide : (4 : Nat) ≠ 10)]; exact he4)
    (by rw [hg.1, Function.update_of_ne (by decide : (5 : Nat) ≠ 10)]; exact he5)
    (by rw [hg.1, Function.update_self]))
    fun e3 he30 => hPost e3 c2 he30 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2

private structure InnerCost (qB sB bB hB : Nat) (c : FCost) : Prop where
  hq : c.q ≤ qB
  hs : c.steps ≤ sB
  hb : c.bulk ≤ bB
  hh : c.heap ≤ hB

private structure InnerValRet (qB sB bB hB : Nat) (valP : FVal → Prop) (vRet : FVal) (c : FCost) : Prop where
  cost : InnerCost qB sB bB hB c
  hVal : valP vRet

private theorem evalOk_shcrInner_ret2 {w n fuel fnId S_lim : Nat}
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} {fn : FFunc}
    {v0 v1 : FVal} {α β : Type}
    {comp1 : OracleComp (unifSpec + primSpec) α} {comp2 : _}
    {post1 : α → FEnv → FCost → Prop} {post2 : β → FEnv → FCost → Prop}
    {Q : α → FEnv → FCost → Prop}
    (hw : 64 ≤ w) (hQ : Fits w (b.q_total + 1)) (hWF : FProg.wf w (shcrWitnessProg tb? sIdx S b))
    (hGet : (shcrFProg tb? sIdx S b)[fnId]? = some fn)
    (hLt : fnId < 73) (hEntry : 68 ≤ fnId ∧ fnId ≤ 72) (hAr : fn.arity = 2)
    (hVm : FValVmState (shcrBInit b n) (shcrMaxB n) (shcrHMax b) v0)
    (hArg1 : FValSmall (shcrBInit b n) (shcrMaxB n) v1 ∧ ∀ p, v1 = .tagged 9 p → ∃ bs, p = .bytes bs)
    (hFit : shcrBInit b n + 2 * S_lim + shcrAMax n < 2 ^ w)
    (hIn1 : EvalOk primOracleHandlerZero (shcrFProg tb? sIdx S b) fuel fn.body (mkCalleeEnv [v0, v1]) comp1 post1)
    (hIn2 : EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrFProg tb? sIdx S b) fuel fn.body (mkCalleeEnv [v0, v1]) comp2 post2)
    (hSlim : ∀ a e c, post1 a e c ∧ (∃ b', post2 b' e c) → c.steps ≤ S_lim)
    (hOut : ∀ a e' c, a ∈ support (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) comp1) →
      post1 a e' c → (∃ b', post2 b' e' c) →
      (fnId = 68 → ShcrWitnessOracle.FValTaggedPairVm (shcrBInit b n + 2 * c.steps) (shcrMaxB n) (shcrHMax b + 1) (e' 0)) →
      (fnId = 70 → ShcrWitnessOracle.FValResumeRet (shcrBInit b n + 2 * c.steps) (shcrMaxB n) (shcrHMax b + 1) (e' 0)) →
      (fnId = 71 → FValPairVmSmall (shcrBInit b n + 2 * c.steps) (shcrMaxB n) (shcrHMax b + 1) (e' 0)) →
      (fnId = 72 → FValSmall (shcrBInit b n + 2 * c.steps) (shcrMaxB n) (e' 0)) →
      Q a e' c) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel fn.body
      (mkCalleeEnv [v0, v1]) (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) comp1) Q :=
  (evalOk_add_support (evalOk_shcrInner_ret (H := shcrHMax b) (callDepth := shcrCallDepth b) (S_lim := S_lim)
    (prog_idx_lt (Nat.lt_trans hLt (Nat.le_of_sub_eq_zero rfl)))
    ((shcrWitnessProg_get_lt tb? sIdx S b hLt).trans hGet)
    ⟨Nat.le_trans (Nat.le_of_sub_eq_zero rfl) hEntry.1, hEntry.2⟩ hWF
    (argVals := [v0, v1]) hAr.symm
    (fin2_cases ⟨fun _ => by rw [ite_eq_right (Nat.ne_of_gt hEntry.1)]; exact hVm, fun h => (by cases h)⟩
      ⟨fun h => (by cases h), fun _ => hArg1⟩)
    (shcrHMax_add_8_le_callDepth b) hFit
    (evalOk_transfer_env_cost (evalOk_restrictAnsAt (evalOk_append_prefix hw hQ hLt hGet hIn1))
      (evalOk_append_prefix hw hQ hLt hGet hIn2))
    hSlim) (fun _ h => h)).conseq rfl fun a e' c h =>
    hOut a e' c h.1 h.2.1.1 h.2.1.2 h.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

private theorem evalOk_shcrInner_call2 {w n fuel fnId S_lim : Nat}
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} {fn : FFunc}
    {dst a0 a1 : FVar} {s2 : FStmt} {env : FEnv} {v0 v1 : FVal} {α β γ : Type}
    {comp1 : OracleComp (unifSpec + primSpec) α} {comp2 : _}
    {c2 : α → OracleComp (unifSpec + MainSecurity.specAnsAt primSpec primAnsBudget) γ}
    {comp : OracleComp (unifSpec + MainSecurity.specAnsAt primSpec primAnsBudget) γ}
    {post1 : α → FEnv → FCost → Prop} {post2 : β → FEnv → FCost → Prop}
    {Q : α → FVal → FCost → Prop} {post : γ → FEnv → FCost → Prop}
    (hw : 64 ≤ w) (hQ : Fits w (b.q_total + 1)) (hWF : FProg.wf w (shcrWitnessProg tb? sIdx S b))
    (hGet : (shcrFProg tb? sIdx S b)[fnId]? = some fn)
    (hLt : fnId < 73) (hEntry : 68 ≤ fnId ∧ fnId ≤ 72) (hAr : fn.arity = 2)
    (ha0 : env a0 = v0) (ha1 : env a1 = v1)
    (hVm : FValVmState (shcrBInit b n) (shcrMaxB n) (shcrHMax b) v0)
    (hArg1 : FValSmall (shcrBInit b n) (shcrMaxB n) v1 ∧ ∀ p, v1 = .tagged 9 p → ∃ bs, p = .bytes bs)
    (hFit : shcrBInit b n + 2 * S_lim + shcrAMax n < 2 ^ w)
    (hIn1 : EvalOk primOracleHandlerZero (shcrFProg tb? sIdx S b) fuel fn.body (mkCalleeEnv [v0, v1]) comp1 post1)
    (hIn2 : EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrFProg tb? sIdx S b) fuel fn.body (mkCalleeEnv [v0, v1]) comp2 post2)
    (hSlim : ∀ a e c, post1 a e c ∧ (∃ b', post2 b' e c) → c.steps ≤ S_lim)
    (hOut : ∀ a e' c, a ∈ support (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) comp1) →
      post1 a e' c → (∃ b', post2 b' e' c) →
      (fnId = 68 → ShcrWitnessOracle.FValTaggedPairVm (shcrBInit b n + 2 * c.steps) (shcrMaxB n) (shcrHMax b + 1) (e' 0)) →
      (fnId = 70 → ShcrWitnessOracle.FValResumeRet (shcrBInit b n + 2 * c.steps) (shcrMaxB n) (shcrHMax b + 1) (e' 0)) →
      (fnId = 71 → FValPairVmSmall (shcrBInit b n + 2 * c.steps) (shcrMaxB n) (shcrHMax b + 1) (e' 0)) →
      (fnId = 72 → FValSmall (shcrBInit b n + 2 * c.steps) (shcrMaxB n) (e' 0)) →
      Q a (e' 0) c)
    (hComp : (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) comp1 >>= c2) = comp)
    (hCont : ∀ a vRet c0, Q a vRet c0 →
      EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) (fuel + 1)
        s2 (Function.update env dst vRet) (c2 a)
        (fun g e2 c2' => post g e2 (({ steps := 4 } + c0) + c2'))) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) (fuel + 1)
      (.seq (.call dst fnId [a0, a1]) s2) env comp post := by
  refine evalOk_seq_conseq hComp
    (evalOk_call_wrap (args := [a0, a1]) ((shcrWitnessProg_get_lt tb? sIdx S b hLt).trans hGet) hAr.symm
      (congrArg mkCalleeEnv (list_map_env2 ha0 ha1))
      (evalOk_shcrInner_ret2 (Q := fun a e c => Q a (e 0) c) hw hQ hWF hGet hLt hEntry hAr hVm hArg1 hFit hIn1 hIn2 hSlim hOut))
    fun a e1 c1 hp => ?_
  rcases hp with ⟨e0, c0, rfl, rfl, hq⟩
  exact hCont a (e0 0) c0 hq

private theorem evalOk_tagged0_guard_repack
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} {fuel : Nat}
    (src t0 t1 dst : FVar) {e : FEnv} {vSt : FVal} {mOn mOff : Nat} {r : KeyIndResponse}
    {sRepack sElse : FStmt} {cRep : FCost} {α : Type} {a : α} {v0 : FVal} {post : α → FEnv → FCost → Prop}
    (hFuel : 1 ≤ fuel)
    (hSrc : e src = .tagged 0 (.tuple [vSt, keyIndRespToFVal r]))
    (he4 : e 4 = .nat mOn) (he5 : e 5 = .nat mOff)
    (hRep : ∀ e2, e2 2 = vSt → e2 4 = .nat mOn → e2 5 = .nat mOff → e2 10 = keyIndRespToFVal (guardResp r) →
      ∃ e3, evalPureBlock sRepack e2 = some (e3, cRep) ∧ e3 0 = v0)
    (hPost : ∀ e3 c2, e3 0 = v0 → c2.steps ≤ 145 → c2.bulk = 0 → c2.q = 0 → c2.heap ≤ 100 →
      post a e3 ({ steps := 7, heap := 6 } + (c2 + cRep)))
    (h01 : t0 ≠ t1 := by decide) (hS2 : src ≠ 2 := by decide)
    (hs0 : src ≠ t0 := by decide) (hs1 : src ≠ t1 := by decide) (hsd : src ≠ dst := by decide)
    (h40 : (4 : Nat) ≠ t0 := by decide) (h41 : (4 : Nat) ≠ t1 := by decide) (h4d : (4 : Nat) ≠ dst := by decide)
    (h50 : (5 : Nat) ≠ t0 := by decide) (h51 : (5 : Nat) ≠ t1 := by decide) (h5d : (5 : Nat) ≠ dst := by decide)
    (h4s : (4 : Nat) ≠ src := by decide) (h5s : (5 : Nat) ≠ src := by decide) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
      (.seq (.getTag t0 src) (.seq (.constNat t1 0) (.seq (.natOp dst .eq t0 t1)
        (.ifTrue dst (.seq (.getPay src src) (.seq (.getField 2 src 0) (.seq (.getField 10 src 1)
          (.seq (.call 10 idGuardResp [10]) sRepack)))) sElse)))) e (pure a) post := by
  refine evalOk_peel_exists (pb_tag0 h01 hSrc) fun ec hec => ?_
  apply EvalOk.ifTrue_true hec.1
  refine evalOk_peel_exists (pb_unpack_tagged hS2 ((hec.2 src hs0 hs1 hsd).trans hSrc)) fun ed hed => ?_
  exact evalOk_guardResp_repack hFuel hed.1
    ((hed.2.2 4 h4s (by decide) (by decide)).trans ((hec.2 4 h40 h41 h4d).trans he4))
    ((hed.2.2 5 h5s (by decide) (by decide)).trans ((hec.2 5 h50 h51 h5d).trans he5)) hed.2.1 hRep
    fun e3 c2 he30 hs hb hq hh => by rw [fcost_add3_eq]; exact hPost e3 c2 he30 hs hb hq hh

private theorem evalOk_handle2_guard_repack
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} {fuel : Nat}
    {e : FEnv} {vSt : FVal} {mOn mOff : Nat} {r : KeyIndResponse}
    {sRepack : FStmt} {cRep : FCost} {α : Type} {a : α} {v0 : FVal} {post : α → FEnv → FCost → Prop}
    (hFuel : 1 ≤ fuel) (h9 : e 9 = .tuple [vSt, keyIndRespToFVal r])
    (he4 : e 4 = .nat mOn) (he5 : e 5 = .nat mOff)
    (hRep : ∀ e2, e2 2 = vSt → e2 4 = .nat mOn → e2 5 = .nat mOff → e2 10 = keyIndRespToFVal (guardResp r) →
      ∃ e3, evalPureBlock sRepack e2 = some (e3, cRep) ∧ e3 0 = v0)
    (hPost : ∀ e3 c2, e3 0 = v0 → c2.steps ≤ 145 → c2.bulk = 0 → c2.q = 0 → c2.heap ≤ 100 →
      post a e3 ({ steps := 2 } + (c2 + cRep))) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
      (.seq (.getField 2 9 0) (.seq (.getField 10 9 1) (.seq (.call 10 idGuardResp [10]) sRepack))) e (pure a) post :=
  evalOk_peel_exists (pb_wHandle2_unpack h9) fun ec hec =>
    evalOk_guardResp_repack hFuel hec.1 ((hec.2.2 4 (by decide) (by decide)).trans he4)
      ((hec.2.2 5 (by decide) (by decide)).trans he5) hec.2.1 hRep hPost

private theorem evalOk_wHandle_dispatch
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} {fuel : Nat}
    {vSt : FVal} {mOn mOff : Nat} {gq : KeyIndQuery S}
    {sRoBody sRoShort sOnBody sOnShort : FStmt}
    {α : Type} {comp : OracleComp (unifSpec + MainSecurity.specAnsAt primSpec primAnsBudget) α}
    {post : α → FEnv → FCost → Prop}
    (hOnOk : isRoQuery gq = false → mOn < min b.q_on b.q_total → ∀ eb : FEnv,
      eb 2 = vSt → eb 1 = keyIndQueryToFVal gq → eb 3 = .tuple [.nat mOn, .nat mOff] →
      eb 4 = .nat mOn → eb 5 = .nat mOff →
      EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
        sOnBody eb comp (fun a e' c => post a e' ({ steps := 11, heap := 10 } + c)))
    (hOnShort : isRoQuery gq = false → ¬ mOn < min b.q_on b.q_total → ∀ eb : FEnv,
      eb 0 = .tuple [vSt, .tuple [.nat mOn, .nat mOff]] →
      EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
        sOnShort eb comp (fun a e' c => post a e' ({ steps := 11, heap := 10 } + c)))
    (hRoOk : isRoQuery gq = true → mOff < min b.q_ro b.q_total → ∀ eb : FEnv,
      eb 2 = vSt → eb 1 = keyIndQueryToFVal gq → eb 3 = .tuple [.nat mOn, .nat mOff] →
      eb 4 = .nat mOn → eb 5 = .nat mOff →
      EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
        sRoBody eb comp (fun a e' c => post a e' ({ steps := 11, heap := 10 } + c)))
    (hRoShort : isRoQuery gq = true → ¬ mOff < min b.q_ro b.q_total → ∀ eb : FEnv,
      eb 0 = .tuple [vSt, .tuple [.nat mOn, .nat mOff]] →
      EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
        sRoShort eb comp (fun a e' c => post a e' ({ steps := 11, heap := 10 } + c))) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
      (.seq (.getField 2 0 0) (.seq (.getField 3 0 1) (.seq (.getField 4 3 0) (.seq (.getField 5 3 1)
        (.seq (.getTag 6 1) (.seq (.constNat 7 9) (.seq (.natOp 8 .eq 6 7)
          (.ifTrue 8
            (.seq (.constNat 7 (min b.q_ro b.q_total)) (.seq (.natOp 8 .lt 5 7) (.ifTrue 8 sRoBody sRoShort)))
            (.seq (.constNat 7 (min b.q_on b.q_total)) (.seq (.natOp 8 .lt 4 7) (.ifTrue 8 sOnBody sOnShort)))))))))))
      (mkCalleeEnv [.tuple [vSt, .tuple [.nat mOn, .nat mOff]], keyIndQueryToFVal gq]) comp post := by
  rcases keyIndQueryToFVal_tag gq with ⟨tq, pq, hTq⟩
  refine evalOk_peel_exists (pb_wHandle_hdr rfl hTq.1) fun ea hea => ?_
  cases hRo : isRoQuery gq
  · apply EvalOk.ifTrue_false (hea.2.2.trans (by rw [hTq.2, hRo]))
    refine evalOk_peel_exists (pb_wHandle_cap (by decide : (4 : Nat) ≠ 7) hea.2.1.1) fun eb heb => ?_
    by_cases hCap : mOn < min b.q_on b.q_total
    · exact EvalOk.ifTrue_true (heb.1.trans (by rw [decide_eq_true hCap]))
        ((hOnOk hRo hCap eb ((heb.2 2 (by decide) (by decide)).trans hea.1.2.1)
          (((heb.2 1 (by decide) (by decide)).trans hea.1.1.2).trans hTq.1.symm)
          ((heb.2 3 (by decide) (by decide)).trans hea.1.2.2)
          ((heb.2 4 (by decide) (by decide)).trans hea.2.1.1)
          ((heb.2 5 (by decide) (by decide)).trans hea.2.1.2)).conseq rfl fun _ _ _ h => by rw [fcost_wHandle_prefix]; exact h)
    · exact EvalOk.ifTrue_false (heb.1.trans (by rw [decide_eq_false hCap]))
        ((hOnShort hRo hCap eb ((heb.2 0 (by decide) (by decide)).trans hea.1.1.1)).conseq rfl
          fun _ _ _ h => by rw [fcost_wHandle_prefix]; exact h)
  · apply EvalOk.ifTrue_true (hea.2.2.trans (by rw [hTq.2, hRo]))
    refine evalOk_peel_exists (pb_wHandle_cap (by decide : (5 : Nat) ≠ 7) hea.2.1.2) fun eb heb => ?_
    by_cases hCap : mOff < min b.q_ro b.q_total
    · exact EvalOk.ifTrue_true (heb.1.trans (by rw [decide_eq_true hCap]))
        ((hRoOk hRo hCap eb ((heb.2 2 (by decide) (by decide)).trans hea.1.2.1)
          (((heb.2 1 (by decide) (by decide)).trans hea.1.1.2).trans hTq.1.symm)
          ((heb.2 3 (by decide) (by decide)).trans hea.1.2.2)
          ((heb.2 4 (by decide) (by decide)).trans hea.2.1.1)
          ((heb.2 5 (by decide) (by decide)).trans hea.2.1.2)).conseq rfl fun _ _ _ h => by rw [fcost_wHandle_prefix]; exact h)
    · exact EvalOk.ifTrue_false (heb.1.trans (by rw [decide_eq_false hCap]))
        ((hRoShort hRo hCap eb ((heb.2 0 (by decide) (by decide)).trans hea.1.1.1)).conseq rfl
          fun _ _ _ h => by rw [fcost_wHandle_prefix]; exact h)

private theorem shcrWHandle1_on_eq {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    {st : ShcrPureState S} {t : AvlTree} {mOn mOff : Nat} {gq : KeyIndQuery S}
    (hRo : isRoQuery gq = false) (hCap : mOn < min b.q_on b.q_total) :
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (shcrHandle1Spec primQueryOp tb? sIdx b (toPure (st.toVM t)) gq) >>=
      fun out => pure (match out with | .inl (r, st') => .inl (guardResp r, (st', mOn + 1, mOff)) | .inr (pk, st') => .inr (pk, (st', mOn, mOff)))) =
    simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (shcrWHandle1 tb? sIdx S b (st, mOn, mOff) gq) := by
  rw [toPure_toVM]; dsimp only [shcrWHandle1]; simp only [hRo, hCap, Bool.false_eq_true, ↓reduceIte]; rw [simulateQ_map, map_eq_bind_pure_comp]; rfl

private theorem shcrWHandle1_ro_eq {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    {st : ShcrPureState S} {t : AvlTree} {mOn mOff : Nat} {gq : KeyIndQuery S}
    (hRo : isRoQuery gq = true) (hCap : mOff < min b.q_ro b.q_total) :
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (shcrHandle1Spec primQueryOp tb? sIdx b (toPure (st.toVM t)) gq) >>=
      fun out => pure (match out with | .inl (r, st') => .inl (guardResp r, (st', mOn, mOff + 1)) | .inr (pk, st') => .inr (pk, (st', mOn, mOff)))) =
    simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (shcrWHandle1 tb? sIdx S b (st, mOn, mOff) gq) := by
  rw [toPure_toVM]; dsimp only [shcrWHandle1]; simp only [hRo, hCap, ↓reduceIte]; rw [simulateQ_map, map_eq_bind_pure_comp]; rfl

private theorem shcrWHandle2_on_eq {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    {st : ShcrPureState S} {t : AvlTree} {mOn mOff : Nat} {gq : KeyIndQuery S}
    (hRo : isRoQuery gq = false) (hCap : mOn < min b.q_on b.q_total) :
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (shcrHandle2Spec primQueryOp tb? sIdx b (toPure (st.toVM t)) gq) >>=
      fun res => pure (guardResp res.1, (res.2, mOn + 1, mOff))) =
    simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (shcrWHandle2 tb? sIdx S b (st, mOn, mOff) gq) := by
  rw [toPure_toVM]; dsimp only [shcrWHandle2]; simp only [hRo, hCap, Bool.false_eq_true, ↓reduceIte]; rw [simulateQ_map, map_eq_bind_pure_comp]; rfl

private theorem shcrWHandle2_ro_eq {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    {st : ShcrPureState S} {t : AvlTree} {mOn mOff : Nat} {gq : KeyIndQuery S}
    (hRo : isRoQuery gq = true) (hCap : mOff < min b.q_ro b.q_total) :
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (shcrHandle2Spec primQueryOp tb? sIdx b (toPure (st.toVM t)) gq) >>=
      fun res => pure (guardResp res.1, (res.2, mOn, mOff + 1))) =
    simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (shcrWHandle2 tb? sIdx S b (st, mOn, mOff) gq) := by
  rw [toPure_toVM]; dsimp only [shcrWHandle2]; simp only [hRo, hCap, ↓reduceIte]; rw [simulateQ_map, map_eq_bind_pure_comp]; rfl

private theorem shcr_fit_of_steps_le {w n s : Nat} {b : QueryBudget}
    (hStep : s ≤ (shcrWOnCost b n (n + 2 ^ 18)).steps)
    (hFit : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w) :
    shcrBInit b n + 2 * s + shcrAMax n < 2 ^ w :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hStep) _) _) hFit

private theorem shcr_fit_fin {w n : Nat} {b : QueryBudget}
    (hFit : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w) :
    shcrBInit b n + 2 * (shcrWFinishCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w := by
  refine shcr_fit_of_steps_le ?_ hFit; dsimp only [shcrWFinishCost, shcrWOnCost]
  set m := min b.q_on b.q_total; set spq := shcrStepPerQ n
  have hm1 : m + 1 ≤ 18 * m + 11 := Nat.add_le_add (Nat.le_mul_of_pos_left m (Nat.succ_pos 17)) (Nat.le_of_sub_eq_zero rfl)
  have h1 : (m + 1) * (89 + spq) = (m + 1) * (64 + spq) + 25 * m + 25 := by
    rw [show 89 + spq = (64 + spq) + 25 by rw [Nat.add_right_comm],
      Nat.mul_add (m + 1) (64 + spq) 25, Nat.add_mul m 1 25, Nat.one_mul, Nat.mul_comm m 25, Nat.add_assoc]
  rw [h1, Nat.add_assoc ((m + 1) * (64 + spq) + 25 * m) 25 80]
  exact nat_add_le_add3 (Nat.le_trans (Nat.mul_le_mul_right (64 + spq) hm1) (Nat.le_add_right _ _))
    (Nat.mul_le_mul_right m (Nat.le_of_sub_eq_zero rfl)) (Nat.le_of_sub_eq_zero rfl)

private theorem shcr_fit_res {w n : Nat} {b : QueryBudget}
    (hFit : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w) :
    shcrBInit b n + 2 * (shcrWResumeCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w :=
  shcr_fit_of_steps_le (nat_add_le_add4
    (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl)) (Nat.le_of_sub_eq_zero rfl)))
    (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl)) (Nat.le_of_sub_eq_zero rfl)) hFit

private theorem shcr_fit_handle {w n : Nat} {S : Setup} {b : QueryBudget}
    (hFit : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w)
    (gq : KeyIndQuery S) :
    shcrBInit b n + 2 * (shcrWHandleCost b n (n + 2 ^ 18) gq).steps + shcrAMax n < 2 ^ w := by
  dsimp only [shcrWHandleCost]; cases isRoQuery gq
  · exact hFit
  · exact shcr_fit_of_steps_le (Nat.add_le_add (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_of_sub_eq_zero rfl)) hFit

theorem wInit_funCallOk {w n : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hQ : Fits w (b.q_total + 1))
    (hFit0 : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w)
    (x1 : Bytes × Bytes) (hx1 : (BitCodec.encode x1).length ≤ ramWireMin) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) (shcrWitnessProg tb? sIdx S b)
      (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWInit < 80)) 2 (shcrCallDepth b) [bytesPairToFVal x1] (shcrWInit S tb? x1) shcrWInitCost
      (fun s retVal => shcrStInv1 S b n s retVal) := by
  have hWF := shcrWitnessProg_wf hw tb? sIdx S b hQ
  have hFit := shcr_fit_of_steps_le (s := shcrWInitCost.steps)
    (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 70 ≤ 1500) (Nat.le_add_left _ _)) hFit0
  have hPairDiv := bytesPair_div9_of_encode_le hx1
  have hArg0 : FValSmall (shcrBInit b n) (shcrMaxB n) (bytesPairToFVal x1) :=
    fvalSmall_bytesPair_of_encode (fvalSmallLike_shcr _ _) (ramWireMin_div9_le_shcrMaxB n) hx1
  refine funCallOk_of_evalOk_zero (H := shcrHMax b) (post := wInitPost S b n)
    (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWInit < 80)) (shcrWitnessProg_get_74 tb? sIdx S b) (by decide) hWF rfl
    (fin1_cases ⟨fun _ => hArg0, fun h => by cases h⟩) (shcrHMax_add_9_le_callDepth b) hFit ?_ (fun _ _ _ h => h)
  have hGet := (shcrWitnessProg_get_lt tb? sIdx S b (Nat.le_of_sub_eq_zero rfl : idShcrInit < 73)).trans (shcrFProg_get_init tb? sIdx S b)
  have hInRet := evalOk_shcrInner_ret (H := shcrHMax b) (callDepth := shcrCallDepth b) (S_lim := 50)
    (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idShcrInit < 80)) hGet (by decide) hWF (argVals := [bytesPairToFVal x1]) rfl
    (fin1_cases ⟨fun _ => hArg0, fun h => by cases h⟩) (shcrHMax_add_8_le_callDepth b)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : 2 * 50 ≤ 2 * 70) _) _) hFit)
    (evalOk_restrictAnsAt (evalOk_append_prefix hw hQ (Nat.le_of_sub_eq_zero rfl : idShcrInit < 73)
      (shcrFProg_get_init tb? sIdx S b) (eval_initFn (oracleSem := primOracleHandlerZero) tb? sIdx S b 1 x1)))
    (fun _ _ _ hp => and13_12 hp)
  dsimp only [wInitFn, seqList]
  refine evalOk_seq_conseq (c2 := fun st => pure (st, 0, 0))
    (by dsimp only [shcrWInit]; rw [simulateQ_map, map_eq_bind_pure_comp]; rfl)
    (evalOk_call_wrap (dst := 1) (fnId := idShcrInit) (args := [0]) hGet rfl rfl hInRet) (fun st e1 c1 hp => ?_)
  rcases hp with ⟨e0, c0, hP⟩
  have hAp := and12_pick hP.2.2.1; have hC := hAp.2.2
  refine evalOk_of_pureBlock_0 (pb_wInit_post (by rw [hP.1, Function.update_self, hAp.1.1])) fun e2 he20 => ?_
  have hGe17 : 2 ^ 17 ≤ n + 2 ^ 18 := Nat.le_trans (Nat.pow_le_pow_right two_pos (Nat.le_of_sub_eq_zero rfl : 17 ≤ 18)) (Nat.le_add_left _ _)
  refine ⟨?_, Nat.zero_le _, Nat.zero_le _, hAp.2.1, .empty, he20,
    hC.2.2.2.2 hGe17 (Nat.le_trans hPairDiv.1 (ramWireMin_div9_le_nIO n)) (Nat.le_trans hPairDiv.2 (ramWireMin_div9_le_nIO n)),
    hAp.1.2.2, fvalVmState_reset_of_struct (b := b) hS (Nat.zero_le _) (Nat.zero_le _) hAp.1.2.1 (hAp.1.1 ▸ hP.2.2.2.1 rfl)⟩
  have hq := hC.1; have hs := hC.2.1; have hb := hC.2.2.1; have hh := hC.2.2.2.1
  rw [hP.2.1]; cases c0 with | mk c0s c0b c0q c0h =>
  dsimp only at hq hs hb hh; rw [hq, hb]
  exact costLe_addQCost_zero (c := shcrWInitCost)
    (by change 3 + c0s + 8 ≤ 70; rw [Nat.add_right_comm]; exact Nat.le_trans (Nat.add_le_add_left hs 11) (Nat.le_of_sub_eq_zero rfl))
    (by change 0 + c0h + 12 ≤ 90; rw [Nat.zero_add]; exact Nat.le_trans (Nat.add_le_add_right hh 12) (Nat.le_of_sub_eq_zero rfl))

private theorem wOnHalt1_funCallOk {w n : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hQ : Fits w (b.q_total + 1)) (hWF : FProg.wf w (shcrWitnessProg tb? sIdx S b))
    (hFit : shcrBInit b n + 2 * shcrWOnHalt1Cost.steps + shcrAMax n < 2 ^ w)
    (s : ShcrWSt S) (stVal : FVal) (aOut : Bool) (hInv : shcrStInv1 S b n s stVal) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) (shcrWitnessProg tb? sIdx S b)
      (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWOnHalt1 < 80)) 2 (shcrCallDepth b) [stVal] (shcrWOnHalt1 s aOut) shcrWOnHalt1Cost
      (fun res retVal => ∃ stVal' chVal, retVal = .tuple [stVal', chVal] ∧
        shcrStInvPausedH S b n res.2 stVal' ∧ encode shcrChSchema chVal = some (BitCodec.encode res.1) ∧
        (BitCodec.encode res.1).length ≤ shcrChMaxBits n) := by
  rcases s with ⟨st, mOn, mOff⟩; dsimp only [shcrStInv1] at hInv
  have hmOn := hInv.1; have hmOff := hInv.2.1; have hNone := hInv.2.2.1
  have hPair := shcrCoreInv_pairVmSmall hmOn hmOff hInv.2.2.2
  rcases hInv.2.2.2 with ⟨t, hC⟩; have hStEq := hC.1; subst hStEq
  have hVM := hC.2.1; have hRU := hC.2.2.1; have hVm := hC.2.2.2; set vs := st.toVM t
  have hTpkLen : vs.hst.targetPk.length ≤ shcrMaxB n := by
    rcases hVm with ⟨xs, hxs, _, hT⟩; simp only [shcrVMStateToFVal, FVal.tuple.injEq] at hxs; subst hxs; exact (and15_14 hT).1
  refine funCallOk_of_evalOk_zero (H := shcrHMax b) (post := wOnHalt1Post S b n)
    (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWOnHalt1 < 80)) (shcrWitnessProg_get_76 tb? sIdx S b) (by decide) hWF rfl
    (fin1_cases ⟨fun _ => hPair, fun h => by cases h⟩) (shcrHMax_add_9_le_callDepth b) hFit ?_ (fun _ _ _ h => h)
  have hIn := evalOk_restrictAnsAt (evalOk_append_prefix hw hQ (Nat.le_of_sub_eq_zero rfl : idShcrOnHalt1 < 73)
    (shcrFProg_get_onHalt1 tb? sIdx S b) (eval_onHalt1Fn (oracleSem := primOracleHandlerZero) tb? sIdx S b 1 vs aOut))
  dsimp only [wOnHalt1Fn, seqList]
  refine evalOk_peel_exists (pb_wOnHalt1_pre rfl) fun ea hea => ?_
  refine evalOk_seq_conseq (c2 := fun p => pure (p.1, (p.2, mOn, mOff)))
    (by dsimp only [shcrWOnHalt1]; rw [toPure_toVM, simulateQ_map, map_eq_bind_pure_comp]; rfl)
    (evalOk_call_wrap (dst := 3) (fnId := idShcrOnHalt1) (args := [1])
      ((shcrWitnessProg_get_lt tb? sIdx S b (Nat.le_of_sub_eq_zero rfl : idShcrOnHalt1 < 73)).trans (shcrFProg_get_onHalt1 tb? sIdx S b)) rfl
      (by simp only [List.map_cons, List.map_nil, hea.1]) hIn) (fun res e1 c1 hp => ?_)
  rcases hp with ⟨e0, c0, hP⟩; cases hP.2.2.1
  have he12 : e1 2 = .tuple [.nat mOn, .nat mOff] := by rw [hP.1, Function.update_of_ne (by decide : (2 : Nat) ≠ 3)]; exact hea.2
  refine evalOk_of_pureBlock_0 (pb_wOnHalt1_post (by rw [hP.1, Function.update_self, hP.2.2.2.1]) he12) fun e2 he20 => ?_
  refine ⟨?_, _, .bytes vs.hst.targetPk, he20.trans (by rw [toPure_toVM]),
    ⟨hmOn, hmOff, hNone, t, rfl, hVM, hRU, hVm⟩, encode_shcrCh _, bitCodec_bytes_le_shcrChMaxBits hTpkLen⟩
  have hq := hP.2.2.2.2.1; have hs := hP.2.2.2.2.2.1; have hb := hP.2.2.2.2.2.2.1; have hh := hP.2.2.2.2.2.2.2
  rw [hP.2.1]; cases c0 with | mk c0s c0b c0q c0h =>
  dsimp only at hq hs hb hh; rw [hq, hb]
  exact costLe_addQCost_zero (c := shcrWOnHalt1Cost)
    (by change 2 + (3 + c0s + 8) ≤ 40; rw [Nat.add_right_comm 3 c0s 8, ← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hs 13) (Nat.le_of_sub_eq_zero rfl))
    (by change 0 + (0 + c0h + 8) ≤ 40; simp only [Nat.zero_add]; exact Nat.le_trans (Nat.add_le_add_right hh 8) (Nat.le_of_sub_eq_zero rfl))

theorem wFinish_funCallOk {w n : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hQ : Fits w (b.q_total + 1))
    (hFit0 : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w)
    (s : ShcrWSt S) (stVal : FVal) (aOut : Bool) (hInv : shcrStInv2 S b n s stVal) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) (shcrWitnessProg tb? sIdx S b)
      (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWFinish < 80)) (min b.q_on b.q_total + 6) (shcrCallDepth b) [stVal, .bool aOut] (shcrWFinish b s aOut)
      (shcrWFinishCost b n (n + 2 ^ 18))
      (fun y retVal => encode shcrOutSchema retVal = some (BitCodec.encode y) ∧
        (BitCodec.encode y).length ≤ shcrOutMaxBits n) := by
  have hWF := shcrWitnessProg_wf hw tb? sIdx S b hQ; have hFit := shcr_fit_fin hFit0
  rcases s with ⟨st, mOn, mOff⟩; dsimp only [shcrStInv2, shcrWFinish] at hInv ⊢
  have hmOn := hInv.1; have hmOff := hInv.2.1; have hPair := shcrCoreInv_pairVmSmall hmOn hmOff hInv.2.2.2
  rcases hInv.2.2.2 with ⟨t, hC⟩; have hStEq := hC.1; subst hStEq
  have hVM := hC.2.1; have hVm := hC.2.2.2; set vs := st.toVM t
  have hSt := ShcrPartnerRoHelpers.ShcrVMInv.toStruct hVM
  have hMin : min b.q_total (mOn + 1) ≤ min b.q_on b.q_total + 1 := Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_right hmOn 1)
  have hFuelIn : min b.q_total (mOn + 1) + 3 ≤ min b.q_on b.q_total + 5 := by
    have h := Nat.add_le_add hMin (Nat.le_of_sub_eq_zero rfl : 3 ≤ 4); rwa [Nat.add_assoc] at h
  refine funCallOk_of_evalOk_zero (H := shcrHMax b) (post := wFinishPost b n)
    (prog_idx_lt (Nat.le_of_sub_eq_zero rfl)) (shcrWitnessProg_get_79 tb? sIdx S b) (by decide) hWF rfl
    (fin2_cases ⟨fun _ => hPair, fun h => (by cases h)⟩ ⟨fun h => (by cases h), fun _ => ⟨trivial, fun _ h => (by cases h)⟩⟩)
    (shcrHMax_add_9_le_callDepth b) hFit ?_ (fun _ _ _ h => h)
  have hGet := (shcrWitnessProg_get_lt tb? sIdx S b (Nat.le_of_sub_eq_zero rfl : idShcrFinish < 73)).trans (shcrFProg_get_finish tb? sIdx S b)
  let mQ := min b.q_total (mOn + 1)
  have hRet := evalOk_shcrInner_ret2 (v1 := .bool aOut)
    (Q := fun y e' c => InnerValRet mQ (mQ * (64 + 25) + 50) (mQ * (64 + 2 * (n + 2 ^ 18)) + (n + 2 ^ 18))
      (mQ * (64 + 25) + 50) (fun v => v = .bytes y ∧ y.length ≤ shcrMaxB n) (e' 0) c)
    hw hQ hWF (shcrFProg_get_finish tb? sIdx S b) (Nat.le_of_sub_eq_zero rfl) (by decide)
    rfl hVm ⟨trivial, fun _ h => (by cases h)⟩ hFit
    (eval_finishFn (handlesPrimOracle_with fun _ _ _ _ => ({ q := 1 } : FCost)) primCostBounded_zero tb? sIdx S b hFuelIn vs hSt aOut)
    (eval_finishFn handlesPrimOracle_zero_restrict primCostBounded_zero tb? sIdx S b hFuelIn vs hSt aOut)
    (fun _ _ _ h => by
      rcases h.2 with ⟨_, h2⟩; have hB := (h2.2.2.2 emitShort_emitPrimShort hVM).2.1
      rw [primUnitStep_zero] at hB
      exact Nat.le_trans hB (Nat.add_le_add (Nat.mul_le_mul hMin (Nat.le_add_right 89 _)) (Nat.le_of_sub_eq_zero rfl)))
    (fun y e0 c0 _ h1 h2 _ _ _ h72 => by
      rcases h2 with ⟨_, hR2⟩; have hInvF := hR2.2.2.2 emitShort_emitPrimShort hVM
      exact ⟨⟨h1.2.2.1, primUnitStep_zero _ ▸ hInvF.2.1, primUnitBulk_zero _ ▸ hInvF.2.2.1, primUnitHeap_zero _ ▸ hInvF.2.2.2⟩,
        h1.1, show FValSmall _ (shcrMaxB n) (.bytes y) from h1.1 ▸ h72 rfl⟩)
  dsimp only [wFinishFn, seqList]
  apply EvalOk.seq_pureBlock (s1 := .getField 2 0 0)
    (env1 := Function.update (mkCalleeEnv [.tuple [shcrVMStateToFVal vs, .tuple [.nat mOn, .nat mOff]], .bool aOut]) 2 (shcrVMStateToFVal vs))
    (c1 := { steps := 1 }) rfl
  refine EvalOk.call (dst := 0) (fnId := idShcrFinish) (args := [2, 1]) hGet rfl ?_
  rw [show ([2, 1] : List FVar).map _ = [shcrVMStateToFVal vs, .bool aOut] from rfl]
  refine hRet.conseq rfl fun y e0 c0 hp => ?_
  refine ⟨?_, by simp only [Function.update_self, hp.hVal.1]; exact encode_shcrOut y, bitCodec_bytes_le_shcrChMaxBits hp.hVal.2⟩
  have hC := hp.cost; cases c0 with | mk c0s c0b c0q c0h =>
  simp only [addQCost, fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap,
    costLe, shcrWFinishCost, List.length_cons, List.length_nil, Nat.zero_add]
  exact wFinish_cost_ok hMin hC.hq hC.hs hC.hb hC.hh

theorem wResumeHalted_funCallOk {w n : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hQ : Fits w (b.q_total + 1))
    (hFit0 : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w)
    (s : ShcrWSt S) (stVal : FVal) (x2 : Bytes × Bytes)
    (hInv : shcrStInvPausedH S b n s stVal) (hx2 : (BitCodec.encode x2).length ≤ ramWireMin) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) (shcrWitnessProg tb? sIdx S b)
      (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWResume < 80))
      (min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 12)
      (shcrCallDepth b) [stVal, bytesPairToFVal x2] (shcrWEarlyFinish b s x2) (shcrWResumeCost b n (n + 2 ^ 18))
      (fun y retVal => ∃ tag outVal, tag ≠ 0 ∧ retVal = .tagged tag outVal ∧
        encode shcrOutSchema outVal = some (BitCodec.encode y) ∧ (BitCodec.encode y).length ≤ shcrOutMaxBits n) := by
  have hWF := shcrWitnessProg_wf hw tb? sIdx S b hQ; have hFit := shcr_fit_res hFit0
  rcases s with ⟨st, mOn, mOff⟩; dsimp only [shcrStInvPausedH, shcrWEarlyFinish] at hInv ⊢
  have hmOn := hInv.1; have hmOff := hInv.2.1; have hNone := hInv.2.2.1
  have hPair := shcrCoreInv_pairVmSmall hmOn hmOff hInv.2.2.2
  rcases hInv.2.2.2 with ⟨t, hC⟩; have hStEq := hC.1; subst hStEq
  have hVM := hC.2.1; have hVm := hC.2.2.2; set vs := st.toVM t
  have hSt := ShcrPartnerRoHelpers.ShcrVMInv.toStruct hVM
  have hMin : min b.q_total mOn ≤ min b.q_on b.q_total := Nat.le_trans (Nat.min_le_right _ _) hmOn
  have hArg1 := fvalSmall_bytesPair_of_encode (fvalSmallLike_shcr (shcrBInit b n) (shcrMaxB n)) (ramWireMin_div9_le_shcrMaxB n) hx2
  have hPairDiv := bytesPair_div9_of_encode_le hx2
  have hx21 := Nat.le_trans hPairDiv.1 (ramWireMin_div9_le_nIO n)
  have hx22 := Nat.le_trans hPairDiv.2 (ramWireMin_div9_le_nIO n)
  refine funCallOk_of_evalOk_zero (H := shcrHMax b) (post := wResumeHaltedPost b n)
    (prog_idx_lt (Nat.le_of_sub_eq_zero rfl)) (shcrWitnessProg_get_77 tb? sIdx S b) (by decide) hWF rfl
    (fin2_cases ⟨fun _ => hPair, fun h => (by cases h)⟩ ⟨fun h => (by cases h), fun _ => ⟨hArg1, fun _ h => (by cases h)⟩⟩)
    (shcrHMax_add_9_le_callDepth b) hFit ?_ (fun _ _ _ h => h)
  have hFuelIn : min b.q_total mOn + 3 ≤ min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 11 :=
    Nat.add_le_add (Nat.le_trans hMin (Nat.le_add_right _ _)) (Nat.le_of_sub_eq_zero rfl)
  let mQ := min b.q_total mOn
  dsimp only [wResumeFn, seqList]
  refine evalOk_peel_exists (pb_wResume_pre rfl rfl) fun ea hea => ?_
  refine evalOk_shcrInner_call2
    (Q := fun y v c => InnerValRet mQ (mQ * (64 + 25) + 60) (mQ * (64 + 2 * (n + 2 ^ 18)) + (n + 2 ^ 18))
      (mQ * (64 + 25) + 60) (fun v => v = .tagged 1 (.bytes y) ∧ y.length ≤ shcrMaxB n) v c)
    hw hQ hWF (shcrFProg_get_resume tb? sIdx S b) (Nat.le_of_sub_eq_zero rfl) (by decide) rfl
    hea.1 hea.2.1 hVm ⟨hArg1, fun _ h => (by cases h)⟩ hFit
    (eval_resumeFn_halted (handlesPrimOracle_with fun _ _ _ _ => ({ q := 1 } : FCost)) primCostBounded_zero tb? sIdx S b hFuelIn vs hSt hNone x2)
    (eval_resumeFn_halted handlesPrimOracle_zero_restrict primCostBounded_zero tb? sIdx S b hFuelIn vs hSt hNone x2)
    (fun _ _ _ h => by
      rcases h.2 with ⟨_, h2⟩; have hB := (h2.2.2.2 emitShort_emitPrimShort hVM hx21 hx22).2.1
      rw [primUnitStep_zero] at hB; exact Nat.le_trans hB (wResumeHalted_slim_ok hMin))
    (fun y e0 c0 _ h1 h2 _ h70 _ _ => by
      rcases h2 with ⟨_, hR2⟩; have hInvR := hR2.2.2.2 emitShort_emitPrimShort hVM hx21 hx22
      exact ⟨⟨h1.2.2.1, primUnitStep_zero _ ▸ hInvR.2.1, primUnitBulk_zero _ ▸ hInvR.2.2.1, primUnitHeap_zero _ ▸ hInvR.2.2.2⟩,
        h1.1, fvalRet_tagged1_bytes_len h1.1 (h70 rfl)⟩)
    (by rw [toPure_toVM]; exact bind_pure _) fun y vRet c0 hRet0 => ?_
  have he16 : Function.update ea 6 vRet 6 = .tagged 1 (.bytes y) := by rw [Function.update_self, hRet0.hVal.1]
  refine evalOk_peel_exists (pb_tag0 (by decide : (7 : Nat) ≠ 8) he16) fun eb heb => ?_
  apply EvalOk.ifTrue_false heb.1
  refine evalOk_of_pureBlock_0 (pb_wResume_halted_post ((heb.2 6 (by decide) (by decide) (by decide)).trans he16)) fun e2 he20 => ?_
  refine ⟨?_, 1, .bytes y, Nat.succ_ne_zero 0, he20, encode_shcrOut y, bitCodec_bytes_le_shcrChMaxBits hRet0.hVal.2⟩
  simp only [addQCost, fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap,
    costLe, shcrWResumeCost, Nat.zero_add, Nat.add_zero]
  rw [add_nest_c1 4 4 c0.steps (3 + (1 + 1))]
  exact wResumeHalted_cost_ok hMin hRet0.cost.hq hRet0.cost.hs hRet0.cost.hb hRet0.cost.hh (Nat.le_of_sub_eq_zero rfl)

theorem wResumePaused_funCallOk {w n : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hn : ramWireMin ≤ n) (hQ : Fits w (b.q_total + 1))
    (hFit0 : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w)
    (s : ShcrWSt S) (stVal : FVal) (gq : KeyIndQuery S) (x2 : Bytes × Bytes)
    (hInv : shcrStInvPausedQ S b n s gq stVal) (hgq : (BitCodec.encode gq).length ≤ n)
    (hx2 : (BitCodec.encode x2).length ≤ ramWireMin) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) (shcrWitnessProg tb? sIdx S b)
      (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWResume < 80))
      (min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 12)
      (shcrCallDepth b) [stVal, bytesPairToFVal x2] (shcrWResume gq s x2) (shcrWResumeCost b n (n + 2 ^ 18))
      (fun res retVal => ∃ stVal' aVal aBits, retVal = .tagged 0 (.tuple [stVal', aVal]) ∧
        shcrStInv2 S b n res.2 stVal' ∧ ShortAnsAt (keyIndSpec S) (fun _ => n) gq res.1 ∧
        encode keyIndRespSchema aVal = some aBits ∧
        BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, res.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
        (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits) := by
  have hWF := shcrWitnessProg_wf hw tb? sIdx S b hQ; have hFit := shcr_fit_res hFit0
  rcases s with ⟨st, mOn, mOff⟩; dsimp only [shcrStInvPausedQ] at hInv
  have hmOnLt := hInv.1; have hmOff := hInv.2.1; have hPF := hInv.2.2.2.1
  rcases hInv.2.2.1 with ⟨pData, hPaused⟩
  have hPair := shcrCoreInv_pairVmSmall (Nat.le_of_lt hmOnLt) hmOff hInv.2.2.2.2
  rcases hInv.2.2.2.2 with ⟨t, hC⟩; have hStEq := hC.1; subst hStEq
  have hVM := hC.2.1; have hRU := hC.2.2.1; have hVm := hC.2.2.2; set vs := st.toVM t
  have hSt := ShcrPartnerRoHelpers.ShcrVMInv.toStruct hVM
  have hArg1 := fvalSmall_bytesPair_of_encode (fvalSmallLike_shcr (shcrBInit b n) (shcrMaxB n)) (ramWireMin_div9_le_shcrMaxB n) hx2
  have hPairDiv := bytesPair_div9_of_encode_le hx2
  have hx21 := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hPairDiv.1 (2 ^ 16)) 32) (ramWireMin_div9_plus_le_nIO n)
  have hx22 := Nat.le_trans hPairDiv.2 (ramWireMin_div9_le_nIO n)
  have hSzLe : mOff + (mOn + 1) ≤ min b.q_ro b.q_total + min b.q_on b.q_total + 1 := Nat.le_trans (Nat.add_le_add hmOff hmOnLt) (Nat.le_succ _)
  have hTreeH : vs.roTree.height ≤ shcrHMax b := avl_height_le_log vs.roTree hSt.roWf (Nat.le_trans hSt.roSize hSzLe)
  refine funCallOk_of_evalOk_zero (H := shcrHMax b) (post := wResumePausedPost S b n gq)
    (prog_idx_lt (Nat.le_of_sub_eq_zero rfl)) (shcrWitnessProg_get_77 tb? sIdx S b) (by decide) hWF rfl
    (fin2_cases ⟨fun _ => hPair, fun h => (by cases h)⟩ ⟨fun h => (by cases h), fun _ => ⟨hArg1, fun _ h => (by cases h)⟩⟩)
    (shcrHMax_add_9_le_callDepth b) hFit ?_ (fun _ _ _ h => h)
  have hFuelIn : (mOn + 1) + 2 * Nat.log2 (mOff + (mOn + 1) + 1) + 9 ≤
      min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 11 :=
    nat_add_le_add3 hmOnLt (Nat.mul_le_mul_left 2 (nat_log2_mono (Nat.add_le_add_right hSzLe 1))) (Nat.le_of_sub_eq_zero rfl)
  dsimp only [wResumeFn, seqList]
  refine evalOk_peel_exists (pb_wResume_pre rfl rfl) fun ea hea => ?_
  refine evalOk_shcrInner_call2
    (Q := fun res v c => InnerValRet (10 * (mOn + 1) + 5)
      ((10 * (mOn + 1) + 5) * 64 + 200 * (vs.roTree.height + 1) + 120 * (mOn + 1) + 670)
      ((10 * (mOn + 1) + 5) * 64 + (4 * (vs.roTree.height + 1) + 8 * (mOn + 1) + 25) * (n + 2 ^ 18) + 160)
      ((10 * (mOn + 1) + 5) * 64 + 140 * (vs.roTree.height + 1) + 120 * (mOn + 1) + 25 * (n + 2 ^ 18) + 720)
      (fun v => ∃ vSt, v = .tagged 0 (.tuple [vSt, keyIndRespToFVal res.1]) ∧
        shcrStInv2 S b n (res.2, mOn + 1, mOff) (.tuple [vSt, .tuple [.nat (mOn + 1), .nat mOff]])) v c)
    hw hQ hWF (shcrFProg_get_resume tb? sIdx S b) (Nat.le_of_sub_eq_zero rfl) (by decide) rfl
    hea.1 hea.2.1 hVm ⟨hArg1, fun _ h => (by cases h)⟩ hFit
    (eval_resumeFn_paused (handlesPrimOracle_with fun _ _ _ _ => ({ q := 1 } : FCost)) primCostBounded_zero tb? sIdx S b hFuelIn vs hSt hRU hPF hPaused x2)
    (eval_resumeFn_paused handlesPrimOracle_zero_restrict primCostBounded_zero tb? sIdx S b hFuelIn vs hSt hRU hPF hPaused x2)
    (fun _ _ _ h => by
      rcases h.2 with ⟨_, _, hR⟩; have hB := (and12_last hR emitShort_emitPrimShort hVM hx21 hx22).2.2.1
      rw [primUnitStep_zero] at hB; exact Nat.le_trans hB (wLinear_slim_ok hmOnLt hTreeH (Nat.le_of_sub_eq_zero rfl)))
    (fun res e0 c0 _ h1 h2 _ h70 _ _ => by
      rcases h1 with ⟨t1, hL⟩; rcases h2 with ⟨_, _, hR⟩
      have hLp := and13_pick hL; have hRp := and13_pick1_13 hR
      have hInvR := hRp.2 emitShort_emitPrimShort hVM hx21 hx22
      exact ⟨⟨hLp.2.2, primUnitStep_zero _ ▸ hInvR.2.2.1, primUnitBulk_zero _ ▸ hInvR.2.2.2.1, primUnitHeap_zero _ ▸ hInvR.2.2.2.2⟩,
        _, hLp.1.1, hmOnLt, hmOff, hLp.2.1, t1, rfl,
        shcrVMInv_of_struct_eq_fval hLp.1.2.1 hInvR.1 (fval_tagged_tuple2_fst_eq (hLp.1.1.symm.trans hRp.1)), hLp.1.2.2,
        fvalVmState_reset_of_struct (b := b) hS (Nat.add_le_add_right hmOnLt 1) hmOff hLp.1.2.1 (fvalRet_tagged0_tuple2_vm hLp.1.1 (h70 rfl)).1⟩)
    (c2 := fun res => pure (guardResp res.1, (res.2, mOn + 1, mOff)))
    (by dsimp only [shcrWResume]; rw [toPure_toVM, simulateQ_map, map_eq_bind_pure_comp]; rfl) fun res vRet c0 hRet0 => ?_
  rcases hRet0.hVal with ⟨vSt, hV0, hStInv⟩
  refine evalOk_tagged0_guard_repack 6 7 8 9 (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 1 ≤ 12) (Nat.le_add_left 12 _))
    (by rw [Function.update_self, hV0]) (by rw [Function.update_of_ne (by decide : (4 : Nat) ≠ 6)]; exact hea.2.2.1)
    (by rw [Function.update_of_ne (by decide : (5 : Nat) ≠ 6)]; exact hea.2.2.2)
    (fun _ h2 h4 h5 h10 => pb_repack_tagged_on (by decide) (by decide) (by decide) (by decide) h2 h4 h5 h10)
    fun e3 c2 he30 hc2s hc2b hc2q hc2h => ?_
  have hGP := guardResp_post_pack hn hgq res.1; have hC := hRet0.cost
  exact ⟨wResumePaused_wrap2_cost_ok hmOnLt hTreeH hC.hq hC.hs hC.hb hC.hh hc2s hc2b hc2q hc2h,
    _, keyIndRespToFVal (guardResp res.1), BitCodec.encode (guardResp res.1), he30, hStInv,
    hGP.1, hGP.2.1, hGP.2.2.1, hGP.2.2.2⟩

private theorem costLe_wHandle_short {S : Setup} {b : QueryBudget} {n s h : Nat} {gq : KeyIndQuery S}
    (hs1 : s ≤ 1500) (hh1 : h ≤ 1700) (hs2 : s ≤ 400) (hh2 : h ≤ 350) :
    costLe (addQCost n { steps := s, bulk := 0, q := 0, heap := h }) (shcrWHandleCost b n (n + 2 ^ 18) gq) := by
  cases hRo : isRoQuery gq <;> simp only [shcrWHandleCost, hRo, Bool.false_eq_true, ↓reduceIte]
  · exact costLe_addQCost_zero (Nat.le_trans hs1 (Nat.le_add_left _ _)) (Nat.le_trans hh1 (Nat.le_add_left _ _))
  · exact costLe_addQCost_zero (Nat.le_trans hs2 (Nat.le_add_left _ _)) (Nat.le_trans hh2 (Nat.le_add_left _ _))

private theorem wHandle1_cap_short_ok {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    {n fuel : Nat} {e : FEnv} {s : ShcrWSt S} {stVal : FVal} {gq : KeyIndQuery S}
    {comp : OracleComp (unifSpec + MainSecurity.specAnsAt primSpec primAnsBudget) ((KeyIndResponse × ShcrWSt S) ⊕ (Bytes × ShcrWSt S))}
    (hComp : pure (.inl (.noneResp, s)) = comp) (hn : ramWireMin ≤ n) (hgq : (BitCodec.encode gq).length ≤ n)
    (hInv : shcrStInv1 S b n s stVal) (he0 : e 0 = stVal) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
      (.seq (.constUnit 8) (.seq (.mkTag 8 0 8) (.seq (.mkTuple 9 [0, 8]) (.mkTag 0 0 9)))) e comp
      (fun a e' c => wHandle1Post S b n gq a e' ({ steps := 11, heap := 10 } + c)) := by
  refine (evalOk_of_pureBlock_0 (pb_wHandle1_short_post he0) fun e3 he30 => ?_).conseq hComp fun _ _ _ h => h
  have hGP := guardResp_post_pack hn hgq .noneResp
  exact ⟨costLe_wHandle_short (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl),
    _, keyIndRespToFVal .noneResp, BitCodec.encode KeyIndResponse.noneResp, he30, hInv, hGP.1, hGP.2.1, hGP.2.2.1, hGP.2.2.2⟩

private theorem wHandle2_cap_short_ok {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    {n fuel : Nat} {e : FEnv} {s : ShcrWSt S} {stVal : FVal} {gq : KeyIndQuery S}
    {comp : OracleComp (unifSpec + MainSecurity.specAnsAt primSpec primAnsBudget) (KeyIndResponse × ShcrWSt S)}
    (hComp : pure (.noneResp, s) = comp) (hn : ramWireMin ≤ n) (hgq : (BitCodec.encode gq).length ≤ n)
    (hInv : shcrStInv2 S b n s stVal) (he0 : e 0 = stVal) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero) (shcrWitnessProg tb? sIdx S b) fuel
      (.seq (.constUnit 8) (.seq (.mkTag 8 0 8) (.mkTuple 0 [0, 8]))) e comp
      (fun a e' c => wHandle2Post S b n gq a e' ({ steps := 11, heap := 10 } + c)) := by
  refine (evalOk_of_pureBlock_0 (pb_wHandle2_short_post he0) fun e3 he30 => ?_).conseq hComp fun _ _ _ h => h
  have hGP := guardResp_post_pack hn hgq .noneResp
  exact ⟨costLe_wHandle_short (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl),
    _, keyIndRespToFVal .noneResp, BitCodec.encode KeyIndResponse.noneResp, he30, hInv, hGP.1, hGP.2.1, hGP.2.2.1, hGP.2.2.2⟩

theorem wHandle1_funCallOk {w n : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hn : ramWireMin ≤ n) (hQ : Fits w (b.q_total + 1))
    (hFit0 : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w)
    (s : ShcrWSt S) (stVal : FVal) (gq : KeyIndQuery S)
    (hInv : shcrStInv1 S b n s stVal) (hgq : (BitCodec.encode gq).length ≤ n)
    {post : (KeyIndResponse × ShcrWSt S) ⊕ (Bytes × ShcrWSt S) → FVal → Prop}
    (hPostInl : ∀ ans s' retVal,
      (∃ stVal' aVal aBits, retVal = .tagged 0 (.tuple [stVal', aVal]) ∧
        shcrStInv1 S b n s' stVal' ∧ ShortAnsAt (keyIndSpec S) (fun _ => n) gq ans ∧
        encode keyIndRespSchema aVal = some aBits ∧
        BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, ans⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
        (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits) → post (.inl (ans, s')) retVal)
    (hPostInr : ∀ ch s' retVal,
      (∃ tag stVal' chVal, tag ≠ 0 ∧ retVal = .tagged tag (.tuple [stVal', chVal]) ∧
        shcrStInvPausedQ S b n s' gq stVal' ∧ encode shcrChSchema chVal = some (BitCodec.encode ch) ∧
        (BitCodec.encode ch).length ≤ shcrChMaxBits n) → post (.inr (ch, s')) retVal) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) (shcrWitnessProg tb? sIdx S b)
      (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWHandle1 < 80))
      (min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 14)
      (shcrCallDepth b) [stVal, keyIndQueryToFVal gq] (shcrWHandle1 tb? sIdx S b s gq)
      (shcrWHandleCost b n (n + 2 ^ 18) gq) post := by
  have hWF := shcrWitnessProg_wf hw tb? sIdx S b hQ; have hFit := shcr_fit_handle hFit0 gq
  rcases s with ⟨st, mOn, mOff⟩; have hInv0 := hInv; dsimp only [shcrStInv1] at hInv
  have hmOn := hInv.1; have hmOff := hInv.2.1; have hNone := hInv.2.2.1
  have hPair := shcrCoreInv_pairVmSmall hmOn hmOff hInv.2.2.2
  rcases hInv.2.2.2 with ⟨t, hC⟩; have hStEq := hC.1; subst hStEq
  have hVM := hC.2.1; have hRU := hC.2.2.1; have hVm := hC.2.2.2; set vs := st.toVM t
  have hSt := ShcrPartnerRoHelpers.ShcrVMInv.toStruct hVM
  have hArg1 := fvalSmall_keyIndQuery_of_encode (fvalSmallLike_shcr (shcrBInit b n) (shcrMaxB n)) hS (Nat.le_max_left _ _) (Nat.le_max_right _ _) hgq
  have hQBytes := queryBytesLe_of_encode_le (Nat.le_trans hgq (Nat.le_add_right n (2 ^ 18)))
  have hSzLe : mOff + mOn ≤ min b.q_ro b.q_total + min b.q_on b.q_total + 1 := Nat.le_trans (Nat.add_le_add hmOff hmOn) (Nat.le_succ _)
  have hTreeH : vs.roTree.height ≤ shcrHMax b := avl_height_le_log vs.roTree hSt.roWf (Nat.le_trans hSt.roSize hSzLe)
  have hLogLe2 := nat_log2_mono (Nat.add_le_add_right hSzLe 1)
  have hFuel1 : 1 ≤ min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 14 :=
    Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 1 ≤ 14) (Nat.le_add_left 14 _)
  refine funCallOk_of_evalOk_zero (H := shcrHMax b) (post := wHandle1Post S b n gq)
    (prog_idx_lt (Nat.le_of_sub_eq_zero rfl)) (shcrWitnessProg_get_75 tb? sIdx S b) (by decide) hWF rfl
    (fin2_cases ⟨fun _ => hPair, fun h => (by cases h)⟩ ⟨fun h => (by cases h), fun _ => ⟨hArg1, keyIndQuery_tag9_bytes gq⟩⟩)
    (shcrHMax_add_9_le_callDepth b) hFit ?_
    (fun res e' _ h => ⟨h.1, Sum.casesOn (motive := fun r => wHandle1PostBody S b n gq r (e' 0) → post r (e' 0))
      res (fun p h2 => hPostInl p.1 p.2 (e' 0) h2) (fun p h2 => hPostInr p.1 p.2 (e' 0) h2) h.2⟩)
  dsimp only [wHandle1Fn, seqList]
  refine evalOk_wHandle_dispatch ?_ ?_ ?_ ?_
  · intro hRo hCap eb heb2 heb1 heb3 heb4 heb5
    have hFuelIn : (if isRoQuery gq then 2 * Nat.log2 (mOff + mOn + 1) + 7 else mOn + 2 * Nat.log2 (mOff + mOn + 1) + 11) ≤
        min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 13 := by
      rw [hRo]; exact nat_add_le_add3 hmOn (Nat.mul_le_mul_left 2 hLogLe2) (Nat.le_of_sub_eq_zero rfl)
    refine evalOk_shcrInner_call2
      (Q := fun out v c => InnerValRet (18 * mOn + 11)
        ((18 * mOn + 11) * 64 + 200 * (vs.roTree.height + 1) + 310 * mOn + 1260)
        ((18 * mOn + 11) * 64 + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * (n + 2 ^ 18) + 550)
        ((18 * mOn + 11) * 64 + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * (n + 2 ^ 18) + 1510)
        (fun v => Sum.elim
          (fun p => ∃ vSt, v = .tagged 0 (.tuple [vSt, keyIndRespToFVal p.1]) ∧
            shcrStInv1 S b n (p.2, mOn + 1, mOff) (.tuple [vSt, .tuple [.nat (mOn + 1), .nat mOff]]))
          (fun p => ∃ vSt, v = .tagged 1 (.tuple [vSt, .bytes p.1]) ∧
            shcrStInvPausedQ S b n (p.2, mOn, mOff) gq (.tuple [vSt, .tuple [.nat mOn, .nat mOff]]) ∧
            p.1.length ≤ shcrMaxB n) out) v c)
      hw hQ hWF (shcrFProg_get_handle1 tb? sIdx S b) (Nat.le_of_sub_eq_zero rfl) (by decide) rfl
      heb2 heb1 hVm ⟨hArg1, keyIndQuery_tag9_bytes gq⟩ hFit
      (eval_handle1Fn (handlesPrimOracle_with fun _ _ _ _ => ({ q := 1 } : FCost)) primCostBounded_zero tb? sIdx S b vs hSt hRU gq hFuelIn)
      (eval_handle1Fn handlesPrimOracle_zero_restrict primCostBounded_zero tb? sIdx S b vs hSt hRU gq hFuelIn)
      (fun _ _ _ h => by
        rcases h.2 with ⟨_, _, hR⟩
        have hB := ((and13_last hR emitShort_emitPrimShort hVM hQBytes).2.2.2.2 hRo).1
        rw [primUnitStep_zero] at hB; rw [shcrWHandleCost_on_steps hRo]
        exact Nat.le_trans hB (wLinear_slim_ok hmOn hTreeH (Nat.le_of_sub_eq_zero rfl)))
      (fun out e0 c0 _ h1 h2 h68 _ _ _ => by
        rcases h1 with ⟨t1, hL⟩; rcases h2 with ⟨_, _, hR⟩
        have hLp := and14_pick hL; have hRp := and14_pick1_14 hR
        have hIF := hRp.2 emitShort_emitPrimShort hVM hQBytes; have hCostOn := hIF.2.2.2.2 hRo
        have hSt1' := shcrVMStructInv_ite_false hRo hLp.1.1.2; have hVM2' := shcrVMInv_ite_false hRo hIF.1
        refine ⟨⟨hLp.2.2.2 hRo, primUnitStep_zero _ ▸ hCostOn.1, primUnitBulk_zero _ ▸ hCostOn.2.1, primUnitHeap_zero _ ▸ hCostOn.2.2⟩, ?_⟩
        cases out with
        | inl p =>
            exact ⟨_, hLp.1.1.1, hCap, hmOff, (hLp.2.1.1 p.1 p.2 rfl).1.trans hNone, t1, rfl,
              shcrVMInv_of_struct_eq_fval hSt1' hVM2' (fval_tagged_eq_inl_sum hLp.1.1.1 hRp.1), hLp.1.2.1,
              fvalVmState_reset_of_struct (b := b) (mOn := mOn + 1) hS (Nat.add_le_add_right hmOn 1) hmOff hSt1'
                (fvalRet_tagged_tuple2_vm hLp.1.1.1 (h68 rfl)).1⟩
        | inr p =>
            have hRP := fvalRet_tagged_tuple2_vm hLp.1.1.1 (h68 rfl)
            rcases hLp.2.1.2 p.1 p.2 rfl with ⟨pData, hPau⟩
            exact ⟨_, hLp.1.1.1, ⟨hCap, hmOff, ⟨pData, hPau.1⟩, hLp.1.2.2 hNone, t1, rfl,
              shcrVMInv_of_struct_eq_fval hSt1' hVM2' (fval_tagged_eq_inr_sum hLp.1.1.1 hRp.1), hLp.1.2.1,
              fvalVmState_reset_of_struct (b := b) hS (Nat.add_le_add_right hmOn 1) hmOff hSt1' hRP.1⟩, hRP.2⟩)
      (shcrWHandle1_on_eq hRo hCap) fun out vRet c0 hRet0 => ?_
    have hC := hRet0.cost
    cases out with
    | inl p =>
        rcases hRet0.hVal with ⟨vSt, hV0, hStInv⟩
        refine evalOk_tagged0_guard_repack 9 6 7 8 hFuel1 (by rw [Function.update_self, hV0])
          (by rw [Function.update_of_ne (by decide : (4 : Nat) ≠ 9)]; exact heb4)
          (by rw [Function.update_of_ne (by decide : (5 : Nat) ≠ 9)]; exact heb5)
          (fun _ h2 h4 h5 h10 => pb_repack_tagged_on (by decide) (by decide) (by decide) (by decide) h2 h4 h5 h10)
          fun e3 c2 he30 hc2s hc2b hc2q hc2h => ?_
        have hGP := guardResp_post_pack hn hgq p.1
        exact ⟨wHandle_on_wrap2_cost_ok hRo hmOn hTreeH hC.hq hC.hs hC.hb hC.hh hc2s hc2b hc2q hc2h
            (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl),
          _, keyIndRespToFVal (guardResp p.1), BitCodec.encode (guardResp p.1), he30, hStInv,
          hGP.1, hGP.2.1, hGP.2.2.1, hGP.2.2.2⟩
    | inr p =>
        rcases hRet0.hVal with ⟨vSt, hV0, hStInv, hPkLen⟩
        have he19 : Function.update eb 9 vRet 9 = .tagged 1 (.tuple [vSt, .bytes p.1]) := by rw [Function.update_self, hV0]
        refine evalOk_peel_exists (pb_tag0 (by decide : (6 : Nat) ≠ 7) he19) fun ec hec => ?_
        apply EvalOk.ifTrue_false hec.1
        have he13 : Function.update eb 9 vRet 3 = .tuple [.nat mOn, .nat mOff] := by
          rw [Function.update_of_ne (by decide : (3 : Nat) ≠ 9)]; exact heb3
        refine evalOk_of_pureBlock_0 (pb_wHandle1_inr_post ((hec.2 9 (by decide) (by decide) (by decide)).trans he19)
          ((hec.2 3 (by decide) (by decide) (by decide)).trans he13)) fun e3 he30 => ?_
        exact ⟨wHandle_on_wrap1_cost_ok hRo hmOn hTreeH hC.hq hC.hs hC.hb hC.hh,
          1, _, .bytes p.1, Nat.succ_ne_zero 0, he30, hStInv, encode_shcrCh p.1, bitCodec_bytes_le_shcrChMaxBits hPkLen⟩
  · intro hRo hCap eb heb0
    exact wHandle1_cap_short_ok (by dsimp only [shcrWHandle1]; simp only [hRo, hCap, Bool.false_eq_true, ↓reduceIte, simulateQ_pure]) hn hgq hInv0 heb0
  · intro hRo hCap eb heb2 heb1 _ heb4 heb5
    have hFuelIn : (if isRoQuery gq then 2 * Nat.log2 (mOff + mOn + 1) + 7 else mOn + 2 * Nat.log2 (mOff + mOn + 1) + 11) ≤
        min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 13 := by
      rw [hRo]; exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left 2 hLogLe2) (Nat.le_add_left _ _)) (Nat.le_of_sub_eq_zero rfl)
    refine evalOk_shcrInner_call2
      (Q := fun out v c => InnerValRet 0 (200 * (vs.roTree.height + 1) + 180)
        (4 * (vs.roTree.height + 1) * (n + 2 ^ 18) + 20) (140 * (vs.roTree.height + 1) + 185)
        (fun v => ∃ r st' vSt, out = .inl (r, st') ∧ v = .tagged 0 (.tuple [vSt, keyIndRespToFVal r]) ∧
          shcrStInv1 S b n (st', mOn, mOff + 1) (.tuple [vSt, .tuple [.nat mOn, .nat (mOff + 1)]])) v c)
      hw hQ hWF (shcrFProg_get_handle1 tb? sIdx S b) (Nat.le_of_sub_eq_zero rfl) (by decide) rfl
      heb2 heb1 hVm ⟨hArg1, keyIndQuery_tag9_bytes gq⟩ hFit
      (eval_handle1Fn (handlesPrimOracle_with fun _ _ _ _ => ({ q := 1 } : FCost)) primCostBounded_zero tb? sIdx S b vs hSt hRU gq hFuelIn)
      (eval_handle1Fn handlesPrimOracle_zero_restrict primCostBounded_zero tb? sIdx S b vs hSt hRU gq hFuelIn)
      (fun _ _ _ h => by
        rcases h.2 with ⟨_, _, hR⟩; rw [shcrWHandleCost_ro_steps hRo]
        exact Nat.le_trans ((and13_last hR emitShort_emitPrimShort hVM hQBytes).2.2.2.1 hRo).1
          (Nat.add_le_add (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hTreeH 1)) (Nat.le_of_sub_eq_zero rfl)))
      (fun out e0 c0 hMem h1 h2 h68 _ _ _ => by
        rcases isRoQuery_handle1_inl hRo (by rwa [toPure_toVM] at hMem) with ⟨r, st', rfl⟩
        rcases h1 with ⟨t1, hL⟩; rcases h2 with ⟨_, _, hR⟩
        have hLp := and14_pick hL; have hRp := and14_pick1_14 hR
        have hIF := hRp.2 emitShort_emitPrimShort hVM hQBytes; have hCostRo := hIF.2.2.2.1 hRo
        have hSt1' := shcrVMStructInv_ite_true hRo hLp.1.1.2
        exact ⟨⟨Nat.le_of_eq (hLp.2.2.1 hRo), hCostRo.1, hCostRo.2.1, hCostRo.2.2⟩,
          r, st', _, rfl, hLp.1.1.1, hmOn, hCap, (hLp.2.1.1 r st' rfl).1.trans hNone, t1, rfl,
          shcrVMInv_of_struct_eq_fval hSt1' (shcrVMInv_ite_true hRo hIF.1) (fval_tagged_eq_inl_sum hLp.1.1.1 hRp.1), hLp.1.2.1,
          fvalVmState_reset_of_struct (b := b) (mOn := mOn) hS (Nat.le_trans hmOn (Nat.le_succ _)) hCap hSt1'
            (fvalRet_tagged_tuple2_vm hLp.1.1.1 (h68 rfl)).1⟩)
      (shcrWHandle1_ro_eq hRo hCap) fun out vRet c0 hRet0 => ?_
    rcases hRet0.hVal with ⟨r, st', vSt, rfl, hV0, hStInv⟩; have hC := hRet0.cost
    refine evalOk_peel_exists (pb_unpack_tagged (by decide : (9 : Nat) ≠ 2) (by rw [Function.update_self, hV0])) fun ec hec => ?_
    refine evalOk_guardResp_repack hFuel1 hec.1
      ((hec.2.2 4 (by decide) (by decide) (by decide)).trans (by rw [Function.update_of_ne (by decide : (4 : Nat) ≠ 9)]; exact heb4))
      ((hec.2.2 5 (by decide) (by decide) (by decide)).trans (by rw [Function.update_of_ne (by decide : (5 : Nat) ≠ 9)]; exact heb5))
      hec.2.1 (fun _ h2 h4 h5 h10 => pb_wHandle1_repack_ro h2 h4 h5 h10) fun e3 c2 he30 hc2s hc2b hc2q hc2h => ?_
    have hGP := guardResp_post_pack hn hgq r
    exact ⟨wHandle_ro_wrap2_cost_ok hRo hTreeH (Nat.eq_zero_of_le_zero hC.hq) hC.hs hC.hb hC.hh hc2s hc2b hc2q hc2h
        (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl),
      _, keyIndRespToFVal (guardResp r), BitCodec.encode (guardResp r), he30, hStInv,
      hGP.1, hGP.2.1, hGP.2.2.1, hGP.2.2.2⟩
  · intro hRo hCap eb heb0
    exact wHandle1_cap_short_ok (by dsimp only [shcrWHandle1]; simp only [hRo, hCap, ↓reduceIte, simulateQ_pure]) hn hgq hInv0 heb0

theorem wHandle2_funCallOk {w n : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hn : ramWireMin ≤ n) (hQ : Fits w (b.q_total + 1))
    (hFit0 : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w)
    (s : ShcrWSt S) (stVal : FVal) (gq : KeyIndQuery S)
    (hInv : shcrStInv2 S b n s stVal) (hgq : (BitCodec.encode gq).length ≤ n) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) (shcrWitnessProg tb? sIdx S b)
      (prog_idx_lt (Nat.le_of_sub_eq_zero rfl : idWHandle2 < 80))
      (min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 14)
      (shcrCallDepth b) [stVal, keyIndQueryToFVal gq] (shcrWHandle2 tb? sIdx S b s gq)
      (shcrWHandleCost b n (n + 2 ^ 18) gq)
      (fun res retVal => ∃ stVal' aVal aBits, retVal = .tuple [stVal', aVal] ∧
        shcrStInv2 S b n res.2 stVal' ∧ ShortAnsAt (keyIndSpec S) (fun _ => n) gq res.1 ∧
        encode keyIndRespSchema aVal = some aBits ∧
        BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, res.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
        (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits) := by
  have hWF := shcrWitnessProg_wf hw tb? sIdx S b hQ; have hFit := shcr_fit_handle hFit0 gq
  rcases s with ⟨st, mOn, mOff⟩; have hInv0 := hInv; dsimp only [shcrStInv2] at hInv
  have hmOn := hInv.1; have hmOff := hInv.2.1; have hNone := hInv.2.2.1
  have hPair := shcrCoreInv_pairVmSmall hmOn hmOff hInv.2.2.2
  rcases hInv.2.2.2 with ⟨t, hC⟩; have hStEq := hC.1; subst hStEq
  have hVM := hC.2.1; have hRU := hC.2.2.1; have hVm := hC.2.2.2; set vs := st.toVM t
  have hSt := ShcrPartnerRoHelpers.ShcrVMInv.toStruct hVM
  have hArg1 := fvalSmall_keyIndQuery_of_encode (fvalSmallLike_shcr (shcrBInit b n) (shcrMaxB n)) hS (Nat.le_max_left _ _) (Nat.le_max_right _ _) hgq
  have hQBytes := queryBytesLe_of_encode_le (Nat.le_trans hgq (Nat.le_add_right n (2 ^ 18)))
  have hSzLe : mOff + (mOn + 1) ≤ min b.q_ro b.q_total + min b.q_on b.q_total + 1 := by
    rw [← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.add_le_add hmOff hmOn) 1
  have hTreeH : vs.roTree.height ≤ shcrHMax b := avl_height_le_log vs.roTree hSt.roWf (Nat.le_trans hSt.roSize hSzLe)
  have hLogLe2 := nat_log2_mono (Nat.add_le_add_right hSzLe 1)
  have hFuel1 : 1 ≤ min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 14 :=
    Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 1 ≤ 14) (Nat.le_add_left 14 _)
  refine funCallOk_of_evalOk_zero (H := shcrHMax b) (post := wHandle2Post S b n gq)
    (prog_idx_lt (Nat.le_of_sub_eq_zero rfl)) (shcrWitnessProg_get_78 tb? sIdx S b) (by decide) hWF rfl
    (fin2_cases ⟨fun _ => hPair, fun h => (by cases h)⟩ ⟨fun h => (by cases h), fun _ => ⟨hArg1, keyIndQuery_tag9_bytes gq⟩⟩)
    (shcrHMax_add_9_le_callDepth b) hFit ?_ (fun _ _ _ h => h)
  dsimp only [wHandle2Fn, seqList]
  refine evalOk_wHandle_dispatch ?_ ?_ ?_ ?_
  · intro hRo hCap eb heb2 heb1 _ heb4 heb5
    have hFuelIn : (if isRoQuery gq then 2 * Nat.log2 (mOff + (mOn + 1) + 1) + 7 else (mOn + 1) + 2 * Nat.log2 (mOff + (mOn + 1) + 1) + 11) ≤
        min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 13 := by
      rw [hRo]; exact nat_add_le_add3 hCap (Nat.mul_le_mul_left 2 hLogLe2) (Nat.le_of_sub_eq_zero rfl)
    refine evalOk_shcrInner_call2
      (Q := fun res v c => InnerValRet (18 * (mOn + 1) + 11)
        ((18 * (mOn + 1) + 11) * 64 + 200 * (vs.roTree.height + 1) + 310 * (mOn + 1) + 1265)
        ((18 * (mOn + 1) + 11) * 64 + (4 * (vs.roTree.height + 1) + 15 * (mOn + 1) + 30) * (n + 2 ^ 18) + 550)
        ((18 * (mOn + 1) + 11) * 64 + 140 * (vs.roTree.height + 1) + 330 * (mOn + 1) + 30 * (n + 2 ^ 18) + 1510)
        (fun v => ∃ vSt, v = .tuple [vSt, keyIndRespToFVal res.1] ∧
          shcrStInv2 S b n (res.2, mOn + 1, mOff) (.tuple [vSt, .tuple [.nat (mOn + 1), .nat mOff]])) v c)
      hw hQ hWF (shcrFProg_get_handle2 tb? sIdx S b) (Nat.le_of_sub_eq_zero rfl) (by decide) rfl
      heb2 heb1 hVm ⟨hArg1, keyIndQuery_tag9_bytes gq⟩ hFit
      (eval_handle2Fn (handlesPrimOracle_with fun _ _ _ _ => ({ q := 1 } : FCost)) primCostBounded_zero tb? sIdx S b vs hSt hRU gq hFuelIn)
      (eval_handle2Fn handlesPrimOracle_zero_restrict primCostBounded_zero tb? sIdx S b vs hSt hRU gq hFuelIn)
      (fun _ _ _ h => by
        rcases h.2 with ⟨_, _, hR⟩
        have hB := ((and13_last hR emitShort_emitPrimShort hVM hQBytes).2.2.2 hRo).1
        rw [primUnitStep_zero] at hB; rw [shcrWHandleCost_on_steps hRo]
        exact Nat.le_trans hB (wLinear_slim_ok hCap hTreeH (Nat.le_of_sub_eq_zero rfl)))
      (fun res e0 c0 _ h1 h2 _ _ h71 _ => by
        rcases h1 with ⟨t1, hL⟩; rcases h2 with ⟨_, _, hR⟩
        have hLp := and14_pick hL; have hRp := and14_pick1_14 hR
        have hIF := hRp.2 emitShort_emitPrimShort hVM hQBytes; have hCostOn := hIF.2.2.2 hRo
        have hSt1' := shcrVMStructInv_ite_false hRo hLp.1.1.2
        exact ⟨⟨hLp.2.2.2 hRo, primUnitStep_zero _ ▸ hCostOn.1, primUnitBulk_zero _ ▸ hCostOn.2.1, primUnitHeap_zero _ ▸ hCostOn.2.2⟩,
          _, hLp.1.1.1, hCap, hmOff, hLp.2.1.1.trans hNone, t1, rfl,
          shcrVMInv_of_struct_eq_fval hSt1' (shcrVMInv_ite_false hRo hIF.1) (fval_tuple2_fst_eq (hLp.1.1.1.symm.trans hRp.1)), hLp.1.2.1,
          fvalVmState_reset_of_struct (b := b) (mOn := mOn + 1 + 1) hS (Nat.add_le_add_right hCap 1) hmOff hSt1'
            (fvalRet_tuple2_vm hLp.1.1.1 (h71 rfl)).1⟩)
      (shcrWHandle2_on_eq hRo hCap) fun res vRet c0 hRet0 => ?_
    rcases hRet0.hVal with ⟨vSt, hV0, hStInv⟩; have hC := hRet0.cost
    refine evalOk_handle2_guard_repack hFuel1 (by rw [Function.update_self, hV0])
      (by rw [Function.update_of_ne (by decide : (4 : Nat) ≠ 9)]; exact heb4)
      (by rw [Function.update_of_ne (by decide : (5 : Nat) ≠ 9)]; exact heb5)
      (fun _ h2 h4 h5 h10 => pb_wHandle2_repack_on h2 h4 h5 h10) fun e3 c2 he30 hc2s hc2b hc2q hc2h => ?_
    have hGP := guardResp_post_pack hn hgq res.1
    exact ⟨wHandle_on_wrap2_cost_ok hRo hCap hTreeH hC.hq hC.hs hC.hb hC.hh hc2s hc2b hc2q hc2h
        (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl),
      _, keyIndRespToFVal (guardResp res.1), BitCodec.encode (guardResp res.1), he30, hStInv,
      hGP.1, hGP.2.1, hGP.2.2.1, hGP.2.2.2⟩
  · intro hRo hCap eb heb0
    exact wHandle2_cap_short_ok (by dsimp only [shcrWHandle2]; simp only [hRo, hCap, Bool.false_eq_true, ↓reduceIte, simulateQ_pure]) hn hgq hInv0 heb0
  · intro hRo hCap eb heb2 heb1 _ heb4 heb5
    have hFuelIn : (if isRoQuery gq then 2 * Nat.log2 (mOff + (mOn + 1) + 1) + 7 else (mOn + 1) + 2 * Nat.log2 (mOff + (mOn + 1) + 1) + 11) ≤
        min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 13 := by
      rw [hRo]; exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left 2 hLogLe2) (Nat.le_add_left _ _)) (Nat.le_of_sub_eq_zero rfl)
    refine evalOk_shcrInner_call2
      (Q := fun res v c => InnerValRet 0 (200 * (vs.roTree.height + 1) + 185)
        (4 * (vs.roTree.height + 1) * (n + 2 ^ 18) + 20) (140 * (vs.roTree.height + 1) + 185)
        (fun v => ∃ vSt, v = .tuple [vSt, keyIndRespToFVal res.1] ∧
          shcrStInv2 S b n (res.2, mOn, mOff + 1) (.tuple [vSt, .tuple [.nat mOn, .nat (mOff + 1)]])) v c)
      hw hQ hWF (shcrFProg_get_handle2 tb? sIdx S b) (Nat.le_of_sub_eq_zero rfl) (by decide) rfl
      heb2 heb1 hVm ⟨hArg1, keyIndQuery_tag9_bytes gq⟩ hFit
      (eval_handle2Fn (handlesPrimOracle_with fun _ _ _ _ => ({ q := 1 } : FCost)) primCostBounded_zero tb? sIdx S b vs hSt hRU gq hFuelIn)
      (eval_handle2Fn handlesPrimOracle_zero_restrict primCostBounded_zero tb? sIdx S b vs hSt hRU gq hFuelIn)
      (fun _ _ _ h => by
        rcases h.2 with ⟨_, _, hR⟩; rw [shcrWHandleCost_ro_steps hRo]
        exact Nat.le_trans ((and13_last hR emitShort_emitPrimShort hVM hQBytes).2.2.1 hRo).1
          (Nat.add_le_add (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hTreeH 1)) (Nat.le_of_sub_eq_zero rfl)))
      (fun res e0 c0 _ h1 h2 _ _ h71 _ => by
        rcases h1 with ⟨t1, hL⟩; rcases h2 with ⟨_, _, hR⟩
        have hLp := and14_pick hL; have hRp := and14_pick1_14 hR
        have hIF := hRp.2 emitShort_emitPrimShort hVM hQBytes; have hCostRo := hIF.2.2.1 hRo
        have hSt1' := shcrVMStructInv_ite_true hRo hLp.1.1.2
        exact ⟨⟨Nat.le_of_eq (hLp.2.2.1 hRo), hCostRo.1, hCostRo.2.1, hCostRo.2.2⟩, _, hLp.1.1.1,
          hmOn, hCap, hLp.2.1.1.trans hNone, t1, rfl,
          shcrVMInv_of_struct_eq_fval hSt1' (shcrVMInv_ite_true hRo hIF.1) (fval_tuple2_fst_eq (hLp.1.1.1.symm.trans hRp.1)), hLp.1.2.1,
          fvalVmState_reset_of_struct (b := b) (mOn := mOn + 1) hS (Nat.add_le_add_right hmOn 1) hCap hSt1'
            (fvalRet_tuple2_vm hLp.1.1.1 (h71 rfl)).1⟩)
      (shcrWHandle2_ro_eq hRo hCap) fun res vRet c0 hRet0 => ?_
    rcases hRet0.hVal with ⟨vSt, hV0, hStInv⟩; have hC := hRet0.cost
    refine evalOk_handle2_guard_repack hFuel1 (by rw [Function.update_self, hV0])
      (by rw [Function.update_of_ne (by decide : (4 : Nat) ≠ 9)]; exact heb4)
      (by rw [Function.update_of_ne (by decide : (5 : Nat) ≠ 9)]; exact heb5)
      (fun _ h2 h4 h5 h10 => pb_wHandle2_repack_ro h2 h4 h5 h10) fun e3 c2 he30 hc2s hc2b hc2q hc2h => ?_
    have hGP := guardResp_post_pack hn hgq res.1
    exact ⟨wHandle_ro_wrap2_cost_ok hRo hTreeH (Nat.eq_zero_of_le_zero hC.hq) hC.hs hC.hb hC.hh hc2s hc2b hc2q hc2h
        (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl),
      _, keyIndRespToFVal (guardResp res.1), BitCodec.encode (guardResp res.1), he30, hStInv,
      hGP.1, hGP.2.1, hGP.2.2.1, hGP.2.2.2⟩
  · intro hRo hCap eb heb0
    exact wHandle2_cap_short_ok (by dsimp only [shcrWHandle2]; simp only [hRo, hCap, ↓reduceIte, simulateQ_pure]) hn hgq hInv0 heb0

/-! ### 2.3 Structural Schema Size & Scratch-Register Bounds (Tiny Proof Term) -/

private theorem branches_eval_eq {α : Type} {f : α → Nat} {g : List α → Nat} {op : Nat → Nat → Nat}
    (hNil : g [] = 0) (hCons : ∀ x xs, g (x :: xs) = op (f x) (g xs)) :
    ∀ {xs : List α} {ns : List Nat} {out : Nat},
      List.Forall₂ (fun x n => f x = n) xs ns → ns.foldr op 0 = out → g xs = out := by
  intro xs; induction xs with
  | nil => intro ns out hF hE; cases hF; exact hNil.trans hE
  | cons x xs ih =>
      intro ns out hF hE; cases hF with
      | cons hFx hRest => rw [hCons, hFx, ih hRest rfl]; exact hE

private theorem size_natTagged (bs : List FunVM.Syntax.WireSchema) :
    (FunVM.Syntax.WireSchema.natTagged bs).size = 1 + FunVM.Syntax.WireSchema.sizeList bs := rfl
private theorem decRegs_natTagged (bs : List FunVM.Syntax.WireSchema) :
    Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.decScratchRegs (.natTagged bs) =
      3 + Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.decScratchRegsBranches bs := rfl
private theorem encRegs_natTagged (bs : List FunVM.Syntax.WireSchema) :
    Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.encScratchRegs (.natTagged bs) =
      2 + Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.encScratchRegsBranches bs := rfl

private theorem size_keyIndQuery (S : Setup) : (keyIndQuerySchema S).size = 131 := by
  unfold keyIndQuerySchema; rw [size_natTagged]; unfold ShcrProg.keyIndQueryBranches
  refine congrArg (1 + ·) (branches_eval_eq (f := FunVM.Syntax.WireSchema.size)
    (g := FunVM.Syntax.WireSchema.sizeList) (op := (· + ·)) rfl (fun _ _ => rfl)
    (ns := [1, 1, 3, 5, 22, 22, 18, 18, 17, 1, 1, 17, 1, 3])
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl
      (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))))))))))) rfl)
private theorem size_keyIndResp : keyIndRespSchema.size = 75 := rfl
private theorem decRegs_query (S : Setup) :
    Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.decScratchRegs (keyIndQuerySchema S) = 33 := by
  unfold keyIndQuerySchema; rw [decRegs_natTagged]; unfold ShcrProg.keyIndQueryBranches
  refine congrArg (3 + ·) (branches_eval_eq
    (f := Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.decScratchRegs)
    (g := Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.decScratchRegsBranches)
    (op := fun a b => max (1 + a) b) rfl (fun _ _ => rfl)
    (ns := [2, 2, 5, 8, 29, 29, 26, 26, 12, 0, 1, 12, 0, 5])
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl
      (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))))))))))) rfl)
private theorem encRegs_query (S : Setup) :
    Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.encScratchRegs (keyIndQuerySchema S) = 15 := by
  unfold keyIndQuerySchema; rw [encRegs_natTagged]; unfold ShcrProg.keyIndQueryBranches
  refine congrArg (2 + ·) (branches_eval_eq
    (f := Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.encScratchRegs)
    (g := Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.encScratchRegsBranches)
    (op := fun a b => max (1 + a) b) rfl (fun _ _ => rfl)
    (ns := [1, 1, 2, 3, 12, 12, 11, 11, 6, 0, 0, 6, 0, 2])
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl
      (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))))))))))) rfl)
private theorem encRegs_resp :
    Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.encScratchRegs keyIndRespSchema = 13 := rfl

private theorem drv2CodecRegs_shcr_eq (S : Setup) :
    drv2CodecRegs shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema
      (keyIndQuerySchema S) keyIndRespSchema = 33 + Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.rtMaxRegs := by
  unfold drv2CodecRegs
  rw [decRegs_query S, encRegs_query S, encRegs_resp]
  rfl

theorem shcr_drv2CodecRegs_le (S : Setup) :
    drv2CodecRegs shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema
      (keyIndQuerySchema S) keyIndRespSchema ≤ 200 := by
  rw [drv2CodecRegs_shcr_eq S]; exact Nat.le_of_sub_eq_zero rfl

theorem shcrDriver2_codecRegs (S : Setup) :
    drvScratch + drv2CodecRegs shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema
      (keyIndQuerySchema S) keyIndRespSchema < 2 ^ 32 :=
  lt_pow32_of_lt_pow (k := 10) (Nat.le_of_sub_eq_zero rfl)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (shcr_drv2CodecRegs_le S) drvScratch) (Nat.le_of_sub_eq_zero rfl))

/-! ### 2.4 `shcrDriver2Spec` Fit Helpers & Assembly -/

private theorem wordsFor_le_add_pred {w : Nat} (hw : 1 ≤ w) (k : Nat) :
    wordsFor w k ≤ k + (w - 1) := by
  unfold wordsFor; split_ifs with h0
  · exact Nat.zero_le _
  · rw [← Nat.add_sub_assoc hw]; exact Nat.div_le_self _ _

theorem fit_add_pred_of_le_pow63 {w x : Nat} (hw : 64 ≤ w) (hx : x ≤ 2 ^ 63) :
    x + (w - 1) < 2 ^ w := by
  have h1 := one_le_of_le64 hw
  have hW : w - 1 < 2 ^ (w - 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 3)) (Nat.le_add_right _ 4))
      (four_mul_add_four_lt_pow2 (w - 1) (Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 9 ≤ 64) hw)))
  rw [← show 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w by rw [← Nat.mul_two, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (Nat.sub_add_cancel h1)]
  exact Nat.add_lt_add_of_le_of_lt (Nat.le_trans hx (pow63_le_pow_pred hw)) hW

theorem fit_wordsFor_of_le_pow63 {w x : Nat} (hw : 64 ≤ w) (hx : x ≤ 2 ^ 63) :
    wordsFor w x < 2 ^ w :=
  Nat.lt_of_le_of_lt (wordsFor_le_add_pred (one_le_of_le64 hw) x) (fit_add_pred_of_le_pow63 hw hx)

theorem advAMax_le_pow63 {n : Nat} (hnHi : n ≤ ramWireMax) : n + shcrRespMaxBits ≤ 2 ^ 63 :=
  Nat.le_trans (Nat.add_le_add_right hnHi _)
    (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : ramWireMax + shcrRespMaxBits ≤ 2 ^ 25)
      (Nat.pow_le_pow_right two_pos (Nat.le_of_sub_eq_zero rfl : 25 ≤ 63)))

theorem chMax_le_pow63 {n : Nat} (hnHi : n ≤ ramWireMax) : shcrChMaxBits n ≤ 2 ^ 63 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.max_le.mpr
      ⟨Nat.le_of_sub_eq_zero rfl, Nat.le_trans (Nat.div_le_self n 9) hnHi⟩)) 1)
    (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 9 * ramWireMax + 1 ≤ 2 ^ 28)
      (Nat.pow_le_pow_right two_pos (Nat.le_of_sub_eq_zero rfl : 28 ≤ 63)))

theorem fprog_getElem_arity {p : FProg} {id ar : Nat} {fn : FFunc}
    (hlt : id < Array.size p) (hget : p[id]? = some fn) (har : fn.arity = ar) :
    (p[id]'hlt).arity = ar := by
  rw [Array.getElem?_eq_getElem hlt] at hget; rw [Option.some.inj hget, har]

theorem shcr_earlyPause_ok {w n : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    {p : FProg} (hw : 64 ≤ w) (hQ : Fits w (b.q_total + 1))
    (hFit0 : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w)
    (hp : p = shcrWitnessProg tb? sIdx S b) (hId : idWOnHalt1 < Array.size p)
    (s : ShcrWSt S) (stVal : FVal) (aOut : Bool) (hInv : shcrStInv1 S b n s stVal) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) p hId 2 (shcrCallDepth b)
      (if (p[idWOnHalt1]'hId).arity = 1 then [stVal] else [stVal, .bool aOut])
      (shcrWOnHalt1 s aOut) shcrWOnHalt1Cost
      (fun res retVal => ∃ stVal' chVal, retVal = .tuple [stVal', chVal] ∧
        shcrStInvPausedH S b n res.2 stVal' ∧ encode shcrChSchema chVal = some (BitCodec.encode res.1) ∧
        (BitCodec.encode res.1).length ≤ shcrChMaxBits n) := by
  have hAr1 : (p[idWOnHalt1]'hId).arity = 1 :=
    fprog_getElem_arity hId (hp ▸ shcrWitnessProg_get_76 tb? sIdx S b) rfl
  simp only [hAr1, ↓reduceIte]; subst hp
  exact wOnHalt1_funCallOk hw hQ (shcrWitnessProg_wf hw tb? sIdx S b hQ)
    (shcr_fit_of_steps_le (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 40 ≤ 1500) (Nat.le_add_left _ _)) hFit0)
    s stVal aOut hInv

theorem shcr_in_codec_ok {w : Nat} (hw : 64 ≤ w) (x : Bytes × Bytes)
    (hx : (BitCodec.encode x).length ≤ ramWireMin) :
    WireCodec.decodeW w shcrIn1Schema (BitCodec.encode x) = some (bytesPairToFVal x, []) := by
  have hP := bytesPair_div9_of_encode_le hx
  have hF := bytesPairToFVal_fitsW hw (fits_of_lt_pow64 hw (k := 17) (Nat.le_of_sub_eq_zero rfl) (by decide))
    (Nat.le_trans hP.1 (Nat.div_le_self ramWireMin 9)) (Nat.le_trans hP.2 (Nat.div_le_self ramWireMin 9))
  simpa using WireCodec.decodeW_encode hF (encode_shcrIn1 x) []

theorem shcr_q_codec_ok {w n : Nat} {S : Setup} (hw : 64 ≤ w) (hS : SetupFits32 S)
    (hnHi : n ≤ ramWireMax) (gq : KeyIndQuery S) (hgq : (BitCodec.encode gq).length ≤ n) :
    WireCodec.decodeW w (keyIndQuerySchema S) (BitCodec.encode gq) = some (keyIndQueryToFVal gq, []) ∧
    encode (keyIndQuerySchema S) (keyIndQueryToFVal gq) = some (BitCodec.encode gq) := by
  have hF := keyIndQueryToFVal_fitsW hw hS
    (fits_of_lt_pow64 hw (k := 25) (Nat.le_of_sub_eq_zero rfl) (Nat.lt_of_le_of_lt hnHi (by decide)))
    (queryBytesLe_of_encode_le hgq)
  exact ⟨by simpa using WireCodec.decodeW_encode hF (encode_keyIndQuery gq) [], encode_keyIndQuery gq⟩

theorem shcrDriver2_hSize {w : Nat} {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) : Fits w (Array.size (shcrWitnessProg tb? sIdx S b) + 10) := by
  show Array.size (shcrWitnessProg tb? sIdx S b) + 10 < 2 ^ w; rw [shcrWitnessProg_size]
  exact fits_of_lt_pow64 hw (k := 7) (Nat.le_of_sub_eq_zero rfl) (by decide)

theorem shcrDriver2_hLen1 {w : Nat} (S : Setup) (hw : 64 ≤ w) :
    Fits w (176 + 50 * shcrIn1Schema.size + 75 * (keyIndQuerySchema S).size +
      25 * keyIndRespSchema.size + 50 * shcrChSchema.size) := by
  show _ < 2 ^ w; rw [size_keyIndQuery S, size_keyIndResp]
  exact fits_of_lt_pow64 hw (k := 15) (Nat.le_of_sub_eq_zero rfl) (by decide)

theorem shcrDriver2_hLen2 {w : Nat} (S : Setup) (hw : 64 ≤ w) :
    Fits w (156 + 50 * shcrIn2Schema.size + 100 * (keyIndQuerySchema S).size +
      50 * keyIndRespSchema.size + 50 * shcrOutSchema.size) := by
  show _ < 2 ^ w; rw [size_keyIndQuery S, size_keyIndResp]
  exact fits_of_lt_pow64 hw (k := 15) (Nat.le_of_sub_eq_zero rfl) (by decide)

theorem shcrDriver2_hRegs {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget} :
    FunVM.Compile.progMaxOwnRegs (shcrWitnessProg tb? sIdx S b) +
      FunVM.Compile.progMaxLocals (shcrWitnessProg tb? sIdx S b) < 2 ^ 32 := by
  rw [shcrWitnessProg_progMaxOwnRegs, shcrWitnessProg_progMaxLocals]
  exact lt_pow32_of_lt_pow (k := 7) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl)

@[expose] def shcrDriver2Spec {w n Q_eff stepB bulkB qB heapB : Nat}
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hnLo : ramWireMin ≤ n) (hnHi : n ≤ ramWireMax)
    (hQ : Fits w (b.q_total + 1))
    (hFit : shcrBInit b n + 2 * (shcrWOnCost b n (n + 2 ^ 18)).steps + shcrAMax n < 2 ^ w) :
    FunDriver2Spec (keyIndSpec S) primSpec w n ramWireMin ramWireMin Q_eff stepB bulkB qB heapB
      (fun _ => n) primAnsBudget
      (shcrWInit S tb?) (shcrWHandle1 tb? sIdx S b) shcrWOnHalt1
      shcrWResume (shcrWHandle2 tb? sIdx S b) (shcrWFinish b) (shcrWEarlyFinish b) :=
  { p := shcrWitnessProg tb? sIdx S b, oracleSem := shcrOracleHandler n
    in1S := shcrIn1Schema, chS := shcrChSchema, in2S := shcrIn2Schema, outS := shcrOutSchema
    advQS := keyIndQuerySchema S, advAS := keyIndRespSchema
    advAMaxBits := n + shcrRespMaxBits, chMaxBits := shcrChMaxBits n, outMaxBits := shcrOutMaxBits n
    maxAnsWords := shcrMaxAnsWords n
    initId := idWInit, handle1Id := idWHandle1, earlyPauseId := idWOnHalt1
    resumeId := idWResume, handle2Id := idWHandle2, finishId := idWFinish
    initFuel := 2, earlyPauseFuel := 2, finishFuel := min b.q_on b.q_total + 6
    handle1Fuel := min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 14
    resumeFuel := min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 12
    handle2Fuel := min b.q_on b.q_total + 2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 2) + 14
    callDepth := shcrCallDepth b, initCost := shcrWInitCost
    handleCost := shcrWHandleCost b n (n + 2 ^ 18), earlyPauseCost := shcrWOnHalt1Cost
    resumeCost := shcrWResumeCost b n (n + 2 ^ 18), finishCost := shcrWFinishCost b n (n + 2 ^ 18)
    stInv1 := shcrStInv1 S b n, stInvPausedQ := shcrStInvPausedQ S b n
    stInvPausedH := shcrStInvPausedH S b n, stInv2 := shcrStInv2 S b n
    in1Val := bytesPairToFVal, in2Val := bytesPairToFVal, qVal := keyIndQueryToFVal
    hProgWF := shcrWitnessProg_wf hw tb? sIdx S b hQ, hSize := shcrDriver2_hSize hw
    hRegs := shcrDriver2_hRegs, hCodeFit := shcrWitnessProg_codeFit hw tb? sIdx S b
    hOracle := shcrWitnessProg_progStepMult tb? sIdx S b ▸ oracleHandlerSoundOnAns_shcrOracleHandler hw hnHi
    hInitId := prog_idx_lt (Nat.le_of_sub_eq_zero rfl)
    hInitArity := fprog_getElem_arity _ (shcrWitnessProg_get_74 tb? sIdx S b) rfl
    hHandle1Id := prog_idx_lt (Nat.le_of_sub_eq_zero rfl)
    hHandle1Arity := fprog_getElem_arity _ (shcrWitnessProg_get_75 tb? sIdx S b) rfl
    hEarlyPauseId := prog_idx_lt (Nat.le_of_sub_eq_zero rfl)
    hEarlyPauseArity := Or.inl (fprog_getElem_arity _ (shcrWitnessProg_get_76 tb? sIdx S b) rfl)
    hResumeId := prog_idx_lt (Nat.le_of_sub_eq_zero rfl)
    hResumeArity := fprog_getElem_arity _ (shcrWitnessProg_get_77 tb? sIdx S b) rfl
    hHandle2Id := prog_idx_lt (Nat.le_of_sub_eq_zero rfl)
    hHandle2Arity := fprog_getElem_arity _ (shcrWitnessProg_get_78 tb? sIdx S b) rfl
    hFinishId := prog_idx_lt (Nat.le_of_sub_eq_zero rfl)
    hFinishArity := fprog_getElem_arity _ (shcrWitnessProg_get_79 tb? sIdx S b) rfl
    hIn1S := shcrIn1Schema_fitsW w, hChS := shcrChSchema_fitsW w
    hIn2S := shcrIn2Schema_fitsW w, hOutS := shcrOutSchema_fitsW w
    hAdvQS := keyIndQuerySchema_fitsW hw hS, hAdvAS := keyIndRespSchema_fitsW hw
    hScFit := shcrDriver2_codecRegs S, hLen1 := shcrDriver2_hLen1 S hw, hLen2 := shcrDriver2_hLen2 S hw
    hFitAdvA := fit_add_pred_of_le_pow63 hw (advAMax_le_pow63 hnHi)
    hFitAdvAW := fit_wordsFor_of_le_pow63 hw (advAMax_le_pow63 hnHi)
    hFitCh := fit_add_pred_of_le_pow63 hw (chMax_le_pow63 hnHi)
    hFitChW := fit_wordsFor_of_le_pow63 hw (chMax_le_pow63 hnHi)
    hFitOut := fit_add_pred_of_le_pow63 hw (chMax_le_pow63 hnHi)
    hFitOutW := fit_wordsFor_of_le_pow63 hw (chMax_le_pow63 hnHi)
    hIn1Codec := shcr_in_codec_ok hw, hIn2Codec := shcr_in_codec_ok hw, hQCodec := shcr_q_codec_ok hw hS hnHi
    hInitOk := wInit_funCallOk hw hS hQ hFit
    hHandle1Ok := fun s stVal q hInv hq => wHandle1_funCallOk hw hS hnLo hQ hFit s stVal q hInv hq (fun _ _ _ h => h) (fun _ _ _ h => h)
    hEarlyPauseOk := shcr_earlyPause_ok hw hQ hFit rfl _
    hResumePausedOk := wResumePaused_funCallOk hw hS hnLo hQ hFit
    hResumeHaltedOk := wResumeHalted_funCallOk hw hQ hFit
    hHandle2Ok := wHandle2_funCallOk hw hS hnLo hQ hFit
    hFinishOk := wFinish_funCallOk hw hQ hFit }

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessDriver
