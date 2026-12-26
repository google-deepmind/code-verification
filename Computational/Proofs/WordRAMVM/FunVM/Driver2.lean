/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.WordRAMVM.ISA -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stmt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.InterpreterBulk -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stdlib.Transducer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Repr -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.CompileOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Compile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.CoreLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.DriverBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.Soundness1

/-!
# FunVM Generic 2-Stage Coroutine Driver (`FunVM.Driver2`)

Connects any verified 6-entry `FunVM` program (`init`, `handle1`, `earlyPause`, `resume`, `handle2`, `finish`)
and `WireCodecRT` wire schemas to `CoreLink.core_linked2_targetRAMWithin2` with split-aware
`QueryCostWithin` resource accounting (`FunDriver2Spec`, `funVM_linked2_targetRAMWithin2`).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Driver2

open MainSecurity (Fits wordsFor packBits writeWords BitCodec LawfulBitCodec ShortAnsAt specAnsAt
  restrictAnsAt eqOnAnsAt GameAdvRAMWithinAt TargetRAMWithin2 ramLinkFactor)
open Computational.Proofs.WordRAMVM.ISA (VMProg VMState VMResult fetchInstr vmCallEnter vmStep vmRun)
open Computational.Proofs.WordRAMVM.Stmt (Stmt compileStmt compileFunc stmtCodeLen CodeAt)
open Computational.Proofs.WordRAMVM.InterpreterBulk (VMLayout totalInstrs progFitsW)
open Computational.Proofs.WordRAMVM.Soundness1 (stage1InitVMState mkStage2VMState
  simulateQ_restrictAnsAt_vmRunWithAdv)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (liftCoins CoupledOnAns
  transducer1Impl CompYield splitBurst QueryCostWithin queryCostWithin_splitBurst
  PausedAdv runStage1Loop runTransducer2Stage1 runTransducer2Stage2
  Bank0YieldOp AdvCursor VMCoroResult setYieldRegs vmRunWithAdv ValUnpacked Bank0CoroRefines
  runStage1Loop_eq_splitBurst)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FEnv FCost FFunc FProg WireSchema OracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.Repr (ReprFVal)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (BufFits BufSliceEq)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (WireRTIds rtMaxRegs
  compileEncSchema compileDecSchema encScratchRegs decScratchRegs decHeapBound
  stmtCodeLen_compileEncSchema_le stmtCodeLen_compileDecSchema_le)
open Computational.Proofs.WordRAMVM.FunVM.Compile (wireRTIdsAt compileFProg
  funProgLoaded_compileFProg funProgLoaded_append compileFProg_size wireRTIdsAt_fitsW
  progMaxLocals progMaxOwnRegs progSumLocals progStepMult
  totalInstrs_compileFProg_le progFitsW_compileFProg UnitAt OracleHandlerSoundOnAns)
open Computational.Proofs.WordRAMVM.FunVM.CoreLink (bootLen dispatchOverhead vmBudget
  Bank0BurstSafe VMCoroSafe CoreLinked2 core_linked2_targetRAMWithin2)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (drvFP drvRSt drvRSite drvROutPtr
  drvRBuf drvRPos drvRQ drvROk drvRVal drvRTag drvRTmp1 drvRTmp2 drvRZero drvScratch
  mkFunVMLayout mkFunVMLayout_wf mkFunVMLayout_stackCap mkFunVMLayout_bkFits
  drvCopyFromBank0Stmt drvCopyToBank0Stmt drvDecodeStmt drvEncodeStmt drvEncodeAnsStmt
  drvLoopAndFinishStmt
  stmtCodeLen_drvCopyFromBank0 stmtCodeLen_drvCopyToBank0 stmtCodeLen_drvDecode
  stmtCodeLen_drvEncode stmtCodeLen_drvEncodeAns
  totalInstrs_append compileFunc_size DrvStmtFitsW drvStmtFitsW_compileFunc fits_lt32
  stmtFitsW_drvCopyFromBank0 stmtFitsW_drvCopyToBank0 stmtFitsW_drvDecode stmtFitsW_drvEncode
  stmtFitsW_drvEncodeAns stmtFitsW_drvLoopAndFinish progFitsW_append progFitsW_pair
  le_max5_1 le_max5_2 le_max5_3 le_max5_4 le_max5_5
  drvSc_lt_of_le drvSc_le_of_le drvSc_base_le drvFp_sc1_le drv_lo_le_max drv_lo_le_max2 drv_lo_le_max3
  fp_reg_le fp_reg_lt fp_reg_ne_of_lo fp_sc_ne_of_lo fp_sc1_ne_of_lo
  nat_le_add_of_sub_le nat_chain2 nat_chain3 nat_chain3_add nat_chain4
  nat_add_le_of_add3 nat_le_of_add4_1 nat_le_of_add4_12 nat_le_of_add4_123 nat_le_of_add4_1234
  nat_split_sum_mul nat_split_sum_lin nat_split_rem_hp nat_split_rem_sf nat_sub_eq_succ
  nat_fuel_sub1 nat_fuel_sub2 nat_fuel_sub3
  nat_cons_split_bound nat_cons_split_bound0 nat_cons_split_q nat_sub_sub_chain
  reprArgs1 reprArgs2
  CoupledR coupledR_weaken coupledR_bind
  DrvEnv DrvDet drvStep_const drvStep_mov drvStep_load drvStep_store drvStep_jmp drvStep_brEq
  drvCopyFromBank0_exec decodeW_bool_encode drvDecodeSteps drvEncodeSteps drvEncodeAnsSteps
  drvCallSteps drvDecode_exec drvEncode_exec FunCallOk DrvCallPost drvCall_exec
  yieldState vmRun_yielded_steps_le oracleComp_bind_congr drvCall_coro drvYield_coro drvStop_coro
  simulateQ_restrictAnsAt_liftCoins fetchInstr_pc_lt bufOfBank0Copy
  setYieldRegs_mem_outside setYieldRegs_regs unitAt_of_agree vmBudget_sub_le
  drvLoopIterBaseSteps drvLoopIterBaseBulk drvLoopIterBaseHeap
  drvLoopFinSteps drvLoopFinBulk drvLoopFinHeap
  DrvLoopCtx codeAt_cast stmtCodeLen_seq stmtCodeLen_const stmtCodeLen_mov stmtCodeLen_load
  stmtCodeLen_store stmtCodeLen_call stmtCodeLen_yieldAdv stmtCodeLen_stop
  DrvLoopYieldInv drvLoopYieldInv_of_regs drvQueryPre_exec drvUnpackTuple_exec drvAnsPost_exec drvLoop_sound
  coupledOnAns_of_coupledR writeWords_of_lt stage1InitVMState_props drvInitPre_exec drvPostInit_exec)

local infixr:65 " ;; " => Stmt.seq

public section

open scoped Soundness1

/-! ## Section 1: 2-Stage Driver Statements, Code-Size & Word-Fit Bounds -/

/-- Loop body of `drv2Stage1Stmt` factored for fast elaboration and Stage-1 loop proofs. -/
@[expose] def drv2Stage1LoopBody (rt : WireRTIds) (w : Nat)
    (advQS advAS chS : WireSchema) (advAMaxBits chMaxBits handle1Id : Nat) : Stmt :=
  .mov drvRSite 0 ;;
  .mov drvROutPtr 3 ;;
  drvCopyFromBank0Stmt w 1 2 ;;
  drvDecodeStmt rt advQS drvRBuf 2 ;;
  .mov drvRQ drvRVal ;;
  .mov drvScratch drvRSt ;;
  .mov (drvScratch + 1) drvRVal ;;
  .call handle1Id drvScratch ;;
  .load drvRTag drvScratch 1 ;;
  .load drvRTmp1 drvScratch 2 ;;
  .load drvRSt drvRTmp1 2 ;;
  .load drvRVal drvRTmp1 3 ;;
  .const drvRZero 0 ;;
  .iteEq drvRTag drvRZero (
    drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS ;;
    drvCopyToBank0Stmt w ;;
    .mov 0 drvRSite ;;
    .mov 4 drvRPos ;;
    .yieldAdv ;;
    .const drvRZero 0
  ) (
    .const drvRTmp2 0 ;;
    .store drvRTmp2 0 drvRSt ;;
    .store drvRTmp2 1 drvRSite ;;
    .store drvRTmp2 2 drvROutPtr ;;
    .store drvRTmp2 3 drvRQ ;;
    drvEncodeStmt rt (wordsFor w chMaxBits) chS ;;
    .stop .pause drvRBuf drvRPos
  )

/-- 2-stage Stage-1 entry body (`init` → yield loop with `handle1` continue/pause → `earlyPause` → `.stop .pause`).
    Matches 6-entry `ShcrProg` convention:
    - `handle1Id` returns `.tagged 0 (.tuple [st', resp])` (continue) or `.tagged 1 (.tuple [st', ch])` (pause).
    - `earlyPauseId` (arity 1 or 2) returns `.tuple [st', ch]`.
    - Checkpoint slots `[0..3]` store `(stPtr, site, outPtr, qValPtr)`. -/
@[expose] def drv2Stage1Stmt (rt : WireRTIds) (w : Nat)
    (in1S advQS advAS chS : WireSchema) (advAMaxBits chMaxBits initId handle1Id earlyPauseId : Nat) : Stmt :=
  drvDecodeStmt rt in1S 1 2 ;;
  .mov drvScratch drvRVal ;;
  .call initId drvScratch ;;
  .mov drvRSt drvScratch ;;
  .const 0 0 ;;
  .const 4 0 ;;
  .yieldAdv ;;
  .const drvRZero 0 ;;
  .whileNeq 0 drvRZero (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) ;;
  drvCopyFromBank0Stmt w 1 2 ;;
  drvDecodeStmt rt .bool drvRBuf 2 ;;
  .mov drvScratch drvRSt ;;
  .mov (drvScratch + 1) drvRVal ;;
  .call earlyPauseId drvScratch ;;
  .load drvRSt drvScratch 2 ;;
  .load drvRVal drvScratch 3 ;;
  .const drvRTmp2 0 ;;
  .store drvRTmp2 0 drvRSt ;;
  .store drvRTmp2 1 drvRTmp2 ;;
  .store drvRTmp2 2 drvRTmp2 ;;
  .store drvRTmp2 3 drvRTmp2 ;;
  drvEncodeStmt rt (wordsFor w chMaxBits) chS ;;
  .stop .pause drvRBuf drvRPos

/-- 2-stage Stage-2 entry body: decode `in2` → load checkpoint → call `resumeId(savedSt, in2)`.
    - Tag `0`: `.tagged 0 (.tuple [st', resp])` → encode `(q, resp)`, yield to adversary, run `drvLoopAndFinishStmt`.
    - Tag `≠ 0`: `.tagged 1 out` (early finish) → encode `out` and `.stop .halt`. -/
@[expose] def drv2Stage2Stmt (rt : WireRTIds) (w : Nat)
    (in2S advQS advAS outS : WireSchema) (advAMaxBits outMaxBits resumeId handle2Id finishId : Nat) : Stmt :=
  drvDecodeStmt rt in2S 1 2 ;;
  .const drvRTmp1 0 ;;
  .load drvRSt drvRTmp1 0 ;;
  .load drvRSite drvRTmp1 1 ;;
  .load drvROutPtr drvRTmp1 2 ;;
  .load drvRQ drvRTmp1 3 ;;
  .mov drvScratch drvRSt ;;
  .mov (drvScratch + 1) drvRVal ;;
  .call resumeId drvScratch ;;
  .load drvRTag drvScratch 1 ;;
  .load drvRTmp1 drvScratch 2 ;;
  .const drvRZero 0 ;;
  .iteEq drvRTag drvRZero (
    .load drvRSt drvRTmp1 2 ;;
    .load drvRVal drvRTmp1 3 ;;
    drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS ;;
    drvCopyToBank0Stmt w ;;
    .mov 0 drvRSite ;;
    .mov 4 drvRPos ;;
    .yieldAdv ;;
    drvLoopAndFinishStmt rt w advQS advAS outS advAMaxBits outMaxBits handle2Id finishId
  ) (
    .mov drvRVal drvRTmp1 ;;
    drvEncodeStmt rt (wordsFor w outMaxBits) outS ;;
    .stop .halt drvRBuf drvRPos
  )

/-- 2-stage linked `VMProg`: `compileFProg w lo p` plus Stage 1 at `Array.size p + 9` and Stage 2 at `Array.size p + 10`. -/
@[expose] def drv2Prog (w lo : Nat) (p : FProg)
    (in1S chS in2S outS advQS advAS : WireSchema)
    (advAMaxBits chMaxBits outMaxBits initId handle1Id earlyPauseId resumeId handle2Id finishId : Nat) :
    VMProg :=
  compileFProg w lo p ++
    #[compileFunc (drv2Stage1Stmt (wireRTIdsAt (Array.size p)) w in1S advQS advAS chS
        advAMaxBits chMaxBits initId handle1Id earlyPauseId),
      compileFunc (drv2Stage2Stmt (wireRTIdsAt (Array.size p)) w in2S advQS advAS outS
        advAMaxBits outMaxBits resumeId handle2Id finishId)]

/-- Scratch register budget needed above `drvScratch` for 2-stage codecs + runtime. -/
@[expose] def drv2CodecRegs (in1S chS in2S outS advQS advAS : WireSchema) : Nat :=
  max (max (max (decScratchRegs in1S) (decScratchRegs in2S))
           (max (decScratchRegs advQS) (decScratchRegs .bool)))
      (max (max (encScratchRegs advQS) (encScratchRegs advAS))
           (max (encScratchRegs chS) (encScratchRegs outS))) + rtMaxRegs

/-- Minimum `lo` (`hp₀ = lo + 1`) needed by the 2-stage driver frame + `FunVM` call stack. -/
@[expose] def drv2MinLo (p : FProg) (maxCallDepth : Nat)
    (in1S chS in2S outS advQS advAS : WireSchema) : Nat :=
  drvFP + drvScratch +
    max (progMaxOwnRegs p + maxCallDepth * (progMaxLocals p + 8))
        (drv2CodecRegs in1S chS in2S outS advQS advAS)

/-- Upper bound on `totalInstrs` of `drv2Prog`. -/
@[expose] def drv2TotalInstrsBound (p : FProg)
    (in1S chS in2S outS advQS advAS : WireSchema) : Nat :=
  50 * FProg.size p + progSumLocals p + Array.size p + 650 +
    50 * in1S.size + 50 * in2S.size + 175 * advQS.size +
    75 * advAS.size + 50 * chS.size + 50 * outS.size

private theorem nat_add4_le {a1 b1 a2 b2 a3 b3 a4 b4 : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 + a2 + a3 + a4 ≤ b1 + b2 + b3 + b4 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

private theorem drv2Stage1LoopBody_codeLen_le (rt : WireRTIds) (w : Nat)
    (advQS advAS chS : WireSchema) (advAMaxBits chMaxBits handle1Id : Nat) :
    stmtCodeLen (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) ≤
      55 + 75 * advQS.size + 25 * advAS.size + 25 * chS.size := by
  have h2 := stmtCodeLen_compileDecSchema_le rt advQS drvRBuf drvRPos 2 drvROk drvRVal drvScratch
  have h4 := stmtCodeLen_compileEncSchema_le rt advQS drvRQ drvRBuf drvRPos drvScratch
  have h5 := stmtCodeLen_compileEncSchema_le rt advAS drvRVal drvRBuf drvRPos drvScratch
  have h6 := stmtCodeLen_compileEncSchema_le rt chS drvRVal drvRBuf drvRPos drvScratch
  have hEq : stmtCodeLen (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) =
      49 + (stmtCodeLen (compileDecSchema rt advQS drvRBuf drvRPos 2 drvROk drvRVal drvScratch) +
            stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch)) +
      stmtCodeLen (compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch) +
      stmtCodeLen (compileEncSchema rt chS drvRVal drvRBuf drvRPos drvScratch) := by
    simp only [drv2Stage1LoopBody, stmtCodeLen,
      stmtCodeLen_drvDecode, stmtCodeLen_drvEncode, stmtCodeLen_drvEncodeAns,
      stmtCodeLen_drvCopyFromBank0, stmtCodeLen_drvCopyToBank0]
    change _ = (1 + 1 + 9 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 4 + 1 + 4 + 8 + 1 + 1 + 1 + 1 + 2) + _ + _ + _
    ac_rfl
  rw [hEq]
  exact nat_add4_le (by decide)
    (Nat.le_trans (Nat.add_le_add h2 h4) (Nat.le_of_eq (Nat.add_mul 50 25 _).symm)) h5 h6

theorem drv2Stage1Stmt_codeLen_le (rt : WireRTIds) (w : Nat)
    (in1S advQS advAS chS : WireSchema) (advAMaxBits chMaxBits initId handle1Id earlyPauseId : Nat) :
    stmtCodeLen (drv2Stage1Stmt rt w in1S advQS advAS chS advAMaxBits chMaxBits initId handle1Id earlyPauseId) ≤
      175 + 50 * in1S.size + 75 * advQS.size + 25 * advAS.size + 50 * chS.size := by
  have h1 := stmtCodeLen_compileDecSchema_le rt in1S 1 drvRPos 2 drvROk drvRVal drvScratch
  have h3 : stmtCodeLen (compileDecSchema rt .bool drvRBuf drvRPos 2 drvROk drvRVal drvScratch) ≤ 50 := by
    simpa [WireSchema.size] using stmtCodeLen_compileDecSchema_le rt .bool drvRBuf drvRPos 2 drvROk drvRVal drvScratch
  have h6 := stmtCodeLen_compileEncSchema_le rt chS drvRVal drvRBuf drvRPos drvScratch
  have hL := drv2Stage1LoopBody_codeLen_le rt w advQS advAS chS advAMaxBits chMaxBits handle1Id
  have hEq : stmtCodeLen (drv2Stage1Stmt rt w in1S advQS advAS chS advAMaxBits chMaxBits initId handle1Id earlyPauseId) =
      stmtCodeLen (compileDecSchema rt in1S 1 drvRPos 2 drvROk drvRVal drvScratch) +
      stmtCodeLen (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) +
      stmtCodeLen (compileDecSchema rt .bool drvRBuf drvRPos 2 drvROk drvRVal drvScratch) +
      stmtCodeLen (compileEncSchema rt chS drvRVal drvRBuf drvRPos drvScratch) + 35 := by
    simp only [drv2Stage1Stmt, stmtCodeLen,
      stmtCodeLen_drvDecode, stmtCodeLen_drvEncode, stmtCodeLen_drvCopyFromBank0]
    ac_rfl
  rw [hEq]
  have hSum := Nat.add_le_add_right (nat_add4_le h1 hL h3 h6) 35
  refine Nat.le_trans hSum ?_
  have hRearr : 50 * in1S.size + (55 + 75 * advQS.size + 25 * advAS.size + 25 * chS.size) + 50 + 25 * chS.size + 35 =
      140 + 50 * in1S.size + 75 * advQS.size + 25 * advAS.size + 50 * chS.size := by
    rw [show 50 * chS.size = 25 * chS.size + 25 * chS.size from by
      change (25 + 25) * chS.size = _; exact Nat.add_mul 25 25 _]
    change _ = (55 + 50 + 35) + _ + _ + _ + _
    ac_rfl
  rw [hRearr]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (by decide) _) _) _) _

theorem drv2Stage2Stmt_codeLen_le (rt : WireRTIds) (w : Nat)
    (in2S advQS advAS outS : WireSchema) (advAMaxBits outMaxBits resumeId handle2Id finishId : Nat) :
    stmtCodeLen (drv2Stage2Stmt rt w in2S advQS advAS outS advAMaxBits outMaxBits resumeId handle2Id finishId) ≤
      155 + 50 * in2S.size + 100 * advQS.size + 50 * advAS.size + 50 * outS.size := by
  have h1 := stmtCodeLen_compileDecSchema_le rt in2S 1 drvRPos 2 drvROk drvRVal drvScratch
  have h2 := stmtCodeLen_compileDecSchema_le rt advQS drvRBuf drvRPos 2 drvROk drvRVal drvScratch
  have h3 : stmtCodeLen (compileDecSchema rt .bool drvRBuf drvRPos 2 drvROk drvRVal drvScratch) ≤ 50 := by
    simpa [WireSchema.size] using stmtCodeLen_compileDecSchema_le rt .bool drvRBuf drvRPos 2 drvROk drvRVal drvScratch
  have h4 := stmtCodeLen_compileEncSchema_le rt advQS drvRQ drvRBuf drvRPos drvScratch
  have h5 := stmtCodeLen_compileEncSchema_le rt advAS drvRVal drvRBuf drvRPos drvScratch
  have h6 := stmtCodeLen_compileEncSchema_le rt outS drvRVal drvRBuf drvRPos drvScratch
  have hEq : stmtCodeLen (drv2Stage2Stmt rt w in2S advQS advAS outS advAMaxBits outMaxBits resumeId handle2Id finishId) =
      (93 + stmtCodeLen (compileDecSchema rt .bool drvRBuf drvRPos 2 drvROk drvRVal drvScratch)) +
      stmtCodeLen (compileDecSchema rt in2S 1 drvRPos 2 drvROk drvRVal drvScratch) +
      (stmtCodeLen (compileDecSchema rt advQS drvRBuf drvRPos 2 drvROk drvRVal drvScratch) +
       stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch) +
       stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch)) +
      (stmtCodeLen (compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch) +
       stmtCodeLen (compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch)) +
      (stmtCodeLen (compileEncSchema rt outS drvRVal drvRBuf drvRPos drvScratch) +
       stmtCodeLen (compileEncSchema rt outS drvRVal drvRBuf drvRPos drvScratch)) := by
    simp only [drv2Stage2Stmt, drvLoopAndFinishStmt, stmtCodeLen,
      stmtCodeLen_drvDecode, stmtCodeLen_drvEncode, stmtCodeLen_drvEncodeAns,
      stmtCodeLen_drvCopyFromBank0, stmtCodeLen_drvCopyToBank0]
    change _ = ((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 4 + 1 + 1 + 1 + 4 + 8 + 1 + 1 + 1 + 1 +
      1 + 1 + 9 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 4 + 8 + 1 + 1 + 1 + 1 + 2 + 9 + 1 + 1 + 1 + 1 + 1 + 4 + 1 + 2) + _) + _ + _ + _ + _
    ac_rfl
  rw [hEq]
  have hQ : stmtCodeLen (compileDecSchema rt advQS drvRBuf drvRPos 2 drvROk drvRVal drvScratch) +
      stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch) +
      stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch) ≤ 100 * advQS.size := by
    rw [show 100 * advQS.size = 50 * advQS.size + 25 * advQS.size + 25 * advQS.size from by
      change (50 + 25 + 25) * advQS.size = _; rw [Nat.add_mul, Nat.add_mul]]
    exact Nat.add_le_add (Nat.add_le_add h2 h4) h4
  have hA : stmtCodeLen (compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch) +
      stmtCodeLen (compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch) ≤ 50 * advAS.size := by
    rw [show 50 * advAS.size = 25 * advAS.size + 25 * advAS.size from by
      change (25 + 25) * advAS.size = _; exact Nat.add_mul 25 25 _]
    exact Nat.add_le_add h5 h5
  have hO : stmtCodeLen (compileEncSchema rt outS drvRVal drvRBuf drvRPos drvScratch) +
      stmtCodeLen (compileEncSchema rt outS drvRVal drvRBuf drvRPos drvScratch) ≤ 50 * outS.size := by
    rw [show 50 * outS.size = 25 * outS.size + 25 * outS.size from by
      change (25 + 25) * outS.size = _; exact Nat.add_mul 25 25 _]
    exact Nat.add_le_add h6 h6
  exact Nat.add_le_add (nat_add4_le (Nat.le_trans (Nat.add_le_add_left h3 93) (by decide)) h1 hQ hA) hO

theorem drv2Prog_totalInstrs_le (w lo : Nat) (p : FProg)
    (in1S chS in2S outS advQS advAS : WireSchema)
    (advAMaxBits chMaxBits outMaxBits initId handle1Id earlyPauseId resumeId handle2Id finishId : Nat) :
    totalInstrs (drv2Prog w lo p in1S chS in2S outS advQS advAS advAMaxBits chMaxBits outMaxBits
        initId handle1Id earlyPauseId resumeId handle2Id finishId) ≤
      drv2TotalInstrsBound p in1S chS in2S outS advQS advAS := by
  unfold drv2Prog drv2TotalInstrsBound
  rw [totalInstrs_append]
  have hTwo : totalInstrs #[compileFunc (drv2Stage1Stmt (wireRTIdsAt (Array.size p)) w in1S advQS advAS chS
        advAMaxBits chMaxBits initId handle1Id earlyPauseId),
      compileFunc (drv2Stage2Stmt (wireRTIdsAt (Array.size p)) w in2S advQS advAS outS
        advAMaxBits outMaxBits resumeId handle2Id finishId)] =
      stmtCodeLen (drv2Stage1Stmt (wireRTIdsAt (Array.size p)) w in1S advQS advAS chS
        advAMaxBits chMaxBits initId handle1Id earlyPauseId) + 1 +
      (stmtCodeLen (drv2Stage2Stmt (wireRTIdsAt (Array.size p)) w in2S advQS advAS outS
        advAMaxBits outMaxBits resumeId handle2Id finishId) + 1) := by
    simp [totalInstrs, compileFunc_size]
  rw [hTwo]
  have hP := totalInstrs_compileFProg_le w lo p
  have h1 := drv2Stage1Stmt_codeLen_le (wireRTIdsAt (Array.size p)) w in1S advQS advAS chS
    advAMaxBits chMaxBits initId handle1Id earlyPauseId
  have h2 := drv2Stage2Stmt_codeLen_le (wireRTIdsAt (Array.size p)) w in2S advQS advAS outS
    advAMaxBits outMaxBits resumeId handle2Id finishId
  have hSum := Nat.add_le_add hP (Nat.add_le_add (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h2 1))
  refine Nat.le_trans hSum ?_
  have hRearr : 50 * FProg.size p + progSumLocals p + Array.size p + 317 +
      (175 + 50 * in1S.size + 75 * advQS.size + 25 * advAS.size + 50 * chS.size + 1 +
       (155 + 50 * in2S.size + 100 * advQS.size + 50 * advAS.size + 50 * outS.size + 1)) =
      50 * FProg.size p + progSumLocals p + Array.size p + 649 +
        50 * in1S.size + 50 * in2S.size + 175 * advQS.size +
        75 * advAS.size + 50 * chS.size + 50 * outS.size := by
    rw [show 175 * advQS.size = 75 * advQS.size + 100 * advQS.size from by
          change (75 + 100) * advQS.size = _; exact Nat.add_mul 75 100 _,
        show 75 * advAS.size = 25 * advAS.size + 50 * advAS.size from by
          change (25 + 50) * advAS.size = _; exact Nat.add_mul 25 50 _]
    change _ = _ + _ + _ + (317 + 175 + 1 + 155 + 1) + _ + _ + _ + _ + _ + _
    ac_rfl
  rw [hRearr]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (by decide) _) _) _) _) _) _) _

private theorem drv2CodecRegs_le_inner {a1 a2 a3 a4 b1 b2 b3 b4 : Nat} :
    a1 ≤ max (max (max a1 a2) (max a3 a4)) (max (max b1 b2) (max b3 b4)) ∧
    a2 ≤ max (max (max a1 a2) (max a3 a4)) (max (max b1 b2) (max b3 b4)) ∧
    a3 ≤ max (max (max a1 a2) (max a3 a4)) (max (max b1 b2) (max b3 b4)) ∧
    a4 ≤ max (max (max a1 a2) (max a3 a4)) (max (max b1 b2) (max b3 b4)) ∧
    b1 ≤ max (max (max a1 a2) (max a3 a4)) (max (max b1 b2) (max b3 b4)) ∧
    b2 ≤ max (max (max a1 a2) (max a3 a4)) (max (max b1 b2) (max b3 b4)) ∧
    b3 ≤ max (max (max a1 a2) (max a3 a4)) (max (max b1 b2) (max b3 b4)) ∧
    b4 ≤ max (max (max a1 a2) (max a3 a4)) (max (max b1 b2) (max b3 b4)) :=
  ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)⟩

private theorem drv2MinLo_ge_codec {p : FProg} {d : Nat} {in1S chS in2S outS advQS advAS : WireSchema}
    {k : Nat} (hk : k ≤ drv2CodecRegs in1S chS in2S outS advQS advAS) :
    drvFP + drvScratch + k ≤ drv2MinLo p d in1S chS in2S outS advQS advAS :=
  Nat.add_le_add_left (Nat.le_trans hk (Nat.le_max_right _ _)) _

private theorem drv2MinLo_ge_reg {p : FProg} {d : Nat} {in1S chS in2S outS advQS advAS : WireSchema}
    {k : Nat} (hk : k + rtMaxRegs ≤ drv2CodecRegs in1S chS in2S outS advQS advAS) :
    drvFP + drvScratch + k + rtMaxRegs ≤ drv2MinLo p d in1S chS in2S outS advQS advAS := by
  rw [Nat.add_assoc]; exact drv2MinLo_ge_codec hk

private theorem drv2MinLo_ge_stack (p : FProg) (d : Nat) (in1S chS in2S outS advQS advAS : WireSchema) :
    drvFP + drvScratch + progMaxOwnRegs p + d * (progMaxLocals p + 8) ≤
      drv2MinLo p d in1S chS in2S outS advQS advAS := by
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_max_left _ _) _

theorem drv2Prog_fitsW {w lo advAMaxBits chMaxBits outMaxBits
      initId handle1Id earlyPauseId resumeId handle2Id finishId : Nat}
    {p : FProg} {in1S chS in2S outS advQS advAS : WireSchema}
    (hw : 64 ≤ w) (hW : Fits w w) (hLo : Fits w lo) (hWF : p.wf w)
    (hSize : Fits w (Array.size p + 9))
    (hRegs : progMaxOwnRegs p + progMaxLocals p < 2 ^ 32)
    (hCodeFit : ∀ i (hi : i < Array.size p), Fits w (p[i].nLocals + 50 * p[i].body.size + 1))
    (hI1S : in1S.fitsW w) (hChS : chS.fitsW w) (hI2S : in2S.fitsW w)
    (hOS : outS.fitsW w) (hQS : advQS.fitsW w) (hAS : advAS.fitsW w)
    (hIds : initId < Array.size p ∧ handle1Id < Array.size p ∧ earlyPauseId < Array.size p ∧
            resumeId < Array.size p ∧ handle2Id < Array.size p ∧ finishId < Array.size p)
    (hFitAW : Fits w (wordsFor w advAMaxBits))
    (hFitChW : Fits w (wordsFor w chMaxBits))
    (hFitOW : Fits w (wordsFor w outMaxBits))
    (hSc : drvScratch + drv2CodecRegs in1S chS in2S outS advQS advAS < 2 ^ 32)
    (hLen1 : Fits w (176 + 50 * in1S.size + 75 * advQS.size + 25 * advAS.size + 50 * chS.size))
    (hLen2 : Fits w (156 + 50 * in2S.size + 100 * advQS.size + 50 * advAS.size + 50 * outS.size)) :
    progFitsW w (drv2Prog w lo p in1S chS in2S outS advQS advAS advAMaxBits chMaxBits outMaxBits
      initId handle1Id earlyPauseId resumeId handle2Id finishId) := by
  apply progFitsW_append (progFitsW_compileFProg hw hW hLo hWF hSize hRegs hCodeFit)
  have hRT := wireRTIdsAt_fitsW hSize
  have f : ∀ x, x < 2 ^ 32 → Fits w x := fun _ hx => fits_lt32 hw hx
  have hScB : drvScratch + decScratchRegs .bool + rtMaxRegs < 2 ^ 32 := by decide
  have hM := drv2CodecRegs_le_inner (a1 := decScratchRegs in1S) (a2 := decScratchRegs in2S)
    (a3 := decScratchRegs advQS) (a4 := decScratchRegs .bool)
    (b1 := encScratchRegs advQS) (b2 := encScratchRegs advAS)
    (b3 := encScratchRegs chS) (b4 := encScratchRegs outS)
  have hSc' : drvScratch + (max (max (max (decScratchRegs in1S) (decScratchRegs in2S))
      (max (decScratchRegs advQS) (decScratchRegs .bool)))
      (max (max (encScratchRegs advQS) (encScratchRegs advAS))
        (max (encScratchRegs chS) (encScratchRegs outS))) + rtMaxRegs) < 2 ^ 32 := hSc
  have hScI1 : drvScratch + decScratchRegs in1S + rtMaxRegs < 2 ^ 32 := drvSc_lt_of_le hSc' hM.1
  have hScI2 : drvScratch + decScratchRegs in2S + rtMaxRegs < 2 ^ 32 := drvSc_lt_of_le hSc' hM.2.1
  have hScQD : drvScratch + decScratchRegs advQS + rtMaxRegs < 2 ^ 32 := drvSc_lt_of_le hSc' hM.2.2.1
  have hScQE : drvScratch + encScratchRegs advQS + rtMaxRegs < 2 ^ 32 := drvSc_lt_of_le hSc' hM.2.2.2.2.1
  have hScAE : drvScratch + encScratchRegs advAS + rtMaxRegs < 2 ^ 32 := drvSc_lt_of_le hSc' hM.2.2.2.2.2.1
  have hScCh : drvScratch + encScratchRegs chS + rtMaxRegs < 2 ^ 32 := drvSc_lt_of_le hSc' hM.2.2.2.2.2.2.1
  have hScO  : drvScratch + encScratchRegs outS + rtMaxRegs < 2 ^ 32 := drvSc_lt_of_le hSc' hM.2.2.2.2.2.2.2
  apply progFitsW_pair
  · have hBody1 : DrvStmtFitsW w (drv2Stage1Stmt (wireRTIdsAt (Array.size p)) w in1S advQS advAS chS
        advAMaxBits chMaxBits initId handle1Id earlyPauseId) := by
      have hFitId : ∀ id, id < Array.size p → Fits w id :=
        fun _ hid => CompileOps.fits_of_le (Nat.le_trans (Nat.le_of_lt hid) (Nat.le_add_right _ 9)) hSize
      refine ⟨stmtFitsW_drvDecode hw hRT hI1S (by decide) (by decide) hScI1,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨hFitId _ hIds.1, f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        trivial,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), ?_⟩,
        stmtFitsW_drvCopyFromBank0 hw hW (by decide) (by decide),
        stmtFitsW_drvDecode hw hRT trivial (by decide) (by decide) hScB,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨hFitId _ hIds.2.2.1, f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        stmtFitsW_drvEncode hw hRT hChS hFitChW hScCh,
        ⟨f _ (by decide), f _ (by decide)⟩⟩
      exact ⟨⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        stmtFitsW_drvCopyFromBank0 hw hW (by decide) (by decide),
        stmtFitsW_drvDecode hw hRT hQS (by decide) (by decide) hScQD,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨hFitId _ hIds.2.1, f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide),
          ⟨stmtFitsW_drvEncodeAns hw hRT hQS hAS hFitAW hScQE hScAE,
           stmtFitsW_drvCopyToBank0 hw hW,
           ⟨f _ (by decide), f _ (by decide)⟩,
           ⟨f _ (by decide), f _ (by decide)⟩,
           trivial,
           ⟨f _ (by decide), f _ (by decide)⟩⟩,
          ⟨⟨f _ (by decide), f _ (by decide)⟩,
           ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
           ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
           ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
           ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
           stmtFitsW_drvEncode hw hRT hChS hFitChW hScCh,
           ⟨f _ (by decide), f _ (by decide)⟩⟩⟩⟩
    have hCL := drv2Stage1Stmt_codeLen_le (wireRTIdsAt (Array.size p)) w in1S advQS advAS chS
      advAMaxBits chMaxBits initId handle1Id earlyPauseId
    exact drvStmtFitsW_compileFunc hBody1 (CompileOps.fits_of_le
      (Nat.le_trans (Nat.add_le_add_right hCL 1) (Nat.le_of_eq (by change _ = (175 + 1) + _ + _ + _ + _; ac_rfl))) hLen1)
  · have hBody2 : DrvStmtFitsW w (drv2Stage2Stmt (wireRTIdsAt (Array.size p)) w in2S advQS advAS outS
        advAMaxBits outMaxBits resumeId handle2Id finishId) := by
      have hFitId : ∀ id, id < Array.size p → Fits w id :=
        fun _ hid => CompileOps.fits_of_le (Nat.le_trans (Nat.le_of_lt hid) (Nat.le_add_right _ 9)) hSize
      refine ⟨stmtFitsW_drvDecode hw hRT hI2S (by decide) (by decide) hScI2,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨hFitId _ hIds.2.2.2.1, f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide)⟩,
        ⟨f _ (by decide), f _ (by decide),
          ⟨⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
           ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
           stmtFitsW_drvEncodeAns hw hRT hQS hAS hFitAW hScQE hScAE,
           stmtFitsW_drvCopyToBank0 hw hW,
           ⟨f _ (by decide), f _ (by decide)⟩,
           ⟨f _ (by decide), f _ (by decide)⟩,
           trivial,
           stmtFitsW_drvLoopAndFinish hw hW hRT hQS hAS hOS
             (hFitId _ hIds.2.2.2.2.1) (hFitId _ hIds.2.2.2.2.2)
             hFitAW hFitOW hScQD hScQE hScAE hScO⟩,
          ⟨⟨f _ (by decide), f _ (by decide)⟩,
           stmtFitsW_drvEncode hw hRT hOS hFitOW hScO,
           ⟨f _ (by decide), f _ (by decide)⟩⟩⟩⟩
    have hCL := drv2Stage2Stmt_codeLen_le (wireRTIdsAt (Array.size p)) w in2S advQS advAS outS
      advAMaxBits outMaxBits resumeId handle2Id finishId
    exact drvStmtFitsW_compileFunc hBody2 (CompileOps.fits_of_le
      (Nat.le_trans (Nat.add_le_add_right hCL 1) (Nat.le_of_eq (by change _ = (155 + 1) + _ + _ + _ + _; ac_rfl))) hLen2)

theorem drv2Prog_size (w lo : Nat) (p : FProg)
    (in1S chS in2S outS advQS advAS : WireSchema)
    (advAMaxBits chMaxBits outMaxBits initId handle1Id earlyPauseId resumeId handle2Id finishId : Nat) :
    (drv2Prog w lo p in1S chS in2S outS advQS advAS advAMaxBits chMaxBits outMaxBits
      initId handle1Id earlyPauseId resumeId handle2Id finishId).size = Array.size p + 11 := by
  simp [drv2Prog, compileFProg_size]

theorem drv2Prog_stage1 (w lo : Nat) (p : FProg)
    (in1S chS in2S outS advQS advAS : WireSchema)
    (advAMaxBits chMaxBits outMaxBits initId handle1Id earlyPauseId resumeId handle2Id finishId : Nat) :
    (drv2Prog w lo p in1S chS in2S outS advQS advAS advAMaxBits chMaxBits outMaxBits
      initId handle1Id earlyPauseId resumeId handle2Id finishId)[Array.size p + 9]? =
      some (compileFunc (drv2Stage1Stmt (wireRTIdsAt (Array.size p)) w in1S advQS advAS chS
        advAMaxBits chMaxBits initId handle1Id earlyPauseId)) := by
  unfold drv2Prog
  rw [Array.getElem?_append_right (by rw [compileFProg_size])]
  simp [compileFProg_size]

theorem drv2Prog_stage2 (w lo : Nat) (p : FProg)
    (in1S chS in2S outS advQS advAS : WireSchema)
    (advAMaxBits chMaxBits outMaxBits initId handle1Id earlyPauseId resumeId handle2Id finishId : Nat) :
    (drv2Prog w lo p in1S chS in2S outS advQS advAS advAMaxBits chMaxBits outMaxBits
      initId handle1Id earlyPauseId resumeId handle2Id finishId)[Array.size p + 10]? =
      some (compileFunc (drv2Stage2Stmt (wireRTIdsAt (Array.size p)) w in2S advQS advAS outS
        advAMaxBits outMaxBits resumeId handle2Id finishId)) := by
  unfold drv2Prog
  rw [Array.getElem?_append_right (by rw [compileFProg_size]; exact Nat.add_le_add_left (by decide) _)]
  have hSub : Array.size p + 10 - (compileFProg w lo p).size = 1 := by
    rw [compileFProg_size, Nat.add_sub_add_left]
  rw [hSub]; rfl

theorem bootLen_drv2Prog_le (w lo : Nat) (p : FProg)
    (in1S chS in2S outS advQS advAS : WireSchema)
    (advAMaxBits chMaxBits outMaxBits initId handle1Id earlyPauseId resumeId handle2Id finishId : Nat) :
    bootLen (drv2Prog w lo p in1S chS in2S outS advQS advAS advAMaxBits chMaxBits outMaxBits
      initId handle1Id earlyPauseId resumeId handle2Id finishId) ≤
      46 + 3 * (Array.size p + 11) + 12 * drv2TotalInstrsBound p in1S chS in2S outS advQS advAS := by
  unfold bootLen
  rw [drv2Prog_size]
  have hT := drv2Prog_totalInstrs_le w lo p in1S chS in2S outS advQS advAS advAMaxBits chMaxBits outMaxBits
    initId handle1Id earlyPauseId resumeId handle2Id finishId
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 12 hT) _

/-! ## Section 2: Pause/Checkpoint Helpers & Stage-2 VMState Initialization -/

private theorem stmtCodeLen_iteEq (a b : Nat) (sT sE : Stmt) :
    stmtCodeLen (.iteEq a b sT sE) = stmtCodeLen sE + stmtCodeLen sT + 2 := by
  simp only [stmtCodeLen]

/-- Every non-`.yieldAdv` VM step preserves `advSite` unconditionally. -/
private theorem vmStep_nonYield_advSite {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} {st : VMState} {r : VMResult}
    (hMem : some r ∈ support (vmStep (W := W) w prog st))
    (hNY : match r with | .yielded _ => False | _ => True) :
    (CoreLink.vmResultState r).advSite = st.advSite := by
  unfold vmStep at hMem
  cases hF : fetchInstr prog st.curFn st.pc with
  | none => rw [hF] at hMem; simp at hMem
  | some ins =>
      rw [hF] at hMem
      cases ins with
      | const _ _ | bin _ _ _ _ =>
          dsimp only at hMem
          split at hMem
          · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem
            rw [hMem]; rfl
          · simp at hMem
      | mov _ _ | load _ _ _ | store _ _ _ | alloc _ _ | jmp _ | brEq _ _ _ | brLt _ _ _ =>
          dsimp only at hMem
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem
          rw [hMem]; rfl
      | call _ _ =>
          dsimp only [vmCallEnter] at hMem
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem
          rw [hMem]; rfl
      | bulk op _ _ _ =>
          dsimp only at hMem
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem
          rw [hMem]; cases op <;> rfl
      | ret =>
          dsimp only at hMem
          cases hCS : st.callStack with
          | nil => rw [hCS] at hMem; simp at hMem
          | cons frame rest =>
              rcases frame with ⟨rf, rp, ofp⟩
              rw [hCS] at hMem
              simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem
              rw [hMem]; rfl
      | yieldAdv =>
          dsimp only at hMem
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem
          cases hMem; exact False.elim hNY
      | stop kind _ _ =>
          dsimp only at hMem
          cases kind <;> (
            simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem
            rw [hMem]; rfl)
      | rand _ _ =>
          dsimp only at hMem
          simp only [mem_support_bind_iff] at hMem
          rcases hMem with ⟨_, _, hv⟩
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hv
          rw [hv]; rfl
      | query _ _ _ _ =>
          dsimp only at hMem
          simp only [mem_support_bind_iff] at hMem
          rcases hMem with ⟨res?, hres, hEq⟩
          cases res? with
          | none => simp at hEq
          | some st1 =>
              simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hEq
              rw [hEq]
              unfold ISA.vmQueryStep at hres
              dsimp only at hres
              split at hres
              · split at hres
                · simp at hres
                · simp only [mem_support_bind_iff] at hres
                  rcases hres with ⟨ans, _, hans⟩
                  split at hans
                  · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hans
                    rw [hans]; rfl
                  · simp at hans
              · simp at hres

/-- Any `.paused stP` outcome of `vmRun` preserves `advSite` from the start state. -/
private theorem vmRun_paused_advSite {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} :
    ∀ {fuel : Nat} {st stP : VMState} {ptr len : Nat},
      some (.paused stP ptr len) ∈ support (vmRun (W := W) w prog fuel st) →
      stP.advSite = st.advSite
  | 0, _, _, _, _, hMem => by simp [vmRun] at hMem
  | fuel + 1, st, stP, ptr, len, hMem => by
      simp only [vmRun, mem_support_bind_iff] at hMem
      rcases hMem with ⟨r?, hStep, hRest⟩
      cases r? with
      | none => simp at hRest
      | some r =>
          cases r with
          | running st1 =>
              exact (vmRun_paused_advSite hRest).trans (vmStep_nonYield_advSite hStep trivial)
          | yielded _ | halted _ _ _ => simp at hRest
          | paused st1 p1 l1 =>
              simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq,
                VMResult.paused.injEq] at hRest
              rcases hRest with ⟨rfl, rfl, rfl⟩
              exact vmStep_nonYield_advSite hStep trivial

/-- Monotonicity of `.paused` outcomes of `vmRun` with respect to step fuel. -/
private theorem vmRun_mono_paused {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} :
    ∀ {f1 f2 : Nat} {st stP : VMState} {ptr len : Nat},
      some (.paused stP ptr len) ∈ support (vmRun (W := W) w prog f1 st) →
      f1 ≤ f2 →
      some (.paused stP ptr len) ∈ support (vmRun (W := W) w prog f2 st)
  | 0, _, _, _, _, _, hMem, _ => by simp [vmRun] at hMem
  | f1 + 1, f2, st, stP, ptr, len, hMem, hLe => by
      obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_pos f1) hLe)).symm⟩
      simp only [vmRun, mem_support_bind_iff] at hMem ⊢
      rcases hMem with ⟨r?, hStep, hRest⟩
      refine ⟨r?, hStep, ?_⟩
      cases r? with
      | none => exact hRest
      | some r =>
          cases r with
          | running st1 => exact vmRun_mono_paused hRest (Nat.le_of_succ_le_succ hLe)
          | yielded _ | halted _ _ _ | paused _ _ _ => exact hRest

/-- Lift a `.paused` support witness backwards across any `DrvDet` segment to recover `stP.advSite = st0.advSite`. -/
private theorem drvDet_paused_advSite {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords stepB bulkB heapB : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    {E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt}
    {st0 st1 stP : VMState} {sf' ptr len : Nat}
    (d : DrvDet E st0 st1 stepB bulkB heapB)
    (hMem : some (.paused stP ptr len) ∈ support (vmRun (W := specAnsAt W ansBW) w prog sf' st1)) :
    stP.advSite = st0.advSite := by
  let fuel := max stepB (sf' + (st1.steps - st0.steps))
  have h1 := d.hRun fuel (Nat.le_max_left _ _)
  have h2 := vmRun_mono_paused hMem (f2 := fuel - (st1.steps - st0.steps))
    (Nat.le_sub_of_add_le (Nat.le_max_right stepB _))
  rw [← h1] at h2
  exact vmRun_paused_advSite h2

/-- Lift a `.paused` witness from a `DrvDet` followed by `.stop .pause drvRBuf drvRPos`. -/
private theorem drvDet_stopPause_mem {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords stepB bulkB heapB drvFn stopPC : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    {E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt}
    {st0 st1 : VMState}
    (d : DrvDet E st0 st1 stepB bulkB heapB)
    (hFetch : fetchInstr prog drvFn stopPC = some (.stop .pause drvRBuf drvRPos))
    (hFn1 : st1.curFn = drvFn) (hPC1 : st1.pc = stopPC) :
    let stP := { st1 with steps := st1.steps + 1, bulkWords := st1.bulkWords + wordsFor w (st1.reg drvRPos) }
    some (.paused stP (st1.reg drvRBuf) (st1.reg drvRPos)) ∈
      support (vmRun (W := specAnsAt W ansBW) w prog (stepB + 1) st0) := by
  intro stP
  rw [d.hRun (stepB + 1) (Nat.le_succ _)]
  have hPos : 1 ≤ stepB + 1 - (st1.steps - st0.steps) :=
    Nat.le_sub_of_add_le' (Nat.add_le_add_right d.hStB 1)
  obtain ⟨f', hf'⟩ : ∃ f', stepB + 1 - (st1.steps - st0.steps) = f' + 1 :=
    ⟨stepB + 1 - (st1.steps - st0.steps) - 1, (Nat.sub_add_cancel hPos).symm⟩
  rw [hf']
  have hStep : vmStep (W := specAnsAt W ansBW) w prog st1 =
      pure (some (.paused stP (st1.reg drvRBuf) (st1.reg drvRPos))) := by
    simp [vmStep, hFn1, hPC1, hFetch, stP]
  simp [vmRun, hStep]

/-- Coroutine `FunVM` call combinator that additionally supplies a backward `.paused` support lift
    (used by Stage 1 to prove `stP.advSite = st0.advSite` without modifying `Compile.lean`). -/
private theorem drvCall_coro_liftPaused {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {AdvSt α β : Type}
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn callPC fnId fuel callDepth yf sf curSite : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W} {argVals : List FVal}
    {comp : OracleComp (unifSpec + W) α} {kComp : α → OracleComp (unifSpec + specAnsAt W ansBW) β}
    {budget : FCost} {CallPost : α → FVal → Prop}
    {EndPost : Option (VMCoroResult AdvSt) → β → Prop}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p (wireRTIdsAt (Array.size p)))
    (hDrvGe : Array.size p + 9 ≤ drvFn) (hDrvLt : drvFn < prog.size)
    (hStopLt : callPC + 1 < prog[drvFn].size)
    (hOracle : OracleHandlerSoundOnAns ansBW w maxAnsWords (progStepMult p) oracleSem)
    (hFnId : fnId < Array.size p)
    (hFetchCall : fetchInstr prog drvFn callPC = some (.call fnId drvScratch))
    {st0 : VMState} {cur : AdvCursor AdvSt}
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = callPC)
    (hFp0 : st0.fp = drvFP) (hCS0 : st0.callStack = [])
    (hArity : argVals.length = p[fnId].arity)
    (hStackH : drvFP + drvScratch + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo)
    (hLoHp : lo ≤ st0.hp) (hHpB : st0.hp + budget.heap ≤ maxAddr)
    (hCSH : callDepth + 2 ≤ maxCallDepth) (hUnit : UnitAt lo st0)
    (hArgsRepr : ∀ i (hi : i < p[fnId].arity),
      ReprFVal w st0.mem lo st0.hp (st0.mem (drvFP + drvScratch + i)) (argVals[i]'(hArity.symm ▸ hi)))
    (hCallOk : FunCallOk w ansBW oracleSem p hFnId fuel callDepth argVals comp budget CallPost)
    (hFuel : drvCallSteps p fnId budget ≤ sf)
    (hContSafe : ∀ st' env' c y,
      DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c →
      CallPost y (env' 0) →
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) (sf - (st'.steps - st0.steps)) st' curSite cur)
    (hContCoup : ∀ st' env' c y,
      DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c →
      CallPost y (env' 0) →
      (∀ sf' stP ptr len,
        some (.paused stP ptr len) ∈ support (vmRun (W := specAnsAt W ansBW) w prog sf' st') →
        ∃ fuel0, some (.paused stP ptr len) ∈ support (vmRun (W := specAnsAt W ansBW) w prog fuel0 st0)) →
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) (sf - (st'.steps - st0.steps)) st' cur)
        (kComp y) EndPost) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st0 curSite cur ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 cur)
      (simulateQ (restrictAnsAt (spec := W) ansBW) comp >>= kComp) EndPost := by
  let W' := specAnsAt W ansBW
  rcases drvCall_exec E hDrvGe hDrvLt hStopLt hOracle hFnId hFetchCall hFn0 hPC0 hFp0 hCS0
      hArity hStackH hLoHp hHpB hCSH hUnit hArgsRepr hCallOk with
    ⟨joint, hNoNone, hRunJ, hCoupJ, hSafeJ⟩
  have hLift : ∀ st' env' c, some (st', env', c) ∈ support joint →
      ∀ sf' stP ptr len,
        some (.paused stP ptr len) ∈ support (vmRun (W := W') w prog sf' st') →
        ∃ fuel0, some (.paused stP ptr len) ∈ support (vmRun (W := W') w prog fuel0 st0) := by
    intro st' env' c hMemX sf' stP ptr len hMemP
    let fuel0 := max (drvCallSteps p fnId budget) (sf' + (st'.steps - st0.steps))
    refine ⟨fuel0, ?_⟩
    rw [hRunJ fuel0 (Nat.le_max_left _ _), mem_support_bind_iff]
    exact ⟨some (st', env', c), hMemX, vmRun_mono_paused hMemP (Nat.le_sub_of_add_le (Nat.le_max_right _ _))⟩
  have hJointSup : ∀ optX ∈ support joint, ∃ st' env' c y,
      optX = some (st', env', c) ∧ DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c ∧
      CallPost y (env' 0) := by
    rcases hCoupJ with ⟨cJ, h1, _, hR⟩
    intro optX hX
    rw [h1, support_map, Set.mem_image] at hX
    rcases hX with ⟨pair, hp, rfl⟩
    rcases hR pair hp with ⟨st', env', c, hEq, hP, hPost⟩
    exact ⟨st', env', c, pair.2, hEq, hP, hPost⟩
  constructor
  · refine ⟨hSafeJ sf fun st' env' c y hP hPost _ => (hContSafe st' env' c y hP hPost).1, fun r? hr? => ?_⟩
    rw [hRunJ sf hFuel, mem_support_bind_iff] at hr?
    rcases hr? with ⟨optX, hMemX, hMemR⟩
    rcases hJointSup optX hMemX with ⟨st', env', c, y, rfl, hP, hPost⟩
    dsimp only at hMemR
    have hAfter := (hContSafe st' env' c y hP hPost).2 r? hMemR
    cases r? with
    | none => trivial
    | some res =>
        cases res with
        | running _ | halted _ _ _ => trivial
        | paused stP _ _ =>
            cases cur with
            | ready _ => intro a ha; exact (hAfter a ha).trans (congrFun hP.hB0 a)
            | awaitingAns _ | halted => trivial
        | yielded stY =>
            have hSubY : sf - (stY.steps - st0.steps) = sf - (st'.steps - st0.steps) - (stY.steps - st'.steps) :=
              (nat_sub_sub_chain hP.hStLe (vmRun_yielded_steps_le hMemR)).symm
            rcases hAfter with ⟨hSite, hReady, hNext⟩
            refine ⟨hSite, ?_, ?_⟩
            · cases cur with
              | ready _ => intro a ha; exact (hReady a ha).trans (congrFun hP.hB0 a)
              | awaitingAns _ | halted => trivial
            · cases cur with
              | ready aSt =>
                  dsimp only at hNext ⊢
                  intro op? hop?; have hOp := hNext op? hop?
                  cases op? with | none => exact hOp | some op => cases op <;> simpa only [hSubY] using hOp
              | awaitingAns res =>
                  dsimp only at hNext ⊢
                  rw [show stY.bank0 = stY.bank0 from rfl]
                  cases hRes : res stY.bank0 stY.outLen with
                  | none => trivial
                  | some aSt =>
                      rw [hRes] at hNext
                      intro op? hop?; have hOp := hNext op? hop?
                      cases op? with | none => exact hOp | some op => cases op <;> simpa only [hSubY] using hOp
              | halted => trivial
  · have hEqW : vmRunWithAdv (W := W') w prog burst (yf + 1) sf st0 cur =
        joint >>= fun optX =>
          match optX with
          | none => pure none
          | some (st', _, _) =>
              vmRunWithAdv (W := W') w prog burst (yf + 1) (sf - (st'.steps - st0.steps)) st' cur := by
      simp only [vmRunWithAdv, hRunJ sf hFuel, bind_assoc]
      apply oracleComp_bind_congr
      intro optX hMemX
      rcases hJointSup optX hMemX with ⟨st', env', c, y, rfl, hP, _⟩
      dsimp only
      apply oracleComp_bind_congr
      intro r? hr?
      cases r? with
      | none => rfl
      | some res =>
          cases res with
          | running _ | halted _ _ _ | paused _ _ _ => rfl
          | yielded stY =>
              have hSubY : sf - (stY.steps - st0.steps) = sf - (st'.steps - st0.steps) - (stY.steps - st'.steps) :=
                (nat_sub_sub_chain hP.hStLe (vmRun_yielded_steps_le hr?)).symm
              dsimp only
              split
              · rfl
              · apply oracleComp_bind_congr
                intro op? _
                cases op? with
                | none => rfl
                | some op => cases op <;> simp only [hSubY]
    rw [hEqW]
    have hCoupJ' : CoupledR (W := W') joint (simulateQ (restrictAnsAt (spec := W) ansBW) comp)
        (fun optX y => ∃ st' env' c, optX = some (st', env', c) ∧
          some (st', env', c) ∈ support joint ∧
          DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c ∧ CallPost y (env' 0)) := by
      rcases hCoupJ with ⟨cJ, h1, h2, hR⟩
      refine ⟨cJ, h1, h2, fun pair hp => ?_⟩
      rcases hR pair hp with ⟨st', env', c, hEq, hP, hPost⟩
      have hMemJ : some (st', env', c) ∈ support joint := by
        rw [h1, support_map, Set.mem_image]
        exact ⟨pair, hp, hEq⟩
      exact ⟨st', env', c, hEq, hMemJ, hP, hPost⟩
    exact coupledR_bind hCoupJ' fun optX y ⟨st', env', c, hEq, hMemJ, hP, hPost⟩ => by
      subst hEq
      exact hContCoup st' env' c y hP hPost (hLift st' env' c hMemJ)

/-- Reusable 2-load tagged-value unpacker: `.load drvRTag drvScratch 1 ;; .load drvRTmp1 drvScratch 2`. -/
private theorem drvUnpackTagged_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn basePC tag : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {pay : FVal}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hLo : drvFP + drvScratch ≤ lo)
    {st0 : VMState}
    (hC0 : fetchInstr prog drvFn basePC = some (.load drvRTag drvScratch 1))
    (hC1 : fetchInstr prog drvFn (basePC + 1) = some (.load drvRTmp1 drvScratch 2))
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = basePC) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hHpMax : st0.hp ≤ maxAddr)
    (hTag : ReprFVal w st0.mem lo st0.hp (st0.reg drvScratch) (.tagged tag pay)) :
    ∃ st2 : VMState,
      st2.curFn = drvFn ∧ st2.pc = basePC + 2 ∧ st2.fp = drvFP ∧ st2.callStack = [] ∧
      st2.bank0 = st0.bank0 ∧ st2.hp = st0.hp ∧
      st2.reg drvRTag = tag ∧
      ReprFVal w st2.mem lo st2.hp (st2.reg drvRTmp1) pay ∧
      (∀ a, a ≠ drvFP + drvRTag → a ≠ drvFP + drvRTmp1 → st2.mem a = st0.mem a) ∧
      DrvDet E st0 st2 2 0 0 := by
  have hTI := ReprFVal.tagged_iff.mp hTag
  have hTLo : lo ≤ st0.reg drvScratch := hTI.1
  have hTHp : st0.reg drvScratch + 3 ≤ st0.hp := hTI.2.1
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLo (Nat.le_trans hTLo (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_trans hTHp hHpMax)))
  have d0 := drvStep_load E (st := st0) (by rw [hFn0, hPC0]; exact hC0)
    (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hFp0]; exact hMaxSc)
    (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) (Nat.le_trans hTHp hHpMax))
    (by rw [hCS0]; simp)
  let st1 := { st0.setReg drvRTag (st0.mem (st0.reg drvScratch + 1)) with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hFp1 : st1.fp = drvFP := hFp0
  have hPC1 : st1.pc = basePC + 1 := by change st0.pc + 1 = basePC + 1; rw [hPC0]
  have hSc1 : st1.reg drvScratch = st0.reg drvScratch := by
    unfold VMState.reg; rw [hFp1, hFp0]
    simp only [st1, VMState.setReg, hFp0, Function.update_of_ne (by decide : drvFP + drvScratch ≠ drvFP + drvRTag)]
  have d1 := drvStep_load E (st := st1) (by rw [show st1.curFn = drvFn from hFn0, hPC1]; exact hC1)
    (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hFp1]; exact hMaxSc)
    (by rw [hSc1]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _) (Nat.le_trans hTHp hHpMax))
    (by rw [show st1.callStack = [] from hCS0]; simp)
  let st2 := { st1.setReg drvRTmp1 (st1.mem (st1.reg drvScratch + 2)) with pc := st1.pc + 1, steps := st1.steps + 1 }
  have hFp2 : st2.fp = drvFP := hFp0
  have hMemOut : ∀ a, a ≠ drvFP + drvRTag → a ≠ drvFP + drvRTmp1 → st2.mem a = st0.mem a := fun a h1 h2 => by
    simp only [st2, st1, VMState.setReg, hFp0, Function.update_of_ne h2, Function.update_of_ne h1]
  have hPresHeap : ∀ a, lo ≤ a → a < st0.hp → st2.mem a = st0.mem a := fun a h1 _ =>
    hMemOut a (fp_reg_ne_of_lo hLo (by decide) h1) (fp_reg_ne_of_lo hLo (by decide) h1)
  refine ⟨st2, hFn0, by change st1.pc + 1 = basePC + 2; rw [hPC1], hFp2, hCS0, rfl, rfl, ?_, ?_, hMemOut, d0.trans d1⟩
  · change st2.mem (st2.fp + drvRTag) = tag; rw [hFp2]
    simp only [st2, st1, VMState.setReg, hFp0,
      Function.update_of_ne (by decide : drvFP + drvRTag ≠ drvFP + drvRTmp1), Function.update_self]
    exact hTI.2.2.2.1
  · have hV : st2.reg drvRTmp1 = st0.mem (st0.reg drvScratch + 2) := by
      change st2.mem (st2.fp + drvRTmp1) = _; rw [hFp2]
      simp only [st2, VMState.setReg, hFp1, Function.update_self]
      rw [hSc1]
      simp only [st1, VMState.setReg, hFp0,
        Function.update_of_ne (fp_reg_ne_of_lo (r := drvRTag) hLo (by decide) (Nat.le_trans hTLo (Nat.le_add_right _ 2)))]
    rw [hV]; exact hTI.2.2.2.2.2.mono_hp le_rfl hPresHeap

/-- Reusable 5-instruction checkpoint save block:
    `.const drvRTmp2 0 ;; .store drvRTmp2 0 drvRSt ;; .store drvRTmp2 1 r1 ;; .store drvRTmp2 2 r2 ;; .store drvRTmp2 3 r3`.
    Handles both pause-on-query (`r1=drvRSite, r2=drvROutPtr, r3=drvRQ`) and early-pause (`r1=r2=r3=drvRTmp2`, storing `0`). -/
private theorem drvSaveCkpt_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn basePC r1 r2 r3 : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hLo : drvFP + drvScratch ≤ lo)
    (hR1 : r1 < drvScratch) (hR2 : r2 < drvScratch) (hR3 : r3 < drvScratch)
    {st0 : VMState}
    (hC0 : fetchInstr prog drvFn basePC = some (.const drvRTmp2 0))
    (hC1 : fetchInstr prog drvFn (basePC + 1) = some (.store drvRTmp2 0 drvRSt))
    (hC2 : fetchInstr prog drvFn (basePC + 2) = some (.store drvRTmp2 1 r1))
    (hC3 : fetchInstr prog drvFn (basePC + 3) = some (.store drvRTmp2 2 r2))
    (hC4 : fetchInstr prog drvFn (basePC + 4) = some (.store drvRTmp2 3 r3))
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = basePC) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hHpMax : st0.hp ≤ maxAddr) (hLoHp : lo ≤ st0.hp) :
    ∃ st5 : VMState,
      st5.curFn = drvFn ∧ st5.pc = basePC + 5 ∧ st5.fp = drvFP ∧ st5.callStack = [] ∧
      st5.bank0 = st0.bank0 ∧ st5.hp = st0.hp ∧
      st5.mem 0 = st0.reg drvRSt ∧
      st5.mem 1 = (if r1 = drvRTmp2 then 0 else st0.reg r1) ∧
      st5.mem 2 = (if r2 = drvRTmp2 then 0 else st0.reg r2) ∧
      st5.mem 3 = (if r3 = drvRTmp2 then 0 else st0.reg r3) ∧
      (∀ a, drvFP ≤ a → a ≠ drvFP + drvRTmp2 → st5.mem a = st0.mem a) ∧
      DrvDet E st0 st5 5 0 0 := by
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLo (Nat.le_trans hLoHp hHpMax)
  have h3Max : 3 ≤ maxAddr := Nat.le_trans (by decide : 3 ≤ drvFP + drvScratch) hMaxSc
  have d0 := drvStep_const E (st := st0) (by rw [hFn0, hPC0]; exact hC0)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS0]; simp)
  let st1 := { st0.setReg drvRTmp2 0 with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hFp1 : st1.fp = drvFP := hFp0
  have hPC1 : st1.pc = basePC + 1 := by change st0.pc + 1 = basePC + 1; rw [hPC0]
  have hZ1 : st1.reg drvRTmp2 = 0 := by
    change st1.mem (st1.fp + drvRTmp2) = 0; rw [hFp1]; simp only [st1, VMState.setReg, hFp0, Function.update_self]
  have hReg1 : ∀ r, r ≠ drvRTmp2 → st1.reg r = st0.reg r := fun r hr => by
    unfold VMState.reg; rw [hFp1, hFp0]
    simp only [st1, VMState.setReg, hFp0, Function.update_of_ne (fun h => hr (Nat.add_left_cancel h))]
  have d1 := drvStep_store E (st := st1) (by rw [show st1.curFn = drvFn from hFn0, hPC1]; exact hC1)
    (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hZ1]; exact Nat.zero_le _) (by rw [show st1.callStack = [] from hCS0]; simp)
  let st2 := { st1.writeMem (st1.reg drvRTmp2 + 0) (st1.reg drvRSt) with pc := st1.pc + 1, steps := st1.steps + 1 }
  have hFp2 : st2.fp = drvFP := hFp0
  have hPC2 : st2.pc = basePC + 2 := by change st1.pc + 1 = basePC + 2; rw [hPC1]
  have hReg2 : ∀ r, st2.reg r = st1.reg r := fun r => by
    unfold VMState.reg; rw [hFp2, hFp1]
    simp only [st2, VMState.writeMem, hZ1,
      Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 + 0 < drvFP) (Nat.le_add_right _ _)))]
  have d2 := drvStep_store E (st := st2) (by rw [show st2.curFn = drvFn from hFn0, hPC2]; exact hC2)
    (by rw [hFp2]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp2]; exact fp_reg_le hMaxSc (Nat.le_of_lt hR1))
    (by rw [hReg2, hZ1]; exact Nat.le_trans (by decide : 0 + 1 ≤ 3) h3Max) (by rw [show st2.callStack = [] from hCS0]; simp)
  let st3 := { st2.writeMem (st2.reg drvRTmp2 + 1) (st2.reg r1) with pc := st2.pc + 1, steps := st2.steps + 1 }
  have hFp3 : st3.fp = drvFP := hFp0
  have hPC3 : st3.pc = basePC + 3 := by change st2.pc + 1 = basePC + 3; rw [hPC2]
  have hReg3 : ∀ r, st3.reg r = st1.reg r := fun r => by
    rw [← hReg2 r]; unfold VMState.reg; rw [hFp3, hFp2]
    simp only [st3, VMState.writeMem, hReg2, hZ1,
      Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 + 1 < drvFP) (Nat.le_add_right _ _)))]
  have d3 := drvStep_store E (st := st3) (by rw [show st3.curFn = drvFn from hFn0, hPC3]; exact hC3)
    (by rw [hFp3]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp3]; exact fp_reg_le hMaxSc (Nat.le_of_lt hR2))
    (by rw [hReg3, hZ1]; exact Nat.le_trans (by decide : 0 + 2 ≤ 3) h3Max) (by rw [show st3.callStack = [] from hCS0]; simp)
  let st4 := { st3.writeMem (st3.reg drvRTmp2 + 2) (st3.reg r2) with pc := st3.pc + 1, steps := st3.steps + 1 }
  have hFp4 : st4.fp = drvFP := hFp0
  have hPC4 : st4.pc = basePC + 4 := by change st3.pc + 1 = basePC + 4; rw [hPC3]
  have hReg4 : ∀ r, st4.reg r = st1.reg r := fun r => by
    rw [← hReg3 r]; unfold VMState.reg; rw [hFp4, hFp3]
    simp only [st4, VMState.writeMem, hReg3, hZ1,
      Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 + 2 < drvFP) (Nat.le_add_right _ _)))]
  have d4 := drvStep_store E (st := st4) (by rw [show st4.curFn = drvFn from hFn0, hPC4]; exact hC4)
    (by rw [hFp4]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp4]; exact fp_reg_le hMaxSc (Nat.le_of_lt hR3))
    (by rw [hReg4, hZ1]; exact h3Max) (by rw [show st4.callStack = [] from hCS0]; simp)
  let st5 := { st4.writeMem (st4.reg drvRTmp2 + 3) (st4.reg r3) with pc := st4.pc + 1, steps := st4.steps + 1 }
  have hPC5 : st5.pc = basePC + 5 := by change st4.pc + 1 = basePC + 5; rw [hPC4]
  have hVal : ∀ r, st1.reg r = if r = drvRTmp2 then 0 else st0.reg r := fun r => by
    split
    · rename_i heq; subst heq; exact hZ1
    · rename_i hne; exact hReg1 r hne
  have hM5_eq : st5.mem 3 = st1.reg r3 := by
    change Function.update st4.mem (st4.reg drvRTmp2 + 3) (st4.reg r3) 3 = _; rw [hReg4, hZ1, hReg4]; simp
  have hM5_ne : ∀ a ≠ 3, st5.mem a = st4.mem a := fun a ha => by
    change Function.update st4.mem (st4.reg drvRTmp2 + 3) (st4.reg r3) a = _; rw [hReg4, hZ1]; exact Function.update_of_ne ha _ _
  have hM4_eq : st4.mem 2 = st1.reg r2 := by
    change Function.update st3.mem (st3.reg drvRTmp2 + 2) (st3.reg r2) 2 = _; rw [hReg3, hZ1, hReg3]; simp
  have hM4_ne : ∀ a ≠ 2, st4.mem a = st3.mem a := fun a ha => by
    change Function.update st3.mem (st3.reg drvRTmp2 + 2) (st3.reg r2) a = _; rw [hReg3, hZ1]; exact Function.update_of_ne ha _ _
  have hM3_eq : st3.mem 1 = st1.reg r1 := by
    change Function.update st2.mem (st2.reg drvRTmp2 + 1) (st2.reg r1) 1 = _; rw [hReg2, hZ1, hReg2]; simp
  have hM3_ne : ∀ a ≠ 1, st3.mem a = st2.mem a := fun a ha => by
    change Function.update st2.mem (st2.reg drvRTmp2 + 1) (st2.reg r1) a = _; rw [hReg2, hZ1]; exact Function.update_of_ne ha _ _
  have hM2_eq : st2.mem 0 = st1.reg drvRSt := by
    change Function.update st1.mem (st1.reg drvRTmp2 + 0) (st1.reg drvRSt) 0 = _; rw [hZ1]; simp
  have hM2_ne : ∀ a ≠ 0, st2.mem a = st1.mem a := fun a ha => by
    change Function.update st1.mem (st1.reg drvRTmp2 + 0) (st1.reg drvRSt) a = _; rw [hZ1]; exact Function.update_of_ne ha _ _
  refine ⟨st5, hFn0, hPC5, hFp0, hCS0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, (((d0.trans d1).trans d2).trans d3).trans d4⟩
  · rw [hM5_ne 0 (by decide), hM4_ne 0 (by decide), hM3_ne 0 (by decide), hM2_eq]
    exact hReg1 drvRSt (by decide)
  · rw [hM5_ne 1 (by decide), hM4_ne 1 (by decide), hM3_eq]; exact hVal r1
  · rw [hM5_ne 2 (by decide), hM4_eq]; exact hVal r2
  · rw [hM5_eq]; exact hVal r3
  · intro a hGe hNe
    rw [hM5_ne a (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 3 < drvFP) hGe)),
        hM4_ne a (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < drvFP) hGe)),
        hM3_ne a (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < drvFP) hGe)),
        hM2_ne a (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < drvFP) hGe))]
    simp only [st1, VMState.setReg, hFp0, Function.update_of_ne hNe]

/-- Reusable 7-instruction Stage-2 checkpoint load + resume-arg setup block:
    `.const drvRTmp1 0 ;; .load drvRSt drvRTmp1 0 ;; .load drvRSite drvRTmp1 1 ;;
     .load drvROutPtr drvRTmp1 2 ;; .load drvRQ drvRTmp1 3 ;;
     .mov drvScratch drvRSt ;; .mov (drvScratch + 1) drvRVal`. -/
private theorem drvLoadCkpt_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn basePC : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hLo : drvFP + drvScratch + 2 ≤ lo)
    {st0 : VMState}
    (hC0 : fetchInstr prog drvFn basePC = some (.const drvRTmp1 0))
    (hC1 : fetchInstr prog drvFn (basePC + 1) = some (.load drvRSt drvRTmp1 0))
    (hC2 : fetchInstr prog drvFn (basePC + 2) = some (.load drvRSite drvRTmp1 1))
    (hC3 : fetchInstr prog drvFn (basePC + 3) = some (.load drvROutPtr drvRTmp1 2))
    (hC4 : fetchInstr prog drvFn (basePC + 4) = some (.load drvRQ drvRTmp1 3))
    (hC5 : fetchInstr prog drvFn (basePC + 5) = some (.mov drvScratch drvRSt))
    (hC6 : fetchInstr prog drvFn (basePC + 6) = some (.mov (drvScratch + 1) drvRVal))
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = basePC) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hLoHp : lo ≤ st0.hp) (hHpMax : st0.hp ≤ maxAddr) :
    ∃ st7 : VMState,
      st7.curFn = drvFn ∧ st7.pc = basePC + 7 ∧ st7.fp = drvFP ∧ st7.callStack = [] ∧
      st7.bank0 = st0.bank0 ∧ st7.hp = st0.hp ∧
      st7.reg drvRSite = st0.mem 1 ∧
      st7.reg drvROutPtr = st0.mem 2 ∧
      st7.reg drvRQ = st0.mem 3 ∧
      st7.mem (drvFP + drvScratch) = st0.mem 0 ∧
      st7.mem (drvFP + drvScratch + 1) = st0.reg drvRVal ∧
      (∀ a, lo ≤ a → st7.mem a = st0.mem a) ∧
      DrvDet E st0 st7 7 0 0 := by
  have hLoSc : drvFP + drvScratch ≤ lo := Nat.le_trans (Nat.le_add_right _ 2) hLo
  have hMaxSc2 : drvFP + drvScratch + 2 ≤ maxAddr := Nat.le_trans hLo (Nat.le_trans hLoHp hHpMax)
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans (Nat.le_add_right _ 2) hMaxSc2
  have hMaxSc1 : drvFP + (drvScratch + 1) ≤ maxAddr := by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hMaxSc2
  have h3Max : 3 ≤ maxAddr := Nat.le_trans (by decide : 3 ≤ drvFP + drvScratch) hMaxSc
  have d0 := drvStep_const E (st := st0) (by rw [hFn0, hPC0]; exact hC0)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS0]; simp)
  let st1 := { st0.setReg drvRTmp1 0 with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hFp1 : st1.fp = drvFP := hFp0
  have hPC1 : st1.pc = basePC + 1 := by change st0.pc + 1 = basePC + 1; rw [hPC0]
  have hZ1 : st1.reg drvRTmp1 = 0 := by
    change st1.mem (st1.fp + drvRTmp1) = 0; rw [hFp1]; simp only [st1, VMState.setReg, hFp0, Function.update_self]
  have d1 := drvStep_load E (st := st1) (by rw [show st1.curFn = drvFn from hFn0, hPC1]; exact hC1)
    (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hZ1]; exact Nat.zero_le _) (by rw [show st1.callStack = [] from hCS0]; simp)
  let st2 := { st1.setReg drvRSt (st1.mem (st1.reg drvRTmp1 + 0)) with pc := st1.pc + 1, steps := st1.steps + 1 }
  have hFp2 : st2.fp = drvFP := hFp0
  have hPC2 : st2.pc = basePC + 2 := by change st1.pc + 1 = basePC + 2; rw [hPC1]
  have hZ2 : st2.reg drvRTmp1 = 0 := by
    change st2.mem (st2.fp + drvRTmp1) = 0; rw [hFp2]
    simp only [st2, VMState.setReg, hFp1, Function.update_of_ne (by decide : drvFP + drvRTmp1 ≠ drvFP + drvRSt)]
    simpa [VMState.reg, hFp1] using hZ1
  have d2 := drvStep_load E (st := st2) (by rw [show st2.curFn = drvFn from hFn0, hPC2]; exact hC2)
    (by rw [hFp2]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp2]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hZ2]; exact Nat.le_trans (by decide : 0 + 1 ≤ 3) h3Max) (by rw [show st2.callStack = [] from hCS0]; simp)
  let st3 := { st2.setReg drvRSite (st2.mem (st2.reg drvRTmp1 + 1)) with pc := st2.pc + 1, steps := st2.steps + 1 }
  have hFp3 : st3.fp = drvFP := hFp0
  have hPC3 : st3.pc = basePC + 3 := by change st2.pc + 1 = basePC + 3; rw [hPC2]
  have hZ3 : st3.reg drvRTmp1 = 0 := by
    change st3.mem (st3.fp + drvRTmp1) = 0; rw [hFp3]
    simp only [st3, VMState.setReg, hFp2, Function.update_of_ne (by decide : drvFP + drvRTmp1 ≠ drvFP + drvRSite)]
    simpa [VMState.reg, hFp2] using hZ2
  have d3 := drvStep_load E (st := st3) (by rw [show st3.curFn = drvFn from hFn0, hPC3]; exact hC3)
    (by rw [hFp3]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp3]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hZ3]; exact Nat.le_trans (by decide : 0 + 2 ≤ 3) h3Max) (by rw [show st3.callStack = [] from hCS0]; simp)
  let st4 := { st3.setReg drvROutPtr (st3.mem (st3.reg drvRTmp1 + 2)) with pc := st3.pc + 1, steps := st3.steps + 1 }
  have hFp4 : st4.fp = drvFP := hFp0
  have hPC4 : st4.pc = basePC + 4 := by change st3.pc + 1 = basePC + 4; rw [hPC3]
  have hZ4 : st4.reg drvRTmp1 = 0 := by
    change st4.mem (st4.fp + drvRTmp1) = 0; rw [hFp4]
    simp only [st4, VMState.setReg, hFp3, Function.update_of_ne (by decide : drvFP + drvRTmp1 ≠ drvFP + drvROutPtr)]
    simpa [VMState.reg, hFp3] using hZ3
  have d4 := drvStep_load E (st := st4) (by rw [show st4.curFn = drvFn from hFn0, hPC4]; exact hC4)
    (by rw [hFp4]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp4]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hZ4]; exact h3Max) (by rw [show st4.callStack = [] from hCS0]; simp)
  let st5 := { st4.setReg drvRQ (st4.mem (st4.reg drvRTmp1 + 3)) with pc := st4.pc + 1, steps := st4.steps + 1 }
  have hFp5 : st5.fp = drvFP := hFp0
  have hPC5 : st5.pc = basePC + 5 := by change st4.pc + 1 = basePC + 5; rw [hPC4]
  have d5 := drvStep_mov E (st := st5) (by rw [show st5.curFn = drvFn from hFn0, hPC5]; exact hC5)
    (by rw [hFp5]; exact hMaxSc) (by rw [hFp5]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st5.callStack = [] from hCS0]; simp)
  let st6 := { st5.setReg drvScratch (st5.reg drvRSt) with pc := st5.pc + 1, steps := st5.steps + 1 }
  have hFp6 : st6.fp = drvFP := hFp0
  have hPC6 : st6.pc = basePC + 6 := by change st5.pc + 1 = basePC + 6; rw [hPC5]
  have d6 := drvStep_mov E (st := st6) (by rw [show st6.curFn = drvFn from hFn0, hPC6]; exact hC6)
    (by rw [hFp6]; exact hMaxSc1) (by rw [hFp6]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st6.callStack = [] from hCS0]; simp)
  let st7 := { st6.setReg (drvScratch + 1) (st6.reg drvRVal) with pc := st6.pc + 1, steps := st6.steps + 1 }
  have hPC7 : st7.pc = basePC + 7 := by change st6.pc + 1 = basePC + 7; rw [hPC6]
  have hM1_ne : ∀ a ≠ drvFP + drvRTmp1, st1.mem a = st0.mem a := fun a ha => by
    simp only [st1, VMState.setReg, hFp0, Function.update_of_ne ha]
  have hM2_eq : st2.mem (drvFP + drvRSt) = st1.mem 0 := by
    change Function.update st1.mem (st1.fp + drvRSt) (st1.mem (st1.reg drvRTmp1 + 0)) (drvFP + drvRSt) = _
    rw [hFp1, hZ1]; simp
  have hM2_ne : ∀ a ≠ drvFP + drvRSt, st2.mem a = st1.mem a := fun a ha => by
    simp only [st2, VMState.setReg, hFp1, Function.update_of_ne ha]
  have hM3_eq : st3.mem (drvFP + drvRSite) = st2.mem 1 := by
    change Function.update st2.mem (st2.fp + drvRSite) (st2.mem (st2.reg drvRTmp1 + 1)) (drvFP + drvRSite) = _
    rw [hFp2, hZ2]; simp
  have hM3_ne : ∀ a ≠ drvFP + drvRSite, st3.mem a = st2.mem a := fun a ha => by
    simp only [st3, VMState.setReg, hFp2, Function.update_of_ne ha]
  have hM4_eq : st4.mem (drvFP + drvROutPtr) = st3.mem 2 := by
    change Function.update st3.mem (st3.fp + drvROutPtr) (st3.mem (st3.reg drvRTmp1 + 2)) (drvFP + drvROutPtr) = _
    rw [hFp3, hZ3]; simp
  have hM4_ne : ∀ a ≠ drvFP + drvROutPtr, st4.mem a = st3.mem a := fun a ha => by
    simp only [st4, VMState.setReg, hFp3, Function.update_of_ne ha]
  have hM5_eq : st5.mem (drvFP + drvRQ) = st4.mem 3 := by
    change Function.update st4.mem (st4.fp + drvRQ) (st4.mem (st4.reg drvRTmp1 + 3)) (drvFP + drvRQ) = _
    rw [hFp4, hZ4]; simp
  have hM5_ne : ∀ a ≠ drvFP + drvRQ, st5.mem a = st4.mem a := fun a ha => by
    simp only [st5, VMState.setReg, hFp4, Function.update_of_ne ha]
  have hM6_eq : st6.mem (drvFP + drvScratch) = st5.mem (drvFP + drvRSt) := by
    change Function.update st5.mem (st5.fp + drvScratch) (st5.mem (st5.fp + drvRSt)) (drvFP + drvScratch) = _
    rw [hFp5]; simp
  have hM6_ne : ∀ a ≠ drvFP + drvScratch, st6.mem a = st5.mem a := fun a ha => by
    simp only [st6, VMState.setReg, hFp5, Function.update_of_ne ha]
  have hM7_eq : st7.mem (drvFP + (drvScratch + 1)) = st6.mem (drvFP + drvRVal) := by
    change Function.update st6.mem (st6.fp + (drvScratch + 1)) (st6.mem (st6.fp + drvRVal)) (drvFP + (drvScratch + 1)) = _
    rw [hFp6]; simp
  have hM7_ne : ∀ a ≠ drvFP + (drvScratch + 1), st7.mem a = st6.mem a := fun a ha => by
    simp only [st7, VMState.setReg, hFp6, Function.update_of_ne ha]
  have hLow : ∀ a < drvFP, st4.mem a = st0.mem a ∧ st3.mem a = st0.mem a ∧ st2.mem a = st0.mem a ∧ st1.mem a = st0.mem a := by
    intro a ha
    have h1 : st1.mem a = st0.mem a := hM1_ne a (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)))
    have h2 : st2.mem a = st0.mem a := (hM2_ne a (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)))).trans h1
    have h3 : st3.mem a = st0.mem a := (hM3_ne a (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)))).trans h2
    have h4 : st4.mem a = st0.mem a := (hM4_ne a (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)))).trans h3
    exact ⟨h4, h3, h2, h1⟩
  refine ⟨st7, hFn0, hPC7, hFp0, hCS0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    (((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6⟩
  · change st7.mem (st7.fp + drvRSite) = st0.mem 1; rw [show st7.fp = drvFP from hFp0]
    rw [hM7_ne _ (by decide), hM6_ne _ (by decide), hM5_ne _ (by decide), hM4_ne _ (by decide), hM3_eq]
    exact (hLow 1 (by decide)).2.2.1
  · change st7.mem (st7.fp + drvROutPtr) = st0.mem 2; rw [show st7.fp = drvFP from hFp0]
    rw [hM7_ne _ (by decide), hM6_ne _ (by decide), hM5_ne _ (by decide), hM4_eq]
    exact (hLow 2 (by decide)).2.1
  · change st7.mem (st7.fp + drvRQ) = st0.mem 3; rw [show st7.fp = drvFP from hFp0]
    rw [hM7_ne _ (by decide), hM6_ne _ (by decide), hM5_eq]
    exact (hLow 3 (by decide)).1
  · rw [hM7_ne _ (by decide), hM6_eq, hM5_ne _ (by decide), hM4_ne _ (by decide), hM3_ne _ (by decide), hM2_eq]
    exact (hLow 0 (by decide)).2.2.2
  · rw [Nat.add_assoc, hM7_eq, hM6_ne _ (by decide), hM5_ne _ (by decide), hM4_ne _ (by decide),
        hM3_ne _ (by decide), hM2_ne _ (by decide), hM1_ne _ (by decide)]
    simp only [VMState.reg, hFp0]
  · intro a ha
    have hNe7 : a ≠ drvFP + (drvScratch + 1) := by
      rw [← Nat.add_assoc]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (Nat.le_trans hLo ha))
    have hNe6 : a ≠ drvFP + drvScratch :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (by decide : 1 ≤ 2) _)) (Nat.le_trans hLo ha))
    rw [hM7_ne a hNe7, hM6_ne a hNe6,
        hM5_ne a (fp_reg_ne_of_lo hLoSc (by decide) ha),
        hM4_ne a (fp_reg_ne_of_lo hLoSc (by decide) ha),
        hM3_ne a (fp_reg_ne_of_lo hLoSc (by decide) ha),
        hM2_ne a (fp_reg_ne_of_lo hLoSc (by decide) ha),
        hM1_ne a (fp_reg_ne_of_lo hLoSc (by decide) ha)]

/-- Basic invariants of `mkStage2VMState w fn2Id drvFP stP bs₂`. -/
private theorem mkStage2VMState_props {w fn2Id lo : Nat} (hw : 0 < w)
    (hLo : drvFP + 2 < lo) {stP : VMState} (hLoHp : lo ≤ stP.hp) (bs₂ : List Bool) :
    let st2 := mkStage2VMState w fn2Id drvFP stP bs₂
    st2.curFn = fn2Id ∧ st2.pc = 0 ∧ st2.fp = drvFP ∧ st2.callStack = [] ∧
    st2.hp = stP.hp + wordsFor w bs₂.length ∧
    st2.steps = stP.steps ∧ st2.bulkWords = stP.bulkWords ∧ st2.queries = 0 ∧
    st2.bank0 = stP.bank0 ∧ st2.advSite = stP.advSite ∧
    st2.reg 1 = stP.hp ∧ st2.reg 2 = bs₂.length ∧
    (∀ a, a < drvFP ∨ (lo ≤ a ∧ a < stP.hp) → st2.mem a = stP.mem a) ∧
    BufFits w st2.mem stP.hp (wordsFor w bs₂.length) ∧
    BufSliceEq w st2.mem stP.hp 0 bs₂ := by
  intro st2
  have hLen : (packBits w bs₂).length = wordsFor w bs₂.length := WireCodec.packBits_length hw bs₂
  have hAgree : ∀ a, stP.hp ≤ a → st2.mem a = writeWords stP.mem stP.hp (packBits w bs₂) a := by
    intro a ha
    simp only [st2, mkStage2VMState,
      Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hLo (Nat.le_trans hLoHp ha)) : a ≠ drvFP + 2),
      Function.update_of_ne (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self (drvFP + 1)) (Nat.lt_of_lt_of_le hLo (Nat.le_trans hLoHp ha))) : a ≠ drvFP + 1)]
  refine ⟨rfl, rfl, rfl, rfl, by simp only [st2, mkStage2VMState, hLen],
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [st2, mkStage2VMState, VMState.reg,
      Function.update_of_ne (by decide : drvFP + 1 ≠ drvFP + 2), Function.update_self]
  · simp only [st2, mkStage2VMState, VMState.reg, Function.update_self]
  · intro a ha
    have hlt : a < stP.hp := ha.elim (fun h => Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_of_lt_of_le h (Nat.le_add_right drvFP 2)) hLo) hLoHp) (fun h => h.2)
    have hNe2 : a ≠ drvFP + 2 := ha.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right drvFP 2))) (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le hLo h.1))
    have hNe1 : a ≠ drvFP + 1 := ha.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right drvFP 1))) (fun h => Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self (drvFP + 1)) (Nat.lt_of_lt_of_le hLo h.1)))
    simp only [st2, mkStage2VMState, Function.update_of_ne hNe2, Function.update_of_ne hNe1]
    exact writeWords_of_lt stP.mem stP.hp (packBits w bs₂) hlt
  · intro j hj
    rw [hAgree (stP.hp + j) (Nat.le_add_right _ _)]
    exact WireCodec.bufFits_writeWords_packBits hw stP.mem stP.hp bs₂ j hj
  · intro k hk
    have hEqW : st2.mem (stP.hp + k / w) = writeWords stP.mem stP.hp (packBits w bs₂) (stP.hp + k / w) :=
      hAgree _ (Nat.le_add_right _ _)
    have hS := WireCodec.bufSliceEq_writeWords_packBits hw stP.mem stP.hp bs₂ k hk
    simpa only [WireCodec.memBit, Nat.zero_add, hEqW] using hS


/-! ## Section 3: 2-Stage Split-Aware Specification & Stage-1 Loop Soundness -/

/-- Per-query fixed wire/control step overhead for Stage-1 loop `drv2Stage1LoopBody`
    (excludes the query-dependent `progStepMult p * (handleCost q).steps` term). -/
@[expose] def drvStage1IterBaseSteps (w n_adv advAMaxBits : Nat) (p : FProg) (handle1Id : Nat)
    (advQS advAS : WireSchema) : Nat :=
  36 + drvDecodeSteps advQS n_adv + (p[handle1Id]?.map FFunc.nLocals |>.getD 0) +
    drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits

/-- Per-query fixed bulk-word overhead for Stage-1 loop
    (excludes query-dependent `(handleCost q).bulk`). -/
@[expose] def drvStage1IterBaseBulk (w n_adv advAMaxBits : Nat) : Nat :=
  wordsFor w n_adv + wordsFor w advAMaxBits

/-- Per-query fixed heap overhead for Stage-1 loop
    (excludes query-dependent `(handleCost q).heap`). -/
@[expose] def drvStage1IterBaseHeap (w n_adv advAMaxBits : Nat) (advQS : WireSchema) : Nat :=
  wordsFor w n_adv + decHeapBound advQS n_adv + wordsFor w advAMaxBits

/-- Early-pause tail step budget of `drv2Stage1Stmt` (also dominates pause-on-query tail). -/
@[expose] def drvStage1EarlyPauseSteps (w chMaxBits : Nat) (p : FProg) (earlyPauseId : Nat)
    (chS : WireSchema) (earlyPauseCost : FCost) : Nat :=
  20 + drvDecodeSteps .bool 1 + drvCallSteps p earlyPauseId earlyPauseCost +
    drvEncodeSteps (wordsFor w chMaxBits) chS chMaxBits

/-- Early-pause tail bulk-word budget of `drv2Stage1Stmt` (includes `.stop .pause` output words). -/
@[expose] def drvStage1EarlyPauseBulk (w chMaxBits : Nat) (earlyPauseCost : FCost) : Nat :=
  1 + earlyPauseCost.bulk + wordsFor w chMaxBits

/-- Early-pause tail heap budget of `drv2Stage1Stmt`. -/
@[expose] def drvStage1EarlyPauseHeap (w chMaxBits : Nat) (earlyPauseCost : FCost) : Nat :=
  1 + decHeapBound .bool 1 + earlyPauseCost.heap + wordsFor w chMaxBits

set_option genInjectivity false in
set_option genSizeOf false in
/-- Complete split-aware 2-stage `FunVM` transducer specification aligned 1-to-1 with 6-entry
    `ShcrProg` (`init`, `handle1`, `earlyPause` of arity 1 or 2, `resume`, `handle2`, `finish`),
    parameterized by per-query `handleCost : G.Domain → FCost` and aggregate split budgets
    `(stepB, bulkB, qB, heapB)` for `QueryCostWithin` accounting, feeding directly into
    `funVM_linked2_targetRAMWithin2`. -/
structure FunDriver2Spec {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    {In₁ Ch In₂ Out St : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB : Nat)
    (ansBG : G.Domain → Nat) (ansBW : W.Domain → Nat)
    (init : In₁ → OracleComp (unifSpec + W) St)
    (handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St)))
    (earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St))
    (resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St))
    (handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (finish : St → Bool → OracleComp (unifSpec + W) Out)
    (earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out) : Type where
  p : FProg
  oracleSem : OracleHandler W
  in1S : WireSchema
  chS : WireSchema
  in2S : WireSchema
  outS : WireSchema
  advQS : WireSchema
  advAS : WireSchema
  advAMaxBits : Nat
  chMaxBits : Nat
  outMaxBits : Nat
  maxAnsWords : Nat
  initId : Nat
  handle1Id : Nat
  earlyPauseId : Nat
  resumeId : Nat
  handle2Id : Nat
  finishId : Nat
  initFuel : Nat
  handle1Fuel : Nat
  earlyPauseFuel : Nat
  resumeFuel : Nat
  handle2Fuel : Nat
  finishFuel : Nat
  callDepth : Nat
  initCost : FCost
  handleCost : G.Domain → FCost
  earlyPauseCost : FCost
  resumeCost : FCost
  finishCost : FCost
  stInv1 : St → FVal → Prop
  stInvPausedQ : St → G.Domain → FVal → Prop
  stInvPausedH : St → FVal → Prop
  stInv2 : St → FVal → Prop
  in1Val : In₁ → FVal
  in2Val : In₂ → FVal
  qVal : G.Domain → FVal
  hProgWF : p.wf w
  hSize : Fits w (Array.size p + 10)
  hRegs : progMaxOwnRegs p + progMaxLocals p < 2 ^ 32
  hCodeFit : ∀ i (hi : i < Array.size p), Fits w (p[i].nLocals + 50 * p[i].body.size + 1)
  hOracle : OracleHandlerSoundOnAns ansBW w maxAnsWords (progStepMult p) oracleSem
  hInitId : initId < Array.size p
  hInitArity : p[initId].arity = 1
  hHandle1Id : handle1Id < Array.size p
  hHandle1Arity : p[handle1Id].arity = 2
  hEarlyPauseId : earlyPauseId < Array.size p
  hEarlyPauseArity : p[earlyPauseId].arity = 1 ∨ p[earlyPauseId].arity = 2
  hResumeId : resumeId < Array.size p
  hResumeArity : p[resumeId].arity = 2
  hHandle2Id : handle2Id < Array.size p
  hHandle2Arity : p[handle2Id].arity = 2
  hFinishId : finishId < Array.size p
  hFinishArity : p[finishId].arity = 2
  hIn1S : in1S.fitsW w
  hChS : chS.fitsW w
  hIn2S : in2S.fitsW w
  hOutS : outS.fitsW w
  hAdvQS : advQS.fitsW w
  hAdvAS : advAS.fitsW w
  hScFit : drvScratch + drv2CodecRegs in1S chS in2S outS advQS advAS < 2 ^ 32
  hLen1 : Fits w (176 + 50 * in1S.size + 75 * advQS.size + 25 * advAS.size + 50 * chS.size)
  hLen2 : Fits w (156 + 50 * in2S.size + 100 * advQS.size + 50 * advAS.size + 50 * outS.size)
  hFitAdvA : Fits w (advAMaxBits + (w - 1))
  hFitAdvAW : Fits w (wordsFor w advAMaxBits)
  hFitCh : Fits w (chMaxBits + (w - 1))
  hFitChW : Fits w (wordsFor w chMaxBits)
  hFitOut : Fits w (outMaxBits + (w - 1))
  hFitOutW : Fits w (wordsFor w outMaxBits)
  hIn1Codec : ∀ x₁ : In₁, (BitCodec.encode x₁).length ≤ n_in₁ →
    WireCodec.decodeW w in1S (BitCodec.encode x₁) = some (in1Val x₁, [])
  hIn2Codec : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
    WireCodec.decodeW w in2S (BitCodec.encode x₂) = some (in2Val x₂, [])
  hQCodec : ∀ q : G.Domain, (BitCodec.encode q).length ≤ n_adv →
    WireCodec.decodeW w advQS (BitCodec.encode q) = some (qVal q, []) ∧
    WireCodec.encode advQS (qVal q) = some (BitCodec.encode q)
  hInitOk : ∀ x₁ : In₁, (BitCodec.encode x₁).length ≤ n_in₁ →
    FunCallOk w ansBW oracleSem p hInitId initFuel callDepth [in1Val x₁] (init x₁) initCost
      (fun s retVal => stInv1 s retVal)
  hHandle1Ok : ∀ s stVal (q : G.Domain), stInv1 s stVal → (BitCodec.encode q).length ≤ n_adv →
    FunCallOk w ansBW oracleSem p hHandle1Id handle1Fuel callDepth [stVal, qVal q] (handle1 s q) (handleCost q)
      (fun res retVal => match res with
        | .inl (ans, s') =>
            ∃ stVal' aVal aBits,
              retVal = .tagged 0 (.tuple [stVal', aVal]) ∧
              stInv1 s' stVal' ∧
              ShortAnsAt G ansBG q ans ∧
              WireCodec.encode advAS aVal = some aBits ∧
              BitCodec.encode q ++ aBits = BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q') ∧
              (BitCodec.encode q).length + aBits.length ≤ advAMaxBits
        | .inr (ch, s') =>
            ∃ tag stVal' chVal,
              tag ≠ 0 ∧
              retVal = .tagged tag (.tuple [stVal', chVal]) ∧
              stInvPausedQ s' q stVal' ∧
              WireCodec.encode chS chVal = some (BitCodec.encode ch) ∧
              (BitCodec.encode ch).length ≤ chMaxBits)
  hEarlyPauseOk : ∀ s stVal (aOut : Bool), stInv1 s stVal →
    FunCallOk w ansBW oracleSem p hEarlyPauseId earlyPauseFuel callDepth
      (if p[earlyPauseId].arity = 1 then [stVal] else [stVal, .bool aOut])
      (earlyPause s aOut) earlyPauseCost
      (fun res retVal =>
        ∃ stVal' chVal,
          retVal = .tuple [stVal', chVal] ∧
          stInvPausedH res.2 stVal' ∧
          WireCodec.encode chS chVal = some (BitCodec.encode res.1) ∧
          (BitCodec.encode res.1).length ≤ chMaxBits)
  hResumePausedOk : ∀ s stVal (q : G.Domain) (x₂ : In₂),
    stInvPausedQ s q stVal → (BitCodec.encode q).length ≤ n_adv → (BitCodec.encode x₂).length ≤ n_in₂ →
    FunCallOk w ansBW oracleSem p hResumeId resumeFuel callDepth [stVal, in2Val x₂] (resume q s x₂) resumeCost
      (fun res retVal =>
        ∃ stVal' aVal aBits,
          retVal = .tagged 0 (.tuple [stVal', aVal]) ∧
          stInv2 res.2 stVal' ∧
          ShortAnsAt G ansBG q res.1 ∧
          WireCodec.encode advAS aVal = some aBits ∧
          BitCodec.encode q ++ aBits = BitCodec.encode (⟨q, res.1⟩ : Σ q' : G.Domain, G.Range q') ∧
          (BitCodec.encode q).length + aBits.length ≤ advAMaxBits)
  hResumeHaltedOk : ∀ s stVal (x₂ : In₂),
    stInvPausedH s stVal → (BitCodec.encode x₂).length ≤ n_in₂ →
    FunCallOk w ansBW oracleSem p hResumeId resumeFuel callDepth [stVal, in2Val x₂] (earlyFinish s x₂) resumeCost
      (fun y retVal =>
        ∃ tag outVal,
          tag ≠ 0 ∧
          retVal = .tagged tag outVal ∧
          WireCodec.encode outS outVal = some (BitCodec.encode y) ∧
          (BitCodec.encode y).length ≤ outMaxBits)
  hHandle2Ok : ∀ s stVal (q : G.Domain), stInv2 s stVal → (BitCodec.encode q).length ≤ n_adv →
    FunCallOk w ansBW oracleSem p hHandle2Id handle2Fuel callDepth [stVal, qVal q] (handle2 s q) (handleCost q)
      (fun res retVal =>
        ∃ stVal' aVal aBits,
          retVal = .tuple [stVal', aVal] ∧
          stInv2 res.2 stVal' ∧
          ShortAnsAt G ansBG q res.1 ∧
          WireCodec.encode advAS aVal = some aBits ∧
          BitCodec.encode q ++ aBits = BitCodec.encode (⟨q, res.1⟩ : Σ q' : G.Domain, G.Range q') ∧
          (BitCodec.encode q).length + aBits.length ≤ advAMaxBits)
  hFinishOk : ∀ s stVal (aOut : Bool), stInv2 s stVal →
    FunCallOk w ansBW oracleSem p hFinishId finishFuel callDepth [stVal, .bool aOut] (finish s aOut) finishCost
      (fun y retVal =>
        WireCodec.encode outS retVal = some (BitCodec.encode y) ∧
        (BitCodec.encode y).length ≤ outMaxBits)

section FunDriver2Defs

variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
  {In₁ Ch In₂ Out St : Type}
  [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {w n_adv n_in₁ n_in₂ Q_A stepB bulkB wqB heapB : Nat}
  {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
  {init : In₁ → OracleComp (unifSpec + W) St}
  {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
  {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
  {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
  {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
  {finish : St → Bool → OracleComp (unifSpec + W) Out}
  {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}

local notation "Spec2" =>
  FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB wqB heapB
    ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish

@[expose] def FunDriver2Spec.lo (D : Spec2) : Nat :=
  drv2MinLo D.p D.callDepth D.in1S D.chS D.in2S D.outS D.advQS D.advAS

@[expose] def FunDriver2Spec.backupLen (_D : Spec2) : Nat :=
  wordsFor w n_in₂ + 1

@[expose] def FunDriver2Spec.prog (D : Spec2) : VMProg :=
  drv2Prog w D.lo D.p D.in1S D.chS D.in2S D.outS D.advQS D.advAS
    D.advAMaxBits D.chMaxBits D.outMaxBits
    D.initId D.handle1Id D.earlyPauseId D.resumeId D.handle2Id D.finishId

@[expose] def FunDriver2Spec.layout (D : Spec2) : VMLayout :=
  mkFunVMLayout D.prog D.backupLen (D.callDepth + 2)

@[expose] def FunDriver2Spec.maxAddr1 (D : Spec2) : Nat :=
  D.lo + 1 + wordsFor w n_in₁ + decHeapBound D.in1S n_in₁ + D.initCost.heap +
    Q_A * drvStage1IterBaseHeap w n_adv D.advAMaxBits D.advQS + heapB +
    drvStage1EarlyPauseHeap w D.chMaxBits D.earlyPauseCost

@[expose] def FunDriver2Spec.heap2 (D : Spec2) : Nat :=
  wordsFor w n_in₂ + decHeapBound D.in2S n_in₂ + D.resumeCost.heap + wordsFor w D.advAMaxBits +
    Q_A * drvLoopIterBaseHeap w n_adv D.advAMaxBits D.advQS + heapB +
    drvLoopFinHeap w D.outMaxBits D.finishCost

@[expose] def FunDriver2Spec.maxAddr (D : Spec2) : Nat :=
  D.maxAddr1 + D.heap2

@[expose] def FunDriver2Spec.stepFuel1 (D : Spec2) : Nat :=
  6 + drvDecodeSteps D.in1S n_in₁ + drvCallSteps D.p D.initId D.initCost +
    Q_A * drvStage1IterBaseSteps w n_adv D.advAMaxBits D.p D.handle1Id D.advQS D.advAS +
    progStepMult D.p * stepB +
    drvStage1EarlyPauseSteps w D.chMaxBits D.p D.earlyPauseId D.chS D.earlyPauseCost

@[expose] def FunDriver2Spec.bulkBound1 (D : Spec2) : Nat :=
  D.initCost.bulk + Q_A * drvStage1IterBaseBulk w n_adv D.advAMaxBits + bulkB +
    drvStage1EarlyPauseBulk w D.chMaxBits D.earlyPauseCost

@[expose] def FunDriver2Spec.qB1 (D : Spec2) : Nat :=
  D.initCost.q + wqB + D.earlyPauseCost.q

@[expose] def FunDriver2Spec.budgetB1 (D : Spec2) : Nat :=
  161 * D.stepFuel1 + 16 * D.bulkBound1 + D.maxAnsWords * D.qB1

@[expose] def FunDriver2Spec.stepFuel2 (D : Spec2) : Nat :=
  25 + drvDecodeSteps D.in2S n_in₂ + drvCallSteps D.p D.resumeId D.resumeCost +
    drvEncodeAnsSteps (wordsFor w D.advAMaxBits) D.advQS D.advAS n_adv D.advAMaxBits +
    Q_A * drvLoopIterBaseSteps w n_adv D.advAMaxBits D.p D.handle2Id D.advQS D.advAS +
    progStepMult D.p * stepB +
    drvLoopFinSteps w D.outMaxBits D.p D.finishId D.outS D.finishCost

@[expose] def FunDriver2Spec.bulkBound2 (D : Spec2) : Nat :=
  D.resumeCost.bulk + wordsFor w D.advAMaxBits +
    Q_A * drvLoopIterBaseBulk w n_adv D.advAMaxBits + bulkB +
    drvLoopFinBulk w D.outMaxBits D.finishCost

@[expose] def FunDriver2Spec.qB2 (D : Spec2) : Nat :=
  D.resumeCost.q + wqB + D.finishCost.q

@[expose] def FunDriver2Spec.budgetB2 (D : Spec2) : Nat :=
  161 * D.stepFuel2 + 16 * D.bulkBound2 + D.maxAnsWords * D.qB2

end FunDriver2Defs

/-- Split-aware invariant holding at the Stage-1 pause state `stP` connecting checkpoint `[0..3]`,
    `stP.advSite`, `stP.bank0`, `curP`, and `(s, pausedAdv)` (including remaining `QueryCostWithin`
    budgets for Stage 2 resumption). -/
private def Stage1PausedInv {ιG : Type} (G : OracleSpec ιG) {St AdvSt : Type}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w addrBound n_adv lo qMax stepBMax bulkBMax qBMax heapBMax : Nat)
    (ansBG : G.Domain → Nat) (handleCost : G.Domain → FCost)
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt)))
    (stInvPausedQ : St → G.Domain → FVal → Prop) (stInvPausedH : St → FVal → Prop)
    (qVal : G.Domain → FVal)
    (stP : VMState) (curP : AdvCursor AdvSt) (stPaused : St × PausedAdv G Bool) : Prop :=
  lo ≤ stP.hp ∧ UnitAt lo stP ∧
  match stPaused.2 with
  | .halted =>
      curP = .halted ∧ stP.advSite = 0 ∧
      ∃ stVal, stInvPausedH stPaused.1 stVal ∧ ReprFVal w stP.mem lo stP.hp (stP.mem 0) stVal
  | .paused q kq =>
      (BitCodec.encode q).length ≤ n_adv ∧
      stP.advSite = stP.mem 1 ∧
      (∃ stVal, stInvPausedQ stPaused.1 q stVal ∧ ReprFVal w stP.mem lo stP.hp (stP.mem 0) stVal) ∧
      ReprFVal w stP.mem lo stP.hp (stP.mem 3) (qVal q) ∧
      ∃ qRem stepRem bulkRem qBRem heapRem res,
        qRem ≤ qMax ∧ stepRem ≤ stepBMax ∧ bulkRem ≤ bulkBMax ∧ qBRem ≤ qBMax ∧ heapRem ≤ heapBMax ∧
        curP = .awaitingAns res ∧
        ∀ a : G.Range q, ShortAnsAt G ansBG q a →
          let ansBits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
          (0 < ansBits.length → stP.mem 2 + wordsFor w ansBits.length ≤ addrBound) ∧
          QueryCostWithin ansBG (fun q' => (handleCost q').steps) (kq a) qRem stepRem ∧
          QueryCostWithin ansBG (fun q' => (handleCost q').bulk) (kq a) qRem bulkRem ∧
          QueryCostWithin ansBG (fun q' => (handleCost q').q) (kq a) qRem qBRem ∧
          QueryCostWithin ansBG (fun q' => (handleCost q').heap) (kq a) qRem heapRem ∧
          ∃ aStNext,
            res (writeWords stP.bank0 (stP.mem 2) (packBits w ansBits)) ansBits.length = some aStNext ∧
            Bank0CoroRefines w ansBG burst qRem aStNext (kq a)

/-- Bundled split-aware Stage-1 loop postcondition relative to entry state `st0`. -/
private def DrvStage1Post {ιG : Type} (G : OracleSpec ιG) {Ch St AdvSt : Type}
    [BitCodec Ch] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w addrBound n_adv lo qMax stepBMax bulkBMax qBMax heapBMax : Nat)
    (ansBG : G.Domain → Nat) (handleCost : G.Domain → FCost)
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt)))
    (stInvPausedQ : St → G.Domain → FVal → Prop) (stInvPausedH : St → FVal → Prop)
    (qVal : G.Domain → FVal)
    (st0 : VMState) (dSteps dBulk dQ dHeap : Nat)
    (r? : Option (VMCoroResult AdvSt)) (chSt : Ch × (St × PausedAdv G Bool)) : Prop :=
  ∃ stP ptr len curP,
    r? = some (.paused stP ptr len curP) ∧
    ValUnpacked w stP.mem ptr len chSt.1 ∧
    Stage1PausedInv G w addrBound n_adv lo qMax stepBMax bulkBMax qBMax heapBMax
      ansBG handleCost burst stInvPausedQ stInvPausedH qVal stP curP chSt.2 ∧
    st0.steps ≤ stP.steps ∧ stP.steps - st0.steps ≤ dSteps ∧
    st0.bulkWords ≤ stP.bulkWords ∧ stP.bulkWords - st0.bulkWords ≤ dBulk ∧
    st0.queries ≤ stP.queries ∧ stP.queries - st0.queries ≤ dQ ∧
    st0.hp ≤ stP.hp ∧ stP.hp - st0.hp ≤ dHeap

private theorem Stage1PausedInv.mono {ιG : Type} {G : OracleSpec ιG} {St AdvSt : Type}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w addrBound n_adv lo q1 q2 st1 st2 bk1 bk2 qb1 qb2 hp1 hp2 : Nat}
    {ansBG : G.Domain → Nat} {handleCost : G.Domain → FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    {stInvPausedQ : St → G.Domain → FVal → Prop} {stInvPausedH : St → FVal → Prop}
    {qVal : G.Domain → FVal} {stP : VMState} {curP : AdvCursor AdvSt} {stPaused : St × PausedAdv G Bool}
    (h : Stage1PausedInv G w addrBound n_adv lo q1 st1 bk1 qb1 hp1 ansBG handleCost burst
      stInvPausedQ stInvPausedH qVal stP curP stPaused)
    (hq : q1 ≤ q2) (hSt : st1 ≤ st2) (hBk : bk1 ≤ bk2) (hQB : qb1 ≤ qb2) (hHp : hp1 ≤ hp2) :
    Stage1PausedInv G w addrBound n_adv lo q2 st2 bk2 qb2 hp2 ansBG handleCost burst
      stInvPausedQ stInvPausedH qVal stP curP stPaused := by
  refine ⟨h.1, h.2.1, ?_⟩
  cases hp : stPaused.2 with
  | halted => simpa [hp] using h.2.2
  | paused q kq =>
      have h2 := h.2.2; simp only [hp] at h2 ⊢
      rcases h2 with ⟨h1, h2, h3, h4, qRem, stepRem, bulkRem, qBRem, heapRem, res,
        hLeQ, hLeSt, hLeBk, hLeQB, hLeHp, hCur, hAns⟩
      exact ⟨h1, h2, h3, h4, qRem, stepRem, bulkRem, qBRem, heapRem, res,
        Nat.le_trans hLeQ hq, Nat.le_trans hLeSt hSt, Nat.le_trans hLeBk hBk,
        Nat.le_trans hLeQB hQB, Nat.le_trans hLeHp hHp, hCur, hAns⟩

private theorem DrvStage1Post.mono {ιG : Type} {G : OracleSpec ιG} {Ch St AdvSt : Type}
    [BitCodec Ch] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w addrBound n_adv lo q1 q2 st1 st2 bk1 bk2 qb1 qb2 hp1 hp2
      s1 s2 b1 b2 uq1 uq2 h1 h2 : Nat}
    {ansBG : G.Domain → Nat} {handleCost : G.Domain → FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    {stInvPausedQ : St → G.Domain → FVal → Prop} {stInvPausedH : St → FVal → Prop}
    {qVal : G.Domain → FVal} {st0 : VMState} {r? : Option (VMCoroResult AdvSt)}
    {chSt : Ch × (St × PausedAdv G Bool)}
    (h : DrvStage1Post G w addrBound n_adv lo q1 st1 bk1 qb1 hp1 ansBG handleCost burst
      stInvPausedQ stInvPausedH qVal st0 s1 b1 uq1 h1 r? chSt)
    (hq : q1 ≤ q2) (hSt : st1 ≤ st2) (hBk : bk1 ≤ bk2) (hQB : qb1 ≤ qb2) (hHp : hp1 ≤ hp2)
    (hs : s1 ≤ s2) (hb : b1 ≤ b2) (huq : uq1 ≤ uq2) (hh : h1 ≤ h2) :
    DrvStage1Post G w addrBound n_adv lo q2 st2 bk2 qb2 hp2 ansBG handleCost burst
      stInvPausedQ stInvPausedH qVal st0 s2 b2 uq2 h2 r? chSt := by
  rcases h with ⟨stP, ptr, len, curP, hEq, hUnp, hInv, hS1, hSB, hB1, hBB, hQ1, hQB', hH1, hHB⟩
  exact ⟨stP, ptr, len, curP, hEq, hUnp, hInv.mono hq hSt hBk hQB hHp,
    hS1, Nat.le_trans hSB hs, hB1, Nat.le_trans hBB hb, hQ1, Nat.le_trans hQB' huq, hH1, Nat.le_trans hHB hh⟩

private theorem DrvStage1Post.cons_split {ιG : Type} {G : OracleSpec ιG} {Ch St AdvSt : Type}
    [BitCodec Ch] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w addrBound n_adv lo q1 q2 st1 st2 bk1 bk2 qb1 qb2 hp1 hp2
      remSt totSt remBk totBk remQ totQ remHp totHp
      sPre sCall sPost bPre bCall bPost hPre hCall hPost : Nat}
    (curSt curBk curQ curHp : Nat)
    {ansBG : G.Domain → Nat} {handleCost : G.Domain → FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    {stInvPausedQ : St → G.Domain → FVal → Prop} {stInvPausedH : St → FVal → Prop}
    {qVal : G.Domain → FVal} {st0 st8 st9 st15 stN2 : VMState}
    {r? : Option (VMCoroResult AdvSt)} {chSt : Ch × (St × PausedAdv G Bool)}
    (hq : q1 ≤ q2) (hStP : st1 ≤ st2) (hBkP : bk1 ≤ bk2) (hQBP : qb1 ≤ qb2) (hHpP : hp1 ≤ hp2)
    (hS08 : st0.steps ≤ st8.steps) (hS08B : st8.steps - st0.steps ≤ sPre)
    (hS89 : st8.steps ≤ st9.steps) (hS89B : st9.steps - st8.steps ≤ sCall)
    (hS915 : st9.steps ≤ st15.steps) (hS915B : st15.steps - st9.steps ≤ sPost)
    (hS15N : stN2.steps = st15.steps + 3)
    (hCurS : sPre + sCall + sPost + 3 ≤ curSt) (hTotS : curSt + remSt ≤ totSt)
    (hB08 : st0.bulkWords ≤ st8.bulkWords) (hB08B : st8.bulkWords - st0.bulkWords ≤ bPre)
    (hB89 : st8.bulkWords ≤ st9.bulkWords) (hB89B : st9.bulkWords - st8.bulkWords ≤ bCall)
    (hB915 : st9.bulkWords ≤ st15.bulkWords) (hB915B : st15.bulkWords - st9.bulkWords ≤ bPost)
    (hB15N : stN2.bulkWords = st15.bulkWords)
    (hCurB : bPre + bCall + bPost ≤ curBk) (hTotB : curBk + remBk ≤ totBk)
    (hQ08 : st8.queries = st0.queries)
    (hQ89 : st8.queries ≤ st9.queries) (hQ89B : st9.queries - st8.queries ≤ curQ)
    (hQ915 : st15.queries = st9.queries) (hQ15N : stN2.queries = st15.queries)
    (hTotQ : curQ + remQ ≤ totQ)
    (hH08 : st0.hp ≤ st8.hp) (hH08B : st8.hp - st0.hp ≤ hPre)
    (hH89 : st8.hp ≤ st9.hp) (hH89B : st9.hp - st8.hp ≤ hCall)
    (hH915 : st9.hp ≤ st15.hp) (hH915B : st15.hp - st9.hp ≤ hPost)
    (hH15N : stN2.hp = st15.hp)
    (hCurH : hPre + hCall + hPost ≤ curHp) (hTotH : curHp + remHp ≤ totHp)
    (hRec : DrvStage1Post G w addrBound n_adv lo q1 st1 bk1 qb1 hp1 ansBG handleCost burst
      stInvPausedQ stInvPausedH qVal stN2 remSt remBk remQ remHp r? chSt) :
    DrvStage1Post G w addrBound n_adv lo q2 st2 bk2 qb2 hp2 ansBG handleCost burst
      stInvPausedQ stInvPausedH qVal st0 totSt totBk totQ totHp r? chSt := by
  rcases hRec with ⟨stP, ptr, len, curP, hEq, hUnp, hInv, hS1, hSB, hB1, hBB, hQ1, hQB', hH1, hHB⟩
  exact ⟨stP, ptr, len, curP, hEq, hUnp, hInv.mono hq hStP hBkP hQBP hHpP,
    Nat.le_trans hS08 (Nat.le_trans hS89 (Nat.le_trans hS915 (Nat.le_trans (hS15N ▸ Nat.le_add_right _ 3) hS1))),
    nat_cons_split_bound hS08B hS89B hS915B hS15N hCurS hSB hTotS,
    Nat.le_trans hB08 (Nat.le_trans hB89 (Nat.le_trans hB915 (hB15N ▸ hB1))),
    nat_cons_split_bound0 hB08B hB89B hB915B hB15N hCurB hBB hTotB,
    Nat.le_trans (hQ08 ▸ hQ89) (Nat.le_trans (hQ915 ▸ le_rfl) (hQ15N ▸ hQ1)),
    nat_cons_split_q hQ08 hQ89B hQ915 hQ15N hQB' hTotQ,
    Nat.le_trans hH08 (Nat.le_trans hH89 (Nat.le_trans hH915 (hH15N ▸ hH1))),
    nat_cons_split_bound0 hH08B hH89B hH915B hH15N hCurH hHB hTotH⟩

set_option genInjectivity false in
set_option genSizeOf false in
/-- Static context for `drv2Stage1Stmt` loop + early-pause soundness. -/
private structure DrvStage1Ctx {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    {Ch St : Type} [BitCodec Ch]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat)
    (drvFn loopPC advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth : Nat)
    (layout : VMLayout) (prog : VMProg) (ansBG : G.Domain → Nat) (ansBW : W.Domain → Nat)
    (p : FProg) (oracleSem : OracleHandler W)
    (advQS advAS chS : WireSchema)
    (stInv1 : St → FVal → Prop) (stInvPausedQ : St → G.Domain → FVal → Prop) (stInvPausedH : St → FVal → Prop)
    (qVal : G.Domain → FVal)
    (handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St)))
    (earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St))
    (handleCost : G.Domain → FCost) (earlyPauseCost : FCost) : Prop where
  E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p (wireRTIdsAt (Array.size p))
  hLawG : LawfulBitCodec G.Domain
  hDisj : addrBound ≤ vmBase
  hOracle : OracleHandlerSoundOnAns ansBW w maxAnsWords (progStepMult p) oracleSem
  hDrvGe : Array.size p + 9 ≤ drvFn
  hDrvLt : drvFn < prog.size
  hCode : CodeAt prog drvFn loopPC (compileStmt loopPC (
    .const drvRZero 0 ;;
    .whileNeq 0 drvRZero (drv2Stage1LoopBody (wireRTIdsAt (Array.size p)) w advQS advAS chS advAMaxBits chMaxBits handle1Id) ;;
    drvCopyFromBank0Stmt w 1 2 ;;
    drvDecodeStmt (wireRTIdsAt (Array.size p)) .bool drvRBuf 2 ;;
    .mov drvScratch drvRSt ;;
    .mov (drvScratch + 1) drvRVal ;;
    .call earlyPauseId drvScratch ;;
    .load drvRSt drvScratch 2 ;;
    .load drvRVal drvScratch 3 ;;
    .const drvRTmp2 0 ;;
    .store drvRTmp2 0 drvRSt ;;
    .store drvRTmp2 1 drvRTmp2 ;;
    .store drvRTmp2 2 drvRTmp2 ;;
    .store drvRTmp2 3 drvRTmp2 ;;
    drvEncodeStmt (wireRTIdsAt (Array.size p)) (wordsFor w chMaxBits) chS ;;
    .stop .pause drvRBuf drvRPos))
  hHandle1Id : handle1Id < Array.size p
  hHandle1Arity : p[handle1Id].arity = 2
  hEarlyPauseId : earlyPauseId < Array.size p
  hEarlyPauseArity : p[earlyPauseId].arity = 1 ∨ p[earlyPauseId].arity = 2
  hAdvQS : advQS.fitsW w
  hAdvAS : advAS.fitsW w
  hChS : chS.fitsW w
  hLoSc : drvFP + drvScratch + max (decScratchRegs advQS) (max (encScratchRegs advQS)
    (max (encScratchRegs advAS) (max (decScratchRegs .bool) (encScratchRegs chS)))) + rtMaxRegs ≤ lo
  hStackH : drvFP + drvScratch + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo
  hCSH : callDepth + 2 ≤ maxCallDepth
  hFitAdvA : Fits w (advAMaxBits + (w - 1))
  hFitAdvAW : Fits w (wordsFor w advAMaxBits)
  hFitCh : Fits w (chMaxBits + (w - 1))
  hFitChW : Fits w (wordsFor w chMaxBits)
  hQCodec : ∀ q : G.Domain, (BitCodec.encode q).length ≤ n_adv →
    WireCodec.decodeW w advQS (BitCodec.encode q) = some (qVal q, []) ∧
    WireCodec.encode advQS (qVal q) = some (BitCodec.encode q)
  hHandle1Ok : ∀ s stVal (q : G.Domain), stInv1 s stVal → (BitCodec.encode q).length ≤ n_adv →
    FunCallOk w ansBW oracleSem p hHandle1Id handle1Fuel callDepth [stVal, qVal q] (handle1 s q) (handleCost q)
      (fun res retVal => match res with
        | .inl (ans, s') =>
            ∃ stVal' aVal aBits,
              retVal = .tagged 0 (.tuple [stVal', aVal]) ∧
              stInv1 s' stVal' ∧
              ShortAnsAt G ansBG q ans ∧
              WireCodec.encode advAS aVal = some aBits ∧
              BitCodec.encode q ++ aBits = BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q') ∧
              (BitCodec.encode q).length + aBits.length ≤ advAMaxBits
        | .inr (ch, s') =>
            ∃ tag stVal' chVal,
              tag ≠ 0 ∧
              retVal = .tagged tag (.tuple [stVal', chVal]) ∧
              stInvPausedQ s' q stVal' ∧
              WireCodec.encode chS chVal = some (BitCodec.encode ch) ∧
              (BitCodec.encode ch).length ≤ chMaxBits)
  hEarlyPauseOk : ∀ s stVal (aOut : Bool), stInv1 s stVal →
    FunCallOk w ansBW oracleSem p hEarlyPauseId earlyPauseFuel callDepth
      (if p[earlyPauseId].arity = 1 then [stVal] else [stVal, .bool aOut])
      (earlyPause s aOut) earlyPauseCost
      (fun res retVal =>
        ∃ stVal' chVal,
          retVal = .tuple [stVal', chVal] ∧
          stInvPausedH res.2 stVal' ∧
          WireCodec.encode chS chVal = some (BitCodec.encode res.1) ∧
          (BitCodec.encode res.1).length ≤ chMaxBits)

/-- Stage-1 loop spec evaluated on a split-burst outcome `y : CompYield G Bool`. -/
private def drvStage1YieldSpec {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {Ch St : Type}
    (handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St)))
    (earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St))
    (s : St) : CompYield G Bool → OracleComp (unifSpec + W) (Ch × (St × PausedAdv G Bool))
  | .halt aOut => do let (ch, s') ← earlyPause s aOut; pure (ch, (s', .halted))
  | .query q kq => do
      match ← handle1 s q with
      | .inl (ans, s') => runStage1Loop handle1 earlyPause (kq ans) s'
      | .inr (ch, s') => pure (ch, (s', .paused q kq))

private theorem drvStage1Spec_unfold {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Ch St : Type} (ansBW : W.Domain → Nat)
    (handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St)))
    (earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St))
    (oa : OracleComp (unifSpec + G) Bool) (s : St) :
    simulateQ (restrictAnsAt (spec := W) ansBW) (runStage1Loop handle1 earlyPause oa s) =
      simulateQ (liftCoins (specAnsAt W ansBW)) (splitBurst oa) >>= fun y =>
        simulateQ (restrictAnsAt (spec := W) ansBW) (drvStage1YieldSpec handle1 earlyPause s y) := by
  rw [runStage1Loop_eq_splitBurst, simulateQ_bind, simulateQ_restrictAnsAt_liftCoins]
  congr 1; funext y; cases y <;> rfl

/-- Early-pause tail of `drv2Stage1Stmt` starting at `whilePC = loopPC + 1` with `reg 0 = 0`,
    `st0.advSite = 0`, `cur = .halted` (supports `earlyPauseId` of arity 1 OR 2). -/
private theorem nat_ep_hp_copy {hp a b c m : Nat} (h : hp + (1 + a + b + c) ≤ m) : hp + 1 ≤ m :=
  nat_le_of_add4_1 h

private theorem nat_ep_hp_dec {hp a b c m : Nat} (h : hp + (1 + a + b + c) ≤ m) : hp + 1 + a ≤ m :=
  nat_le_of_add4_12 h

private theorem nat_ep_hp_call {hp hp5 a b c m : Nat} (h5 : hp5 ≤ hp + (1 + a)) (h : hp + (1 + a + b + c) ≤ m) :
    hp5 + b ≤ m :=
  nat_le_of_add4_123 h5 h

private theorem nat_ep_hp_enc {hp hp6 a b c m : Nat} (h6 : hp6 ≤ hp + ((1 + a) + b)) (h : hp + (1 + a + b + c) ≤ m) :
    hp6 + c ≤ m :=
  Nat.le_trans (Nat.add_le_add_right h6 c) (by rw [Nat.add_assoc]; exact h)

private theorem nat_ep_steps_eq (d c e : Nat) : (12 + d) + c + (7 + e + 1) = 20 + d + c + e := by
  change (12 + d) + c + (7 + e + 1) = (12 + 7 + 1) + d + c + e; ac_rfl

private theorem nat_ep_steps_12 {d c e sf : Nat} (h : 20 + d + c + e ≤ sf) : 12 + d ≤ sf :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (nat_ep_steps_eq d c e)))) h

private theorem nat_ep_steps_call {d c e sf : Nat} (h : 20 + d + c + e ≤ sf) : (12 + d) + c ≤ sf :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (nat_ep_steps_eq d c e))) h

private theorem nat_ep_steps_post {d c e sf : Nat} (h : 20 + d + c + e ≤ sf) :
    (12 + d) + c + (7 + e + 1) ≤ sf :=
  Nat.le_trans (Nat.le_of_eq (nat_ep_steps_eq d c e)) h

private theorem nat_ep_bulk {b w w' : Nat} (hw : w' ≤ w) : 1 + b + 0 + w' ≤ 1 + b + w := by
  rw [Nat.add_zero]; exact Nat.add_le_add_left hw _

private theorem nat_pq_hp_enc {hp hp9 q' wQ dQ wA hq heapB dB epH wCh m : Nat}
    (h9 : hp9 ≤ hp + ((wQ + dQ) + hq)) (hhq : hq ≤ heapB)
    (hB : hp + (q' + 1) * (wQ + dQ + wA) + heapB + (1 + dB + epH + wCh) ≤ m) :
    hp9 + wCh ≤ m := by
  have h1 : wQ + dQ ≤ (q' + 1) * (wQ + dQ + wA) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  have h2 : hp + ((wQ + dQ) + hq) + wCh ≤ hp + (q' + 1) * (wQ + dQ + wA) + heapB + (1 + dB + epH + wCh) := by
    rw [← Nat.add_assoc hp (wQ + dQ) hq]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 hp) hhq) (Nat.le_add_left wCh _)
  exact Nat.le_trans (Nat.add_le_add_right h9 wCh) (Nat.le_trans h2 hB)

private theorem nat_pq_steps {q' dQ nL eA pm sq stepB dB epS eCh : Nat}
    (hsq : pm * sq ≤ pm * stepB) :
    (15 + dQ) + (pm * sq + nL + 2) + (11 + eCh + 1) ≤
      (q' + 1) * (36 + dQ + nL + eA) + pm * stepB + (20 + dB + epS + eCh) := by
  have hL : (15 + dQ) + (pm * sq + nL + 2) + (11 + eCh + 1) = (29 + dQ + nL) + pm * sq + eCh := by
    change _ = (15 + 2 + 11 + 1) + dQ + nL + pm * sq + eCh; ac_rfl
  rw [hL]
  have h1 : 29 + dQ + nL ≤ (q' + 1) * (36 + dQ + nL + eA) :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 29 ≤ 36) dQ) nL)
      (Nat.le_add_right _ eA)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  exact Nat.add_le_add (Nat.add_le_add h1 hsq) (Nat.le_add_left eCh _)

private theorem nat_pq_bulk {q' wQ wA bq bulkB epB wCh wCh' : Nat}
    (hw : wCh' ≤ wCh) (hbq : bq ≤ bulkB) :
    wQ + bq + 0 + wCh' ≤ (q' + 1) * (wQ + wA) + bulkB + (1 + epB + wCh) := by
  rw [Nat.add_zero]
  have h1 : wQ ≤ (q' + 1) * (wQ + wA) :=
    Nat.le_trans (Nat.le_add_right wQ wA) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  exact Nat.add_le_add (Nat.add_le_add h1 hbq) (Nat.le_trans hw (Nat.le_add_left wCh _))

private theorem nat_pq_totHp {q' wQ dQ wA hq heapB dB epH wCh : Nat} (hhq : hq ≤ heapB) :
    (wQ + dQ) + hq + wCh ≤ (q' + 1) * (wQ + dQ + wA) + heapB + (1 + dB + epH + wCh) := by
  have h1 : wQ + dQ ≤ (q' + 1) * (wQ + dQ + wA) :=
    Nat.le_trans (Nat.le_add_right _ wA) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  exact Nat.add_le_add (Nat.add_le_add h1 hhq) (Nat.le_add_left wCh _)

private theorem nat_s1_iter_st (dQ pm sq nL eA : Nat) :
    (15 + dQ) + (pm * sq + nL + 2) + (16 + eA) + 3 = (36 + dQ + nL + eA) + pm * sq := by
  change _ = (15 + 2 + 16 + 3) + dQ + nL + eA + pm * sq; ac_rfl

private theorem nat_s1_pre_hp {hp q' wQ dQ wA heapB finHp m : Nat}
    (h : hp + (q' + 1) * (wQ + dQ + wA) + heapB + finHp ≤ m) : hp + (wQ + dQ) ≤ m :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ wA) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))) hp)
    (Nat.le_trans (Nat.le_add_right _ heapB) (Nat.le_trans (Nat.le_add_right _ finHp) h))

private theorem nat_s1_call_hp {hp hp8 q' wQ dQ wA hq heapB finHp m : Nat}
    (h8 : hp8 ≤ hp + (wQ + dQ)) (hhq : hq ≤ heapB)
    (h : hp + (q' + 1) * (wQ + dQ + wA) + heapB + finHp ≤ m) : hp8 + hq ≤ m := by
  have h1 : wQ + dQ ≤ (q' + 1) * (wQ + dQ + wA) :=
    Nat.le_trans (Nat.le_add_right _ wA) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  exact Nat.le_trans (Nat.add_le_add h8 hhq)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h1 hp) heapB) (Nat.le_trans (Nat.le_add_right _ finHp) h))

private theorem nat_s1_encA_hp {hp hp9 q' wQ dQ wA hq heapB finHp m : Nat}
    (h9 : hp9 ≤ hp + ((wQ + dQ) + hq)) (hhq : hq ≤ heapB)
    (h : hp + (q' + 1) * (wQ + dQ + wA) + heapB + finHp ≤ m) : hp9 + wA ≤ m := by
  have h1 : wQ + dQ + wA ≤ (q' + 1) * (wQ + dQ + wA) := Nat.le_mul_of_pos_left _ (Nat.succ_pos q')
  have hEq : hp + ((wQ + dQ) + hq) + wA = hp + (wQ + dQ + wA) + hq := by ac_rfl
  exact Nat.le_trans (Nat.add_le_add_right h9 wA)
    (hEq ▸ Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left h1 hp) hhq) (Nat.le_trans (Nat.le_add_right _ finHp) h))

private theorem nat_s1_pre_st {q' dQ nL eA pm stepB finSt sf : Nat}
    (h : (q' + 1) * (36 + dQ + nL + eA) + pm * stepB + finSt ≤ sf) : 15 + dQ ≤ sf := by
  have h1 : 15 + dQ ≤ (q' + 1) * (36 + dQ + nL + eA) :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (by decide : 15 ≤ 36) dQ)
      (Nat.le_trans (Nat.le_add_right _ nL) (Nat.le_add_right _ eA))) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ finSt) h))

private theorem nat_s1_call_st {q' dQ nL eA pm sq stepB finSt sf : Nat}
    (hsq : pm * sq ≤ pm * stepB)
    (h : (q' + 1) * (36 + dQ + nL + eA) + pm * stepB + finSt ≤ sf) :
    (15 + dQ) + (pm * sq + nL + 2) ≤ sf := by
  have hL : (15 + dQ) + (pm * sq + nL + 2) = (17 + dQ + nL) + pm * sq := by
    change _ = (15 + 2) + dQ + nL + pm * sq; ac_rfl
  rw [hL]
  have h1 : 17 + dQ + nL ≤ (q' + 1) * (36 + dQ + nL + eA) :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 17 ≤ 36) dQ) nL)
      (Nat.le_add_right _ eA)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  exact Nat.le_trans (Nat.add_le_add h1 hsq) (Nat.le_trans (Nat.le_add_right _ finSt) h)

private theorem nat_s1_post_st {q' dQ nL eA pm sq stepB finSt sf : Nat}
    (hsq : pm * sq ≤ pm * stepB)
    (h : (q' + 1) * (36 + dQ + nL + eA) + pm * stepB + finSt ≤ sf) :
    (15 + dQ) + (pm * sq + nL + 2) + (16 + eA) ≤ sf := by
  have hL : (15 + dQ) + (pm * sq + nL + 2) + (16 + eA) = (33 + dQ + nL + eA) + pm * sq := by
    change _ = (15 + 2 + 16) + dQ + nL + eA + pm * sq; ac_rfl
  rw [hL]
  have h1 : 33 + dQ + nL + eA ≤ (q' + 1) * (36 + dQ + nL + eA) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 33 ≤ 36) dQ) nL) eA)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  exact Nat.le_trans (Nat.add_le_add h1 hsq) (Nat.le_trans (Nat.le_add_right _ finSt) h)

private theorem nat_s1_rem_st {q' dQ nL eA pm sq stepB finSt sf : Nat}
    (hsq : sq ≤ stepB)
    (h : (q' + 1) * (36 + dQ + nL + eA) + pm * stepB + finSt ≤ sf) :
    (15 + dQ) + (pm * sq + nL + 2) + (16 + eA) +
      (1 + (2 + (q' * (36 + dQ + nL + eA) + pm * (stepB - sq) + finSt))) ≤ sf := by
  have hEq : (15 + dQ) + (pm * sq + nL + 2) + (16 + eA) +
      (1 + (2 + (q' * (36 + dQ + nL + eA) + pm * (stepB - sq) + finSt))) =
      (q' + 1) * (36 + dQ + nL + eA) + pm * stepB + finSt := by
    rw [Nat.succ_mul q', show pm * stepB = pm * sq + pm * (stepB - sq) from by
      rw [← Nat.mul_add, Nat.add_sub_of_le hsq]]
    change _ = q' * (36 + dQ + nL + eA) + ((15 + 2 + 16 + 1 + 2) + dQ + nL + eA) + (pm * sq + pm * (stepB - sq)) + finSt
    ac_rfl
  rw [hEq]; exact h

private theorem nat_s1_rem_hp {hp hp15 q' wQ dQ wA hq heapB finHp m : Nat}
    (h15 : hp15 ≤ hp + ((wQ + dQ) + hq + wA)) (hhq : hq ≤ heapB)
    (h : hp + (q' + 1) * (wQ + dQ + wA) + heapB + finHp ≤ m) :
    hp15 + q' * (wQ + dQ + wA) + (heapB - hq) + finHp ≤ m := by
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h15 _) _) finHp) ?_
  have hEq : hp + ((wQ + dQ) + hq + wA) + q' * (wQ + dQ + wA) + (heapB - hq) + finHp =
      hp + (q' * (wQ + dQ + wA) + (wQ + dQ + wA)) + (hq + (heapB - hq)) + finHp := by ac_rfl
  rw [hEq, ← Nat.succ_mul q', Nat.add_sub_of_le hhq]
  exact h

private theorem stmtCodeLen_drv2Stage1LoopBody (rt : WireRTIds) (w : Nat)
    (advQS advAS chS : WireSchema) (advAMaxBits chMaxBits handle1Id : Nat) :
    stmtCodeLen (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) =
      40 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2) +
      stmtCodeLen (drvEncodeStmt rt (wordsFor w chMaxBits) chS) +
      stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS) := by
  unfold drv2Stage1LoopBody
  simp only [stmtCodeLen_seq, stmtCodeLen_mov, stmtCodeLen_const, stmtCodeLen_call,
    stmtCodeLen_load, stmtCodeLen_store, stmtCodeLen_yieldAdv, stmtCodeLen_stop,
    stmtCodeLen_iteEq, stmtCodeLen_drvCopyFromBank0, stmtCodeLen_drvCopyToBank0]
  change _ = (1 + 1 + 9 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 8 + 1 + 1 + 1 + 1 + 2) + _ + _ + _
  ac_rfl

private theorem drv2Stage1EarlyPause_carve {prog : VMProg}
    {drvFn loopPC w advAMaxBits chMaxBits handle1Id earlyPauseId : Nat}
    {rt : WireRTIds} {advQS advAS chS : WireSchema}
    (hCode : CodeAt prog drvFn loopPC (compileStmt loopPC
      (.const drvRZero 0 ;;
       .whileNeq 0 drvRZero (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) ;;
       drvCopyFromBank0Stmt w 1 2 ;;
       drvDecodeStmt rt .bool drvRBuf 2 ;;
       .mov drvScratch drvRSt ;;
       .mov (drvScratch + 1) drvRVal ;;
       .call earlyPauseId drvScratch ;;
       .load drvRSt drvScratch 2 ;;
       .load drvRVal drvScratch 3 ;;
       .const drvRTmp2 0 ;;
       .store drvRTmp2 0 drvRSt ;;
       .store drvRTmp2 1 drvRTmp2 ;;
       .store drvRTmp2 2 drvRTmp2 ;;
       .store drvRTmp2 3 drvRTmp2 ;;
       drvEncodeStmt rt (wordsFor w chMaxBits) chS ;;
       .stop .pause drvRBuf drvRPos))) :
    ∃ exitPC decBEnd encChEnd,
      fetchInstr prog drvFn (loopPC + 1) = some (.brEq 0 drvRZero exitPC) ∧
      CodeAt prog drvFn exitPC (compileStmt exitPC (drvCopyFromBank0Stmt w 1 2)) ∧
      CodeAt prog drvFn (exitPC + 9) (compileStmt (exitPC + 9) (drvDecodeStmt rt .bool drvRBuf 2)) ∧
      decBEnd = exitPC + 9 + stmtCodeLen (drvDecodeStmt rt .bool drvRBuf 2) ∧
      fetchInstr prog drvFn decBEnd = some (.mov drvScratch drvRSt) ∧
      fetchInstr prog drvFn (decBEnd + 1) = some (.mov (drvScratch + 1) drvRVal) ∧
      fetchInstr prog drvFn (decBEnd + 2) = some (.call earlyPauseId drvScratch) ∧
      fetchInstr prog drvFn (decBEnd + 3) = some (.load drvRSt drvScratch 2) ∧
      fetchInstr prog drvFn (decBEnd + 4) = some (.load drvRVal drvScratch 3) ∧
      fetchInstr prog drvFn (decBEnd + 5) = some (.const drvRTmp2 0) ∧
      fetchInstr prog drvFn (decBEnd + 6) = some (.store drvRTmp2 0 drvRSt) ∧
      fetchInstr prog drvFn (decBEnd + 7) = some (.store drvRTmp2 1 drvRTmp2) ∧
      fetchInstr prog drvFn (decBEnd + 8) = some (.store drvRTmp2 2 drvRTmp2) ∧
      fetchInstr prog drvFn (decBEnd + 9) = some (.store drvRTmp2 3 drvRTmp2) ∧
      CodeAt prog drvFn (decBEnd + 10) (compileStmt (decBEnd + 10) (drvEncodeStmt rt (wordsFor w chMaxBits) chS)) ∧
      encChEnd = decBEnd + 10 + stmtCodeLen (drvEncodeStmt rt (wordsFor w chMaxBits) chS) ∧
      fetchInstr prog drvFn encChEnd = some (.stop .pause drvRBuf drvRPos) := by
  have hR1 := codeAt_cast (loopPC + 1) (Stmt.CodeAt_seq_right hCode) (by rw [stmtCodeLen_const])
  have hCWhile := Stmt.CodeAt_seq_left hR1
  have hCBr := Stmt.CodeAt_whileNeq_branch hCWhile
  let exitPC := loopPC + 1 + stmtCodeLen (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) + 2
  have hTail := codeAt_cast exitPC (Stmt.CodeAt_seq_right hR1)
    (by simp only [stmtCodeLen, exitPC, Nat.add_assoc])
  have hCCopy := Stmt.CodeAt_seq_left hTail
  have hT1 := codeAt_cast (exitPC + 9) (Stmt.CodeAt_seq_right hTail) (by rw [stmtCodeLen_drvCopyFromBank0])
  have hCDec := Stmt.CodeAt_seq_left hT1
  let decBEnd := exitPC + 9 + stmtCodeLen (drvDecodeStmt rt .bool drvRBuf 2)
  have hT2 := Stmt.CodeAt_seq_right hT1
  have hCMov0 := (Stmt.CodeAt_seq_left hT2).singleton
  have hT3 := codeAt_cast (decBEnd + 1) (Stmt.CodeAt_seq_right hT2) (by rw [stmtCodeLen_mov])
  have hCMov1 := (Stmt.CodeAt_seq_left hT3).singleton
  have hT4 := codeAt_cast (decBEnd + 2) (Stmt.CodeAt_seq_right hT3) (by rw [stmtCodeLen_mov])
  have hCCall := (Stmt.CodeAt_seq_left hT4).singleton
  have hT5 := codeAt_cast (decBEnd + 3) (Stmt.CodeAt_seq_right hT4) (by rw [stmtCodeLen_call])
  have hCLoadSt := (Stmt.CodeAt_seq_left hT5).singleton
  have hT6 := codeAt_cast (decBEnd + 4) (Stmt.CodeAt_seq_right hT5) (by rw [stmtCodeLen_load])
  have hCLoadVal := (Stmt.CodeAt_seq_left hT6).singleton
  have hT7 := codeAt_cast (decBEnd + 5) (Stmt.CodeAt_seq_right hT6) (by rw [stmtCodeLen_load])
  have hCCk0 := (Stmt.CodeAt_seq_left hT7).singleton
  have hT8 := codeAt_cast (decBEnd + 6) (Stmt.CodeAt_seq_right hT7) (by rw [stmtCodeLen_const])
  have hCCk1 := (Stmt.CodeAt_seq_left hT8).singleton
  have hT9 := codeAt_cast (decBEnd + 7) (Stmt.CodeAt_seq_right hT8) (by rw [stmtCodeLen_store])
  have hCCk2 := (Stmt.CodeAt_seq_left hT9).singleton
  have hT10 := codeAt_cast (decBEnd + 8) (Stmt.CodeAt_seq_right hT9) (by rw [stmtCodeLen_store])
  have hCCk3 := (Stmt.CodeAt_seq_left hT10).singleton
  have hT11 := codeAt_cast (decBEnd + 9) (Stmt.CodeAt_seq_right hT10) (by rw [stmtCodeLen_store])
  have hCCk4 := (Stmt.CodeAt_seq_left hT11).singleton
  have hT12 := codeAt_cast (decBEnd + 10) (Stmt.CodeAt_seq_right hT11) (by rw [stmtCodeLen_store])
  have hCEncCh := Stmt.CodeAt_seq_left hT12
  let encChEnd := decBEnd + 10 + stmtCodeLen (drvEncodeStmt rt (wordsFor w chMaxBits) chS)
  have hCStop := (Stmt.CodeAt_seq_right hT12).singleton
  exact ⟨exitPC, decBEnd, encChEnd, hCBr, hCCopy, hCDec, rfl, hCMov0, hCMov1, hCCall,
    hCLoadSt, hCLoadVal, hCCk0, hCCk1, hCCk2, hCCk3, hCCk4, hCEncCh, rfl, hCStop⟩

private theorem drv2Stage1Loop_carve {prog : VMProg}
    {drvFn loopPC w advAMaxBits chMaxBits handle1Id earlyPauseId : Nat}
    {rt : WireRTIds} {advQS advAS chS : WireSchema}
    (hCode : CodeAt prog drvFn loopPC (compileStmt loopPC
      (.const drvRZero 0 ;;
       .whileNeq 0 drvRZero (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) ;;
       drvCopyFromBank0Stmt w 1 2 ;;
       drvDecodeStmt rt .bool drvRBuf 2 ;;
       .mov drvScratch drvRSt ;;
       .mov (drvScratch + 1) drvRVal ;;
       .call earlyPauseId drvScratch ;;
       .load drvRSt drvScratch 2 ;;
       .load drvRVal drvScratch 3 ;;
       .const drvRTmp2 0 ;;
       .store drvRTmp2 0 drvRSt ;;
       .store drvRTmp2 1 drvRTmp2 ;;
       .store drvRTmp2 2 drvRTmp2 ;;
       .store drvRTmp2 3 drvRTmp2 ;;
       drvEncodeStmt rt (wordsFor w chMaxBits) chS ;;
       .stop .pause drvRBuf drvRPos))) :
    ∃ exitPC decQEnd thenPC encAEnd,
      fetchInstr prog drvFn (loopPC + 1) = some (.brEq 0 drvRZero exitPC) ∧
      fetchInstr prog drvFn (loopPC + 2) = some (.mov drvRSite 0) ∧
      fetchInstr prog drvFn (loopPC + 3) = some (.mov drvROutPtr 3) ∧
      CodeAt prog drvFn (loopPC + 4) (compileStmt (loopPC + 4) (drvCopyFromBank0Stmt w 1 2)) ∧
      CodeAt prog drvFn (loopPC + 13) (compileStmt (loopPC + 13) (drvDecodeStmt rt advQS drvRBuf 2)) ∧
      decQEnd = loopPC + 13 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2) ∧
      fetchInstr prog drvFn decQEnd = some (.mov drvRQ drvRVal) ∧
      fetchInstr prog drvFn (decQEnd + 1) = some (.mov drvScratch drvRSt) ∧
      fetchInstr prog drvFn (decQEnd + 2) = some (.mov (drvScratch + 1) drvRVal) ∧
      fetchInstr prog drvFn (decQEnd + 3) = some (.call handle1Id drvScratch) ∧
      fetchInstr prog drvFn (decQEnd + 4) = some (.load drvRTag drvScratch 1) ∧
      fetchInstr prog drvFn (decQEnd + 5) = some (.load drvRTmp1 drvScratch 2) ∧
      fetchInstr prog drvFn (decQEnd + 6) = some (.load drvRSt drvRTmp1 2) ∧
      fetchInstr prog drvFn (decQEnd + 7) = some (.load drvRVal drvRTmp1 3) ∧
      fetchInstr prog drvFn (decQEnd + 8) = some (.const drvRZero 0) ∧
      fetchInstr prog drvFn (decQEnd + 9) = some (.brEq drvRTag drvRZero thenPC) ∧
      fetchInstr prog drvFn (decQEnd + 10) = some (.const drvRTmp2 0) ∧
      fetchInstr prog drvFn (decQEnd + 11) = some (.store drvRTmp2 0 drvRSt) ∧
      fetchInstr prog drvFn (decQEnd + 12) = some (.store drvRTmp2 1 drvRSite) ∧
      fetchInstr prog drvFn (decQEnd + 13) = some (.store drvRTmp2 2 drvROutPtr) ∧
      fetchInstr prog drvFn (decQEnd + 14) = some (.store drvRTmp2 3 drvRQ) ∧
      CodeAt prog drvFn (decQEnd + 15) (compileStmt (decQEnd + 15) (drvEncodeStmt rt (wordsFor w chMaxBits) chS)) ∧
      fetchInstr prog drvFn (decQEnd + 15 + stmtCodeLen (drvEncodeStmt rt (wordsFor w chMaxBits) chS)) =
        some (.stop .pause drvRBuf drvRPos) ∧
      CodeAt prog drvFn thenPC (compileStmt thenPC (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS)) ∧
      encAEnd = thenPC + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS) ∧
      CodeAt prog drvFn encAEnd (compileStmt encAEnd (drvCopyToBank0Stmt w)) ∧
      fetchInstr prog drvFn (encAEnd + 8) = some (.mov 0 drvRSite) ∧
      fetchInstr prog drvFn (encAEnd + 9) = some (.mov 4 drvRPos) ∧
      fetchInstr prog drvFn (encAEnd + 10) = some .yieldAdv ∧
      fetchInstr prog drvFn (encAEnd + 11) = some (.const drvRZero 0) ∧
      fetchInstr prog drvFn (encAEnd + 12) = some (.jmp (loopPC + 1)) := by
  have hR1 := codeAt_cast (loopPC + 1) (Stmt.CodeAt_seq_right hCode) (by rw [stmtCodeLen_const])
  have hCWhile := Stmt.CodeAt_seq_left hR1
  have hCBr := Stmt.CodeAt_whileNeq_branch hCWhile
  have hCBody := codeAt_cast (loopPC + 2) (Stmt.CodeAt_whileNeq_body hCWhile) (Nat.add_assoc loopPC 1 1)
  have hCJmp := Stmt.CodeAt_whileNeq_backJmp hCWhile
  have hCMovSite := (Stmt.CodeAt_seq_left hCBody).singleton
  have hB1 := codeAt_cast (loopPC + 3) (Stmt.CodeAt_seq_right hCBody) (by rw [stmtCodeLen_mov])
  have hCMovOut := (Stmt.CodeAt_seq_left hB1).singleton
  have hB2 := codeAt_cast (loopPC + 4) (Stmt.CodeAt_seq_right hB1) (by rw [stmtCodeLen_mov])
  have hCCopyQ := Stmt.CodeAt_seq_left hB2
  have hB3 := codeAt_cast (loopPC + 13) (Stmt.CodeAt_seq_right hB2) (by rw [stmtCodeLen_drvCopyFromBank0])
  have hCDecQ := Stmt.CodeAt_seq_left hB3
  let decQEnd := loopPC + 13 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2)
  have hB4 := Stmt.CodeAt_seq_right hB3
  have hCMovQ := (Stmt.CodeAt_seq_left hB4).singleton
  have hB5 := codeAt_cast (decQEnd + 1) (Stmt.CodeAt_seq_right hB4) (by rw [stmtCodeLen_mov])
  have hCMovA0 := (Stmt.CodeAt_seq_left hB5).singleton
  have hB6 := codeAt_cast (decQEnd + 2) (Stmt.CodeAt_seq_right hB5) (by rw [stmtCodeLen_mov])
  have hCMovA1 := (Stmt.CodeAt_seq_left hB6).singleton
  have hB7 := codeAt_cast (decQEnd + 3) (Stmt.CodeAt_seq_right hB6) (by rw [stmtCodeLen_mov])
  have hCCallH := (Stmt.CodeAt_seq_left hB7).singleton
  have hB8 := codeAt_cast (decQEnd + 4) (Stmt.CodeAt_seq_right hB7) (by rw [stmtCodeLen_call])
  have hCLoadTag := (Stmt.CodeAt_seq_left hB8).singleton
  have hB9 := codeAt_cast (decQEnd + 5) (Stmt.CodeAt_seq_right hB8) (by rw [stmtCodeLen_load])
  have hCLoadPay := (Stmt.CodeAt_seq_left hB9).singleton
  have hB10 := codeAt_cast (decQEnd + 6) (Stmt.CodeAt_seq_right hB9) (by rw [stmtCodeLen_load])
  have hCLoadSt := (Stmt.CodeAt_seq_left hB10).singleton
  have hB11 := codeAt_cast (decQEnd + 7) (Stmt.CodeAt_seq_right hB10) (by rw [stmtCodeLen_load])
  have hCLoadVal := (Stmt.CodeAt_seq_left hB11).singleton
  have hB12 := codeAt_cast (decQEnd + 8) (Stmt.CodeAt_seq_right hB11) (by rw [stmtCodeLen_load])
  have hCZeroIte := (Stmt.CodeAt_seq_left hB12).singleton
  have hCIte := codeAt_cast (decQEnd + 9) (Stmt.CodeAt_seq_right hB12) (by rw [stmtCodeLen_const])
  have hCIteBr0 := Stmt.CodeAt_iteEq_branch hCIte
  have hCElse := codeAt_cast (decQEnd + 10) (Stmt.CodeAt_iteEq_else hCIte) (Nat.add_assoc decQEnd 9 1)
  have hCThen0 := Stmt.CodeAt_iteEq_then hCIte
  have hElseLenEq : stmtCodeLen (
      .const drvRTmp2 0 ;; .store drvRTmp2 0 drvRSt ;; .store drvRTmp2 1 drvRSite ;;
      .store drvRTmp2 2 drvROutPtr ;; .store drvRTmp2 3 drvRQ ;;
      drvEncodeStmt rt (wordsFor w chMaxBits) chS ;;
      .stop .pause drvRBuf drvRPos) = 6 + stmtCodeLen (drvEncodeStmt rt (wordsFor w chMaxBits) chS) := by
    simp only [stmtCodeLen_seq, stmtCodeLen_const, stmtCodeLen_store, stmtCodeLen_stop]
    change _ = (1 + 1 + 1 + 1 + 1 + 1) + _; ac_rfl
  let thenPC := decQEnd + 9 + (6 + stmtCodeLen (drvEncodeStmt rt (wordsFor w chMaxBits) chS)) + 2
  have hCIteBr : fetchInstr prog drvFn (decQEnd + 9) = some (.brEq drvRTag drvRZero thenPC) := by
    rw [hElseLenEq] at hCIteBr0; exact hCIteBr0
  have hCThen := codeAt_cast thenPC hCThen0 (by rw [hElseLenEq])
  have hCCk0 := (Stmt.CodeAt_seq_left hCElse).singleton
  have hE1 := codeAt_cast (decQEnd + 11) (Stmt.CodeAt_seq_right hCElse) (by rw [stmtCodeLen_const])
  have hCCk1 := (Stmt.CodeAt_seq_left hE1).singleton
  have hE2 := codeAt_cast (decQEnd + 12) (Stmt.CodeAt_seq_right hE1) (by rw [stmtCodeLen_store])
  have hCCk2 := (Stmt.CodeAt_seq_left hE2).singleton
  have hE3 := codeAt_cast (decQEnd + 13) (Stmt.CodeAt_seq_right hE2) (by rw [stmtCodeLen_store])
  have hCCk3 := (Stmt.CodeAt_seq_left hE3).singleton
  have hE4 := codeAt_cast (decQEnd + 14) (Stmt.CodeAt_seq_right hE3) (by rw [stmtCodeLen_store])
  have hCCk4 := (Stmt.CodeAt_seq_left hE4).singleton
  have hE5 := codeAt_cast (decQEnd + 15) (Stmt.CodeAt_seq_right hE4) (by rw [stmtCodeLen_store])
  have hCEncCh := Stmt.CodeAt_seq_left hE5
  have hCStopP := (Stmt.CodeAt_seq_right hE5).singleton
  have hCEncA := Stmt.CodeAt_seq_left hCThen
  let encAEnd := thenPC + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS)
  have hTh1 := Stmt.CodeAt_seq_right hCThen
  have hCCopyA := Stmt.CodeAt_seq_left hTh1
  have hTh2 := codeAt_cast (encAEnd + 8) (Stmt.CodeAt_seq_right hTh1) (by rw [stmtCodeLen_drvCopyToBank0])
  have hCMov0 := (Stmt.CodeAt_seq_left hTh2).singleton
  have hTh3 := codeAt_cast (encAEnd + 9) (Stmt.CodeAt_seq_right hTh2) (by rw [stmtCodeLen_mov])
  have hCMov4 := (Stmt.CodeAt_seq_left hTh3).singleton
  have hTh4 := codeAt_cast (encAEnd + 10) (Stmt.CodeAt_seq_right hTh3) (by rw [stmtCodeLen_mov])
  have hCYield := (Stmt.CodeAt_seq_left hTh4).singleton
  have hCZeroEnd := (codeAt_cast (encAEnd + 11) (Stmt.CodeAt_seq_right hTh4) (by rw [stmtCodeLen_yieldAdv])).singleton
  have hCJmpEnd : fetchInstr prog drvFn (encAEnd + 12) = some (.jmp (loopPC + 1)) := by
    have hPCJmp : loopPC + 1 + 1 + stmtCodeLen
        (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) = encAEnd + 12 := by
      rw [stmtCodeLen_drv2Stage1LoopBody]
      dsimp only [decQEnd, thenPC, encAEnd]
      change loopPC + 1 + 1 + ((13 + 9 + 6 + 2 + 12 - 2) + _ + _ + _) = _; ac_rfl
    rw [← hPCJmp]; exact hCJmp
  exact ⟨_, decQEnd, thenPC, encAEnd, hCBr, hCMovSite, hCMovOut, hCCopyQ, hCDecQ, rfl,
    hCMovQ, hCMovA0, hCMovA1, hCCallH, hCLoadTag, hCLoadPay, hCLoadSt, hCLoadVal,
    hCZeroIte, hCIteBr, hCCk0, hCCk1, hCCk2, hCCk3, hCCk4, hCEncCh, hCStopP,
    hCEncA, rfl, hCCopyA, hCMov0, hCMov4, hCYield, hCZeroEnd, hCJmpEnd⟩

private theorem drvStage1EarlyPause_sound {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {Ch St AdvSt : Type} [BitCodec Ch]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat}
    {drvFn loopPC advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W}
    {advQS advAS chS : WireSchema}
    {stInv1 : St → FVal → Prop} {stInvPausedQ : St → G.Domain → FVal → Prop} {stInvPausedH : St → FVal → Prop}
    {qVal : G.Domain → FVal}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {handleCost : G.Domain → FCost} {earlyPauseCost : FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (C : DrvStage1Ctx G W w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords
      drvFn loopPC advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth
      layout prog ansBG ansBW p oracleSem advQS advAS chS stInv1 stInvPausedQ stInvPausedH qVal
      handle1 earlyPause handleCost earlyPauseCost)
    {yf sf qMax stepBMax bulkBMax qBMax heapBMax : Nat} {st0 : VMState} {s : St} {stVal : FVal} {aOut : Bool}
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = loopPC + 1) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hAdvSite0 : st0.advSite = 0)
    (hLoHp : lo ≤ st0.hp)
    (hHpB : st0.hp + drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost ≤ maxAddr)
    (hUnit0 : UnitAt lo st0) (hStInv : stInv1 s stVal)
    (hReprSt : ReprFVal w st0.mem lo st0.hp (st0.reg drvRSt) stVal)
    (hReg0 : st0.reg 0 = 0) (hRegZ : st0.reg drvRZero = 0)
    (hLen1 : st0.reg 2 = 1) (hFitA : Fits w (st0.reg 2 + (w - 1)))
    (hPtrB : st0.reg 1 + wordsFor w (st0.reg 2) ≤ addrBound)
    (hUnp : ValUnpacked w st0.bank0 (st0.reg 1) (st0.reg 2) aOut)
    (hFitB0 : ∀ a, Fits w (st0.bank0 a))
    (hFuel : drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost ≤ sf) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st0 0 .halted ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 .halted)
      (simulateQ (restrictAnsAt (spec := W) ansBW)
        (do let (ch, s') ← earlyPause s aOut; pure (ch, (s', .halted))))
      (DrvStage1Post G w addrBound n_adv lo qMax stepBMax bulkBMax qBMax heapBMax ansBG handleCost
        burst stInvPausedQ stInvPausedH qVal st0
        (drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost)
        (drvStage1EarlyPauseBulk w chMaxBits earlyPauseCost)
        earlyPauseCost.q
        (drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost)) := by
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) C.E.hw
  have hLoSc0 : drvFP + drvScratch ≤ lo := drvSc_base_le C.hLoSc
  have hLoScBool : drvFP + drvScratch + decScratchRegs .bool + rtMaxRegs ≤ lo := drvSc_le_of_le C.hLoSc le_max5_4
  have hLoScCh : drvFP + drvScratch + encScratchRegs chS + rtMaxRegs ≤ lo := drvSc_le_of_le C.hLoSc le_max5_5
  have hLoMax : lo ≤ maxAddr := drv_lo_le_max hLoHp hHpB
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc0 hLoMax
  have hFpSc1 : drvFP + (drvScratch + 1) ≤ maxAddr := Nat.le_trans (drvFp_sc1_le C.hLoSc (by decide)) hLoMax
  rcases drv2Stage1EarlyPause_carve C.hCode with
    ⟨exitPC, decBEnd, encChEnd, hCBr', hCCopy, hCDec, hDecBDef, hCMov0, hCMov1, hCCall,
     hCLoadSt, hCLoadVal, hCCk0, hCCk1, hCCk2, hCCk3, hCCk4, hCEncCh, hEncChDef, hCStop⟩
  have hStopLt : decBEnd + 3 < (prog[drvFn]'C.hDrvLt).size := fetchInstr_pc_lt C.hDrvLt hCLoadSt
  have dBr := drvStep_brEq C.E (st := st0) (by rw [hFn0, hPC0]; exact hCBr')
    (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS0]; simp)
  let st1 := { st0 with pc := if st0.reg 0 = st0.reg drvRZero then exitPC else st0.pc + 1, steps := st0.steps + 1 }
  have hHp1 : st1.hp = st0.hp := rfl
  have hReg1_2 : st1.reg 2 = 1 := hLen1
  have hPC1 : st1.pc = exitPC := by simp [st1, hReg0, hRegZ]
  have hW1 : wordsFor w 1 = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hwPos, ↓reduceIte]
    rw [Nat.add_comm 1 w, Nat.add_sub_cancel]; exact Nat.div_self hwPos
  rcases drvCopyFromBank0_exec (st0 := st1) C.E hCCopy hFn0 hPC1 hFp0 (by rw [hCS0]; simp) hLoSc0 hLoHp
      (by decide) (by decide) (by decide) (by decide) hFitA
      (by change st0.hp + wordsFor w (st0.reg 2) ≤ maxAddr; rw [hLen1, hW1]
          exact nat_ep_hp_copy hHpB)
      (fun _ => Nat.le_trans hPtrB C.hDisj) with
    ⟨st2, hFn2, hPC2, hB02, hRB2, hHp2, hCopy2, hMem2, dCopy⟩
  have hHp2' : st2.hp = st0.hp + 1 := by rw [hHp2, hHp1, hReg1_2, hW1]
  have hFp2 : st2.fp = drvFP := dCopy.hFp.trans hFp0
  have hCS2 : st2.callStack = [] := dCopy.hCS.trans hCS0
  have hBuf2 := bufOfBank0Copy hwPos (mem := st2.mem) (b0 := st0.bank0) (buf := st0.hp) hCopy2 hUnp hFitB0
  have hReg2_2 : st2.reg 2 = (BitCodec.encode aOut).length := by
    unfold VMState.reg
    rw [hFp2, hMem2 (drvFP + 2) (Or.inl (hHp1 ▸ fp_reg_lt hLoSc0 hLoHp (by decide))) (by decide) (by decide) (by decide) (by decide)]
    have hL1 : st1.mem (drvFP + 2) = st0.reg 2 := by simp [st1, VMState.reg, hFp0]
    rw [hL1, hUnp.1]
  have hBoolLen : (BitCodec.encode aOut).length = 1 := hUnp.1.symm.trans hLen1
  have hDecBool : WireCodec.decodeW w .bool (BitCodec.encode aOut) = some (.bool aOut, []) :=
    decodeW_bool_encode w aOut
  rcases drvDecode_exec (maxBits := 1) C.E hCDec hFn2 hPC2 hFp2 hCS2 trivial
      (by decide) (by decide) (by decide) (by decide) hLoScBool
      (hHp2' ▸ Nat.le_trans hLoHp (Nat.le_succ _))
      (hHp2' ▸ nat_ep_hp_dec hHpB) hLoHp
      (by rw [hHp2', hBoolLen, hW1]) hRB2 hReg2_2 (Nat.le_of_eq hBoolLen)
      (CompileOps.fits_of_lt_pow32 C.E.hw (by rw [hBoolLen]; decide)) hBuf2.1 hBuf2.2 hDecBool with
    ⟨st3, hFn3, hPC3', hB03, hHp3Le, hReprB3, hMem3, hRg3, dDec⟩
  have hFp3 : st3.fp = drvFP := dDec.hFp.trans hFp2
  have hCS3 : st3.callStack = [] := dDec.hCS.trans hCS2
  have hPC3 : st3.pc = decBEnd := hPC3'.trans hDecBDef.symm
  have dMov0 := drvStep_mov C.E (st := st3) (by rw [hFn3, hPC3]; exact hCMov0)
    (by rw [hFp3]; exact hMaxSc) (by rw [hFp3]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS3]; simp)
  let st4 := { st3.setReg drvScratch (st3.reg drvRSt) with pc := st3.pc + 1, steps := st3.steps + 1 }
  have hFp4 : st4.fp = drvFP := hFp3
  have hPC4 : st4.pc = decBEnd + 1 := by change st3.pc + 1 = decBEnd + 1; rw [hPC3]
  have dMov1 := drvStep_mov C.E (st := st4) (by rw [show st4.curFn = drvFn from hFn3, hPC4]; exact hCMov1)
    (by rw [hFp4]; exact hFpSc1) (by rw [hFp4]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st4.callStack = [] from hCS3]; simp)
  let st5 := { st4.setReg (drvScratch + 1) (st4.reg drvRVal) with pc := st4.pc + 1, steps := st4.steps + 1 }
  have hFp5 : st5.fp = drvFP := hFp3
  have hPC5 : st5.pc = decBEnd + 2 := by change st4.pc + 1 = decBEnd + 2; rw [hPC4]
  have dPre : DrvDet C.E st0 st5 (12 + drvDecodeSteps .bool 1) 1 (1 + decHeapBound .bool 1) :=
    ((((dBr.trans dCopy).trans dDec).trans dMov0).trans dMov1).weaken
      (Nat.le_of_eq (by change 1 + 9 + _ + 1 + 1 = (1 + 9 + 1 + 1) + _; ac_rfl))
      (by rw [hReg1_2, hW1])
      (by simp only [Nat.zero_add, Nat.add_zero, hReg1_2, hW1]; exact le_rfl)
  have hMem53 : ∀ a, lo ≤ a → st5.mem a = st3.mem a := fun a ha => by
    simp only [st5, st4, VMState.setReg, hFp3,
      Function.update_of_ne (fp_sc1_ne_of_lo C.hLoSc (by decide) ha),
      Function.update_of_ne (fp_sc_ne_of_lo C.hLoSc (by decide) ha)]
  have hMem50 : ∀ a, lo ≤ a → a < st0.hp → st5.mem a = st0.mem a := fun a h1 h2 => by
    rw [hMem53 a h1, hMem3 a (Or.inr ⟨h1, hHp2' ▸ Nat.lt_succ_of_lt h2⟩),
        hMem2 a (Or.inl (hHp1 ▸ h2))
          (fp_reg_ne_of_lo hLoSc0 (by decide) h1) (fp_reg_ne_of_lo hLoSc0 (by decide) h1)
          (fp_reg_ne_of_lo hLoSc0 (by decide) h1) (fp_reg_ne_of_lo hLoSc0 (by decide) h1)]
  have hArg0_5 : ReprFVal w st5.mem lo st5.hp (st5.mem (drvFP + drvScratch)) stVal := by
    have hV : st5.mem (drvFP + drvScratch) = st0.reg drvRSt := by
      simp only [st5, st4, VMState.setReg, hFp3,
        Function.update_of_ne (by decide : drvFP + drvScratch ≠ drvFP + (drvScratch + 1)), Function.update_self]
      rw [hRg3 drvRSt (by decide) (by decide) (by decide) (by decide)]
      unfold VMState.reg; rw [hFp2, hFp0, hMem2 _ (Or.inl (hHp1 ▸ fp_reg_lt hLoSc0 hLoHp (by decide))) (by decide) (by decide) (by decide) (by decide)]
    rw [hV]; exact hReprSt.mono_hp dPre.hHpLe hMem50
  have hArg1_5 : ReprFVal w st5.mem lo st5.hp (st5.mem (drvFP + drvScratch + 1)) (.bool aOut) := by
    have hV : st5.mem (drvFP + drvScratch + 1) = st3.reg drvRVal := by
      rw [Nat.add_assoc]; simp only [st5, VMState.setReg, hFp4, Function.update_self]
      change st4.mem (st4.fp + drvRVal) = st3.reg drvRVal; rw [hFp4]
      simp only [st4, VMState.setReg, hFp3, Function.update_of_ne (by decide : drvFP + drvRVal ≠ drvFP + drvScratch)]
      simp only [VMState.reg, hFp3]
    rw [hV]; exact hReprB3.mono_hp le_rfl (fun a h1 _ => hMem53 a h1)
  have hUnit5 : UnitAt lo st5 := unitAt_of_agree hUnit0 (hMem50 lo le_rfl hUnit0.1) dPre.hHpLe
  have hArity5 : (if (p[earlyPauseId]'C.hEarlyPauseId).arity = 1 then [stVal] else [stVal, .bool aOut]).length =
      (p[earlyPauseId]'C.hEarlyPauseId).arity := by
    rcases C.hEarlyPauseArity with h | h <;> simp [h]
  have hArgs5 : ∀ i (hi : i < (p[earlyPauseId]'C.hEarlyPauseId).arity),
      ReprFVal w st5.mem lo st5.hp (st5.mem (drvFP + drvScratch + i))
        ((if (p[earlyPauseId]'C.hEarlyPauseId).arity = 1 then [stVal] else [stVal, .bool aOut])[i]'(hArity5.symm ▸ hi)) := by
    intro i hi
    rcases C.hEarlyPauseArity with h1 | h2
    · simp only [h1] at hi ⊢; exact reprArgs1 (w := w) (lo := lo) (hp := st5.hp) (mem := st5.mem) rfl hArg0_5 i hi
    · simp only [h2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hi ⊢
      exact reprArgs2 (w := w) (lo := lo) (hp := st5.hp) (mem := st5.mem) rfl hArg0_5 hArg1_5 i hi
  apply dPre.coro trivial (nat_ep_steps_12 hFuel)
  rw [simulateQ_bind]
  have hTailExec : ∀ (st6 : VMState) (env6 : FEnv) (c6 : FCost) (res : Ch × St),
      DrvCallPost w lo maxAddr drvFn (decBEnd + 2) p earlyPauseId earlyPauseCost st5 st6 env6 c6 →
      (∃ stVal' chVal, env6 0 = .tuple [stVal', chVal] ∧ stInvPausedH res.2 stVal' ∧
        WireCodec.encode chS chVal = some (BitCodec.encode res.1) ∧ (BitCodec.encode res.1).length ≤ chMaxBits) →
      ∃ (stE : VMState) (stVal' : FVal),
        stE.curFn = drvFn ∧ stE.pc = encChEnd ∧ stE.fp = drvFP ∧ stE.callStack = [] ∧
        lo ≤ stE.hp ∧ stE.hp ≤ maxAddr ∧ UnitAt lo stE ∧
        stInvPausedH res.2 stVal' ∧
        ReprFVal w stE.mem lo stE.hp (stE.mem 0) stVal' ∧
        ValUnpacked w stE.mem (stE.reg drvRBuf) (stE.reg drvRPos) res.1 ∧
        stE.reg drvRBuf + wordsFor w (stE.reg drvRPos) ≤ maxAddr ∧
        wordsFor w (stE.reg drvRPos) ≤ wordsFor w chMaxBits ∧
        DrvDet C.E st6 stE (7 + drvEncodeSteps (wordsFor w chMaxBits) chS chMaxBits) 0 (wordsFor w chMaxBits) := by
    intro st6 env6 c6 res hP6 ⟨stVal', chVal, hTupEq, hInvH', hEncCh, hChLenLe⟩
    rcases drvUnpackTuple_exec C.E hLoSc0 le_rfl (by decide) hCLoadSt hCLoadVal
        hP6.hFn hP6.hPC hP6.hFp hP6.hCS hP6.hHpMax (hTupEq ▸ hP6.hRet) with
      ⟨st8, hFn8, hPC8, hFp8, hCS8, _, hHp8, hReprSt8, hReprCh8, hMem8, dUnp⟩
    have hLoHp8 : lo ≤ st8.hp := by rw [hHp8]; exact Nat.le_trans (Nat.le_trans hLoHp dPre.hHpLe) hP6.hHpLe
    have hUnit8 : UnitAt lo st8 := unitAt_of_agree hP6.hUnit
      (hMem8 lo (fp_reg_ne_of_lo hLoSc0 (by decide) le_rfl) (fp_reg_ne_of_lo hLoSc0 (by decide) le_rfl)) (by rw [hHp8])
    rcases drvSaveCkpt_exec C.E hLoSc0 (by decide) (by decide) (by decide)
        hCCk0 hCCk1 hCCk2 hCCk3 hCCk4 hFn8 hPC8 hFp8 hCS8
        (by rw [hHp8]; exact hP6.hHpMax) hLoHp8 with
      ⟨st13, hFn13, hPC13, hFp13, hCS13, _, hHp13, hCk0, _, _, _, hMem13, dCkpt⟩
    have hPres8_13 : ∀ a, lo ≤ a → a < st8.hp → st13.mem a = st8.mem a := fun a h1 _ =>
      hMem13 a (Nat.le_trans (by decide : 4 ≤ drvFP + drvScratch) (Nat.le_trans hLoSc0 h1))
        (fp_reg_ne_of_lo hLoSc0 (by decide) h1)
    have hReprSt13 : ReprFVal w st13.mem lo st13.hp (st13.mem 0) stVal' := by
      rw [hCk0, hHp13]; exact hReprSt8.mono_hp le_rfl hPres8_13
    have hReprCh13 : ReprFVal w st13.mem lo st13.hp (st13.reg drvRVal) chVal := by
      have hV : st13.reg drvRVal = st8.reg drvRVal := by
        unfold VMState.reg; rw [hFp13, hFp8, hMem13 _ (by decide) (by decide)]
      rw [hV, hHp13]; exact hReprCh8.mono_hp le_rfl hPres8_13
    have hUnit13 : UnitAt lo st13 := unitAt_of_agree hUnit8 (hPres8_13 lo le_rfl hUnit8.1) (by rw [hHp13])
    have hHpEncB : st13.hp + wordsFor w chMaxBits ≤ maxAddr := by
      rw [hHp13, hHp8]
      exact nat_ep_hp_enc (nat_le_add_of_sub_le (nat_chain2 dPre.hHpB hP6.hHpB)) hHpB
    rcases drvEncode_exec (maxBits := chMaxBits) C.E hCEncCh hFn13 hPC13 hFp13 hCS13
        C.hChS hLoScCh (by rw [hHp13]; exact hLoHp8) hHpEncB C.hFitChW hReprCh13 hEncCh hChLenLe
        (Nat.le_trans hChLenLe (WireCodec.wordsFor_pos_mul hwPos))
        (CompileOps.fits_of_le (Nat.le_trans hChLenLe (Nat.le_add_right _ _)) C.hFitCh) with
      ⟨stE, hFnE, hPCE', _, hHpE, hRBE, hRPE, _, hSliceE, _, hMemE, _, dEnc⟩
    have hFpE : stE.fp = drvFP := dEnc.hFp.trans hFp13
    have hCSE : stE.callStack = [] := dEnc.hCS.trans hCS13
    have hPCE : stE.pc = encChEnd := hPCE'.trans hEncChDef.symm
    have hUnpE : ValUnpacked w stE.mem (stE.reg drvRBuf) (stE.reg drvRPos) res.1 := by
      rw [hRBE, hRPE]
      exact ⟨rfl, WireCodec.unpackWords_eq_of_buf hwPos hSliceE⟩
    refine ⟨stE, stVal', hFnE, hPCE, hFpE, hCSE, by rw [hHpE]; exact Nat.le_trans (by rw [hHp13]; exact hLoHp8) (Nat.le_add_right _ _),
      by rw [hHpE]; exact hHpEncB,
      unitAt_of_agree hUnit13 (hMemE lo (Or.inr ⟨le_rfl, hUnit13.1⟩)) (by rw [hHpE]; exact Nat.le_add_right _ _),
      hInvH', ?_, hUnpE, ?_, by rw [hRPE]; exact WireCodec.wordsFor_mono hChLenLe,
      ((dUnp.trans dCkpt).trans dEnc).weaken le_rfl le_rfl (by rw [Nat.zero_add])⟩
    · rw [hMemE 0 (Or.inl (by decide))]
      exact hReprSt13.mono_hp (by rw [hHpE]; exact Nat.le_add_right _ _) (fun a h1 h2 => hMemE a (Or.inr ⟨h1, h2⟩))
    · rw [hRBE, hRPE]
      exact Nat.le_trans (Nat.add_le_add_left (WireCodec.wordsFor_mono hChLenLe) _) hHpEncB
  apply drvCall_coro_liftPaused C.E C.hDrvGe C.hDrvLt hStopLt C.hOracle C.hEarlyPauseId hCCall
    (show st5.curFn = drvFn from hFn3) hPC5 hFp5 (show st5.callStack = [] from hCS3) hArity5 C.hStackH (Nat.le_trans hLoHp dPre.hHpLe)
    (nat_ep_hp_call (nat_le_add_of_sub_le dPre.hHpB) hHpB)
    C.hCSH hUnit5 hArgs5 (C.hEarlyPauseOk s stVal aOut hStInv)
    (nat_fuel_sub1 dPre.hStB (nat_ep_steps_call hFuel))
  · intro st6 env6 c6 res hP6 hPost6
    rcases hTailExec st6 env6 c6 res hP6 hPost6 with
      ⟨stE, _, hFnE, hPCE, hFpE, hCSE, _, _, _, _, _, _, hBufEndE, _, dPost⟩
    have hRemPost : 7 + drvEncodeSteps (wordsFor w chMaxBits) chS chMaxBits + 1 ≤
        sf - (st5.steps - st0.steps) - (st6.steps - st5.steps) :=
      nat_fuel_sub2 dPre.hStB hP6.hStB (nat_ep_steps_post hFuel)
    exact (dPost.coro (cur := .halted) (yf := yf) (Post := fun _ _ => True) trivial (Nat.le_trans (Nat.le_succ _) hRemPost)
      (drvStop_coro C.E hCStop hFnE hPCE hFpE hCSE hMaxSc hBufEndE (nat_fuel_sub1 dPost.hStB hRemPost) (y := ()) trivial)).1
  · intro st6 env6 c6 res hP6 hPost6 hLiftPaused
    rcases hTailExec st6 env6 c6 res hP6 hPost6 with
      ⟨stE, stVal', hFnE, hPCE, hFpE, hCSE, hLoHpE, _, hUnitE, hInvH', hReprCk0E, hUnpE, hBufEndE, hChWLe, dPost⟩
    have hStopMem := drvDet_stopPause_mem dPost hCStop hFnE hPCE
    rcases hLiftPaused _ _ _ _ hStopMem with ⟨fuel0, hMem5⟩
    have hSiteP : ({ stE with steps := stE.steps + 1, bulkWords := stE.bulkWords + wordsFor w (stE.reg drvRPos) }).advSite = 0 :=
      (drvDet_paused_advSite dPre hMem5).trans hAdvSite0
    have hRemPost : 7 + drvEncodeSteps (wordsFor w chMaxBits) chS chMaxBits + 1 ≤
        sf - (st5.steps - st0.steps) - (st6.steps - st5.steps) :=
      nat_fuel_sub2 dPre.hStB hP6.hStB (nat_ep_steps_post hFuel)
    rcases res with ⟨ch, s'⟩
    dsimp only; rw [simulateQ_pure]
    exact (dPost.coro (cur := .halted) (yf := yf) (curSite := 0) trivial (Nat.le_trans (Nat.le_succ _) hRemPost)
      (drvStop_coro (curSite := 0) C.E hCStop hFnE hPCE hFpE hCSE hMaxSc hBufEndE (nat_fuel_sub1 dPost.hStB hRemPost)
        (y := (ch, (s', PausedAdv.halted))) (by
          dsimp only
          refine ⟨_, stE.reg drvRBuf, stE.reg drvRPos, .halted, rfl, hUnpE,
            ⟨hLoHpE, hUnitE, rfl, hSiteP, stVal', hInvH', hReprCk0E⟩,
            Nat.le_trans dPre.hStLe (Nat.le_trans hP6.hStLe (Nat.le_trans dPost.hStLe (Nat.le_succ _))),
            Nat.le_trans (nat_chain3_add dPre.hStB hP6.hStB dPost.hStB) (Nat.le_of_eq (nat_ep_steps_eq _ _ _)),
            Nat.le_trans dPre.hBkLe (Nat.le_trans hP6.hBkLe (Nat.le_trans dPost.hBkLe (Nat.le_add_right _ _))),
            Nat.le_trans (nat_chain3_add dPre.hBkB hP6.hBkB dPost.hBkB) (nat_ep_bulk hChWLe),
            Nat.le_trans (dPre.hQ ▸ hP6.hQLe) (dPost.hQ ▸ le_rfl),
            by dsimp only; rw [dPost.hQ, ← dPre.hQ]; exact hP6.hQB,
            Nat.le_trans dPre.hHpLe (Nat.le_trans hP6.hHpLe dPost.hHpLe),
            nat_chain3 dPre.hHpB hP6.hHpB dPost.hHpB⟩))).2

/-- Post-call tagged-tuple unpacker + `iteEq` tag branch used by `drvStage1Loop_core`. -/
private theorem drvStage1_midUnpack {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn decQEnd thenPC handle1Id curSite : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {handle1Cost : FCost}
    {st0 st8 st9 : VMState} {env9 : FEnv} {c9 : FCost} {tag : Nat} {stVal' v1 qV : FVal}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hLoSc : drvFP + drvScratch ≤ lo) (hMaxSc : drvFP + drvScratch ≤ maxAddr)
    (hCLoadTag : fetchInstr prog drvFn (decQEnd + 4) = some (.load drvRTag drvScratch 1))
    (hCLoadPay : fetchInstr prog drvFn (decQEnd + 5) = some (.load drvRTmp1 drvScratch 2))
    (hCLoadSt : fetchInstr prog drvFn (decQEnd + 6) = some (.load drvRSt drvRTmp1 2))
    (hCLoadVal : fetchInstr prog drvFn (decQEnd + 7) = some (.load drvRVal drvRTmp1 3))
    (hCZeroIte : fetchInstr prog drvFn (decQEnd + 8) = some (.const drvRZero 0))
    (hCIteBr : fetchInstr prog drvFn (decQEnd + 9) = some (.brEq drvRTag drvRZero thenPC))
    (hFp8 : st8.fp = drvFP) (hB08 : st8.bank0 = st0.bank0)
    (hReg8_Site : st8.reg drvRSite = st0.reg 0) (hReg8_Out : st8.reg drvROutPtr = st0.reg 3)
    (hReg0 : st0.reg 0 = curSite)
    (hReprQ8 : ReprFVal w st8.mem lo st8.hp (st8.reg drvRQ) qV)
    (hP9 : DrvCallPost w lo maxAddr drvFn (decQEnd + 3) p handle1Id handle1Cost st8 st9 env9 c9)
    (hTagEq : env9 0 = .tagged tag (.tuple [stVal', v1])) :
    ∃ st14 : VMState,
      st14.curFn = drvFn ∧ st14.pc = (if tag = 0 then thenPC else decQEnd + 10) ∧
      st14.fp = drvFP ∧ st14.callStack = [] ∧ st14.bank0 = st0.bank0 ∧
      st14.hp = st9.hp ∧ UnitAt lo st14 ∧
      ReprFVal w st14.mem lo st14.hp (st14.reg drvRSt) stVal' ∧
      ReprFVal w st14.mem lo st14.hp (st14.reg drvRVal) v1 ∧
      ReprFVal w st14.mem lo st14.hp (st14.reg drvRQ) qV ∧
      st14.reg drvRSite = curSite ∧ st14.reg drvROutPtr = st0.reg 3 ∧
      DrvDet E st9 st14 6 0 0 := by
  rcases drvUnpackTagged_exec E hLoSc hCLoadTag hCLoadPay
      hP9.hFn hP9.hPC hP9.hFp hP9.hCS hP9.hHpMax (hTagEq ▸ hP9.hRet) with
    ⟨st11, hFn11, hPC11, hFp11, hCS11, hB011, hHp11, hTag11, hReprTup11, hMem11, dTag⟩
  rcases drvUnpackTuple_exec E hLoSc (by decide) (by decide) hCLoadSt hCLoadVal
      hFn11 hPC11 hFp11 hCS11 (by rw [hHp11]; exact hP9.hHpMax) hReprTup11 with
    ⟨st13, hFn13, hPC13, hFp13, hCS13, hB013, hHp13, hReprSt13, hReprV13, hMem13, dTup⟩
  have dZ := drvStep_const E (st := st13) (by rw [hFn13, hPC13]; exact hCZeroIte)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp13]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS13]; simp)
  let st13z := { st13.setReg drvRZero 0 with pc := st13.pc + 1, steps := st13.steps + 1 }
  have hFp13z : st13z.fp = drvFP := hFp13
  have hPC13z : st13z.pc = decQEnd + 9 := by change st13.pc + 1 = _; rw [hPC13]
  have dBrIte := drvStep_brEq E (st := st13z) (by rw [show st13z.curFn = drvFn from hFn13, hPC13z]; exact hCIteBr)
    (by rw [hFp13z]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp13z]; exact fp_reg_le hMaxSc (by decide))
    (by rw [show st13z.callStack = [] from hCS13]; simp)
  let st14 := { st13z with pc := if st13z.reg drvRTag = st13z.reg drvRZero then thenPC else st13z.pc + 1, steps := st13z.steps + 1 }
  have hMem14_13 : ∀ a ≠ drvFP + drvRZero, st14.mem a = st13.mem a := fun a ha => by
    simp only [st14, st13z, VMState.setReg, hFp13, Function.update_of_ne ha]
  have hMem14_9 : ∀ a, a ≠ drvFP + drvRZero → a ≠ drvFP + drvRSt → a ≠ drvFP + drvRVal →
      a ≠ drvFP + drvRTag → a ≠ drvFP + drvRTmp1 → st14.mem a = st9.mem a := fun a h1 h2 h3 h4 h5 => by
    rw [hMem14_13 a h1, hMem13 a h2 h3, hMem11 a h4 h5]
  have hMem14_Heap : ∀ a, lo ≤ a → a < st9.hp → st14.mem a = st9.mem a := fun a h1 _ =>
    hMem14_9 a (fp_reg_ne_of_lo hLoSc (by decide) h1) (fp_reg_ne_of_lo hLoSc (by decide) h1)
      (fp_reg_ne_of_lo hLoSc (by decide) h1) (fp_reg_ne_of_lo hLoSc (by decide) h1) (fp_reg_ne_of_lo hLoSc (by decide) h1)
  have hTag14 : st13z.reg drvRTag = tag := by
    change st13z.mem (st13z.fp + drvRTag) = tag; rw [hFp13z]
    simp only [st13z, VMState.setReg, hFp13, Function.update_of_ne (by decide : drvFP + drvRTag ≠ drvFP + drvRZero)]
    rw [hMem13 _ (by decide) (by decide)]; simpa [VMState.reg, hFp11] using hTag11
  have hZero14 : st13z.reg drvRZero = 0 := by
    change st13z.mem (st13z.fp + drvRZero) = 0; rw [hFp13z]
    simp only [st13z, VMState.setReg, hFp13, Function.update_self]
  have hPC14 : st14.pc = if tag = 0 then thenPC else decQEnd + 10 := by
    change (if st13z.reg drvRTag = st13z.reg drvRZero then thenPC else st13z.pc + 1) = _
    rw [hTag14, hZero14, hPC13z]
  have hHp14 : st14.hp = st9.hp := hHp13.trans hHp11
  refine ⟨st14, hFn13, hPC14, hFp13z, hCS13, hB013.trans (hB011.trans (hP9.hB0.trans hB08)),
    hHp14, unitAt_of_agree hP9.hUnit (hMem14_Heap lo le_rfl hP9.hUnit.1) (by rw [hHp14]), ?_, ?_, ?_, ?_, ?_,
    ((dTag.trans dTup).trans dZ).trans dBrIte⟩
  · have hV : st14.reg drvRSt = st13.reg drvRSt := by
      unfold VMState.reg; rw [hFp13z, hFp13, hMem14_13 _ (by decide)]
    rw [hV]; exact hReprSt13.mono_hp le_rfl (fun a h1 _ => hMem14_13 a (fp_reg_ne_of_lo hLoSc (by decide) h1))
  · have hV : st14.reg drvRVal = st13.reg drvRVal := by
      unfold VMState.reg; rw [hFp13z, hFp13, hMem14_13 _ (by decide)]
    rw [hV]; exact hReprV13.mono_hp le_rfl (fun a h1 _ => hMem14_13 a (fp_reg_ne_of_lo hLoSc (by decide) h1))
  · have hV : st14.reg drvRQ = st8.reg drvRQ := by
      unfold VMState.reg; rw [hFp13z, hFp8, hMem14_9 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hP9.hPres.1 _ (by decide)
    rw [hV, hHp14]; exact hReprQ8.mono_hp hP9.hHpLe (fun a h1 h2 => (hMem14_Heap a h1 (Nat.lt_of_lt_of_le h2 hP9.hHpLe)).trans (hP9.hPres.2 a h1 h2))
  · unfold VMState.reg; rw [hFp13z, hMem14_9 _ (by decide) (by decide) (by decide) (by decide) (by decide), hP9.hPres.1 _ (by decide)]
    have hS : st8.mem (drvFP + drvRSite) = st0.reg 0 := by simpa [VMState.reg, hFp8] using hReg8_Site
    exact hS.trans hReg0
  · unfold VMState.reg; rw [hFp13z, hMem14_9 _ (by decide) (by decide) (by decide) (by decide) (by decide), hP9.hPres.1 _ (by decide)]
    simpa [VMState.reg, hFp8] using hReg8_Out

/-- Pause-on-query (`inr`) branch of `drvStage1Loop_core`: saves checkpoint `[0..3]`,
    encodes `ch : Ch`, executes `.stop .pause`, and records remaining `QueryCostWithin` budgets. -/
private theorem drvStage1_pauseOnQuery {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {Ch St AdvSt : Type} [BitCodec Ch]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat}
    {drvFn loopPC advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W}
    {advQS advAS chS : WireSchema}
    {stInv1 : St → FVal → Prop} {stInvPausedQ : St → G.Domain → FVal → Prop} {stInvPausedH : St → FVal → Prop}
    {qVal : G.Domain → FVal}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {handleCost : G.Domain → FCost} {earlyPauseCost : FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (C : DrvStage1Ctx G W w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords
      drvFn loopPC advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth
      layout prog ansBG ansBW p oracleSem advQS advAS chS stInv1 stInvPausedQ stInvPausedH qVal
      handle1 earlyPause handleCost earlyPauseCost)
    {q' stepB bulkB qB heapB yf sf curSite decQEnd encChLen : Nat}
    {st0 st8 st9 st14 : VMState} {env9 : FEnv} {c9 : FCost}
    {q : G.Domain} {kq : G.Range q → OracleComp (unifSpec + G) Bool}
    {ch : Ch} {s' : St} {stVal' chVal : FVal}
    {res : (Nat → Nat) → Nat → Option AdvSt}
    (hLoSc : drvFP + drvScratch ≤ lo)
    (hLoScCh : drvFP + drvScratch + encScratchRegs chS + rtMaxRegs ≤ lo)
    (hMaxSc : drvFP + drvScratch ≤ maxAddr)
    (hLoHp8 : lo ≤ st8.hp) (hSite0 : st0.advSite = curSite)
    (hQBitsLe : (BitCodec.encode q).length ≤ n_adv)
    (hStepQ : (handleCost q).steps ≤ stepB)
    (hBulkQ : (handleCost q).bulk ≤ bulkB)
    (hQQQ : (handleCost q).q ≤ qB)
    (hHeapQ : (handleCost q).heap ≤ heapB)
    (hAnsRef : ∀ a : G.Range q, ShortAnsAt G ansBG q a →
      let ansBits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
      (0 < ansBits.length → st0.reg 3 + wordsFor w ansBits.length ≤ addrBound) ∧
      QueryCostWithin ansBG (fun q' => (handleCost q').steps) (kq a) q' (stepB - (handleCost q).steps) ∧
      QueryCostWithin ansBG (fun q' => (handleCost q').bulk) (kq a) q' (bulkB - (handleCost q).bulk) ∧
      QueryCostWithin ansBG (fun q' => (handleCost q').q) (kq a) q' (qB - (handleCost q).q) ∧
      QueryCostWithin ansBG (fun q' => (handleCost q').heap) (kq a) q' (heapB - (handleCost q).heap) ∧
      ∃ aStNext,
        res (writeWords st0.bank0 (st0.reg 3) (packBits w ansBits)) ansBits.length = some aStNext ∧
        Bank0CoroRefines w ansBG burst q' aStNext (kq a))
    (hCCk0 : fetchInstr prog drvFn (decQEnd + 10) = some (.const drvRTmp2 0))
    (hCCk1 : fetchInstr prog drvFn (decQEnd + 11) = some (.store drvRTmp2 0 drvRSt))
    (hCCk2 : fetchInstr prog drvFn (decQEnd + 12) = some (.store drvRTmp2 1 drvRSite))
    (hCCk3 : fetchInstr prog drvFn (decQEnd + 13) = some (.store drvRTmp2 2 drvROutPtr))
    (hCCk4 : fetchInstr prog drvFn (decQEnd + 14) = some (.store drvRTmp2 3 drvRQ))
    (hCEncCh : CodeAt prog drvFn (decQEnd + 15)
      (compileStmt (decQEnd + 15) (drvEncodeStmt (wireRTIdsAt (Array.size p)) (wordsFor w chMaxBits) chS)))
    (hEncChLen : stmtCodeLen (drvEncodeStmt (wireRTIdsAt (Array.size p)) (wordsFor w chMaxBits) chS) = encChLen)
    (hCStopP : fetchInstr prog drvFn (decQEnd + 15 + encChLen) = some (.stop .pause drvRBuf drvRPos))
    (dPreH : DrvDet C.E st0 st8 (15 + drvDecodeSteps advQS n_adv) (wordsFor w n_adv)
      (wordsFor w n_adv + decHeapBound advQS n_adv))
    (hP9 : DrvCallPost w lo maxAddr drvFn (decQEnd + 3) p handle1Id (handleCost q) st8 st9 env9 c9)
    (hFn14 : st14.curFn = drvFn) (hPC14 : st14.pc = decQEnd + 10)
    (hFp14 : st14.fp = drvFP) (hCS14 : st14.callStack = [])
    (hB014 : st14.bank0 = st0.bank0) (hHp14 : st14.hp = st9.hp) (hUnit14 : UnitAt lo st14)
    (hReprSt14 : ReprFVal w st14.mem lo st14.hp (st14.reg drvRSt) stVal')
    (hReprCh14 : ReprFVal w st14.mem lo st14.hp (st14.reg drvRVal) chVal)
    (hReprQ14 : ReprFVal w st14.mem lo st14.hp (st14.reg drvRQ) (qVal q))
    (hSite14 : st14.reg drvRSite = curSite) (hOut14 : st14.reg drvROutPtr = st0.reg 3)
    (dMid : DrvDet C.E st9 st14 6 0 0)
    (hInvPQ' : stInvPausedQ s' q stVal')
    (hEncCh : WireCodec.encode chS chVal = some (BitCodec.encode ch))
    (hChLenLe : (BitCodec.encode ch).length ≤ chMaxBits)
    (hHpB : st0.hp + (q' + 1) * drvStage1IterBaseHeap w n_adv advAMaxBits advQS + heapB +
      drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost ≤ maxAddr)
    (hFuel : (q' + 1) * drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS +
      progStepMult p * stepB +
      drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost ≤ sf) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1)
      (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps)) st9 curSite (.awaitingAns res) ∧
    ((∀ sf' stP ptr len,
        some (.paused stP ptr len) ∈ support (vmRun (W := specAnsAt W ansBW) w prog sf' st9) →
        ∃ fuel0, some (.paused stP ptr len) ∈ support (vmRun (W := specAnsAt W ansBW) w prog fuel0 st8)) →
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1)
          (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps)) st9 (.awaitingAns res))
        (simulateQ (restrictAnsAt (spec := W) ansBW) (pure (ch, (s', .paused q kq))))
        (DrvStage1Post G w addrBound n_adv lo (q' + 1) stepB bulkB qB heapB ansBG handleCost
          burst stInvPausedQ stInvPausedH qVal st0
          ((q' + 1) * drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS +
            progStepMult p * stepB +
            drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost)
          ((q' + 1) * drvStage1IterBaseBulk w n_adv advAMaxBits + bulkB +
            drvStage1EarlyPauseBulk w chMaxBits earlyPauseCost)
          (qB + earlyPauseCost.q)
          ((q' + 1) * drvStage1IterBaseHeap w n_adv advAMaxBits advQS + heapB +
            drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost))) := by
  let iterSt := drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS
  let iterBk := drvStage1IterBaseBulk w n_adv advAMaxBits
  let iterHp := drvStage1IterBaseHeap w n_adv advAMaxBits advQS
  let finSt := drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost
  let finBk := drvStage1EarlyPauseBulk w chMaxBits earlyPauseCost
  let finHp := drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost
  change st0.hp + (q' + 1) * iterHp + heapB + finHp ≤ maxAddr at hHpB
  change (q' + 1) * iterSt + progStepMult p * stepB + finSt ≤ sf at hFuel
  have hIterStDef : iterSt = 36 + drvDecodeSteps advQS n_adv + (p[handle1Id]?.map FFunc.nLocals |>.getD 0) +
      drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits := rfl
  have hIterBkDef : iterBk = wordsFor w n_adv + wordsFor w advAMaxBits := rfl
  have hIterHpDef : iterHp = wordsFor w n_adv + decHeapBound advQS n_adv + wordsFor w advAMaxBits := rfl
  have hFinStDef : finSt = 20 + drvDecodeSteps .bool 1 + drvCallSteps p earlyPauseId earlyPauseCost +
      drvEncodeSteps (wordsFor w chMaxBits) chS chMaxBits := rfl
  have hFinBkDef : finBk = 1 + earlyPauseCost.bulk + wordsFor w chMaxBits := rfl
  have hFinHpDef : finHp = 1 + decHeapBound .bool 1 + earlyPauseCost.heap + wordsFor w chMaxBits := rfl
  have hCallStDef : drvCallSteps p handle1Id (handleCost q) =
      progStepMult p * (handleCost q).steps + (p[handle1Id]?.map FFunc.nLocals |>.getD 0) + 2 := rfl
  have hCallStLe : progStepMult p * (handleCost q).steps ≤ progStepMult p * stepB :=
    Nat.mul_le_mul_left _ hStepQ
  have hIterStPos : iterSt ≤ (q' + 1) * iterSt := Nat.le_mul_of_pos_left iterSt (Nat.succ_pos q')
  have hIterBkPos : iterBk ≤ (q' + 1) * iterBk := Nat.le_mul_of_pos_left iterBk (Nat.succ_pos q')
  have hIterHpPos : iterHp ≤ (q' + 1) * iterHp := Nat.le_mul_of_pos_left iterHp (Nat.succ_pos q')
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) C.E.hw
  have hLoHp14 : lo ≤ st14.hp := by rw [hHp14]; exact Nat.le_trans hLoHp8 hP9.hHpLe
  rcases drvSaveCkpt_exec C.E hLoSc (by decide) (by decide) (by decide)
      hCCk0 hCCk1 hCCk2 hCCk3 hCCk4 hFn14 hPC14 hFp14 hCS14 (by rw [hHp14]; exact hP9.hHpMax) hLoHp14 with
    ⟨st19, hFn19, hPC19, hFp19, hCS19, hB019, hHp19, hCk0, hCk1, hCk2, hCk3, hMem19, dCkpt⟩
  have hPres14_19 : ∀ a, lo ≤ a → a < st14.hp → st19.mem a = st14.mem a := fun a h1 _ =>
    hMem19 a (Nat.le_trans (Nat.le_add_right drvFP drvScratch) (Nat.le_trans hLoSc h1))
      (fp_reg_ne_of_lo hLoSc (by decide) h1)
  have hReprSt19 : ReprFVal w st19.mem lo st19.hp (st19.mem 0) stVal' := by
    rw [hCk0, hHp19]; exact hReprSt14.mono_hp le_rfl hPres14_19
  have hReprQ19 : ReprFVal w st19.mem lo st19.hp (st19.mem 3) (qVal q) := by
    rw [hCk3, hHp19]; simp only [show drvRQ ≠ drvRTmp2 by decide, ↓reduceIte]; exact hReprQ14.mono_hp le_rfl hPres14_19
  have hReprCh19 : ReprFVal w st19.mem lo st19.hp (st19.reg drvRVal) chVal := by
    have hV : st19.reg drvRVal = st14.reg drvRVal := by
      unfold VMState.reg; rw [hFp19, hFp14, hMem19 _ (Nat.le_add_right _ _) (by decide)]
    rw [hV, hHp19]; exact hReprCh14.mono_hp le_rfl hPres14_19
  have hUnit19 : UnitAt lo st19 := unitAt_of_agree hUnit14 (hPres14_19 lo le_rfl hUnit14.1) (by rw [hHp19])
  have hHpEncChB : st19.hp + wordsFor w chMaxBits ≤ maxAddr := by
    rw [hHp19, hHp14]
    exact nat_pq_hp_enc (nat_le_add_of_sub_le (nat_chain2 dPreH.hHpB hP9.hHpB)) hHeapQ hHpB
  rcases drvEncode_exec (maxBits := chMaxBits) C.E hCEncCh hFn19 hPC19 hFp19 hCS19
      C.hChS hLoScCh (by rw [hHp19]; exact hLoHp14) hHpEncChB C.hFitChW hReprCh19 hEncCh hChLenLe
      (Nat.le_trans hChLenLe (WireCodec.wordsFor_pos_mul hwPos))
      (CompileOps.fits_of_le (Nat.le_trans hChLenLe (Nat.le_add_right _ _)) C.hFitCh) with
    ⟨stE, hFnE, hPCE', hB0E, hHpE, hRBE, hRPE, _, hSliceE, _, hMemE, _, dEnc⟩
  have hFpE : stE.fp = drvFP := dEnc.hFp.trans hFp19
  have hCSE : stE.callStack = [] := dEnc.hCS.trans hCS19
  have hPCE : stE.pc = decQEnd + 15 + encChLen := by rw [hPCE', hEncChLen]
  have dPostP : DrvDet C.E st9 stE (11 + drvEncodeSteps (wordsFor w chMaxBits) chS chMaxBits) 0 (wordsFor w chMaxBits) :=
    ((dMid.trans dCkpt).trans dEnc).weaken le_rfl le_rfl (by rw [Nat.zero_add])
  have hBufEndE : stE.reg drvRBuf + wordsFor w (stE.reg drvRPos) ≤ maxAddr := by
    rw [hRBE, hRPE]
    exact Nat.le_trans (Nat.add_le_add_left (WireCodec.wordsFor_mono hChLenLe) _) hHpEncChB
  have hRemPostP : 11 + drvEncodeSteps (wordsFor w chMaxBits) chS chMaxBits + 1 ≤
      sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) :=
    nat_fuel_sub2 dPreH.hStB hP9.hStB (Nat.le_trans (nat_pq_steps hCallStLe) hFuel)
  have hRemStop : 1 ≤ sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (stE.steps - st9.steps) :=
    nat_fuel_sub1 dPostP.hStB hRemPostP
  constructor
  · exact (dPostP.coro (cur := .awaitingAns res) (yf := yf) (Post := fun _ _ => True) trivial (Nat.le_trans (Nat.le_succ _) hRemPostP)
      (drvStop_coro C.E hCStopP hFnE hPCE hFpE hCSE hMaxSc hBufEndE hRemStop (y := ()) trivial)).1
  · intro hLiftPaused
    have hStopMem := drvDet_stopPause_mem dPostP hCStopP hFnE hPCE
    rcases hLiftPaused _ _ _ _ hStopMem with ⟨fuel0, hMem8⟩
    have hSiteP : ({ stE with steps := stE.steps + 1, bulkWords := stE.bulkWords + wordsFor w (stE.reg drvRPos) }).advSite = curSite :=
      (drvDet_paused_advSite dPreH hMem8).trans hSite0
    have hUnpE : ValUnpacked w stE.mem (stE.reg drvRBuf) (stE.reg drvRPos) ch := by
      rw [hRBE, hRPE]
      exact ⟨rfl, WireCodec.unpackWords_eq_of_buf hwPos hSliceE⟩
    have hCk1E : stE.mem 1 = curSite := by
      rw [hMemE 1 (Or.inl (by decide)), hCk1]; simp only [show drvRSite ≠ drvRTmp2 by decide, ↓reduceIte]; exact hSite14
    have hCk2E : stE.mem 2 = st0.reg 3 := by
      rw [hMemE 2 (Or.inl (by decide)), hCk2]; simp only [show drvROutPtr ≠ drvRTmp2 by decide, ↓reduceIte]; exact hOut14
    have hB0End : stE.bank0 = st0.bank0 := hB0E.trans (hB019.trans hB014)
    have hLoHpE : lo ≤ stE.hp := by rw [hHpE]; exact Nat.le_trans (by rw [hHp19]; exact hLoHp14) (Nat.le_add_right _ _)
    have hUnitE : UnitAt lo stE :=
      unitAt_of_agree hUnit19 (hMemE lo (Or.inr ⟨le_rfl, hUnit19.1⟩)) (by rw [hHpE]; exact Nat.le_add_right _ _)
    have hReprStE : ReprFVal w stE.mem lo stE.hp (stE.mem 0) stVal' := by
      rw [hMemE 0 (Or.inl (by decide))]
      exact hReprSt19.mono_hp (by rw [hHpE]; exact Nat.le_add_right _ _) (fun a h1 h2 => hMemE a (Or.inr ⟨h1, h2⟩))
    have hReprQE : ReprFVal w stE.mem lo stE.hp (stE.mem 3) (qVal q) := by
      rw [hMemE 3 (Or.inl (by decide))]
      exact hReprQ19.mono_hp (by rw [hHpE]; exact Nat.le_add_right _ _) (fun a h1 h2 => hMemE a (Or.inr ⟨h1, h2⟩))
    have hChWLe : wordsFor w (stE.reg drvRPos) ≤ wordsFor w chMaxBits := by
      rw [hRPE]; exact WireCodec.wordsFor_mono hChLenLe
    rw [simulateQ_pure]
    exact (dPostP.coro (cur := .awaitingAns res) (yf := yf) (curSite := curSite) trivial (Nat.le_trans (Nat.le_succ _) hRemPostP)
      (drvStop_coro (curSite := curSite) C.E hCStopP hFnE hPCE hFpE hCSE hMaxSc hBufEndE hRemStop
        (y := (ch, (s', PausedAdv.paused q kq))) (by
          dsimp only
          refine ⟨_, stE.reg drvRBuf, stE.reg drvRPos, .awaitingAns res, rfl, hUnpE,
            ⟨hLoHpE, hUnitE, hQBitsLe, hSiteP.trans hCk1E.symm, ⟨stVal', hInvPQ', hReprStE⟩, hReprQE,
              q', stepB - (handleCost q).steps, bulkB - (handleCost q).bulk,
              qB - (handleCost q).q, heapB - (handleCost q).heap, res,
              Nat.le_succ q', Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, rfl,
              fun a hSa => by rw [hCk2E, hB0End]; exact hAnsRef a hSa⟩,
            Nat.le_trans dPreH.hStLe (Nat.le_trans hP9.hStLe (Nat.le_trans dPostP.hStLe (Nat.le_succ _))),
            Nat.le_trans (nat_chain3_add dPreH.hStB hP9.hStB dPostP.hStB) (nat_pq_steps hCallStLe),
            Nat.le_trans dPreH.hBkLe (Nat.le_trans hP9.hBkLe (Nat.le_trans dPostP.hBkLe (Nat.le_add_right _ _))),
            Nat.le_trans (nat_chain3_add dPreH.hBkB hP9.hBkB dPostP.hBkB) (nat_pq_bulk hChWLe hBulkQ),
            Nat.le_trans (dPreH.hQ ▸ hP9.hQLe) (dPostP.hQ ▸ le_rfl),
            by dsimp only; rw [dPostP.hQ, ← dPreH.hQ]; exact Nat.le_trans hP9.hQB (Nat.le_trans hQQQ (Nat.le_add_right _ _)),
            Nat.le_trans dPreH.hHpLe (Nat.le_trans hP9.hHpLe dPostP.hHpLe),
            Nat.le_trans (nat_chain3 dPreH.hHpB hP9.hHpB dPostP.hHpB) (nat_pq_totHp hHeapQ)⟩))).2

/-- Inductive core of `drv2Stage1Stmt` loop starting at `whilePC = loopPC + 1` with `reg drvRZero = 0`
    and `st0.advSite = curSite`, using split-aware `QueryCostWithin` budgets. -/
private theorem drvStage1Loop_core {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {Ch St AdvSt : Type} [BitCodec Ch]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat}
    {drvFn loopPC advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W}
    {advQS advAS chS : WireSchema}
    {stInv1 : St → FVal → Prop} {stInvPausedQ : St → G.Domain → FVal → Prop} {stInvPausedH : St → FVal → Prop}
    {qVal : G.Domain → FVal}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {handleCost : G.Domain → FCost} {earlyPauseCost : FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (C : DrvStage1Ctx G W w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords
      drvFn loopPC advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth
      layout prog ansBG ansBW p oracleSem advQS advAS chS stInv1 stInvPausedQ stInvPausedH qVal
      handle1 earlyPause handleCost earlyPauseCost)
    (hBSafe : Bank0BurstSafe G w addrBound n_adv ansBG burst) :
    ∀ (qBound : Nat) {stepB bulkB qB heapB yf sf curSite : Nat} {st0 : VMState} {cur : AdvCursor AdvSt}
      {s : St} {stVal : FVal} {y : CompYield G Bool},
      qBound ≤ yf →
      st0.curFn = drvFn → st0.pc = loopPC + 1 → st0.fp = drvFP → st0.callStack = [] →
      st0.advSite = curSite →
      lo ≤ st0.hp →
      st0.hp + qBound * drvStage1IterBaseHeap w n_adv advAMaxBits advQS + heapB +
        drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost ≤ maxAddr →
      UnitAt lo st0 → stInv1 s stVal →
      ReprFVal w st0.mem lo st0.hp (st0.reg drvRSt) stVal →
      st0.reg drvRZero = 0 →
      DrvLoopYieldInv w addrBound n_adv ansBG handleCost burst qBound stepB bulkB qB heapB st0 curSite cur y →
      qBound * drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS +
        progStepMult p * stepB +
        drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost ≤ sf →
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st0 curSite cur ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 cur)
        (simulateQ (restrictAnsAt (spec := W) ansBW) (drvStage1YieldSpec handle1 earlyPause s y))
        (DrvStage1Post G w addrBound n_adv lo qBound stepB bulkB qB heapB ansBG handleCost
          burst stInvPausedQ stInvPausedH qVal st0
          (qBound * drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS +
            progStepMult p * stepB +
            drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost)
          (qBound * drvStage1IterBaseBulk w n_adv advAMaxBits + bulkB +
            drvStage1EarlyPauseBulk w chMaxBits earlyPauseCost)
          (qB + earlyPauseCost.q)
          (qBound * drvStage1IterBaseHeap w n_adv advAMaxBits advQS + heapB +
            drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost)) := by
  intro qBound
  induction qBound with
  | zero =>
      intro stepB bulkB qB heapB yf sf curSite st0 cur s stVal y _ hFn0 hPC0 hFp0 hCS0 hSite0 hLoHp hHpB hUnit0 hStInv hReprSt hRegZ hYInv hFuel
      cases y with
      | query q kq => rcases hYInv with ⟨_, _, hEq, _⟩; cases hEq
      | halt aOut =>
          rcases hYInv with ⟨rfl, rfl, hReg0, hLen1, hFitA, hPtrB, hUnp, hFitB0⟩
          have hE := drvStage1EarlyPause_sound (burst := burst) (yf := yf) (sf := sf)
            (qMax := 0) (stepBMax := stepB) (bulkBMax := bulkB) (qBMax := qB) (heapBMax := heapB)
            C hFn0 hPC0 hFp0 hCS0 hSite0 hLoHp (nat_add_le_of_add3 hHpB) hUnit0 hStInv hReprSt
            hReg0 hRegZ hLen1 hFitA hPtrB hUnp hFitB0 (Nat.le_trans (Nat.le_add_left _ _) hFuel)
          exact ⟨hE.1, coupledR_weaken hE.2 fun _ _ hP =>
            hP.mono le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_add_left _ _) (Nat.le_add_left _ _)
              (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩
  | succ q' ih =>
      intro stepB bulkB qB heapB yf sf curSite st0 cur s stVal y hYf hFn0 hPC0 hFp0 hCS0 hSite0 hLoHp hHpB hUnit0 hStInv hReprSt hRegZ hYInv hFuel
      cases y with
      | halt aOut =>
          rcases hYInv with ⟨rfl, rfl, hReg0, hLen1, hFitA, hPtrB, hUnp, hFitB0⟩
          have hE := drvStage1EarlyPause_sound (burst := burst) (yf := yf) (sf := sf)
            (qMax := q' + 1) (stepBMax := stepB) (bulkBMax := bulkB) (qBMax := qB) (heapBMax := heapB)
            C hFn0 hPC0 hFp0 hCS0 hSite0 hLoHp (nat_add_le_of_add3 hHpB) hUnit0 hStInv hReprSt
            hReg0 hRegZ hLen1 hFitA hPtrB hUnp hFitB0 (Nat.le_trans (Nat.le_add_left _ _) hFuel)
          exact ⟨hE.1, coupledR_weaken hE.2 fun _ _ hP =>
            hP.mono le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_add_left _ _) (Nat.le_add_left _ _)
              (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩
      | query q kq =>
          rcases hYInv with ⟨q'', res, hQEq, rfl, hSiteNe, hReg0, hQLenLe, hFitQ, hQPtrB, hUnpQ,
            hStepQ, hBulkQ, hQQQ, hHeapQ, hAnsRef, hFitB0⟩
          injection hQEq with hQEq'; subst hQEq'
          let iterSt := drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS
          let iterBk := drvStage1IterBaseBulk w n_adv advAMaxBits
          let iterHp := drvStage1IterBaseHeap w n_adv advAMaxBits advQS
          let finSt := drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost
          let finBk := drvStage1EarlyPauseBulk w chMaxBits earlyPauseCost
          let finHp := drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost
          have hIterStDef : iterSt = 36 + drvDecodeSteps advQS n_adv + (p[handle1Id]?.map FFunc.nLocals |>.getD 0) +
              drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits := rfl
          have hIterBkDef : iterBk = wordsFor w n_adv + wordsFor w advAMaxBits := rfl
          have hIterHpDef : iterHp = wordsFor w n_adv + decHeapBound advQS n_adv + wordsFor w advAMaxBits := rfl
          have hCallStDef : drvCallSteps p handle1Id (handleCost q) =
              progStepMult p * (handleCost q).steps + (p[handle1Id]?.map FFunc.nLocals |>.getD 0) + 2 := rfl
          have hCallStLe : progStepMult p * (handleCost q).steps ≤ progStepMult p * stepB :=
            Nat.mul_le_mul_left _ hStepQ
          have hCallStSplit : progStepMult p * (handleCost q).steps +
              progStepMult p * (stepB - (handleCost q).steps) = progStepMult p * stepB := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hStepQ]
          change st0.hp + (q' + 1) * iterHp + heapB + finHp ≤ maxAddr at hHpB
          change (q' + 1) * iterSt + progStepMult p * stepB + finSt ≤ sf at hFuel
          have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) C.E.hw
          have hLoSc : drvFP + drvScratch ≤ lo := drvSc_base_le C.hLoSc
          have hLoScAdvQ : drvFP + drvScratch + decScratchRegs advQS + rtMaxRegs ≤ lo := drvSc_le_of_le C.hLoSc le_max5_1
          have hLoScEncQ : drvFP + drvScratch + encScratchRegs advQS + rtMaxRegs ≤ lo := drvSc_le_of_le C.hLoSc le_max5_2
          have hLoScEncA : drvFP + drvScratch + encScratchRegs advAS + rtMaxRegs ≤ lo := drvSc_le_of_le C.hLoSc le_max5_3
          have hLoScCh : drvFP + drvScratch + encScratchRegs chS + rtMaxRegs ≤ lo := drvSc_le_of_le C.hLoSc le_max5_5
          have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc (drv_lo_le_max3 hLoHp hHpB)
          have hQLenEq : st0.reg 2 = (BitCodec.encode q).length := hUnpQ.1
          have hQBitsLe : (BitCodec.encode q).length ≤ n_adv := hQLenEq ▸ hQLenLe
          rcases drv2Stage1Loop_carve C.hCode with
            ⟨exitPC, decQEnd, thenPC, encAEnd, hCBr', hCMovSite, hCMovOut, hCCopyQ, hCDecQ, hDecQDef,
             hCMovQ, hCMovA0, hCMovA1, hCCallH, hCLoadTag, hCLoadPay, hCLoadSt, hCLoadVal,
             hCZeroIte, hCIteBr, hCCk0, hCCk1, hCCk2, hCCk3, hCCk4, hCEncCh, hCStopP,
             hCEncA, hEncADef, hCCopyA, hCMov0, hCMov4, hCYield, hCZeroEnd, hCJmpEnd⟩
          have hStopLt : decQEnd + 4 < (prog[drvFn]'C.hDrvLt).size := fetchInstr_pc_lt C.hDrvLt hCLoadTag
          have dBr := drvStep_brEq C.E (st := st0) (by rw [hFn0, hPC0]; exact hCBr')
            (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide))
            (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS0]; simp)
          let st1 := { st0 with pc := if st0.reg 0 = st0.reg drvRZero then exitPC else st0.pc + 1, steps := st0.steps + 1 }
          have hNe0 : st0.reg 0 ≠ st0.reg drvRZero := by rw [hReg0, hRegZ]; exact hSiteNe
          have hPC1 : st1.pc = loopPC + 2 := by simp [st1, hNe0, hPC0, Nat.add_assoc]
          have hHpPreB : st1.hp + (wordsFor w n_adv + decHeapBound advQS n_adv) ≤ maxAddr :=
            nat_s1_pre_hp hHpB
          rcases drvQueryPre_exec (st0 := st1) C.E C.hDisj C.hAdvQS hLoScAdvQ
              hCMovSite hCMovOut hCCopyQ hCDecQ
              (hDecQDef ▸ hCMovQ) (hDecQDef ▸ hCMovA0) (hDecQDef ▸ hCMovA1)
              hFn0 hPC1 hFp0 hCS0 hLoHp hHpPreB hUnit0 hReprSt
              hQLenLe hFitQ hQPtrB hUnpQ hFitB0 (C.hQCodec q hQBitsLe).1 with
            ⟨st8, hFn8, hPC8', hFp8, hCS8, hB08, hLoHp8, hHp8Le, hUnit8, hReg8_Site, hReg8_Out,
             hReprQ8, hArg8_0, hArg8_1, _, dPreQ⟩
          have hPC8 : st8.pc = decQEnd + 3 := hPC8'.trans (congrArg (· + 3) hDecQDef.symm)
          have dPreH : DrvDet C.E st0 st8 (15 + drvDecodeSteps advQS n_adv) (wordsFor w n_adv)
              (wordsFor w n_adv + decHeapBound advQS n_adv) :=
            (dBr.trans dPreQ).weaken (Nat.le_of_eq (Nat.add_assoc 1 14 _).symm) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])
          have hArgs8 := reprArgs2 (w := w) (lo := lo) (hp := st8.hp) (mem := st8.mem) C.hHandle1Arity hArg8_0 hArg8_1
          apply dPreH.coro trivial (nat_s1_pre_st hFuel)
          change VMCoroSafe _ _ _ _ _ _ _ _ _ _ _ _ ∧
            CoupledR _ (simulateQ (restrictAnsAt (spec := W) ansBW)
              ((handle1 s q) >>= fun r => match r with
                | .inl (ans, s') => runStage1Loop handle1 earlyPause (kq ans) s'
                | .inr (ch, s') => pure (ch, (s', .paused q kq)))) _
          rw [simulateQ_bind]
          have hBranchBoth : ∀ (st9 : VMState) (env9 : FEnv) (c9 : FCost) (res1 : Sum (G.Range q × St) (Ch × St)),
              DrvCallPost w lo maxAddr drvFn (decQEnd + 3) p handle1Id (handleCost q) st8 st9 env9 c9 →
              (match res1 with
                | .inl (ans, s') => ∃ stVal' aVal aBits, env9 0 = .tagged 0 (.tuple [stVal', aVal]) ∧
                    stInv1 s' stVal' ∧ ShortAnsAt G ansBG q ans ∧ WireCodec.encode advAS aVal = some aBits ∧
                    BitCodec.encode q ++ aBits = BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q') ∧
                    (BitCodec.encode q).length + aBits.length ≤ advAMaxBits
                | .inr (ch, s') => ∃ tag stVal' chVal, tag ≠ 0 ∧ env9 0 = .tagged tag (.tuple [stVal', chVal]) ∧
                    stInvPausedQ s' q stVal' ∧ WireCodec.encode chS chVal = some (BitCodec.encode ch) ∧
                    (BitCodec.encode ch).length ≤ chMaxBits) →
              VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1)
                (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps)) st9 curSite (.awaitingAns res) ∧
              ((∀ sf' stP ptr len,
                  some (.paused stP ptr len) ∈ support (vmRun (W := specAnsAt W ansBW) w prog sf' st9) →
                  ∃ fuel0, some (.paused stP ptr len) ∈ support (vmRun (W := specAnsAt W ansBW) w prog fuel0 st8)) →
                CoupledR (W := specAnsAt W ansBW)
                  (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1)
                    (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps)) st9 (.awaitingAns res))
                  (simulateQ (restrictAnsAt (spec := W) ansBW) (match res1 with
                    | .inl (ans, s') => runStage1Loop handle1 earlyPause (kq ans) s'
                    | .inr (ch, s') => pure (ch, (s', .paused q kq))))
                  (DrvStage1Post G w addrBound n_adv lo (q' + 1) stepB bulkB qB heapB ansBG handleCost
                    burst stInvPausedQ stInvPausedH qVal st0
                    ((q' + 1) * iterSt + progStepMult p * stepB + finSt)
                    ((q' + 1) * iterBk + bulkB + finBk)
                    (qB + earlyPauseCost.q)
                    ((q' + 1) * iterHp + heapB + finHp))) := by
            intro st9 env9 c9 res1 hP9 hPost9
            cases res1 with
            | inl pInl =>
                rcases pInl with ⟨ans, s'⟩
                rcases hPost9 with ⟨stVal', aVal, aBits, hTagEq, hStInv', hShortAns, hEncA, hAnsEq, hAnsLenLe⟩
                rcases drvStage1_midUnpack (st0 := st0) C.E hLoSc hMaxSc hCLoadTag hCLoadPay hCLoadSt hCLoadVal hCZeroIte hCIteBr
                    hFp8 hB08 hReg8_Site hReg8_Out hReg0 hReprQ8 hP9 hTagEq with
                  ⟨st14, hFn14, hPC14, hFp14, hCS14, hB014, hHp14, hUnit14, hReprSt14, hReprA14, hReprQ14, hSite14, hOut14, dMid⟩
                simp only [↓reduceIte] at hPC14
                rcases hAnsRef ans hShortAns with ⟨hOutPtrB, hQStepK, hQBulkK, hQQK, hQHeapK, aStNext, hResNext, hRefNext⟩
                have hHpEncAB : st14.hp + wordsFor w advAMaxBits ≤ maxAddr := by
                  rw [hHp14]
                  exact nat_s1_encA_hp (nat_le_add_of_sub_le (nat_chain2 dPreH.hHpB hP9.hHpB)) hHeapQ hHpB
                rcases drvAnsPost_exec C.E C.hDisj C.hAdvQS C.hAdvAS hLoScEncQ hLoScEncA C.hFitAdvA C.hFitAdvAW
                    hCEncA (hEncADef ▸ hCCopyA) (hEncADef ▸ hCMov0) (hEncADef ▸ hCMov4)
                    hFn14 hPC14 hFp14 hCS14 (by rw [hHp14]; exact Nat.le_trans hLoHp8 hP9.hHpLe) hHpEncAB hUnit14
                    hReprSt14 hReprQ14 hReprA14 (C.hQCodec q hQBitsLe).2 hEncA hAnsEq hQBitsLe hAnsLenLe
                    (by rw [hOut14]; exact hOutPtrB) with
                  ⟨st15, hFn15, hPC15', hFp15, hCS15, hHp15, hReg15_0', hReg15_4, hB0_15', hUnit15, hReprSt15, dAns⟩
                have hPC15 : st15.pc = encAEnd + 10 := hPC15'.trans (congrArg (· + 10) hEncADef.symm)
                have hReg15_0 : st15.reg 0 = curSite := hReg15_0'.trans hSite14
                have hB0_15 : st15.bank0 = writeWords st0.bank0 (st0.reg 3)
                    (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))) := by
                  rw [hB0_15', hOut14, hB014]
                have dPostH : DrvDet C.E st9 st15
                    (16 + drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits)
                    (wordsFor w advAMaxBits) (wordsFor w advAMaxBits) :=
                  (dMid.trans dAns).weaken (Nat.le_of_eq (Nat.add_assoc 6 10 _).symm) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])
                have hBothInl : VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1)
                      (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps)) st9 curSite (.awaitingAns res) ∧
                    CoupledR (W := specAnsAt W ansBW)
                      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1)
                        (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps)) st9 (.awaitingAns res))
                      (simulateQ (restrictAnsAt (spec := W) ansBW) (runStage1Loop handle1 earlyPause (kq ans) s'))
                      (DrvStage1Post G w addrBound n_adv lo (q' + 1) stepB bulkB qB heapB ansBG handleCost
                        burst stInvPausedQ stInvPausedH qVal st0
                        ((q' + 1) * iterSt + progStepMult p * stepB + finSt)
                        ((q' + 1) * iterBk + bulkB + finBk)
                        (qB + earlyPauseCost.q)
                        ((q' + 1) * iterHp + heapB + finHp)) := by
                  apply dPostH.coro trivial
                    (nat_fuel_sub2 dPreH.hStB hP9.hStB (nat_s1_post_st hCallStLe hFuel))
                  rw [drvStage1Spec_unfold ansBW handle1 earlyPause (kq ans) s']
                  have hRemSf : 1 + (2 + (q' * iterSt + progStepMult p * (stepB - (handleCost q).steps) + finSt)) ≤
                      sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) :=
                    nat_fuel_sub3 dPreH.hStB hP9.hStB dPostH.hStB (nat_s1_rem_st hStepQ hFuel)
                  have hRemHp : st15.hp + q' * iterHp + (heapB - (handleCost q).heap) + finHp ≤ maxAddr :=
                    nat_s1_rem_hp (nat_le_add_of_sub_le (nat_chain3 dPreH.hHpB hP9.hHpB dPostH.hHpB)) hHeapQ hHpB
                  have hDrv4 : drvFP + 4 ≤ maxAddr := fp_reg_le hMaxSc (by decide)
                  have hClosePost : ∀ {curSite' : Nat} {cur' : AdvCursor AdvSt} {y' : CompYield G Bool}
                      {site' qPtr' qLen' outPtr' : Nat} {b0' : Nat → Nat},
                      site' = curSite' →
                      DrvLoopYieldInv w addrBound n_adv ansBG handleCost burst q'
                        (stepB - (handleCost q).steps) (bulkB - (handleCost q).bulk)
                        (qB - (handleCost q).q) (heapB - (handleCost q).heap)
                        (setYieldRegs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0') curSite' cur' y' →
                      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf
                        (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) - 1)
                        (setYieldRegs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0') curSite' cur' ∧
                      CoupledR (W := specAnsAt W ansBW)
                        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst yf
                          (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) - 1)
                          (setYieldRegs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0') cur')
                        (simulateQ (restrictAnsAt (spec := W) ansBW) (drvStage1YieldSpec handle1 earlyPause s' y'))
                        (DrvStage1Post G w addrBound n_adv lo (q' + 1) stepB bulkB qB heapB ansBG handleCost
                          burst stInvPausedQ stInvPausedH qVal st0
                          ((q' + 1) * iterSt + progStepMult p * stepB + finSt)
                          ((q' + 1) * iterBk + bulkB + finBk)
                          (qB + earlyPauseCost.q)
                          ((q' + 1) * iterHp + heapB + finHp)) := by
                    intro curSite' cur' y' site' qPtr' qLen' outPtr' b0' hSiteEq hInv'
                    let stN := setYieldRegs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0'
                    have hFnN : stN.curFn = drvFn := hFn15
                    have hFpN : stN.fp = drvFP := hFp15
                    have hCSN : stN.callStack = [] := hCS15
                    have hPCN : stN.pc = encAEnd + 11 := by change st15.pc + 1 = encAEnd + 11; rw [hPC15]
                    have dZ := drvStep_const C.E (st := stN) (by rw [hFnN, hPCN]; exact hCZeroEnd)
                      (CompileOps.fits_of_lt_pow32 C.E.hw (by decide)) (by rw [hFpN]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCSN]; simp)
                    let stN1 := { stN.setReg drvRZero 0 with pc := stN.pc + 1, steps := stN.steps + 1 }
                    have hPCN1 : stN1.pc = encAEnd + 12 := by change stN.pc + 1 = encAEnd + 12; rw [hPCN]
                    have dJ := drvStep_jmp C.E (st := stN1) (by rw [show stN1.curFn = drvFn from hFnN, hPCN1]; exact hCJmpEnd)
                      (by rw [show stN1.fp = drvFP from hFpN]; exact Nat.le_trans (Nat.le_add_right drvFP drvScratch) hMaxSc) (by rw [show stN1.callStack = [] from hCSN]; simp)
                    let stN2 := { stN1 with pc := loopPC + 1, steps := stN1.steps + 1 }
                    have dBack := dZ.trans dJ
                    obtain ⟨yf', rfl⟩ := nat_sub_eq_succ hYf
                    apply dBack.coro (by cases cur' <;> trivial) (Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_sub_of_add_le' hRemSf))
                    have hMemBack : ∀ a, a ≠ drvFP + drvRZero → stN2.mem a = stN.mem a := fun a ha => by
                      simp only [stN2, stN1, VMState.setReg, hFpN, Function.update_of_ne ha]
                    have hMem15_N2 : ∀ a, lo ≤ a → a < st15.hp → stN2.mem a = st15.mem a := fun a h1 _ => by
                      rw [hMemBack a (fp_reg_ne_of_lo hLoSc (by decide) h1)]
                      exact setYieldRegs_mem_outside (yieldState st15) _ _ _ _ _ _
                        (Or.inr (by rw [hFp15]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 5 ≤ drvScratch) drvFP) (Nat.le_trans hLoSc h1)))
                    have hRegN2_St : stN2.reg drvRSt = st15.reg drvRSt := by
                      unfold VMState.reg; rw [show stN2.fp = drvFP from hFpN, hFp15, hMemBack _ (by decide)]
                      exact setYieldRegs_mem_outside (yieldState st15) _ _ _ _ _ _
                        (Or.inr (by rw [show (yieldState st15).fp = drvFP from hFp15]; decide))
                    have hRegN2_0_4 : ∀ r < 5, stN2.reg r = stN.reg r := fun r hr => by
                      unfold VMState.reg; have h5Z : 5 ≤ drvRZero := by decide
                      rw [show stN2.fp = drvFP from hFpN, hFpN, hMemBack _ (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hr h5Z) (Nat.add_left_cancel h))]
                    have hInvN2 := drvLoopYieldInv_of_regs (st0 := stN) (st1 := stN2) rfl hRegN2_0_4 hInv'
                    have hSubN2 : stN2.steps - stN.steps = 2 := by
                      change (stN.steps + 1 + 1) - stN.steps = 2
                      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
                    have hRecFuel : q' * iterSt + progStepMult p * (stepB - (handleCost q).steps) + finSt ≤
                        sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) - 1 - (stN2.steps - stN.steps) := by
                      rw [hSubN2]; exact Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' hRemSf)
                    have hRec := ih
                      (stepB := stepB - (handleCost q).steps) (bulkB := bulkB - (handleCost q).bulk)
                      (qB := qB - (handleCost q).q) (heapB := heapB - (handleCost q).heap) (yf := yf')
                      (sf := sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) - 1 - (stN2.steps - stN.steps))
                      (st0 := stN2) (s := s') (stVal := stVal') (y := y')
                      (Nat.le_of_add_le_add_right hYf) hFnN rfl hFpN hCSN hSiteEq
                      (Nat.le_trans hLoHp (Nat.le_trans dPreH.hHpLe (Nat.le_trans hP9.hHpLe dPostH.hHpLe)))
                      hRemHp (unitAt_of_agree hUnit15 (hMem15_N2 lo le_rfl hUnit15.1) le_rfl) hStInv'
                      (by rw [hRegN2_St]; exact hReprSt15.mono_hp le_rfl hMem15_N2)
                      (by unfold VMState.reg; rw [show stN2.fp = drvFP from hFpN]; simp only [stN2, stN1, VMState.setReg, hFpN, Function.update_self])
                      hInvN2 hRecFuel
                    refine ⟨hRec.1, coupledR_weaken hRec.2 fun r? chSt hPostRec =>
                      DrvStage1Post.cons_split
                        (iterSt + progStepMult p * (handleCost q).steps)
                        (iterBk + (handleCost q).bulk)
                        (handleCost q).q
                        (iterHp + (handleCost q).heap)
                        (stN2 := stN2)
                        (Nat.le_succ q') (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
                        dPreH.hStLe dPreH.hStB hP9.hStLe hP9.hStB dPostH.hStLe dPostH.hStB
                        (by change st15.steps + 1 + 1 + 1 = st15.steps + 3; simp only [Nat.add_assoc])
                        (Nat.le_of_eq (nat_s1_iter_st _ _ _ _ _))
                        (nat_split_sum_mul hStepQ)
                        dPreH.hBkLe dPreH.hBkB hP9.hBkLe hP9.hBkB dPostH.hBkLe dPostH.hBkB rfl
                        (Nat.le_of_eq (Nat.add_right_comm _ _ _))
                        (nat_split_sum_lin hBulkQ)
                        dPreH.hQ hP9.hQLe hP9.hQB dPostH.hQ rfl
                        (Nat.le_of_eq (by rw [← Nat.add_assoc, Nat.add_sub_of_le hQQQ]))
                        dPreH.hHpLe dPreH.hHpB hP9.hHpLe hP9.hHpB dPostH.hHpLe dPostH.hHpB rfl
                        (Nat.le_of_eq (Nat.add_right_comm _ _ _))
                        (nat_split_sum_lin hHeapQ)
                        hPostRec⟩
                  apply drvYield_coro C.E C.hLawG hRefNext hBSafe hCYield hFn15 hPC15 hFp15 hCS15
                    hDrv4 hReg15_0 (by change res st15.bank0 (st15.reg 4) = some aStNext; rw [hB0_15, hReg15_4]; exact hResNext)
                    (Nat.le_trans (Nat.le_add_right 1 _) hRemSf)
                  · intro q1 hQ1Eq qNext kqNext site' qPtr' qLen' outPtr' b0' res' hMemQ
                      hSN hQL hFQ hQPB hUnp' hAns' hFB0'
                    have hQ1Sub : q' - 1 = q1 := by rw [hQ1Eq, Nat.add_sub_cancel]
                    have ⟨_, hStN, hQStN⟩ := queryCostWithin_splitBurst hQStepK (.query qNext kqNext) hMemQ
                    have ⟨_, hBkN, hQBkN⟩ := queryCostWithin_splitBurst hQBulkK (.query qNext kqNext) hMemQ
                    have ⟨_, hQN, hQQN⟩ := queryCostWithin_splitBurst hQQK (.query qNext kqNext) hMemQ
                    have ⟨_, hHpN, hQHpN⟩ := queryCostWithin_splitBurst hQHeapK (.query qNext kqNext) hMemQ
                    have hRegs := setYieldRegs_regs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0'
                    exact hClosePost (curSite' := site') (cur' := .awaitingAns res') (y' := .query qNext kqNext) rfl
                      ⟨q1, res', hQ1Eq, rfl, hSN, hRegs.1, hRegs.2.2.1.symm ▸ hQL, hRegs.2.2.1.symm ▸ hFQ,
                       by rw [hRegs.2.1, hRegs.2.2.1]; exact hQPB,
                       by rw [hRegs.2.1, hRegs.2.2.1]; exact hUnp',
                       hStN, hBkN, hQN, hHpN,
                       fun a hSa => by
                         rw [hRegs.2.2.2.1]
                         rcases hAns' a hSa with ⟨hOB, aSt'', hRes'', hRef''⟩
                         exact ⟨hOB,
                           hQ1Sub ▸ hQStN a hSa, hQ1Sub ▸ hQBkN a hSa, hQ1Sub ▸ hQQN a hSa,
                           hQ1Sub ▸ hQHpN a hSa, aSt'', hRes'', hRef''⟩,
                       hFB0'⟩
                  · intro aOut' aPtr' aLen' b0' hL1 hFA hPB hUnp' hFB0'
                    have hRegs := setYieldRegs_regs (yieldState st15) 0 aPtr' aLen' 0 0 b0'
                    exact hClosePost (curSite' := 0) (cur' := .halted) (y' := .halt aOut') rfl
                      ⟨rfl, rfl, hRegs.1, hRegs.2.2.1.symm ▸ hL1, hRegs.2.2.1.symm ▸ hFA,
                       by rw [hRegs.2.1, hRegs.2.2.1]; exact hPB,
                       by rw [hRegs.2.1, hRegs.2.2.1]; exact hUnp', hFB0'⟩
                exact ⟨hBothInl.1, fun _ => hBothInl.2⟩
            | inr pInr =>
                rcases pInr with ⟨ch, s'⟩
                rcases hPost9 with ⟨tag, stVal', chVal, hTagNe, hTagEq, hInvPQ', hEncCh, hChLenLe⟩
                rcases drvStage1_midUnpack (st0 := st0) C.E hLoSc hMaxSc hCLoadTag hCLoadPay hCLoadSt hCLoadVal hCZeroIte hCIteBr
                    hFp8 hB08 hReg8_Site hReg8_Out hReg0 hReprQ8 hP9 hTagEq with
                  ⟨st14, hFn14, hPC14, hFp14, hCS14, hB014, hHp14, hUnit14, hReprSt14, hReprCh14, hReprQ14, hSite14, hOut14, dMid⟩
                simp only [hTagNe, ↓reduceIte] at hPC14
                exact drvStage1_pauseOnQuery C hLoSc hLoScCh hMaxSc hLoHp8 hSite0 hQBitsLe
                  hStepQ hBulkQ hQQQ hHeapQ hAnsRef
                  hCCk0 hCCk1 hCCk2 hCCk3 hCCk4 hCEncCh rfl hCStopP dPreH hP9
                  hFn14 hPC14 hFp14 hCS14 hB014 hHp14 hUnit14 hReprSt14 hReprCh14 hReprQ14 hSite14 hOut14 dMid
                  hInvPQ' hEncCh hChLenLe hHpB hFuel
          have hHpCallB : st8.hp + (handleCost q).heap ≤ maxAddr :=
            nat_s1_call_hp (nat_le_add_of_sub_le dPreH.hHpB) hHeapQ hHpB
          apply drvCall_coro_liftPaused C.E C.hDrvGe C.hDrvLt hStopLt C.hOracle C.hHandle1Id hCCallH
            hFn8 hPC8 hFp8 hCS8 (by simp [C.hHandle1Arity]) C.hStackH hLoHp8 hHpCallB C.hCSH hUnit8 hArgs8
            (C.hHandle1Ok s stVal q hStInv hQBitsLe)
            (nat_fuel_sub1 dPreH.hStB (nat_s1_call_st hCallStLe hFuel))
          · intro st9 env9 c9 res1 hP9 hPost9; exact (hBranchBoth st9 env9 c9 res1 hP9 hPost9).1
          · intro st9 env9 c9 res1 hP9 hPost9 hLiftPaused; exact (hBranchBoth st9 env9 c9 res1 hP9 hPost9).2 hLiftPaused

/-- Entry point into Stage-1 loop: executes `.yieldAdv` at `yieldPC` (`yieldPC + 1 = loopPC`),
    followed by `.const drvRZero 0` and the full split-aware Stage-1 loop + early-pause tail. -/
private theorem drvStage1Loop_sound {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {Ch St AdvSt : Type} [BitCodec Ch]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat}
    {drvFn yieldPC advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W}
    {advQS advAS chS : WireSchema}
    {stInv1 : St → FVal → Prop} {stInvPausedQ : St → G.Domain → FVal → Prop} {stInvPausedH : St → FVal → Prop}
    {qVal : G.Domain → FVal}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {handleCost : G.Domain → FCost} {earlyPauseCost : FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (C : DrvStage1Ctx G W w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords
      drvFn (yieldPC + 1) advAMaxBits chMaxBits handle1Id earlyPauseId handle1Fuel earlyPauseFuel callDepth
      layout prog ansBG ansBW p oracleSem advQS advAS chS stInv1 stInvPausedQ stInvPausedH qVal
      handle1 earlyPause handleCost earlyPauseCost)
    (hBSafe : Bank0BurstSafe G w addrBound n_adv ansBG burst)
    {qMax stepB bulkB qB heapB yf sf curSite : Nat} {st0 : VMState} {cur : AdvCursor AdvSt}
    {aSt : AdvSt} {oa : OracleComp (unifSpec + G) Bool} {s : St} {stVal : FVal}
    (hRef : Bank0CoroRefines w ansBG burst qMax aSt oa)
    (hQStep : QueryCostWithin ansBG (fun q => (handleCost q).steps) oa qMax stepB)
    (hQBulk : QueryCostWithin ansBG (fun q => (handleCost q).bulk) oa qMax bulkB)
    (hQQ : QueryCostWithin ansBG (fun q => (handleCost q).q) oa qMax qB)
    (hQHeap : QueryCostWithin ansBG (fun q => (handleCost q).heap) oa qMax heapB)
    (hYf : qMax + 1 ≤ yf)
    (hFetchY : fetchInstr prog drvFn yieldPC = some .yieldAdv)
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = yieldPC) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hLoHp : lo ≤ st0.hp)
    (hHpB : st0.hp + qMax * drvStage1IterBaseHeap w n_adv advAMaxBits advQS + heapB +
      drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost ≤ maxAddr)
    (hUnit0 : UnitAt lo st0) (hStInv : stInv1 s stVal)
    (hReprSt : ReprFVal w st0.mem lo st0.hp (st0.reg drvRSt) stVal)
    (hSite0 : st0.reg 0 = curSite)
    (hCur0 : match cur with
      | .ready a0 => a0 = aSt
      | .awaitingAns res => res st0.bank0 (st0.reg 4) = some aSt
      | .halted => False)
    (hFuel : 2 + qMax * drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS +
      progStepMult p * stepB +
      drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost ≤ sf) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st0 curSite cur ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 cur)
      (simulateQ (restrictAnsAt (spec := W) ansBW) (runStage1Loop handle1 earlyPause oa s))
      (DrvStage1Post G w addrBound n_adv lo qMax stepB bulkB qB heapB ansBG handleCost
        burst stInvPausedQ stInvPausedH qVal st0
        (2 + qMax * drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS +
          progStepMult p * stepB +
          drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost)
        (qMax * drvStage1IterBaseBulk w n_adv advAMaxBits + bulkB +
          drvStage1EarlyPauseBulk w chMaxBits earlyPauseCost)
        (qB + earlyPauseCost.q)
        (qMax * drvStage1IterBaseHeap w n_adv advAMaxBits advQS + heapB +
          drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost)) := by
  have hLoSc0 : drvFP + drvScratch ≤ lo := drvSc_base_le C.hLoSc
  have hLoMax : lo ≤ maxAddr := drv_lo_le_max3 hLoHp hHpB
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc0 hLoMax
  have hFuel2 : 2 ≤ sf :=
    Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hFuel))
  have hCZero0 : fetchInstr prog drvFn (yieldPC + 1) = some (.const drvRZero 0) :=
    (Stmt.CodeAt_seq_left C.hCode).singleton
  rw [drvStage1Spec_unfold ansBW handle1 earlyPause oa s]
  have hClose : ∀ {curSite' : Nat} {cur' : AdvCursor AdvSt} {y' : CompYield G Bool}
      {site' qPtr' qLen' outPtr' : Nat} {b0' : Nat → Nat},
      site' = curSite' →
      DrvLoopYieldInv w addrBound n_adv ansBG handleCost burst qMax stepB bulkB qB heapB
        (setYieldRegs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0') curSite' cur' y' →
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf (sf - 1)
        (setYieldRegs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0') curSite' cur' ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst yf (sf - 1)
          (setYieldRegs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0') cur')
        (simulateQ (restrictAnsAt (spec := W) ansBW) (drvStage1YieldSpec handle1 earlyPause s y'))
        (DrvStage1Post G w addrBound n_adv lo qMax stepB bulkB qB heapB ansBG handleCost
          burst stInvPausedQ stInvPausedH qVal st0
          (2 + qMax * drvStage1IterBaseSteps w n_adv advAMaxBits p handle1Id advQS advAS +
            progStepMult p * stepB +
            drvStage1EarlyPauseSteps w chMaxBits p earlyPauseId chS earlyPauseCost)
          (qMax * drvStage1IterBaseBulk w n_adv advAMaxBits + bulkB +
            drvStage1EarlyPauseBulk w chMaxBits earlyPauseCost)
          (qB + earlyPauseCost.q)
          (qMax * drvStage1IterBaseHeap w n_adv advAMaxBits advQS + heapB +
            drvStage1EarlyPauseHeap w chMaxBits earlyPauseCost)) := by
    intro curSite' cur' y' site' qPtr' qLen' outPtr' b0' hSiteEq hInv'
    let stN := setYieldRegs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0'
    have hFnN : stN.curFn = drvFn := hFn0
    have hFpN : stN.fp = drvFP := hFp0
    have hCSN : stN.callStack = [] := hCS0
    have hPCN : stN.pc = yieldPC + 1 := by change st0.pc + 1 = yieldPC + 1; rw [hPC0]
    have dZ := drvStep_const C.E (st := stN) (by rw [hFnN, hPCN]; exact hCZero0)
      (CompileOps.fits_of_lt_pow32 C.E.hw (by decide)) (by rw [hFpN]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCSN]; simp)
    let stN1 := { stN.setReg drvRZero 0 with pc := stN.pc + 1, steps := stN.steps + 1 }
    obtain ⟨yf', rfl⟩ := nat_sub_eq_succ hYf
    apply dZ.coro (by cases cur' <;> trivial) (Nat.le_sub_of_add_le hFuel2)
    have hMemBack : ∀ a, a ≠ drvFP + drvRZero → stN1.mem a = stN.mem a := fun a ha => by
      simp only [stN1, VMState.setReg, hFpN, Function.update_of_ne ha]
    have hMem0_N1 : ∀ a, lo ≤ a → a < st0.hp → stN1.mem a = st0.mem a := fun a h1 _ => by
      rw [hMemBack a (fp_reg_ne_of_lo hLoSc0 (by decide) h1)]
      exact setYieldRegs_mem_outside (yieldState st0) _ _ _ _ _ _
        (Or.inr (by rw [show (yieldState st0).fp = drvFP from hFp0]; exact Nat.le_trans (fp_reg_le hLoSc0 (by decide)) h1))
    have hRegN1_St : stN1.reg drvRSt = st0.reg drvRSt := by
      change stN1.mem (stN1.fp + drvRSt) = st0.mem (st0.fp + drvRSt)
      rw [show stN1.fp = drvFP from hFpN, hFp0, hMemBack _ (by decide)]
      exact setYieldRegs_mem_outside (yieldState st0) _ _ _ _ _ _
        (Or.inr (by rw [show (yieldState st0).fp = drvFP from hFp0]; decide))
    have hRegN1_0_4 : ∀ r < 5, stN1.reg r = stN.reg r := fun r hr => by
      change stN1.mem (stN1.fp + r) = stN.mem (stN.fp + r)
      have h5Z : 5 ≤ drvRZero := by decide
      rw [show stN1.fp = drvFP from hFpN, hFpN, hMemBack _ (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hr h5Z) (Nat.add_left_cancel h))]
    have hInvN1 := drvLoopYieldInv_of_regs (st0 := stN) (st1 := stN1) rfl hRegN1_0_4 hInv'
    have hSubN1 : stN1.steps - stN.steps = 1 := by simp [stN1]
    have hRec := drvStage1Loop_core C hBSafe qMax (stepB := stepB) (bulkB := bulkB) (qB := qB) (heapB := heapB)
      (yf := yf') (sf := sf - 1 - (stN1.steps - stN.steps))
      (st0 := stN1) (s := s) (stVal := stVal) (y := y')
      (Nat.le_of_add_le_add_right hYf) hFnN (by change stN.pc + 1 = yieldPC + 1 + 1; rw [hPCN]) hFpN hCSN hSiteEq
      hLoHp hHpB (unitAt_of_agree hUnit0 (hMem0_N1 lo le_rfl hUnit0.1) le_rfl) hStInv
      (by rw [hRegN1_St]; exact hReprSt.mono_hp le_rfl hMem0_N1)
      (by change stN1.mem (stN1.fp + drvRZero) = 0; rw [show stN1.fp = drvFP from hFpN]; simp only [stN1, VMState.setReg, hFpN, Function.update_self])
      hInvN1 (by rw [hSubN1, Nat.sub_sub]; exact Nat.le_sub_of_add_le' (by change 2 + _ ≤ sf; simpa only [Nat.add_assoc] using hFuel))
    refine ⟨hRec.1, coupledR_weaken hRec.2 fun r? chSt hPostRec => ?_⟩
    rcases hPostRec with ⟨stP, ptr, len, curP, hEq, hUnp, hInvP, hS1, hSB, hB1, hBB, hQ1, hQB, hH1, hHB⟩
    have hSt0_N1 : stN1.steps = st0.steps + 2 := by
      simp only [stN1, stN, setYieldRegs, VMState.setReg]
    exact ⟨stP, ptr, len, curP, hEq, hUnp, hInvP,
      Nat.le_trans (hSt0_N1 ▸ Nat.le_add_right st0.steps 2) hS1,
      by have h2 := nat_chain2 (b := stN1.steps) (by rw [hSt0_N1, Nat.add_sub_cancel_left]) hSB
         simpa only [Nat.add_assoc] using h2,
      hB1, hBB, hQ1, hQB, hH1, hHB⟩
  apply drvYield_coro C.E C.hLawG hRef hBSafe hFetchY hFn0 hPC0 hFp0 hCS0
    (fp_reg_le hMaxSc (by decide)) hSite0 hCur0 (Nat.le_trans (by decide : 1 ≤ 2) hFuel2)
  · intro q1 hQ1Eq qNext kqNext site' qPtr' qLen' outPtr' b0' res' hMemQ
      hSN hQL hFQ hQPB hUnp' hAns' hFB0'
    have hQ1Sub : qMax - 1 = q1 := by rw [hQ1Eq, Nat.add_sub_cancel]
    have ⟨_, hStN, hQStN⟩ := queryCostWithin_splitBurst hQStep (.query qNext kqNext) hMemQ
    have ⟨_, hBkN, hQBkN⟩ := queryCostWithin_splitBurst hQBulk (.query qNext kqNext) hMemQ
    have ⟨_, hQN, hQQN⟩ := queryCostWithin_splitBurst hQQ (.query qNext kqNext) hMemQ
    have ⟨_, hHpN, hQHpN⟩ := queryCostWithin_splitBurst hQHeap (.query qNext kqNext) hMemQ
    have hRegs := setYieldRegs_regs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0'
    exact hClose (curSite' := site') (cur' := .awaitingAns res') (y' := .query qNext kqNext) rfl
      ⟨q1, res', hQ1Eq, rfl, hSN, hRegs.1, hRegs.2.2.1.symm ▸ hQL, hRegs.2.2.1.symm ▸ hFQ,
       by rw [hRegs.2.1, hRegs.2.2.1]; exact hQPB,
       by rw [hRegs.2.1, hRegs.2.2.1]; exact hUnp',
       hStN, hBkN, hQN, hHpN,
       fun a hSa => by
         rw [hRegs.2.2.2.1]
         rcases hAns' a hSa with ⟨hOB, aSt'', hRes'', hRef''⟩
         exact ⟨hOB,
           hQ1Sub ▸ hQStN a hSa, hQ1Sub ▸ hQBkN a hSa, hQ1Sub ▸ hQQN a hSa,
           hQ1Sub ▸ hQHpN a hSa, aSt'', hRes'', hRef''⟩,
       hFB0'⟩
  · intro aOut' aPtr' aLen' b0' hL1 hFA hPB hUnp' hFB0'
    have hRegs := setYieldRegs_regs (yieldState st0) 0 aPtr' aLen' 0 0 b0'
    exact hClose (curSite' := 0) (cur' := .halted) (y' := .halt aOut') rfl
      ⟨rfl, rfl, hRegs.1, hRegs.2.2.1.symm ▸ hL1, hRegs.2.2.1.symm ▸ hFA,
       by rw [hRegs.2.1, hRegs.2.2.1]; exact hPB,
       by rw [hRegs.2.1, hRegs.2.2.1]; exact hUnp', hFB0'⟩


/-! ## Section 4: Stage-2 Soundness & Headline `funVM_linked2_targetRAMWithin2` -/

private theorem nat_lo_le_maxAddr1 (lo w1 d1 iH qH hB eH : Nat) :
    lo ≤ lo + 1 + w1 + d1 + iH + qH + hB + eH :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))

private theorem nat_lo1_w1_le_maxAddr (lo w1 d1 iH qH hB eH h2 : Nat) :
    lo + 1 + w1 ≤ (lo + 1 + w1 + d1 + iH + qH + hB + eH) + h2 :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    (Nat.le_add_right _ _)

private theorem nat_sf2_pre (d2 rSt eA qSt pmS fSt : Nat) :
    7 + d2 ≤ 25 + d2 + rSt + eA + qSt + pmS + fSt :=
  Nat.le_trans (Nat.add_le_add_right (by decide : 7 ≤ 25) d2)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))

private theorem nat_sf2_res (d2 rSt eA qSt pmS fSt : Nat) :
    (7 + d2) + rSt ≤ 25 + d2 + rSt + eA + qSt + pmS + fSt :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 7 ≤ 25) d2) rSt)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem nat_sf2_post (d2 rSt eA qSt pmS fSt : Nat) :
    (7 + d2) + rSt + (16 + eA) ≤ 25 + d2 + rSt + eA + qSt + pmS + fSt := by
  have hEq : (7 + d2) + rSt + (16 + eA) = 23 + d2 + rSt + eA := by
    change _ = (7 + 16) + d2 + rSt + eA; ac_rfl
  rw [hEq]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 23 ≤ 25) d2) rSt) eA)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private theorem nat_s2_halted_steps (d2 rSt eA qSt pmS dB fSt eOut : Nat) :
    (7 + d2) + rSt + (5 + eOut + 1) ≤ 25 + d2 + rSt + eA + qSt + pmS + (14 + dB + fSt + eOut) := by
  have hEq : (7 + d2) + rSt + (5 + eOut + 1) = (13 + d2 + rSt) + eOut := by
    change _ = ((7 + 5 + 1) + d2 + rSt) + eOut; ac_rfl
  rw [hEq]
  have h1 : 13 + d2 + rSt ≤ 25 + d2 + rSt + eA + qSt + pmS :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 13 ≤ 25) d2) rSt)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  exact Nat.add_le_add h1 (Nat.le_add_left eOut _)

private theorem nat_s2_halted_bulk {rBk wA qBk bB fBk wO wO' : Nat} (hw : wO' ≤ wO) :
    0 + rBk + 0 + wO' ≤ rBk + wA + qBk + bB + (1 + fBk + wO) := by
  simp only [Nat.zero_add, Nat.add_zero]
  exact Nat.add_le_add
    (Nat.le_trans (Nat.le_add_right rBk wA) (Nat.le_trans (Nat.le_add_right _ qBk) (Nat.le_add_right _ bB)))
    (Nat.le_trans hw (Nat.le_add_left wO _))

private theorem nat_s2_hp_dec {hpP m1 wIn2' wIn2 d2H rH wA qH hB fH : Nat}
    (hP : hpP ≤ m1) (hw : wIn2' ≤ wIn2) :
    hpP + wIn2' + d2H ≤ m1 + (wIn2 + d2H + rH + wA + qH + hB + fH) := by
  have h1 : wIn2' + d2H ≤ wIn2 + d2H + rH + wA + qH + hB + fH :=
    Nat.le_trans (Nat.add_le_add_right hw d2H)
      (Nat.le_trans (Nat.le_add_right _ rH) (Nat.le_trans (Nat.le_add_right _ wA)
      (Nat.le_trans (Nat.le_add_right _ qH) (Nat.le_trans (Nat.le_add_right _ hB) (Nat.le_add_right _ fH)))))
  rw [Nat.add_assoc]; exact Nat.add_le_add hP h1

private theorem nat_s2_hp_res {hp1 hpP m1 wIn2' wIn2 d2H rH wA qH hB fH : Nat}
    (h1 : hp1 ≤ hpP + wIn2' + d2H) (hP : hpP ≤ m1) (hw : wIn2' ≤ wIn2) :
    hp1 + rH ≤ m1 + (wIn2 + d2H + rH + wA + qH + hB + fH) := by
  have h2 : wIn2' + d2H + rH ≤ wIn2 + d2H + rH + wA + qH + hB + fH :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hw d2H) rH)
      (Nat.le_trans (Nat.le_add_right _ wA) (Nat.le_trans (Nat.le_add_right _ qH)
      (Nat.le_trans (Nat.le_add_right _ hB) (Nat.le_add_right _ fH))))
  exact Nat.le_trans (Nat.add_le_add_right h1 rH)
    (by rw [Nat.add_assoc hpP wIn2' d2H, Nat.add_assoc hpP]; exact Nat.add_le_add hP h2)

private theorem nat_s2_hp_encOut {hp9 hpP m1 wIn2' wIn2 d2H rH wA qH hB dB fH wO : Nat}
    (h9 : hp9 ≤ hpP + wIn2' + (d2H + rH)) (hP : hpP ≤ m1) (hw : wIn2' ≤ wIn2) :
    hp9 + wO ≤ m1 + (wIn2 + d2H + rH + wA + qH + hB + (1 + dB + fH + wO)) := by
  have h1 : wIn2' + (d2H + rH) + wO ≤ wIn2 + d2H + rH + wA + qH + hB + (1 + dB + fH + wO) := by
    rw [← Nat.add_assoc wIn2' d2H rH]
    exact Nat.add_le_add
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hw d2H) rH)
        (Nat.le_trans (Nat.le_add_right _ wA) (Nat.le_trans (Nat.le_add_right _ qH) (Nat.le_add_right _ hB))))
      (Nat.le_add_left wO _)
  exact Nat.le_trans (Nat.add_le_add_right h9 wO)
    (by rw [Nat.add_assoc hpP wIn2', Nat.add_assoc hpP]; exact Nat.add_le_add hP h1)

private theorem nat_s2_hp_encA {hp9 hpP m1 wIn2' wIn2 d2H rH wA qH hB fH : Nat}
    (h9 : hp9 ≤ hpP + wIn2' + (d2H + rH)) (hP : hpP ≤ m1) (hw : wIn2' ≤ wIn2) :
    hp9 + wA ≤ m1 + (wIn2 + d2H + rH + wA + qH + hB + fH) := by
  have h1 : wIn2' + (d2H + rH) + wA ≤ wIn2 + d2H + rH + wA + qH + hB + fH := by
    rw [← Nat.add_assoc wIn2' d2H rH]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hw d2H) rH) wA)
      (Nat.le_trans (Nat.le_add_right _ qH) (Nat.le_trans (Nat.le_add_right _ hB) (Nat.le_add_right _ fH)))
  exact Nat.le_trans (Nat.add_le_add_right h9 wA)
    (by rw [Nat.add_assoc hpP wIn2', Nat.add_assoc hpP]; exact Nat.add_le_add hP h1)

private theorem nat_s2_hp_loop {hp9 hpP m1 wIn2' wIn2 d2H rH wA qH' qH hB' hB fH : Nat}
    (h9 : hp9 ≤ hpP + wIn2' + (d2H + rH)) (hP : hpP ≤ m1) (hw : wIn2' ≤ wIn2)
    (hq : qH' ≤ qH) (hh : hB' ≤ hB) :
    hp9 + wA + qH' + hB' + fH ≤ m1 + (wIn2 + d2H + rH + wA + qH + hB + fH) := by
  have h1 : hp9 + wA + qH' + hB' + fH ≤ hpP + wIn2' + (d2H + rH) + wA + qH' + hB' + fH :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h9 wA) qH') hB') fH
  have h2 : hpP + wIn2' + (d2H + rH) + wA + qH' + hB' + fH =
      hpP + (wIn2' + d2H + rH + wA + qH' + hB' + fH) := by ac_rfl
  refine Nat.le_trans h1 (h2 ▸ Nat.add_le_add hP ?_)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right hw d2H) rH) wA) hq) hh) fH

private theorem nat_s2_paused_steps {d2 rSt eA qSt' qSt pmS' pmS fSt : Nat}
    (hq : qSt' ≤ qSt) (hs : pmS' ≤ pmS) :
    (7 + d2) + rSt + (16 + eA) + (2 + qSt' + pmS' + fSt) ≤
      25 + d2 + rSt + eA + qSt + pmS + fSt := by
  have hEq : (7 + d2) + rSt + (16 + eA) + (2 + qSt' + pmS' + fSt) =
      25 + d2 + rSt + eA + qSt' + pmS' + fSt := by
    change _ = (7 + 16 + 2) + d2 + rSt + eA + qSt' + pmS' + fSt; ac_rfl
  rw [hEq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hq _) hs) fSt

private theorem nat_s2_paused_bulk {rBk wA qBk' qBk bB' bB fBk : Nat}
    (hq : qBk' ≤ qBk) (hb : bB' ≤ bB) :
    0 + rBk + wA + (qBk' + bB' + fBk) ≤ rBk + wA + qBk + bB + fBk := by
  rw [Nat.zero_add, ← Nat.add_assoc (rBk + wA), ← Nat.add_assoc (rBk + wA)]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hq _) hb) fBk

private theorem drv2Stage2_carve {prog : VMProg}
    {drv2Fn w advAMaxBits outMaxBits resumeId handle2Id finishId : Nat}
    {rt : WireRTIds} {in2S advQS advAS outS : WireSchema}
    (hCode : CodeAt prog drv2Fn 0 (compileStmt 0
      (drv2Stage2Stmt rt w in2S advQS advAS outS advAMaxBits outMaxBits resumeId handle2Id finishId))) :
    ∃ dec2End thenPC encAEnd,
      CodeAt prog drv2Fn 0 (compileStmt 0 (drvDecodeStmt rt in2S 1 2)) ∧
      dec2End = stmtCodeLen (drvDecodeStmt rt in2S 1 2) ∧
      fetchInstr prog drv2Fn dec2End = some (.const drvRTmp1 0) ∧
      fetchInstr prog drv2Fn (dec2End + 1) = some (.load drvRSt drvRTmp1 0) ∧
      fetchInstr prog drv2Fn (dec2End + 2) = some (.load drvRSite drvRTmp1 1) ∧
      fetchInstr prog drv2Fn (dec2End + 3) = some (.load drvROutPtr drvRTmp1 2) ∧
      fetchInstr prog drv2Fn (dec2End + 4) = some (.load drvRQ drvRTmp1 3) ∧
      fetchInstr prog drv2Fn (dec2End + 5) = some (.mov drvScratch drvRSt) ∧
      fetchInstr prog drv2Fn (dec2End + 6) = some (.mov (drvScratch + 1) drvRVal) ∧
      fetchInstr prog drv2Fn (dec2End + 7) = some (.call resumeId drvScratch) ∧
      fetchInstr prog drv2Fn (dec2End + 8) = some (.load drvRTag drvScratch 1) ∧
      fetchInstr prog drv2Fn (dec2End + 9) = some (.load drvRTmp1 drvScratch 2) ∧
      fetchInstr prog drv2Fn (dec2End + 10) = some (.const drvRZero 0) ∧
      fetchInstr prog drv2Fn (dec2End + 11) = some (.brEq drvRTag drvRZero thenPC) ∧
      fetchInstr prog drv2Fn (dec2End + 12) = some (.mov drvRVal drvRTmp1) ∧
      CodeAt prog drv2Fn (dec2End + 13) (compileStmt (dec2End + 13) (drvEncodeStmt rt (wordsFor w outMaxBits) outS)) ∧
      fetchInstr prog drv2Fn (dec2End + 13 + stmtCodeLen (drvEncodeStmt rt (wordsFor w outMaxBits) outS)) =
        some (.stop .halt drvRBuf drvRPos) ∧
      fetchInstr prog drv2Fn thenPC = some (.load drvRSt drvRTmp1 2) ∧
      fetchInstr prog drv2Fn (thenPC + 1) = some (.load drvRVal drvRTmp1 3) ∧
      CodeAt prog drv2Fn (thenPC + 2) (compileStmt (thenPC + 2) (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS)) ∧
      encAEnd = thenPC + 2 + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS) ∧
      CodeAt prog drv2Fn encAEnd (compileStmt encAEnd (drvCopyToBank0Stmt w)) ∧
      fetchInstr prog drv2Fn (encAEnd + 8) = some (.mov 0 drvRSite) ∧
      fetchInstr prog drv2Fn (encAEnd + 9) = some (.mov 4 drvRPos) ∧
      fetchInstr prog drv2Fn (encAEnd + 10) = some .yieldAdv ∧
      CodeAt prog drv2Fn (encAEnd + 10 + 1) (compileStmt (encAEnd + 10 + 1)
        (drvLoopAndFinishStmt rt w advQS advAS outS advAMaxBits outMaxBits handle2Id finishId)) := by
  have hCDec2 := Stmt.CodeAt_seq_left hCode
  let dec2End := stmtCodeLen (drvDecodeStmt rt in2S 1 2)
  have hS1 := codeAt_cast dec2End (Stmt.CodeAt_seq_right hCode) (Nat.zero_add _)
  have hCL0 := (Stmt.CodeAt_seq_left hS1).singleton
  have hS2 := codeAt_cast (dec2End + 1) (Stmt.CodeAt_seq_right hS1) (by rw [stmtCodeLen_const])
  have hCL1 := (Stmt.CodeAt_seq_left hS2).singleton
  have hS3 := codeAt_cast (dec2End + 2) (Stmt.CodeAt_seq_right hS2) (by rw [stmtCodeLen_load])
  have hCL2 := (Stmt.CodeAt_seq_left hS3).singleton
  have hS4 := codeAt_cast (dec2End + 3) (Stmt.CodeAt_seq_right hS3) (by rw [stmtCodeLen_load])
  have hCL3 := (Stmt.CodeAt_seq_left hS4).singleton
  have hS5 := codeAt_cast (dec2End + 4) (Stmt.CodeAt_seq_right hS4) (by rw [stmtCodeLen_load])
  have hCL4 := (Stmt.CodeAt_seq_left hS5).singleton
  have hS6 := codeAt_cast (dec2End + 5) (Stmt.CodeAt_seq_right hS5) (by rw [stmtCodeLen_load])
  have hCL5 := (Stmt.CodeAt_seq_left hS6).singleton
  have hS7 := codeAt_cast (dec2End + 6) (Stmt.CodeAt_seq_right hS6) (by rw [stmtCodeLen_mov])
  have hCL6 := (Stmt.CodeAt_seq_left hS7).singleton
  have hS8 := codeAt_cast (dec2End + 7) (Stmt.CodeAt_seq_right hS7) (by rw [stmtCodeLen_mov])
  have hCCallRes := (Stmt.CodeAt_seq_left hS8).singleton
  have hS9 := codeAt_cast (dec2End + 8) (Stmt.CodeAt_seq_right hS8) (by rw [stmtCodeLen_call])
  have hCLoadTag := (Stmt.CodeAt_seq_left hS9).singleton
  have hS10 := codeAt_cast (dec2End + 9) (Stmt.CodeAt_seq_right hS9) (by rw [stmtCodeLen_load])
  have hCLoadPay := (Stmt.CodeAt_seq_left hS10).singleton
  have hS11 := codeAt_cast (dec2End + 10) (Stmt.CodeAt_seq_right hS10) (by rw [stmtCodeLen_load])
  have hCZeroIte := (Stmt.CodeAt_seq_left hS11).singleton
  have hCIte := codeAt_cast (dec2End + 11) (Stmt.CodeAt_seq_right hS11) (by rw [stmtCodeLen_const])
  have hCIteBr0 := Stmt.CodeAt_iteEq_branch hCIte
  have hCElse := codeAt_cast (dec2End + 12) (Stmt.CodeAt_iteEq_else hCIte) rfl
  have hCThen0 := Stmt.CodeAt_iteEq_then hCIte
  have hElseLenEq : stmtCodeLen (
      .mov drvRVal drvRTmp1 ;;
      drvEncodeStmt rt (wordsFor w outMaxBits) outS ;;
      .stop .halt drvRBuf drvRPos) = 2 + stmtCodeLen (drvEncodeStmt rt (wordsFor w outMaxBits) outS) := by
    simp only [stmtCodeLen_seq, stmtCodeLen_mov, stmtCodeLen_stop]
    change 1 + (_ + 1) = (1 + 1) + _; ac_rfl
  let thenPC := dec2End + 11 + (2 + stmtCodeLen (drvEncodeStmt rt (wordsFor w outMaxBits) outS)) + 2
  have hCIteBr : fetchInstr prog drv2Fn (dec2End + 11) = some (.brEq drvRTag drvRZero thenPC) := by
    rw [hElseLenEq] at hCIteBr0; exact hCIteBr0
  have hCThen := codeAt_cast thenPC hCThen0 (by rw [hElseLenEq])
  have hCMovOutVal := (Stmt.CodeAt_seq_left hCElse).singleton
  have hE1 := codeAt_cast (dec2End + 13) (Stmt.CodeAt_seq_right hCElse) (by rw [stmtCodeLen_mov])
  have hCEncOut := Stmt.CodeAt_seq_left hE1
  have hCStopH := (Stmt.CodeAt_seq_right hE1).singleton
  have hCLoadSt := (Stmt.CodeAt_seq_left hCThen).singleton
  have hT1 := codeAt_cast (thenPC + 1) (Stmt.CodeAt_seq_right hCThen) (by rw [stmtCodeLen_load])
  have hCLoadVal := (Stmt.CodeAt_seq_left hT1).singleton
  have hT2 := codeAt_cast (thenPC + 2) (Stmt.CodeAt_seq_right hT1) (by rw [stmtCodeLen_load])
  have hCEncA := Stmt.CodeAt_seq_left hT2
  let encAEnd := thenPC + 2 + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS)
  have hT3 := Stmt.CodeAt_seq_right hT2
  have hCCopyA := Stmt.CodeAt_seq_left hT3
  have hT4 := codeAt_cast (encAEnd + 8) (Stmt.CodeAt_seq_right hT3) (by rw [stmtCodeLen_drvCopyToBank0])
  have hCMov0 := (Stmt.CodeAt_seq_left hT4).singleton
  have hT5 := codeAt_cast (encAEnd + 9) (Stmt.CodeAt_seq_right hT4) (by rw [stmtCodeLen_mov])
  have hCMov4 := (Stmt.CodeAt_seq_left hT5).singleton
  have hT6 := codeAt_cast (encAEnd + 10) (Stmt.CodeAt_seq_right hT5) (by rw [stmtCodeLen_mov])
  have hCYield := (Stmt.CodeAt_seq_left hT6).singleton
  have hCLoop := codeAt_cast (encAEnd + 10 + 1) (Stmt.CodeAt_seq_right hT6) (by rw [stmtCodeLen_yieldAdv])
  exact ⟨dec2End, thenPC, encAEnd, hCDec2, rfl, hCL0, hCL1, hCL2, hCL3, hCL4, hCL5, hCL6,
    hCCallRes, hCLoadTag, hCLoadPay, hCZeroIte, hCIteBr, hCMovOutVal, hCEncOut, hCStopH,
    hCLoadSt, hCLoadVal, hCEncA, rfl, hCCopyA, hCMov0, hCMov4, hCYield, hCLoop⟩

private theorem drv2Stage1_carve {prog : VMProg}
    {drv1Fn w advAMaxBits chMaxBits initId handle1Id earlyPauseId : Nat}
    {rt : WireRTIds} {in1S advQS advAS chS : WireSchema}
    (hCode : CodeAt prog drv1Fn 0 (compileStmt 0
      (drv2Stage1Stmt rt w in1S advQS advAS chS advAMaxBits chMaxBits initId handle1Id earlyPauseId))) :
    ∃ decIn1End,
      CodeAt prog drv1Fn 0 (compileStmt 0 (drvDecodeStmt rt in1S 1 2)) ∧
      decIn1End = stmtCodeLen (drvDecodeStmt rt in1S 1 2) ∧
      fetchInstr prog drv1Fn decIn1End = some (.mov drvScratch drvRVal) ∧
      fetchInstr prog drv1Fn (decIn1End + 1) = some (.call initId drvScratch) ∧
      fetchInstr prog drv1Fn (decIn1End + 2) = some (.mov drvRSt drvScratch) ∧
      fetchInstr prog drv1Fn (decIn1End + 3) = some (.const 0 0) ∧
      fetchInstr prog drv1Fn (decIn1End + 4) = some (.const 4 0) ∧
      fetchInstr prog drv1Fn (decIn1End + 5) = some .yieldAdv ∧
      CodeAt prog drv1Fn (decIn1End + 5 + 1) (compileStmt (decIn1End + 5 + 1)
        (.const drvRZero 0 ;;
         .whileNeq 0 drvRZero (drv2Stage1LoopBody rt w advQS advAS chS advAMaxBits chMaxBits handle1Id) ;;
         drvCopyFromBank0Stmt w 1 2 ;;
         drvDecodeStmt rt .bool drvRBuf 2 ;;
         .mov drvScratch drvRSt ;;
         .mov (drvScratch + 1) drvRVal ;;
         .call earlyPauseId drvScratch ;;
         .load drvRSt drvScratch 2 ;;
         .load drvRVal drvScratch 3 ;;
         .const drvRTmp2 0 ;;
         .store drvRTmp2 0 drvRSt ;;
         .store drvRTmp2 1 drvRTmp2 ;;
         .store drvRTmp2 2 drvRTmp2 ;;
         .store drvRTmp2 3 drvRTmp2 ;;
         drvEncodeStmt rt (wordsFor w chMaxBits) chS ;;
         .stop .pause drvRBuf drvRPos)) := by
  have hCDec := Stmt.CodeAt_seq_left hCode
  let decIn1End := stmtCodeLen (drvDecodeStmt rt in1S 1 2)
  have hR1 := codeAt_cast decIn1End (Stmt.CodeAt_seq_right hCode) (Nat.zero_add _)
  have hCMovArg := (Stmt.CodeAt_seq_left hR1).singleton
  have hR2 := codeAt_cast (decIn1End + 1) (Stmt.CodeAt_seq_right hR1) (by rw [stmtCodeLen_mov])
  have hCCallInit := (Stmt.CodeAt_seq_left hR2).singleton
  have hR3 := codeAt_cast (decIn1End + 2) (Stmt.CodeAt_seq_right hR2) (by rw [stmtCodeLen_call])
  have hCMovSt := (Stmt.CodeAt_seq_left hR3).singleton
  have hR4 := codeAt_cast (decIn1End + 3) (Stmt.CodeAt_seq_right hR3) (by rw [stmtCodeLen_mov])
  have hCC0 := (Stmt.CodeAt_seq_left hR4).singleton
  have hR5 := codeAt_cast (decIn1End + 4) (Stmt.CodeAt_seq_right hR4) (by rw [stmtCodeLen_const])
  have hCC4 := (Stmt.CodeAt_seq_left hR5).singleton
  have hR6 := codeAt_cast (decIn1End + 5) (Stmt.CodeAt_seq_right hR5) (by rw [stmtCodeLen_const])
  have hCYield := (Stmt.CodeAt_seq_left hR6).singleton
  have hCLoop1 := codeAt_cast (decIn1End + 5 + 1) (Stmt.CodeAt_seq_right hR6) (by rw [stmtCodeLen_yieldAdv])
  exact ⟨decIn1End, hCDec, rfl, hCMovArg, hCCallInit, hCMovSt, hCC0, hCC4, hCYield, hCLoop1⟩

private theorem nat_s1_hp_dec {lo w1' w1 d1 iH qH hB eH h2 : Nat} (hw : w1' ≤ w1) :
    lo + 1 + w1' + d1 ≤ (lo + 1 + w1 + d1 + iH + qH + hB + eH) + h2 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hw _) d1)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ iH) (Nat.le_trans (Nat.le_add_right _ qH)
      (Nat.le_trans (Nat.le_add_right _ hB) (Nat.le_add_right _ eH)))) (Nat.le_add_right _ h2))

private theorem nat_s1_hp_init {hp2 lo w1' w1 d1 iH qH hB eH h2 : Nat}
    (h2le : hp2 ≤ lo + 1 + w1' + d1) (hw : w1' ≤ w1) :
    hp2 + iH ≤ (lo + 1 + w1 + d1 + iH + qH + hB + eH) + h2 :=
  Nat.le_trans (Nat.add_le_add_right h2le iH)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hw _) d1) iH)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ qH)
        (Nat.le_trans (Nat.le_add_right _ hB) (Nat.le_add_right _ eH))) (Nat.le_add_right _ h2)))

private theorem nat_s1_hp_loop {hp3 hp2 lo w1' w1 d1 iH qH hB eH : Nat}
    (h3 : hp3 ≤ hp2 + iH) (h2le : hp2 ≤ lo + 1 + w1' + d1) (hw : w1' ≤ w1) :
    hp3 + qH + hB + eH ≤ lo + 1 + w1 + d1 + iH + qH + hB + eH :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.le_trans h3 (Nat.add_le_add_right (Nat.le_trans h2le (Nat.add_le_add_right (Nat.add_le_add_left hw _) d1)) iH)) qH) hB) eH

private theorem nat_sf1_pre (d1 iSt qSt pmS eSt : Nat) :
    1 + d1 ≤ 6 + d1 + iSt + qSt + pmS + eSt :=
  Nat.le_trans (Nat.add_le_add_right (by decide : 1 ≤ 6) d1)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem nat_sf1_init (d1 iSt qSt pmS eSt : Nat) :
    (1 + d1) + iSt ≤ 6 + d1 + iSt + qSt + pmS + eSt :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 1 ≤ 6) d1) iSt)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private theorem nat_sf1_post (d1 iSt qSt pmS eSt : Nat) :
    (1 + d1) + iSt + 3 ≤ 6 + d1 + iSt + qSt + pmS + eSt := by
  have hEq : (1 + d1) + iSt + 3 = 4 + d1 + iSt := by
    change _ = (1 + 3) + d1 + iSt; ac_rfl
  rw [hEq]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 4 ≤ 6) d1) iSt)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private theorem nat_sf1_all (d1 iSt qSt pmS eSt : Nat) :
    (1 + d1) + iSt + 3 + (2 + qSt + pmS + eSt) = 6 + d1 + iSt + qSt + pmS + eSt := by
  change _ = (1 + 3 + 2) + d1 + iSt + qSt + pmS + eSt; ac_rfl

/-- Stage-2 halted-adversary branch (`earlyFinish`) factored out of `drvStage2_sound`. -/
private theorem drvStage2_halted_sound {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St AdvSt : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB dec2End encOutLen thenPC : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In₁ → OracleComp (unifSpec + W) St}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
    {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}
    (D : FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB
      ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish)
    (E : DrvEnv W w vmBase D.lo D.maxAddr (D.callDepth + 2) D.maxAnsWords
      D.layout D.prog ansBW D.p (wireRTIdsAt (Array.size D.p)))
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (hDrv2Lt : Array.size D.p + 10 < D.prog.size)
    (hStopLt : dec2End + 8 < (D.prog[Array.size D.p + 10]'hDrv2Lt).size)
    (hCCallRes : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 7) = some (.call D.resumeId drvScratch))
    (hCLoadTag : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 8) = some (.load drvRTag drvScratch 1))
    (hCLoadPay : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 9) = some (.load drvRTmp1 drvScratch 2))
    (hCZeroIte : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 10) = some (.const drvRZero 0))
    (hCIteBr : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 11) = some (.brEq drvRTag drvRZero thenPC))
    (hCMovOutVal : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 12) = some (.mov drvRVal drvRTmp1))
    (hCEncOut : CodeAt D.prog (Array.size D.p + 10) (dec2End + 13)
      (compileStmt (dec2End + 13) (drvEncodeStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.outMaxBits) D.outS)))
    (hEncOutLen : stmtCodeLen (drvEncodeStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.outMaxBits) D.outS) = encOutLen)
    (hCStopH : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 13 + encOutLen) = some (.stop .halt drvRBuf drvRPos))
    {stP st2₀ st1 st8 : VMState} {sP : St} {stValP : FVal} {x₂ : In₂}
    (hHp1Max : stP.hp ≤ D.maxAddr1) (hX2Len : (BitCodec.encode x₂).length ≤ n_in₂)
    (hHp0 : st2₀.hp = stP.hp + wordsFor w (BitCodec.encode x₂).length)
    (hQ0 : st2₀.queries = 0)
    (hIn2WLe : wordsFor w (BitCodec.encode x₂).length ≤ wordsFor w n_in₂)
    (hFn8 : st8.curFn = Array.size D.p + 10) (hPC8 : st8.pc = dec2End + 7)
    (hFp8 : st8.fp = drvFP) (hCS8 : st8.callStack = [])
    (hArg8_0 : st8.mem (drvFP + drvScratch) = st1.mem 0)
    (hLoHp8 : D.lo ≤ st8.hp) (hUnit8 : UnitAt D.lo st8)
    (hReprIn2_8 : ReprFVal w st8.mem D.lo st8.hp (st8.mem (drvFP + drvScratch + 1)) (D.in2Val x₂))
    (hHpResB : st8.hp + D.resumeCost.heap ≤ D.maxAddr)
    (dPre2 : DrvDet E st2₀ st8 (7 + drvDecodeSteps D.in2S n_in₂) 0 (decHeapBound D.in2S n_in₂))
    (hMem8P : ∀ a, D.lo ≤ a → a < stP.hp → st8.mem a = stP.mem a)
    (hCkPres : ∀ a < drvFP, st1.mem a = stP.mem a)
    (hInvH : D.stInvPausedH sP stValP)
    (hReprStP : ReprFVal w stP.mem D.lo stP.hp (stP.mem 0) stValP) :
    VMCoroSafe (W := W) w vmBase D.layout D.prog ansBW D.maxAnsWords burst
      (Q_A + 1 + 1) D.stepFuel2 st2₀ 0 .halted ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w D.prog burst (Q_A + 1 + 1) D.stepFuel2 st2₀ .halted)
      (simulateQ (restrictAnsAt (spec := W) ansBW) (runTransducer2Stage2 resume handle2 finish earlyFinish (sP, .halted) x₂))
      (fun r₂? y => ∃ stH ptr₂ len₂ curH,
        r₂? = some (.halted stH ptr₂ len₂ curH) ∧
        ValUnpacked w stH.mem ptr₂ len₂ y ∧
        vmBudget D.maxAnsWords stH - vmBudget D.maxAnsWords st2₀ ≤ D.budgetB2 ∧
        stH.queries ≤ D.qB2) := by
  let p := D.p; let lo := D.lo; let maxAddr := D.maxAddr; let maxAnsWords := D.maxAnsWords
  let layout := D.layout; let prog := D.prog; let callDepth := D.callDepth
  let outS := D.outS; let outMaxBits := D.outMaxBits
  have E' : DrvEnv W w vmBase lo maxAddr (callDepth + 2) maxAnsWords
      layout prog ansBW p (wireRTIdsAt (Array.size p)) := E
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) E'.hw
  have hLoSc0 : drvFP + drvScratch ≤ lo := Nat.le_add_right _ _
  have hLoScOut : drvFP + drvScratch + encScratchRegs outS + rtMaxRegs ≤ lo :=
    drv2MinLo_ge_reg (Nat.add_le_add_right drv2CodecRegs_le_inner.2.2.2.2.2.2.2 _)
  have hStackH : drvFP + drvScratch + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo :=
    drv2MinLo_ge_stack p callDepth D.in1S D.chS D.in2S outS D.advQS D.advAS
  have hMaxSc : drvFP + drvScratch ≤ maxAddr :=
    Nat.le_trans hLoSc0 (Nat.le_trans (nat_lo_le_maxAddr1 _ _ _ _ _ _ _) (Nat.le_add_right _ _))
  have hArg8_0_repr : ReprFVal w st8.mem lo st8.hp (st8.mem (drvFP + drvScratch)) stValP := by
    rw [hArg8_0, hCkPres 0 (by decide)]
    exact hReprStP.mono_hp (Nat.le_trans (by rw [hHp0]; exact Nat.le_add_right _ _) dPre2.hHpLe) hMem8P
  have hArgs8 := reprArgs2 (w := w) (lo := lo) (hp := st8.hp) (mem := st8.mem) D.hResumeArity hArg8_0_repr hReprIn2_8
  have dPre2' : DrvDet E' st2₀ st8 (7 + drvDecodeSteps D.in2S n_in₂) 0 (decHeapBound D.in2S n_in₂) := dPre2
  apply dPre2'.coro trivial (nat_sf2_pre _ _ _ _ _ _)
  have hSpecEq : runTransducer2Stage2 resume handle2 finish earlyFinish (sP, .halted) x₂ =
      (earlyFinish sP x₂) >>= pure := by simp [runTransducer2Stage2]
  rw [hSpecEq, simulateQ_bind]
  apply drvCall_coro E' (Nat.le_succ _) hDrv2Lt hStopLt D.hOracle D.hResumeId hCCallRes
    hFn8 hPC8 hFp8 hCS8 (by simp [p, D.hResumeArity]) hStackH hLoHp8 hHpResB le_rfl hUnit8 hArgs8
    (D.hResumeHaltedOk sP stValP x₂ hInvH hX2Len)
    (nat_fuel_sub1 dPre2'.hStB (nat_sf2_res _ _ _ _ _ _))
  intro st9 env9 c9 y hP9 ⟨tag, outVal, hTagNe, hTagEq, hEncOut, hOutLenLe⟩
  rcases drvUnpackTagged_exec E' hLoSc0 hCLoadTag hCLoadPay
      hP9.hFn hP9.hPC hP9.hFp hP9.hCS hP9.hHpMax (hTagEq ▸ hP9.hRet) with
    ⟨st11, hFn11, hPC11, hFp11, hCS11, _, hHp11, hTag11, hReprOut11, _, dTag⟩
  have dZ := drvStep_const E' (st := st11) (by rw [hFn11, hPC11]; exact hCZeroIte)
    (CompileOps.fits_of_lt_pow32 E'.hw (by decide)) (by rw [hFp11]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS11]; simp)
  let st12 := { st11.setReg drvRZero 0 with pc := st11.pc + 1, steps := st11.steps + 1 }
  have hFp12 : st12.fp = drvFP := hFp11
  have hPC12 : st12.pc = dec2End + 11 := by change st11.pc + 1 = _; rw [hPC11]
  have dBr := drvStep_brEq E' (st := st12) (by rw [show st12.curFn = Array.size p + 10 from hFn11, hPC12]; exact hCIteBr)
    (by rw [hFp12]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp12]; exact fp_reg_le hMaxSc (by decide))
    (by rw [show st12.callStack = [] from hCS11]; simp)
  let st13 := { st12 with pc := if st12.reg drvRTag = st12.reg drvRZero then thenPC else st12.pc + 1, steps := st12.steps + 1 }
  have hTag12 : st12.reg drvRTag = tag := by
    change st12.mem (st12.fp + drvRTag) = tag; rw [hFp12]
    simp only [st12, VMState.setReg, hFp11, Function.update_of_ne (by decide : drvFP + drvRTag ≠ drvFP + drvRZero)]
    simpa [VMState.reg, hFp11] using hTag11
  have hZ12 : st12.reg drvRZero = 0 := by
    change st12.mem (st12.fp + drvRZero) = 0; rw [hFp12]; simp only [st12, VMState.setReg, hFp11, Function.update_self]
  have hPC13 : st13.pc = dec2End + 12 := by simp [st13, hTag12, hZ12, hTagNe, hPC12]
  have dMov := drvStep_mov E' (st := st13) (by rw [show st13.curFn = Array.size p + 10 from hFn11, hPC13]; exact hCMovOutVal)
    (by rw [show st13.fp = drvFP from hFp12]; exact fp_reg_le hMaxSc (by decide))
    (by rw [show st13.fp = drvFP from hFp12]; exact fp_reg_le hMaxSc (by decide))
    (by rw [show st13.callStack = [] from hCS11]; simp)
  let st14 := { st13.setReg drvRVal (st13.reg drvRTmp1) with pc := st13.pc + 1, steps := st13.steps + 1 }
  have hFp14 : st14.fp = drvFP := hFp12
  have hPC14 : st14.pc = dec2End + 13 := by change st13.pc + 1 = _; rw [hPC13]
  have hMem14_11 : ∀ a, lo ≤ a → st14.mem a = st11.mem a := fun a ha => by
    simp only [st14, st13, st12, VMState.setReg, hFp11,
      Function.update_of_ne (fp_reg_ne_of_lo (r := drvRVal) hLoSc0 (by decide) ha),
      Function.update_of_ne (fp_reg_ne_of_lo (r := drvRZero) hLoSc0 (by decide) ha)]
  have hReprOut14 : ReprFVal w st14.mem lo st14.hp (st14.reg drvRVal) outVal := by
    have hV : st14.reg drvRVal = st11.reg drvRTmp1 := by
      simp only [VMState.reg, st14, st13, st12, VMState.setReg, hFp11,
        Function.update_self, Function.update_of_ne (by decide : drvFP + drvRTmp1 ≠ drvFP + drvRZero)]
    rw [hV]; exact hReprOut11.mono_hp le_rfl (fun a h1 _ => hMem14_11 a h1)
  have hHpEncOutB : st14.hp + wordsFor w outMaxBits ≤ maxAddr := by
    change st11.hp + _ ≤ maxAddr; rw [hHp11]
    have hHp9B := nat_le_add_of_sub_le (nat_chain2 dPre2'.hHpB hP9.hHpB)
    rw [hHp0] at hHp9B
    exact nat_s2_hp_encOut hHp9B hHp1Max hIn2WLe
  rcases drvEncode_exec (maxBits := outMaxBits) E' hCEncOut
      (show st14.curFn = Array.size p + 10 from hFn11) hPC14 hFp14 (show st14.callStack = [] from hCS11)
      D.hOutS hLoScOut (by change lo ≤ st11.hp; rw [hHp11]; exact Nat.le_trans hLoHp8 hP9.hHpLe)
      hHpEncOutB D.hFitOutW hReprOut14 hEncOut hOutLenLe
      (Nat.le_trans hOutLenLe (WireCodec.wordsFor_pos_mul hwPos))
      (CompileOps.fits_of_le (Nat.le_trans hOutLenLe (Nat.le_add_right _ _)) D.hFitOut) with
    ⟨stE, hFnE, hPCE', _, hHpE, hRBE, hRPE, _, hSliceE, _, _, _, dEnc⟩
  have hFpE : stE.fp = drvFP := dEnc.hFp.trans hFp14
  have hCSE : stE.callStack = [] := dEnc.hCS.trans hCS11
  have hPCE : stE.pc = dec2End + 13 + encOutLen := by rw [hPCE', hEncOutLen]
  have dPostH : DrvDet E' st9 stE (5 + drvEncodeSteps (wordsFor w outMaxBits) outS outMaxBits) 0 (wordsFor w outMaxBits) :=
    ((((dTag.trans dZ).trans dBr).trans dMov).trans dEnc).weaken le_rfl le_rfl (by dsimp only [outMaxBits]; rw [Nat.zero_add])
  have hRemPost : 5 + drvEncodeSteps (wordsFor w outMaxBits) outS outMaxBits + 1 ≤
      D.stepFuel2 - (st8.steps - st2₀.steps) - (st9.steps - st8.steps) :=
    nat_fuel_sub2 dPre2'.hStB hP9.hStB (nat_s2_halted_steps _ _ _ _ _ _ _ _)
  apply dPostH.coro trivial (Nat.le_trans (Nat.le_succ _) hRemPost)
  have hBufEndE : stE.reg drvRBuf + wordsFor w (stE.reg drvRPos) ≤ maxAddr := by
    rw [hRBE, hRPE]; exact Nat.le_trans (Nat.add_le_add_left (WireCodec.wordsFor_mono hOutLenLe) _) hHpEncOutB
  simpa only [simulateQ_pure] using drvStop_coro E' hCStopH hFnE hPCE hFpE hCSE hMaxSc hBufEndE
    (nat_fuel_sub1 dPostH.hStB hRemPost) (y := y) (by
      dsimp only
      have hUnpE : ValUnpacked w stE.mem (stE.reg drvRBuf) (stE.reg drvRPos) y := by
        rw [hRBE, hRPE]
        exact ⟨rfl, WireCodec.unpackWords_eq_of_buf hwPos hSliceE⟩
      have hOWLe : wordsFor w (stE.reg drvRPos) ≤ wordsFor w outMaxBits := by
        rw [hRPE]; exact WireCodec.wordsFor_mono hOutLenLe
      have hStD : stE.steps + 1 - st2₀.steps ≤ D.stepFuel2 :=
        Nat.le_trans (nat_chain3_add dPre2'.hStB hP9.hStB dPostH.hStB) (nat_s2_halted_steps _ _ _ _ _ _ _ _)
      have hBkD : stE.bulkWords + wordsFor w (stE.reg drvRPos) - st2₀.bulkWords ≤ D.bulkBound2 :=
        Nat.le_trans (nat_chain3_add dPre2'.hBkB hP9.hBkB dPostH.hBkB) (nat_s2_halted_bulk hOWLe)
      have hQD : stE.queries - st2₀.queries ≤ D.qB2 := by
        have h := hP9.hQB
        rw [dPre2'.hQ, ← dPostH.hQ] at h
        exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hBudD : vmBudget maxAnsWords { stE with steps := stE.steps + 1, bulkWords := stE.bulkWords + wordsFor w (stE.reg drvRPos) } -
          vmBudget maxAnsWords st2₀ ≤ D.budgetB2 :=
        vmBudget_sub_le
          (Nat.le_trans dPre2'.hStLe (Nat.le_trans hP9.hStLe (Nat.le_trans dPostH.hStLe (Nat.le_succ _)))) hStD
          (Nat.le_trans dPre2'.hBkLe (Nat.le_trans hP9.hBkLe (Nat.le_trans dPostH.hBkLe (Nat.le_add_right _ _)))) hBkD
          (Nat.le_trans (dPre2'.hQ ▸ hP9.hQLe) (dPostH.hQ ▸ le_rfl)) hQD
      exact ⟨_, stE.reg drvRBuf, stE.reg drvRPos, .halted, rfl, hUnpE, hBudD, by dsimp only; rwa [hQ0, Nat.sub_zero] at hQD⟩)

/-- Deterministic post-`resume` unpack + `drvAnsPost_exec` block (`st9 → st19`) factored out of `drvStage2_paused_sound`. -/
private theorem drvStage2_paused_postResume {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB dec2End encALen thenPC : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In₁ → OracleComp (unifSpec + W) St}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
    {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}
    (D : FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB
      ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish)
    (E : DrvEnv W w vmBase D.lo D.maxAddr (D.callDepth + 2) D.maxAnsWords
      D.layout D.prog ansBW D.p (wireRTIdsAt (Array.size D.p)))
    (hDisj : addrBound ≤ vmBase)
    (hCLoadTag : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 8) = some (.load drvRTag drvScratch 1))
    (hCLoadPay : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 9) = some (.load drvRTmp1 drvScratch 2))
    (hCZeroIte : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 10) = some (.const drvRZero 0))
    (hCIteBr : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 11) = some (.brEq drvRTag drvRZero thenPC))
    (hCLoadSt : fetchInstr D.prog (Array.size D.p + 10) thenPC = some (.load drvRSt drvRTmp1 2))
    (hCLoadVal : fetchInstr D.prog (Array.size D.p + 10) (thenPC + 1) = some (.load drvRVal drvRTmp1 3))
    (hCEncA : CodeAt D.prog (Array.size D.p + 10) (thenPC + 2)
      (compileStmt (thenPC + 2) (drvEncodeAnsStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.advAMaxBits) D.advQS D.advAS)))
    (hEncALen : stmtCodeLen (drvEncodeAnsStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.advAMaxBits) D.advQS D.advAS) = encALen)
    (hCCopyA : CodeAt D.prog (Array.size D.p + 10) (thenPC + 2 + encALen)
      (compileStmt (thenPC + 2 + encALen) (drvCopyToBank0Stmt w)))
    (hCMov0 : fetchInstr D.prog (Array.size D.p + 10) (thenPC + 2 + encALen + 8) = some (.mov 0 drvRSite))
    (hCMov4 : fetchInstr D.prog (Array.size D.p + 10) (thenPC + 2 + encALen + 9) = some (.mov 4 drvRPos))
    {stP st2₀ st1 st8 st9 : VMState} {env9 : FEnv} {c9 : FCost}
    {q : G.Domain} {ans : G.Range q} {stVal2 aVal : FVal} {aBits : List Bool} {x₂ : In₂}
    (hHp1Max : stP.hp ≤ D.maxAddr1)
    (hHp0 : st2₀.hp = stP.hp + wordsFor w (BitCodec.encode x₂).length)
    (hB0_0 : st2₀.bank0 = stP.bank0) (hB01 : st1.bank0 = st2₀.bank0) (hB08 : st8.bank0 = st1.bank0)
    (hIn2WLe : wordsFor w (BitCodec.encode x₂).length ≤ wordsFor w n_in₂)
    (hFp8 : st8.fp = drvFP) (hLoHp8 : D.lo ≤ st8.hp)
    (dPre2 : DrvDet E st2₀ st8 (7 + drvDecodeSteps D.in2S n_in₂) 0 (decHeapBound D.in2S n_in₂))
    (hQBitsLe : (BitCodec.encode q).length ≤ n_adv)
    (hReprQ8 : ReprFVal w st8.mem D.lo st8.hp (st8.reg drvRQ) (D.qVal q))
    (hR8Site' : st8.reg drvRSite = stP.advSite) (hR8Out' : st8.reg drvROutPtr = stP.mem 2)
    (hP9 : DrvCallPost w D.lo D.maxAddr (Array.size D.p + 10) (dec2End + 7) D.p D.resumeId D.resumeCost st8 st9 env9 c9)
    (hTagEq : env9 0 = .tagged 0 (.tuple [stVal2, aVal]))
    (hEncA : WireCodec.encode D.advAS aVal = some aBits)
    (hAnsEq : BitCodec.encode q ++ aBits = BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))
    (hAnsLenLe : (BitCodec.encode q).length + aBits.length ≤ D.advAMaxBits)
    (hOutPtrB : 0 < (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length →
      stP.mem 2 + wordsFor w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length ≤ addrBound) :
    ∃ st19 : VMState,
      st19.curFn = Array.size D.p + 10 ∧
      st19.pc = thenPC + 2 + encALen + 10 ∧
      st19.fp = drvFP ∧ st19.callStack = [] ∧
      st19.hp = st9.hp + wordsFor w D.advAMaxBits ∧
      st19.reg 0 = stP.advSite ∧
      st19.reg 4 = (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length ∧
      st19.bank0 = writeWords stP.bank0 (stP.mem 2)
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))) ∧
      UnitAt D.lo st19 ∧
      ReprFVal w st19.mem D.lo st19.hp (st19.reg drvRSt) stVal2 ∧
      DrvDet E st9 st19
        (16 + drvEncodeAnsSteps (wordsFor w D.advAMaxBits) D.advQS D.advAS n_adv D.advAMaxBits)
        (wordsFor w D.advAMaxBits) (wordsFor w D.advAMaxBits) := by
  let encAEnd := thenPC + 2 + encALen
  have hLoSc0 : drvFP + drvScratch ≤ D.lo := Nat.le_add_right _ _
  have hLoScEncQ : drvFP + drvScratch + encScratchRegs D.advQS + rtMaxRegs ≤ D.lo :=
    drv2MinLo_ge_reg (Nat.add_le_add_right drv2CodecRegs_le_inner.2.2.2.2.1 _)
  have hLoScEncA : drvFP + drvScratch + encScratchRegs D.advAS + rtMaxRegs ≤ D.lo :=
    drv2MinLo_ge_reg (Nat.add_le_add_right drv2CodecRegs_le_inner.2.2.2.2.2.1 _)
  have hMaxSc : drvFP + drvScratch ≤ D.maxAddr :=
    Nat.le_trans hLoSc0 (Nat.le_trans (nat_lo_le_maxAddr1 _ _ _ _ _ _ _) (Nat.le_add_right _ _))
  rcases drvUnpackTagged_exec E hLoSc0 hCLoadTag hCLoadPay
      hP9.hFn hP9.hPC hP9.hFp hP9.hCS hP9.hHpMax (hTagEq ▸ hP9.hRet) with
    ⟨st11, hFn11, hPC11, hFp11, hCS11, hB011, hHp11, hTag11, hReprTup11, hMem11, dTag⟩
  have dZ := drvStep_const E (st := st11) (by rw [hFn11, hPC11]; exact hCZeroIte)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp11]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS11]; simp)
  let st12 := { st11.setReg drvRZero 0 with pc := st11.pc + 1, steps := st11.steps + 1 }
  have hFp12 : st12.fp = drvFP := hFp11
  have hPC12 : st12.pc = dec2End + 11 := by change st11.pc + 1 = _; rw [hPC11]
  have dBr := drvStep_brEq E (st := st12) (by rw [show st12.curFn = Array.size D.p + 10 from hFn11, hPC12]; exact hCIteBr)
    (by rw [hFp12]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp12]; exact fp_reg_le hMaxSc (by decide))
    (by rw [show st12.callStack = [] from hCS11]; simp)
  let st13 := { st12 with pc := if st12.reg drvRTag = st12.reg drvRZero then thenPC else st12.pc + 1, steps := st12.steps + 1 }
  have hTag12 : st12.reg drvRTag = 0 := by
    change st12.mem (st12.fp + drvRTag) = 0; rw [hFp12]
    simp only [st12, VMState.setReg, hFp11, Function.update_of_ne (by decide : drvFP + drvRTag ≠ drvFP + drvRZero)]
    simpa [VMState.reg, hFp11] using hTag11
  have hZ12 : st12.reg drvRZero = 0 := by
    change st12.mem (st12.fp + drvRZero) = 0; rw [hFp12]; simp only [st12, VMState.setReg, hFp11, Function.update_self]
  have hPC13 : st13.pc = thenPC := by simp [st13, hTag12, hZ12]
  have hMem13_11 : ∀ a ≠ drvFP + drvRZero, st13.mem a = st11.mem a := fun a ha => by
    simp only [st13, st12, VMState.setReg, hFp11, Function.update_of_ne ha]
  have hReprTup13 : ReprFVal w st13.mem D.lo st13.hp (st13.reg drvRTmp1) (.tuple [stVal2, aVal]) := by
    have hV : st13.reg drvRTmp1 = st11.reg drvRTmp1 := by
      unfold VMState.reg; rw [show st13.fp = drvFP from hFp12, hFp11, hMem13_11 _ (by decide)]
    rw [hV]; exact hReprTup11.mono_hp le_rfl (fun a h1 _ => hMem13_11 a (fp_reg_ne_of_lo hLoSc0 (by decide) h1))
  rcases drvUnpackTuple_exec E hLoSc0 (by decide) (by decide) hCLoadSt hCLoadVal
      (show st13.curFn = Array.size D.p + 10 from hFn11) hPC13 (show st13.fp = drvFP from hFp12)
      (show st13.callStack = [] from hCS11) (by change st11.hp ≤ D.maxAddr; rw [hHp11]; exact hP9.hHpMax) hReprTup13 with
    ⟨st15, hFn15, hPC15, hFp15, hCS15, hB015, hHp15, hReprSt15, hReprA15, hMem15, dTup⟩
  have hMem15_9 : ∀ a, a ≠ drvFP + drvRSt → a ≠ drvFP + drvRVal → a ≠ drvFP + drvRZero →
      a ≠ drvFP + drvRTag → a ≠ drvFP + drvRTmp1 → st15.mem a = st9.mem a := fun a h1 h2 h3 h4 h5 => by
    rw [hMem15 a h1 h2, hMem13_11 a h3, hMem11 a h4 h5]
  have hMem15_Heap : ∀ a, D.lo ≤ a → a < st9.hp → st15.mem a = st9.mem a := fun a h1 _ =>
    hMem15_9 a (fp_reg_ne_of_lo hLoSc0 (by decide) h1) (fp_reg_ne_of_lo hLoSc0 (by decide) h1)
      (fp_reg_ne_of_lo hLoSc0 (by decide) h1) (fp_reg_ne_of_lo hLoSc0 (by decide) h1) (fp_reg_ne_of_lo hLoSc0 (by decide) h1)
  have hHp15Eq : st15.hp = st9.hp := hHp15.trans hHp11
  have hReprQ15 : ReprFVal w st15.mem D.lo st15.hp (st15.reg drvRQ) (D.qVal q) := by
    have hV : st15.reg drvRQ = st8.reg drvRQ := by
      unfold VMState.reg; rw [hFp15, hFp8, hMem15_9 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hP9.hPres.1 _ (by decide)
    rw [hV, hHp15Eq]; exact hReprQ8.mono_hp hP9.hHpLe (fun a h1 h2 => (hMem15_Heap a h1 (Nat.lt_of_lt_of_le h2 hP9.hHpLe)).trans (hP9.hPres.2 a h1 h2))
  have hSite15 : st15.reg drvRSite = stP.advSite := by
    unfold VMState.reg; rw [hFp15, hMem15_9 _ (by decide) (by decide) (by decide) (by decide) (by decide), hP9.hPres.1 _ (by decide)]
    simpa [VMState.reg, hFp8] using hR8Site'
  have hOut15 : st15.reg drvROutPtr = stP.mem 2 := by
    unfold VMState.reg; rw [hFp15, hMem15_9 _ (by decide) (by decide) (by decide) (by decide) (by decide), hP9.hPres.1 _ (by decide)]
    simpa [VMState.reg, hFp8] using hR8Out'
  have hUnit15 : UnitAt D.lo st15 := unitAt_of_agree hP9.hUnit (hMem15_Heap D.lo le_rfl hP9.hUnit.1) (by rw [hHp15Eq])
  have hHpEncAB : st15.hp + wordsFor w D.advAMaxBits ≤ D.maxAddr := by
    rw [hHp15Eq]
    have hHp9B := nat_le_add_of_sub_le (nat_chain2 dPre2.hHpB hP9.hHpB)
    rw [hHp0] at hHp9B
    exact nat_s2_hp_encA hHp9B hHp1Max hIn2WLe
  rcases drvAnsPost_exec E hDisj D.hAdvQS D.hAdvAS hLoScEncQ hLoScEncA D.hFitAdvA D.hFitAdvAW
      hCEncA (by rw [show thenPC + 2 + stmtCodeLen (drvEncodeAnsStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.advAMaxBits) D.advQS D.advAS) = encAEnd by rw [hEncALen]]; exact hCCopyA)
      (by rw [show thenPC + 2 + stmtCodeLen (drvEncodeAnsStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.advAMaxBits) D.advQS D.advAS) + 8 = encAEnd + 8 by rw [hEncALen]]; exact hCMov0)
      (by rw [show thenPC + 2 + stmtCodeLen (drvEncodeAnsStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.advAMaxBits) D.advQS D.advAS) + 9 = encAEnd + 9 by rw [hEncALen]]; exact hCMov4)
      hFn15 hPC15 hFp15 hCS15 (by rw [hHp15Eq]; exact Nat.le_trans hLoHp8 hP9.hHpLe) hHpEncAB hUnit15
      hReprSt15 hReprQ15 hReprA15 (D.hQCodec q hQBitsLe).2 hEncA hAnsEq hQBitsLe hAnsLenLe
      (by rw [hOut15]; exact hOutPtrB) with
    ⟨st19, hFn19, hPC19', hFp19, hCS19, hHp19, hR19_0', hR19_4, hB0_19', hUnit19, hReprSt19, dAns⟩
  exact ⟨st19, hFn19, by rw [hPC19', hEncALen], hFp19, hCS19, by rw [hHp19, hHp15Eq],
    hR19_0'.trans hSite15, hR19_4,
    by rw [hB0_19', hOut15, hB015, show st13.bank0 = st11.bank0 from rfl, hB011, hP9.hB0, hB08, hB01, hB0_0],
    hUnit19, hReprSt19,
    ((((dTag.trans dZ).trans dBr).trans dTup).trans dAns).weaken (Nat.le_of_eq (Nat.add_assoc 6 10 _).symm) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])⟩

/-- Stage-2 paused-adversary branch (`resume` + split-aware `handle2`/`finish` loop)
    factored out of `drvStage2_sound`. -/
private theorem drvStage2_paused_sound {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St AdvSt : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB dec2End encALen thenPC : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In₁ → OracleComp (unifSpec + W) St}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
    {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}
    (hLawG : LawfulBitCodec G.Domain)
    (D : FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB
      ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish)
    (E : DrvEnv W w vmBase D.lo D.maxAddr (D.callDepth + 2) D.maxAnsWords
      D.layout D.prog ansBW D.p (wireRTIdsAt (Array.size D.p)))
    (hDisj : addrBound ≤ vmBase)
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (hBSafe : Bank0BurstSafe G w addrBound n_adv ansBG burst)
    (hDrv2Lt : Array.size D.p + 10 < D.prog.size)
    (hStopLt : dec2End + 8 < (D.prog[Array.size D.p + 10]'hDrv2Lt).size)
    (hCCallRes : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 7) = some (.call D.resumeId drvScratch))
    (hCLoadTag : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 8) = some (.load drvRTag drvScratch 1))
    (hCLoadPay : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 9) = some (.load drvRTmp1 drvScratch 2))
    (hCZeroIte : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 10) = some (.const drvRZero 0))
    (hCIteBr : fetchInstr D.prog (Array.size D.p + 10) (dec2End + 11) = some (.brEq drvRTag drvRZero thenPC))
    (hCLoadSt : fetchInstr D.prog (Array.size D.p + 10) thenPC = some (.load drvRSt drvRTmp1 2))
    (hCLoadVal : fetchInstr D.prog (Array.size D.p + 10) (thenPC + 1) = some (.load drvRVal drvRTmp1 3))
    (hCEncA : CodeAt D.prog (Array.size D.p + 10) (thenPC + 2)
      (compileStmt (thenPC + 2) (drvEncodeAnsStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.advAMaxBits) D.advQS D.advAS)))
    (hEncALen : stmtCodeLen (drvEncodeAnsStmt (wireRTIdsAt (Array.size D.p)) (wordsFor w D.advAMaxBits) D.advQS D.advAS) = encALen)
    (hCCopyA : CodeAt D.prog (Array.size D.p + 10) (thenPC + 2 + encALen)
      (compileStmt (thenPC + 2 + encALen) (drvCopyToBank0Stmt w)))
    (hCMov0 : fetchInstr D.prog (Array.size D.p + 10) (thenPC + 2 + encALen + 8) = some (.mov 0 drvRSite))
    (hCMov4 : fetchInstr D.prog (Array.size D.p + 10) (thenPC + 2 + encALen + 9) = some (.mov 4 drvRPos))
    (hCYield : fetchInstr D.prog (Array.size D.p + 10) (thenPC + 2 + encALen + 10) = some .yieldAdv)
    (hCLoop : CodeAt D.prog (Array.size D.p + 10) (thenPC + 2 + encALen + 10 + 1)
      (compileStmt (thenPC + 2 + encALen + 10 + 1)
        (drvLoopAndFinishStmt (wireRTIdsAt (Array.size D.p)) w D.advQS D.advAS D.outS D.advAMaxBits D.outMaxBits D.handle2Id D.finishId)))
    {stP st2₀ st1 st8 : VMState} {sP : St} {q : G.Domain} {kq : G.Range q → OracleComp (unifSpec + G) Bool}
    {stValP : FVal} {x₂ : In₂} {qRem stepRem bulkRem qBRem heapRem : Nat}
    {res : (Nat → Nat) → Nat → Option AdvSt}
    (hHp1Max : stP.hp ≤ D.maxAddr1) (hX2Len : (BitCodec.encode x₂).length ≤ n_in₂)
    (hHp0 : st2₀.hp = stP.hp + wordsFor w (BitCodec.encode x₂).length)
    (hQ0 : st2₀.queries = 0)
    (hB0_0 : st2₀.bank0 = stP.bank0) (hB01 : st1.bank0 = st2₀.bank0) (hB08 : st8.bank0 = st1.bank0)
    (hIn2WLe : wordsFor w (BitCodec.encode x₂).length ≤ wordsFor w n_in₂)
    (hFn8 : st8.curFn = Array.size D.p + 10) (hPC8 : st8.pc = dec2End + 7)
    (hFp8 : st8.fp = drvFP) (hCS8 : st8.callStack = [])
    (hR8Site : st8.reg drvRSite = st1.mem 1) (hR8Out : st8.reg drvROutPtr = st1.mem 2)
    (hR8Q : st8.reg drvRQ = st1.mem 3) (hArg8_0 : st8.mem (drvFP + drvScratch) = st1.mem 0)
    (hLoHp8 : D.lo ≤ st8.hp) (hUnit8 : UnitAt D.lo st8)
    (hReprIn2_8 : ReprFVal w st8.mem D.lo st8.hp (st8.mem (drvFP + drvScratch + 1)) (D.in2Val x₂))
    (hHpResB : st8.hp + D.resumeCost.heap ≤ D.maxAddr)
    (dPre2 : DrvDet E st2₀ st8 (7 + drvDecodeSteps D.in2S n_in₂) 0 (decHeapBound D.in2S n_in₂))
    (hMem8P : ∀ a, D.lo ≤ a → a < stP.hp → st8.mem a = stP.mem a)
    (hCkPres : ∀ a < drvFP, st1.mem a = stP.mem a)
    (hQBitsLe : (BitCodec.encode q).length ≤ n_adv) (hSiteEq1 : stP.advSite = stP.mem 1)
    (hInvPQ : D.stInvPausedQ sP q stValP)
    (hReprStP : ReprFVal w stP.mem D.lo stP.hp (stP.mem 0) stValP)
    (hReprQP : ReprFVal w stP.mem D.lo stP.hp (stP.mem 3) (D.qVal q))
    (hQRemLe : qRem ≤ Q_A) (hStepRemLe : stepRem ≤ stepB)
    (hBulkRemLe : bulkRem ≤ bulkB) (hQBRemLe : qBRem ≤ qB) (hHeapRemLe : heapRem ≤ heapB)
    (hAnsRef : ∀ a : G.Range q, ShortAnsAt G ansBG q a →
      let ansBits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
      (0 < ansBits.length → stP.mem 2 + wordsFor w ansBits.length ≤ addrBound) ∧
      QueryCostWithin ansBG (fun q' => (D.handleCost q').steps) (kq a) qRem stepRem ∧
      QueryCostWithin ansBG (fun q' => (D.handleCost q').bulk) (kq a) qRem bulkRem ∧
      QueryCostWithin ansBG (fun q' => (D.handleCost q').q) (kq a) qRem qBRem ∧
      QueryCostWithin ansBG (fun q' => (D.handleCost q').heap) (kq a) qRem heapRem ∧
      ∃ aStNext,
        res (writeWords stP.bank0 (stP.mem 2) (packBits w ansBits)) ansBits.length = some aStNext ∧
        Bank0CoroRefines w ansBG burst qRem aStNext (kq a)) :
    VMCoroSafe (W := W) w vmBase D.layout D.prog ansBW D.maxAnsWords burst
      (Q_A + 1 + 1) D.stepFuel2 st2₀ stP.advSite (.awaitingAns res) ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w D.prog burst (Q_A + 1 + 1) D.stepFuel2 st2₀ (.awaitingAns res))
      (simulateQ (restrictAnsAt (spec := W) ansBW) (runTransducer2Stage2 resume handle2 finish earlyFinish (sP, .paused q kq) x₂))
      (fun r₂? y => ∃ stH ptr₂ len₂ curH,
        r₂? = some (.halted stH ptr₂ len₂ curH) ∧
        ValUnpacked w stH.mem ptr₂ len₂ y ∧
        vmBudget D.maxAnsWords stH - vmBudget D.maxAnsWords st2₀ ≤ D.budgetB2 ∧
        stH.queries ≤ D.qB2) := by
  let p := D.p; let lo := D.lo; let maxAddr := D.maxAddr; let maxAnsWords := D.maxAnsWords
  let layout := D.layout; let prog := D.prog; let callDepth := D.callDepth
  have E' : DrvEnv W w vmBase lo maxAddr (callDepth + 2) maxAnsWords
      layout prog ansBW p (wireRTIdsAt (Array.size p)) := E
  have dPre2' : DrvDet E' st2₀ st8 (7 + drvDecodeSteps D.in2S n_in₂) 0 (decHeapBound D.in2S n_in₂) := dPre2
  let encAEnd := thenPC + 2 + encALen
  have hStackH : drvFP + drvScratch + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo :=
    drv2MinLo_ge_stack p callDepth D.in1S D.chS D.in2S D.outS D.advQS D.advAS
  have hArg8_0_repr : ReprFVal w st8.mem lo st8.hp (st8.mem (drvFP + drvScratch)) stValP := by
    rw [hArg8_0, hCkPres 0 (by decide)]
    exact hReprStP.mono_hp (Nat.le_trans (by rw [hHp0]; exact Nat.le_add_right _ _) dPre2'.hHpLe) hMem8P
  have hArgs8 := reprArgs2 (w := w) (lo := lo) (hp := st8.hp) (mem := st8.mem) D.hResumeArity hArg8_0_repr hReprIn2_8
  have hReprQ8 : ReprFVal w st8.mem lo st8.hp (st8.reg drvRQ) (D.qVal q) := by
    rw [hR8Q, hCkPres 3 (by decide)]
    exact hReprQP.mono_hp (Nat.le_trans (by rw [hHp0]; exact Nat.le_add_right _ _) dPre2'.hHpLe) hMem8P
  have hR8Site' : st8.reg drvRSite = stP.advSite := by rw [hR8Site, hCkPres 1 (by decide), hSiteEq1]
  have hR8Out' : st8.reg drvROutPtr = stP.mem 2 := by rw [hR8Out, hCkPres 2 (by decide)]
  apply dPre2'.coro trivial (nat_sf2_pre _ _ _ _ _ _)
  change VMCoroSafe _ _ _ _ _ _ _ _ _ _ _ _ ∧
    CoupledR _ (simulateQ (restrictAnsAt (spec := W) ansBW)
      ((resume q sP x₂) >>= fun p =>
        do let (aOut, s₂) ← (simulateQ (transducer1Impl handle2) (kq p.1)).run p.2; finish s₂ aOut)) _
  rw [simulateQ_bind]
  apply drvCall_coro E' (Nat.le_succ _) hDrv2Lt hStopLt D.hOracle D.hResumeId hCCallRes
    hFn8 hPC8 hFp8 hCS8 (by simp [p, D.hResumeArity]) hStackH hLoHp8 hHpResB le_rfl hUnit8 hArgs8
    (D.hResumePausedOk sP stValP q x₂ hInvPQ hQBitsLe hX2Len)
    (nat_fuel_sub1 dPre2'.hStB (nat_sf2_res _ _ _ _ _ _))
  intro st9 env9 c9 rRes hP9 ⟨stVal2, aVal, aBits, hTagEq, hInv2, hShortAns, hEncA, hAnsEq, hAnsLenLe⟩
  rcases hAnsRef rRes.1 hShortAns with ⟨hOutPtrB, hQStepK, hQBulkK, hQQK, hQHeapK, aStNext, hResNext, hRefNext⟩
  rcases drvStage2_paused_postResume D E hDisj hCLoadTag hCLoadPay hCZeroIte hCIteBr hCLoadSt hCLoadVal
      hCEncA hEncALen hCCopyA hCMov0 hCMov4 hHp1Max hHp0 hB0_0 hB01 hB08 hIn2WLe hFp8 hLoHp8 dPre2
      hQBitsLe hReprQ8 hR8Site' hR8Out' hP9 hTagEq hEncA hAnsEq hAnsLenLe hOutPtrB with
    ⟨st19, hFn19, hPC19, hFp19, hCS19, hHp19, hR19_0, hR19_4, hB0_19, hUnit19, hReprSt19, dPost2⟩
  have dPost2' : DrvDet E' st9 st19 (16 + drvEncodeAnsSteps (wordsFor w D.advAMaxBits) D.advQS D.advAS n_adv D.advAMaxBits)
      (wordsFor w D.advAMaxBits) (wordsFor w D.advAMaxBits) := dPost2
  apply dPost2'.coro trivial
    (nat_fuel_sub2 dPre2'.hStB hP9.hStB (nat_sf2_post _ _ _ _ _ _))
  have C2 : DrvLoopCtx G W w vmBase addrBound n_adv lo maxAddr (callDepth + 2) maxAnsWords
      (Array.size p + 10) (encAEnd + 10 + 1) D.advAMaxBits D.outMaxBits
      D.handle2Id D.finishId D.handle2Fuel D.finishFuel callDepth
      layout prog ansBG ansBW p D.oracleSem D.advQS D.advAS D.outS
      D.stInv2 D.qVal handle2 finish D.handleCost D.finishCost :=
    { E := E', hLawG := hLawG, hDisj := hDisj, hOracle := D.hOracle
      hDrvGe := Nat.le_succ _, hDrvLt := hDrv2Lt, hCode := hCLoop
      hHandleId := D.hHandle2Id, hHandleArity := D.hHandle2Arity
      hFinishId := D.hFinishId, hFinishArity := D.hFinishArity
      hAdvQS := D.hAdvQS, hAdvAS := D.hAdvAS, hOutS := D.hOutS
      hLoSc := drv2MinLo_ge_reg (Nat.add_le_add_right
        (Nat.max_le.mpr ⟨drv2CodecRegs_le_inner.2.2.1,
          Nat.max_le.mpr ⟨drv2CodecRegs_le_inner.2.2.2.2.1,
          Nat.max_le.mpr ⟨drv2CodecRegs_le_inner.2.2.2.2.2.1,
          Nat.max_le.mpr ⟨drv2CodecRegs_le_inner.2.2.2.1, drv2CodecRegs_le_inner.2.2.2.2.2.2.2⟩⟩⟩⟩) _),
      hStackH := hStackH, hCSH := le_rfl
      hFitAdvA := D.hFitAdvA, hFitAdvAW := D.hFitAdvAW
      hFitOut := D.hFitOut, hFitOutW := D.hFitOutW
      hQCodec := D.hQCodec, hHandleOk := D.hHandle2Ok, hFinishOk := D.hFinishOk }
  have hQMulSt : qRem * drvLoopIterBaseSteps w n_adv D.advAMaxBits p D.handle2Id D.advQS D.advAS ≤
      Q_A * drvLoopIterBaseSteps w n_adv D.advAMaxBits p D.handle2Id D.advQS D.advAS :=
    Nat.mul_le_mul_right _ hQRemLe
  have hStRemMul : progStepMult p * stepRem ≤ progStepMult p * stepB :=
    Nat.mul_le_mul_left _ hStepRemLe
  have hQMulBk : qRem * drvLoopIterBaseBulk w n_adv D.advAMaxBits ≤
      Q_A * drvLoopIterBaseBulk w n_adv D.advAMaxBits := Nat.mul_le_mul_right _ hQRemLe
  have hQMulHp : qRem * drvLoopIterBaseHeap w n_adv D.advAMaxBits D.advQS ≤
      Q_A * drvLoopIterBaseHeap w n_adv D.advAMaxBits D.advQS := Nat.mul_le_mul_right _ hQRemLe
  have hHp9B := nat_le_add_of_sub_le (nat_chain2 dPre2'.hHpB hP9.hHpB)
  rw [hHp0] at hHp9B
  have hLoop := drvLoop_sound C2 hBSafe hRefNext hQStepK hQBulkK hQQK hQHeapK (yf := Q_A + 1) (cur := .awaitingAns res)
    (sf := D.stepFuel2 - (st8.steps - st2₀.steps) - (st9.steps - st8.steps) - (st19.steps - st9.steps))
    (Nat.add_le_add_right hQRemLe 1) hCYield hFn19 hPC19 hFp19 hCS19
    (by rw [hHp19]; exact Nat.le_trans (Nat.le_trans hLoHp8 hP9.hHpLe) (Nat.le_add_right _ _))
    (by rw [hHp19]; exact nat_s2_hp_loop hHp9B hHp1Max hIn2WLe hQMulHp hHeapRemLe)
    hUnit19 hInv2 hReprSt19 hR19_0
    (by change res st19.bank0 (st19.reg 4) = some aStNext; rw [hB0_19, hR19_4]; exact hResNext)
    (nat_fuel_sub3 dPre2'.hStB hP9.hStB dPost2'.hStB (nat_s2_paused_steps hQMulSt hStRemMul))
  refine ⟨hLoop.1, coupledR_weaken hLoop.2 fun r₂? y hPL => ?_⟩
  rcases hPL with ⟨stH, ptr₂, len₂, curH, hEq, hUnp, hS1, hSB, hB1, hBB, hQ1, hQB, _, _⟩
  have hStD : stH.steps - st2₀.steps ≤ D.stepFuel2 :=
    Nat.le_trans (nat_chain4 dPre2'.hStB hP9.hStB dPost2'.hStB hSB) (nat_s2_paused_steps hQMulSt hStRemMul)
  have hBkD : stH.bulkWords - st2₀.bulkWords ≤ D.bulkBound2 :=
    Nat.le_trans (nat_chain4 dPre2'.hBkB hP9.hBkB dPost2'.hBkB hBB) (nat_s2_paused_bulk hQMulBk hBulkRemLe)
  have hQD : stH.queries - st2₀.queries ≤ D.qB2 := by
    have hQ19_0 : st19.queries - st2₀.queries ≤ D.resumeCost.q := by rw [dPost2'.hQ, ← dPre2'.hQ]; exact hP9.hQB
    exact Nat.le_trans (nat_chain2 hQ19_0 hQB)
      (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.add_le_add_left hQBRemLe _) _)
  have hBudD : vmBudget maxAnsWords stH - vmBudget maxAnsWords st2₀ ≤ D.budgetB2 :=
    vmBudget_sub_le
      (Nat.le_trans dPre2'.hStLe (Nat.le_trans hP9.hStLe (Nat.le_trans dPost2'.hStLe hS1))) hStD
      (Nat.le_trans dPre2'.hBkLe (Nat.le_trans hP9.hBkLe (Nat.le_trans dPost2'.hBkLe hB1))) hBkD
      (Nat.le_trans (dPre2'.hQ ▸ hP9.hQLe) (Nat.le_trans (dPost2'.hQ ▸ le_rfl) hQ1)) hQD
  exact ⟨stH, ptr₂, len₂, curH, hEq, hUnp, hBudD, by rwa [hQ0, Nat.sub_zero] at hQD⟩

private theorem drvStage2_sound {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St AdvSt : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In₁ → OracleComp (unifSpec + W) St}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
    {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}
    (hLawG : LawfulBitCodec G.Domain)
    (D : FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB
      ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish)
    (E : DrvEnv W w vmBase D.lo D.maxAddr (D.callDepth + 2) D.maxAnsWords
      D.layout D.prog ansBW D.p (wireRTIdsAt (Array.size D.p)))
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitIn2 : Fits w (n_in₂ + (w - 1)))
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (hBSafe : Bank0BurstSafe G w addrBound n_adv ansBG burst)
    {stP : VMState} {curP : AdvCursor AdvSt} {stPaused : St × PausedAdv G Bool}
    (hPaused : Stage1PausedInv G w addrBound n_adv D.lo Q_A stepB bulkB qB heapB ansBG D.handleCost
      burst D.stInvPausedQ D.stInvPausedH D.qVal stP curP stPaused)
    (hHp1Max : stP.hp ≤ D.maxAddr1)
    (x₂ : In₂) (hX2Len : (BitCodec.encode x₂).length ≤ n_in₂) :
    let st2₀ := mkStage2VMState w (Array.size D.p + 10) drvFP stP (BitCodec.encode x₂)
    VMCoroSafe (W := W) w vmBase D.layout D.prog ansBW D.maxAnsWords burst
      (Q_A + 1 + 1) D.stepFuel2 st2₀ stP.advSite curP ∧
    CoupledOnAns (W := W) ansBW
      (vmRunWithAdv (W := W) w D.prog burst (Q_A + 1 + 1) D.stepFuel2 st2₀ curP)
      (runTransducer2Stage2 resume handle2 finish earlyFinish stPaused x₂)
      (fun r₂? y => ∃ stH ptr₂ len₂ curH,
        r₂? = some (.halted stH ptr₂ len₂ curH) ∧
        ValUnpacked w stH.mem ptr₂ len₂ y ∧
        vmBudget D.maxAnsWords stH - vmBudget D.maxAnsWords st2₀ ≤ D.budgetB2 ∧
        stH.queries ≤ D.qB2) := by
  dsimp only
  let p := D.p; let lo := D.lo; let maxAddr := D.maxAddr; let maxAnsWords := D.maxAnsWords
  let layout := D.layout; let prog := D.prog; let callDepth := D.callDepth
  have E' : DrvEnv W w vmBase lo maxAddr (callDepth + 2) maxAnsWords
      layout prog ansBW p (wireRTIdsAt (Array.size p)) := E
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) E'.hw
  have hDrv2Lt : Array.size p + 10 < prog.size := by
    unfold prog FunDriver2Spec.prog; rw [drv2Prog_size]; exact Nat.lt_succ_self _
  have hLoSc0 : drvFP + drvScratch ≤ lo := Nat.le_add_right _ _
  have hLoSc2 : drvFP + drvScratch + 2 ≤ lo :=
    drv2MinLo_ge_codec (Nat.le_trans (by decide : 2 ≤ rtMaxRegs) (Nat.le_add_left _ _))
  have hLoScIn2 : drvFP + drvScratch + decScratchRegs D.in2S + rtMaxRegs ≤ lo :=
    drv2MinLo_ge_reg (Nat.add_le_add_right drv2CodecRegs_le_inner.2.1 _)
  rcases drv2Stage2_carve (Stmt.CodeAt_compileFunc_body (drv2Prog_stage2 w lo p D.in1S D.chS D.in2S D.outS
      D.advQS D.advAS D.advAMaxBits D.chMaxBits D.outMaxBits
      D.initId D.handle1Id D.earlyPauseId D.resumeId D.handle2Id D.finishId)) with
    ⟨dec2End, thenPC, encAEnd, hCDec2, hDec2Def, hCL0, hCL1, hCL2, hCL3, hCL4, hCL5, hCL6,
     hCCallRes, hCLoadTag, hCLoadPay, hCZeroIte, hCIteBr, hCMovOutVal, hCEncOut, hCStopH,
     hCLoadSt, hCLoadVal, hCEncA, hEncADef, hCCopyA, hCMov0, hCMov4, hCYield, hCLoop⟩
  have hStopLt : dec2End + 8 < (prog[Array.size p + 10]'hDrv2Lt).size := fetchInstr_pc_lt hDrv2Lt hCLoadTag
  have hM2Props := mkStage2VMState_props (fn2Id := Array.size p + 10) (lo := lo) hwPos
    (Nat.lt_of_lt_of_le (by decide : drvFP + 2 < drvFP + drvScratch) hLoSc0) hPaused.1 (BitCodec.encode x₂)
  generalize mkStage2VMState w (Array.size p + 10) drvFP stP (BitCodec.encode x₂) = st2₀ at hM2Props ⊢
  rcases hM2Props with
    ⟨hFn0, hPC0, hFp0, hCS0, hHp0, hSt0, hBk0, hQ0, hB0_0, hSite0, hR1_0, hR2_0, hMem0P, hBF0, hSlice0⟩
  have hIn2WLe : wordsFor w (BitCodec.encode x₂).length ≤ wordsFor w n_in₂ := WireCodec.wordsFor_mono hX2Len
  have hLoHp0 : lo ≤ st2₀.hp := by rw [hHp0]; exact Nat.le_trans hPaused.1 (Nat.le_add_right _ _)
  have hUnit0 : UnitAt lo st2₀ :=
    unitAt_of_agree hPaused.2.1 (hMem0P lo (Or.inr ⟨le_rfl, hPaused.2.1.1⟩)) (by rw [hHp0]; exact Nat.le_add_right _ _)
  have hHpDec2B : st2₀.hp + decHeapBound D.in2S n_in₂ ≤ maxAddr := by
    rw [hHp0]; exact nat_s2_hp_dec hHp1Max hIn2WLe
  rcases drvDecode_exec (maxBits := n_in₂) E' hCDec2 hFn0 hPC0 hFp0 hCS0 D.hIn2S
      (by decide) (by decide) (by decide) (by decide) hLoScIn2 hLoHp0 hHpDec2B hPaused.1
      (by rw [hHp0]) hR1_0 hR2_0 hX2Len (CompileOps.fits_of_le (Nat.le_trans hX2Len (Nat.le_add_right _ _)) hFitIn2) hBF0 hSlice0
      (D.hIn2Codec x₂ hX2Len) with
    ⟨st1, hFn1, hPC1', hB01, hHp1Le, hReprIn2, hMem1, _, dDec2⟩
  have hFp1 : st1.fp = drvFP := dDec2.hFp.trans hFp0
  have hCS1 : st1.callStack = [] := dDec2.hCS.trans hCS0
  have hPC1 : st1.pc = dec2End := by rw [hPC1', Nat.zero_add, ← hDec2Def]
  have hLoHp1 : lo ≤ st1.hp := Nat.le_trans hLoHp0 dDec2.hHpLe
  rcases drvLoadCkpt_exec E' hLoSc2 hCL0 hCL1 hCL2 hCL3 hCL4 hCL5 hCL6
      hFn1 hPC1 hFp1 hCS1 hLoHp1 (Nat.le_trans hHp1Le hHpDec2B) with
    ⟨st8, hFn8, hPC8, hFp8, hCS8, hB08, hHp8, hR8Site, hR8Out, hR8Q, hArg8_0, hArg8_1, hMem81, dLoad⟩
  have dPre2 : DrvDet E' st2₀ st8 (7 + drvDecodeSteps D.in2S n_in₂) 0 (decHeapBound D.in2S n_in₂) :=
    (dDec2.trans dLoad).weaken (Nat.le_of_eq (Nat.add_comm _ 7)) le_rfl (by rw [Nat.add_zero])
  have hMem8P : ∀ a, lo ≤ a → a < stP.hp → st8.mem a = stP.mem a := fun a h1 h2 => by
    rw [hMem81 a h1, hMem1 a (Or.inr ⟨h1, hHp0 ▸ Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)⟩), hMem0P a (Or.inr ⟨h1, h2⟩)]
  have hCkPres : ∀ a < drvFP, st1.mem a = stP.mem a := fun a ha =>
    (hMem1 a (Or.inl ha)).trans (hMem0P a (Or.inl ha))
  have hLoHp8 : lo ≤ st8.hp := by rw [hHp8]; exact hLoHp1
  have hUnit8 : UnitAt lo st8 := unitAt_of_agree hPaused.2.1 (hMem8P lo le_rfl hPaused.2.1.1) (Nat.le_trans (by rw [hHp0]; exact Nat.le_add_right _ _) dPre2.hHpLe)
  have hReprIn2_8 : ReprFVal w st8.mem lo st8.hp (st8.mem (drvFP + drvScratch + 1)) (D.in2Val x₂) := by
    rw [hArg8_1, hHp8]; exact hReprIn2.mono_hp le_rfl (fun a h1 _ => hMem81 a h1)
  have hHpResB : st8.hp + D.resumeCost.heap ≤ maxAddr := by
    rw [hHp8]; exact nat_s2_hp_res (hHp0 ▸ hHp1Le) hHp1Max hIn2WLe
  have hBoth : VMCoroSafe (W := W) w vmBase D.layout D.prog ansBW D.maxAnsWords burst
        (Q_A + 1 + 1) D.stepFuel2 st2₀ stP.advSite curP ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w D.prog burst (Q_A + 1 + 1) D.stepFuel2 st2₀ curP)
        (simulateQ (restrictAnsAt (spec := W) ansBW) (runTransducer2Stage2 resume handle2 finish earlyFinish stPaused x₂))
        (fun r₂? y => ∃ stH ptr₂ len₂ curH,
          r₂? = some (.halted stH ptr₂ len₂ curH) ∧
          ValUnpacked w stH.mem ptr₂ len₂ y ∧
          vmBudget D.maxAnsWords stH - vmBudget D.maxAnsWords st2₀ ≤ D.budgetB2 ∧
          stH.queries ≤ D.qB2) := by
    rcases stPaused with ⟨sP, pAdv⟩
    cases pAdv with
    | halted =>
        rcases hPaused.2.2 with ⟨rfl, hSiteZ, stValP, hInvH, hReprStP⟩
        rw [hSiteZ]
        exact drvStage2_halted_sound D E hDrv2Lt hStopLt hCCallRes hCLoadTag hCLoadPay hCZeroIte hCIteBr
          hCMovOutVal hCEncOut rfl hCStopH hHp1Max hX2Len hHp0 hQ0 hIn2WLe
          hFn8 hPC8 hFp8 hCS8 hArg8_0 hLoHp8 hUnit8 hReprIn2_8 hHpResB dPre2 hMem8P hCkPres hInvH hReprStP
    | paused q kq =>
        rcases hPaused.2.2 with ⟨hQBitsLe, hSiteEq1, ⟨stValP, hInvPQ, hReprStP⟩, hReprQP,
          qRem, stepRem, bulkRem, qBRem, heapRem, res,
          hQRemLe, hStepRemLe, hBulkRemLe, hQBRemLe, hHeapRemLe, rfl, hAnsRef⟩
        exact drvStage2_paused_sound hLawG D E hDisj hBSafe hDrv2Lt hStopLt hCCallRes hCLoadTag hCLoadPay hCZeroIte hCIteBr
          hCLoadSt hCLoadVal hCEncA rfl (hEncADef ▸ hCCopyA) (hEncADef ▸ hCMov0) (hEncADef ▸ hCMov4)
          (hEncADef ▸ hCYield) (hEncADef ▸ hCLoop)
          hHp1Max hX2Len hHp0 hQ0 hB0_0 hB01 hB08 hIn2WLe
          hFn8 hPC8 hFp8 hCS8 hR8Site hR8Out hR8Q hArg8_0 hLoHp8 hUnit8 hReprIn2_8 hHpResB dPre2 hMem8P hCkPres
          hQBitsLe hSiteEq1 hInvPQ hReprStP hReprQP hQRemLe hStepRemLe hBulkRemLe hQBRemLe hHeapRemLe hAnsRef
  refine ⟨hBoth.1, coupledOnAns_of_coupledR hNE ?_⟩
  rw [simulateQ_restrictAnsAt_vmRunWithAdv]
  exact hBoth.2

/-- Construct the static `DrvEnv` for a 2-stage driver specification (kept opaque to `funDriver2_coro`). -/
private theorem funDriver2_mkEnv {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In₁ → OracleComp (unifSpec + W) St}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
    {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}
    (D : FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB
      ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitAddr : Fits w (vmBase + D.layout.frameBase + D.maxAddr)) :
    DrvEnv W w vmBase D.lo D.maxAddr (D.callDepth + 2) D.maxAnsWords
      D.layout D.prog ansBW D.p (wireRTIdsAt (Array.size D.p)) := by
  have hW : Fits w w := CompileOps.fits_of_lt_pow32 hw64 (Nat.lt_of_le_of_lt hw192 (by decide))
  have hLoFit : Fits w D.lo := CompileOps.fits_of_le
    (Nat.le_trans (Nat.le_trans (nat_lo_le_maxAddr1 _ _ _ _ _ _ _) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)) hFitAddr
  have hMaxFit : Fits w D.maxAddr := CompileOps.fits_of_le (Nat.le_add_left _ _) hFitAddr
  have hSize9 : Fits w (Array.size D.p + 9) := CompileOps.fits_of_le (Nat.le_succ _) D.hSize
  have hProgFit : progFitsW w D.prog :=
    drv2Prog_fitsW hw64 hW hLoFit D.hProgWF hSize9 D.hRegs D.hCodeFit
      D.hIn1S D.hChS D.hIn2S D.hOutS D.hAdvQS D.hAdvAS
      ⟨D.hInitId, D.hHandle1Id, D.hEarlyPauseId, D.hResumeId, D.hHandle2Id, D.hFinishId⟩
      D.hFitAdvAW D.hFitChW D.hFitOutW D.hScFit D.hLen1 D.hLen2
  have hMaxLoc : progMaxLocals D.p + 8 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (by
      rw [Nat.add_comm]
      exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left 8 _) (Compile.progMaxLocals_add_le_ownRegs D.p D.hInitId)) _) D.hRegs
  have hFnCodeFit : ∀ i (hi : i < Array.size D.p),
      Fits w (stmtCodeLen (Compile.compileFFuncBody (wireRTIdsAt (Array.size D.p)) w D.lo D.p[i]) + 1) := by
    intro i hi
    have hSz := Compile.compileFFunc_size_le (wireRTIdsAt (Array.size D.p)) w D.lo D.p[i]
    rw [show (Compile.compileFFunc (wireRTIdsAt (Array.size D.p)) w D.lo D.p[i]).size =
        stmtCodeLen (Compile.compileFFuncBody (wireRTIdsAt (Array.size D.p)) w D.lo D.p[i]) + 1 from
      compileFunc_size _] at hSz
    exact CompileOps.fits_of_le hSz (D.hCodeFit i hi)
  exact
    { hw := hw64, hWFit := hW
      hLo := Nat.le_trans (by decide : 1 ≤ drvFP + drvScratch) (Nat.le_add_right _ _)
      hFitLo := hLoFit, hFitMax := hMaxFit, hFitFrameMax := hFitAddr
      hWF := mkFunVMLayout_wf D.prog D.backupLen (D.callDepth + 2)
      hProgFit := hProgFit
      hStackCap := mkFunVMLayout_stackCap D.prog D.backupLen (D.callDepth + 2)
      hProgWF := D.hProgWF
      hLoaded := funProgLoaded_append (funProgLoaded_compileFProg w D.lo D.p)
      hMaxLoc := hMaxLoc, hFnCodeFit := hFnCodeFit, hCallDepth := Nat.le_add_left 2 D.callDepth, hNE := hNE }

/-- Complete split-aware Stage-1 + Stage-2 coroutine soundness feeding `funDriver2_coreLinked2`. -/
private theorem funDriver2_coro {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St AdvSt : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In₁ → OracleComp (unifSpec + W) St}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
    {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}
    {oa : OracleComp (unifSpec + G) Bool}
    (hLawG : LawfulBitCodec G.Domain)
    (D : FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB
      ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish)
    (hQStep : QueryCostWithin ansBG (fun q => (D.handleCost q).steps) oa Q_A stepB)
    (hQBulk : QueryCostWithin ansBG (fun q => (D.handleCost q).bulk) oa Q_A bulkB)
    (hQQ : QueryCostWithin ansBG (fun q => (D.handleCost q).q) oa Q_A qB)
    (hQHeap : QueryCostWithin ansBG (fun q => (D.handleCost q).heap) oa Q_A heapB)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitIn1 : Fits w (n_in₁ + (w - 1))) (hFitIn2 : Fits w (n_in₂ + (w - 1)))
    (hFitAddr : Fits w (vmBase + D.layout.frameBase + D.maxAddr))
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt)))
    (aSt0 : AdvSt)
    (hRef : Bank0CoroRefines w ansBG burst Q_A aSt0 oa)
    (hBSafe : Bank0BurstSafe G w addrBound n_adv ansBG burst)
    (x₁ : In₁) (hX1Len : (BitCodec.encode x₁).length ≤ n_in₁) :
    let st1₀ := stage1InitVMState w (Array.size D.p + 9) drvFP (D.lo + 1) (BitCodec.encode x₁)
    VMCoroSafe (W := W) w vmBase D.layout D.prog ansBW D.maxAnsWords burst
      (Q_A + 1 + 1) D.stepFuel1 st1₀ 0 (.ready aSt0) ∧
    CoupledOnAns (W := W) ansBW
      (vmRunWithAdv (W := W) w D.prog burst (Q_A + 1 + 1) D.stepFuel1 st1₀ (.ready aSt0))
      (runTransducer2Stage1 init handle1 earlyPause oa x₁)
      (fun r₁? chSt => ∃ stP ptr₁ len₁ curP,
        r₁? = some (.paused stP ptr₁ len₁ curP) ∧
        ValUnpacked w stP.mem ptr₁ len₁ chSt.1 ∧
        vmBudget D.maxAnsWords stP ≤ D.budgetB1 ∧
        stP.queries ≤ D.qB1 ∧
        drvFP + 2 < stP.hp ∧
        Fits w (vmBase + D.layout.frameBase + stP.hp + wordsFor w n_in₂) ∧
        ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
          let st2₀ := mkStage2VMState w (Array.size D.p + 10) drvFP stP (BitCodec.encode x₂)
          VMCoroSafe (W := W) w vmBase D.layout D.prog ansBW D.maxAnsWords burst
            (Q_A + 1 + 1) D.stepFuel2 st2₀ stP.advSite curP ∧
          CoupledOnAns (W := W) ansBW
            (vmRunWithAdv (W := W) w D.prog burst (Q_A + 1 + 1) D.stepFuel2 st2₀ curP)
            (runTransducer2Stage2 resume handle2 finish earlyFinish chSt.2 x₂)
            (fun r₂? y => ∃ stH ptr₂ len₂ curH,
              r₂? = some (.halted stH ptr₂ len₂ curH) ∧
              ValUnpacked w stH.mem ptr₂ len₂ y ∧
              vmBudget D.maxAnsWords stH - vmBudget D.maxAnsWords st2₀ ≤ D.budgetB2 ∧
              stH.queries ≤ D.qB2)) := by
  dsimp only
  let p := D.p; let lo := D.lo; let maxAddr := D.maxAddr; let maxAnsWords := D.maxAnsWords
  let layout := D.layout; let prog := D.prog; let callDepth := D.callDepth
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
  have hDrv1Lt : Array.size p + 9 < prog.size := by
    unfold prog FunDriver2Spec.prog; rw [drv2Prog_size]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have E : DrvEnv W w vmBase lo maxAddr (callDepth + 2) maxAnsWords
      layout prog ansBW p (wireRTIdsAt (Array.size p)) :=
    funDriver2_mkEnv D hw64 hw192 hNE hFitAddr
  rcases drv2Stage1_carve (Stmt.CodeAt_compileFunc_body (drv2Prog_stage1 w lo p D.in1S D.chS D.in2S D.outS
      D.advQS D.advAS D.advAMaxBits D.chMaxBits D.outMaxBits
      D.initId D.handle1Id D.earlyPauseId D.resumeId D.handle2Id D.finishId)) with
    ⟨decIn1End, hCDec, hDecEq, hCMovArg, hCCallInit, hCMovSt, hCC0, hCC4, hCYield, hCLoop1⟩
  have hStopLt : decIn1End + 2 < (prog[Array.size p + 9]'hDrv1Lt).size := fetchInstr_pc_lt hDrv1Lt hCMovSt
  have hLoScIn1 : drvFP + drvScratch + decScratchRegs D.in1S + rtMaxRegs ≤ lo :=
    drv2MinLo_ge_reg (Nat.add_le_add_right drv2CodecRegs_le_inner.1 _)
  have hStackH : drvFP + drvScratch + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo :=
    drv2MinLo_ge_stack p callDepth D.in1S D.chS D.in2S D.outS D.advQS D.advAS
  have C1 : DrvStage1Ctx G W w vmBase addrBound n_adv lo maxAddr (callDepth + 2) maxAnsWords
      (Array.size p + 9) (decIn1End + 5 + 1) D.advAMaxBits D.chMaxBits
      D.handle1Id D.earlyPauseId D.handle1Fuel D.earlyPauseFuel callDepth
      layout prog ansBG ansBW p D.oracleSem D.advQS D.advAS D.chS
      D.stInv1 D.stInvPausedQ D.stInvPausedH D.qVal handle1 earlyPause D.handleCost D.earlyPauseCost :=
    { E := E, hLawG := hLawG, hDisj := hDisj, hOracle := D.hOracle
      hDrvGe := le_rfl, hDrvLt := hDrv1Lt, hCode := hCLoop1
      hHandle1Id := D.hHandle1Id, hHandle1Arity := D.hHandle1Arity
      hEarlyPauseId := D.hEarlyPauseId, hEarlyPauseArity := D.hEarlyPauseArity
      hAdvQS := D.hAdvQS, hAdvAS := D.hAdvAS, hChS := D.hChS
      hLoSc := drv2MinLo_ge_reg (Nat.add_le_add_right
        (Nat.max_le.mpr ⟨drv2CodecRegs_le_inner.2.2.1,
          Nat.max_le.mpr ⟨drv2CodecRegs_le_inner.2.2.2.2.1,
          Nat.max_le.mpr ⟨drv2CodecRegs_le_inner.2.2.2.2.2.1,
          Nat.max_le.mpr ⟨drv2CodecRegs_le_inner.2.2.2.1, drv2CodecRegs_le_inner.2.2.2.2.2.2.1⟩⟩⟩⟩) _),
      hStackH := hStackH, hCSH := le_rfl
      hFitAdvA := D.hFitAdvA, hFitAdvAW := D.hFitAdvAW
      hFitCh := D.hFitCh, hFitChW := D.hFitChW
      hQCodec := D.hQCodec, hHandle1Ok := D.hHandle1Ok, hEarlyPauseOk := D.hEarlyPauseOk }
  have hInitProps := stage1InitVMState_props (fnId := Array.size p + 9) (lo := lo)
    (maxAnsWords := maxAnsWords) hwPos
    (Nat.lt_of_lt_of_le (by decide : drvFP + 2 < drvFP + drvScratch) (Nat.le_add_right _ _)) (BitCodec.encode x₁)
  generalize stage1InitVMState w (Array.size p + 9) drvFP (lo + 1) (BitCodec.encode x₁) = st1₀ at hInitProps ⊢
  rcases hInitProps with
    ⟨hFn0, hPC0, hFp0, hCS0, hHp0, hSt0, hBk0, hQ0, hBud0, hR1_0, hR2_0, hUnit0, hBF0, hSlice0⟩
  have hIn1WLe : wordsFor w (BitCodec.encode x₁).length ≤ wordsFor w n_in₁ := WireCodec.wordsFor_mono hX1Len
  rcases drvInitPre_exec (n_in := n_in₁) E D.hIn1S hLoScIn1 hCDec (hDecEq ▸ hCMovArg)
      hFn0 hPC0 hFp0 hCS0 (Nat.le_succ lo) (by rw [hHp0])
      (by rw [hHp0]; exact nat_s1_hp_dec hIn1WLe) hUnit0 hR1_0 hR2_0 hX1Len
      (CompileOps.fits_of_le (Nat.le_trans hX1Len (Nat.le_add_right _ _)) hFitIn1) hBF0 hSlice0 (D.hIn1Codec x₁ hX1Len) with
    ⟨st2, hFn2, hPC2', hFp2, hCS2, hB02, hLoHp2, hHp2Le, hUnit2, hArg0_2, _, dPre⟩
  have hPC2 : st2.pc = decIn1End + 1 := hPC2'.trans (congrArg (· + 1) hDecEq.symm)
  have hBoth : VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst
        (Q_A + 1 + 1) D.stepFuel1 st1₀ 0 (.ready aSt0) ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (Q_A + 1 + 1) D.stepFuel1 st1₀ (.ready aSt0))
        (simulateQ (restrictAnsAt (spec := W) ansBW) (runTransducer2Stage1 init handle1 earlyPause oa x₁))
        (fun r₁? chSt => ∃ stP ptr₁ len₁ curP,
          r₁? = some (.paused stP ptr₁ len₁ curP) ∧
          ValUnpacked w stP.mem ptr₁ len₁ chSt.1 ∧
          vmBudget maxAnsWords stP ≤ D.budgetB1 ∧
          stP.queries ≤ D.qB1 ∧
          drvFP + 2 < stP.hp ∧
          Fits w (vmBase + layout.frameBase + stP.hp + wordsFor w n_in₂) ∧
          ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
            let st2₀ := mkStage2VMState w (Array.size p + 10) drvFP stP (BitCodec.encode x₂)
            VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst
              (Q_A + 1 + 1) D.stepFuel2 st2₀ stP.advSite curP ∧
            CoupledOnAns (W := W) ansBW
              (vmRunWithAdv (W := W) w prog burst (Q_A + 1 + 1) D.stepFuel2 st2₀ curP)
              (runTransducer2Stage2 resume handle2 finish earlyFinish chSt.2 x₂)
              (fun r₂? y => ∃ stH ptr₂ len₂ curH,
                r₂? = some (.halted stH ptr₂ len₂ curH) ∧
                ValUnpacked w stH.mem ptr₂ len₂ y ∧
                vmBudget maxAnsWords stH - vmBudget maxAnsWords st2₀ ≤ D.budgetB2 ∧
                stH.queries ≤ D.qB2)) := by
    apply dPre.coro hB02 (nat_sf1_pre _ _ _ _ _)
    change VMCoroSafe _ _ _ _ _ _ _ _ _ _ _ _ ∧
      CoupledR _ (simulateQ (restrictAnsAt (spec := W) ansBW)
        ((init x₁) >>= fun s => runStage1Loop handle1 earlyPause oa s)) _
    rw [simulateQ_bind]
    have hArgs2 := reprArgs1 (w := w) (lo := lo) (hp := st2.hp) (mem := st2.mem) D.hInitArity hArg0_2
    apply drvCall_coro E le_rfl hDrv1Lt hStopLt D.hOracle D.hInitId hCCallInit
      hFn2 hPC2 hFp2 hCS2 (by simp [p, D.hInitArity]) hStackH hLoHp2
      (nat_s1_hp_init (hHp0 ▸ hHp2Le) hIn1WLe) le_rfl hUnit2 hArgs2 (D.hInitOk x₁ hX1Len)
      (nat_fuel_sub1 dPre.hStB (nat_sf1_init _ _ _ _ _))
    intro st3 env3 c3 s hP3 hStInv3
    rcases drvPostInit_exec E (Nat.le_add_right _ _) hCMovSt hCC0 hCC4
        hP3.hFn hP3.hPC hP3.hFp hP3.hCS (Nat.le_trans hLoHp2 hP3.hHpLe) hP3.hHpMax
        hP3.hUnit hP3.hRet with
      ⟨st6, hFn6, hPC6, hFp6, hCS6, hB06, hHp6, hR0_6, _, hUnit6, hReprSt6, dPost⟩
    apply dPost.coro hB06 (nat_fuel_sub2 dPre.hStB hP3.hStB (nat_sf1_post _ _ _ _ _))
    have hHp3B := nat_le_add_of_sub_le hP3.hHpB
    have hLoop1 := drvStage1Loop_sound C1 hBSafe hRef hQStep hQBulk hQQ hQHeap (yf := Q_A + 1) (cur := .ready aSt0)
      (sf := D.stepFuel1 - (st2.steps - st1₀.steps) - (st3.steps - st2.steps) - (st6.steps - st3.steps))
      le_rfl hCYield hFn6 (by rw [hPC6, Nat.add_assoc]) hFp6 hCS6
      (by rw [hHp6]; exact Nat.le_trans hLoHp2 hP3.hHpLe)
      (by rw [hHp6]; exact Nat.le_trans (nat_s1_hp_loop hHp3B (hHp0 ▸ hHp2Le) hIn1WLe) (Nat.le_add_right _ _))
      hUnit6 hStInv3 hReprSt6 hR0_6 rfl
      (nat_fuel_sub3 dPre.hStB hP3.hStB dPost.hStB (Nat.le_of_eq (nat_sf1_all _ _ _ _ _)))
    refine ⟨hLoop1.1, coupledR_weaken hLoop1.2 fun r₁? chSt hPL => ?_⟩
    rcases hPL with ⟨stP, ptr₁, len₁, curP, hEq, hUnp, hInvP, hS1, hSB, hB1, hBB, hQ1, hQB, hH1, hHB⟩
    have hStP : stP.steps ≤ D.stepFuel1 := by
      have h := nat_le_add_of_sub_le (nat_chain4 dPre.hStB hP3.hStB dPost.hStB hSB)
      rw [hSt0, Nat.zero_add] at h
      exact Nat.le_trans h (Nat.le_of_eq (nat_sf1_all _ _ _ _ _))
    have hBkP : stP.bulkWords ≤ D.bulkBound1 := by
      have h := nat_le_add_of_sub_le (nat_chain4 dPre.hBkB hP3.hBkB dPost.hBkB hBB)
      rw [hBk0, Nat.zero_add] at h
      unfold FunDriver2Spec.bulkBound1
      simpa only [Nat.zero_add, Nat.add_zero, ← Nat.add_assoc] using h
    have hQP : stP.queries ≤ D.qB1 := by
      have hQ60 : st6.queries - st1₀.queries ≤ D.initCost.q := by rw [dPost.hQ, ← dPre.hQ]; exact hP3.hQB
      have h := nat_le_add_of_sub_le (nat_chain2 hQ60 hQB)
      rw [hQ0, Nat.zero_add] at h
      exact Nat.le_trans h (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
    have hHp1Max : stP.hp ≤ D.maxAddr1 := by
      have hHpP := nat_le_add_of_sub_le hHB
      rw [hHp6] at hHpP
      rw [← Nat.add_assoc, ← Nat.add_assoc] at hHpP
      exact Nat.le_trans hHpP (nat_s1_hp_loop hHp3B (hHp0 ▸ hHp2Le) hIn1WLe)
    have hBudP : vmBudget maxAnsWords stP ≤ D.budgetB1 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 161 hStP) (Nat.mul_le_mul_left 16 hBkP))
        (Nat.mul_le_mul_left maxAnsWords hQP)
    have hFpLtP : drvFP + 2 < stP.hp :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : drvFP + 2 < drvFP + drvScratch) (Nat.le_add_right _ _)) hInvP.1
    have hFitHp2 : Fits w (vmBase + layout.frameBase + stP.hp + wordsFor w n_in₂) :=
      CompileOps.fits_of_le (by
        have h : stP.hp + wordsFor w n_in₂ ≤ D.maxAddr := by
          unfold FunDriver2Spec.maxAddr FunDriver2Spec.heap2
          have h2 : wordsFor w n_in₂ ≤ wordsFor w n_in₂ + decHeapBound D.in2S n_in₂ + D.resumeCost.heap +
              wordsFor w D.advAMaxBits + Q_A * drvLoopIterBaseHeap w n_adv D.advAMaxBits D.advQS + heapB +
              drvLoopFinHeap w D.outMaxBits D.finishCost :=
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
          exact Nat.add_le_add hHp1Max h2
        rw [Nat.add_assoc (vmBase + layout.frameBase)]; exact Nat.add_le_add_left h _) hFitAddr
    exact ⟨stP, ptr₁, len₁, curP, hEq, hUnp, hBudP, hQP, hFpLtP, hFitHp2,
      fun x₂ hX2Len => drvStage2_sound hLawG D E hDisj hNE hFitIn2 hBSafe hInvP hHp1Max x₂ hX2Len⟩
  refine ⟨hBoth.1, coupledOnAns_of_coupledR hNE ?_⟩
  rw [simulateQ_restrictAnsAt_vmRunWithAdv]
  exact hBoth.2

private def funDriver2_coreLinked2 {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In₁ → OracleComp (unifSpec + W) St}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
    {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}
    {oa : OracleComp (unifSpec + G) Bool}
    (hLawG : LawfulBitCodec G.Domain)
    (D : FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB
      ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish)
    (hQStep : QueryCostWithin ansBG (fun q => (D.handleCost q).steps) oa Q_A stepB)
    (hQBulk : QueryCostWithin ansBG (fun q => (D.handleCost q).bulk) oa Q_A bulkB)
    (hQQ : QueryCostWithin ansBG (fun q => (D.handleCost q).q) oa Q_A qB)
    (hQHeap : QueryCostWithin ansBG (fun q => (D.handleCost q).heap) oa Q_A heapB)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitIn1 : Fits w (n_in₁ + (w - 1))) (hFitIn2 : Fits w (n_in₂ + (w - 1)))
    (hInSmall2 : wordsFor w n_in₂ + 1 ≤ vmBase)
    (hFitAddr : Fits w (vmBase + D.layout.frameBase + D.maxAddr))
    (hBootLenB : bootLen D.prog < 2 ^ 32) :
    CoreLinked2 G W addrBound w vmBase n_adv n_in₁ n_in₂ Q_A ansBG ansBW oa
      (runTransducer2Stage1 init handle1 earlyPause oa)
      (runTransducer2Stage2 resume handle2 finish earlyFinish) where
  prog := D.prog
  layout := D.layout
  fn1Id := Array.size D.p + 9
  fn2Id := Array.size D.p + 10
  fp₀ := drvFP
  hp₀ := D.lo + 1
  backupLen := D.backupLen
  yieldFuel₁ := Q_A + 1
  stepFuel₁ := D.stepFuel1
  budgetB₁ := D.budgetB1
  qB₁ := D.qB1
  yieldFuel₂ := Q_A + 1
  stepFuel₂ := D.stepFuel2
  budgetB₂ := D.budgetB2
  qB₂ := D.qB2
  maxAnsWords := D.maxAnsWords
  hWF := mkFunVMLayout_wf D.prog D.backupLen (D.callDepth + 2)
  hProgFit := by
    have hW : Fits w w := CompileOps.fits_of_lt_pow32 hw64 (Nat.lt_of_le_of_lt hw192 (by decide))
    have hLo : Fits w D.lo := CompileOps.fits_of_le
      (Nat.le_trans (Nat.le_trans (nat_lo_le_maxAddr1 _ _ _ _ _ _ _) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)) hFitAddr
    exact drv2Prog_fitsW hw64 hW hLo D.hProgWF (CompileOps.fits_of_le (Nat.le_succ _) D.hSize) D.hRegs D.hCodeFit
      D.hIn1S D.hChS D.hIn2S D.hOutS D.hAdvQS D.hAdvAS
      ⟨D.hInitId, D.hHandle1Id, D.hEarlyPauseId, D.hResumeId, D.hHandle2Id, D.hFinishId⟩
      D.hFitAdvAW D.hFitChW D.hFitOutW D.hScFit D.hLen1 D.hLen2
  hFpLt := Nat.lt_of_lt_of_le (by decide : drvFP + 2 < drvFP + drvScratch)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  hBkFits := mkFunVMLayout_bkFits D.prog D.backupLen (D.callDepth + 2)
  hBkIn := le_rfl
  hBkVm := hInSmall2
  hFitFn1 := CompileOps.fits_of_le (Nat.le_succ _) D.hSize
  hFitFn2 := D.hSize
  hFitFrameHP1 := CompileOps.fits_of_le
    (by rw [Nat.add_assoc (vmBase + D.layout.frameBase)]; exact Nat.add_le_add_left (nat_lo1_w1_le_maxAddr _ _ _ _ _ _ _ _) _) hFitAddr
  hBootLenB := hBootLenB
  hCoro := fun burst aSt0 hRef hBSafe x₁ hX1Len =>
    funDriver2_coro hLawG D hQStep hQBulk hQQ hQHeap hw64 hw192 hDisj hNE hFitIn1 hFitIn2 hFitAddr burst aSt0 hRef hBSafe x₁ hX1Len

/-- **Headline 2-Stage FunVM Soundness (`funVM_linked2_targetRAMWithin2`)**:
    compiles any verified split-aware 6-entry `FunDriver2Spec` and native `GameAdvRAMWithinAt`
    adversary `oa` satisfying the 4 `QueryCostWithin` bounds directly into a native macro-free
    `TargetRAMWithin2` adversary `(choose, find)` over live `RAMSnapshot` with additive
    Stage-1/Stage-2 split budgets and exact `CoupledOnAns` equivalence to
    `(runTransducer2Stage1 init handle1 earlyPause oa, runTransducer2Stage2 resume handle2 finish earlyFinish)`. -/
theorem funVM_linked2_targetRAMWithin2 {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in₁ n_in₂ T_A Q_A stepB bulkB qB heapB D_A T₁ T₂ T_out Q_out D_out : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In₁ → OracleComp (unifSpec + W) St}
    {handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St))}
    {earlyPause : St → Bool → OracleComp (unifSpec + W) (Ch × St)}
    {resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St)}
    {handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out}
    {oa : OracleComp (unifSpec + G) Bool}
    (hLawG : LawfulBitCodec G.Domain) (hLawCh : LawfulBitCodec Ch) (hLawOut : LawfulBitCodec Out)
    (dCh : Ch) (dOut : Out)
    (D : FunDriver2Spec G W w n_adv n_in₁ n_in₂ Q_A stepB bulkB qB heapB
      ansBG ansBW init handle1 earlyPause resume handle2 finish earlyFinish)
    (hAdv : GameAdvRAMWithinAt G addrBound w n_adv ansBG T_A Q_A D_A oa)
    (hQStep : QueryCostWithin ansBG (fun q => (D.handleCost q).steps) oa Q_A stepB)
    (hQBulk : QueryCostWithin ansBG (fun q => (D.handleCost q).bulk) oa Q_A bulkB)
    (hQQ : QueryCostWithin ansBG (fun q => (D.handleCost q).q) oa Q_A qB)
    (hQHeap : QueryCostWithin ansBG (fun q => (D.handleCost q).heap) oa Q_A heapB)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitN : Fits w (n_adv + (w - 1)))
    (hFitIn1 : Fits w (n_in₁ + (w - 1))) (hFitIn2 : Fits w (n_in₂ + (w - 1)))
    (hInSmall1 : wordsFor w n_in₁ + 1 ≤ vmBase) (hInSmall2 : wordsFor w n_in₂ + 1 ≤ vmBase)
    (hFitDA : Fits w D_A)
    (hFitAddr : Fits w (vmBase + D.layout.frameBase + D.maxAddr))
    (hBootLenB : bootLen D.prog < 2 ^ 32)
    (hT1 : bootLen D.prog + (12 * wordsFor w n_in₁ + 39) + T_A + D.budgetB1 +
      dispatchOverhead D_A * (Q_A + 1) + (7 * D.backupLen + 6) ≤ T₁)
    (hT2 : (7 * wordsFor w n_in₂ + 7 * D.backupLen + 40) + T_A + D.budgetB2 +
      dispatchOverhead D_A * (Q_A + 1) ≤ T₂)
    (hTime : T₁ + T₂ ≤ T_out)
    (hQ : max D.qB1 D.qB2 ≤ Q_out)
    (hD : ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size + 2 ^ 21 +
      (BitCodec.encode dCh).length + (BitCodec.encode dOut).length ≤ D_out) :
    ∃ (MidSt : Type)
      (choose : In₁ → OracleComp (unifSpec + W) (Ch × MidSt))
      (find : MidSt → In₂ → OracleComp (unifSpec + W) Out),
      TargetRAMWithin2 W w n_in₁ n_in₂ ansBW T_out Q_out D_out choose find ∧
      ∀ x₁ : In₁, (BitCodec.encode x₁).length ≤ n_in₁ →
        CoupledOnAns (W := W) ansBW
          (choose x₁)
          (runTransducer2Stage1 init handle1 earlyPause oa x₁)
          (fun a b => a.1 = b.1 ∧
            ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
              eqOnAnsAt (spec := W) ansBW (find a.2 x₂)
                (runTransducer2Stage2 resume handle2 finish earlyFinish b.2 x₂)) :=
  let C := funDriver2_coreLinked2 hLawG D hQStep hQBulk hQQ hQHeap
    hw64 hw192 hDisj hNE hFitIn1 hFitIn2 hInSmall2 hFitAddr hBootLenB
  core_linked2_targetRAMWithin2 hLawG hLawCh hLawOut dCh dOut C
    hAdv hw64 hw192 hDisj hNE hFitN hFitIn1 hFitIn2 hInSmall1 hFitDA hT1 hT2 hTime hQ hD

end

end Computational.Proofs.WordRAMVM.FunVM.Driver2
