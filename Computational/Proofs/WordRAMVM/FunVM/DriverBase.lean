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
public import Computational.Proofs.WordRAMVM.Soundness1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stdlib.Transducer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Repr -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.CompileOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Compile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.CoreLink -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.Interpreter

/-!
# FunVM Generic Coroutine Driver Base (`FunVM.DriverBase`)

Shared register convention, `VMLayout`, driver `Stmt` blocks, word-fit lemmas,
`VMRunSafe` / patched-call bridges, coroutine combinators, and split-aware
`QueryCostWithin` query-loop soundness (`drvLoop_sound`) shared by 1-stage
(`Driver1`) and 2-stage (`Driver2`) FunVM drivers.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.DriverBase

open MainSecurity (Fits RAMBinOp wordsFor packBits unpackWords writeWords BitCodec LawfulBitCodec
  ShortAnsAt specAnsAt restrictAnsAt eqOnAnsAt supportAnsAt
  GameAdvRAMWithinAt TargetRAMWithin TargetRAMWithin2 ramLinkFactor)
open Computational.Proofs.WordRAMVM.ISA (VMInstr VMBulkOp VMStopKind VMFunc VMProg
  VMState VMResult fetchInstr instrFitsW vmCallEnter vmStep vmRun vmBulkState memCopyRange)
open Computational.Proofs.WordRAMVM.Stmt (Stmt compileStmt compileFunc stmtCodeLen CodeAt)
open Computational.Proofs.WordRAMVM.Interpreter (VMStepSafe VMInstrSafe)
open Computational.Proofs.WordRAMVM.InterpreterBulk (VMLayout totalInstrs progFitsW)
open Computational.Proofs.WordRAMVM.Soundness1 (stage1InitVMState mkStage2VMState
  simulateQ_restrictAnsAt_vmRun simulateQ_restrictAnsAt_vmRunWithAdv)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (liftCoins CoupledOnAns
  transducer1Impl runTransducer1 CompYield splitBurst QueryCostWithin queryCostWithin_splitBurst
  PausedAdv runStage1Loop
  runTransducer2Stage1 runTransducer2Stage2 Bank0YieldOp AdvCursor VMCoroResult
  setYieldRegs vmRunWithAdv ValUnpacked Bank0CoroRefines
  simulateQ_transducer1Impl_eq_splitBurst runStage1Loop_eq_splitBurst)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FEnv FCost FStmt FFunc FProg
  WireSchema mkCalleeEnv OracleHandler evalFStmt)
open Computational.Proofs.WordRAMVM.FunVM.Repr (ReprFVal)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (BufFits BufZeroTail BufSliceEq
  PureInstrSafe PureStepsSafe ExecAt PresOutside2 StmtFitsW compileFunc_instrFitsW)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (WireRTIds WireRTLoaded rtMaxRegs
  rtAllocZeroBufSpec compileEncSchema compileDecSchema encScratchRegs decScratchRegs
  encStepBase encStepPerBit decStepBase decStepPerBit decHeapBound
  stmtCodeLen_compileEncSchema_le stmtCodeLen_compileDecSchema_le
  stmtFitsW_compileEncSchema stmtFitsW_compileDecSchema)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe RegionPreserved LocalStepSafe
  LocalInstrSafe RunSafeOn DetReach)
open Computational.Proofs.WordRAMVM.FunVM.Compile (wireRTIdsAt compileFProg FunProgLoaded
  funProgLoaded_compileFProg funProgLoaded_append compileFProg_size wireRTIdsAt_fitsW
  progMaxLocals progMaxOwnRegs progSumLocals progStepMult le_progMaxLocals le_progMaxOwnRegs
  totalInstrs_compileFProg_le progFitsW_compileFProg fbaOf fits_fbaOf_iff UnitAt
  OracleHandlerSound OracleHandlerSoundOnAns restrictOracleHandler FExecSafe
  oracleHandlerSound_restrict simulateQ_restrictAnsAt_evalFStmt fExecSafe_restrict
  compileFProg_sound)
open Computational.Proofs.WordRAMVM.FunVM.CoreLink (bootLen dispatchOverhead vmBudget
  Bank0BurstSafe VMRunSafe VMCoroSafe CoreLinked1 CoreLinked2
  core_linked1_targetRAMWithin core_linked2_targetRAMWithin2)

local infixr:65 " ;; " => Stmt.seq

public section

/-! ## Section 1: Driver Layout, Statements, Code-Size & Word-Fit Bounds -/

/-- Driver frame pointer base: addresses `[0, 4)` hold the 2-stage checkpoint `(stPtr, site, outPtr, qValPtr)`. -/
@[expose] def drvFP : Nat := 4
/-- Driver register slots (`0..4` match `yieldAdv` / `stage1InitVMState` / `mkStage2VMState`). -/
@[expose] def drvRSt : Nat := 5
@[expose] def drvRSite : Nat := 6
@[expose] def drvROutPtr : Nat := 7
@[expose] def drvRBuf : Nat := 8
@[expose] def drvRPos : Nat := 9
@[expose] def drvRQ : Nat := 10
@[expose] def drvROk : Nat := 11
@[expose] def drvRVal : Nat := 12
@[expose] def drvRTag : Nat := 13
@[expose] def drvRTmp1 : Nat := 14
@[expose] def drvRTmp2 : Nat := 15
@[expose] def drvRZero : Nat := 16
@[expose] def drvRWords : Nat := 17
/-- Callee frame offset and codec scratch base (all working regs `< drvScratch`). -/
@[expose] def drvScratch : Nat := 18

/-- Canonical `VMLayout` for a `FunVM` linked program with backup region `backupLen` and call depth `maxCallDepth`. -/
@[expose] def mkFunVMLayout (prog : VMProg) (backupLen maxCallDepth : Nat) : VMLayout where
  fnTableBase := 16 + backupLen
  codeBase := 16 + backupLen + prog.size
  callStackBase := 16 + backupLen + prog.size + 4 * totalInstrs prog
  frameBase := 16 + backupLen + prog.size + 4 * totalInstrs prog + 3 * maxCallDepth

theorem mkFunVMLayout_wf (prog : VMProg) (backupLen maxCallDepth : Nat) :
    (mkFunVMLayout prog backupLen maxCallDepth).WellFormed prog :=
  ⟨by simp [mkFunVMLayout], by simp [mkFunVMLayout], by simp [mkFunVMLayout], by simp [mkFunVMLayout]⟩

theorem mkFunVMLayout_stackCap (prog : VMProg) (backupLen maxCallDepth : Nat) :
    3 * maxCallDepth ≤
      (mkFunVMLayout prog backupLen maxCallDepth).frameBase -
      (mkFunVMLayout prog backupLen maxCallDepth).callStackBase := by
  simp [mkFunVMLayout]

theorem mkFunVMLayout_bkFits (prog : VMProg) (backupLen maxCallDepth : Nat) :
    16 + backupLen ≤ (mkFunVMLayout prog backupLen maxCallDepth).fnTableBase := by
  simp [mkFunVMLayout]

/-- Compute `rWords := wordsFor w (reg rLen)` using temporary `rTmp` (4 instructions). -/
@[expose] def drvWordsForStmt (w rLen rWords rTmp : Nat) : Stmt :=
  .const rTmp (w - 1) ;;
  .bin .add rWords rLen rTmp ;;
  .const rTmp w ;;
  .bin .div rWords rWords rTmp

/-- Allocate `wordsFor w (reg rLen)` words at `rBuf` and copy from Bank 0 at `rPtr` when non-empty. -/
@[expose] def drvCopyFromBank0Stmt (w rPtr rLen : Nat) : Stmt :=
  drvWordsForStmt w rLen drvRWords drvRTmp1 ;;
  .alloc drvRBuf drvRWords ;;
  .const drvRZero 0 ;;
  .iteEq drvRWords drvRZero .skip (.bulk .copyFromBank0 drvRBuf rPtr drvRWords)

/-- Copy `wordsFor w (reg drvRPos)` words from VM heap `drvRBuf` to Bank 0 at `drvROutPtr` when non-empty. -/
@[expose] def drvCopyToBank0Stmt (w : Nat) : Stmt :=
  drvWordsForStmt w drvRPos drvRWords drvRTmp1 ;;
  .const drvRZero 0 ;;
  .iteEq drvRWords drvRZero .skip (.bulk .copyToBank0 drvROutPtr drvRBuf drvRWords)

/-- Decode a schema from `(rBuf, rLen)` into `drvRVal` using `drvRPos`, `drvROk`, `drvScratch`. -/
@[expose] def drvDecodeStmt (rt : WireRTIds) (s : WireSchema) (rBuf rLen : Nat) : Stmt :=
  .const drvRPos 0 ;;
  compileDecSchema rt s rBuf drvRPos rLen drvROk drvRVal drvScratch

/-- Zero-allocate `capWords` words at `drvRBuf` and encode `drvRVal` under schema `s` (bit length in `drvRPos`). -/
@[expose] def drvEncodeStmt (rt : WireRTIds) (capWords : Nat) (s : WireSchema) : Stmt :=
  .const drvScratch capWords ;;
  .call rt.allocZeroBufId drvScratch ;;
  .mov drvRBuf drvScratch ;;
  .const drvRPos 0 ;;
  compileEncSchema rt s drvRVal drvRBuf drvRPos drvScratch

/-- Zero-allocate `capWords` words at `drvRBuf` and encode `(drvRQ, drvRVal)` under `(advQS, advAS)`
    so Bank 0 receives `BitCodec.encode ⟨q, a⟩ = BitCodec.encode q ++ BitCodec.encode a`. -/
@[expose] def drvEncodeAnsStmt (rt : WireRTIds) (capWords : Nat) (advQS advAS : WireSchema) : Stmt :=
  .const drvScratch capWords ;;
  .call rt.allocZeroBufId drvScratch ;;
  .mov drvRBuf drvScratch ;;
  .const drvRPos 0 ;;
  compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch ;;
  compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch

/-- Shared adversary query loop + halt finish + `.stop .halt` tail used by BOTH 1-stage and Stage-2 drivers.
    Handler returns `.tuple [st', resp]`; `finishId` takes `(st, advOut)` and returns `out`. -/
@[expose] def drvLoopAndFinishStmt (rt : WireRTIds) (w : Nat)
    (advQS advAS outS : WireSchema) (advAMaxBits outMaxBits handleId finishId : Nat) : Stmt :=
  .const drvRZero 0 ;;
  .whileNeq 0 drvRZero (
    .mov drvRSite 0 ;;
    .mov drvROutPtr 3 ;;
    drvCopyFromBank0Stmt w 1 2 ;;
    drvDecodeStmt rt advQS drvRBuf 2 ;;
    .mov drvRQ drvRVal ;;
    .mov drvScratch drvRSt ;;
    .mov (drvScratch + 1) drvRVal ;;
    .call handleId drvScratch ;;
    .load drvRSt drvScratch 2 ;;
    .load drvRVal drvScratch 3 ;;
    drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS ;;
    drvCopyToBank0Stmt w ;;
    .mov 0 drvRSite ;;
    .mov 4 drvRPos ;;
    .yieldAdv ;;
    .const drvRZero 0
  ) ;;
  drvCopyFromBank0Stmt w 1 2 ;;
  drvDecodeStmt rt .bool drvRBuf 2 ;;
  .mov drvScratch drvRSt ;;
  .mov (drvScratch + 1) drvRVal ;;
  .call finishId drvScratch ;;
  .mov drvRVal drvScratch ;;
  drvEncodeStmt rt (wordsFor w outMaxBits) outS ;;
  .stop .halt drvRBuf drvRPos

private theorem stmtCodeLen_drvWordsFor (w rLen rWords rTmp : Nat) :
    stmtCodeLen (drvWordsForStmt w rLen rWords rTmp) = 4 := rfl

theorem stmtCodeLen_drvCopyFromBank0 (w rPtr rLen : Nat) :
    stmtCodeLen (drvCopyFromBank0Stmt w rPtr rLen) = 9 := rfl

theorem stmtCodeLen_drvCopyToBank0 (w : Nat) :
    stmtCodeLen (drvCopyToBank0Stmt w) = 8 := rfl

theorem stmtCodeLen_drvDecode (rt : WireRTIds) (s : WireSchema) (rBuf rLen : Nat) :
    stmtCodeLen (drvDecodeStmt rt s rBuf rLen) =
      1 + stmtCodeLen (compileDecSchema rt s rBuf drvRPos rLen drvROk drvRVal drvScratch) := rfl

theorem stmtCodeLen_drvEncode (rt : WireRTIds) (capWords : Nat) (s : WireSchema) :
    stmtCodeLen (drvEncodeStmt rt capWords s) =
      4 + stmtCodeLen (compileEncSchema rt s drvRVal drvRBuf drvRPos drvScratch) := by
  simp only [drvEncodeStmt, stmtCodeLen, ← Nat.add_assoc]

theorem stmtCodeLen_drvEncodeAns (rt : WireRTIds) (capWords : Nat) (advQS advAS : WireSchema) :
    stmtCodeLen (drvEncodeAnsStmt rt capWords advQS advAS) =
      4 + stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch) +
          stmtCodeLen (compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch) := by
  simp only [drvEncodeAnsStmt, stmtCodeLen, ← Nat.add_assoc]

theorem totalInstrs_append (a b : VMProg) :
    totalInstrs (a ++ b) = totalInstrs a + totalInstrs b := by
  simp only [totalInstrs, Array.toList_append, List.map_append, List.sum_append]

theorem totalInstrs_singleton (f : VMFunc) : totalInstrs #[f] = f.size := by
  simp [totalInstrs]

theorem compileFunc_size (s : Stmt) : (compileFunc s).size = stmtCodeLen s + 1 := by
  simp [compileFunc, Stmt.compileStmt_length]

@[expose] def DrvStmtFitsW (w : Nat) : Stmt → Prop
  | .skip => True
  | .const d imm => Fits w d ∧ Fits w imm
  | .mov d s => Fits w d ∧ Fits w s
  | .bin _ d a b => Fits w d ∧ Fits w a ∧ b < 2 ^ 32
  | .load d base off => Fits w d ∧ Fits w base ∧ Fits w off
  | .store base off val => Fits w base ∧ Fits w off ∧ Fits w val
  | .alloc d nReg => Fits w d ∧ Fits w nReg
  | .seq s1 s2 => DrvStmtFitsW w s1 ∧ DrvStmtFitsW w s2
  | .iteEq a b sT sE | .iteLt a b sT sE =>
      Fits w a ∧ Fits w b ∧ DrvStmtFitsW w sT ∧ DrvStmtFitsW w sE
  | .whileLt a b body | .whileNeq a b body =>
      Fits w a ∧ Fits w b ∧ DrvStmtFitsW w body
  | .call fnId frameOff => Fits w fnId ∧ Fits w frameOff
  | .bulk _ d s l => Fits w d ∧ Fits w s ∧ l < 2 ^ 32
  | .yieldAdv => True
  | .stop _ p l => Fits w p ∧ Fits w l
  | _ => False

private theorem drvStmtFitsW_of_wire {w : Nat} : ∀ {s : Stmt}, StmtFitsW w s → DrvStmtFitsW w s
  | .skip, _ => trivial
  | .const _ _, h => h
  | .mov _ _, h => h
  | .bin _ _ _ _, h => h
  | .load _ _ _, h => h
  | .store _ _ _, h => h
  | .alloc _ _, h => h
  | .seq _ _, ⟨h1, h2⟩ => ⟨drvStmtFitsW_of_wire h1, drvStmtFitsW_of_wire h2⟩
  | .iteEq _ _ _ _, ⟨ha, hb, h1, h2⟩ => ⟨ha, hb, drvStmtFitsW_of_wire h1, drvStmtFitsW_of_wire h2⟩
  | .iteLt _ _ _ _, ⟨ha, hb, h1, h2⟩ => ⟨ha, hb, drvStmtFitsW_of_wire h1, drvStmtFitsW_of_wire h2⟩
  | .whileLt _ _ _, ⟨ha, hb, h1⟩ => ⟨ha, hb, drvStmtFitsW_of_wire h1⟩
  | .whileNeq _ _ _, ⟨ha, hb, h1⟩ => ⟨ha, hb, drvStmtFitsW_of_wire h1⟩
  | .call _ _, h => h
  | .rand _ _, h | .query _ _ _ _, h | .yieldAdv, h | .bulk _ _ _ _, h | .stop _ _ _, h => False.elim h

private theorem le_ite_br (p e t : Nat) : p + e + 2 ≤ p + (e + t + 2) := by
  rw [Nat.add_assoc p e]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right e t) 2) p

private theorem le_ite_else (p e t : Nat) : p + 1 + e ≤ p + (e + t + 2) := by
  rw [Nat.add_assoc p 1, Nat.add_comm 1 e]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) e)
    (Nat.add_le_add_right (Nat.le_add_right e t) 2)) p

private theorem le_ite_jmp (p e t : Nat) : p + e + t + 2 ≤ p + (e + t + 2) :=
  Nat.le_of_eq (by ac_rfl)

private theorem le_ite_then (p e t : Nat) : p + e + 2 + t ≤ p + (e + t + 2) :=
  Nat.le_of_eq (by ac_rfl)

private theorem le_whileLt_body (p b : Nat) : p + 2 + b ≤ p + (b + 3) := by
  rw [Nat.add_assoc p 2, Nat.add_comm 2 b]
  exact Nat.add_le_add_left (Nat.add_le_add_left (by decide : 2 ≤ 3) b) p

private theorem le_whileNeq_body (p b : Nat) : p + 1 + b ≤ p + (b + 2) := by
  rw [Nat.add_assoc p 1, Nat.add_comm 1 b]
  exact Nat.add_le_add_left (Nat.add_le_add_left (by decide : 1 ≤ 2) b) p

private theorem drvStmtFitsW_compileStmt {w : Nat} :
    ∀ {basePC : Nat} {s : Stmt}, DrvStmtFitsW w s → Fits w (basePC + stmtCodeLen s) →
      ∀ ins ∈ compileStmt basePC s, instrFitsW w ins := by
  intro basePC s hS hPC ins hins
  induction s generalizing basePC with
  | skip => simp [compileStmt] at hins
  | const d imm => simp [compileStmt] at hins; subst hins; exact hS
  | mov d s => simp [compileStmt] at hins; subst hins; exact hS
  | bin op d a b =>
      simp [compileStmt] at hins; subst hins
      exact hS
  | load d base off => simp [compileStmt] at hins; subst hins; exact hS
  | store base off val => simp [compileStmt] at hins; subst hins; exact hS
  | alloc d nReg => simp [compileStmt] at hins; subst hins; exact hS
  | seq s1 s2 ih1 ih2 =>
      simp only [compileStmt, List.mem_append] at hins
      simp only [stmtCodeLen] at hPC
      rcases hins with h | h
      · exact ih1 hS.1 (CompileOps.fits_of_le (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _) hPC) h
      · exact ih2 hS.2 (by simpa [Nat.add_assoc] using hPC) h
  | iteEq a b sT sE ihT ihE =>
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      simp only [stmtCodeLen] at hPC
      rcases hins with ((rfl | hE) | rfl) | hT
      · exact ⟨hS.1, hS.2.1, CompileOps.fits_of_le (le_ite_br basePC _ _) hPC⟩
      · exact ihE hS.2.2.2 (CompileOps.fits_of_le (le_ite_else basePC _ _) hPC) hE
      · exact CompileOps.fits_of_le (le_ite_jmp basePC _ _) hPC
      · exact ihT hS.2.2.1 (CompileOps.fits_of_le (le_ite_then basePC _ _) hPC) hT
  | iteLt a b sT sE ihT ihE =>
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      simp only [stmtCodeLen] at hPC
      rcases hins with ((rfl | hE) | rfl) | hT
      · exact ⟨hS.1, hS.2.1, CompileOps.fits_of_le (le_ite_br basePC _ _) hPC⟩
      · exact ihE hS.2.2.2 (CompileOps.fits_of_le (le_ite_else basePC _ _) hPC) hE
      · exact CompileOps.fits_of_le (le_ite_jmp basePC _ _) hPC
      · exact ihT hS.2.2.1 (CompileOps.fits_of_le (le_ite_then basePC _ _) hPC) hT
  | whileLt a b body ihB =>
      simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
      simp only [stmtCodeLen] at hPC
      rcases hins with ((rfl | rfl) | hB) | rfl
      · exact ⟨hS.1, hS.2.1, CompileOps.fits_of_le (Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left 3 _)) basePC) hPC⟩
      · exact CompileOps.fits_of_le (Nat.le_of_eq (Nat.add_assoc basePC _ 3)) hPC
      · exact ihB hS.2.2 (CompileOps.fits_of_le (le_whileLt_body basePC _) hPC) hB
      · exact CompileOps.fits_of_le (Nat.le_add_right _ _) hPC
  | whileNeq a b body ihB =>
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      simp only [stmtCodeLen] at hPC
      rcases hins with (rfl | hB) | rfl
      · exact ⟨hS.1, hS.2.1, CompileOps.fits_of_le (Nat.le_of_eq (Nat.add_assoc basePC _ 2)) hPC⟩
      · exact ihB hS.2.2 (CompileOps.fits_of_le (le_whileNeq_body basePC _) hPC) hB
      · exact CompileOps.fits_of_le (Nat.le_add_right _ _) hPC
  | call fnId frameOff => simp [compileStmt] at hins; subst hins; exact hS
  | bulk op d s l => simp [compileStmt] at hins; subst hins; exact hS
  | yieldAdv => simp [compileStmt] at hins; subst hins; trivial
  | stop kind p l => simp [compileStmt] at hins; subst hins; exact hS
  | rand _ _ | query _ _ _ _ => exact False.elim hS

theorem drvStmtFitsW_compileFunc {w : Nat} {body : Stmt}
    (hS : DrvStmtFitsW w body) (hLen : Fits w (stmtCodeLen body + 1)) :
    ∀ ins ∈ (compileFunc body).toList, instrFitsW w ins := by
  intro ins hins
  simp only [compileFunc, List.mem_append, List.mem_singleton] at hins
  rcases hins with h | rfl
  · exact drvStmtFitsW_compileStmt hS (CompileOps.fits_of_le (by rw [Nat.zero_add]; exact Nat.le_succ _) hLen) ins h
  · trivial

theorem fits_lt32 {w x : Nat} (hw : 64 ≤ w) (hx : x < 2 ^ 32) : Fits w x :=
  CompileOps.fits_of_lt_pow32 hw hx

private theorem stmtFitsW_drvWordsFor {w rLen rWords rTmp : Nat}
    (hw : 64 ≤ w) (hW : Fits w w) (hL : rLen < 2 ^ 32) (hR : rWords < 2 ^ 32) (hT : rTmp < 2 ^ 32) :
    DrvStmtFitsW w (drvWordsForStmt w rLen rWords rTmp) :=
  ⟨⟨fits_lt32 hw hT, CompileOps.fits_of_le (Nat.sub_le _ _) hW⟩,
   ⟨fits_lt32 hw hR, fits_lt32 hw hL, hT⟩,
   ⟨fits_lt32 hw hT, hW⟩,
   ⟨fits_lt32 hw hR, fits_lt32 hw hR, hT⟩⟩

theorem stmtFitsW_drvCopyFromBank0 {w rPtr rLen : Nat}
    (hw : 64 ≤ w) (hW : Fits w w) (hP : rPtr < 2 ^ 32) (hL : rLen < 2 ^ 32) :
    DrvStmtFitsW w (drvCopyFromBank0Stmt w rPtr rLen) :=
  ⟨stmtFitsW_drvWordsFor hw hW hL (by decide) (by decide),
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide)⟩,
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide)⟩,
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide), trivial,
    ⟨fits_lt32 hw (by decide), fits_lt32 hw hP, by decide⟩⟩⟩

theorem stmtFitsW_drvCopyToBank0 {w : Nat} (hw : 64 ≤ w) (hW : Fits w w) :
    DrvStmtFitsW w (drvCopyToBank0Stmt w) :=
  ⟨stmtFitsW_drvWordsFor hw hW (by decide) (by decide) (by decide),
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide)⟩,
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide), trivial,
    ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide), by decide⟩⟩⟩

theorem stmtFitsW_drvDecode {w rBuf rLen : Nat} {rt : WireRTIds} {s : WireSchema}
    (hw : 64 ≤ w) (hRT : rt.fitsW w) (hS : s.fitsW w)
    (hB : rBuf < drvScratch) (hL : rLen < drvScratch)
    (hSc : drvScratch + decScratchRegs s + rtMaxRegs < 2 ^ 32) :
    DrvStmtFitsW w (drvDecodeStmt rt s rBuf rLen) :=
  ⟨⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide)⟩,
   drvStmtFitsW_of_wire (stmtFitsW_compileDecSchema hw hRT s hS hB (by decide) hL (by decide) (by decide) hSc)⟩

theorem stmtFitsW_drvEncode {w capWords : Nat} {rt : WireRTIds} {s : WireSchema}
    (hw : 64 ≤ w) (hRT : rt.fitsW w) (hS : s.fitsW w) (hCap : Fits w capWords)
    (hSc : drvScratch + encScratchRegs s + rtMaxRegs < 2 ^ 32) :
    DrvStmtFitsW w (drvEncodeStmt rt capWords s) :=
  ⟨⟨fits_lt32 hw (by decide), hCap⟩,
   ⟨hRT.1, fits_lt32 hw (by decide)⟩,
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide)⟩,
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide)⟩,
   drvStmtFitsW_of_wire (stmtFitsW_compileEncSchema hw hRT s hS (by decide) (by decide) (by decide) hSc)⟩

theorem stmtFitsW_drvEncodeAns {w capWords : Nat} {rt : WireRTIds} {advQS advAS : WireSchema}
    (hw : 64 ≤ w) (hRT : rt.fitsW w) (hQS : advQS.fitsW w) (hAS : advAS.fitsW w)
    (hCap : Fits w capWords)
    (hScQE : drvScratch + encScratchRegs advQS + rtMaxRegs < 2 ^ 32)
    (hScAE : drvScratch + encScratchRegs advAS + rtMaxRegs < 2 ^ 32) :
    DrvStmtFitsW w (drvEncodeAnsStmt rt capWords advQS advAS) :=
  ⟨⟨fits_lt32 hw (by decide), hCap⟩,
   ⟨hRT.1, fits_lt32 hw (by decide)⟩,
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide)⟩,
   ⟨fits_lt32 hw (by decide), fits_lt32 hw (by decide)⟩,
   drvStmtFitsW_of_wire (stmtFitsW_compileEncSchema hw hRT advQS hQS (by decide) (by decide) (by decide) hScQE),
   drvStmtFitsW_of_wire (stmtFitsW_compileEncSchema hw hRT advAS hAS (by decide) (by decide) (by decide) hScAE)⟩

theorem stmtFitsW_drvLoopAndFinish {w advAMaxBits outMaxBits handleId finishId : Nat}
    {rt : WireRTIds} {advQS advAS outS : WireSchema}
    (hw : 64 ≤ w) (hW : Fits w w) (hRT : rt.fitsW w)
    (hQS : advQS.fitsW w) (hAS : advAS.fitsW w) (hOS : outS.fitsW w)
    (hFitH : Fits w handleId) (hFitF : Fits w finishId)
    (hFitAW : Fits w (wordsFor w advAMaxBits)) (hFitOW : Fits w (wordsFor w outMaxBits))
    (hScQ : drvScratch + decScratchRegs advQS + rtMaxRegs < 2 ^ 32)
    (hScQE : drvScratch + encScratchRegs advQS + rtMaxRegs < 2 ^ 32)
    (hScA : drvScratch + encScratchRegs advAS + rtMaxRegs < 2 ^ 32)
    (hScO : drvScratch + encScratchRegs outS + rtMaxRegs < 2 ^ 32) :
    DrvStmtFitsW w (drvLoopAndFinishStmt rt w advQS advAS outS advAMaxBits outMaxBits handleId finishId) := by
  have hScB : drvScratch + decScratchRegs .bool + rtMaxRegs < 2 ^ 32 := by decide
  have f : ∀ x, x < 2 ^ 32 → Fits w x := fun _ hx => fits_lt32 hw hx
  refine ⟨⟨f _ (by decide), f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide), ?_⟩,
    stmtFitsW_drvCopyFromBank0 hw hW (by decide) (by decide),
    stmtFitsW_drvDecode hw hRT trivial (by decide) (by decide) hScB,
    ⟨f _ (by decide), f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide)⟩,
    ⟨hFitF, f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide)⟩,
    stmtFitsW_drvEncode hw hRT hOS hFitOW hScO,
    ⟨f _ (by decide), f _ (by decide)⟩⟩
  exact ⟨⟨f _ (by decide), f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide)⟩,
    stmtFitsW_drvCopyFromBank0 hw hW (by decide) (by decide),
    stmtFitsW_drvDecode hw hRT hQS (by decide) (by decide) hScQ,
    ⟨f _ (by decide), f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide)⟩,
    ⟨hFitH, f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide), f _ (by decide)⟩,
    stmtFitsW_drvEncodeAns hw hRT hQS hAS hFitAW hScQE hScA,
    stmtFitsW_drvCopyToBank0 hw hW,
    ⟨f _ (by decide), f _ (by decide)⟩,
    ⟨f _ (by decide), f _ (by decide)⟩,
    trivial,
    ⟨f _ (by decide), f _ (by decide)⟩⟩

theorem progFitsW_append {w : Nat} {a b : VMProg}
    (ha : progFitsW w a) (hb : progFitsW w b) : progFitsW w (a ++ b) := by
  intro fnId pc hFn hPC
  by_cases hlt : fnId < a.size
  · have hEq : (a ++ b)[fnId]'hFn = a[fnId]'hlt := Array.getElem_append_left hlt
    simpa [hEq] using ha fnId pc hlt (by simpa [hEq] using hPC)
  · have hge : a.size ≤ fnId := Nat.le_of_not_lt hlt
    have hblt : fnId - a.size < b.size :=
      Nat.sub_lt_left_of_lt_add hge (by rw [Array.size_append] at hFn; exact hFn)
    have hEq : (a ++ b)[fnId]'hFn = b[fnId - a.size]'hblt := Array.getElem_append_right hge
    simpa [hEq] using hb (fnId - a.size) pc hblt (by simpa [hEq] using hPC)

theorem progFitsW_singleton {w : Nat} {fn : VMFunc}
    (h : ∀ ins ∈ fn.toList, instrFitsW w ins) : progFitsW w #[fn] := by
  intro fnId pc hFn hPC
  have h0 : fnId = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hFn)
  subst h0
  exact h _ (Array.mem_toList_iff.mpr (Array.getElem_mem hPC))

theorem progFitsW_pair {w : Nat} {f1 f2 : VMFunc}
    (h1 : ∀ ins ∈ f1.toList, instrFitsW w ins) (h2 : ∀ ins ∈ f2.toList, instrFitsW w ins) :
    progFitsW w #[f1, f2] := by
  intro fnId pc hFn hPC
  have hLt : fnId < 2 := hFn
  match fnId with
  | 0 => exact h1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hPC))
  | 1 => exact h2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hPC))
  | n + 2 => exact False.elim (Nat.not_le_of_gt hLt (Nat.le_add_left 2 n))

theorem le_max5_1 {a b c d e : Nat} : a ≤ max a (max b (max c (max d e))) :=
  Nat.le_max_left _ _
theorem le_max5_2 {a b c d e : Nat} : b ≤ max a (max b (max c (max d e))) :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
theorem le_max5_3 {a b c d e : Nat} : c ≤ max a (max b (max c (max d e))) :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
theorem le_max5_4 {a b c d e : Nat} : d ≤ max a (max b (max c (max d e))) :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
theorem le_max5_5 {a b c d e : Nat} : e ≤ max a (max b (max c (max d e))) :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

theorem drvSc_lt_of_le {a m r B k : Nat} (h : a + (m + r) < B) (hk : k ≤ m) :
    a + k + r < B := by
  rw [Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_right hk r) a) h

theorem drvSc_le_of_le {a m r lo k : Nat} (h : a + m + r ≤ lo) (hk : k ≤ m) :
    a + k + r ≤ lo :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hk a) r) h

theorem drvSc_base_le {a m r lo : Nat} (h : a + m + r ≤ lo) : a ≤ lo :=
  Nat.le_trans (Nat.le_add_right a m) (Nat.le_trans (Nat.le_add_right (a + m) r) h)

private theorem drvSc_succ_le {a m r lo : Nat} (h : a + m + r ≤ lo) (hr : 1 ≤ r) :
    a + 1 ≤ lo :=
  Nat.le_trans (Nat.add_le_add_left hr a)
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right a m) r) h)

theorem drvFp_sc1_le {m r lo : Nat} (h : drvFP + drvScratch + m + r ≤ lo) (hr : 1 ≤ r) :
    drvFP + (drvScratch + 1) ≤ lo := by
  rw [← Nat.add_assoc]; exact drvSc_succ_le h hr

theorem drv_lo_le_max {lo hp k maxAddr : Nat} (hLoHp : lo ≤ hp) (hHpB : hp + k ≤ maxAddr) :
    lo ≤ maxAddr :=
  Nat.le_trans hLoHp (Nat.le_trans (Nat.le_add_right hp k) hHpB)

theorem drv_lo_le_max2 {lo hp k1 k2 maxAddr : Nat} (hLoHp : lo ≤ hp) (hHpB : hp + k1 + k2 ≤ maxAddr) :
    lo ≤ maxAddr :=
  Nat.le_trans hLoHp (Nat.le_trans (Nat.le_add_right hp k1) (Nat.le_trans (Nat.le_add_right _ k2) hHpB))

theorem drv_lo_le_max3 {lo hp k1 k2 k3 maxAddr : Nat} (hLoHp : lo ≤ hp)
    (hHpB : hp + k1 + k2 + k3 ≤ maxAddr) : lo ≤ maxAddr :=
  Nat.le_trans hLoHp (Nat.le_trans (Nat.le_add_right hp k1)
    (Nat.le_trans (Nat.le_add_right _ k2) (Nat.le_trans (Nat.le_add_right _ k3) hHpB)))

theorem fp_reg_le {r B : Nat} (hMax : drvFP + drvScratch ≤ B) (hr : r ≤ drvScratch) :
    drvFP + r ≤ B :=
  Nat.le_trans (Nat.add_le_add_left hr drvFP) hMax

theorem fp_reg_lt {r lo hp : Nat} (hLo : drvFP + drvScratch ≤ lo) (hHp : lo ≤ hp)
    (hr : r < drvScratch) : drvFP + r < hp :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr drvFP) (Nat.le_trans hLo hHp)

theorem fp_reg_ne_of_lo {a r lo : Nat} (hLo : drvFP + drvScratch ≤ lo) (hr : r < drvScratch)
    (ha : lo ≤ a) : a ≠ drvFP + r :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr drvFP) (Nat.le_trans hLo ha))

theorem fp_sc_ne_of_lo {a lo m r : Nat} (hLo : drvFP + drvScratch + m + r ≤ lo)
    (hr : 1 ≤ r) (ha : lo ≤ a) : a ≠ drvFP + drvScratch :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (drvSc_succ_le hLo hr)) ha)

theorem fp_sc1_ne_of_lo {a lo m r : Nat} (hLo : drvFP + drvScratch + m + r ≤ lo)
    (hr : 2 ≤ r) (ha : lo ≤ a) : a ≠ drvFP + (drvScratch + 1) := by
  have h1 : drvFP + (drvScratch + 1) < drvFP + drvScratch + m + r := by
    rw [← Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) hr) _)
      (Nat.add_le_add_right (Nat.le_add_right (drvFP + drvScratch) m) r)
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_trans hLo ha))

private theorem fp_reg_ne_of_lt_or_lo {a r lo : Nat} (hLo : drvFP + drvScratch ≤ lo)
    (hr : r < drvScratch) (ha : a < drvFP ∨ lo ≤ a) : a ≠ drvFP + r :=
  ha.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right drvFP r)))
    (fp_reg_ne_of_lo hLo hr)

private theorem fp_sc_ne_of_lt_or_lo {a lo m r : Nat} (hLo : drvFP + drvScratch + m + r ≤ lo)
    (hr : 1 ≤ r) (ha : a < drvFP ∨ lo ≤ a) : a ≠ drvFP + drvScratch :=
  ha.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right drvFP drvScratch)))
    (fp_sc_ne_of_lo hLo hr)

private theorem fp_sc1_ne_of_lt_or_lo {a lo m r : Nat} (hLo : drvFP + drvScratch + m + r ≤ lo)
    (hr : 2 ≤ r) (ha : a < drvFP ∨ lo ≤ a) : a ≠ drvFP + (drvScratch + 1) :=
  ha.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right drvFP (drvScratch + 1))))
    (fp_sc1_ne_of_lo hLo hr)

theorem nat_le_add_of_sub_le {a b k : Nat} (h : b - a ≤ k) : b ≤ a + k :=
  Nat.sub_le_iff_le_add'.mp h

theorem nat_chain2 {a b c x y : Nat} (h1 : b - a ≤ x) (h2 : c - b ≤ y) :
    c - a ≤ x + y :=
  Nat.sub_le_iff_le_add'.mpr (by
    rw [← Nat.add_assoc]
    exact Nat.le_trans (nat_le_add_of_sub_le h2) (Nat.add_le_add_right (nat_le_add_of_sub_le h1) y))

theorem nat_chain3 {a b c d x y z : Nat}
    (h1 : b - a ≤ x) (h2 : c - b ≤ y) (h3 : d - c ≤ z) :
    d - a ≤ x + y + z :=
  nat_chain2 (nat_chain2 h1 h2) h3

theorem nat_chain3_add {a b c d x y z k : Nat}
    (h1 : b - a ≤ x) (h2 : c - b ≤ y) (h3 : d - c ≤ z) :
    d + k - a ≤ x + y + z + k :=
  Nat.sub_le_iff_le_add'.mpr (by
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (nat_le_add_of_sub_le (nat_chain3 h1 h2 h3)) k)

theorem nat_chain4 {a b c d e w1 w2 w3 w4 : Nat}
    (h1 : b - a ≤ w1) (h2 : c - b ≤ w2) (h3 : d - c ≤ w3) (h4 : e - d ≤ w4) :
    e - a ≤ w1 + w2 + w3 + w4 :=
  nat_chain2 (nat_chain3 h1 h2 h3) h4

theorem nat_fuel_sub1 {sf d1 a b : Nat} (hd1 : d1 ≤ a) (hFuel : a + b ≤ sf) :
    b ≤ sf - d1 :=
  Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_right hd1 b) hFuel)

theorem nat_fuel_sub2 {sf d1 d2 a b c : Nat}
    (hd1 : d1 ≤ a) (hd2 : d2 ≤ b) (hFuel : a + b + c ≤ sf) :
    c ≤ sf - d1 - d2 := by
  rw [Nat.sub_sub]
  exact nat_fuel_sub1 (Nat.add_le_add hd1 hd2) hFuel

theorem nat_fuel_sub3 {sf d1 d2 d3 a b c e : Nat}
    (hd1 : d1 ≤ a) (hd2 : d2 ≤ b) (hd3 : d3 ≤ c) (hFuel : a + b + c + e ≤ sf) :
    e ≤ sf - d1 - d2 - d3 := by
  rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc]
  exact nat_fuel_sub1 (Nat.add_le_add (Nat.add_le_add hd1 hd2) hd3) hFuel

theorem nat_add_le_of_add3 {a b c d m : Nat} (h : a + b + c + d ≤ m) : a + d ≤ m :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right (a + b) c)) d) h

theorem nat_le_of_add4_1 {x a b c d m : Nat} (h : x + (a + b + c + d) ≤ m) : x + a ≤ m :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))) x) h

theorem nat_le_of_add4_12 {x a b c d m : Nat} (h : x + (a + b + c + d) ≤ m) : x + a + b ≤ m := by
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right (a + b) c) (Nat.le_add_right _ d)) x) h

theorem nat_le_of_add4_123 {x y a b c d m : Nat} (hy : y ≤ x + (a + b)) (h : x + (a + b + c + d) ≤ m) :
    y + c ≤ m := by
  have h1 : y + c ≤ x + (a + b + c) := by rw [← Nat.add_assoc x]; exact Nat.add_le_add_right hy c
  exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ d) x) h)

theorem nat_le_of_add4_1234 {x y a b c d m : Nat} (hy : y ≤ x + (a + b + c)) (h : x + (a + b + c + d) ≤ m) :
    y + d ≤ m := by
  have h1 : y + d ≤ x + (a + b + c + d) := by rw [← Nat.add_assoc x]; exact Nat.add_le_add_right hy d
  exact Nat.le_trans h1 h

theorem nat_split_sum_mul {q' iter mult cur tot fin : Nat} (hCur : cur ≤ tot) :
    (iter + mult * cur) + (q' * iter + mult * (tot - cur) + fin) ≤
      (q' + 1) * iter + mult * tot + fin := by
  have h1 : (iter + mult * cur) + (q' * iter + mult * (tot - cur) + fin) =
      (q' * iter + iter) + (mult * cur + mult * (tot - cur)) + fin := by ac_rfl
  rw [h1, ← Nat.succ_mul, ← Nat.mul_add, Nat.add_sub_cancel' hCur]

theorem nat_split_sum_lin {q' iter cur tot fin : Nat} (hCur : cur ≤ tot) :
    (iter + cur) + (q' * iter + (tot - cur) + fin) ≤
      (q' + 1) * iter + tot + fin := by
  have h := nat_split_sum_mul (q' := q') (iter := iter) (mult := 1) (fin := fin) hCur
  simpa only [Nat.one_mul] using h

theorem nat_split_rem_hp {hp0 hp1 q' iter cur tot fin maxA : Nat}
    (hCur : cur ≤ tot) (hStep : hp1 ≤ hp0 + (iter + cur))
    (hB : hp0 + (q' + 1) * iter + tot + fin ≤ maxA) :
    hp1 + q' * iter + (tot - cur) + fin ≤ maxA := by
  have h1 : hp1 + q' * iter + (tot - cur) + fin ≤
      hp0 + ((iter + cur) + (q' * iter + (tot - cur) + fin)) := by
    rw [Nat.add_assoc hp1, Nat.add_assoc hp1, ← Nat.add_assoc hp0]
    exact Nat.add_le_add_right hStep _
  have h2 : hp0 + ((iter + cur) + (q' * iter + (tot - cur) + fin)) ≤
      hp0 + ((q' + 1) * iter + tot + fin) :=
    Nat.add_le_add_left (nat_split_sum_lin hCur) hp0
  rw [Nat.add_assoc hp0, Nat.add_assoc hp0] at hB
  exact Nat.le_trans h1 (Nat.le_trans h2 hB)

theorem nat_split_rem_sf {pre call post q' iter mult cur tot fin sf : Nat}
    (hCur : cur ≤ tot) (hStep : pre + call + post + 3 ≤ iter + mult * cur)
    (hFuel : (q' + 1) * iter + mult * tot + fin ≤ sf) :
    pre + call + post + (1 + (2 + (q' * iter + mult * (tot - cur) + fin))) ≤ sf := by
  have hEq : pre + call + post + (1 + (2 + (q' * iter + mult * (tot - cur) + fin))) =
      (pre + call + post + 3) + (q' * iter + mult * (tot - cur) + fin) := by
    have h3 : (1 : Nat) + 2 = 3 := rfl
    simp only [← Nat.add_assoc, h3]
  rw [hEq]
  exact Nat.le_trans (Nat.add_le_add_right hStep _) (Nat.le_trans (nat_split_sum_mul hCur) hFuel)

theorem nat_sub_eq_succ {q' yf : Nat} (h : q' + 1 ≤ yf) : ∃ yf', yf = yf' + 1 :=
  ⟨yf - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 q') h)).symm⟩

theorem reprArgs1 {w lo hp base : Nat} {mem : Nat → Nat} {a0 : FVal} {arity : Nat}
    (hAr : arity = 1) (h0 : ReprFVal w mem lo hp (mem (base + 0)) a0) :
    ∀ i (hi : i < arity),
      ReprFVal w mem lo hp (mem (base + i)) (([a0] : List FVal)[i]'(by change i < 1; rw [← hAr]; exact hi)) := by
  subst hAr; intro i hi
  cases i with
  | zero => exact h0
  | succ j => exact False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ hi))

theorem reprArgs2 {w lo hp base : Nat} {mem : Nat → Nat} {a0 a1 : FVal} {arity : Nat}
    (hAr : arity = 2)
    (h0 : ReprFVal w mem lo hp (mem (base + 0)) a0)
    (h1 : ReprFVal w mem lo hp (mem (base + 1)) a1) :
    ∀ i (hi : i < arity),
      ReprFVal w mem lo hp (mem (base + i)) (([a0, a1] : List FVal)[i]'(by change i < 2; rw [← hAr]; exact hi)) := by
  subst hAr; intro i hi
  cases i with
  | zero => exact h0
  | succ j =>
      cases j with
      | zero => exact h1
      | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))

theorem nat_cons_split_bound {a b c d e f x1 x2 x3 k cur rem tot : Nat}
    (h1 : b - a ≤ x1) (h2 : c - b ≤ x2) (h3 : d - c ≤ x3) (h4 : e = d + k)
    (hCur : x1 + x2 + x3 + k ≤ cur) (hRec : f - e ≤ rem) (hTot : cur + rem ≤ tot) :
    f - a ≤ tot :=
  Nat.le_trans (nat_chain2 (Nat.le_trans (h4 ▸ nat_chain3_add h1 h2 h3) hCur) hRec) hTot

theorem nat_cons_split_bound0 {a b c d e f x1 x2 x3 cur rem tot : Nat}
    (h1 : b - a ≤ x1) (h2 : c - b ≤ x2) (h3 : d - c ≤ x3) (h4 : e = d)
    (hCur : x1 + x2 + x3 ≤ cur) (hRec : f - e ≤ rem) (hTot : cur + rem ≤ tot) :
    f - a ≤ tot :=
  nat_cons_split_bound (k := 0) h1 h2 h3 (by rw [Nat.add_zero]; exact h4)
    (by rw [Nat.add_zero]; exact hCur) hRec hTot

theorem nat_cons_split_q {a b c d e f curQ remQ totQ : Nat}
    (h0 : b = a) (h1 : c - b ≤ curQ) (h2 : d = c) (h3 : e = d) (hRec : f - e ≤ remQ)
    (hTot : curQ + remQ ≤ totQ) :
    f - a ≤ totQ :=
  Nat.le_trans (nat_chain2 (by rw [h3, h2, ← h0]; exact h1) hRec) hTot

theorem nat_sub_sub_chain {f a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    f - (b - a) - (c - b) = f - (c - a) := by
  rw [Nat.sub_sub, Nat.add_comm, Nat.sub_add_sub_cancel h2 h1]

private theorem nat_chain_le_of_sub {f a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c)
    (hLe1 : b - a ≤ f) (hLe2 : c - b ≤ f - (b - a)) : c - a ≤ f := by
  have h := Nat.add_le_of_le_sub hLe1 hLe2
  rwa [Nat.sub_add_sub_cancel h2 h1] at h

/-! ## Section 2: Coupling on `specAnsAt`, `VMRunSafe` Bridges & Patched-Call Bridge -/

private noncomputable def liftAnsAtImpl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) :
    QueryImpl (unifSpec + specAnsAt W ansBW) (OracleComp (unifSpec + W)) where
  toFun
  | .inl u => query (spec := unifSpec + W) (.inl u)
  | .inr q => do
      let a ← query (spec := unifSpec + W) (.inr q)
      pure (if h : ShortAnsAt W ansBW q a then ⟨a, h⟩
            else ⟨(hNE q).choose, (hNE q).choose_spec⟩)

private theorem simulateQ_restrictAnsAt_liftAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    {α : Type} (c : OracleComp (unifSpec + specAnsAt W ansBW) α) :
    simulateQ (restrictAnsAt (spec := W) ansBW) (simulateQ (liftAnsAtImpl ansBW hNE) c) = c := by
  induction c using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_bind]
      have hQ : simulateQ (restrictAnsAt (spec := W) ansBW)
          (simulateQ (liftAnsAtImpl ansBW hNE) (liftM (OracleSpec.query t))) =
          liftM (OracleSpec.query t) := by
        cases t with
        | inl u =>
            rw [simulateQ_spec_query]
            dsimp only [liftAnsAtImpl]
            rw [simulateQ_HasQuery_query]
            dsimp only [restrictAnsAt]
            rw [HasQuery.instOfMonadLift_query]
        | inr q =>
            rw [simulateQ_spec_query]
            dsimp only [liftAnsAtImpl]
            rw [simulateQ_bind, simulateQ_HasQuery_query]
            dsimp only [restrictAnsAt]
            rw [bind_map_left, HasQuery.instOfMonadLift_query]
            trans (liftM (OracleSpec.query (Sum.inr q)) >>= pure)
            · congr 1; funext ⟨a, ha⟩
              simp only [simulateQ_pure, dite_eq_left ha]
            · exact bind_pure _
      rw [hQ]
      congr 1; funext x; exact ih x

@[expose] def CoupledR {ι : Type} {W : OracleSpec ι} {α β : Type}
    (m₁ : OracleComp (unifSpec + W) α) (m₂ : OracleComp (unifSpec + W) β) (R : α → β → Prop) : Prop :=
  ∃ c : OracleComp (unifSpec + W) (α × β),
    m₁ = Prod.fst <$> c ∧ m₂ = Prod.snd <$> c ∧ ∀ p ∈ support c, R p.1 p.2

private theorem coupledR_of_coupledOnAns {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBW : W.Domain → Nat} {α β : Type}
    {m₁ : OracleComp (unifSpec + W) α} {m₂ : OracleComp (unifSpec + W) β} {R : α → β → Prop}
    (h : CoupledOnAns ansBW m₁ m₂ R) :
    CoupledR (simulateQ (restrictAnsAt (spec := W) ansBW) m₁)
             (simulateQ (restrictAnsAt (spec := W) ansBW) m₂) R := by
  rcases h with ⟨c, h1, h2, hR⟩
  refine ⟨simulateQ (restrictAnsAt (spec := W) ansBW) c, ?_, ?_, hR⟩
  · rw [← simulateQ_map]; exact h1
  · rw [← simulateQ_map]; exact h2

theorem coupledR_weaken {ι : Type} {W : OracleSpec ι} {α β : Type}
    {m₁ : OracleComp (unifSpec + W) α} {m₂ : OracleComp (unifSpec + W) β} {R S : α → β → Prop}
    (h : CoupledR m₁ m₂ R) (hRS : ∀ a b, R a b → S a b) : CoupledR m₁ m₂ S := by
  rcases h with ⟨c, h1, h2, hR⟩
  exact ⟨c, h1, h2, fun p hp => hRS p.1 p.2 (hR p hp)⟩

theorem coupledR_bind {ι : Type} {W : OracleSpec ι} {α₁ β₁ α₂ β₂ : Type}
    {m₁ : OracleComp (unifSpec + W) α₁} {m₂ : OracleComp (unifSpec + W) β₁}
    {f₁ : α₁ → OracleComp (unifSpec + W) α₂} {f₂ : β₁ → OracleComp (unifSpec + W) β₂}
    {R : α₁ → β₁ → Prop} {S : α₂ → β₂ → Prop}
    (hm : CoupledR m₁ m₂ R) (hf : ∀ a b, R a b → CoupledR (f₁ a) (f₂ b) S) :
    CoupledR (m₁ >>= f₁) (m₂ >>= f₂) S := by
  classical
  rcases hm with ⟨c, h1, h2, hR⟩
  let g : α₁ × β₁ → OracleComp (unifSpec + W) (α₂ × β₂) := fun p =>
    if h : R p.1 p.2 then (hf p.1 p.2 h).choose else (do let x ← f₁ p.1; let y ← f₂ p.2; pure (x, y))
  refine ⟨c >>= g, ?_, ?_, ?_⟩
  · rw [h1, map_eq_bind_pure_comp, bind_assoc, map_eq_bind_pure_comp, bind_assoc]
    apply Soundness1.bind_congr_support
    intro p hp
    simp only [pure_bind, Function.comp_apply, g, hR p hp, ↓reduceDIte]
    rw [← map_eq_bind_pure_comp]
    exact (hf p.1 p.2 (hR p hp)).choose_spec.1
  · rw [h2, map_eq_bind_pure_comp, bind_assoc, map_eq_bind_pure_comp, bind_assoc]
    apply Soundness1.bind_congr_support
    intro p hp
    simp only [pure_bind, Function.comp_apply, g, hR p hp, ↓reduceDIte]
    rw [← map_eq_bind_pure_comp]
    exact (hf p.1 p.2 (hR p hp)).choose_spec.2.1
  · intro q hq
    rw [mem_support_bind_iff] at hq
    rcases hq with ⟨p, hp, hqp⟩
    simp only [g, hR p hp, ↓reduceDIte] at hqp
    exact (hf p.1 p.2 (hR p hp)).choose_spec.2.2 q hqp

/-- Free-monad pullback of `CoupledR` along a pure map on the left computation. -/
private theorem coupledR_pullback_left {ι : Type} {W : OracleSpec ι} {α β γ : Type}
    {m₁ : OracleComp (unifSpec + W) α} {m₂ : OracleComp (unifSpec + W) β}
    {f : α → γ} {R : γ → β → Prop}
    (h : CoupledR (f <$> m₁) m₂ R) :
    CoupledR m₁ m₂ (fun a b => a ∈ support m₁ ∧ R (f a) b) := by
  classical
  rcases h with ⟨c, h1, h2, hR⟩
  have hAux : ∀ {m₁ : OracleComp (unifSpec + W) α} {c : OracleComp (unifSpec + W) (γ × β)},
      f <$> m₁ = Prod.fst <$> c →
      ∃ c' : OracleComp (unifSpec + W) (α × β),
        m₁ = Prod.fst <$> c' ∧ Prod.snd <$> c = Prod.snd <$> c' ∧
        ∀ p ∈ support c', p.1 ∈ support m₁ ∧ (f p.1, p.2) ∈ support c := by
    intro m₁
    induction m₁ using OracleComp.inductionOn with
    | pure a =>
        intro c hc
        cases c with
        | pure p =>
            simp only [map_pure] at hc
            injection hc with hc
            refine ⟨pure (a, p.2), by simp, by simp, fun q hq => ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq
            exact ⟨by simp, by simp [hc]⟩
        | queryBind t k =>
            simp only [map_eq_bind_pure_comp] at hc
            cases hc
    | query_bind t k₁ ih =>
        intro c hc
        cases c with
        | pure p =>
            simp only [map_eq_bind_pure_comp, bind_assoc] at hc
            cases hc
        | queryBind t' k₂ =>
            have htEq : t = t' := by
              simp only [map_eq_bind_pure_comp, bind_assoc] at hc
              injection hc
            subst htEq
            have hQB : OracleComp.queryBind t k₂ = query t >>= k₂ := rfl
            rw [hQB] at hc ⊢
            have hkEq : ∀ x, f <$> k₁ x = Prod.fst <$> k₂ x := by
              intro x
              simp only [map_eq_bind_pure_comp, bind_assoc] at hc
              have hFun : (fun y => k₁ y >>= pure ∘ f) = (fun y => k₂ y >>= pure ∘ Prod.fst) := by
                injection hc
              simpa [map_eq_bind_pure_comp] using congrFun hFun x
            let k' := fun x => (ih x (hkEq x)).choose
            refine ⟨query t >>= k', ?_, ?_, ?_⟩
            · simp only [map_eq_bind_pure_comp, bind_assoc]
              congr 1; funext x
              have h1x := (ih x (hkEq x)).choose_spec.1
              rw [map_eq_bind_pure_comp] at h1x
              exact h1x
            · simp only [map_eq_bind_pure_comp, bind_assoc]
              congr 1; funext x
              have h2x := (ih x (hkEq x)).choose_spec.2.1
              have hL : Prod.snd <$> k₂ x = k₂ x >>= pure ∘ Prod.snd := by rw [map_eq_bind_pure_comp]
              have hR : Prod.snd <$> k' x = k' x >>= pure ∘ Prod.snd := by rw [map_eq_bind_pure_comp]
              exact hL.symm.trans (h2x.trans hR)
            · intro p hp
              rw [mem_support_bind_iff] at hp
              rcases hp with ⟨x, hx, hpx⟩
              have hSpec := (ih x (hkEq x)).choose_spec.2.2 p hpx
              exact ⟨by rw [mem_support_bind_iff]; exact ⟨x, hx, hSpec.1⟩,
                     by rw [mem_support_bind_iff]; exact ⟨x, hx, hSpec.2⟩⟩
  rcases hAux h1 with ⟨c', hc1, hc2, hcSup⟩
  exact ⟨c', hc1, h2.trans hc2, fun p hp =>
    let hS := hcSup p hp
    ⟨hS.1, hR (f p.1, p.2) hS.2⟩⟩

section VMRunSafeBridges
open scoped Soundness1

private theorem localStepSafe_to_vmStepSafe {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase maxAddr maxCallDepth maxAnsWords : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {st : VMState} {ins : VMInstr}
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog) (hProgFit : progFitsW w prog)
    (hFitMax : Fits w (vmBase + layout.frameBase + maxAddr))
    (hStackCap : 3 * maxCallDepth ≤ layout.frameBase - layout.callStackBase)
    (hFetch : fetchInstr prog st.curFn st.pc = some ins)
    (hSafe : LocalStepSafe (W := specAnsAt W ansBW) w maxAddr maxCallDepth maxAnsWords st ins) :
    VMStepSafe (W := specAnsAt W ansBW) w vmBase layout prog st maxAnsWords ins := by
  rcases hSafe with ⟨hFp, hCS, hIns⟩
  have fitOf : ∀ x, x ≤ maxAddr → Fits w (vmBase + layout.frameBase + x) :=
    fun x hx => CompileOps.fits_of_le (Nat.add_le_add_left hx _) hFitMax
  have fitRaw : ∀ x, x ≤ maxAddr → Fits w x :=
    fun x hx => CompileOps.fits_of_le (Nat.le_trans hx (Nat.le_add_left _ _)) hFitMax
  refine ⟨hw64, hWF, hProgFit, hFetch, fitOf 0 (Nat.zero_le _), fitOf st.fp hFp,
    Nat.le_trans (Nat.mul_le_mul_left 3 hCS) hStackCap, ?_⟩
  cases ins with
  | const d imm =>
      dsimp only [LocalInstrSafe, VMInstrSafe] at hIns ⊢
      rw [Nat.add_assoc]; exact fitOf _ hIns
  | mov d s =>
      rcases hIns with ⟨h1, h2⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2⟩
  | bin op d a b =>
      rcases hIns with ⟨h1, h2, h3, h4⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2,
             by rw [Nat.add_assoc]; exact fitOf _ h3, h4⟩
  | load d base off =>
      rcases hIns with ⟨h1, h2, h3⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2, fitOf _ h3⟩
  | store base off val =>
      rcases hIns with ⟨h1, h2, h3⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2, fitOf _ h3⟩
  | alloc d nReg =>
      rcases hIns with ⟨h1, h2, h3⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2, fitRaw _ h3⟩
  | jmp tgt => trivial
  | brEq a b tgt =>
      rcases hIns with ⟨h1, h2⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2⟩
  | brLt a b tgt =>
      rcases hIns with ⟨h1, h2⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2⟩
  | call fnId frameOff =>
      rcases hIns with ⟨h1, h2⟩
      exact ⟨Nat.le_trans (Nat.mul_le_mul_left 3 h1) hStackCap, fitRaw _ h2⟩
  | ret =>
      rcases hIns with ⟨h1, h2⟩
      exact ⟨h1, Nat.le_trans (Nat.mul_le_mul_left 3 h2) hStackCap⟩
  | rand d boundReg =>
      rcases hIns with ⟨h1, h2, h3⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2, h3⟩
  | query p l o ol =>
      rcases hIns with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2,
              by rw [Nat.add_assoc]; exact fitOf _ h3, by rw [Nat.add_assoc]; exact fitOf _ h4,
              by rw [Nat.add_assoc]; exact fitOf _ h5, fitOf _ h6, fun q rest ans hDec => ?_⟩
      rcases h7 q rest ans hDec with ⟨hP1, hP2⟩
      exact ⟨hP1, fun _ => by rw [Nat.add_assoc]; exact fitOf _ hP2⟩
  | yieldAdv =>
      dsimp only [LocalInstrSafe, VMInstrSafe] at hIns ⊢
      rw [Nat.add_assoc]; exact fitOf _ hIns
  | bulk op d s l =>
      rcases hIns with ⟨h1, h2, h3, h4⟩
      refine ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2,
              by rw [Nat.add_assoc]; exact fitOf _ h3, ?_⟩
      cases op with
      | memcpy | memEq | memLt =>
          exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h4.1, by rw [Nat.add_assoc]; exact fitOf _ h4.2⟩
      | copyFromBank0 | copyToBank0 => exact False.elim h4
  | stop kind p l =>
      rcases hIns with ⟨h1, h2, h3⟩
      exact ⟨by rw [Nat.add_assoc]; exact fitOf _ h1, by rw [Nat.add_assoc]; exact fitOf _ h2, fitOf _ h3⟩

private theorem vmStep_running_steps {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} {st st' : VMState}
    (h : some (.running st') ∈ support (vmStep (W := W) w prog st)) :
    st'.steps = st.steps + 1 := by
  unfold vmStep at h
  cases hF : fetchInstr prog st.curFn st.pc with
  | none => simp [hF] at h
  | some ins =>
      rw [hF] at h
      dsimp only at h
      cases ins with
      | const _ _ | bin _ _ _ _ =>
          dsimp only at h
          split at h
          · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq,
              VMResult.running.injEq] at h
            rw [h]
          · simp at h
      | mov _ _ | load _ _ _ | store _ _ _ | alloc _ _ | jmp _ | brEq _ _ _ | brLt _ _ _ =>
          dsimp only at h
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq,
            VMResult.running.injEq] at h
          rw [h]
      | call _ _ =>
          dsimp only [vmCallEnter] at h
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq,
            VMResult.running.injEq] at h
          rw [h]
      | bulk op _ _ _ =>
          dsimp only at h
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq,
            VMResult.running.injEq] at h
          rw [h]; cases op <;> rfl
      | ret =>
          dsimp only at h
          cases hCS : st.callStack with
          | nil => simp [hCS] at h
          | cons fr rest =>
              rcases fr with ⟨a, b, c⟩
              simp only [hCS, support_pure, Set.mem_singleton_iff, Option.some.injEq,
                VMResult.running.injEq] at h
              rw [h]
      | rand d b =>
          dsimp only at h
          simp only [mem_support_bind_iff] at h
          rcases h with ⟨v, _, hv⟩
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq,
            VMResult.running.injEq] at hv
          rw [hv]
      | query p l o ol =>
          dsimp only at h
          simp only [mem_support_bind_iff] at h
          rcases h with ⟨r, hr, hEq⟩
          cases r with
          | none => simp at hEq
          | some st1 =>
              simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Option.some.injEq,
                VMResult.running.injEq] at hEq
              subst hEq
              unfold ISA.vmQueryStep at hr
              dsimp only at hr
              split at hr
              · split at hr
                · simp at hr
                · simp only [mem_support_bind_iff] at hr
                  rcases hr with ⟨ans, _, hans⟩
                  split at hans
                  · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hans
                    rw [hans]
                  · simp at hans
              · simp at hr
      | yieldAdv => dsimp only at h; simp at h
      | stop kind _ _ => dsimp only at h; cases kind <;> simp at h

private theorem vmRunSafe_step_det {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase maxAnsWords : Nat} {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {st st' : VMState} {ins : VMInstr}
    (hSafe : VMStepSafe (W := specAnsAt W ansBW) w vmBase layout prog st maxAnsWords ins)
    (hStep : vmStep (W := specAnsAt W ansBW) w prog st = pure (some (.running st')))
    {fuel : Nat}
    (hCont : 1 ≤ fuel → VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords (fuel - 1) st') :
    VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords fuel st := by
  cases fuel with
  | zero => trivial
  | succ f =>
      refine ⟨ins, hSafe, fun r? hr? => ?_⟩
      rw [hStep] at hr?; simp only [support_pure, Set.mem_singleton_iff] at hr?; subst hr?
      exact hCont (Nat.succ_pos _)

private theorem vmRunSafe_of_pureStepsSafe {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase maxAddr maxCallDepth maxAnsWords k : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {st0 st1 : VMState}
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog) (hProgFit : progFitsW w prog)
    (hFitMax : Fits w (vmBase + layout.frameBase + maxAddr))
    (hStackCap : 3 * maxCallDepth ≤ layout.frameBase - layout.callStackBase)
    (hPure : PureStepsSafe w (fbaOf w maxAddr) (3 * maxCallDepth) prog k st0 st1)
    {fuel : Nat}
    (hCont : k ≤ fuel → VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords (fuel - k) st1) :
    VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords fuel st0 := by
  have hFba : vmBase + layout.frameBase ≤ fbaOf w maxAddr :=
    Nat.le_sub_of_add_le (Nat.le_sub_one_of_lt hFitMax)
  let S : WireCodec.SafeOracle (specAnsAt W ansBW) w (fbaOf w maxAddr) (3 * maxCallDepth) prog :=
    { Safe := VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords
      hZero := fun _ => trivial
      hStep := fun f st ins st' hFetch hFP hCS hIns hStep hNext => by
        have fitOf : ∀ x, Fits w (fbaOf w maxAddr + x) → Fits w (vmBase + layout.frameBase + x) :=
          fun x hx => CompileOps.fits_of_le (Nat.add_le_add_right hFba x) hx
        have fitOf2 : ∀ a b, Fits w (fbaOf w maxAddr + a + b) → Fits w (vmBase + layout.frameBase + a + b) :=
          fun a b hx => CompileOps.fits_of_le (Nat.add_le_add_right (Nat.add_le_add_right hFba a) b) hx
        have hVMS : VMStepSafe (W := specAnsAt W ansBW) w vmBase layout prog st maxAnsWords ins := by
          refine ⟨hw64, hWF, hProgFit, hFetch,
            CompileOps.fits_of_le (Nat.le_add_right _ _) hFitMax, fitOf st.fp hFP,
            Nat.le_trans hCS hStackCap, ?_⟩
          cases ins with
          | const d _ => dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢; exact fitOf2 _ _ hIns
          | mov d s =>
              dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢
              exact ⟨fitOf2 _ _ hIns.1, fitOf2 _ _ hIns.2⟩
          | bin op d a b =>
              dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢
              exact ⟨fitOf2 _ _ hIns.1, fitOf2 _ _ hIns.2.1, fitOf2 _ _ hIns.2.2.1, hIns.2.2.2⟩
          | load d base off =>
              dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢
              exact ⟨fitOf2 _ _ hIns.1, fitOf2 _ _ hIns.2.1, fitOf _ hIns.2.2⟩
          | store base off val =>
              dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢
              exact ⟨fitOf2 _ _ hIns.1, fitOf2 _ _ hIns.2.1, fitOf _ hIns.2.2⟩
          | alloc d nReg =>
              dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢
              exact ⟨fitOf2 _ _ hIns.1, fitOf2 _ _ hIns.2.1, hIns.2.2⟩
          | jmp _ => trivial
          | brEq _ _ _ | brLt _ _ _ =>
              dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢
              exact ⟨fitOf2 _ _ hIns.1, fitOf2 _ _ hIns.2⟩
          | call _ _ => dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢; exact ⟨Nat.le_trans hIns.1 hStackCap, hIns.2⟩
          | ret => dsimp only [PureInstrSafe, VMInstrSafe] at hIns ⊢; exact ⟨hIns.1, Nat.le_trans hIns.2 hStackCap⟩
          | rand _ _ | query _ _ _ _ | yieldAdv | bulk _ _ _ _ | stop _ _ _ => exact False.elim hIns
        refine ⟨ins, hVMS, fun r? hr? => ?_⟩
        rw [hStep] at hr?
        simp only [support_pure, Set.mem_singleton_iff] at hr?
        subst hr?
        exact hNext }
  exact PureStepsSafe.safe_cps S hPure fuel hCont

/-- Patched-program bridge: given a `FunVM` call at `(drvFn, callPC)` whose return site is
    `stopPC := callPC + 1`, lifts `RunSafeOn ... LocalStepSafe` on the patched program
    (replacing `(drvFn, stopPC)` with `.yieldAdv`) into `CoreLink.VMRunSafe` on the real `prog`
    for ANY `runFuel`, seamlessly handing off to `hCont` at `(drvFn, stopPC)`. -/
private def SameExecState (st1 st2 : VMState) : Prop :=
  st1.curFn = st2.curFn ∧ st1.pc = st2.pc ∧ st1.fp = st2.fp ∧ st1.hp = st2.hp ∧
  st1.mem = st2.mem ∧ st1.callStack = st2.callStack ∧ st1.bank0 = st2.bank0

private theorem vmStep_sameExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} {st1 st2 : VMState} (hEq : SameExecState st1 st2) :
    ∀ {r1? : Option VMResult}, r1? ∈ support (vmStep (W := W) w prog st1) →
      ∃ r2? ∈ support (vmStep (W := W) w prog st2),
        match r1?, r2? with
        | none, none => True
        | some (.running a), some (.running b) => SameExecState a b
        | some (.yielded a), some (.yielded b) => a.fp = b.fp ∧ a.callStack = b.callStack
        | some (.halted _ p1 l1), some (.halted _ p2 l2) => p1 = p2 ∧ l1 = l2
        | some (.paused _ p1 l1), some (.paused _ p2 l2) => p1 = p2 ∧ l1 = l2
        | _, _ => False := by
  rcases hEq with ⟨hFn, hPC, hFp, hHp, hMem, hCS, hB0⟩
  have hReg : ∀ r, st1.reg r = st2.reg r := fun r => by simp [VMState.reg, hFp, hMem]
  intro r1? hr1
  unfold vmStep at hr1 ⊢
  rw [← hFn, ← hPC]
  cases hF : fetchInstr prog st1.curFn st1.pc with
  | none =>
      rw [hF] at hr1; simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
      exact ⟨none, by simp, trivial⟩
  | some ins =>
      rw [hF] at hr1
      dsimp only at hr1 ⊢
      cases ins with
      | const d imm =>
          dsimp only at hr1 ⊢
          by_cases hFit : Fits w imm
          · simp only [hFit, ↓reduceIte] at hr1 ⊢
            simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
            refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
            simp [SameExecState, VMState.setReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
          · simp only [hFit, ↓reduceIte] at hr1 ⊢
            simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
            exact ⟨none, by simp, trivial⟩
      | mov d s =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          simp [SameExecState, VMState.setReg, hReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | bin op d a b =>
          dsimp only at hr1 ⊢
          rw [← hReg a, ← hReg b]
          by_cases hFit : Fits w (op.eval (st1.reg a) (st1.reg b))
          · simp only [hFit, ↓reduceIte] at hr1 ⊢
            simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
            refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
            simp [SameExecState, VMState.setReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
          · simp only [hFit, ↓reduceIte] at hr1 ⊢
            simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
            exact ⟨none, by simp, trivial⟩
      | load d base off =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          simp [SameExecState, VMState.setReg, hReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | store base off val =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          simp [SameExecState, VMState.writeMem, hReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | alloc d nReg =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          simp [SameExecState, VMState.setReg, hReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | jmp tgt =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          simp [SameExecState, hFn, hFp, hHp, hMem, hCS, hB0]
      | brEq a b tgt =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          simp [SameExecState, hReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | brLt a b tgt =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          simp [SameExecState, hReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | call fnId frameOff =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          simp [SameExecState, vmCallEnter, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | ret =>
          dsimp only at hr1 ⊢
          rw [← hCS]
          cases hC : st1.callStack with
          | nil =>
              rw [hC] at hr1; simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
              exact ⟨none, by simp, trivial⟩
          | cons fr rest =>
              rcases fr with ⟨rf, rp, ofp⟩
              rw [hC] at hr1; simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
              refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
              simp [SameExecState, hHp, hMem, hB0]
      | rand d boundReg =>
          dsimp only at hr1 ⊢
          simp only [mem_support_bind_iff] at hr1
          rcases hr1 with ⟨v, _, hv⟩
          simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
          refine ⟨some (.running { st2.setReg d v.val with pc := st2.pc + 1, steps := st2.steps + 1 }), ?_, ?_⟩
          · rw [← hReg boundReg, mem_support_bind_iff]
            exact ⟨v, by simp, by rw [support_pure, hPC]; exact Set.mem_singleton _⟩
          · simp [SameExecState, VMState.setReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | query p l o ol =>
          dsimp only at hr1 ⊢
          let adj : VMState → VMState := fun s =>
            { s with
                advSite := st2.advSite
                qPtr := st2.qPtr
                qLen := st2.qLen
                outPtr := st2.outPtr
                outLen := st2.outLen
                steps := st2.steps + 1
                bulkWords := st2.bulkWords + wordsFor w (st2.reg l)
                queries := st2.queries + 1 }
          have hQEq : ISA.vmQueryStep (W := W) w p l o ol st2 =
              (Option.map adj) <$> ISA.vmQueryStep (W := W) w p l o ol st1 := by
            unfold ISA.vmQueryStep
            simp only [hReg, hMem, hFp, hFn, hPC, hHp, hCS, hB0, adj]
            split
            · split
              · simp
              · simp only [map_eq_bind_pure_comp, bind_assoc]
                congr 1; funext ans; split <;> simp
            · simp
          rw [hQEq]
          simp only [mem_support_bind_iff] at hr1
          rcases hr1 with ⟨r, hr, hEqR⟩
          simp only [support_pure, Set.mem_singleton_iff] at hEqR; subst hEqR
          refine ⟨Option.map VMResult.running (Option.map adj r), ?_, ?_⟩
          · rw [mem_support_bind_iff]
            exact ⟨_, by rw [support_map]; exact ⟨r, hr, rfl⟩, by simp⟩
          · cases r <;> simp [SameExecState, adj]
      | yieldAdv =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          exact ⟨hFp, hCS⟩
      | bulk op d s l =>
          dsimp only at hr1 ⊢
          simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
          refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
          cases op <;> simp [SameExecState, vmBulkState, VMState.setReg, hReg, hFn, hPC, hFp, hHp, hMem, hCS, hB0]
      | stop kind p l =>
          dsimp only at hr1 ⊢
          cases kind with
          | halt =>
              dsimp only at hr1 ⊢
              simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
              refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
              exact ⟨hReg p, hReg l⟩
          | pause =>
              dsimp only at hr1 ⊢
              simp only [support_pure, Set.mem_singleton_iff] at hr1; subst hr1
              refine ⟨_, by rw [support_pure]; exact Set.mem_singleton _, ?_⟩
              exact ⟨hReg p, hReg l⟩

private theorem vmRunSafe_of_sameExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase maxAnsWords : Nat} {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat} :
    ∀ {fuel : Nat} {st1 st2 : VMState}, SameExecState st1 st2 →
      VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords fuel st2 →
      VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords fuel st1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; trivial
  | succ f ih =>
      intro st1 st2 hEq hS2
      rcases hS2 with ⟨ins, hV2, hNext2⟩
      have hReg : ∀ r, st1.reg r = st2.reg r := fun r => by simp [VMState.reg, hEq.2.2.1, hEq.2.2.2.2.1]
      have hV1 : VMStepSafe (W := specAnsAt W ansBW) w vmBase layout prog st1 maxAnsWords ins := by
        refine ⟨hV2.hw64, hV2.hWF, hV2.hProgFit, by rw [hEq.1, hEq.2.1]; exact hV2.hFetch,
          hV2.hFitFrame, by rw [hEq.2.2.1]; exact hV2.hFitFP, by rw [hEq.2.2.2.2.2.1]; exact hV2.hStackCap, ?_⟩
        have hI := hV2.hInsSafe
        cases ins <;> simp only [VMInstrSafe, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1,
          hEq.2.2.2.2.2.1, hReg] at hI ⊢ <;> exact hI
      refine ⟨ins, hV1, fun r1? hr1 => ?_⟩
      rcases vmStep_sameExec hEq hr1 with ⟨r2?, hr2, hRel⟩
      have hN := hNext2 r2? hr2
      cases r1? with
      | none => trivial
      | some res1 =>
          cases r2? with
          | none => cases res1 <;> exact False.elim hRel
          | some res2 =>
              cases res1 with
              | running a =>
                  cases res2 with
                  | running b => exact ih hRel hN
                  | _ => exact False.elim hRel
              | yielded a =>
                  cases res2 with
                  | yielded b => exact ⟨hRel.1 ▸ hN.1, hRel.2 ▸ hN.2⟩
                  | _ => exact False.elim hRel
              | halted _ p1 l1 =>
                  cases res2 with
                  | halted _ p2 l2 => exact hRel.1 ▸ hRel.2 ▸ hN
                  | _ => exact False.elim hRel
              | paused _ p1 l1 =>
                  cases res2 with
                  | paused _ p2 l2 => exact hRel.1 ▸ hRel.2 ▸ hN
                  | _ => exact False.elim hRel

private theorem vmStep_yielded_steps {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} {st stY : VMState}
    (h : some (.yielded stY) ∈ support (vmStep (W := W) w prog st)) :
    stY.steps = st.steps + 1 := by
  unfold vmStep at h
  cases hF : fetchInstr prog st.curFn st.pc with
  | none => simp [hF] at h
  | some ins =>
      rw [hF] at h
      cases ins with
      | yieldAdv =>
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, VMResult.yielded.injEq] at h
          rw [h]
      | const _ _ | bin _ _ _ _ => dsimp only at h; split at h <;> simp at h
      | mov _ _ | load _ _ _ | store _ _ _ | alloc _ _ | jmp _ | brEq _ _ _ | brLt _ _ _
      | call _ _ | bulk _ _ _ _ => simp at h
      | ret => cases hC : st.callStack <;> simp [hC] at h
      | rand _ _ =>
          simp only [mem_support_bind_iff] at h
          rcases h with ⟨_, _, h⟩; simp at h
      | query _ _ _ _ =>
          simp only [mem_support_bind_iff] at h
          rcases h with ⟨r, _, h⟩; cases r <;> simp at h
      | stop kind _ _ => cases kind <;> simp at h

private theorem vmRun_yielded_steps_gt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} :
    ∀ {fuel : Nat} {st stY : VMState},
      some (.yielded stY) ∈ support (vmRun (W := W) w prog fuel st) → st.steps < stY.steps := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [vmRun] at h
  | succ f ih =>
      intro st stY h
      simp only [vmRun, mem_support_bind_iff] at h
      rcases h with ⟨r?, hr?, hCont⟩
      cases r? with
      | none => simp at hCont
      | some res =>
          cases res with
          | running st' =>
              exact Nat.lt_trans (vmStep_running_steps hr? ▸ Nat.lt_succ_self st.steps) (ih hCont)
          | yielded st1 =>
              simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq,
                VMResult.yielded.injEq] at hCont
              subst hCont
              exact vmStep_yielded_steps hr? ▸ Nat.lt_succ_self st.steps
          | halted _ _ _ => simp at hCont
          | paused _ _ _ => simp at hCont

private theorem vmRunSafe_of_patched_local {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase maxAddr maxCallDepth maxAnsWords drvFn stopPC : Nat}
    {layout : VMLayout} {prog prog' : VMProg} {ansBW : W.Domain → Nat}
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog) (hProgFit : progFitsW w prog)
    (hFitMax : Fits w (vmBase + layout.frameBase + maxAddr))
    (hStackCap : 3 * maxCallDepth ≤ layout.frameBase - layout.callStackBase)
    (hAgree : ∀ f pc, ¬(f = drvFn ∧ pc = stopPC) → fetchInstr prog' f pc = fetchInstr prog f pc)
    (hStop : fetchInstr prog' drvFn stopPC = some .yieldAdv) :
    ∀ (rem : Nat) {patchFuel : Nat} {st : VMState},
      RunSafeOn (W := specAnsAt W ansBW) w prog'
        (LocalStepSafe (W := specAnsAt W ansBW) w maxAddr maxCallDepth maxAnsWords)
        (fun r => match r with | .yielded _ => True | _ => False) patchFuel st →
      (∀ r? ∈ support (vmRun (W := specAnsAt W ansBW) w prog' patchFuel st),
        match r? with
        | some (.yielded stY) =>
            stY.steps - (st.steps + 1) ≤ rem →
            VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords
              (rem - (stY.steps - (st.steps + 1))) { stY with pc := stopPC }
        | _ => False) →
      VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords rem st := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; trivial
  | succ rem' ih =>
      intro patchFuel st hSafeP hReach
      cases patchFuel with
      | zero =>
          exact False.elim (hReach (some (.running st)) (by simp [vmRun]))
      | succ pf =>
          by_cases hAt : st.curFn = drvFn ∧ st.pc = stopPC
          · rcases hAt with ⟨hFn, hPC⟩
            let stY : VMState :=
              { st with
                  pc := st.pc + 1
                  advSite := st.reg 0
                  qPtr := st.reg 1
                  qLen := st.reg 2
                  outPtr := st.reg 3
                  outLen := st.reg 4
                  steps := st.steps + 1 }
            have hYStep : vmStep (W := specAnsAt W ansBW) w prog' st = pure (some (.yielded stY)) := by
              simp [vmStep, hFn, hPC, hStop, stY]
            have hYMem : some (.yielded stY) ∈
                support (vmRun (W := specAnsAt W ansBW) w prog' (pf + 1) st) := by
              simp [vmRun, hYStep]
            have hV := hReach (some (.yielded stY)) hYMem (by simp [stY])
            have hSub : rem' + 1 - (stY.steps - (st.steps + 1)) = rem' + 1 := by simp [stY]
            rw [hSub] at hV
            exact vmRunSafe_of_sameExec (st2 := { stY with pc := stopPC })
              ⟨rfl, hPC, rfl, rfl, rfl, rfl, rfl⟩ hV
          · rcases hSafeP with ⟨ins, hFetch', hLoc, hNext'⟩
            have hFetch : fetchInstr prog st.curFn st.pc = some ins := by
              rw [← hAgree st.curFn st.pc hAt]; exact hFetch'
            have hStepEq : vmStep (W := specAnsAt W ansBW) w prog st =
                vmStep (W := specAnsAt W ansBW) w prog' st := by
              unfold vmStep; rw [hFetch, hFetch']
            refine ⟨ins, localStepSafe_to_vmStepSafe hw64 hWF hProgFit hFitMax hStackCap hFetch hLoc,
              fun r? hr? => ?_⟩
            rw [hStepEq] at hr?
            have hN := hNext' r? hr?
            cases r? with
            | none => trivial
            | some res =>
                cases res with
                | running st2 =>
                    have hSt2 := vmStep_running_steps hr?
                    apply ih hN
                    intro r2? hr2?
                    have hMem : r2? ∈ support (vmRun (W := specAnsAt W ansBW) w prog' (pf + 1) st) := by
                      simp only [vmRun, mem_support_bind_iff]
                      exact ⟨some (.running st2), hr?, hr2?⟩
                    have hR := hReach r2? hMem
                    cases r2? with
                    | none => exact hR
                    | some res2 =>
                        cases res2 with
                        | yielded stY =>
                            intro hLe
                            have hGt := vmRun_yielded_steps_gt hr2?
                            have hEqSub : stY.steps - (st.steps + 1) = stY.steps - (st2.steps + 1) + 1 := by
                              rw [← hSt2, Nat.sub_add_eq]
                              exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hGt)).symm
                            have hLe' : stY.steps - (st.steps + 1) ≤ rem' + 1 :=
                              hEqSub ▸ Nat.add_le_add_right hLe 1
                            have hSub : rem' + 1 - (stY.steps - (st.steps + 1)) =
                                rem' - (stY.steps - (st2.steps + 1)) := by
                              rw [hEqSub, Nat.add_sub_add_right]
                            rw [← hSub]
                            exact hR hLe'
                        | _ => exact hR
                | yielded stY =>
                    have hFpEq : stY.fp = st.fp ∧ stY.callStack = st.callStack := by
                      unfold vmStep at hr?; rw [hFetch'] at hr?
                      cases ins with
                      | yieldAdv =>
                          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq,
                            VMResult.yielded.injEq] at hr?
                          subst hr?; exact ⟨rfl, rfl⟩
                      | ret => cases hC : st.callStack <;> simp [hC] at hr?
                      | rand _ _ =>
                          simp only [mem_support_bind_iff] at hr?
                          rcases hr? with ⟨_, _, h⟩; simp at h
                      | query _ _ _ _ =>
                          simp only [mem_support_bind_iff] at hr?
                          rcases hr? with ⟨r, _, h⟩; cases r <;> simp at h
                      | const _ _ | bin _ _ _ _ => dsimp only at hr?; split at hr? <;> simp at hr?
                      | stop kind _ _ => cases kind <;> simp at hr?
                      | _ => simp at hr?
                    have hFp4 : st.fp + 4 ≤ maxAddr := by
                      unfold vmStep at hr?; rw [hFetch'] at hr?
                      cases ins with
                      | yieldAdv => exact hLoc.2.2
                      | ret => cases hC : st.callStack <;> simp [hC] at hr?
                      | rand _ _ => simp only [mem_support_bind_iff] at hr?; rcases hr? with ⟨_, _, h⟩; simp at h
                      | query _ _ _ _ => simp only [mem_support_bind_iff] at hr?; rcases hr? with ⟨r, _, h⟩; cases r <;> simp at h
                      | const _ _ | bin _ _ _ _ => dsimp only at hr?; split at hr? <;> simp at hr?
                      | stop kind _ _ => cases kind <;> simp at hr?
                      | _ => simp at hr?
                    exact ⟨by rw [hFpEq.1, Nat.add_assoc]; exact CompileOps.fits_of_le (Nat.add_le_add_left hFp4 _) hFitMax,
                           by rw [hFpEq.2]; exact Nat.le_trans (Nat.mul_le_mul_left 3 hLoc.2.1) hStackCap⟩
                | halted _ _ _ => exact False.elim hN
                | paused _ _ _ => exact False.elim hN
end VMRunSafeBridges

/-! ## Section 3: Driver Execution Helpers & Primitive Block Lemmas -/

section DriverBlocks
open scoped Soundness1

set_option genInjectivity false in
set_option genSizeOf false in
/-- Bundled static environment for driver block proofs (keeps proof terms compact). -/
structure DrvEnv {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w vmBase lo maxAddr maxCallDepth maxAnsWords : Nat)
    (layout : VMLayout) (prog : VMProg) (ansBW : W.Domain → Nat)
    (p : FProg) (rt : WireRTIds) : Prop where
  hw : 64 ≤ w
  hWFit : Fits w w
  hLo : 1 ≤ lo
  hFitLo : Fits w lo
  hFitMax : Fits w maxAddr
  hFitFrameMax : Fits w (vmBase + layout.frameBase + maxAddr)
  hWF : layout.WellFormed prog
  hProgFit : progFitsW w prog
  hStackCap : 3 * maxCallDepth ≤ layout.frameBase - layout.callStackBase
  hProgWF : p.wf w
  hLoaded : FunProgLoaded w lo p rt prog
  hMaxLoc : progMaxLocals p + 8 < 2 ^ 32
  hFnCodeFit : ∀ i (hi : i < Array.size p),
    Fits w (stmtCodeLen (Compile.compileFFuncBody rt w lo p[i]) + 1)
  hCallDepth : 2 ≤ maxCallDepth
  hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a

/-- Deterministic driver execution segment preserving `VMRunSafe` and `vmRun` on `specAnsAt W ansBW`. -/
structure DrvDet {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (_E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (st0 st1 : VMState) (stepB bulkB heapB : Nat) : Prop where
  hFp : st1.fp = st0.fp
  hCS : st1.callStack = st0.callStack
  hStLe : st0.steps ≤ st1.steps
  hStB : st1.steps - st0.steps ≤ stepB
  hBkLe : st0.bulkWords ≤ st1.bulkWords
  hBkB : st1.bulkWords - st0.bulkWords ≤ bulkB
  hQ : st1.queries = st0.queries
  hHpLe : st0.hp ≤ st1.hp
  hHpB : st1.hp - st0.hp ≤ heapB
  hRun : ∀ fuel, stepB ≤ fuel →
    vmRun (W := specAnsAt W ansBW) w prog fuel st0 =
      vmRun (W := specAnsAt W ansBW) w prog (fuel - (st1.steps - st0.steps)) st1
  hSafe : ∀ fuel,
    (st1.steps - st0.steps ≤ fuel →
      VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords (fuel - (st1.steps - st0.steps)) st1) →
    VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords fuel st0

private theorem DrvDet.refl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (st : VMState) : DrvDet E st st 0 0 0 where
  hFp := rfl
  hCS := rfl
  hStLe := le_rfl
  hStB := by simp
  hBkLe := le_rfl
  hBkB := by simp
  hQ := rfl
  hHpLe := le_rfl
  hHpB := by simp
  hRun := fun fuel _ => by simp
  hSafe := fun fuel h => by simpa using h (by simp)

theorem DrvDet.trans {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords s1 b1 h1 s2 b2 h2 : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    {E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt}
    {st0 st1 st2 : VMState}
    (d1 : DrvDet E st0 st1 s1 b1 h1) (d2 : DrvDet E st1 st2 s2 b2 h2) :
    DrvDet E st0 st2 (s1 + s2) (b1 + b2) (h1 + h2) where
  hFp := d2.hFp.trans d1.hFp
  hCS := d2.hCS.trans d1.hCS
  hStLe := Nat.le_trans d1.hStLe d2.hStLe
  hStB := nat_chain2 d1.hStB d2.hStB
  hBkLe := Nat.le_trans d1.hBkLe d2.hBkLe
  hBkB := nat_chain2 d1.hBkB d2.hBkB
  hQ := d2.hQ.trans d1.hQ
  hHpLe := Nat.le_trans d1.hHpLe d2.hHpLe
  hHpB := nat_chain2 d1.hHpB d2.hHpB
  hRun := fun fuel hF => by
    have h1 := d1.hRun fuel (Nat.le_trans (Nat.le_add_right s1 s2) hF)
    have h2 := d2.hRun (fuel - (st1.steps - st0.steps)) (nat_fuel_sub1 d1.hStB hF)
    rw [h1, h2, nat_sub_sub_chain d1.hStLe d2.hStLe]
  hSafe := fun fuel hCont =>
    d1.hSafe fuel fun hLe1 =>
      d2.hSafe (fuel - (st1.steps - st0.steps)) fun hLe2 => by
        rw [nat_sub_sub_chain d1.hStLe d2.hStLe]
        exact hCont (nat_chain_le_of_sub d1.hStLe d2.hStLe hLe1 hLe2)

theorem DrvDet.weaken {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords s1 b1 h1 s2 b2 h2 : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    {E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt}
    {st0 st1 : VMState} (d : DrvDet E st0 st1 s1 b1 h1)
    (hs : s1 ≤ s2) (hb : b1 ≤ b2) (hh : h1 ≤ h2) :
    DrvDet E st0 st1 s2 b2 h2 where
  hFp := d.hFp
  hCS := d.hCS
  hStLe := d.hStLe
  hStB := Nat.le_trans d.hStB hs
  hBkLe := d.hBkLe
  hBkB := Nat.le_trans d.hBkB hb
  hQ := d.hQ
  hHpLe := d.hHpLe
  hHpB := Nat.le_trans d.hHpB hh
  hRun := fun fuel hF => d.hRun fuel (Nat.le_trans hs hF)
  hSafe := d.hSafe

private theorem DrvDet.of_step1 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords bulkB heapB : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 st1 : VMState} {ins : VMInstr}
    (hSafe : VMStepSafe (W := specAnsAt W ansBW) w vmBase layout prog st0 maxAnsWords ins)
    (hStep : vmStep (W := specAnsAt W ansBW) w prog st0 = pure (some (.running st1)))
    (hFp : st1.fp = st0.fp) (hCS : st1.callStack = st0.callStack)
    (hSt : st1.steps = st0.steps + 1)
    (hBkLe : st0.bulkWords ≤ st1.bulkWords) (hBkB : st1.bulkWords - st0.bulkWords ≤ bulkB)
    (hQ : st1.queries = st0.queries)
    (hHpLe : st0.hp ≤ st1.hp) (hHpB : st1.hp - st0.hp ≤ heapB) :
    DrvDet E st0 st1 1 bulkB heapB where
  hFp := hFp
  hCS := hCS
  hStLe := hSt ▸ Nat.le_succ _
  hStB := by rw [hSt, Nat.add_sub_cancel_left]
  hBkLe := hBkLe
  hBkB := hBkB
  hQ := hQ
  hHpLe := hHpLe
  hHpB := hHpB
  hRun := fun fuel hF => by
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hF)
    | succ f =>
        simp only [vmRun, hStep, pure_bind]
        rw [hSt, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  hSafe := fun fuel hCont =>
    vmRunSafe_step_det hSafe hStep fun hGe => by
      have hSub : fuel - 1 = fuel - (st1.steps - st0.steps) := by rw [hSt, Nat.add_sub_cancel_left]
      rw [hSub]
      exact hCont (by rw [hSt, Nat.add_sub_cancel_left]; exact hGe)

private theorem DrvDet.of_pureStepsSafe {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords k stepB heapB : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 st1 : VMState}
    (hPure : PureStepsSafe w (fbaOf w maxAddr) (3 * maxCallDepth) prog k st0 st1)
    (hFp : st1.fp = st0.fp) (hCS : st1.callStack = st0.callStack)
    (hk : k ≤ stepB) (hh : st1.hp - st0.hp ≤ heapB) :
    DrvDet E st0 st1 stepB 0 heapB := by
  have hInv := hPure.invariants
  exact
    { hFp := hFp
      hCS := hCS
      hStLe := hInv.1 ▸ Nat.le_add_right _ _
      hStB := by rw [hInv.1, Nat.add_sub_cancel_left]; exact hk
      hBkLe := hInv.2.1 ▸ le_rfl
      hBkB := by rw [hInv.2.1, Nat.sub_self]
      hQ := hInv.2.2.1
      hHpLe := hInv.2.2.2.2
      hHpB := hh
      hRun := fun fuel hF => by
        rw [hInv.1, Nat.add_sub_cancel_left]
        exact hPure.vmRun_eq (W := specAnsAt W ansBW) (Nat.le_trans hk hF)
      hSafe := fun fuel hCont =>
        vmRunSafe_of_pureStepsSafe E.hw E.hWF E.hProgFit E.hFitFrameMax E.hStackCap hPure
          fun hLe => by
            have hSub : fuel - k = fuel - (st1.steps - st0.steps) := by rw [hInv.1, Nat.add_sub_cancel_left]
            rw [hSub]
            exact hCont (by rw [hInv.1, Nat.add_sub_cancel_left]; exact hLe) }

theorem DrvEnv.fitFrame {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {x : Nat} (hx : x ≤ maxAddr) : Fits w (vmBase + layout.frameBase + x) :=
  CompileOps.fits_of_le (Nat.add_le_add_left hx _) E.hFitFrameMax

theorem DrvEnv.fitFrame2 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {a b : Nat} (hab : a + b ≤ maxAddr) : Fits w (vmBase + layout.frameBase + a + b) := by
  rw [Nat.add_assoc]; exact E.fitFrame hab

theorem drvStep_const {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords d imm : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.const d imm))
    (hImm : Fits w imm) (hFpD : st.fp + d ≤ maxAddr) (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st { st.setReg d imm with pc := st.pc + 1, steps := st.steps + 1 } 1 0 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpD), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     E.fitFrame2 hFpD⟩
    (by simp [vmStep, hFetch, hImm]) rfl rfl rfl le_rfl (by simp [VMState.setReg]) rfl le_rfl (by simp [VMState.setReg])

theorem drvStep_mov {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords d s : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.mov d s))
    (hFpD : st.fp + d ≤ maxAddr) (hFpS : st.fp + s ≤ maxAddr)
    (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st { st.setReg d (st.reg s) with pc := st.pc + 1, steps := st.steps + 1 } 1 0 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpD), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     ⟨E.fitFrame2 hFpD, E.fitFrame2 hFpS⟩⟩
    (by simp [vmStep, hFetch]) rfl rfl rfl le_rfl (by simp [VMState.setReg]) rfl le_rfl (by simp [VMState.setReg])

private theorem drvStep_bin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords d a b : Nat} {op : RAMBinOp}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.bin op d a b))
    (hFpD : st.fp + d ≤ maxAddr) (hFpA : st.fp + a ≤ maxAddr) (hFpB : st.fp + b ≤ maxAddr)
    (hVal : Fits w (op.eval (st.reg a) (st.reg b)))
    (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st { st.setReg d (op.eval (st.reg a) (st.reg b)) with pc := st.pc + 1, steps := st.steps + 1 } 1 0 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpD), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     ⟨E.fitFrame2 hFpD, E.fitFrame2 hFpA, E.fitFrame2 hFpB, hVal⟩⟩
    (by simp [vmStep, hFetch, hVal]) rfl rfl rfl le_rfl (by simp [VMState.setReg]) rfl le_rfl (by simp [VMState.setReg])

theorem drvStep_load {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords d base off : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.load d base off))
    (hFpD : st.fp + d ≤ maxAddr) (hFpB : st.fp + base ≤ maxAddr)
    (hAddr : st.reg base + off ≤ maxAddr)
    (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st { st.setReg d (st.mem (st.reg base + off)) with pc := st.pc + 1, steps := st.steps + 1 } 1 0 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpD), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     ⟨E.fitFrame2 hFpD, E.fitFrame2 hFpB, E.fitFrame hAddr⟩⟩
    (by simp [vmStep, hFetch]) rfl rfl rfl le_rfl (by simp [VMState.setReg]) rfl le_rfl (by simp [VMState.setReg])

theorem drvStep_store {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords base off val : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.store base off val))
    (hFpB : st.fp + base ≤ maxAddr) (hFpV : st.fp + val ≤ maxAddr)
    (hAddr : st.reg base + off ≤ maxAddr)
    (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st { st.writeMem (st.reg base + off) (st.reg val) with pc := st.pc + 1, steps := st.steps + 1 } 1 0 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpB), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     ⟨E.fitFrame2 hFpB, E.fitFrame2 hFpV, E.fitFrame hAddr⟩⟩
    (by simp [vmStep, hFetch]) rfl rfl rfl le_rfl (by simp [VMState.writeMem]) rfl le_rfl (by simp [VMState.writeMem])

private theorem drvStep_alloc {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords d nReg : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.alloc d nReg))
    (hFpD : st.fp + d ≤ maxAddr) (hFpN : st.fp + nReg ≤ maxAddr)
    (hHp : st.hp + st.reg nReg ≤ maxAddr)
    (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st { st.setReg d st.hp with pc := st.pc + 1, hp := st.hp + st.reg nReg, steps := st.steps + 1 }
      1 0 (st.reg nReg) :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpD), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     ⟨E.fitFrame2 hFpD, E.fitFrame2 hFpN, CompileOps.fits_of_le hHp E.hFitMax⟩⟩
    (by simp [vmStep, hFetch]) rfl rfl rfl le_rfl (by simp [VMState.setReg]) rfl (Nat.le_add_right _ _) (by simp)

theorem drvStep_jmp {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords tgt : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.jmp tgt))
    (hFp : st.fp ≤ maxAddr) (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st { st with pc := tgt, steps := st.steps + 1 } 1 0 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame hFp, Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap, trivial⟩
    (by simp [vmStep, hFetch]) rfl rfl rfl le_rfl (by simp) rfl le_rfl (by simp)

theorem drvStep_brEq {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords a b tgt : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.brEq a b tgt))
    (hFpA : st.fp + a ≤ maxAddr) (hFpB : st.fp + b ≤ maxAddr)
    (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st { st with pc := if st.reg a = st.reg b then tgt else st.pc + 1, steps := st.steps + 1 } 1 0 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpA), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     ⟨E.fitFrame2 hFpA, E.fitFrame2 hFpB⟩⟩
    (by simp [vmStep, hFetch]) rfl rfl rfl le_rfl (by simp) rfl le_rfl (by simp)

private theorem drvStep_copyFromBank0 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords d s l : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.bulk .copyFromBank0 d s l))
    (hFpD : st.fp + d ≤ maxAddr) (hFpS : st.fp + s ≤ maxAddr) (hFpL : st.fp + l ≤ maxAddr)
    (hDst : st.reg d + st.reg l ≤ maxAddr) (hSrc : st.reg s + st.reg l ≤ vmBase)
    (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st (vmBulkState .copyFromBank0 d s l st) 1 (st.reg l) 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpD), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     ⟨E.fitFrame2 hFpD, E.fitFrame2 hFpS, E.fitFrame2 hFpL, E.fitFrame2 hDst, hSrc⟩⟩
    (by simp [vmStep, hFetch]) rfl rfl rfl (Nat.le_add_right _ _) (by simp [vmBulkState]) rfl le_rfl (by simp [vmBulkState])

private theorem drvStep_copyToBank0 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords d s l : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st : VMState}
    (hFetch : fetchInstr prog st.curFn st.pc = some (.bulk .copyToBank0 d s l))
    (hFpD : st.fp + d ≤ maxAddr) (hFpS : st.fp + s ≤ maxAddr) (hFpL : st.fp + l ≤ maxAddr)
    (hDst : st.reg d + st.reg l ≤ vmBase) (hSrc : st.reg s + st.reg l ≤ maxAddr)
    (hCS : st.callStack.length ≤ maxCallDepth) :
    DrvDet E st (vmBulkState .copyToBank0 d s l st) 1 (st.reg l) 0 :=
  DrvDet.of_step1 E
    ⟨E.hw, E.hWF, E.hProgFit, hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hFpD), Nat.le_trans (Nat.mul_le_mul_left 3 hCS) E.hStackCap,
     ⟨E.fitFrame2 hFpD, E.fitFrame2 hFpS, E.fitFrame2 hFpL, hDst, E.fitFrame2 hSrc⟩⟩
    (by simp [vmStep, hFetch]) rfl rfl rfl (Nat.le_add_right _ _) (by simp [vmBulkState]) rfl le_rfl (by simp [vmBulkState])

/-- `drvWordsForStmt w rLen rWords rTmp` computes `wordsFor w (st.reg rLen)` in 4 steps. -/
private theorem drvWordsFor_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords fnId basePC rLen rWords rTmp : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 : VMState}
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (drvWordsForStmt w rLen rWords rTmp)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hCS : st0.callStack.length ≤ maxCallDepth)
    (hLen : st0.fp + rLen ≤ maxAddr) (hW : st0.fp + rWords ≤ maxAddr) (hT : st0.fp + rTmp ≤ maxAddr)
    (hNeLT : rLen ≠ rTmp) (hNeWT : rWords ≠ rTmp)
    (hFit : Fits w (st0.reg rLen + (w - 1))) :
    ∃ st1 : VMState,
      st1.curFn = fnId ∧ st1.pc = basePC + 4 ∧ st1.bank0 = st0.bank0 ∧
      st1.hp = st0.hp ∧
      st1.reg rWords = wordsFor w (st0.reg rLen) ∧
      (∀ a, a ≠ st0.fp + rWords → a ≠ st0.fp + rTmp → st1.mem a = st0.mem a) ∧
      DrvDet E st0 st1 4 0 0 := by
  have hC0 : fetchInstr prog fnId basePC = some (.const rTmp (w - 1)) :=
    (Stmt.CodeAt_seq_left hCode).singleton
  have hC1 : fetchInstr prog fnId (basePC + 1) = some (.bin .add rWords rLen rTmp) :=
    (Stmt.CodeAt_seq_left (Stmt.CodeAt_seq_right hCode)).singleton
  have hC2 : fetchInstr prog fnId (basePC + 2) = some (.const rTmp w) :=
    (Stmt.CodeAt_seq_left (Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right hCode))).singleton
  have hC3 : fetchInstr prog fnId (basePC + 3) = some (.bin .div rWords rWords rTmp) :=
    (Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right hCode))).singleton
  have d0 := drvStep_const E (hFn ▸ hPC ▸ hC0)
    (CompileOps.fits_of_le (Nat.sub_le _ _) E.hWFit) hT hCS
  let st1 := { st0.setReg rTmp (w - 1) with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hRegL1 : st1.reg rLen = st0.reg rLen := by
    simp only [st1, VMState.reg, VMState.setReg, Function.update_of_ne (fun h => hNeLT (Nat.add_left_cancel h))]
  have hRegT1 : st1.reg rTmp = w - 1 := by
    simp only [st1, VMState.reg, VMState.setReg, Function.update_self]
  have d1 := drvStep_bin E (st := st1) (by simpa [st1, VMState.setReg, hFn, hPC] using hC1) hW hLen hT
    (by simp only [RAMBinOp.eval, hRegL1, hRegT1]; exact hFit) hCS
  let st2 := { st1.setReg rWords (RAMBinOp.add.eval (st1.reg rLen) (st1.reg rTmp)) with pc := st1.pc + 1, steps := st1.steps + 1 }
  have d2 := drvStep_const E (st := st2) (by simpa [st2, st1, VMState.setReg, hFn, hPC, Nat.add_assoc] using hC2) E.hWFit hT hCS
  let st3 := { st2.setReg rTmp w with pc := st2.pc + 1, steps := st2.steps + 1 }
  have hRegW3 : st3.reg rWords = st0.reg rLen + (w - 1) := by
    have hFp1 : st1.fp = st0.fp := rfl
    have hFp2 : st2.fp = st0.fp := rfl
    have hFp3 : st3.fp = st0.fp := rfl
    change st3.mem (st3.fp + rWords) = st0.reg rLen + (w - 1)
    rw [hFp3]
    simp only [st3, st2, VMState.setReg, hFp1,
      Function.update_of_ne (fun h => hNeWT (Nat.add_left_cancel h)),
      Function.update_self, RAMBinOp.eval, hRegL1, hRegT1]
  have hRegT3 : st3.reg rTmp = w := by
    simp only [st3, VMState.reg, VMState.setReg, Function.update_self]
  have hDivFit : Fits w (RAMBinOp.div.eval (st3.reg rWords) (st3.reg rTmp)) := by
    simp only [RAMBinOp.eval, hRegW3, hRegT3]
    exact CompileOps.fits_of_le (Nat.div_le_self _ _) hFit
  have d3 := drvStep_bin E (st := st3) (by simpa [st3, st2, st1, VMState.setReg, hFn, hPC, Nat.add_assoc] using hC3) hW hW hT hDivFit hCS
  let st4 := { st3.setReg rWords (RAMBinOp.div.eval (st3.reg rWords) (st3.reg rTmp)) with pc := st3.pc + 1, steps := st3.steps + 1 }
  have hWF : (st0.reg rLen + (w - 1)) / w = wordsFor w (st0.reg rLen) := by
    have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) E.hw
    simp only [wordsFor, Nat.ne_of_gt hwPos, ↓reduceIte]
    congr 1; exact (Nat.add_sub_assoc hwPos _).symm
  refine ⟨st4, hFn, by simp only [st4, st3, st2, st1, hPC], rfl, rfl, ?_, ?_, ?_⟩
  · have hFp3 : st3.fp = st0.fp := rfl
    have hFp4 : st4.fp = st0.fp := rfl
    change st4.mem (st4.fp + rWords) = wordsFor w (st0.reg rLen)
    rw [hFp4]
    simp only [st4, VMState.setReg, hFp3, Function.update_self, RAMBinOp.eval, hRegW3, hRegT3, hWF]
  · intro a hneW hneT
    simp only [st4, st3, st2, st1, VMState.setReg,
      Function.update_of_ne hneW, Function.update_of_ne hneT]
  · exact ((d0.trans d1).trans d2).trans d3

private theorem memCopyRange_at {dst src : Nat → Nat} {d s len j : Nat} (hj : j < len) :
    memCopyRange dst src d s len (d + j) = src (s + j) := by
  simp only [memCopyRange]
  have h1 : d ≤ d + j := Nat.le_add_right _ _
  have h2 : d + j < d + len := Nat.add_lt_add_left hj _
  simp only [h1, h2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem memCopyRange_outside {dst src : Nat → Nat} {d s len a : Nat}
    (h : a < d ∨ d + len ≤ a) :
    memCopyRange dst src d s len a = dst a := by
  simp only [memCopyRange]
  have hNot : ¬(d ≤ a ∧ a < d + len) :=
    fun ⟨h1, h2⟩ => h.elim (Nat.not_lt.mpr h1) (Nat.not_le.mpr h2)
  simp only [hNot, ↓reduceIte]

private theorem memCopyRange_eq_writeWords {w : Nat} (hw : 0 < w)
    (b0 mem : Nat → Nat) (outPtr buf : Nat) (bs : List Bool)
    (hFits : BufFits w mem buf (wordsFor w bs.length))
    (hSlice : BufSliceEq w mem buf 0 bs)
    (hZero : BufZeroTail w mem buf bs.length (wordsFor w bs.length)) :
    memCopyRange b0 mem outPtr buf (wordsFor w bs.length) =
      writeWords b0 outPtr (packBits w bs) := by
  funext a
  have hLen : (packBits w bs).length = wordsFor w bs.length := WireCodec.packBits_length hw bs
  by_cases hIn : outPtr ≤ a ∧ a < outPtr + wordsFor w bs.length
  · have hj : a - outPtr < wordsFor w bs.length := Nat.sub_lt_left_of_lt_add hIn.1 hIn.2
    have hEq : outPtr + (a - outPtr) = a := Nat.add_sub_of_le hIn.1
    rw [← hEq, memCopyRange_at hj]
    have hMem := WireCodec.mem_eq_packBits_of_buf hw hFits hSlice hZero (a - outPtr) hj
    rw [hMem, hEq]
    simp only [writeWords, hLen, hIn, and_self, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hLen ▸ hj : a - outPtr < (packBits w bs).length), Option.getD_some]
  · have hOut : a < outPtr ∨ outPtr + wordsFor w bs.length ≤ a :=
      (Nat.lt_or_ge a outPtr).imp_right (fun hle => Nat.le_of_not_lt (fun hlt => hIn ⟨hle, hlt⟩))
    rw [memCopyRange_outside hOut]
    simp only [writeWords, hLen, hIn, ↓reduceIte]

/-- `drvCopyFromBank0Stmt w rPtr rLen` allocates `wordsFor w len` words at `drvRBuf` and copies from Bank 0. -/
theorem drvCopyFromBank0_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords fnId basePC rPtr rLen : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 : VMState}
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (drvCopyFromBank0Stmt w rPtr rLen)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFp : st0.fp = drvFP)
    (hCS : st0.callStack.length ≤ maxCallDepth)
    (hLo : drvFP + drvScratch ≤ lo) (hLoHp : lo ≤ st0.hp)
    (hP : rPtr < drvScratch) (hL : rLen < drvScratch)
    (hPNe : rPtr ≠ drvRWords ∧ rPtr ≠ drvRTmp1 ∧ rPtr ≠ drvRBuf ∧ rPtr ≠ drvRZero)
    (hLNe : rLen ≠ drvRWords ∧ rLen ≠ drvRTmp1 ∧ rLen ≠ drvRBuf ∧ rLen ≠ drvRZero)
    (hFitLen : Fits w (st0.reg rLen + (w - 1)))
    (hHp : st0.hp + wordsFor w (st0.reg rLen) ≤ maxAddr)
    (hB0 : 0 < wordsFor w (st0.reg rLen) → st0.reg rPtr + wordsFor w (st0.reg rLen) ≤ vmBase) :
    ∃ st1 : VMState,
      st1.curFn = fnId ∧ st1.pc = basePC + 9 ∧ st1.bank0 = st0.bank0 ∧
      st1.reg drvRBuf = st0.hp ∧
      st1.hp = st0.hp + wordsFor w (st0.reg rLen) ∧
      (∀ j < wordsFor w (st0.reg rLen), st1.mem (st0.hp + j) = st0.bank0 (st0.reg rPtr + j)) ∧
      (∀ a, (a < st0.hp ∨ st0.hp + wordsFor w (st0.reg rLen) ≤ a) →
        a ≠ drvFP + drvRWords → a ≠ drvFP + drvRTmp1 → a ≠ drvFP + drvRBuf → a ≠ drvFP + drvRZero →
        st1.mem a = st0.mem a) ∧
      DrvDet E st0 st1 9 (wordsFor w (st0.reg rLen)) (wordsFor w (st0.reg rLen)) := by
  have hMax18 : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLo (drv_lo_le_max hLoHp hHp)
  have hC1 := Stmt.CodeAt_seq_left hCode
  have hRest1 := Stmt.CodeAt_seq_right hCode
  rw [stmtCodeLen_drvWordsFor] at hRest1
  have hCAlloc : fetchInstr prog fnId (basePC + 4) = some (.alloc drvRBuf drvRWords) :=
    (Stmt.CodeAt_seq_left hRest1).singleton
  have hRest2 := Stmt.CodeAt_seq_right hRest1
  have hCZero : fetchInstr prog fnId (basePC + 5) = some (.const drvRZero 0) :=
    by simpa [stmtCodeLen, Nat.add_assoc] using (Stmt.CodeAt_seq_left hRest2).singleton
  have hCIte : CodeAt prog fnId (basePC + 6)
      (compileStmt (basePC + 6) (.iteEq drvRWords drvRZero .skip (.bulk .copyFromBank0 drvRBuf rPtr drvRWords))) :=
    by simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right hRest2
  rcases drvWordsFor_exec E hC1 hFn hPC hCS
      (by rw [hFp]; exact fp_reg_le hMax18 (Nat.le_of_lt hL))
      (by rw [hFp]; exact fp_reg_le hMax18 (by decide))
      (by rw [hFp]; exact fp_reg_le hMax18 (by decide))
      hLNe.2.1 (by decide) hFitLen with
    ⟨st1, hFn1, hPC1, hB01, hHp1, hRW1, hMem1, d1⟩
  have hFp1 : st1.fp = drvFP := d1.hFp.trans hFp
  have hCS1 : st1.callStack.length ≤ maxCallDepth := by rw [d1.hCS]; exact hCS
  have dAlloc := drvStep_alloc E (st := st1) (by simpa [hFn1, hPC1] using hCAlloc)
    (by rw [hFp1]; exact fp_reg_le hMax18 (by decide))
    (by rw [hFp1]; exact fp_reg_le hMax18 (by decide)) (by rw [hHp1, hRW1]; exact hHp) hCS1
  let st2 := { st1.setReg drvRBuf st1.hp with pc := st1.pc + 1, hp := st1.hp + st1.reg drvRWords, steps := st1.steps + 1 }
  have hFn2 : st2.curFn = fnId := hFn1
  have hPC2 : st2.pc = basePC + 5 := by simp [st2, hPC1, Nat.add_assoc]
  have hFp2 : st2.fp = drvFP := hFp1
  have hHp2 : st2.hp = st0.hp + wordsFor w (st0.reg rLen) := by simp [st2, hHp1, hRW1]
  have dZero := drvStep_const E (st := st2) (by simpa [hFn2, hPC2] using hCZero)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp2]; exact fp_reg_le hMax18 (by decide)) hCS1
  let st3 := { st2.setReg drvRZero 0 with pc := st2.pc + 1, steps := st2.steps + 1 }
  have hFn3 : st3.curFn = fnId := hFn2
  have hPC3 : st3.pc = basePC + 6 := by simp [st3, hPC2, Nat.add_assoc]
  have hFp3 : st3.fp = drvFP := hFp2
  have hHp3 : st3.hp = st0.hp + wordsFor w (st0.reg rLen) := hHp2
  have hRW3 : st3.reg drvRWords = wordsFor w (st0.reg rLen) := by
    simp only [st3, st2, VMState.reg, VMState.setReg, hFp1,
      Function.update_of_ne (by decide : drvFP + drvRWords ≠ drvFP + drvRZero),
      Function.update_of_ne (by decide : drvFP + drvRWords ≠ drvFP + drvRBuf)]
    simpa [VMState.reg, hFp1] using hRW1
  have hRZ3 : st3.reg drvRZero = 0 := by
    simp only [st3, VMState.reg, VMState.setReg, Function.update_self]
  have hRB3 : st3.reg drvRBuf = st0.hp := by
    simp only [st3, st2, VMState.reg, VMState.setReg, hFp1,
      Function.update_of_ne (by decide : drvFP + drvRBuf ≠ drvFP + drvRZero),
      Function.update_self, hHp1]
  have hRP3 : st3.reg rPtr = st0.reg rPtr := by
    simp only [st3, st2, VMState.reg, VMState.setReg, hFp1, hFp,
      Function.update_of_ne (fun h => hPNe.2.2.2 (Nat.add_left_cancel h)),
      Function.update_of_ne (fun h => hPNe.2.2.1 (Nat.add_left_cancel h))]
    exact hMem1 (drvFP + rPtr) (by rw [hFp]; exact fun h => hPNe.1 (Nat.add_left_cancel h))
      (by rw [hFp]; exact fun h => hPNe.2.1 (Nat.add_left_cancel h))
  have hMem3 : ∀ a, a ≠ drvFP + drvRWords → a ≠ drvFP + drvRTmp1 →
      a ≠ drvFP + drvRBuf → a ≠ drvFP + drvRZero → st3.mem a = st0.mem a := by
    intro a h1 h2 h3 h4
    simp only [st3, st2, VMState.setReg, hFp1,
      Function.update_of_ne h4, Function.update_of_ne h3]
    exact hMem1 a (by rw [hFp]; exact h1) (by rw [hFp]; exact h2)
  have dPre := (d1.trans dAlloc).trans dZero
  have hCBr : fetchInstr prog fnId (basePC + 6) = some (.brEq drvRWords drvRZero (basePC + 9)) := by
    simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_iteEq_branch hCIte
  have dBr := drvStep_brEq E (st := st3) (by simpa [hFn3, hPC3] using hCBr)
    (by rw [hFp3]; exact fp_reg_le hMax18 (by decide))
    (by rw [hFp3]; exact fp_reg_le hMax18 (by decide)) hCS1
  let st4 := { st3 with pc := if st3.reg drvRWords = st3.reg drvRZero then basePC + 9 else st3.pc + 1, steps := st3.steps + 1 }
  by_cases hZeroW : wordsFor w (st0.reg rLen) = 0
  · have hEqCond : st3.reg drvRWords = st3.reg drvRZero := by rw [hRW3, hRZ3, hZeroW]
    refine ⟨st4, hFn3, by simp [st4, hEqCond], hB01, hRB3, hHp3,
      fun j hj => False.elim (Nat.not_lt_zero j (hZeroW ▸ hj)),
      fun a _ h1 h2 h3 h4 => hMem3 a h1 h2 h3 h4,
      (dPre.trans dBr).weaken (by decide) (Nat.zero_le _) (by rw [hRW1, Nat.zero_add]; exact le_rfl)⟩
  · have hNeCond : st3.reg drvRWords ≠ st3.reg drvRZero := by rw [hRW3, hRZ3]; exact hZeroW
    have hPC4 : st4.pc = basePC + 7 := by simp [st4, hNeCond, hPC3, Nat.add_assoc]
    have hCBulk : fetchInstr prog fnId (basePC + 7) = some (.bulk .copyFromBank0 drvRBuf rPtr drvRWords) := by
      simpa [stmtCodeLen, Nat.add_assoc] using (Stmt.CodeAt_iteEq_else hCIte).singleton
    have hCJmp : fetchInstr prog fnId (basePC + 8) = some (.jmp (basePC + 9)) := by
      simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_iteEq_jmp hCIte
    have hFn4 : st4.curFn = fnId := hFn3
    have hFp4 : st4.fp = drvFP := hFp3
    have dBulk := drvStep_copyFromBank0 E (st := st4) (by rw [hFn4, hPC4]; exact hCBulk)
      (by rw [hFp4]; exact fp_reg_le hMax18 (by decide))
      (by rw [hFp4]; exact fp_reg_le hMax18 (Nat.le_of_lt hP))
      (by rw [hFp4]; exact fp_reg_le hMax18 (by decide))
      (by change st3.reg drvRBuf + st3.reg drvRWords ≤ maxAddr; rw [hRB3, hRW3]; exact hHp)
      (by change st3.reg rPtr + st3.reg drvRWords ≤ vmBase; rw [hRP3, hRW3]; exact hB0 (Nat.pos_of_ne_zero hZeroW)) hCS1
    let st5 := vmBulkState .copyFromBank0 drvRBuf rPtr drvRWords st4
    have hFn5 : st5.curFn = fnId := hFn4
    have hFp5 : st5.fp = drvFP := hFp4
    have hPC5 : st5.pc = basePC + 8 := by simp [st5, vmBulkState, hPC4, Nat.add_assoc]
    have dJmp := drvStep_jmp E (st := st5) (by rw [hFn5, hPC5]; exact hCJmp)
      (by rw [hFp5]; exact Nat.le_trans (Nat.le_add_right drvFP drvScratch) hMax18) hCS1
    let st6 := { st5 with pc := basePC + 9, steps := st5.steps + 1 }
    have hMem6Eq : st6.mem = memCopyRange st3.mem st0.bank0 st0.hp (st0.reg rPtr) (wordsFor w (st0.reg rLen)) := by
      change memCopyRange st3.mem st3.bank0 (st3.reg drvRBuf) (st3.reg rPtr) (st3.reg drvRWords) = _
      have hB03 : st3.bank0 = st0.bank0 := hB01
      rw [hRB3, hRP3, hRW3, hB03]
    refine ⟨st6, hFn5, rfl, hB01, ?_, hHp3, ?_, ?_, ?_⟩
    · change st6.mem (st6.fp + drvRBuf) = st0.hp
      rw [hFp5, hMem6Eq, memCopyRange_outside (Or.inl (fp_reg_lt hLo hLoHp (by decide)))]
      simpa [VMState.reg, hFp3] using hRB3
    · intro j hj; rw [hMem6Eq]; exact memCopyRange_at hj
    · intro a hOut h1 h2 h3 h4
      rw [hMem6Eq, memCopyRange_outside hOut]
      exact hMem3 a h1 h2 h3 h4
    · have dAll := ((dPre.trans dBr).trans dBulk).trans dJmp
      exact dAll.weaken (by decide)
        (by rw [show st4.reg drvRWords = wordsFor w (st0.reg rLen) from hRW3, Nat.zero_add, Nat.add_zero])
        (by rw [hRW1, Nat.zero_add]; exact le_rfl)

/-- `drvCopyToBank0Stmt w` copies `wordsFor w (st.reg drvRPos)` words from `drvRBuf` to Bank 0 at `drvROutPtr`. -/
private theorem drvCopyToBank0_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords fnId basePC : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 : VMState}
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (drvCopyToBank0Stmt w)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFp : st0.fp = drvFP)
    (hCS : st0.callStack.length ≤ maxCallDepth)
    (hLo : drvFP + drvScratch ≤ lo) (hLoHp : lo ≤ st0.hp) (hHpMax : st0.hp ≤ maxAddr)
    (hBufLo : lo ≤ st0.reg drvRBuf)
    (hFitLen : Fits w (st0.reg drvRPos + (w - 1)))
    (hSrc : st0.reg drvRBuf + wordsFor w (st0.reg drvRPos) ≤ maxAddr)
    (hDst : 0 < wordsFor w (st0.reg drvRPos) → st0.reg drvROutPtr + wordsFor w (st0.reg drvRPos) ≤ vmBase) :
    ∃ st1 : VMState,
      st1.curFn = fnId ∧ st1.pc = basePC + 8 ∧ st1.hp = st0.hp ∧
      st1.bank0 = (if wordsFor w (st0.reg drvRPos) = 0 then st0.bank0
        else memCopyRange st0.bank0 st0.mem (st0.reg drvROutPtr) (st0.reg drvRBuf) (wordsFor w (st0.reg drvRPos))) ∧
      (∀ a, a ≠ drvFP + drvRWords → a ≠ drvFP + drvRTmp1 → a ≠ drvFP + drvRZero →
        st1.mem a = st0.mem a) ∧
      DrvDet E st0 st1 8 (wordsFor w (st0.reg drvRPos)) 0 := by
  have hMax18 : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLo (Nat.le_trans hLoHp hHpMax)
  have hC1 := Stmt.CodeAt_seq_left hCode
  have hRest1 := Stmt.CodeAt_seq_right hCode
  rw [stmtCodeLen_drvWordsFor] at hRest1
  have hCZero : fetchInstr prog fnId (basePC + 4) = some (.const drvRZero 0) :=
    (Stmt.CodeAt_seq_left hRest1).singleton
  have hCIte : CodeAt prog fnId (basePC + 5)
      (compileStmt (basePC + 5) (.iteEq drvRWords drvRZero .skip (.bulk .copyToBank0 drvROutPtr drvRBuf drvRWords))) :=
    by simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right hRest1
  rcases drvWordsFor_exec E hC1 hFn hPC hCS
      (by rw [hFp]; exact fp_reg_le hMax18 (by decide))
      (by rw [hFp]; exact fp_reg_le hMax18 (by decide))
      (by rw [hFp]; exact fp_reg_le hMax18 (by decide))
      (by decide) (by decide) hFitLen with
    ⟨st1, hFn1, hPC1, hB01, hHp1, hRW1, hMem1, d1⟩
  have hFp1 : st1.fp = drvFP := d1.hFp.trans hFp
  have hCS1 : st1.callStack.length ≤ maxCallDepth := by rw [d1.hCS]; exact hCS
  have dZero := drvStep_const E (st := st1) (by simpa [hFn1, hPC1] using hCZero)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp1]; exact fp_reg_le hMax18 (by decide)) hCS1
  let st2 := { st1.setReg drvRZero 0 with pc := st1.pc + 1, steps := st1.steps + 1 }
  have hFn2 : st2.curFn = fnId := hFn1
  have hPC2 : st2.pc = basePC + 5 := by simp [st2, hPC1, Nat.add_assoc]
  have hFp2 : st2.fp = drvFP := hFp1
  have hRW2 : st2.reg drvRWords = wordsFor w (st0.reg drvRPos) := by
    simp only [st2, VMState.reg, VMState.setReg, hFp1,
      Function.update_of_ne (by decide : drvFP + drvRWords ≠ drvFP + drvRZero)]
    simpa [VMState.reg, hFp1] using hRW1
  have hRZ2 : st2.reg drvRZero = 0 := by simp only [st2, VMState.reg, VMState.setReg, Function.update_self]
  have hMem2 : ∀ a, a ≠ drvFP + drvRWords → a ≠ drvFP + drvRTmp1 → a ≠ drvFP + drvRZero →
      st2.mem a = st0.mem a := by
    intro a h1 h2 h3
    simp only [st2, VMState.setReg, hFp1, Function.update_of_ne h3]
    exact hMem1 a (by rw [hFp]; exact h1) (by rw [hFp]; exact h2)
  have hRO2 : st2.reg drvROutPtr = st0.reg drvROutPtr := by
    simp only [VMState.reg, hFp2, hFp]
    exact hMem2 _ (by decide) (by decide) (by decide)
  have hRB2 : st2.reg drvRBuf = st0.reg drvRBuf := by
    simp only [VMState.reg, hFp2, hFp]
    exact hMem2 _ (by decide) (by decide) (by decide)
  have hCBr : fetchInstr prog fnId (basePC + 5) = some (.brEq drvRWords drvRZero (basePC + 8)) := by
    simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_iteEq_branch hCIte
  have dBr := drvStep_brEq E (st := st2) (by simpa [hFn2, hPC2] using hCBr)
    (by rw [hFp2]; exact fp_reg_le hMax18 (by decide))
    (by rw [hFp2]; exact fp_reg_le hMax18 (by decide)) hCS1
  let st3 := { st2 with pc := if st2.reg drvRWords = st2.reg drvRZero then basePC + 8 else st2.pc + 1, steps := st2.steps + 1 }
  by_cases hZeroW : wordsFor w (st0.reg drvRPos) = 0
  · have hEqCond : st2.reg drvRWords = st2.reg drvRZero := by rw [hRW2, hRZ2, hZeroW]
    refine ⟨st3, hFn2, by simp [st3, hEqCond], hHp1, by simp [st3, st2, VMState.setReg, hB01, hZeroW], hMem2,
      ((d1.trans dZero).trans dBr).weaken (by decide) (Nat.zero_le _) le_rfl⟩
  · have hNeCond : st2.reg drvRWords ≠ st2.reg drvRZero := by rw [hRW2, hRZ2]; exact hZeroW
    have hFn3 : st3.curFn = fnId := hFn2
    have hFp3 : st3.fp = drvFP := hFp2
    have hPC3 : st3.pc = basePC + 6 := by simp [st3, hNeCond, hPC2, Nat.add_assoc]
    have hCBulk : fetchInstr prog fnId (basePC + 6) = some (.bulk .copyToBank0 drvROutPtr drvRBuf drvRWords) := by
      simpa [stmtCodeLen, Nat.add_assoc] using (Stmt.CodeAt_iteEq_else hCIte).singleton
    have hCJmp : fetchInstr prog fnId (basePC + 7) = some (.jmp (basePC + 8)) := by
      simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_iteEq_jmp hCIte
    have dBulk := drvStep_copyToBank0 E (st := st3) (by rw [hFn3, hPC3]; exact hCBulk)
      (by rw [hFp3]; exact fp_reg_le hMax18 (by decide))
      (by rw [hFp3]; exact fp_reg_le hMax18 (by decide))
      (by rw [hFp3]; exact fp_reg_le hMax18 (by decide))
      (by change st2.reg drvROutPtr + st2.reg drvRWords ≤ vmBase; rw [hRO2, hRW2]; exact hDst (Nat.pos_of_ne_zero hZeroW))
      (by change st2.reg drvRBuf + st2.reg drvRWords ≤ maxAddr; rw [hRB2, hRW2]; exact hSrc) hCS1
    let st4 := vmBulkState .copyToBank0 drvROutPtr drvRBuf drvRWords st3
    have hFn4 : st4.curFn = fnId := hFn3
    have hFp4 : st4.fp = drvFP := hFp3
    have hPC4 : st4.pc = basePC + 7 := by simp [st4, vmBulkState, hPC3, Nat.add_assoc]
    have dJmp := drvStep_jmp E (st := st4) (by rw [hFn4, hPC4]; exact hCJmp)
      (by rw [hFp4]; exact Nat.le_trans (Nat.le_add_right drvFP drvScratch) hMax18) hCS1
    let st5 := { st4 with pc := basePC + 8, steps := st4.steps + 1 }
    have hB0Eq : st5.bank0 = memCopyRange st0.bank0 st0.mem (st0.reg drvROutPtr) (st0.reg drvRBuf) (wordsFor w (st0.reg drvRPos)) := by
      simp only [st5, st4, vmBulkState, st3, st2, VMState.setReg]
      change memCopyRange st1.bank0 st2.mem (st2.reg drvROutPtr) (st2.reg drvRBuf) (st2.reg drvRWords) = _
      rw [hRO2, hRB2, hRW2, hB01]
      funext a
      by_cases hIn : st0.reg drvROutPtr ≤ a ∧ a < st0.reg drvROutPtr + wordsFor w (st0.reg drvRPos)
      · have hj : a - st0.reg drvROutPtr < wordsFor w (st0.reg drvRPos) := Nat.sub_lt_left_of_lt_add hIn.1 hIn.2
        have hEqA : st0.reg drvROutPtr + (a - st0.reg drvROutPtr) = a := Nat.add_sub_of_le hIn.1
        rw [← hEqA, memCopyRange_at hj, memCopyRange_at hj]
        have hLoA : lo ≤ st0.reg drvRBuf + (a - st0.reg drvROutPtr) := Nat.le_trans hBufLo (Nat.le_add_right _ _)
        exact hMem2 _ (fp_reg_ne_of_lo hLo (by decide) hLoA) (fp_reg_ne_of_lo hLo (by decide) hLoA) (fp_reg_ne_of_lo hLo (by decide) hLoA)
      · have hOut : a < st0.reg drvROutPtr ∨ st0.reg drvROutPtr + wordsFor w (st0.reg drvRPos) ≤ a := by
          by_cases hlt : a < st0.reg drvROutPtr
          · exact Or.inl hlt
          · exact Or.inr (Nat.le_of_not_lt fun h => hIn ⟨Nat.le_of_not_lt hlt, h⟩)
        rw [memCopyRange_outside hOut, memCopyRange_outside hOut]
    refine ⟨st5, hFn4, rfl, hHp1, by simp [hZeroW, hB0Eq], hMem2, ?_⟩
    exact (((d1.trans dZero).trans dBr).trans dBulk).trans dJmp |>.weaken (by decide)
      (by rw [show st3.reg drvRWords = wordsFor w (st0.reg drvRPos) from hRW2, Nat.zero_add, Nat.add_zero]) le_rfl

/-- `WireCodec.decodeW w .bool (BitCodec.encode b) = some (.bool b, [])`. -/
theorem decodeW_bool_encode (w : Nat) (b : Bool) :
    WireCodec.decodeW w .bool (BitCodec.encode b) = some (.bool b, []) := by
  cases b <;> rfl

/-- Step budget for `drvDecodeStmt rt s rBuf rLen` on input of at most `maxBits` bits. -/
@[expose] def drvDecodeSteps (s : WireSchema) (maxBits : Nat) : Nat :=
  1 + decStepBase s + decStepPerBit s * maxBits

/-- Step budget for `drvEncodeStmt rt capWords s` on output of at most `maxBits` bits. -/
@[expose] def drvEncodeSteps (capWords : Nat) (s : WireSchema) (maxBits : Nat) : Nat :=
  5 * capWords + 12 + encStepBase s + encStepPerBit s * maxBits

/-- Step budget for `drvEncodeAnsStmt rt capWords advQS advAS` on `(q, a)` of at most `(maxQBits, maxABits)` bits. -/
@[expose] def drvEncodeAnsSteps (capWords : Nat) (advQS advAS : WireSchema) (maxQBits maxABits : Nat) : Nat :=
  5 * capWords + 12 + encStepBase advQS + encStepPerBit advQS * maxQBits +
    encStepBase advAS + encStepPerBit advAS * maxABits

/-- Step budget for a `FunVM` call to `fnId` with abstract cost `b`. -/
@[expose] def drvCallSteps (p : FProg) (fnId : Nat) (b : FCost) : Nat :=
  progStepMult p * b.steps + (p[fnId]?.map FFunc.nLocals |>.getD 0) + 2

/-- `drvDecodeStmt rt s rBuf rLen` decodes `allBits` from `(rBuf, rLen)` into `drvRVal`. -/
theorem drvDecode_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords fnId basePC rBuf rLen buf maxBits : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {s : WireSchema} {allBits rest : List Bool} {v : FVal}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 : VMState}
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (drvDecodeStmt rt s rBuf rLen)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFp : st0.fp = drvFP)
    (hCS : st0.callStack = [])
    (hS : s.fitsW w)
    (hBufLt : rBuf < drvScratch) (hLenLt : rLen < drvScratch)
    (hBufNe : rBuf ≠ drvRPos ∧ rBuf ≠ drvROk ∧ rBuf ≠ drvRVal)
    (hLenNe : rLen ≠ drvRPos ∧ rLen ≠ drvROk ∧ rLen ≠ drvRVal)
    (hLoSc : drvFP + drvScratch + decScratchRegs s + rtMaxRegs ≤ lo)
    (hLoHp : lo ≤ st0.hp)
    (hHpB : st0.hp + decHeapBound s maxBits ≤ maxAddr)
    (hBufLo : lo ≤ buf) (hBufHi : buf + wordsFor w allBits.length ≤ st0.hp)
    (hRegB : st0.reg rBuf = buf) (hRegL : st0.reg rLen = allBits.length)
    (hBitsLe : allBits.length ≤ maxBits) (hFitBits : Fits w allBits.length)
    (hBF : BufFits w st0.mem buf (wordsFor w allBits.length))
    (hSlice : BufSliceEq w st0.mem buf 0 allBits)
    (hDec : WireCodec.decodeW w s allBits = some (v, rest)) :
    ∃ st1 : VMState,
      st1.curFn = fnId ∧ st1.pc = basePC + stmtCodeLen (drvDecodeStmt rt s rBuf rLen) ∧
      st1.bank0 = st0.bank0 ∧
      st1.hp ≤ st0.hp + decHeapBound s maxBits ∧
      ReprFVal w st1.mem lo st1.hp (st1.reg drvRVal) v ∧
      (∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st1.mem a = st0.mem a) ∧
      (∀ r < drvScratch, r ≠ drvRPos → r ≠ drvROk → r ≠ drvRVal → st1.reg r = st0.reg r) ∧
      DrvDet E st0 st1 (drvDecodeSteps s maxBits) 0 (decHeapBound s maxBits) := by
  let maxR := drvScratch + decScratchRegs s + rtMaxRegs
  have hLoSc0 : drvFP + drvScratch ≤ lo := drvSc_base_le hLoSc
  have hMaxAddrLo : lo ≤ maxAddr := drv_lo_le_max hLoHp hHpB
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc0 hMaxAddrLo
  have hFpMaxR : drvFP + maxR ≤ lo := by dsimp only [maxR]; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hLoSc
  have hC0 : fetchInstr prog fnId basePC = some (.const drvRPos 0) :=
    (Stmt.CodeAt_seq_left hCode).singleton
  have hC1 : CodeAt prog fnId (basePC + 1)
      (compileStmt (basePC + 1) (compileDecSchema rt s rBuf drvRPos rLen drvROk drvRVal drvScratch)) :=
    Stmt.CodeAt_seq_right hCode
  have d0 := drvStep_const E (hFn ▸ hPC ▸ hC0)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS]; simp)
  let st1 := { st0.setReg drvRPos 0 with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hFn1 : st1.curFn = fnId := hFn
  have hPC1 : st1.pc = basePC + 1 := by simp [st1, hPC]
  have hFp1 : st1.fp = drvFP := hFp
  have hCS1 : st1.callStack = [] := hCS
  have hHp1 : st1.hp = st0.hp := rfl
  have hMem1Out : ∀ a, a ≠ drvFP + drvRPos → st1.mem a = st0.mem a := fun a ha => by
    simp only [st1, VMState.setReg, hFp, Function.update_of_ne ha]
  have hRemLe : WireCodecRT.decRemUsed w s (allBits.drop 0) ≤ maxBits := by
    simp only [List.drop_zero]
    unfold WireCodecRT.decRemUsed
    rw [hDec]; exact Nat.le_trans (Nat.sub_le _ _) hBitsLe
  have hDecHpLe : WireCodecRT.decHeapBase s + WireCodecRT.decHeapPerBit s * WireCodecRT.decRemUsed w s (allBits.drop 0) ≤
      decHeapBound s maxBits := by
    unfold decHeapBound; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hRemLe) _
  have hDecStLe : decStepBase s + decStepPerBit s * WireCodecRT.decRemUsed w s (allBits.drop 0) ≤
      decStepBase s + decStepPerBit s * maxBits :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hRemLe) _
  have hExec := WireCodecRT.compileDecSchema_spec (w := w) (fba := fbaOf w maxAddr)
    (csc := 3 * maxCallDepth) E.hLoaded.hRT E.hw s
    (maxR := maxR) (buf := buf) (pos0 := 0) (nWords := wordsFor w allBits.length)
    (allBits := allBits) (st0 := st1)
    hC1 hFn1 hPC1 hS
    hBufLt (by decide) hLenLt (by decide) (by decide)
    hBufNe.1 hBufNe.2.1 hBufNe.2.2 (by decide) (by decide)
    hLenNe.1 hLenNe.2.1 hLenNe.2.2 (by decide)
    le_rfl
    (by rw [Nat.add_assoc]; exact (fits_fbaOf_iff E.hFitMax _).mpr (by rw [hFp1]; exact Nat.le_trans hFpMaxR hMaxAddrLo))
    (by rw [hCS1]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 E.hCallDepth))
    (by rw [hHp1]; exact Nat.le_trans E.hLo hLoHp)
    ((fits_fbaOf_iff E.hFitMax _).mpr (by rw [hHp1, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hDecHpLe _) hHpB))
    (Or.inr (by rw [hFp1, hHp1]; exact Nat.le_trans hFpMaxR hLoHp))
    (Or.inr (by rw [hHp1]; exact hBufHi))
    ((fits_fbaOf_iff E.hFitMax _).mpr (Nat.le_trans hBufHi (Nat.le_trans (Nat.le_add_right _ _) hHpB)))
    (Or.inr (by rw [hFp1]; exact Nat.le_trans hFpMaxR hBufLo))
    (by simp only [VMState.reg, hFp1]; rw [hMem1Out _ (fun h => hBufNe.1 (Nat.add_left_cancel h))]; simpa [VMState.reg, hFp] using hRegB)
    (by simp only [st1, VMState.reg, VMState.setReg, Function.update_self])
    (by simp only [VMState.reg, hFp1]; rw [hMem1Out _ (fun h => hLenNe.1 (Nat.add_left_cancel h))]; simpa [VMState.reg, hFp] using hRegL)
    (Nat.zero_le _) (WireCodec.wordsFor_pos_mul (Nat.lt_of_lt_of_le (by decide : 0 < 64) E.hw)) hFitBits
    (fun j hj => by rw [hMem1Out _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (fp_reg_lt hLoSc0 hBufLo (by decide)) (Nat.le_add_right _ _)))]; exact hBF j hj)
    (WireCodec.bufSliceEq_agree hSlice (fun k _ => hMem1Out _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (fp_reg_lt hLoSc0 hBufLo (by decide)) (Nat.le_add_right _ _)))))
  rcases hExec with ⟨k, st2, hPure, hkLe, hHp2B, hFn2, hPC2, hFp2, hCS2,
    hHp2Lo, hHp2Hi, hB02, hPres2, hRg2, hDecRes⟩
  simp only [List.drop_zero, hDec] at hDecRes
  rcases hDecRes with ⟨_, _, hReprV⟩
  have d1 := DrvDet.of_pureStepsSafe E hPure hFp2 hCS2
    (Nat.le_trans hkLe hDecStLe) (Nat.le_trans hHp2B hDecHpLe)
  have dAll : DrvDet E st0 st2 (drvDecodeSteps s maxBits) 0 (decHeapBound s maxBits) :=
    (d0.trans d1).weaken (Nat.le_of_eq (Nat.add_assoc 1 _ _).symm) le_rfl (by rw [Nat.zero_add])
  refine ⟨st2, hFn2, by simpa [stmtCodeLen_drvDecode, Nat.add_assoc] using hPC2,
    hB02, nat_le_add_of_sub_le dAll.hHpB, hReprV.mono_lo hLoHp, ?_, ?_, dAll⟩
  · intro a ha
    have h21 : st2.mem a = st1.mem a := hPres2 a
      (ha.elim (fun h => Or.inl (hFp1 ▸ h)) (fun h => Or.inr (hFp1 ▸ Nat.le_trans hFpMaxR h.1)))
      (Or.inl (ha.elim (fun h => hHp1 ▸ Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right drvFP drvScratch) (Nat.le_trans hLoSc0 hLoHp))) (fun h => hHp1 ▸ h.2)))
    rw [h21]
    exact hMem1Out a (fp_reg_ne_of_lt_or_lo hLoSc0 (by decide) (ha.elim Or.inl (fun h => Or.inr h.1)))
  · intro r hr h1 h2 h3
    rw [hRg2 r hr h1 h2 h3]
    simp only [VMState.reg, hFp1, hFp]
    exact hMem1Out (drvFP + r) (fun h => h1 (Nat.add_left_cancel h))

/-- Allocate `capWords` zeroed words at `drvRBuf` and set `drvRPos := 0` (the 4-instruction prefix of `drvEncodeStmt`/`drvEncodeAnsStmt`). -/
private theorem drvEncodePre_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords fnId basePC capWords : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 : VMState}
    (hCode : CodeAt prog fnId basePC (compileStmt basePC
      (.const drvScratch capWords ;; .call rt.allocZeroBufId drvScratch ;; .mov drvRBuf drvScratch ;; .const drvRPos 0)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFp : st0.fp = drvFP)
    (hCS : st0.callStack = [])
    (hLoSc : drvFP + drvScratch + rtMaxRegs ≤ lo)
    (hLoHp : lo ≤ st0.hp) (hHpB : st0.hp + capWords ≤ maxAddr) (hFitCap : Fits w capWords) :
    ∃ st1 : VMState,
      st1.curFn = fnId ∧ st1.pc = basePC + 4 ∧ st1.bank0 = st0.bank0 ∧
      st1.hp = st0.hp + capWords ∧
      st1.reg drvRBuf = st0.hp ∧ st1.reg drvRPos = 0 ∧
      BufFits w st1.mem st0.hp capWords ∧ BufZeroTail w st1.mem st0.hp 0 capWords ∧
      (∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st1.mem a = st0.mem a) ∧
      (∀ r < drvScratch, r ≠ drvRBuf → r ≠ drvRPos → st1.reg r = st0.reg r) ∧
      DrvDet E st0 st1 (5 * capWords + 12) 0 capWords := by
  have hLoSc0 : drvFP + drvScratch ≤ lo := Nat.le_trans (Nat.le_add_right _ _) hLoSc
  have hLoMax : lo ≤ maxAddr := drv_lo_le_max hLoHp hHpB
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc0 hLoMax
  have hC0 : fetchInstr prog fnId basePC = some (.const drvScratch capWords) :=
    (Stmt.CodeAt_seq_left hCode).singleton
  have hR1 := Stmt.CodeAt_seq_right hCode
  have hC1 : CodeAt prog fnId (basePC + 1) (compileStmt (basePC + 1) (.call rt.allocZeroBufId drvScratch)) :=
    Stmt.CodeAt_seq_left hR1
  have hR2 := Stmt.CodeAt_seq_right hR1
  have hC2 : fetchInstr prog fnId (basePC + 2) = some (.mov drvRBuf drvScratch) := by
    simpa [stmtCodeLen, Nat.add_assoc] using (Stmt.CodeAt_seq_left hR2).singleton
  have hC3 : fetchInstr prog fnId (basePC + 3) = some (.const drvRPos 0) := by
    simpa [stmtCodeLen, Nat.add_assoc] using (Stmt.CodeAt_seq_right hR2).singleton
  have d0 := drvStep_const E (hFn ▸ hPC ▸ hC0) hFitCap (by rw [hFp]; exact hMaxSc) (by rw [hCS]; simp)
  let st1 := { st0.setReg drvScratch capWords with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hFp1 : st1.fp = drvFP := hFp
  have hHp1 : st1.hp = st0.hp := rfl
  have hCS1 : st1.callStack = [] := hCS
  let allocSpec := WireCodecRT.rtAllocZeroBufSpec (fba := fbaOf w maxAddr)
    (csc := 3 * maxCallDepth) E.hLoaded.hRT.allocZeroBuf E.hw capWords
  have hExec1 : ExecAt w (fbaOf w maxAddr) (3 * maxCallDepth) prog fnId (basePC + 1)
      (.call rt.allocZeroBufId drvScratch) st1 (5 * capWords + 9) capWords
      (fun st2 =>
        st2.hp = st0.hp + capWords ∧ st2.reg drvScratch = st0.hp ∧
        PresOutside2 st1.mem st2.mem (drvFP + drvScratch) (drvFP + drvScratch + rtMaxRegs) st0.hp (st0.hp + capWords) ∧
        BufFits w st2.mem st0.hp capWords ∧ BufZeroTail w st2.mem st0.hp 0 capWords) := by
    have hCall := WireCodec.exec_call (w := w) (fba := fbaOf w maxAddr) (csc := 3 * maxCallDepth)
      (prog := prog) (fnId := fnId) (basePC := basePC + 1) (st0 := st1)
      (Post := fun st2 =>
        st2.hp = st0.hp + capWords ∧ st2.reg drvScratch = st0.hp ∧
        PresOutside2 st1.mem st2.mem (drvFP + drvScratch) (drvFP + drvScratch + rtMaxRegs) st0.hp (st0.hp + capWords) ∧
        BufFits w st2.mem st0.hp capWords ∧ BufZeroTail w st2.mem st0.hp 0 capWords)
      allocSpec hC1 hFn (by simp [st1, hPC])
      ((fits_fbaOf_iff E.hFitMax _).mpr (by rw [hFp1]; exact Nat.le_trans (Nat.le_add_right drvFP drvScratch) hMaxSc))
      (by rw [hCS1]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 E.hCallDepth))
      (CompileOps.fits_of_le (by rw [hFp1]; exact hMaxSc) E.hFitMax)
      ((WireCodecRT.rtAllocZeroBufSpec_Pre E.hLoaded.hRT.allocZeroBuf E.hw capWords _).mpr
        ⟨by rw [Nat.add_assoc]; exact (fits_fbaOf_iff E.hFitMax _).mpr
              (by simp only [vmCallEnter, hFp1]; exact Nat.le_trans hLoSc hLoMax),
         by simp only [vmCallEnter, List.length_cons, hCS1, List.length_nil]
            exact Nat.le_trans (by decide : 3 * 1 ≤ 3 * 2) (Nat.mul_le_mul_left 3 E.hCallDepth),
         by simp [vmCallEnter, st1, VMState.reg, VMState.setReg],
         (fits_fbaOf_iff E.hFitMax _).mpr (by simp only [vmCallEnter, hHp1]; exact hHpB),
         Or.inr (by simp only [vmCallEnter, hFp1, hHp1]; exact Nat.le_trans hLoSc hLoHp)⟩)
      (fun st2 hP _ _ hFp2 _ _ _ _ => by
        rw [WireCodecRT.rtAllocZeroBufSpec_Post] at hP
        rcases hP with ⟨hHp2, hRet, hPres, hBF, hBZ⟩
        exact ⟨by simpa [vmCallEnter, hHp1] using hHp2,
          by simpa [vmCallEnter, VMState.reg, hFp2, hFp1, hHp1] using hRet,
          by simpa [vmCallEnter, hFp1, hHp1] using hPres,
          by simpa [vmCallEnter, hHp1] using hBF,
          by simpa [vmCallEnter, hHp1] using hBZ⟩)
    simpa [allocSpec, WireCodecRT.rtAllocZeroBufSpec_stepB, WireCodecRT.rtAllocZeroBufSpec_heapB] using hCall
  rcases hExec1 with ⟨k1, st2, hPure1, hk1, hHp1B, hFn2, hPC2, hFp2, hCS2,
    hHp2Eq, hSc2, hPres2, hBF2, hBZ2⟩
  have hB02 : st2.bank0 = st0.bank0 := hPure1.invariants.2.2.2.1
  have d1 := DrvDet.of_pureStepsSafe E hPure1 hFp2 hCS2 hk1 hHp1B
  have hFp2' : st2.fp = drvFP := hFp2.trans hFp1
  have hCS2' : st2.callStack = [] := hCS2.trans hCS1
  have hPC2' : st2.pc = basePC + 2 := by simpa [stmtCodeLen, Nat.add_assoc] using hPC2
  have d2 := drvStep_mov E (st := st2) (by rw [hFn2, hPC2']; exact hC2)
    (by rw [hFp2']; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp2']; exact hMaxSc) (by rw [hCS2']; simp)
  let st3 := { st2.setReg drvRBuf (st2.reg drvScratch) with pc := st2.pc + 1, steps := st2.steps + 1 }
  have hFn3 : st3.curFn = fnId := hFn2
  have hFp3 : st3.fp = drvFP := hFp2'
  have hCS3 : st3.callStack = [] := hCS2'
  have hPC3 : st3.pc = basePC + 3 := by simp [st3, hPC2', Nat.add_assoc]
  have d3 := drvStep_const E (st := st3) (by rw [hFn3, hPC3]; exact hC3)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp3]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS3]; simp)
  let st4 := { st3.setReg drvRPos 0 with pc := st3.pc + 1, steps := st3.steps + 1 }
  have hMem4Buf : ∀ a, st0.hp ≤ a → st4.mem a = st2.mem a := fun a ha => by
    simp only [st4, st3, VMState.setReg, hFp2',
      Function.update_of_ne (fp_reg_ne_of_lo (r := drvRPos) hLoSc0 (by decide) (Nat.le_trans hLoHp ha)),
      Function.update_of_ne (fp_reg_ne_of_lo (r := drvRBuf) hLoSc0 (by decide) (Nat.le_trans hLoHp ha))]
  have dAll : DrvDet E st0 st4 (5 * capWords + 12) 0 capWords :=
    (((d0.trans d1).trans d2).trans d3).weaken
      (Nat.le_of_eq (by change 1 + (5 * capWords + 9) + 1 + 1 = 5 * capWords + (1 + 9 + 1 + 1); ac_rfl))
      le_rfl (by rw [Nat.zero_add]; exact le_rfl)
  refine ⟨st4, hFn3, by simp [st4, hPC3, Nat.add_assoc], hB02, hHp2Eq, ?_, ?_, ?_, ?_, ?_, ?_, dAll⟩
  · simp only [st4, st3, VMState.reg, VMState.setReg, hFp2',
      Function.update_of_ne (by decide : drvFP + drvRBuf ≠ drvFP + drvRPos),
      Function.update_self]
    simpa [VMState.reg, hFp2'] using hSc2
  · simp only [st4, VMState.reg, VMState.setReg, Function.update_self]
  · intro j hj; rw [hMem4Buf _ (Nat.le_add_right _ _)]; exact hBF2 j hj
  · intro k hk1' hk2'; simp only [WireCodec.memBit]; rw [hMem4Buf _ (Nat.le_add_right _ _)]; exact hBZ2 k hk1' hk2'
  · intro a ha
    have ha' : a < drvFP ∨ lo ≤ a := ha.elim Or.inl (fun h => Or.inr h.1)
    have h42 : st4.mem a = st2.mem a := by
      simp only [st4, st3, VMState.setReg, hFp2',
        Function.update_of_ne (fp_reg_ne_of_lt_or_lo (r := drvRPos) hLoSc0 (by decide) ha'),
        Function.update_of_ne (fp_reg_ne_of_lt_or_lo (r := drvRBuf) hLoSc0 (by decide) ha')]
    have h21 : st2.mem a = st1.mem a := hPres2 a
      (ha.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) (fun h => Or.inr (Nat.le_trans hLoSc h.1)))
      (Or.inl (ha.elim (fun h => Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right drvFP drvScratch) (Nat.le_trans hLoSc0 hLoHp))) (fun h => h.2)))
    rw [h42, h21]
    simp only [st1, VMState.setReg, hFp,
      Function.update_of_ne (ha'.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
        (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.add_le_add_left (by decide : 1 ≤ rtMaxRegs) _)) (Nat.le_trans hLoSc h))))]
  · intro r hr hneB hneP
    have h42 : st4.mem (drvFP + r) = st2.mem (drvFP + r) := by
      simp only [st4, st3, VMState.setReg, hFp2',
        Function.update_of_ne (fun h => hneP (Nat.add_left_cancel h)),
        Function.update_of_ne (fun h => hneB (Nat.add_left_cancel h))]
    have h21 : st2.mem (drvFP + r) = st1.mem (drvFP + r) :=
      hPres2 (drvFP + r) (Or.inl (Nat.add_lt_add_left hr drvFP)) (Or.inl (fp_reg_lt hLoSc0 hLoHp hr))
    have hFp4 : st4.fp = drvFP := hFp3
    change st4.mem (st4.fp + r) = st0.mem (st0.fp + r)
    rw [hFp4, hFp, h42, h21]
    simp only [st1, VMState.setReg, hFp, Function.update_of_ne (Nat.ne_of_lt (Nat.add_lt_add_left hr drvFP))]

/-- `drvEncodeStmt rt capWords s` zero-allocates `capWords` words at `drvRBuf` and encodes `drvRVal` under `s`. -/
theorem drvEncode_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords fnId basePC capWords maxBits : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {s : WireSchema} {v : FVal} {bits : List Bool}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 : VMState}
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (drvEncodeStmt rt capWords s)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFp : st0.fp = drvFP)
    (hCS : st0.callStack = [])
    (hS : s.fitsW w)
    (hLoSc : drvFP + drvScratch + encScratchRegs s + rtMaxRegs ≤ lo)
    (hLoHp : lo ≤ st0.hp) (hHpB : st0.hp + capWords ≤ maxAddr) (hFitCap : Fits w capWords)
    (hRepr : ReprFVal w st0.mem lo st0.hp (st0.reg drvRVal) v)
    (hEnc : WireCodec.encode s v = some bits)
    (hBitsLe : bits.length ≤ maxBits) (hCapBits : bits.length ≤ capWords * w)
    (hFitBits : Fits w bits.length) :
    ∃ st1 : VMState,
      st1.curFn = fnId ∧ st1.pc = basePC + stmtCodeLen (drvEncodeStmt rt capWords s) ∧
      st1.bank0 = st0.bank0 ∧
      st1.hp = st0.hp + capWords ∧
      st1.reg drvRBuf = st0.hp ∧ st1.reg drvRPos = bits.length ∧
      BufFits w st1.mem st0.hp capWords ∧
      BufSliceEq w st1.mem st0.hp 0 bits ∧
      BufZeroTail w st1.mem st0.hp bits.length capWords ∧
      (∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st1.mem a = st0.mem a) ∧
      (∀ r < drvScratch, r ≠ drvRBuf → r ≠ drvRPos → st1.reg r = st0.reg r) ∧
      DrvDet E st0 st1 (drvEncodeSteps capWords s maxBits) 0 capWords := by
  let maxR := drvScratch + encScratchRegs s + rtMaxRegs
  have hC0 := Stmt.CodeAt_seq_left hCode
  have hR1 := Stmt.CodeAt_seq_right hCode
  have hC1 := Stmt.CodeAt_seq_left hR1
  have hR2 := Stmt.CodeAt_seq_right hR1
  have hC2 := Stmt.CodeAt_seq_left hR2
  have hR3 := Stmt.CodeAt_seq_right hR2
  have hC3 := Stmt.CodeAt_seq_left hR3
  have hC4 : CodeAt prog fnId (basePC + 4)
      (compileStmt (basePC + 4) (compileEncSchema rt s drvRVal drvRBuf drvRPos drvScratch)) := by
    simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right hR3
  have hCPre : CodeAt prog fnId basePC (compileStmt basePC
      (.const drvScratch capWords ;; .call rt.allocZeroBufId drvScratch ;; .mov drvRBuf drvScratch ;; .const drvRPos 0)) := by
    have h012 : CodeAt prog fnId basePC
        (compileStmt basePC (.const drvScratch capWords) ++
         (compileStmt (basePC + 1) (.call rt.allocZeroBufId drvScratch) ++
          (compileStmt (basePC + 2) (.mov drvRBuf drvScratch) ++
           compileStmt (basePC + 3) (.const drvRPos 0)))) := by
      intro i hi
      match i with
      | 0 => exact hC0 0 (by simp [compileStmt])
      | 1 => simpa [compileStmt, stmtCodeLen] using hC1 0 (by simp [compileStmt])
      | 2 => simpa [compileStmt, stmtCodeLen, Nat.add_assoc] using hC2 0 (by simp [compileStmt])
      | 3 => simpa [compileStmt, stmtCodeLen, Nat.add_assoc] using hC3 0 (by simp [compileStmt])
      | n + 4 => simp [compileStmt] at hi
    simpa [compileStmt, stmtCodeLen, Nat.add_assoc] using h012
  have hLoSc0 : drvFP + drvScratch ≤ lo := drvSc_base_le hLoSc
  have hFpMaxR : drvFP + maxR ≤ lo := by dsimp only [maxR]; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hLoSc
  have hLoMax : lo ≤ maxAddr := drv_lo_le_max hLoHp hHpB
  rcases drvEncodePre_exec E hCPre hFn hPC hFp hCS
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (drvFP + drvScratch) _) rtMaxRegs) hLoSc)
      hLoHp hHpB hFitCap with
    ⟨st1, hFn1, hPC1, hB01, hHp1, hRB1, hRP1, hBF1, hBZ1, hMem1, hRg1, dPre⟩
  have hFp1 : st1.fp = drvFP := dPre.hFp.trans hFp
  have hCS1 : st1.callStack = [] := dPre.hCS.trans hCS
  have hRepr1 : ReprFVal w st1.mem lo st0.hp (st1.reg drvRVal) v := by
    rw [hRg1 drvRVal (by decide) (by decide) (by decide)]
    exact hRepr.mono_hp le_rfl (fun a h1 h2 => hMem1 a (Or.inr ⟨h1, h2⟩))
  have hExec := WireCodecRT.compileEncSchema_spec (w := w) (fba := fbaOf w maxAddr)
    (csc := 3 * maxCallDepth) E.hLoaded.hRT E.hw s
    (maxR := maxR) (lo := lo) (hp := st0.hp) (buf := st0.hp) (pos0 := 0) (nWords := capWords) (st0 := st1)
    hC4 hFn1 hPC1 hS
    (by decide) (by decide) (by decide) (by decide) (by decide)
    le_rfl
    (by rw [Nat.add_assoc]; exact (fits_fbaOf_iff E.hFitMax _).mpr (by rw [hFp1]; exact Nat.le_trans hFpMaxR hLoMax))
    (by rw [hCS1]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 E.hCallDepth))
    E.hLo hLoHp ((fits_fbaOf_iff E.hFitMax _).mpr (Nat.le_trans (Nat.le_add_right _ _) hHpB))
    (Or.inr (by rw [hFp1]; exact hFpMaxR))
    (Or.inl le_rfl)
    ((fits_fbaOf_iff E.hFitMax _).mpr hHpB)
    (Or.inr (by rw [hFp1]; exact Nat.le_trans hFpMaxR hLoHp))
    hRB1 hRP1 hRepr1 hEnc
    (by simpa using hFitBits)
    (by simpa using hCapBits)
    hBF1 hBZ1
  rcases hExec with ⟨k2, st2, hPure2, hk2, hHp2B, hFn2, hPC2, hFp2, hCS2,
    hHp2Eq, hB02, hPres2, hRg2, hRP2, hBF2, hBZ2, hSlice2, _⟩
  have hStepLe : encStepBase s + encStepPerBit s * bits.length ≤
      encStepBase s + encStepPerBit s * maxBits :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hBitsLe) _
  have d2 := DrvDet.of_pureStepsSafe E hPure2 hFp2 hCS2 (Nat.le_trans hk2 hStepLe) hHp2B
  have dAll : DrvDet E st0 st2 (drvEncodeSteps capWords s maxBits) 0 capWords :=
    (dPre.trans d2).weaken (Nat.le_of_eq (Nat.add_assoc (5 * capWords + 12) _ _).symm) le_rfl (by rw [Nat.add_zero])
  refine ⟨st2, hFn2, by simpa [stmtCodeLen_drvEncode, Nat.add_assoc] using hPC2,
    hB02.trans hB01, hHp2Eq.trans hHp1, ?_, by simpa using hRP2, hBF2, hSlice2,
    by simpa using hBZ2, ?_, ?_, dAll⟩
  · rw [hRg2 drvRBuf (by decide) (by decide)]; exact hRB1
  · intro a ha
    have h21 : st2.mem a = st1.mem a := hPres2 a
      (ha.elim (fun h => Or.inl (hFp1 ▸ h)) (fun h => Or.inr (hFp1 ▸ Nat.le_trans hFpMaxR h.1)))
      (Or.inl (ha.elim (fun h => Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right drvFP drvScratch) (Nat.le_trans hLoSc0 hLoHp))) (fun h => h.2)))
    rw [h21, hMem1 a ha]
  · intro r hr hneB hneP
    rw [hRg2 r hr hneP, hRg1 r hr hneB hneP]

/-- `drvEncodeAnsStmt rt capWords advQS advAS` zero-allocates `capWords` words at `drvRBuf` and encodes
    `drvRQ` (`advQS`) followed by `drvRVal` (`advAS`), yielding `qBits ++ aBits`. -/
private theorem drvEncodeAns_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords fnId basePC capWords maxQBits maxABits : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {advQS advAS : WireSchema} {qv av : FVal} {qBits aBits : List Bool}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    {st0 : VMState}
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (drvEncodeAnsStmt rt capWords advQS advAS)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFp : st0.fp = drvFP)
    (hCS : st0.callStack = [])
    (hQS : advQS.fitsW w) (hAS : advAS.fitsW w)
    (hLoScQ : drvFP + drvScratch + encScratchRegs advQS + rtMaxRegs ≤ lo)
    (hLoScA : drvFP + drvScratch + encScratchRegs advAS + rtMaxRegs ≤ lo)
    (hLoHp : lo ≤ st0.hp) (hHpB : st0.hp + capWords ≤ maxAddr) (hFitCap : Fits w capWords)
    (hReprQ : ReprFVal w st0.mem lo st0.hp (st0.reg drvRQ) qv)
    (hReprA : ReprFVal w st0.mem lo st0.hp (st0.reg drvRVal) av)
    (hEncQ : WireCodec.encode advQS qv = some qBits)
    (hEncA : WireCodec.encode advAS av = some aBits)
    (hQLe : qBits.length ≤ maxQBits) (hALe : aBits.length ≤ maxABits)
    (hCapBits : qBits.length + aBits.length ≤ capWords * w)
    (hFitTot : Fits w (qBits.length + aBits.length)) :
    ∃ st1 : VMState,
      st1.curFn = fnId ∧ st1.pc = basePC + stmtCodeLen (drvEncodeAnsStmt rt capWords advQS advAS) ∧
      st1.bank0 = st0.bank0 ∧
      st1.hp = st0.hp + capWords ∧
      st1.reg drvRBuf = st0.hp ∧ st1.reg drvRPos = qBits.length + aBits.length ∧
      BufFits w st1.mem st0.hp capWords ∧
      BufSliceEq w st1.mem st0.hp 0 (qBits ++ aBits) ∧
      BufZeroTail w st1.mem st0.hp (qBits.length + aBits.length) capWords ∧
      (∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st1.mem a = st0.mem a) ∧
      (∀ r < drvScratch, r ≠ drvRBuf → r ≠ drvRPos → st1.reg r = st0.reg r) ∧
      DrvDet E st0 st1 (drvEncodeAnsSteps capWords advQS advAS maxQBits maxABits) 0 capWords := by
  let maxRQ := drvScratch + encScratchRegs advQS + rtMaxRegs
  let maxRA := drvScratch + encScratchRegs advAS + rtMaxRegs
  have hC0 := Stmt.CodeAt_seq_left hCode
  have hR1 := Stmt.CodeAt_seq_right hCode
  have hC1 := Stmt.CodeAt_seq_left hR1
  have hR2 := Stmt.CodeAt_seq_right hR1
  have hC2 := Stmt.CodeAt_seq_left hR2
  have hR3 := Stmt.CodeAt_seq_right hR2
  have hC3 := Stmt.CodeAt_seq_left hR3
  have hR4 := Stmt.CodeAt_seq_right hR3
  have hC4 : CodeAt prog fnId (basePC + 4)
      (compileStmt (basePC + 4) (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch)) := by
    simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_left hR4
  have hC5 : CodeAt prog fnId (basePC + 4 + stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch))
      (compileStmt (basePC + 4 + stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch))
        (compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch)) := by
    simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right hR4
  have hCPre : CodeAt prog fnId basePC (compileStmt basePC
      (.const drvScratch capWords ;; .call rt.allocZeroBufId drvScratch ;; .mov drvRBuf drvScratch ;; .const drvRPos 0)) := by
    have h012 : CodeAt prog fnId basePC
        (compileStmt basePC (.const drvScratch capWords) ++
         (compileStmt (basePC + 1) (.call rt.allocZeroBufId drvScratch) ++
          (compileStmt (basePC + 2) (.mov drvRBuf drvScratch) ++
           compileStmt (basePC + 3) (.const drvRPos 0)))) := by
      intro i hi
      match i with
      | 0 => exact hC0 0 (by simp [compileStmt])
      | 1 => simpa [compileStmt, stmtCodeLen] using hC1 0 (by simp [compileStmt])
      | 2 => simpa [compileStmt, stmtCodeLen, Nat.add_assoc] using hC2 0 (by simp [compileStmt])
      | 3 => simpa [compileStmt, stmtCodeLen, Nat.add_assoc] using hC3 0 (by simp [compileStmt])
      | n + 4 => simp [compileStmt] at hi
    simpa [compileStmt, stmtCodeLen, Nat.add_assoc] using h012
  have hLoSc0 : drvFP + drvScratch ≤ lo := drvSc_base_le hLoScQ
  have hFpMaxRQ : drvFP + maxRQ ≤ lo := by dsimp only [maxRQ]; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hLoScQ
  have hFpMaxRA : drvFP + maxRA ≤ lo := by dsimp only [maxRA]; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hLoScA
  have hLoMax : lo ≤ maxAddr := drv_lo_le_max hLoHp hHpB
  rcases drvEncodePre_exec E hCPre hFn hPC hFp hCS
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (drvFP + drvScratch) _) rtMaxRegs) hLoScQ)
      hLoHp hHpB hFitCap with
    ⟨st1, hFn1, hPC1, hB01, hHp1, hRB1, hRP1, hBF1, hBZ1, hMem1, hRg1, dPre⟩
  have hFp1 : st1.fp = drvFP := dPre.hFp.trans hFp
  have hCS1 : st1.callStack = [] := dPre.hCS.trans hCS
  have hReprQ1 : ReprFVal w st1.mem lo st0.hp (st1.reg drvRQ) qv := by
    rw [hRg1 drvRQ (by decide) (by decide) (by decide)]
    exact hReprQ.mono_hp le_rfl (fun a h1 h2 => hMem1 a (Or.inr ⟨h1, h2⟩))
  have hExecQ := WireCodecRT.compileEncSchema_spec (w := w) (fba := fbaOf w maxAddr)
    (csc := 3 * maxCallDepth) E.hLoaded.hRT E.hw advQS
    (maxR := maxRQ) (lo := lo) (hp := st0.hp) (buf := st0.hp) (pos0 := 0) (nWords := capWords) (st0 := st1)
    hC4 hFn1 hPC1 hQS
    (by decide) (by decide) (by decide) (by decide) (by decide)
    le_rfl
    (by rw [Nat.add_assoc]; exact (fits_fbaOf_iff E.hFitMax _).mpr (by rw [hFp1]; exact Nat.le_trans hFpMaxRQ hLoMax))
    (by rw [hCS1]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 E.hCallDepth))
    E.hLo hLoHp ((fits_fbaOf_iff E.hFitMax _).mpr (Nat.le_trans (Nat.le_add_right _ _) hHpB))
    (Or.inr (by rw [hFp1]; exact hFpMaxRQ))
    (Or.inl le_rfl)
    ((fits_fbaOf_iff E.hFitMax _).mpr hHpB)
    (Or.inr (by rw [hFp1]; exact Nat.le_trans hFpMaxRQ hLoHp))
    hRB1 hRP1 hReprQ1 hEncQ
    (by simpa using CompileOps.fits_of_le (Nat.le_add_right _ _) hFitTot)
    (by rw [Nat.zero_add]; exact Nat.le_trans (Nat.le_add_right _ _) hCapBits)
    hBF1 hBZ1
  rcases hExecQ with ⟨k2, st2, hPure2, hk2, hHp2B, hFn2, hPC2, hFp2, hCS2,
    hHp2Eq, hB02, hPres2, hRg2, hRP2, hBF2, hBZ2, hSlice2, _⟩
  have hStepQLe : encStepBase advQS + encStepPerBit advQS * qBits.length ≤
      encStepBase advQS + encStepPerBit advQS * maxQBits :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hQLe) _
  have dQ := DrvDet.of_pureStepsSafe E hPure2 hFp2 hCS2 (Nat.le_trans hk2 hStepQLe) hHp2B
  have hFp2' : st2.fp = drvFP := hFp2.trans hFp1
  have hCS2' : st2.callStack = [] := hCS2.trans hCS1
  have hMem2 : ∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st2.mem a = st0.mem a := fun a ha => by
    have h21 : st2.mem a = st1.mem a := hPres2 a
      (ha.elim (fun h => Or.inl (hFp1 ▸ h)) (fun h => Or.inr (hFp1 ▸ Nat.le_trans hFpMaxRQ h.1)))
      (Or.inl (ha.elim (fun h => Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right drvFP drvScratch) (Nat.le_trans hLoSc0 hLoHp))) (fun h => h.2)))
    rw [h21, hMem1 a ha]
  have hReprA2 : ReprFVal w st2.mem lo st0.hp (st2.reg drvRVal) av := by
    rw [hRg2 drvRVal (by decide) (by decide), hRg1 drvRVal (by decide) (by decide) (by decide)]
    exact hReprA.mono_hp le_rfl (fun a h1 h2 => hMem2 a (Or.inr ⟨h1, h2⟩))
  have hRB2 : st2.reg drvRBuf = st0.hp := by rw [hRg2 drvRBuf (by decide) (by decide)]; exact hRB1
  have hRP2' : st2.reg drvRPos = qBits.length := by simpa using hRP2
  have hExecA := WireCodecRT.compileEncSchema_spec (w := w) (fba := fbaOf w maxAddr)
    (csc := 3 * maxCallDepth) E.hLoaded.hRT E.hw advAS
    (maxR := maxRA) (lo := lo) (hp := st0.hp) (buf := st0.hp) (pos0 := qBits.length)
    (nWords := capWords) (st0 := st2)
    hC5 hFn2 hPC2 hAS
    (by decide) (by decide) (by decide) (by decide) (by decide)
    le_rfl
    (by rw [Nat.add_assoc]; exact (fits_fbaOf_iff E.hFitMax _).mpr (by rw [hFp2']; exact Nat.le_trans hFpMaxRA hLoMax))
    (by rw [hCS2']; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 E.hCallDepth))
    E.hLo hLoHp ((fits_fbaOf_iff E.hFitMax _).mpr (Nat.le_trans (Nat.le_add_right _ _) hHpB))
    (Or.inr (by rw [hFp2']; exact hFpMaxRA))
    (Or.inl le_rfl)
    ((fits_fbaOf_iff E.hFitMax _).mpr hHpB)
    (Or.inr (by rw [hFp2']; exact Nat.le_trans hFpMaxRA hLoHp))
    hRB2 hRP2' hReprA2 hEncA hFitTot hCapBits hBF2 (by simpa using hBZ2)
  rcases hExecA with ⟨k3, st3, hPure3, hk3, hHp3B, hFn3, hPC3, hFp3, hCS3,
    hHp3Eq, hB03, hPres3, hRg3, hRP3, hBF3, hBZ3, hSlice3, hPreBits3⟩
  have hStepALe : encStepBase advAS + encStepPerBit advAS * aBits.length ≤
      encStepBase advAS + encStepPerBit advAS * maxABits :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hALe) _
  have dA := DrvDet.of_pureStepsSafe E hPure3 hFp3 hCS3 (Nat.le_trans hk3 hStepALe) hHp3B
  have hSliceQ3 : BufSliceEq w st3.mem st0.hp 0 qBits := by
    intro k hk
    have hPre := hPreBits3 k hk
    have hOld : WireCodec.memBit w st2.mem st0.hp k = qBits[k] := by
      simpa [Nat.zero_add] using hSlice2 k hk
    simpa [Nat.zero_add] using hPre.trans hOld
  have hSliceTot : BufSliceEq w st3.mem st0.hp 0 (qBits ++ aBits) :=
    WireCodec.bufSliceEq_append hSliceQ3 (by simpa [Nat.zero_add] using hSlice3)
  have dAll : DrvDet E st0 st3 (drvEncodeAnsSteps capWords advQS advAS maxQBits maxABits) 0 capWords :=
    ((dPre.trans dQ).trans dA).weaken
      (Nat.le_of_eq (by dsimp only [drvEncodeAnsSteps]; ac_rfl))
      le_rfl le_rfl
  refine ⟨st3, hFn3, by simpa [stmtCodeLen_drvEncodeAns, Nat.add_assoc] using hPC3,
    hB03.trans (hB02.trans hB01), hHp3Eq.trans (hHp2Eq.trans hHp1),
    ?_, hRP3, hBF3, hSliceTot, hBZ3, ?_, ?_, dAll⟩
  · rw [hRg3 drvRBuf (by decide) (by decide)]; exact hRB2
  · intro a ha
    have h32 : st3.mem a = st2.mem a := hPres3 a
      (ha.elim (fun h => Or.inl (hFp2' ▸ h)) (fun h => Or.inr (hFp2' ▸ Nat.le_trans hFpMaxRA h.1)))
      (Or.inl (ha.elim (fun h => Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right drvFP drvScratch) (Nat.le_trans hLoSc0 hLoHp))) (fun h => h.2)))
    rw [h32, hMem2 a ha]
  · intro r hr hneB hneP
    rw [hRg3 r hr hneP, hRg2 r hr hneP, hRg1 r hr hneB hneP]

/-- Single FunVM function-call contract against a mathematical oracle computation `comp`
    restricted to `ansBW`-short `W` answers (`specAnsAt W ansBW`). -/
@[expose] def FunCallOk {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w : Nat) (ansBW : W.Domain → Nat) (oracleSem : OracleHandler W)
    (p : FProg) {fnId : Nat} (hFn : fnId < Array.size p)
    (fuel callDepth : Nat) (argVals : List FVal)
    {α : Type} (comp : OracleComp (unifSpec + W) α)
    (budget : FCost) (Post : α → FVal → Prop) : Prop :=
  FExecSafe w (restrictOracleHandler ansBW oracleSem) p fuel callDepth
    p[fnId].body (mkCalleeEnv argVals) ∧
  CoupledOnAns (W := W) ansBW
    (evalFStmt oracleSem p fuel p[fnId].body (mkCalleeEnv argVals))
    comp
    (fun r? y => ∃ env' c, r? = some (env', c) ∧ costLe c budget ∧ Post y (env' 0))

/-- Patch instruction `(drvFn, stopPC)` to `.yieldAdv` for `vmRunSafe_of_patched_local`. -/
private def patchProgAt (prog : VMProg) (drvFn stopPC : Nat) : VMProg :=
  if hFn : drvFn < prog.size then
    let fn := prog[drvFn]
    let fn' := if stopPC < fn.size then fn.setIfInBounds stopPC .yieldAdv else fn
    prog.setIfInBounds drvFn fn'
  else prog

private theorem patchProgAt_getElem?_ne (prog : VMProg) (drvFn stopPC f : Nat) (hne : f ≠ drvFn) :
    (patchProgAt prog drvFn stopPC)[f]? = prog[f]? := by
  unfold patchProgAt
  split
  · rename_i hFn
    let fn' := if stopPC < prog[drvFn].size then prog[drvFn].setIfInBounds stopPC .yieldAdv else prog[drvFn]
    change (prog.setIfInBounds drvFn fn')[f]? = prog[f]?
    by_cases hf : f < prog.size
    · have hf' : f < (prog.setIfInBounds drvFn fn').size := by simpa [Array.size_setIfInBounds] using hf
      rw [Array.getElem?_eq_getElem hf', Array.getElem?_eq_getElem hf, Array.getElem_setIfInBounds_ne]
      exact Ne.symm hne
    · have hf' : ¬(f < (prog.setIfInBounds drvFn fn').size) := by simpa [Array.size_setIfInBounds] using hf
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hf'), Array.getElem?_eq_none (Nat.le_of_not_lt hf)]
  · rfl

private theorem fetchInstr_patchProgAt_eq (prog : VMProg) (drvFn stopPC : Nat)
    (hFn : drvFn < prog.size) (hPC : stopPC < prog[drvFn].size) :
    fetchInstr (patchProgAt prog drvFn stopPC) drvFn stopPC = some .yieldAdv := by
  unfold fetchInstr patchProgAt
  simp only [hFn, ↓reduceDIte, hPC, ↓reduceIte]
  let fn' := prog[drvFn].setIfInBounds stopPC .yieldAdv
  have hDrv' : drvFn < (prog.setIfInBounds drvFn fn').size := by
    simpa [Array.size_setIfInBounds] using hFn
  rw [Array.getElem?_eq_getElem hDrv', Array.getElem_setIfInBounds_self]
  change (prog[drvFn].setIfInBounds stopPC .yieldAdv)[stopPC]? = some .yieldAdv
  have hPC' : stopPC < (prog[drvFn].setIfInBounds stopPC .yieldAdv).size := by
    simpa [Array.size_setIfInBounds] using hPC
  rw [Array.getElem?_eq_getElem hPC', Array.getElem_setIfInBounds_self]

private theorem fetchInstr_patchProgAt_ne (prog : VMProg) (drvFn stopPC f pc : Nat)
    (hNe : ¬(f = drvFn ∧ pc = stopPC)) :
    fetchInstr (patchProgAt prog drvFn stopPC) f pc = fetchInstr prog f pc := by
  by_cases hf : f = drvFn
  · subst hf
    have hpcNe : pc ≠ stopPC := fun h => hNe ⟨rfl, h⟩
    unfold fetchInstr patchProgAt
    split
    · rename_i hFn
      let fn' := if stopPC < prog[f].size then prog[f].setIfInBounds stopPC .yieldAdv else prog[f]
      have hDrv' : f < (prog.setIfInBounds f fn').size := by simpa [Array.size_setIfInBounds] using hFn
      rw [Array.getElem?_eq_getElem hDrv', Array.getElem?_eq_getElem hFn, Array.getElem_setIfInBounds_self]
      change fn'[pc]? = prog[f][pc]?
      dsimp only [fn']
      split
      · by_cases hpc : pc < prog[f].size
        · have hpc' : pc < (prog[f].setIfInBounds stopPC .yieldAdv).size := by simpa [Array.size_setIfInBounds] using hpc
          rw [Array.getElem?_eq_getElem hpc', Array.getElem?_eq_getElem hpc, Array.getElem_setIfInBounds_ne]
          exact Ne.symm hpcNe
        · have hpc' : ¬(pc < (prog[f].setIfInBounds stopPC .yieldAdv).size) := by simpa [Array.size_setIfInBounds] using hpc
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hpc'), Array.getElem?_eq_none (Nat.le_of_not_lt hpc)]
      · rfl
    · rfl
  · unfold fetchInstr; rw [patchProgAt_getElem?_ne prog drvFn stopPC f hf]

private theorem funProgLoaded_patchProgAt {w lo drvFn stopPC : Nat} {p : FProg} {prog : VMProg}
    (hL : FunProgLoaded w lo p (wireRTIdsAt (Array.size p)) prog)
    (hGe : Array.size p + 9 ≤ drvFn) :
    FunProgLoaded w lo p (wireRTIdsAt (Array.size p)) (patchProgAt prog drvFn stopPC) :=
  have hNeK : ∀ k < 9, Array.size p + k ≠ drvFn := fun k hk =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hGe)
  { hFn := fun i hi => by
      rw [patchProgAt_getElem?_ne prog drvFn stopPC i
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) hGe))]
      exact hL.hFn i hi
    hRT :=
      { allocZeroBuf := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 0 (by decide))).trans hL.hRT.allocZeroBuf
        writeBit := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 1 (by decide))).trans hL.hRT.writeBit
        readBit := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 2 (by decide))).trans hL.hRT.readBit
        encFixedBits := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 5 (by decide))).trans hL.hRT.encFixedBits
        decFixedBits := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 6 (by decide))).trans hL.hRT.decFixedBits
        encNat := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 3 (by decide))).trans hL.hRT.encNat
        decNat := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 4 (by decide))).trans hL.hRT.decNat
        encBytes := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 7 (by decide))).trans hL.hRT.encBytes
        decBytes := (patchProgAt_getElem?_ne prog drvFn stopPC _ (hNeK 8 (by decide))).trans hL.hRT.decBytes } }

/-- Bundled postcondition for one `FunVM` function call inside a driver function. -/
structure DrvCallPost (w lo maxAddr drvFn callPC : Nat) (p : FProg) (fnId : Nat)
    (budget : FCost) (st0 st' : VMState) (env' : FEnv) (c : FCost) : Prop where
  hCost : costLe c budget
  hFn : st'.curFn = drvFn
  hPC : st'.pc = callPC + 1
  hFp : st'.fp = drvFP
  hCS : st'.callStack = []
  hB0 : st'.bank0 = st0.bank0
  hStLe : st0.steps ≤ st'.steps
  hStB : st'.steps - st0.steps ≤ drvCallSteps p fnId budget
  hBkLe : st0.bulkWords ≤ st'.bulkWords
  hBkB : st'.bulkWords - st0.bulkWords ≤ budget.bulk
  hQLe : st0.queries ≤ st'.queries
  hQB : st'.queries - st0.queries ≤ budget.q
  hHpLe : st0.hp ≤ st'.hp
  hHpB : st'.hp - st0.hp ≤ budget.heap
  hHpMax : st'.hp ≤ maxAddr
  hPres : RegionPreserved (drvFP + drvScratch) lo st0.hp st0.mem st'.mem
  hRet : ReprFVal w st'.mem lo st'.hp (st'.reg drvScratch) (env' 0)
  hUnit : UnitAt lo st'

/-- Execute `.call fnId drvScratch` in a driver function `drvFn ≥ Array.size p + 9`, returning both
    the `vmRun` coupling against `comp` AND the full `CoreLink.VMRunSafe` continuation bridge via
    `vmRunSafe_of_patched_local`. -/
theorem drvCall_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn callPC fnId fuel callDepth : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W} {argVals : List FVal}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {budget : FCost} {Post : α → FVal → Prop}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p (wireRTIdsAt (Array.size p)))
    (hDrvGe : Array.size p + 9 ≤ drvFn) (hDrvLt : drvFn < prog.size)
    (hStopLt : callPC + 1 < prog[drvFn].size)
    (hOracle : OracleHandlerSoundOnAns ansBW w maxAnsWords (progStepMult p) oracleSem)
    (hFnId : fnId < Array.size p)
    (hFetchCall : fetchInstr prog drvFn callPC = some (.call fnId drvScratch))
    {st0 : VMState} (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = callPC)
    (hFp0 : st0.fp = drvFP) (hCS0 : st0.callStack = [])
    (hArity : argVals.length = p[fnId].arity)
    (hStackH : drvFP + drvScratch + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo)
    (hLoHp : lo ≤ st0.hp) (hHpB : st0.hp + budget.heap ≤ maxAddr)
    (hCSH : callDepth + 2 ≤ maxCallDepth)
    (hUnit : UnitAt lo st0)
    (hArgsRepr : ∀ i (hi : i < p[fnId].arity),
      ReprFVal w st0.mem lo st0.hp (st0.mem (drvFP + drvScratch + i))
        (argVals[i]'(hArity.symm ▸ hi)))
    (hCallOk : FunCallOk w ansBW oracleSem p hFnId fuel callDepth argVals comp budget Post) :
    ∃ joint : OracleComp (unifSpec + specAnsAt W ansBW) (Option (VMState × FEnv × FCost)),
      none ∉ support joint ∧
      (∀ runFuel, drvCallSteps p fnId budget ≤ runFuel →
        vmRun (W := specAnsAt W ansBW) w prog runFuel st0 =
          joint >>= fun
            | none => pure none
            | some (st', _, _) => vmRun (W := specAnsAt W ansBW) w prog (runFuel - (st'.steps - st0.steps)) st') ∧
      CoupledR (W := specAnsAt W ansBW) joint (simulateQ (restrictAnsAt (spec := W) ansBW) comp)
        (fun optX y => ∃ st' env' c, optX = some (st', env', c) ∧
          DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c ∧ Post y (env' 0)) ∧
      (∀ rem,
        (∀ st' env' c y,
          DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c →
          Post y (env' 0) →
          st'.steps - st0.steps ≤ rem →
          VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords (rem - (st'.steps - st0.steps)) st') →
        VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords rem st0) := by
  let W' := specAnsAt W ansBW
  let sem' := restrictOracleHandler ansBW oracleSem
  have hNE' : ∀ q : W'.Domain, Nonempty (W'.Range q) := fun q => ⟨⟨(E.hNE q).choose, (E.hNE q).choose_spec⟩⟩
  have hOr' := oracleHandlerSound_restrict hOracle
  have hCoupEval : CoupledR (W := W')
      (evalFStmt sem' p fuel p[fnId].body (mkCalleeEnv argVals))
      (simulateQ (restrictAnsAt (spec := W) ansBW) comp)
      (fun r? y => ∃ env' c, r? = some (env', c) ∧ costLe c budget ∧ Post y (env' 0)) := by
    have h := coupledR_of_coupledOnAns hCallOk.2
    rwa [simulateQ_restrictAnsAt_evalFStmt] at h
  have hEvalSup : ∀ r? ∈ support (evalFStmt sem' p fuel p[fnId].body (mkCalleeEnv argVals)),
      ∃ env' c y, r? = some (env', c) ∧ costLe c budget ∧ Post y (env' 0) := by
    rcases hCoupEval with ⟨cC, h1, _, hR⟩
    intro r? hr?
    rw [h1, support_map, Set.mem_image] at hr?
    rcases hr? with ⟨pair, hp, rfl⟩
    rcases hR pair hp with ⟨env', c, hEq, hCost, hPost⟩
    exact ⟨env', c, pair.2, hEq, hCost, hPost⟩
  have hNoNone : none ∉ support (evalFStmt sem' p fuel p[fnId].body (mkCalleeEnv argVals)) := by
    intro hN; rcases hEvalSup none hN with ⟨_, _, _, hEq, _⟩; cases hEq
  have hBud : ∀ env' c, some (env', c) ∈ support (evalFStmt sem' p fuel p[fnId].body (mkCalleeEnv argVals)) →
      costLe c budget := by
    intro env' c hM; rcases hEvalSup _ hM with ⟨_, _, _, hEq, hCost, _⟩
    cases hEq; exact hCost
  have hCallStepLe : progStepMult p * budget.steps + (p[fnId].nLocals - p[fnId].arity + 2) ≤
      drvCallSteps p fnId budget := by
    unfold drvCallSteps
    rw [Array.getElem?_eq_getElem hFnId]
    dsimp only [Option.map_some, Option.getD_some]
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le _ _) _) 2
  have mkPost : ∀ {st' : VMState} {env' : FEnv} {c : FCost},
      costLe c budget ∧ st'.curFn = drvFn ∧ st'.pc = callPC + 1 ∧ st'.fp = st0.fp ∧
      st'.callStack = st0.callStack ∧ st'.bank0 = st0.bank0 ∧
      st0.steps ≤ st'.steps ∧
      st'.steps - st0.steps ≤ progStepMult p * c.steps + (p[fnId].nLocals - p[fnId].arity + 2) ∧
      st0.bulkWords ≤ st'.bulkWords ∧ st'.bulkWords - st0.bulkWords ≤ c.bulk ∧
      st0.queries ≤ st'.queries ∧ st'.queries - st0.queries ≤ c.q ∧
      st0.hp ≤ st'.hp ∧ st'.hp - st0.hp ≤ c.heap ∧ st'.hp ≤ maxAddr ∧
      RegionPreserved (st0.fp + drvScratch) lo st0.hp st0.mem st'.mem ∧
      ReprFVal w st'.mem lo st'.hp (st'.mem (st0.fp + drvScratch)) (env' 0) ∧
      UnitAt lo st' →
      DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c := by
    intro st' env' c h
    rcases h with ⟨hC, hFn', hPC', hFp', hCS', hB0', hStLe, hStB, hBkLe, hBkB,
      hQLe, hQB, hHpLe, hHpB', hHpMax, hPres, hRet, hUnit'⟩
    have hMul : progStepMult p * c.steps ≤ progStepMult p * budget.steps := Nat.mul_le_mul_left _ hC.1
    exact
      { hCost := hC
        hFn := hFn'
        hPC := hPC'
        hFp := hFp'.trans hFp0
        hCS := hCS'.trans hCS0
        hB0 := hB0'
        hStLe := hStLe
        hStB := Nat.le_trans hStB (Nat.le_trans (Nat.add_le_add_right hMul _) hCallStepLe)
        hBkLe := hBkLe
        hBkB := Nat.le_trans hBkB hC.2.1
        hQLe := hQLe
        hQB := Nat.le_trans hQB hC.2.2.1
        hHpLe := hHpLe
        hHpB := Nat.le_trans hHpB' hC.2.2.2
        hHpMax := hHpMax
        hPres := hFp0 ▸ hPres
        hRet := by simpa [VMState.reg, hFp', hFp0] using hRet
        hUnit := hUnit' }
  -- 1. Soundness on real `prog` for `vmRun` and `CoupledR`.
  rcases compileFProg_sound (W := W') (maxAddr := maxAddr) (maxCallDepth := maxCallDepth)
      (maxAnsWords := maxAnsWords) E.hw E.hLo E.hFitLo E.hFitMax E.hProgWF E.hLoaded hOr' hNE'
      E.hMaxLoc E.hFnCodeFit hFnId hFetchCall hFn0 hPC0 hArity
      (by rw [hFp0]; exact hStackH) hLoHp (Nat.le_trans (Nat.le_add_right st0.hp budget.heap) hHpB) (by rw [hCS0]; simpa using hCSH) hUnit
      (by rw [hFp0]; exact hArgsRepr) hCallOk.1 hNoNone hBud hHpB with
    ⟨joint, hMarg, hNoNoneJ, hSupJ, hRunJ, _⟩
  have hCoupJoint : CoupledR (W := W') joint (simulateQ (restrictAnsAt (spec := W) ansBW) comp)
      (fun optX y => ∃ st' env' c, optX = some (st', env', c) ∧
        DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c ∧ Post y (env' 0)) := by
    have hPull := coupledR_pullback_left (f := Option.map fun x : VMState × FEnv × FCost => (x.2.1, x.2.2))
      (hMarg ▸ hCoupEval)
    exact coupledR_weaken hPull fun optX y ⟨hMemJ, env', c, hEqF, _, hPost⟩ => by
      cases optX with
      | none => exact False.elim (hNoNoneJ hMemJ)
      | some triple =>
          rcases triple with ⟨st', e1, c1⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEqF
          rcases hEqF with ⟨rfl, rfl⟩
          exact ⟨st', e1, c1, rfl, mkPost (hSupJ st' e1 c1 hMemJ), hPost⟩
  -- 2. Soundness on `patchProgAt prog drvFn (callPC + 1)` for `VMRunSafe`.
  let prog' := patchProgAt prog drvFn (callPC + 1)
  have hAgree : ∀ f pc, ¬(f = drvFn ∧ pc = callPC + 1) → fetchInstr prog' f pc = fetchInstr prog f pc :=
    fun f pc hNe => fetchInstr_patchProgAt_ne prog drvFn (callPC + 1) f pc hNe
  have hStop : fetchInstr prog' drvFn (callPC + 1) = some .yieldAdv :=
    fetchInstr_patchProgAt_eq prog drvFn (callPC + 1) hDrvLt hStopLt
  have hFetchCall' : fetchInstr prog' drvFn callPC = some (.call fnId drvScratch) := by
    rw [hAgree drvFn callPC (fun h => Nat.ne_of_lt (Nat.lt_succ_self callPC) h.2)]; exact hFetchCall
  rcases compileFProg_sound (W := W') (maxAddr := maxAddr) (maxCallDepth := maxCallDepth)
      (maxAnsWords := maxAnsWords) E.hw E.hLo E.hFitLo E.hFitMax E.hProgWF
      (funProgLoaded_patchProgAt E.hLoaded hDrvGe) hOr' hNE'
      E.hMaxLoc E.hFnCodeFit hFnId hFetchCall' hFn0 hPC0 hArity
      (by rw [hFp0]; exact hStackH) hLoHp (Nat.le_trans (Nat.le_add_right st0.hp budget.heap) hHpB) (by rw [hCS0]; simpa using hCSH) hUnit
      (by rw [hFp0]; exact hArgsRepr) hCallOk.1 hNoNone hBud hHpB with
    ⟨joint', hMarg', hNoNoneJ', hSupJ', hRunJ', hSafeJ'⟩
  refine ⟨joint, hNoNoneJ, fun runFuel hF => hRunJ runFuel (Nat.le_trans hCallStepLe hF), hCoupJoint, ?_⟩
  intro rem hCont
  let pf := drvCallSteps p fnId budget + 1
  have hYieldAt : ∀ st' env' c, some (st', env', c) ∈ support joint' →
      vmStep (W := W') w prog' st' = pure (some (.yielded
        { st' with
          pc := st'.pc + 1
          advSite := st'.reg 0
          qPtr := st'.reg 1
          qLen := st'.reg 2
          outPtr := st'.reg 3
          outLen := st'.reg 4
          steps := st'.steps + 1 })) := by
    intro st' env' c hM
    have hP := mkPost (hSupJ' st' env' c hM)
    simp [vmStep, hP.hFn, hP.hPC, hStop]
  have hDrv4 : drvFP + 4 ≤ maxAddr :=
    fp_reg_le (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hStackH)) (drv_lo_le_max hLoHp hHpB)) (by decide)
  have hSafeP : RunSafeOn (W := W') w prog'
      (LocalStepSafe (W := W') w maxAddr maxCallDepth maxAnsWords)
      (fun r => match r with | .yielded _ => True | _ => False) pf st0 := by
    apply hSafeJ'
    intro st' env' c hM _
    have hP := mkPost (hSupJ' st' env' c hM)
    have hPfPos : 1 ≤ pf - (st'.steps - st0.steps) :=
      Nat.le_sub_of_add_le' (Nat.add_le_add_right hP.hStB 1)
    obtain ⟨f', hf'⟩ : ∃ f', pf - (st'.steps - st0.steps) = f' + 1 := ⟨pf - (st'.steps - st0.steps) - 1, (Nat.sub_add_cancel hPfPos).symm⟩
    rw [hf']
    refine ⟨.yieldAdv, by rw [hP.hFn, hP.hPC]; exact hStop,
      ⟨by rw [hP.hFp]; exact Nat.le_trans (Nat.le_add_right drvFP 4) hDrv4, by rw [hP.hCS]; simp, by dsimp only [LocalInstrSafe]; rw [hP.hFp]; exact hDrv4⟩,
      fun r? hr? => ?_⟩
    rw [hYieldAt st' env' c hM] at hr?
    simp only [support_pure, Set.mem_singleton_iff] at hr?; subst hr?; trivial
  apply vmRunSafe_of_patched_local E.hw E.hWF E.hProgFit E.hFitFrameMax E.hStackCap hAgree hStop rem hSafeP
  intro r? hr?
  rw [hRunJ' pf (Nat.le_trans hCallStepLe (Nat.le_succ _)), mem_support_bind_iff] at hr?
  rcases hr? with ⟨optX, hMemX, hMemR⟩
  cases optX with
  | none => exact False.elim (hNoNoneJ' hMemX)
  | some triple =>
      rcases triple with ⟨st', env', c⟩
      dsimp only at hMemR
      have hP := mkPost (hSupJ' st' env' c hMemX)
      have hPfPos : 1 ≤ pf - (st'.steps - st0.steps) :=
        Nat.le_sub_of_add_le' (Nat.add_le_add_right hP.hStB 1)
      obtain ⟨f', hf'⟩ : ∃ f', pf - (st'.steps - st0.steps) = f' + 1 := ⟨pf - (st'.steps - st0.steps) - 1, (Nat.sub_add_cancel hPfPos).symm⟩
      rw [hf', vmRun, hYieldAt st' env' c hMemX, pure_bind, support_pure, Set.mem_singleton_iff] at hMemR
      subst hMemR
      intro hLe
      have hEvalMem : some (env', c) ∈ support (evalFStmt sem' p fuel p[fnId].body (mkCalleeEnv argVals)) := by
        rw [← hMarg', support_map, Set.mem_image]
        exact ⟨some (st', env', c), hMemX, rfl⟩
      rcases hEvalSup _ hEvalMem with ⟨_, _, y, hEqE, _, hPostY⟩
      cases hEqE
      have hSubEq : st'.steps + 1 - (st0.steps + 1) = st'.steps - st0.steps := Nat.succ_sub_succ st'.steps st0.steps
      rw [hSubEq] at hLe ⊢
      have hContV := hCont st' env' c y hP hPostY hLe
      exact vmRunSafe_of_sameExec (st2 := st') ⟨rfl, hP.hPC.symm, rfl, rfl, rfl, rfl, rfl⟩ hContV

end DriverBlocks

/-! ## Section 4: Coroutine Combinators & Shared Loop Soundness -/

section CoroCombinators
open scoped Soundness1

abbrev yieldState (st : VMState) : VMState :=
  { st with
    pc := st.pc + 1
    advSite := st.reg 0
    qPtr := st.reg 1
    qLen := st.reg 2
    outPtr := st.reg 3
    outLen := st.reg 4
    steps := st.steps + 1 }

theorem vmRun_yielded_steps_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} {fuel : Nat} {st stY : VMState}
    (h : some (.yielded stY) ∈ support (vmRun (W := W) w prog fuel st)) :
    st.steps ≤ stY.steps :=
  Nat.le_of_lt (vmRun_yielded_steps_gt h)

theorem oracleComp_bind_congr {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {m : OracleComp spec α} {k₁ k₂ : α → OracleComp spec β}
    (h : ∀ a ∈ support m, k₁ a = k₂ a) :
    (m >>= k₁) = (m >>= k₂) := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [h a (by simp)]
  | query_bind t k ih =>
      simp only [bind_assoc]
      congr 1; funext x
      exact ih x fun a ha => h a (by rw [mem_support_bind_iff]; exact ⟨x, by simp, ha⟩)

theorem DrvDet.coro {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {AdvSt α : Type}
    {w vmBase lo maxAddr maxCallDepth maxAnsWords sB bB hB yf sf curSite : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    {E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt}
    {st0 st1 : VMState} {cur : AdvCursor AdvSt}
    {specComp : OracleComp (unifSpec + specAnsAt W ansBW) α}
    {Post : Option (VMCoroResult AdvSt) → α → Prop}
    (d : DrvDet E st0 st1 sB bB hB)
    (hB0Ready : match cur with | .ready _ => st1.bank0 = st0.bank0 | _ => True)
    (hFuel : sB ≤ sf)
    (hCont :
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) (sf - (st1.steps - st0.steps)) st1 curSite cur ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) (sf - (st1.steps - st0.steps)) st1 cur)
        specComp Post) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st0 curSite cur ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 cur)
      specComp Post := by
  have hRunEq := d.hRun sf hFuel
  have hSubY : ∀ stY, some (.yielded stY) ∈ support (vmRun (W := specAnsAt W ansBW) w prog (sf - (st1.steps - st0.steps)) st1) →
      sf - (stY.steps - st0.steps) = sf - (st1.steps - st0.steps) - (stY.steps - st1.steps) :=
    fun stY hY => (nat_sub_sub_chain d.hStLe (vmRun_yielded_steps_le hY)).symm
  constructor
  · rcases hCont.1 with ⟨hSafe1, hAfter1⟩
    refine ⟨d.hSafe sf (fun _ => hSafe1), fun r? hr? => ?_⟩
    rw [hRunEq] at hr?
    have hA := hAfter1 r? hr?
    cases r? with
    | none => trivial
    | some res =>
        cases res with
        | running _ | halted _ _ _ => trivial
        | paused stP _ _ =>
            cases cur with
            | ready _ =>
                intro a ha; exact (hA a ha).trans (congrFun hB0Ready a)
            | awaitingAns _ | halted => trivial
        | yielded stY =>
            rcases hA with ⟨hSite, hReady, hNext⟩
            refine ⟨hSite, ?_, ?_⟩
            · cases cur with
              | ready _ => intro a ha; exact (hReady a ha).trans (congrFun hB0Ready a)
              | awaitingAns _ | halted => trivial
            · cases cur with
              | ready aSt =>
                  dsimp only at hNext ⊢
                  intro op? hop?
                  have hOp := hNext op? hop?
                  cases op? with
                  | none => trivial
                  | some op => cases op <;> (rw [hSubY stY hr?]; exact hOp)
              | awaitingAns res =>
                  dsimp only at hNext ⊢
                  cases hR : res stY.bank0 stY.outLen with
                  | none => trivial
                  | some aSt =>
                      simp only [hR] at hNext
                      intro op? hop?
                      have hOp := hNext op? hop?
                      cases op? with
                      | none => trivial
                      | some op => cases op <;> (rw [hSubY stY hr?]; exact hOp)
              | halted => trivial
  · have hEqW : vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 cur =
        vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) (sf - (st1.steps - st0.steps)) st1 cur := by
      simp only [vmRunWithAdv, hRunEq]
      apply oracleComp_bind_congr
      intro r? hr?
      cases r? with
      | none => rfl
      | some res =>
          cases res with
          | running _ | halted _ _ _ | paused _ _ _ => rfl
          | yielded stY =>
              dsimp only
              split
              · rfl
              · apply oracleComp_bind_congr
                intro op? _
                cases op? with
                | none => rfl
                | some op => cases op <;> simp only [hSubY stY hr?]
    rw [hEqW]
    exact hCont.2

theorem drvCall_coro {ιW : Type} {W : OracleSpec ιW}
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
    (hCont : ∀ st' env' c y,
      DrvCallPost w lo maxAddr drvFn callPC p fnId budget st0 st' env' c →
      CallPost y (env' 0) →
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) (sf - (st'.steps - st0.steps)) st' curSite cur ∧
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
  · refine ⟨hSafeJ sf fun st' env' c y hP hPost _ => (hCont st' env' c y hP hPost).1.1, fun r? hr? => ?_⟩
    rw [hRunJ sf hFuel, mem_support_bind_iff] at hr?
    rcases hr? with ⟨optX, hMemX, hMemR⟩
    rcases hJointSup optX hMemX with ⟨st', env', c, y, rfl, hP, hPost⟩
    dsimp only at hMemR
    have hAfter := (hCont st' env' c y hP hPost).1.2 r? hMemR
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
                  intro op? hop?
                  have hOp := hNext op? hop?
                  cases op? with
                  | none => trivial
                  | some op => cases op <;> (rw [hSubY]; exact hOp)
              | awaitingAns res =>
                  dsimp only at hNext ⊢
                  cases hR : res stY.bank0 stY.outLen with
                  | none => trivial
                  | some aSt =>
                      simp only [hR] at hNext
                      intro op? hop?
                      have hOp := hNext op? hop?
                      cases op? with
                      | none => trivial
                      | some op => cases op <;> (rw [hSubY]; exact hOp)
              | halted => trivial
  · have hEqW : vmRunWithAdv (W := W') w prog burst (yf + 1) sf st0 cur =
        joint >>= fun
          | none => pure none
          | some (st', _, _) => vmRunWithAdv (W := W') w prog burst (yf + 1) (sf - (st'.steps - st0.steps)) st' cur := by
      simp only [vmRunWithAdv, hRunJ sf hFuel, bind_assoc]
      apply oracleComp_bind_congr
      intro optX hMemX
      rcases hJointSup optX hMemX with ⟨st', env', c, _, rfl, hP, _⟩
      dsimp only
      apply oracleComp_bind_congr
      intro r? hMemR
      cases r? with
      | none => rfl
      | some res =>
          cases res with
          | running _ | halted _ _ _ | paused _ _ _ => rfl
          | yielded stY =>
              have hSubY : sf - (stY.steps - st0.steps) = sf - (st'.steps - st0.steps) - (stY.steps - st'.steps) :=
                (nat_sub_sub_chain hP.hStLe (vmRun_yielded_steps_le hMemR)).symm
              dsimp only
              split
              · rfl
              · apply oracleComp_bind_congr
                intro op? _
                cases op? with
                | none => rfl
                | some op => cases op <;> simp only [hSubY]
    rw [hEqW]
    exact coupledR_bind hCoupJ fun optX y ⟨st', env', c, hEq, hP, hPost⟩ => by
      subst hEq; exact (hCont st' env' c y hP hPost).2

private theorem mem_support_simulateQ_liftCoins {ιW : Type} {W : OracleSpec ιW} {α : Type}
    (c : OracleComp unifSpec α) (x : α) :
    x ∈ support (simulateQ (liftCoins W) c) → x ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      intro h
      simp only [simulateQ_bind, simulateQ_query, liftCoins, mem_support_bind_iff] at h
      rcases h with ⟨v, _, hv⟩
      rw [mem_support_bind_iff]
      exact ⟨v, by simp, ih v hv⟩

/-- Execute a single `.yieldAdv` instruction and dispatch the adversary burst `burst aSt` coupled
    with `splitBurst oa` via `Bank0CoroRefines` and `Bank0BurstSafe`, passing
    `CompYield.query q kq ∈ support (splitBurst oa)` to `hQuery` for `queryCostWithin_splitBurst`. -/
theorem drvYield_coro {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {AdvSt α : Type}
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords drvFn yieldPC yf sf curSite qMax : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    {aSt : AdvSt} {oa : OracleComp (unifSpec + G) Bool}
    {kSpec : CompYield G Bool → OracleComp (unifSpec + specAnsAt W ansBW) α}
    {EndPost : Option (VMCoroResult AdvSt) → α → Prop}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hLawG : LawfulBitCodec G.Domain)
    (hRef : Bank0CoroRefines w ansBG burst qMax aSt oa)
    (hBSafe : Bank0BurstSafe G w addrBound n_adv ansBG burst)
    {st : VMState} {cur : AdvCursor AdvSt}
    (hFetch : fetchInstr prog drvFn yieldPC = some .yieldAdv)
    (hFn : st.curFn = drvFn) (hPC : st.pc = yieldPC)
    (hFp : st.fp = drvFP) (hCS : st.callStack = [])
    (hMax4 : drvFP + 4 ≤ maxAddr)
    (hSite : st.reg 0 = curSite)
    (hCur : match cur with
      | .ready a0 => a0 = aSt
      | .awaitingAns res => res st.bank0 (st.reg 4) = some aSt
      | .halted => False)
    (hFuel : 1 ≤ sf)
    (hQuery : ∀ q' (_hqEq : qMax = q' + 1) (q : G.Domain) (kq : G.Range q → OracleComp (unifSpec + G) Bool)
      site qPtr qLen outPtr b0 res,
      CompYield.query q kq ∈ support (splitBurst oa) →
      site ≠ 0 → qLen ≤ n_adv → Fits w (qLen + (w - 1)) →
      (0 < qLen → qPtr + wordsFor w qLen ≤ addrBound) →
      ValUnpacked w b0 qPtr qLen q →
      (∀ a : G.Range q, ShortAnsAt G ansBG q a →
        let ansBits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
        (0 < ansBits.length → outPtr + wordsFor w ansBits.length ≤ addrBound) ∧
        ∃ aSt', res (writeWords b0 outPtr (packBits w ansBits)) ansBits.length = some aSt' ∧
          Bank0CoroRefines w ansBG burst q' aSt' (kq a)) →
      (∀ a, Fits w (b0 a)) →
      let stNext := setYieldRegs (yieldState st) site qPtr qLen outPtr 0 b0;
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf (sf - 1) stNext site (.awaitingAns res) ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst yf (sf - 1) stNext (.awaitingAns res))
        (kSpec (.query q kq)) EndPost)
    (hHalt : ∀ (aOut : Bool) aPtr aLen b0,
      aLen = 1 → Fits w (aLen + (w - 1)) → aPtr + wordsFor w aLen ≤ addrBound →
      ValUnpacked w b0 aPtr aLen aOut → (∀ a, Fits w (b0 a)) →
      let stNext := setYieldRegs (yieldState st) 0 aPtr aLen 0 0 b0;
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf (sf - 1) stNext 0 .halted ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst yf (sf - 1) stNext .halted)
        (kSpec (.halt aOut)) EndPost) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st curSite cur ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st cur)
      (simulateQ (liftCoins (specAnsAt W ansBW)) (splitBurst oa) >>= kSpec) EndPost := by
  let W' := specAnsAt W ansBW
  let stY : VMState := yieldState st
  have hStepY : vmStep (W := W') w prog st = pure (some (.yielded stY)) := by
    simp [vmStep, hFn, hPC, hFetch, stY]
  obtain ⟨sf', rfl⟩ : ∃ sf', sf = sf' + 1 := ⟨sf - 1, (Nat.sub_add_cancel hFuel).symm⟩
  have hRunY : vmRun (W := W') w prog (sf' + 1) st = pure (some (.yielded stY)) := by
    simp [vmRun, hStepY]
  unfold Bank0CoroRefines at hRef
  rcases hRef with ⟨cw, hBurstEq, hSplitEq, hSupCW⟩
  have hCoupBurst : CoupledR (W := W')
      (simulateQ (liftCoins W') (burst aSt))
      (simulateQ (liftCoins W') (splitBurst oa))
      (fun op? y => (op?, y) ∈ support cw ∧ op? ∈ support (burst aSt)) := by
    refine ⟨simulateQ (liftCoins W') cw, ?_, ?_, ?_⟩
    · rw [hBurstEq, simulateQ_map]
    · rw [hSplitEq, simulateQ_map]
    · intro p hp
      have hMemCW : p ∈ support cw := mem_support_simulateQ_liftCoins cw p hp
      refine ⟨hMemCW, ?_⟩
      rw [hBurstEq, support_map, Set.mem_image]
      exact ⟨p, hMemCW, rfl⟩
  have hSub1 : sf' + 1 - (stY.steps - st.steps) = sf' := by simp [stY]
  have hSfEq : sf' + 1 - 1 = sf' := Nat.add_sub_cancel sf' 1
  have hBranch : ∀ op? y, (op?, y) ∈ support cw → op? ∈ support (burst aSt) →
      match op? with
      | none => False
      | some (.query site qPtr qLen outPtr b0 res) =>
          VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf sf'
            (setYieldRegs stY site qPtr qLen outPtr 0 b0) site (.awaitingAns res) ∧
          CoupledR (W := W')
            (vmRunWithAdv (W := W') w prog burst yf sf'
              (setYieldRegs stY site qPtr qLen outPtr 0 b0) (.awaitingAns res))
            (kSpec y) EndPost
      | some (.halt aPtr aLen b0) =>
          VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf sf'
            (setYieldRegs stY 0 aPtr aLen 0 0 b0) 0 .halted ∧
          CoupledR (W := W')
            (vmRunWithAdv (W := W') w prog burst yf sf'
              (setYieldRegs stY 0 aPtr aLen 0 0 b0) .halted)
            (kSpec y) EndPost := by
    intro op? y hMemCW hop?
    have hS := hBSafe aSt op? hop?
    have hRel := hSupCW (op?, y) hMemCW
    have hMemSplit : y ∈ support (splitBurst oa) := by
      rw [hSplitEq, support_map, Set.mem_image]
      exact ⟨(op?, y), hMemCW, rfl⟩
    cases y with
    | halt aOut =>
        rcases hRel with ⟨aPtr, aLen, b0, rfl, hUnp, hFitA⟩
        rcases hS with ⟨hLen1, _, hPtrB, hFitB0⟩
        simpa [hSfEq] using hHalt aOut aPtr aLen b0 hLen1 hFitA hPtrB hUnp hFitB0
    | query q kq =>
        cases qMax with
        | zero => exact False.elim hRel
        | succ q' =>
            rcases hRel with ⟨site, qPtr, qLen, outPtr, b0, res, rfl, hSiteNe, hUnp, hFitQ, hAns⟩
            rcases hS with ⟨_, hQLen, _, hQPtrB, ⟨q0, hUnp0, hOutB0⟩, hFitB0⟩
            have hQEq : q0 = q := by
              have hEnc : BitCodec.encode q0 = BitCodec.encode q := hUnp0.2.symm.trans hUnp.2
              have hDec0 := hLawG q0 []
              have hDec1 := hLawG q []
              rw [List.append_nil, hEnc] at hDec0
              rw [List.append_nil] at hDec1
              have hEq := hDec0.symm.trans hDec1
              cases hEq; rfl
            subst hQEq
            simpa [hSfEq] using hQuery q' rfl q0 kq site qPtr qLen outPtr b0 res
              hMemSplit hSiteNe hQLen hFitQ hQPtrB hUnp
              (fun a hShort => ⟨hOutB0 a hShort, hAns a hShort⟩) hFitB0
  constructor
  · have hSafeStep : VMStepSafe (W := W') w vmBase layout prog st maxAnsWords .yieldAdv :=
      ⟨E.hw, E.hWF, E.hProgFit, hFn ▸ hPC ▸ hFetch, E.fitFrame (Nat.zero_le _),
       E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) (by rw [hFp]; exact hMax4)),
       by rw [hCS]; simp, E.fitFrame2 (by rw [hFp]; exact hMax4)⟩
    refine ⟨⟨.yieldAdv, hSafeStep, fun r? hr? => ?_⟩, fun r? hr? => ?_⟩
    · rw [hStepY, support_pure, Set.mem_singleton_iff] at hr?; subst hr?
      exact ⟨E.fitFrame2 (by change st.fp + 4 ≤ maxAddr; rw [hFp]; exact hMax4), by simp [stY, hCS]⟩
    · rw [hRunY, support_pure, Set.mem_singleton_iff] at hr?; subst hr?
      refine ⟨hSite, ?_, ?_⟩
      · cases cur with | ready _ => intro _ _; rfl | awaitingAns _ | halted => trivial
      · have hNext : ∀ op? ∈ support (burst aSt), match op? with
            | none => True
            | some (.query site qPtr qLen outPtr b0 res) =>
                VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf (sf' + 1 - (stY.steps - st.steps))
                  (setYieldRegs stY site qPtr qLen outPtr 0 b0) site (.awaitingAns res)
            | some (.halt aPtr aLen b0) =>
                VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf (sf' + 1 - (stY.steps - st.steps))
                  (setYieldRegs stY 0 aPtr aLen 0 0 b0) 0 .halted := by
          intro op? hop?
          have hop?' := hop?
          rw [hBurstEq, support_map, Set.mem_image] at hop?'
          rcases hop?' with ⟨⟨op1, y⟩, hMemCW, hEqOp⟩
          dsimp only at hEqOp; subst hEqOp
          have hB := hBranch op1 y hMemCW hop?
          cases op1 with
          | none => exact False.elim hB
          | some op =>
              cases op with
              | query site qPtr qLen outPtr b0 res => rw [hSub1]; exact hB.1
              | halt aPtr aLen b0 => rw [hSub1]; exact hB.1
        cases cur with
        | ready a0 =>
            dsimp only at hCur ⊢; subst hCur; exact hNext
        | awaitingAns res =>
            dsimp only at hCur ⊢
            change match res st.bank0 (st.reg 4) with | none => True | some aSt => _
            rw [hCur]; exact hNext
        | halted => exact False.elim hCur
  · have hEqW : vmRunWithAdv (W := W') w prog burst (yf + 1) (sf' + 1) st cur =
        simulateQ (liftCoins W') (burst aSt) >>= fun op? =>
          match op? with
          | none => pure none
          | some (.query site qPtr qLen outPtr b0 res) =>
              vmRunWithAdv (W := W') w prog burst yf sf'
                (setYieldRegs stY site qPtr qLen outPtr 0 b0) (.awaitingAns res)
          | some (.halt aPtr aLen b0) =>
              vmRunWithAdv (W := W') w prog burst yf sf'
                (setYieldRegs stY 0 aPtr aLen 0 0 b0) .halted := by
      simp only [vmRunWithAdv, hRunY, pure_bind]
      cases cur with
      | ready a0 =>
          dsimp only at hCur ⊢; subst hCur
          apply oracleComp_bind_congr; intro op? _; cases op? with | none => rfl | some op => cases op <;> simp only [hSub1]
      | awaitingAns res =>
          dsimp only at hCur ⊢
          have hCur' : res stY.bank0 stY.outLen = some aSt := hCur
          rw [hCur']; dsimp only
          apply oracleComp_bind_congr; intro op? _; cases op? with | none => rfl | some op => cases op <;> simp only [hSub1]
      | halted => exact False.elim hCur
    exact hEqW.symm ▸ coupledR_bind hCoupBurst fun op? y ⟨hMemCW, hop?⟩ => by
      have hB := hBranch op? y hMemCW hop?
      cases op? with
      | none => exact False.elim hB
      | some op => cases op <;> exact hB.2

/-- Execute `.stop kind drvRBuf drvRPos` at `(drvFn, stopPC)`, proving both `VMCoroSafe` and
    `CoupledR` against `pure y` (accounting for the `wordsFor w len` bulkWords increment). -/
theorem drvStop_coro {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {AdvSt α : Type}
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn stopPC yf sf curSite : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    {kind : VMStopKind} {st : VMState} {cur : AdvCursor AdvSt}
    {y : α} {EndPost : Option (VMCoroResult AdvSt) → α → Prop}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hFetch : fetchInstr prog drvFn stopPC = some (.stop kind drvRBuf drvRPos))
    (hFn : st.curFn = drvFn) (hPC : st.pc = stopPC)
    (hFp : st.fp = drvFP) (hCS : st.callStack = [])
    (hMaxSc : drvFP + drvScratch ≤ maxAddr)
    (hBufEnd : st.reg drvRBuf + wordsFor w (st.reg drvRPos) ≤ maxAddr)
    (hFuel : 1 ≤ sf)
    (hPost :
      let stS := { st with steps := st.steps + 1, bulkWords := st.bulkWords + wordsFor w (st.reg drvRPos) };
      match kind with
      | .halt => EndPost (some (.halted stS (st.reg drvRBuf) (st.reg drvRPos) cur)) y
      | .pause => EndPost (some (.paused stS (st.reg drvRBuf) (st.reg drvRPos) cur)) y) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st curSite cur ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st cur)
      (pure y) EndPost := by
  let W' := specAnsAt W ansBW
  let stS : VMState := { st with steps := st.steps + 1, bulkWords := st.bulkWords + wordsFor w (st.reg drvRPos) }
  obtain ⟨sf', rfl⟩ := nat_sub_eq_succ (q' := 0) hFuel
  have hSafeStep : VMStepSafe (W := W') w vmBase layout prog st maxAnsWords (.stop kind drvRBuf drvRPos) :=
    ⟨E.hw, E.hWF, E.hProgFit, hFn ▸ hPC ▸ hFetch, E.fitFrame (Nat.zero_le _),
     E.fitFrame (hFp ▸ Nat.le_trans (Nat.le_add_right _ _) hMaxSc), by rw [hCS]; simp,
     ⟨E.fitFrame2 (hFp ▸ fp_reg_le hMaxSc (by decide)), E.fitFrame2 (hFp ▸ fp_reg_le hMaxSc (by decide)),
      E.fitFrame (Nat.le_trans (Nat.le_add_right _ _) hBufEnd)⟩⟩
  cases kind with
  | halt =>
      have hStepS : vmStep (W := W') w prog st = pure (some (.halted stS (st.reg drvRBuf) (st.reg drvRPos))) := by
        simp [vmStep, hFn, hPC, hFetch, stS]
      have hRunS : vmRun (W := W') w prog (sf' + 1) st = pure (some (.halted stS (st.reg drvRBuf) (st.reg drvRPos))) := by
        simp [vmRun, hStepS]
      constructor
      · refine ⟨⟨.stop .halt drvRBuf drvRPos, hSafeStep, fun r? hr? => ?_⟩, fun r? hr? => ?_⟩
        · rw [hStepS, support_pure, Set.mem_singleton_iff] at hr?; subst hr?
          exact E.fitFrame2 hBufEnd
        · rw [hRunS, support_pure, Set.mem_singleton_iff] at hr?; subst hr?; trivial
      · have hEqW : vmRunWithAdv (W := W') w prog burst (yf + 1) (sf' + 1) st cur =
            pure (some (.halted stS (st.reg drvRBuf) (st.reg drvRPos) cur)) := by
          simp [vmRunWithAdv, hRunS]
        rw [hEqW]
        refine ⟨pure (some (.halted stS (st.reg drvRBuf) (st.reg drvRPos) cur), y), by simp, by simp, fun p hp => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
        exact hPost
  | pause =>
      have hStepS : vmStep (W := W') w prog st = pure (some (.paused stS (st.reg drvRBuf) (st.reg drvRPos))) := by
        simp [vmStep, hFn, hPC, hFetch, stS]
      have hRunS : vmRun (W := W') w prog (sf' + 1) st = pure (some (.paused stS (st.reg drvRBuf) (st.reg drvRPos))) := by
        simp [vmRun, hStepS]
      constructor
      · refine ⟨⟨.stop .pause drvRBuf drvRPos, hSafeStep, fun r? hr? => ?_⟩, fun r? hr? => ?_⟩
        · rw [hStepS, support_pure, Set.mem_singleton_iff] at hr?; subst hr?
          exact E.fitFrame2 hBufEnd
        · rw [hRunS, support_pure, Set.mem_singleton_iff] at hr?; subst hr?
          cases cur with | ready _ => intro _ _; rfl | awaitingAns _ | halted => trivial
      · have hEqW : vmRunWithAdv (W := W') w prog burst (yf + 1) (sf' + 1) st cur =
            pure (some (.paused stS (st.reg drvRBuf) (st.reg drvRPos) cur)) := by
          simp [vmRunWithAdv, hRunS]
        rw [hEqW]
        refine ⟨pure (some (.paused stS (st.reg drvRBuf) (st.reg drvRPos) cur), y), by simp, by simp, fun p hp => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
        exact hPost

end CoroCombinators

section SharedLoop
open scoped Soundness1

/-- `restrictAnsAt` commutes with `liftCoins` (`unifSpec` queries pass through unchanged). -/
theorem simulateQ_restrictAnsAt_liftCoins {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) {α : Type} (c : OracleComp unifSpec α) :
    simulateQ (restrictAnsAt (spec := W) ansBW) (simulateQ (liftCoins W) c) =
      simulateQ (liftCoins (specAnsAt W ansBW)) c := by
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, liftCoins]
      congr 1; funext x; exact ih x

theorem fetchInstr_pc_lt {prog : VMProg} {fnId pc : Nat} {ins : VMInstr}
    (hFn : fnId < prog.size) (h : fetchInstr prog fnId pc = some ins) :
    pc < (prog[fnId]'hFn).size := by
  unfold fetchInstr at h; rw [Array.getElem?_eq_getElem hFn] at h
  change (prog[fnId]'hFn)[pc]? = some ins at h
  by_contra hGe
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hGe)] at h; cases h

theorem bufOfBank0Copy {w ptr len buf : Nat} {α : Type} [BitCodec α] {x : α}
    {mem b0 : Nat → Nat} (hw : 0 < w)
    (hCopy : ∀ j < wordsFor w len, mem (buf + j) = b0 (ptr + j))
    (hUnp : ValUnpacked w b0 ptr len x) (hFitB0 : ∀ a, Fits w (b0 a)) :
    BufFits w mem buf (wordsFor w (BitCodec.encode x).length) ∧
    BufSliceEq w mem buf 0 (BitCodec.encode x) := by
  rcases hUnp with ⟨rfl, hBits⟩
  refine ⟨fun j hj => by rw [hCopy j hj]; exact hFitB0 _, ?_⟩
  have hB0Slice : BufSliceEq w b0 ptr 0 (BitCodec.encode x) := by
    rw [← hBits]; exact WireCodec.bufSliceEq_of_unpackWords hw b0 ptr (BitCodec.encode x).length
  intro k hk
  have hDiv : k / w < wordsFor w (BitCodec.encode x).length := by
    have hMul := WireCodec.wordsFor_pos_mul (n := (BitCodec.encode x).length) hw
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hk hMul)
  simpa only [Nat.zero_add, WireCodec.memBit, hCopy (k / w) hDiv] using hB0Slice k hk

private theorem valUnpacked_of_buf {w buf : Nat} {α : Type} [BitCodec α] {x : α}
    {mem : Nat → Nat} (hw : 0 < w)
    (hSlice : BufSliceEq w mem buf 0 (BitCodec.encode x)) :
    ValUnpacked w mem buf (BitCodec.encode x).length x :=
  ⟨rfl, WireCodec.unpackWords_eq_of_buf hw hSlice⟩

theorem setYieldRegs_mem_outside (st : VMState) (site qPtr qLen outPtr outLen : Nat)
    (b0 : Nat → Nat) {a : Nat} (ha : a < st.fp ∨ st.fp + 5 ≤ a) :
    (setYieldRegs st site qPtr qLen outPtr outLen b0).mem a = st.mem a := by
  have hNe : ∀ k < 5, a ≠ st.fp + k := fun k hk => by
    rcases ha with h | h
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h)
  simp only [setYieldRegs, VMState.setReg,
    Function.update_of_ne (hNe 4 (by decide)),
    Function.update_of_ne (hNe 3 (by decide)),
    Function.update_of_ne (hNe 2 (by decide)),
    Function.update_of_ne (hNe 1 (by decide)),
    Function.update_of_ne (hNe 0 (by decide))]

theorem setYieldRegs_regs (st : VMState) (site qPtr qLen outPtr outLen : Nat) (b0 : Nat → Nat) :
    let st' := setYieldRegs st site qPtr qLen outPtr outLen b0
    st'.reg 0 = site ∧ st'.reg 1 = qPtr ∧ st'.reg 2 = qLen ∧ st'.reg 3 = outPtr ∧ st'.reg 4 = outLen := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [setYieldRegs, VMState.reg, VMState.setReg, Function.update_of_ne, Function.update_self]

theorem unitAt_of_agree {lo : Nat} {st0 st1 : VMState}
    (hU : UnitAt lo st0) (hMem : st1.mem lo = st0.mem lo) (hHp : st0.hp ≤ st1.hp) :
    UnitAt lo st1 :=
  ⟨Nat.lt_of_lt_of_le hU.1 hHp, hMem.trans hU.2⟩

theorem vmBudget_sub_le {maxAnsWords dSteps dBulk dQ : Nat} {st0 st1 : VMState}
    (_hS1 : st0.steps ≤ st1.steps) (hSB : st1.steps - st0.steps ≤ dSteps)
    (_hB1 : st0.bulkWords ≤ st1.bulkWords) (hBB : st1.bulkWords - st0.bulkWords ≤ dBulk)
    (_hQ1 : st0.queries ≤ st1.queries) (hQB : st1.queries - st0.queries ≤ dQ) :
    vmBudget maxAnsWords st1 - vmBudget maxAnsWords st0 ≤
      161 * dSteps + 16 * dBulk + maxAnsWords * dQ := by
  unfold vmBudget
  have h1 : 161 * st1.steps ≤ 161 * st0.steps + 161 * dSteps :=
    nat_le_add_of_sub_le (by rw [← Nat.mul_sub]; exact Nat.mul_le_mul_left 161 hSB)
  have h2 : 16 * st1.bulkWords ≤ 16 * st0.bulkWords + 16 * dBulk :=
    nat_le_add_of_sub_le (by rw [← Nat.mul_sub]; exact Nat.mul_le_mul_left 16 hBB)
  have h3 : maxAnsWords * st1.queries ≤ maxAnsWords * st0.queries + maxAnsWords * dQ :=
    nat_le_add_of_sub_le (by rw [← Nat.mul_sub]; exact Nat.mul_le_mul_left maxAnsWords hQB)
  exact Nat.sub_le_iff_le_add'.mpr (by
    have h := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rwa [show 161 * st0.steps + 161 * dSteps + (16 * st0.bulkWords + 16 * dBulk) +
        (maxAnsWords * st0.queries + maxAnsWords * dQ) =
        (161 * st0.steps + 16 * st0.bulkWords + maxAnsWords * st0.queries) +
        (161 * dSteps + 16 * dBulk + maxAnsWords * dQ) by ac_rfl] at h)

/-- Fixed per-query step overhead (excluding `progStepMult p * (handleCost q).steps`)
    for one iteration of `drvLoopAndFinishStmt`. -/
@[expose] def drvLoopIterBaseSteps (w n_adv advAMaxBits : Nat) (p : FProg) (handleId : Nat)
    (advQS advAS : WireSchema) : Nat :=
  32 + drvDecodeSteps advQS n_adv + (p[handleId]?.map FFunc.nLocals |>.getD 0) +
    drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits

/-- Fixed per-query bulk-word overhead (excluding `(handleCost q).bulk`)
    for one iteration of `drvLoopAndFinishStmt`. -/
@[expose] def drvLoopIterBaseBulk (w n_adv advAMaxBits : Nat) : Nat :=
  wordsFor w n_adv + wordsFor w advAMaxBits

/-- Fixed per-query heap overhead (excluding `(handleCost q).heap`)
    for one iteration of `drvLoopAndFinishStmt`. -/
@[expose] def drvLoopIterBaseHeap (w n_adv advAMaxBits : Nat) (advQS : WireSchema) : Nat :=
  wordsFor w n_adv + decHeapBound advQS n_adv + wordsFor w advAMaxBits

/-- Halt-finish tail step budget of `drvLoopAndFinishStmt`. -/
@[expose] def drvLoopFinSteps (w outMaxBits : Nat) (p : FProg) (finishId : Nat)
    (outS : WireSchema) (finishCost : FCost) : Nat :=
  14 + drvDecodeSteps .bool 1 + drvCallSteps p finishId finishCost +
    drvEncodeSteps (wordsFor w outMaxBits) outS outMaxBits

/-- Halt-finish tail bulk-word budget of `drvLoopAndFinishStmt` (includes `.stop .halt` output words). -/
@[expose] def drvLoopFinBulk (w outMaxBits : Nat) (finishCost : FCost) : Nat :=
  1 + finishCost.bulk + wordsFor w outMaxBits

/-- Halt-finish tail heap budget of `drvLoopAndFinishStmt`. -/
@[expose] def drvLoopFinHeap (w outMaxBits : Nat) (finishCost : FCost) : Nat :=
  1 + decHeapBound .bool 1 + finishCost.heap + wordsFor w outMaxBits

set_option genInjectivity false in
set_option genSizeOf false in
/-- Static context for `drvLoopAndFinishStmt` soundness (shared by 1-stage and 2-stage Stage-2),
    parameterized by a query-dependent handler cost `handleCost : G.Domain → FCost`. -/
structure DrvLoopCtx {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    {Out St : Type} [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat)
    (drvFn loopPC advAMaxBits outMaxBits handleId finishId handleFuel finishFuel callDepth : Nat)
    (layout : VMLayout) (prog : VMProg) (ansBG : G.Domain → Nat) (ansBW : W.Domain → Nat)
    (p : FProg) (oracleSem : OracleHandler W)
    (advQS advAS outS : WireSchema) (stInv : St → FVal → Prop) (qVal : G.Domain → FVal)
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (finish : St → Bool → OracleComp (unifSpec + W) Out)
    (handleCost : G.Domain → FCost) (finishCost : FCost) : Prop where
  E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p (wireRTIdsAt (Array.size p))
  hLawG : LawfulBitCodec G.Domain
  hDisj : addrBound ≤ vmBase
  hOracle : OracleHandlerSoundOnAns ansBW w maxAnsWords (progStepMult p) oracleSem
  hDrvGe : Array.size p + 9 ≤ drvFn
  hDrvLt : drvFn < prog.size
  hCode : CodeAt prog drvFn loopPC (compileStmt loopPC (drvLoopAndFinishStmt (wireRTIdsAt (Array.size p)) w advQS advAS outS advAMaxBits outMaxBits handleId finishId))
  hHandleId : handleId < Array.size p
  hHandleArity : p[handleId].arity = 2
  hFinishId : finishId < Array.size p
  hFinishArity : p[finishId].arity = 2
  hAdvQS : advQS.fitsW w
  hAdvAS : advAS.fitsW w
  hOutS : outS.fitsW w
  hLoSc : drvFP + drvScratch + max (decScratchRegs advQS) (max (encScratchRegs advQS)
    (max (encScratchRegs advAS) (max (decScratchRegs .bool) (encScratchRegs outS)))) + rtMaxRegs ≤ lo
  hStackH : drvFP + drvScratch + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo
  hCSH : callDepth + 2 ≤ maxCallDepth
  hFitAdvA : Fits w (advAMaxBits + (w - 1))
  hFitAdvAW : Fits w (wordsFor w advAMaxBits)
  hFitOut : Fits w (outMaxBits + (w - 1))
  hFitOutW : Fits w (wordsFor w outMaxBits)
  hQCodec : ∀ q : G.Domain, (BitCodec.encode q).length ≤ n_adv →
    WireCodec.decodeW w advQS (BitCodec.encode q) = some (qVal q, []) ∧
    WireCodec.encode advQS (qVal q) = some (BitCodec.encode q)
  hHandleOk : ∀ s stVal (q : G.Domain), stInv s stVal → (BitCodec.encode q).length ≤ n_adv →
    FunCallOk w ansBW oracleSem p hHandleId handleFuel callDepth [stVal, qVal q] (handle s q) (handleCost q)
      (fun res retVal =>
        ∃ stVal' aVal aBits,
          retVal = .tuple [stVal', aVal] ∧
          stInv res.2 stVal' ∧
          ShortAnsAt G ansBG q res.1 ∧
          WireCodec.encode advAS aVal = some aBits ∧
          BitCodec.encode q ++ aBits = BitCodec.encode (⟨q, res.1⟩ : Σ q' : G.Domain, G.Range q') ∧
          (BitCodec.encode q).length + aBits.length ≤ advAMaxBits)
  hFinishOk : ∀ s stVal (aOut : Bool), stInv s stVal →
    FunCallOk w ansBW oracleSem p hFinishId finishFuel callDepth [stVal, .bool aOut] (finish s aOut) finishCost
      (fun y retVal =>
        WireCodec.encode outS retVal = some (BitCodec.encode y) ∧
        (BitCodec.encode y).length ≤ outMaxBits)

/-- Bundled postcondition for `drvLoop_core` / `drvLoop_sound` relative to entry state `st0`. -/
@[expose] def DrvLoopPost {Out AdvSt : Type} [BitCodec Out]
    (w : Nat) (st0 : VMState) (dSteps dBulk dQ dHeap : Nat)
    (r? : Option (VMCoroResult AdvSt)) (y : Out) : Prop :=
  ∃ stH ptr len curH,
    r? = some (.halted stH ptr len curH) ∧
    ValUnpacked w stH.mem ptr len y ∧
    st0.steps ≤ stH.steps ∧ stH.steps - st0.steps ≤ dSteps ∧
    st0.bulkWords ≤ stH.bulkWords ∧ stH.bulkWords - st0.bulkWords ≤ dBulk ∧
    st0.queries ≤ stH.queries ∧ stH.queries - st0.queries ≤ dQ ∧
    st0.hp ≤ stH.hp ∧ stH.hp - st0.hp ≤ dHeap

theorem codeAt_cast {prog : VMProg} {fnId pc1 : Nat} (pc2 : Nat) {s : Stmt}
    (h : CodeAt prog fnId pc1 (compileStmt pc1 s)) (hEq : pc1 = pc2) :
    CodeAt prog fnId pc2 (compileStmt pc2 s) := hEq ▸ h

theorem stmtCodeLen_seq (s1 s2 : Stmt) : stmtCodeLen (s1 ;; s2) = stmtCodeLen s1 + stmtCodeLen s2 := rfl
theorem stmtCodeLen_const (d imm : Nat) : stmtCodeLen (.const d imm) = 1 := rfl
theorem stmtCodeLen_mov (d s : Nat) : stmtCodeLen (.mov d s) = 1 := rfl
theorem stmtCodeLen_load (d b o : Nat) : stmtCodeLen (.load d b o) = 1 := rfl
theorem stmtCodeLen_store (b o v : Nat) : stmtCodeLen (.store b o v) = 1 := rfl
theorem stmtCodeLen_call (f o : Nat) : stmtCodeLen (.call f o) = 1 := rfl
theorem stmtCodeLen_yieldAdv : stmtCodeLen .yieldAdv = 1 := rfl
theorem stmtCodeLen_stop (k : VMStopKind) (p l : Nat) : stmtCodeLen (.stop k p l) = 1 := rfl

theorem DrvLoopPost.cons_split {Out AdvSt : Type} [BitCodec Out]
    {w curSt remSt totSt curBk remBk totBk curQ remQ totQ curHp remHp totHp
      sPre sCall sPost bPre bCall bPost hPre hCall hPost : Nat}
    {st0 st8 st9 st15 stN2 : VMState} {r? : Option (VMCoroResult AdvSt)} {y : Out}
    (hS08 : st0.steps ≤ st8.steps) (hS08B : st8.steps - st0.steps ≤ sPre)
    (hS89 : st8.steps ≤ st9.steps) (hS89B : st9.steps - st8.steps ≤ sCall)
    (hS915 : st9.steps ≤ st15.steps) (hS915B : st15.steps - st9.steps ≤ sPost)
    (hS15N : stN2.steps = st15.steps + 3) (hCurS : sPre + sCall + sPost + 3 ≤ curSt)
    (hTotS : curSt + remSt ≤ totSt)
    (hB08 : st0.bulkWords ≤ st8.bulkWords) (hB08B : st8.bulkWords - st0.bulkWords ≤ bPre)
    (hB89 : st8.bulkWords ≤ st9.bulkWords) (hB89B : st9.bulkWords - st8.bulkWords ≤ bCall)
    (hB915 : st9.bulkWords ≤ st15.bulkWords) (hB915B : st15.bulkWords - st9.bulkWords ≤ bPost)
    (hB15N : stN2.bulkWords = st15.bulkWords) (hCurB : bPre + bCall + bPost ≤ curBk)
    (hTotB : curBk + remBk ≤ totBk)
    (hQ08 : st8.queries = st0.queries)
    (hQ89 : st8.queries ≤ st9.queries) (hQ89B : st9.queries - st8.queries ≤ curQ)
    (hQ915 : st15.queries = st9.queries) (hQ15N : stN2.queries = st15.queries)
    (hTotQ : curQ + remQ ≤ totQ)
    (hH08 : st0.hp ≤ st8.hp) (hH08B : st8.hp - st0.hp ≤ hPre)
    (hH89 : st8.hp ≤ st9.hp) (hH89B : st9.hp - st8.hp ≤ hCall)
    (hH915 : st9.hp ≤ st15.hp) (hH915B : st15.hp - st9.hp ≤ hPost)
    (hH15N : stN2.hp = st15.hp) (hCurH : hPre + hCall + hPost ≤ curHp)
    (hTotH : curHp + remHp ≤ totHp)
    (hRec : DrvLoopPost w stN2 remSt remBk remQ remHp r? y) :
    DrvLoopPost w st0 totSt totBk totQ totHp r? y := by
  rcases hRec with ⟨stH, ptr, len, curH, hEq, hUnp, hS1, hSB, hB1, hBB, hQ1, hQB, hH1, hHB⟩
  exact ⟨stH, ptr, len, curH, hEq, hUnp,
    Nat.le_trans hS08 (Nat.le_trans hS89 (Nat.le_trans hS915 (Nat.le_trans (hS15N ▸ Nat.le_add_right _ 3) hS1))),
    nat_cons_split_bound hS08B hS89B hS915B hS15N hCurS hSB hTotS,
    Nat.le_trans hB08 (Nat.le_trans hB89 (Nat.le_trans hB915 (hB15N ▸ hB1))),
    nat_cons_split_bound0 hB08B hB89B hB915B hB15N hCurB hBB hTotB,
    Nat.le_trans (hQ08 ▸ hQ89) (Nat.le_trans (hQ915 ▸ le_rfl) (hQ15N ▸ hQ1)),
    nat_cons_split_q hQ08 hQ89B hQ915 hQ15N hQB hTotQ,
    Nat.le_trans hH08 (Nat.le_trans hH89 (Nat.le_trans hH915 (hH15N ▸ hH1))),
    nat_cons_split_bound0 hH08B hH89B hH915B hH15N hCurH hHB hTotH⟩

private theorem drvLoopAndFinish_carve_halt {prog : VMProg} {drvFn loopPC w advAMaxBits outMaxBits handleId finishId : Nat}
    {rt : WireRTIds} {advQS advAS outS : WireSchema}
    (hCode : CodeAt prog drvFn loopPC (compileStmt loopPC
      (drvLoopAndFinishStmt rt w advQS advAS outS advAMaxBits outMaxBits handleId finishId))) :
    ∃ exitPC decEndPC,
      fetchInstr prog drvFn (loopPC + 1) = some (.brEq 0 drvRZero exitPC) ∧
      CodeAt prog drvFn exitPC (compileStmt exitPC (drvCopyFromBank0Stmt w 1 2)) ∧
      CodeAt prog drvFn (exitPC + 9) (compileStmt (exitPC + 9) (drvDecodeStmt rt .bool drvRBuf 2)) ∧
      decEndPC = exitPC + 9 + stmtCodeLen (drvDecodeStmt rt .bool drvRBuf 2) ∧
      fetchInstr prog drvFn decEndPC = some (.mov drvScratch drvRSt) ∧
      fetchInstr prog drvFn (decEndPC + 1) = some (.mov (drvScratch + 1) drvRVal) ∧
      fetchInstr prog drvFn (decEndPC + 2) = some (.call finishId drvScratch) ∧
      fetchInstr prog drvFn (decEndPC + 3) = some (.mov drvRVal drvScratch) ∧
      CodeAt prog drvFn (decEndPC + 4) (compileStmt (decEndPC + 4) (drvEncodeStmt rt (wordsFor w outMaxBits) outS)) ∧
      fetchInstr prog drvFn (decEndPC + 4 + stmtCodeLen (drvEncodeStmt rt (wordsFor w outMaxBits) outS)) =
        some (.stop .halt drvRBuf drvRPos) := by
  have hR1 := codeAt_cast (loopPC + 1) (Stmt.CodeAt_seq_right hCode) (by rw [stmtCodeLen_const])
  have hCWhile := Stmt.CodeAt_seq_left hR1
  have hRTail0 := Stmt.CodeAt_seq_right hR1
  have hCBr := Stmt.CodeAt_whileNeq_branch hCWhile
  let body := (
    .mov drvRSite 0 ;; .mov drvROutPtr 3 ;; drvCopyFromBank0Stmt w 1 2 ;;
    drvDecodeStmt rt advQS drvRBuf 2 ;; .mov drvRQ drvRVal ;;
    .mov drvScratch drvRSt ;; .mov (drvScratch + 1) drvRVal ;;
    .call handleId drvScratch ;; .load drvRSt drvScratch 2 ;; .load drvRVal drvScratch 3 ;;
    drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS ;; drvCopyToBank0Stmt w ;;
    .mov 0 drvRSite ;; .mov 4 drvRPos ;; .yieldAdv ;; .const drvRZero 0 : Stmt)
  let exitPC := loopPC + 1 + stmtCodeLen body + 2
  have hExitEq : loopPC + 1 + stmtCodeLen (.whileNeq 0 drvRZero body) = exitPC := by
    simp only [stmtCodeLen, exitPC, Nat.add_assoc]
  have hTail := codeAt_cast exitPC hRTail0 hExitEq
  have hCCopy := Stmt.CodeAt_seq_left hTail
  have hT1 := codeAt_cast (exitPC + 9) (Stmt.CodeAt_seq_right hTail) (by rw [stmtCodeLen_drvCopyFromBank0])
  have hCDec := Stmt.CodeAt_seq_left hT1
  let decEndPC := exitPC + 9 + stmtCodeLen (drvDecodeStmt rt .bool drvRBuf 2)
  have hT2 := Stmt.CodeAt_seq_right hT1
  have hCMov0 := (Stmt.CodeAt_seq_left hT2).singleton
  have hT3 := codeAt_cast (decEndPC + 1) (Stmt.CodeAt_seq_right hT2) (by rw [stmtCodeLen_mov])
  have hCMov1 := (Stmt.CodeAt_seq_left hT3).singleton
  have hT4 := codeAt_cast (decEndPC + 2) (Stmt.CodeAt_seq_right hT3) (by rw [stmtCodeLen_mov])
  have hCCall := (Stmt.CodeAt_seq_left hT4).singleton
  have hT5 := codeAt_cast (decEndPC + 3) (Stmt.CodeAt_seq_right hT4) (by rw [stmtCodeLen_call])
  have hCMovR := (Stmt.CodeAt_seq_left hT5).singleton
  have hT6 := codeAt_cast (decEndPC + 4) (Stmt.CodeAt_seq_right hT5) (by rw [stmtCodeLen_mov])
  have hCEnc := Stmt.CodeAt_seq_left hT6
  have hCStop := (Stmt.CodeAt_seq_right hT6).singleton
  exact ⟨exitPC, decEndPC, hCBr, hCCopy, hCDec, rfl, hCMov0, hCMov1, hCCall, hCMovR, hCEnc, hCStop⟩

private theorem nat_carve_body_pc (p d e : Nat) :
    p + 1 + 1 + (1 + (1 + (9 + (d + (1 + (1 + (1 + (1 + (1 + (1 + (e + (8 + (1 + (1 + (1 + 1))))))))))))))) =
      p + 13 + d + 6 + e + 12 := by
  change _ = p + (1 + 1 + 1 + 1 + 9) + d + (1 + 1 + 1 + 1 + 1 + 1) + e + (8 + 1 + 1 + 1 + 1)
  ac_rfl

private theorem drvLoopAndFinish_carve_body {prog : VMProg} {drvFn loopPC w advAMaxBits outMaxBits handleId finishId : Nat}
    {rt : WireRTIds} {advQS advAS outS : WireSchema}
    (hCode : CodeAt prog drvFn loopPC (compileStmt loopPC
      (drvLoopAndFinishStmt rt w advQS advAS outS advAMaxBits outMaxBits handleId finishId))) :
    ∃ exitTgt decQEnd encAEnd,
      fetchInstr prog drvFn (loopPC + 1) = some (.brEq 0 drvRZero exitTgt) ∧
      fetchInstr prog drvFn (loopPC + 2) = some (.mov drvRSite 0) ∧
      fetchInstr prog drvFn (loopPC + 3) = some (.mov drvROutPtr 3) ∧
      CodeAt prog drvFn (loopPC + 4) (compileStmt (loopPC + 4) (drvCopyFromBank0Stmt w 1 2)) ∧
      CodeAt prog drvFn (loopPC + 13) (compileStmt (loopPC + 13) (drvDecodeStmt rt advQS drvRBuf 2)) ∧
      decQEnd = loopPC + 13 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2) ∧
      fetchInstr prog drvFn decQEnd = some (.mov drvRQ drvRVal) ∧
      fetchInstr prog drvFn (decQEnd + 1) = some (.mov drvScratch drvRSt) ∧
      fetchInstr prog drvFn (decQEnd + 2) = some (.mov (drvScratch + 1) drvRVal) ∧
      fetchInstr prog drvFn (decQEnd + 3) = some (.call handleId drvScratch) ∧
      fetchInstr prog drvFn (decQEnd + 4) = some (.load drvRSt drvScratch 2) ∧
      fetchInstr prog drvFn (decQEnd + 5) = some (.load drvRVal drvScratch 3) ∧
      CodeAt prog drvFn (decQEnd + 6) (compileStmt (decQEnd + 6) (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS)) ∧
      encAEnd = decQEnd + 6 + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS) ∧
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
  have hCLoadSt := (Stmt.CodeAt_seq_left hB8).singleton
  have hB9 := codeAt_cast (decQEnd + 5) (Stmt.CodeAt_seq_right hB8) (by rw [stmtCodeLen_load])
  have hCLoadVal := (Stmt.CodeAt_seq_left hB9).singleton
  have hB10 := codeAt_cast (decQEnd + 6) (Stmt.CodeAt_seq_right hB9) (by rw [stmtCodeLen_load])
  have hCEncA := Stmt.CodeAt_seq_left hB10
  let encAEnd := decQEnd + 6 + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS)
  have hB11 := Stmt.CodeAt_seq_right hB10
  have hCCopyA := Stmt.CodeAt_seq_left hB11
  have hB12 := codeAt_cast (encAEnd + 8) (Stmt.CodeAt_seq_right hB11) (by rw [stmtCodeLen_drvCopyToBank0])
  have hCMov0 := (Stmt.CodeAt_seq_left hB12).singleton
  have hB13 := codeAt_cast (encAEnd + 9) (Stmt.CodeAt_seq_right hB12) (by rw [stmtCodeLen_mov])
  have hCMov4 := (Stmt.CodeAt_seq_left hB13).singleton
  have hB14 := codeAt_cast (encAEnd + 10) (Stmt.CodeAt_seq_right hB13) (by rw [stmtCodeLen_mov])
  have hCYield := (Stmt.CodeAt_seq_left hB14).singleton
  have hCZeroEnd := (codeAt_cast (encAEnd + 11) (Stmt.CodeAt_seq_right hB14) (by rw [stmtCodeLen_yieldAdv])).singleton
  have hCJmpEnd : fetchInstr prog drvFn (encAEnd + 12) = some (.jmp (loopPC + 1)) := by
    have hPCJmp : loopPC + 1 + 1 + stmtCodeLen
        (.mov drvRSite 0 ;; .mov drvROutPtr 3 ;; drvCopyFromBank0Stmt w 1 2 ;;
         drvDecodeStmt rt advQS drvRBuf 2 ;; .mov drvRQ drvRVal ;;
         .mov drvScratch drvRSt ;; .mov (drvScratch + 1) drvRVal ;;
         .call handleId drvScratch ;; .load drvRSt drvScratch 2 ;; .load drvRVal drvScratch 3 ;;
         drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS ;; drvCopyToBank0Stmt w ;;
         .mov 0 drvRSite ;; .mov 4 drvRPos ;; .yieldAdv ;; .const drvRZero 0) = encAEnd + 12 := by
      simp only [stmtCodeLen_seq, stmtCodeLen_mov, stmtCodeLen_const, stmtCodeLen_call,
        stmtCodeLen_load, stmtCodeLen_yieldAdv, stmtCodeLen_drvCopyFromBank0,
        stmtCodeLen_drvCopyToBank0, decQEnd, encAEnd]
      exact nat_carve_body_pc loopPC _ _
    rw [← hPCJmp]; exact hCJmp
  exact ⟨_, decQEnd, encAEnd, hCBr, hCMovSite, hCMovOut, hCCopyQ, hCDecQ, rfl,
    hCMovQ, hCMovA0, hCMovA1, hCCallH, hCLoadSt, hCLoadVal, hCEncA, rfl, hCCopyA,
    hCMov0, hCMov4, hCYield, hCZeroEnd, hCJmpEnd⟩

private theorem nat_loopHalt_pre_steps (d : Nat) : 1 + 9 + d + 1 + 1 ≤ 12 + d := by
  have h : 1 + 9 + d + 1 + 1 = 12 + d := by ac_rfl
  exact Nat.le_of_eq h

private theorem nat_loopHalt_fin_steps (d c e : Nat) :
    (12 + d) + c + (1 + e) + 1 = 14 + d + c + e := by
  have h14 : (12 : Nat) + 1 + 1 = 14 := rfl
  rw [← h14]; ac_rfl

private theorem nat_loopHalt_fin_bulk {w1 c e : Nat} (hw : w1 ≤ e) : 1 + c + 0 + w1 ≤ 1 + c + e := by
  rw [Nat.add_zero]; exact Nat.add_le_add_left hw (1 + c)

private theorem nat_loop_iter_steps (d m s nL e : Nat) :
    (15 + d) + (m * s + nL + 2) + (12 + e) + 3 = (32 + d + nL + e) + m * s := by
  have h32 : (15 : Nat) + 2 + 12 + 3 = 32 := rfl
  rw [← h32]; ac_rfl

/-- Halt-finish tail of `drvLoopAndFinishStmt` starting at `whilePC = loopPC + 1` with `reg 0 = 0`. -/
private theorem drvLoopHalt_sound {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {Out St AdvSt : Type} [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat}
    {drvFn loopPC advAMaxBits outMaxBits handleId finishId handleFuel finishFuel callDepth yf sf : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W}
    {advQS advAS outS : WireSchema} {stInv : St → FVal → Prop} {qVal : G.Domain → FVal}
    {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {handleCost : G.Domain → FCost} {finishCost : FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (C : DrvLoopCtx G W w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords
      drvFn loopPC advAMaxBits outMaxBits handleId finishId handleFuel finishFuel callDepth
      layout prog ansBG ansBW p oracleSem advQS advAS outS stInv qVal handle finish handleCost finishCost)
    {st0 : VMState} {s : St} {stVal : FVal} {aOut : Bool}
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = loopPC + 1) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hLoHp : lo ≤ st0.hp)
    (hHpB : st0.hp + drvLoopFinHeap w outMaxBits finishCost ≤ maxAddr)
    (hUnit0 : UnitAt lo st0) (hStInv : stInv s stVal)
    (hReprSt : ReprFVal w st0.mem lo st0.hp (st0.reg drvRSt) stVal)
    (hReg0 : st0.reg 0 = 0) (hRegZ : st0.reg drvRZero = 0)
    (hLen1 : st0.reg 2 = 1) (hFitA : Fits w (st0.reg 2 + (w - 1)))
    (hPtrB : st0.reg 1 + wordsFor w (st0.reg 2) ≤ addrBound)
    (hUnp : ValUnpacked w st0.bank0 (st0.reg 1) (st0.reg 2) aOut)
    (hFitB0 : ∀ a, Fits w (st0.bank0 a))
    (hFuel : drvLoopFinSteps w outMaxBits p finishId outS finishCost ≤ sf) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st0 0 .halted ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 .halted)
      (simulateQ (restrictAnsAt (spec := W) ansBW) (finish s aOut))
      (DrvLoopPost w st0 (drvLoopFinSteps w outMaxBits p finishId outS finishCost)
        (drvLoopFinBulk w outMaxBits finishCost) finishCost.q (drvLoopFinHeap w outMaxBits finishCost)) := by
  have hLoSc : drvFP + drvScratch ≤ lo := drvSc_base_le C.hLoSc
  have hLoMax : lo ≤ maxAddr := drv_lo_le_max hLoHp hHpB
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc hLoMax
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) C.E.hw
  have hWF1 : wordsFor w 1 = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hwPos, ↓reduceIte]
    rw [show 1 + w - 1 = w by rw [Nat.add_comm, Nat.add_sub_cancel], Nat.div_self hwPos]
  rcases drvLoopAndFinish_carve_halt C.hCode with
    ⟨exitPC, decEndPC, hCBr, hCCopy, hCDec, hDecEndEq, hCMov0, hCMov1, hCCall, hCMovR, hCEnc, hCStop⟩
  have hStopLt : decEndPC + 3 < (prog[drvFn]'C.hDrvLt).size :=
    fetchInstr_pc_lt C.hDrvLt hCMovR
  have dBr := drvStep_brEq C.E (st := st0) (by rw [hFn0, hPC0]; exact hCBr)
    (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS0]; simp)
  let st1 := { st0 with pc := if st0.reg 0 = st0.reg drvRZero then exitPC else st0.pc + 1, steps := st0.steps + 1 }
  have hPC1 : st1.pc = exitPC := by simp [st1, hReg0, hRegZ]
  have hFn1 : st1.curFn = drvFn := hFn0
  have hFp1 : st1.fp = drvFP := hFp0
  have hCS1 : st1.callStack = [] := hCS0
  have hHp1 : st1.hp = st0.hp := rfl
  rcases drvCopyFromBank0_exec C.E hCCopy hFn1 hPC1 hFp1 (by rw [hCS1]; simp) hLoSc hLoHp
      (by decide) (by decide) (by decide) (by decide) hFitA
      (by change st0.hp + wordsFor w (st0.reg 2) ≤ maxAddr; rw [hLen1, hWF1]
          exact nat_le_of_add4_1 hHpB)
      (fun _ => Nat.le_trans hPtrB C.hDisj) with
    ⟨st2, hFn2, hPC2, hB02, hRB2, hHp2, hCopy2, hMem2, dCopy⟩
  have hFp2 : st2.fp = drvFP := dCopy.hFp.trans hFp1
  have hCS2 : st2.callStack = [] := dCopy.hCS.trans hCS1
  have hHp2' : st2.hp = st0.hp + 1 := by
    change st2.hp = st0.hp + wordsFor w (st0.reg 2) at hHp2
    rw [hLen1, hWF1] at hHp2; exact hHp2
  have hBufFitSlice := bufOfBank0Copy hwPos (mem := st2.mem) (b0 := st0.bank0) (buf := st0.hp)
    (fun j hj => hCopy2 j hj) hUnp hFitB0
  have hBoolLen : (BitCodec.encode aOut).length = 1 := hUnp.1.symm.trans hLen1
  have hReg2_2 : st2.reg 2 = (BitCodec.encode aOut).length := by
    change st2.mem (st2.fp + 2) = _
    rw [hFp2, hMem2 (drvFP + 2) (Or.inl (hHp1 ▸ fp_reg_lt hLoSc hLoHp (by decide))) (by decide) (by decide) (by decide) (by decide)]
    have : st1.mem (drvFP + 2) = st0.reg 2 := by simp [st1, VMState.reg, hFp0]
    rw [this, hUnp.1]
  have hBoolFits : WireSchema.bool.fitsW w := by simp [WireSchema.fitsW]
  have hLoScBool : drvFP + drvScratch + decScratchRegs .bool + rtMaxRegs ≤ lo :=
    drvSc_le_of_le C.hLoSc le_max5_4
  rcases drvDecode_exec (maxBits := 1) C.E hCDec hFn2 hPC2 hFp2 hCS2 hBoolFits (by decide) (by decide)
      (by decide) (by decide) hLoScBool (hHp2' ▸ Nat.le_trans hLoHp (Nat.le_succ _))
      (by rw [hHp2']; exact nat_le_of_add4_12 hHpB)
      hLoHp (by rw [hHp2', hBoolLen, hWF1]) hRB2 hReg2_2 (Nat.le_of_eq hBoolLen)
      (CompileOps.fits_of_le (by rw [hLen1, hBoolLen]; exact Nat.le_add_right _ _) hFitA) hBufFitSlice.1 hBufFitSlice.2
      (decodeW_bool_encode w aOut) with
    ⟨st3, hFn3, hPC3', hB03, hHp3Le, hReprAOut, hMem3, hRg3, dDec⟩
  have hPC3 : st3.pc = decEndPC := hPC3'.trans hDecEndEq.symm
  have hFp3 : st3.fp = drvFP := dDec.hFp.trans hFp2
  have hCS3 : st3.callStack = [] := dDec.hCS.trans hCS2
  have hFpSc1 : drvFP + (drvScratch + 1) ≤ maxAddr :=
    Nat.le_trans (drvFp_sc1_le C.hLoSc (by decide)) hLoMax
  have dMov0 := drvStep_mov C.E (st := st3) (by rw [hFn3, hPC3]; exact hCMov0)
    (by rw [hFp3]; exact hMaxSc) (by rw [hFp3]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS3]; simp)
  let st4 := { st3.setReg drvScratch (st3.reg drvRSt) with pc := st3.pc + 1, steps := st3.steps + 1 }
  have hFn4 : st4.curFn = drvFn := hFn3
  have hFp4 : st4.fp = drvFP := hFp3
  have hCS4 : st4.callStack = [] := hCS3
  have hPC4 : st4.pc = decEndPC + 1 := by change st3.pc + 1 = decEndPC + 1; rw [hPC3]
  have dMov1 := drvStep_mov C.E (st := st4) (by rw [hFn4, hPC4]; exact hCMov1)
    (by rw [hFp4]; exact hFpSc1) (by rw [hFp4]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS4]; simp)
  let st5 := { st4.setReg (drvScratch + 1) (st4.reg drvRVal) with pc := st4.pc + 1, steps := st4.steps + 1 }
  have hFn5 : st5.curFn = drvFn := hFn4
  have hFp5 : st5.fp = drvFP := hFp4
  have hCS5 : st5.callStack = [] := hCS4
  have hPC5 : st5.pc = decEndPC + 2 := by change st4.pc + 1 = decEndPC + 2; rw [hPC4]
  have hWF1_st1 : wordsFor w (st1.reg 2) = 1 := by change wordsFor w (st0.reg 2) = 1; rw [hLen1, hWF1]
  have dPre : DrvDet C.E st0 st5 (12 + drvDecodeSteps .bool 1) 1 (1 + decHeapBound .bool 1) :=
    ((((dBr.trans dCopy).trans dDec).trans dMov0).trans dMov1).weaken
      (nat_loopHalt_pre_steps _) (by simp [hWF1_st1]) (by simp [hWF1_st1])
  have hHeapPres05 : ∀ a, lo ≤ a → a < st0.hp → st5.mem a = st0.mem a := by
    intro a h1 h2
    have h53 : st5.mem a = st3.mem a := by
      simp only [st5, st4, VMState.setReg, hFp3,
        Function.update_of_ne (fp_sc1_ne_of_lo C.hLoSc (by decide) h1),
        Function.update_of_ne (fp_sc_ne_of_lo C.hLoSc (by decide) h1)]
    have h32 : st3.mem a = st2.mem a := hMem3 a (Or.inr ⟨h1, hHp2' ▸ Nat.lt_succ_of_lt h2⟩)
    have h20 : st2.mem a = st0.mem a := hMem2 a (Or.inl (hHp1 ▸ h2))
      (fp_reg_ne_of_lo hLoSc (by decide) h1) (fp_reg_ne_of_lo hLoSc (by decide) h1)
      (fp_reg_ne_of_lo hLoSc (by decide) h1) (fp_reg_ne_of_lo hLoSc (by decide) h1)
    rw [h53, h32, h20]
  have hUnit5 : UnitAt lo st5 :=
    unitAt_of_agree hUnit0 (hHeapPres05 lo le_rfl hUnit0.1) dPre.hHpLe
  have hStReg3 : st3.reg drvRSt = st0.reg drvRSt := by
    rw [hRg3 drvRSt (by decide) (by decide) (by decide) (by decide)]
    change st2.mem (st2.fp + drvRSt) = st0.mem (st0.fp + drvRSt)
    rw [hFp2, hFp0, hMem2 (drvFP + drvRSt) (Or.inl (hHp1 ▸ fp_reg_lt hLoSc hLoHp (by decide)))
      (by decide) (by decide) (by decide) (by decide)]
  have h53Heap : ∀ a, lo ≤ a → a < st3.hp → st5.mem a = st3.mem a := fun a h1 _ => by
    simp only [st5, st4, VMState.setReg, hFp3,
      Function.update_of_ne (fp_sc1_ne_of_lo C.hLoSc (by decide) h1),
      Function.update_of_ne (fp_sc_ne_of_lo C.hLoSc (by decide) h1)]
  have hArgs5 := reprArgs2 (w := w) (lo := lo) (hp := st5.hp) (mem := st5.mem) (base := drvFP + drvScratch)
    C.hFinishArity
    (by
      have hVal0 : st5.mem (drvFP + drvScratch + 0) = st0.reg drvRSt := by
        simp only [Nat.add_zero, st5, st4, VMState.setReg, hFp3,
          Function.update_of_ne (by decide : drvFP + drvScratch ≠ drvFP + (drvScratch + 1)),
          Function.update_self, hStReg3]
      rw [hVal0]; exact hReprSt.mono_hp dPre.hHpLe hHeapPres05)
    (by
      have hVal1 : st5.mem (drvFP + drvScratch + 1) = st3.reg drvRVal := by
        rw [Nat.add_assoc]
        simp only [st5, st4, VMState.setReg, hFp3,
          Function.update_self, VMState.reg,
          Function.update_of_ne (by decide : drvFP + drvRVal ≠ drvFP + drvScratch)]
      rw [hVal1]; exact hReprAOut.mono_hp le_rfl h53Heap)
  have hFinFuelEq : (12 + drvDecodeSteps .bool 1) + drvCallSteps p finishId finishCost +
      (1 + drvEncodeSteps (wordsFor w outMaxBits) outS outMaxBits) + 1 =
      drvLoopFinSteps w outMaxBits p finishId outS finishCost :=
    nat_loopHalt_fin_steps _ _ _
  have hFuelExp : (12 + drvDecodeSteps .bool 1) + drvCallSteps p finishId finishCost +
      (1 + drvEncodeSteps (wordsFor w outMaxBits) outS outMaxBits + 1) ≤ sf := by
    rw [← Nat.add_assoc, hFinFuelEq]; exact hFuel
  apply dPre.coro trivial (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hFuelExp))
  have hBindPure : simulateQ (restrictAnsAt (spec := W) ansBW) (finish s aOut) =
      simulateQ (restrictAnsAt (spec := W) ansBW) (finish s aOut) >>= pure := (bind_pure _).symm
  rw [hBindPure]
  have hHp5B : st5.hp ≤ st0.hp + (1 + decHeapBound .bool 1) := nat_le_add_of_sub_le dPre.hHpB
  apply drvCall_coro C.E C.hDrvGe C.hDrvLt hStopLt C.hOracle C.hFinishId hCCall
    hFn5 hPC5 hFp5 hCS5 (by simp [C.hFinishArity]) C.hStackH
    (Nat.le_trans hLoHp dPre.hHpLe) (nat_le_of_add4_123 hHp5B hHpB) C.hCSH hUnit5 hArgs5
    (C.hFinishOk s stVal aOut hStInv)
    (nat_fuel_sub1 dPre.hStB (Nat.le_trans (Nat.le_add_right _ _) hFuelExp))
  intro st6 env6 c6 y hP6 ⟨hEncY, hYLen⟩
  have dMovR := drvStep_mov C.E (st := st6) (by rw [hP6.hFn, hP6.hPC]; exact hCMovR)
    (by rw [hP6.hFp]; exact fp_reg_le hMaxSc (by decide)) (by rw [hP6.hFp]; exact hMaxSc) (by rw [hP6.hCS]; simp)
  let st7 := { st6.setReg drvRVal (st6.reg drvScratch) with pc := st6.pc + 1, steps := st6.steps + 1 }
  have hFn7 : st7.curFn = drvFn := hP6.hFn
  have hPC7 : st7.pc = decEndPC + 4 := by simp [st7, hP6.hPC]
  have hFp7 : st7.fp = drvFP := hP6.hFp
  have hCS7 : st7.callStack = [] := hP6.hCS
  have hRepr7 : ReprFVal w st7.mem lo st7.hp (st7.reg drvRVal) (env6 0) := by
    have hV : st7.reg drvRVal = st6.reg drvScratch := by
      simp only [st7, VMState.reg, VMState.setReg, Function.update_self]
    rw [hV]
    exact hP6.hRet.mono_hp le_rfl (fun a h1 _ => by
      simp only [st7, VMState.setReg, hP6.hFp, Function.update_of_ne (fp_reg_ne_of_lo (r := drvRVal) hLoSc (by decide) h1)])
  have hLoScOut : drvFP + drvScratch + encScratchRegs outS + rtMaxRegs ≤ lo :=
    drvSc_le_of_le C.hLoSc le_max5_5
  have hHp6Le : st6.hp ≤ st0.hp + (1 + decHeapBound .bool 1 + finishCost.heap) :=
    nat_le_add_of_sub_le (nat_chain2 dPre.hHpB hP6.hHpB)
  have hHp7B : st7.hp + wordsFor w outMaxBits ≤ maxAddr := nat_le_of_add4_1234 hHp6Le hHpB
  have hCapOut : (BitCodec.encode y).length ≤ wordsFor w outMaxBits * w :=
    Nat.le_trans hYLen (WireCodec.wordsFor_pos_mul hwPos)
  rcases drvEncode_exec C.E hCEnc hFn7 hPC7 hFp7 hCS7 C.hOutS hLoScOut
      (Nat.le_trans hLoHp (Nat.le_trans dPre.hHpLe hP6.hHpLe)) hHp7B C.hFitOutW
      hRepr7 hEncY hYLen hCapOut (CompileOps.fits_of_le (Nat.le_trans hYLen (Nat.le_add_right _ _)) C.hFitOut) with
    ⟨st8, hFn8, hPC8, _, hHp8, hRB8, hRP8, _, hSlice8, _, _, _, dEnc⟩
  have hFp8 : st8.fp = drvFP := dEnc.hFp.trans hFp7
  have hCS8 : st8.callStack = [] := dEnc.hCS.trans hCS7
  have dPost : DrvDet C.E st6 st8 (1 + drvEncodeSteps (wordsFor w outMaxBits) outS outMaxBits) 0 (wordsFor w outMaxBits) :=
    (dMovR.trans dEnc).weaken le_rfl le_rfl (by rw [Nat.zero_add])
  have hFuelPost : 1 + drvEncodeSteps (wordsFor w outMaxBits) outS outMaxBits + 1 ≤
      sf - (st5.steps - st0.steps) - (st6.steps - st5.steps) :=
    nat_fuel_sub2 dPre.hStB hP6.hStB hFuelExp
  apply dPost.coro trivial (Nat.le_trans (Nat.le_succ _) hFuelPost)
  have hBufEnd8 : st8.reg drvRBuf + wordsFor w (st8.reg drvRPos) ≤ maxAddr := by
    rw [hRB8, hRP8]
    exact Nat.le_trans (Nat.add_le_add_left (WireCodec.wordsFor_mono hYLen) _) hHp7B
  apply drvStop_coro C.E hCStop hFn8 hPC8 hFp8 hCS8 hMaxSc hBufEnd8
    (nat_fuel_sub1 dPost.hStB hFuelPost)
  refine ⟨_, st8.reg drvRBuf, st8.reg drvRPos, .halted, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · rw [hRB8, hRP8]; exact valUnpacked_of_buf hwPos hSlice8
  · exact Nat.le_trans dPre.hStLe (Nat.le_trans hP6.hStLe (Nat.le_trans dPost.hStLe (Nat.le_succ _)))
  · exact Nat.le_trans (nat_chain3_add dPre.hStB hP6.hStB dPost.hStB) (Nat.le_of_eq hFinFuelEq)
  · exact Nat.le_trans dPre.hBkLe (Nat.le_trans hP6.hBkLe (Nat.le_trans dPost.hBkLe (Nat.le_add_right _ _)))
  · have hWLe : wordsFor w (st8.reg drvRPos) ≤ wordsFor w outMaxBits := by
      rw [hRP8]; exact WireCodec.wordsFor_mono hYLen
    exact Nat.le_trans (nat_chain3_add dPre.hBkB hP6.hBkB dPost.hBkB) (nat_loopHalt_fin_bulk hWLe)
  · exact Nat.le_trans (dPre.hQ ▸ hP6.hQLe) (dPost.hQ ▸ le_rfl)
  · rw [dPost.hQ, ← dPre.hQ]; exact hP6.hQB
  · exact Nat.le_trans dPre.hHpLe (Nat.le_trans hP6.hHpLe dPost.hHpLe)
  · exact nat_chain3 dPre.hHpB hP6.hHpB dPost.hHpB

private theorem copyToBank0_eq_writeWords {w : Nat} (hw : 0 < w)
    (b0 mem : Nat → Nat) (outPtr buf capWords : Nat) (bs : List Bool)
    (hFits : BufFits w mem buf capWords) (hSlice : BufSliceEq w mem buf 0 bs)
    (hZero : BufZeroTail w mem buf bs.length capWords)
    (hCap : wordsFor w bs.length ≤ capWords) :
    (if wordsFor w bs.length = 0 then b0
      else memCopyRange b0 mem outPtr buf (wordsFor w bs.length)) =
      writeWords b0 outPtr (packBits w bs) := by
  by_cases hZ : wordsFor w bs.length = 0
  · simp only [hZ, ↓reduceIte]
    funext a
    have hLen : (packBits w bs).length = 0 := (WireCodec.packBits_length hw bs).trans hZ
    simp [writeWords, hLen]
  · simp only [hZ, ↓reduceIte]
    exact memCopyRange_eq_writeWords hw b0 mem outPtr buf bs
      (fun j hj => hFits j (Nat.lt_of_lt_of_le hj hCap)) hSlice
      (fun k hk1 hk2 => hZero k hk1 (Nat.lt_of_lt_of_le hk2 (Nat.mul_le_mul_right w hCap)))

theorem DrvLoopPost.mono {Out AdvSt : Type} [BitCodec Out]
    {w dS1 dB1 dQ1 dH1 dS2 dB2 dQ2 dH2 : Nat} {st0 : VMState}
    {r? : Option (VMCoroResult AdvSt)} {y : Out}
    (h : DrvLoopPost w st0 dS1 dB1 dQ1 dH1 r? y)
    (hS : dS1 ≤ dS2) (hB : dB1 ≤ dB2) (hQ : dQ1 ≤ dQ2) (hH : dH1 ≤ dH2) :
    DrvLoopPost w st0 dS2 dB2 dQ2 dH2 r? y := by
  rcases h with ⟨stH, ptr, len, curH, hEq, hUnp, hS1, hSB, hB1, hBB, hQ1, hQB, hH1, hHB⟩
  exact ⟨stH, ptr, len, curH, hEq, hUnp, hS1, Nat.le_trans hSB hS,
    hB1, Nat.le_trans hBB hB, hQ1, Nat.le_trans hQB hQ, hH1, Nat.le_trans hHB hH⟩

/-- Post-yield adversary input predicate at `whilePC` for `drvLoop_core` and `drvStage1Loop_core`,
    carrying split-aware `QueryCostWithin` remaining budgets for `steps`, `bulk`, `q`, and `heap`. -/
@[expose] def DrvLoopYieldInv {ιG : Type} {G : OracleSpec ιG} {AdvSt : Type}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w addrBound n_adv : Nat) (ansBG : G.Domain → Nat)
    (handleCost : G.Domain → FCost)
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt)))
    (qBound stepB bulkB qB heapB : Nat) (st : VMState) (curSite : Nat) (cur : AdvCursor AdvSt)
    (y : CompYield G Bool) : Prop :=
  match y with
  | .halt aOut =>
      cur = .halted ∧ curSite = 0 ∧ st.reg 0 = 0 ∧ st.reg 2 = 1 ∧
      Fits w (st.reg 2 + (w - 1)) ∧ st.reg 1 + wordsFor w (st.reg 2) ≤ addrBound ∧
      ValUnpacked w st.bank0 (st.reg 1) (st.reg 2) aOut ∧ (∀ a, Fits w (st.bank0 a))
  | .query q kq =>
      ∃ q' res, qBound = q' + 1 ∧ cur = .awaitingAns res ∧
      curSite ≠ 0 ∧ st.reg 0 = curSite ∧ st.reg 2 ≤ n_adv ∧
      Fits w (st.reg 2 + (w - 1)) ∧ (0 < st.reg 2 → st.reg 1 + wordsFor w (st.reg 2) ≤ addrBound) ∧
      ValUnpacked w st.bank0 (st.reg 1) (st.reg 2) q ∧
      (handleCost q).steps ≤ stepB ∧ (handleCost q).bulk ≤ bulkB ∧
      (handleCost q).q ≤ qB ∧ (handleCost q).heap ≤ heapB ∧
      (∀ a : G.Range q, ShortAnsAt G ansBG q a →
        let ansBits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
        (0 < ansBits.length → st.reg 3 + wordsFor w ansBits.length ≤ addrBound) ∧
        QueryCostWithin ansBG (fun q' => (handleCost q').steps) (kq a) q' (stepB - (handleCost q).steps) ∧
        QueryCostWithin ansBG (fun q' => (handleCost q').bulk) (kq a) q' (bulkB - (handleCost q).bulk) ∧
        QueryCostWithin ansBG (fun q' => (handleCost q').q) (kq a) q' (qB - (handleCost q).q) ∧
        QueryCostWithin ansBG (fun q' => (handleCost q').heap) (kq a) q' (heapB - (handleCost q).heap) ∧
        ∃ aSt', res (writeWords st.bank0 (st.reg 3) (packBits w ansBits)) ansBits.length = some aSt' ∧
          Bank0CoroRefines w ansBG burst q' aSt' (kq a)) ∧
      (∀ a, Fits w (st.bank0 a))

/-- Spec continuation for a single `CompYield G Bool` under `transducer1Impl handle` + `finish`. -/
private def drvLoopYieldSpec {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {Out St : Type}
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (finish : St → Bool → OracleComp (unifSpec + W) Out)
    (s : St) : CompYield G Bool → OracleComp (unifSpec + W) Out
  | .halt aOut => finish s aOut
  | .query q kq => do
      let (ans, s') ← handle s q
      let (aOut, sFin) ← (simulateQ (transducer1Impl handle) (kq ans)).run s'
      finish sFin aOut

private theorem drvLoopSpec_unfold {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out St : Type} (ansBW : W.Domain → Nat)
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (finish : St → Bool → OracleComp (unifSpec + W) Out)
    (oa : OracleComp (unifSpec + G) Bool) (s : St) :
    simulateQ (restrictAnsAt (spec := W) ansBW)
        (do let (aOut, sFin) ← (simulateQ (transducer1Impl handle) oa).run s; finish sFin aOut) =
      simulateQ (liftCoins (specAnsAt W ansBW)) (splitBurst oa) >>= fun y =>
        simulateQ (restrictAnsAt (spec := W) ansBW) (drvLoopYieldSpec handle finish s y) := by
  rw [simulateQ_transducer1Impl_eq_splitBurst, bind_assoc, simulateQ_bind,
    simulateQ_restrictAnsAt_liftCoins]
  apply oracleComp_bind_congr
  intro y _
  cases y with
  | halt aOut => simp [drvLoopYieldSpec]
  | query q kq => simp [drvLoopYieldSpec, bind_assoc]

/-- Reusable Stage-1/Loop query prefix:
    `.mov drvRSite 0 ;; .mov drvROutPtr 3 ;; drvCopyFromBank0Stmt w 1 2 ;; drvDecodeStmt rt advQS drvRBuf 2 ;;
     .mov drvRQ drvRVal ;; .mov drvScratch drvRSt ;; .mov (drvScratch + 1) drvRVal`. -/
theorem drvQueryPre_exec {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords drvFn basePC : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {advQS : WireSchema} {q : G.Domain} {stVal qv : FVal}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hDisj : addrBound ≤ vmBase) (hAdvQS : advQS.fitsW w)
    (hLoSc : drvFP + drvScratch + decScratchRegs advQS + rtMaxRegs ≤ lo)
    {st0 : VMState}
    (hCMovSite : fetchInstr prog drvFn basePC = some (.mov drvRSite 0))
    (hCMovOut : fetchInstr prog drvFn (basePC + 1) = some (.mov drvROutPtr 3))
    (hCCopyQ : CodeAt prog drvFn (basePC + 2) (compileStmt (basePC + 2) (drvCopyFromBank0Stmt w 1 2)))
    (hCDecQ : CodeAt prog drvFn (basePC + 11) (compileStmt (basePC + 11) (drvDecodeStmt rt advQS drvRBuf 2)))
    (hCMovQ : fetchInstr prog drvFn (basePC + 11 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2)) = some (.mov drvRQ drvRVal))
    (hCMovA0 : fetchInstr prog drvFn (basePC + 11 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2) + 1) = some (.mov drvScratch drvRSt))
    (hCMovA1 : fetchInstr prog drvFn (basePC + 11 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2) + 2) = some (.mov (drvScratch + 1) drvRVal))
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = basePC) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hLoHp : lo ≤ st0.hp)
    (hHpB : st0.hp + (wordsFor w n_adv + decHeapBound advQS n_adv) ≤ maxAddr)
    (hUnit0 : UnitAt lo st0) (hReprSt : ReprFVal w st0.mem lo st0.hp (st0.reg drvRSt) stVal)
    (hQLenLe : st0.reg 2 ≤ n_adv) (hFitQ : Fits w (st0.reg 2 + (w - 1)))
    (hQPtrB : 0 < st0.reg 2 → st0.reg 1 + wordsFor w (st0.reg 2) ≤ addrBound)
    (hUnpQ : ValUnpacked w st0.bank0 (st0.reg 1) (st0.reg 2) q)
    (hFitB0 : ∀ a, Fits w (st0.bank0 a))
    (hDecQ : WireCodec.decodeW w advQS (BitCodec.encode q) = some (qv, [])) :
    ∃ st1 : VMState,
      st1.curFn = drvFn ∧
      st1.pc = basePC + 11 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2) + 3 ∧
      st1.fp = drvFP ∧ st1.callStack = [] ∧ st1.bank0 = st0.bank0 ∧
      lo ≤ st1.hp ∧ st1.hp ≤ st0.hp + (wordsFor w n_adv + decHeapBound advQS n_adv) ∧
      UnitAt lo st1 ∧
      st1.reg drvRSite = st0.reg 0 ∧
      st1.reg drvROutPtr = st0.reg 3 ∧
      ReprFVal w st1.mem lo st1.hp (st1.reg drvRQ) qv ∧
      ReprFVal w st1.mem lo st1.hp (st1.mem (drvFP + drvScratch)) stVal ∧
      ReprFVal w st1.mem lo st1.hp (st1.mem (drvFP + drvScratch + 1)) qv ∧
      (∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st1.mem a = st0.mem a) ∧
      DrvDet E st0 st1 (14 + drvDecodeSteps advQS n_adv) (wordsFor w n_adv)
        (wordsFor w n_adv + decHeapBound advQS n_adv) := by
  have hLoSc0 : drvFP + drvScratch ≤ lo := drvSc_base_le hLoSc
  have hLoMax : lo ≤ maxAddr := drv_lo_le_max hLoHp hHpB
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc0 hLoMax
  have hFpSc1 : drvFP + (drvScratch + 1) ≤ maxAddr :=
    Nat.le_trans (drvFp_sc1_le hLoSc (by decide)) hLoMax
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) E.hw
  have hQLenEq : st0.reg 2 = (BitCodec.encode q).length := hUnpQ.1
  have hQBitsLe : (BitCodec.encode q).length ≤ n_adv := hQLenEq ▸ hQLenLe
  have hQWLe : wordsFor w (st0.reg 2) ≤ wordsFor w n_adv := WireCodec.wordsFor_mono hQLenLe
  -- 1. `mov drvRSite 0 ;; mov drvROutPtr 3`
  have dMovS := drvStep_mov E (st := st0) (by rw [hFn0, hPC0]; exact hCMovSite)
    (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS0]; simp)
  let st1 := { st0.setReg drvRSite (st0.reg 0) with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hFp1 : st1.fp = drvFP := hFp0
  have hPC1 : st1.pc = basePC + 1 := by change st0.pc + 1 = basePC + 1; rw [hPC0]
  have dMovO := drvStep_mov E (st := st1) (by rw [show st1.curFn = drvFn from hFn0, hPC1]; exact hCMovOut)
    (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st1.callStack = [] from hCS0]; simp)
  let st2 := { st1.setReg drvROutPtr (st1.reg 3) with pc := st1.pc + 1, steps := st1.steps + 1 }
  have hFn2 : st2.curFn = drvFn := hFn0
  have hFp2 : st2.fp = drvFP := hFp0
  have hCS2 : st2.callStack = [] := hCS0
  have hHp2 : st2.hp = st0.hp := rfl
  have hPC2 : st2.pc = basePC + 2 := by change st1.pc + 1 = basePC + 2; rw [hPC1]
  have hB0_2 : st2.bank0 = st0.bank0 := rfl
  have hMem2Out : ∀ a, a ≠ drvFP + drvRSite → a ≠ drvFP + drvROutPtr → st2.mem a = st0.mem a := fun a h1 h2 => by
    simp only [st2, st1, VMState.setReg, hFp0, Function.update_of_ne h2, Function.update_of_ne h1]
  have hReg2_1 : st2.reg 1 = st0.reg 1 := by unfold VMState.reg; rw [hFp2, hFp0, hMem2Out _ (by decide) (by decide)]
  have hReg2_2 : st2.reg 2 = st0.reg 2 := by unfold VMState.reg; rw [hFp2, hFp0, hMem2Out _ (by decide) (by decide)]
  have hReg2_Site : st2.reg drvRSite = st0.reg 0 := by
    change st2.mem (st2.fp + drvRSite) = st0.reg 0; rw [hFp2]
    simp only [st2, st1, VMState.setReg, hFp0,
      Function.update_of_ne (by decide : drvFP + drvRSite ≠ drvFP + drvROutPtr), Function.update_self]
  have hReg2_Out : st2.reg drvROutPtr = st0.reg 3 := by
    change st2.mem (st2.fp + drvROutPtr) = st0.reg 3; rw [hFp2]
    simp only [st2, VMState.setReg, hFp1, Function.update_self]
    change st1.mem (st1.fp + 3) = st0.reg 3; rw [hFp1]
    simp only [st1, VMState.setReg, hFp0, Function.update_of_ne (by decide : drvFP + 3 ≠ drvFP + drvRSite)]
    simp only [VMState.reg, hFp0]
  -- 2. Copy query from Bank 0
  have hB0CopyB : 0 < wordsFor w (st2.reg 2) → st2.reg 1 + wordsFor w (st2.reg 2) ≤ vmBase := by
    intro hWPos; rw [hReg2_2] at hWPos; rw [hReg2_1, hReg2_2]
    have hLenPos : 0 < st0.reg 2 := by
      cases hR2 : st0.reg 2 with
      | zero =>
          rw [hR2] at hWPos
          have hW0 : wordsFor w 0 = 0 := by
            unfold wordsFor; simp only [Nat.ne_of_gt hwPos, ↓reduceIte, Nat.zero_add]
            exact Nat.div_eq_of_lt (Nat.sub_lt hwPos Nat.zero_lt_one)
          rw [hW0] at hWPos; exact False.elim (Nat.lt_irrefl 0 hWPos)
      | succ _ => exact Nat.succ_pos _
    exact Nat.le_trans (hQPtrB hLenPos) hDisj
  rcases drvCopyFromBank0_exec E hCCopyQ hFn2 hPC2 hFp2 (by rw [hCS2]; simp) hLoSc0
      (hHp2 ▸ hLoHp) (by decide) (by decide) (by decide) (by decide)
      (by rw [hReg2_2]; exact hFitQ)
      (by rw [hHp2, hReg2_2]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hQWLe (Nat.le_add_right _ _)) _) hHpB)
      hB0CopyB with
    ⟨st3, hFn3, hPC3, hB03, hRB3, hHp3, hCopy3, hMem3, dCopyQ⟩
  have hFp3 : st3.fp = drvFP := dCopyQ.hFp.trans hFp2
  have hCS3 : st3.callStack = [] := dCopyQ.hCS.trans hCS2
  have hPC3' : st3.pc = basePC + 11 := by simpa [Nat.add_assoc] using hPC3
  have hBufQ := bufOfBank0Copy hwPos (mem := st3.mem) (b0 := st0.bank0) (buf := st0.hp)
    (fun j hj => by have hC := hCopy3 j (by rw [hReg2_2]; exact hj); rw [hHp2, hB0_2, hReg2_1] at hC; exact hC) hUnpQ hFitB0
  have hReg3_2 : st3.reg 2 = (BitCodec.encode q).length := by
    unfold VMState.reg; rw [hFp3, hMem3 (drvFP + 2) (Or.inl (hHp2 ▸ fp_reg_lt hLoSc0 hLoHp (by decide))) (by decide) (by decide) (by decide) (by decide)]
    rw [← hQLenEq]; simpa [VMState.reg, hFp2] using hReg2_2
  -- 3. Decode query
  rcases drvDecode_exec (maxBits := n_adv) E hCDecQ hFn3 hPC3' hFp3 hCS3 hAdvQS
      (by decide) (by decide) (by decide) (by decide) hLoSc
      (by rw [hHp3, hHp2]; exact Nat.le_trans hLoHp (Nat.le_add_right _ _))
      (by rw [hHp3, hHp2, hReg2_2, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hQWLe _) _) hHpB)
      hLoHp (by rw [hHp3, hHp2, hReg2_2, hQLenEq]) (by rw [hHp2] at hRB3; exact hRB3)
      hReg3_2 hQBitsLe (CompileOps.fits_of_le (Nat.le_trans (hQLenEq ▸ le_rfl) (Nat.le_add_right _ _)) hFitQ) hBufQ.1 hBufQ.2 hDecQ with
    ⟨st4, hFn4, hPC4, hB04, hHp4Le, hReprQ4, hMem4, hRg4, dDecQ⟩
  have hFp4 : st4.fp = drvFP := dDecQ.hFp.trans hFp3
  have hCS4 : st4.callStack = [] := dDecQ.hCS.trans hCS3
  -- 4. `mov drvRQ drvRVal ;; mov drvScratch drvRSt ;; mov (drvScratch + 1) drvRVal`
  have dMovQ := drvStep_mov E (st := st4) (by rw [hFn4, hPC4]; exact hCMovQ)
    (by rw [hFp4]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp4]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS4]; simp)
  let st5 := { st4.setReg drvRQ (st4.reg drvRVal) with pc := st4.pc + 1, steps := st4.steps + 1 }
  have hFp5 : st5.fp = drvFP := hFp4
  have hPC5 : st5.pc = basePC + 11 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2) + 1 := by
    change st4.pc + 1 = _; rw [hPC4]
  have dMovA0 := drvStep_mov E (st := st5) (by rw [show st5.curFn = drvFn from hFn4, hPC5]; exact hCMovA0)
    (by rw [hFp5]; exact hMaxSc) (by rw [hFp5]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st5.callStack = [] from hCS4]; simp)
  let st6 := { st5.setReg drvScratch (st5.reg drvRSt) with pc := st5.pc + 1, steps := st5.steps + 1 }
  have hFp6 : st6.fp = drvFP := hFp4
  have hPC6 : st6.pc = basePC + 11 + stmtCodeLen (drvDecodeStmt rt advQS drvRBuf 2) + 2 := by
    change st5.pc + 1 = _; rw [hPC5]
  have dMovA1 := drvStep_mov E (st := st6) (by rw [show st6.curFn = drvFn from hFn4, hPC6]; exact hCMovA1)
    (by rw [hFp6]; exact hFpSc1) (by rw [hFp6]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st6.callStack = [] from hCS4]; simp)
  let st7 := { st6.setReg (drvScratch + 1) (st6.reg drvRVal) with pc := st6.pc + 1, steps := st6.steps + 1 }
  have hFp7 : st7.fp = drvFP := hFp4
  have dAll : DrvDet E st0 st7 (14 + drvDecodeSteps advQS n_adv) (wordsFor w n_adv)
      (wordsFor w n_adv + decHeapBound advQS n_adv) :=
    ((((((dMovS.trans dMovO).trans dCopyQ).trans dDecQ).trans dMovQ).trans dMovA0).trans dMovA1).weaken
      (Nat.le_of_eq (by change 1 + 1 + 9 + drvDecodeSteps advQS n_adv + 1 + 1 + 1 = (1 + 1 + 9 + 1 + 1 + 1) + drvDecodeSteps advQS n_adv; ac_rfl))
      (by simp only [Nat.zero_add, Nat.add_zero, hReg2_2]; exact hQWLe)
      (by simp only [Nat.zero_add, Nat.add_zero, hReg2_2]; exact Nat.add_le_add_right hQWLe _)
  have hMem7_4 : ∀ a, a < drvFP ∨ lo ≤ a → st7.mem a = st4.mem a := fun a ha => by
    have h1 : a ≠ drvFP + (drvScratch + 1) := fp_sc1_ne_of_lt_or_lo hLoSc (by decide) ha
    have h2 : a ≠ drvFP + drvScratch := fp_sc_ne_of_lt_or_lo hLoSc (by decide) ha
    have h3 : a ≠ drvFP + drvRQ := fp_reg_ne_of_lt_or_lo hLoSc0 (by decide) ha
    simp only [st7, st6, st5, VMState.setReg, hFp4,
      Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  have hMem7_0 : ∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st7.mem a = st0.mem a := fun a ha => by
    have ha' : a < drvFP ∨ lo ≤ a := ha.elim Or.inl (fun h => Or.inr h.1)
    have h74 := hMem7_4 a ha'
    have h43 := hMem4 a (ha.elim Or.inl (fun h => Or.inr ⟨h.1, hHp3 ▸ hHp2 ▸ Nat.lt_of_lt_of_le h.2 (Nat.le_add_right _ _)⟩))
    have h32 := hMem3 a (Or.inl (ha.elim (fun h => hHp2 ▸ Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hLoSc0 hLoHp))) (fun h => hHp2 ▸ h.2)))
      (fp_reg_ne_of_lt_or_lo hLoSc0 (by decide) ha') (fp_reg_ne_of_lt_or_lo hLoSc0 (by decide) ha')
      (fp_reg_ne_of_lt_or_lo hLoSc0 (by decide) ha') (fp_reg_ne_of_lt_or_lo hLoSc0 (by decide) ha')
    have h20 := hMem2Out a (fp_reg_ne_of_lt_or_lo hLoSc0 (by decide) ha') (fp_reg_ne_of_lt_or_lo hLoSc0 (by decide) ha')
    rw [h74, h43, h32, h20]
  have hReg4_Keep : ∀ r < drvScratch, r ≠ drvRPos → r ≠ drvROk → r ≠ drvRVal →
      r ≠ drvRWords → r ≠ drvRTmp1 → r ≠ drvRBuf → r ≠ drvRZero → st4.reg r = st2.reg r := by
    intro r hr h1 h2 h3 h4 h5 h6 h7
    rw [hRg4 r hr h1 h2 h3]
    unfold VMState.reg
    rw [hFp3, hFp2, hMem3 (drvFP + r) (Or.inl (hHp2 ▸ fp_reg_lt hLoSc0 hLoHp hr))
      (fun h => h4 (Nat.add_left_cancel h)) (fun h => h5 (Nat.add_left_cancel h))
      (fun h => h6 (Nat.add_left_cancel h)) (fun h => h7 (Nat.add_left_cancel h))]
  have hReg7_Q : st7.reg drvRQ = st4.reg drvRVal := by
    change st7.mem (st7.fp + drvRQ) = st4.reg drvRVal; rw [hFp7]
    simp only [st7, st6, st5, VMState.setReg, hFp4,
      Function.update_of_ne (by decide : drvFP + drvRQ ≠ drvFP + (drvScratch + 1)),
      Function.update_of_ne (by decide : drvFP + drvRQ ≠ drvFP + drvScratch), Function.update_self]
  have hReg4_St : st4.reg drvRSt = st0.reg drvRSt := by
    rw [hReg4_Keep drvRSt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    unfold VMState.reg; rw [hFp2, hFp0, hMem2Out _ (by decide) (by decide)]
  refine ⟨st7, hFn4, by change st6.pc + 1 = _; rw [hPC6], hFp7, hCS4,
    hB04.trans (hB03.trans hB0_2), Nat.le_trans hLoHp dAll.hHpLe,
    nat_le_add_of_sub_le dAll.hHpB,
    unitAt_of_agree hUnit0 (hMem7_0 lo (Or.inr ⟨le_rfl, hUnit0.1⟩)) dAll.hHpLe, ?_, ?_, ?_, ?_, ?_, hMem7_0, dAll⟩
  · change st7.mem (st7.fp + drvRSite) = st0.reg 0; rw [hFp7]
    simp only [st7, st6, st5, VMState.setReg, hFp4,
      Function.update_of_ne (by decide : drvFP + drvRSite ≠ drvFP + (drvScratch + 1)),
      Function.update_of_ne (by decide : drvFP + drvRSite ≠ drvFP + drvScratch),
      Function.update_of_ne (by decide : drvFP + drvRSite ≠ drvFP + drvRQ)]
    have h4S : st4.reg drvRSite = st0.reg 0 := by
      rw [hReg4_Keep drvRSite (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hReg2_Site
    simpa [VMState.reg, hFp4] using h4S
  · change st7.mem (st7.fp + drvROutPtr) = st0.reg 3; rw [hFp7]
    simp only [st7, st6, st5, VMState.setReg, hFp4,
      Function.update_of_ne (by decide : drvFP + drvROutPtr ≠ drvFP + (drvScratch + 1)),
      Function.update_of_ne (by decide : drvFP + drvROutPtr ≠ drvFP + drvScratch),
      Function.update_of_ne (by decide : drvFP + drvROutPtr ≠ drvFP + drvRQ)]
    have h4O : st4.reg drvROutPtr = st0.reg 3 := by
      rw [hReg4_Keep drvROutPtr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hReg2_Out
    simpa [VMState.reg, hFp4] using h4O
  · rw [hReg7_Q]; exact hReprQ4.mono_hp le_rfl (fun a h1 _ => hMem7_4 a (Or.inr h1))
  · have hVal0 : st7.mem (drvFP + drvScratch) = st0.reg drvRSt := by
      simp only [st7, st6, VMState.setReg, hFp5,
        Function.update_of_ne (by decide : drvFP + drvScratch ≠ drvFP + (drvScratch + 1)), Function.update_self]
      change st5.mem (st5.fp + drvRSt) = st0.reg drvRSt; rw [hFp5]
      simp only [st5, VMState.setReg, hFp4, Function.update_of_ne (by decide : drvFP + drvRSt ≠ drvFP + drvRQ)]
      simpa [VMState.reg, hFp4] using hReg4_St
    rw [hVal0]; exact hReprSt.mono_hp dAll.hHpLe (fun a h1 h2 => hMem7_0 a (Or.inr ⟨h1, h2⟩))
  · have hVal1 : st7.mem (drvFP + drvScratch + 1) = st4.reg drvRVal := by
      rw [Nat.add_assoc]
      simp only [st7, VMState.setReg, hFp6, Function.update_self]
      change st6.mem (st6.fp + drvRVal) = st4.reg drvRVal; rw [hFp6]
      simp only [st6, st5, VMState.setReg, hFp4,
        Function.update_of_ne (by decide : drvFP + drvRVal ≠ drvFP + drvScratch),
        Function.update_of_ne (by decide : drvFP + drvRVal ≠ drvFP + drvRQ)]
      simp only [VMState.reg, hFp4]
    rw [hVal1]; exact hReprQ4.mono_hp le_rfl (fun a h1 _ => hMem7_4 a (Or.inr h1))

/-- Reusable 2-load tuple unpacker: `.load drvRSt rBase 2 ;; .load drvRVal rBase 3`. -/
theorem drvUnpackTuple_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn basePC rBase : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {v0 v1 : FVal}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hLo : drvFP + drvScratch ≤ lo) (hBaseLe : rBase ≤ drvScratch)
    (hBaseNe : rBase ≠ drvRSt)
    {st0 : VMState}
    (hC0 : fetchInstr prog drvFn basePC = some (.load drvRSt rBase 2))
    (hC1 : fetchInstr prog drvFn (basePC + 1) = some (.load drvRVal rBase 3))
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = basePC) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hHpMax : st0.hp ≤ maxAddr)
    (hTup : ReprFVal w st0.mem lo st0.hp (st0.reg rBase) (.tuple [v0, v1])) :
    ∃ st1 : VMState,
      st1.curFn = drvFn ∧ st1.pc = basePC + 2 ∧ st1.fp = drvFP ∧ st1.callStack = [] ∧
      st1.bank0 = st0.bank0 ∧ st1.hp = st0.hp ∧
      ReprFVal w st1.mem lo st1.hp (st1.reg drvRSt) v0 ∧
      ReprFVal w st1.mem lo st1.hp (st1.reg drvRVal) v1 ∧
      (∀ a, a ≠ drvFP + drvRSt → a ≠ drvFP + drvRVal → st1.mem a = st0.mem a) ∧
      DrvDet E st0 st1 2 0 0 := by
  have hTI := ReprFVal.tuple_iff.mp hTup
  have hTupLo : lo ≤ st0.reg rBase := hTI.1
  have hTupHp : st0.reg rBase + 4 ≤ st0.hp := by simpa using hTI.2.1
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hTupLo (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hTupHp hHpMax))
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLo hLoMax
  have d0 := drvStep_load E (st := st0) (by rw [hFn0, hPC0]; exact hC0)
    (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hFp0]; exact fp_reg_le hMaxSc hBaseLe)
    (Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) _) (Nat.le_trans hTupHp hHpMax))
    (by rw [hCS0]; simp)
  let st1 := { st0.setReg drvRSt (st0.mem (st0.reg rBase + 2)) with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hFp1 : st1.fp = drvFP := hFp0
  have hPC1 : st1.pc = basePC + 1 := by change st0.pc + 1 = basePC + 1; rw [hPC0]
  have hBase1 : st1.reg rBase = st0.reg rBase := by
    unfold VMState.reg; rw [hFp1, hFp0]
    simp only [st1, VMState.setReg, hFp0, Function.update_of_ne (fun h => hBaseNe (Nat.add_left_cancel h))]
  have d1 := drvStep_load E (st := st1) (by rw [show st1.curFn = drvFn from hFn0, hPC1]; exact hC1)
    (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hFp1]; exact fp_reg_le hMaxSc hBaseLe)
    (by rw [hBase1]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 4) _) (Nat.le_trans hTupHp hHpMax))
    (by rw [show st1.callStack = [] from hCS0]; simp)
  let st2 := { st1.setReg drvRVal (st1.mem (st1.reg rBase + 3)) with pc := st1.pc + 1, steps := st1.steps + 1 }
  have hFp2 : st2.fp = drvFP := hFp0
  have hMemOut : ∀ a, a ≠ drvFP + drvRSt → a ≠ drvFP + drvRVal → st2.mem a = st0.mem a := fun a h1 h2 => by
    simp only [st2, st1, VMState.setReg, hFp0, Function.update_of_ne h2, Function.update_of_ne h1]
  have hPresHeap : ∀ a, lo ≤ a → a < st0.hp → st2.mem a = st0.mem a := fun a h1 _ =>
    hMemOut a (fp_reg_ne_of_lo hLo (by decide) h1) (fp_reg_ne_of_lo hLo (by decide) h1)
  refine ⟨st2, hFn0, by change st1.pc + 1 = basePC + 2; rw [hPC1], hFp2, hCS0, rfl, rfl, ?_, ?_, hMemOut, d0.trans d1⟩
  · have hV : st2.reg drvRSt = st0.mem (st0.reg rBase + 2) := by
      change st2.mem (st2.fp + drvRSt) = _; rw [hFp2]
      simp only [st2, st1, VMState.setReg, hFp0,
        Function.update_of_ne (by decide : drvFP + drvRSt ≠ drvFP + drvRVal), Function.update_self]
    rw [hV]; exact (hTI.2.2.2.2.2 0 (by simp)).mono_hp le_rfl hPresHeap
  · have hV : st2.reg drvRVal = st0.mem (st0.reg rBase + 3) := by
      change st2.mem (st2.fp + drvRVal) = _; rw [hFp2]
      simp only [st2, VMState.setReg, hFp1, Function.update_self]
      rw [hBase1]
      simp only [st1, VMState.setReg, hFp0,
        Function.update_of_ne (fp_reg_ne_of_lo (r := drvRSt) hLo (by decide) (Nat.le_trans hTupLo (Nat.le_add_right _ 3)))]
    rw [hV]; exact (hTI.2.2.2.2.2 1 (by simp)).mono_hp le_rfl hPresHeap

/-- Reusable answer-encode + Bank-0 copy-back + yield-register setup:
    `drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS ;; drvCopyToBank0Stmt w ;;
     .mov 0 drvRSite ;; .mov 4 drvRPos`. -/
theorem drvAnsPost_exec {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords drvFn basePC advAMaxBits : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {advQS advAS : WireSchema}
    {q : G.Domain} {ans : G.Range q} {qv av stVal : FVal} {aBits : List Bool}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hDisj : addrBound ≤ vmBase) (hAdvQS : advQS.fitsW w) (hAdvAS : advAS.fitsW w)
    (hLoScQ : drvFP + drvScratch + encScratchRegs advQS + rtMaxRegs ≤ lo)
    (hLoScA : drvFP + drvScratch + encScratchRegs advAS + rtMaxRegs ≤ lo)
    (hFitAdvA : Fits w (advAMaxBits + (w - 1))) (hFitAdvAW : Fits w (wordsFor w advAMaxBits))
    {st0 : VMState}
    (hCEncA : CodeAt prog drvFn basePC (compileStmt basePC (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS)))
    (hCCopyA : CodeAt prog drvFn (basePC + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS))
      (compileStmt (basePC + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS)) (drvCopyToBank0Stmt w)))
    (hCMov0 : fetchInstr prog drvFn (basePC + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS) + 8) = some (.mov 0 drvRSite))
    (hCMov4 : fetchInstr prog drvFn (basePC + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS) + 9) = some (.mov 4 drvRPos))
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = basePC) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hLoHp : lo ≤ st0.hp)
    (hHpB : st0.hp + wordsFor w advAMaxBits ≤ maxAddr)
    (hUnit0 : UnitAt lo st0)
    (hReprSt : ReprFVal w st0.mem lo st0.hp (st0.reg drvRSt) stVal)
    (hReprQ : ReprFVal w st0.mem lo st0.hp (st0.reg drvRQ) qv)
    (hReprA : ReprFVal w st0.mem lo st0.hp (st0.reg drvRVal) av)
    (hEncQ : WireCodec.encode advQS qv = some (BitCodec.encode q))
    (hEncA : WireCodec.encode advAS av = some aBits)
    (hAnsEq : BitCodec.encode q ++ aBits = BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))
    (hQBitsLe : (BitCodec.encode q).length ≤ n_adv)
    (hAnsLenLe : (BitCodec.encode q).length + aBits.length ≤ advAMaxBits)
    (hOutPtrB : 0 < (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length →
      st0.reg drvROutPtr + wordsFor w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length ≤ addrBound) :
    ∃ st1 : VMState,
      st1.curFn = drvFn ∧
      st1.pc = basePC + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS) + 10 ∧
      st1.fp = drvFP ∧ st1.callStack = [] ∧
      st1.hp = st0.hp + wordsFor w advAMaxBits ∧
      st1.reg 0 = st0.reg drvRSite ∧
      st1.reg 4 = (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length ∧
      st1.bank0 = writeWords st0.bank0 (st0.reg drvROutPtr)
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))) ∧
      UnitAt lo st1 ∧
      ReprFVal w st1.mem lo st1.hp (st1.reg drvRSt) stVal ∧
      DrvDet E st0 st1 (10 + drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits)
        (wordsFor w advAMaxBits) (wordsFor w advAMaxBits) := by
  have hLoSc : drvFP + drvScratch ≤ lo := drvSc_base_le hLoScQ
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc (drv_lo_le_max hLoHp hHpB)
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) E.hw
  have hAnsBitsLen : (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length =
      (BitCodec.encode q).length + aBits.length := by rw [← hAnsEq, List.length_append]
  rcases drvEncodeAns_exec (maxQBits := n_adv) (maxABits := advAMaxBits) E hCEncA
      hFn0 hPC0 hFp0 hCS0 hAdvQS hAdvAS hLoScQ hLoScA hLoHp hHpB hFitAdvAW
      hReprQ hReprA hEncQ hEncA hQBitsLe (Nat.le_trans (Nat.le_add_left _ _) hAnsLenLe)
      (Nat.le_trans hAnsLenLe (WireCodec.wordsFor_pos_mul hwPos))
      (CompileOps.fits_of_le (Nat.le_trans hAnsLenLe (Nat.le_add_right _ _)) hFitAdvA) with
    ⟨st1, hFn1, hPC1, hB01, hHp1, hRB1, hRP1, hBF1, hSlice1, hBZ1, hMem1, hRg1, dEncA⟩
  have hFp1 : st1.fp = drvFP := dEncA.hFp.trans hFp0
  have hCS1 : st1.callStack = [] := dEncA.hCS.trans hCS0
  have hReg1_Out : st1.reg drvROutPtr = st0.reg drvROutPtr := hRg1 drvROutPtr (by decide) (by decide) (by decide)
  have hReg1_Site : st1.reg drvRSite = st0.reg drvRSite := hRg1 drvRSite (by decide) (by decide) (by decide)
  have hAWLe : wordsFor w (st1.reg drvRPos) ≤ wordsFor w advAMaxBits := by
    rw [hRP1]; exact WireCodec.wordsFor_mono hAnsLenLe
  rcases drvCopyToBank0_exec E hCCopyA hFn1 hPC1 hFp1 (by rw [hCS1]; simp) hLoSc
      (hHp1 ▸ Nat.le_trans hLoHp (Nat.le_add_right _ _)) (by rw [hHp1]; exact hHpB) (by rw [hRB1]; exact hLoHp)
      (by rw [hRP1]; exact CompileOps.fits_of_le (Nat.add_le_add_right hAnsLenLe _) hFitAdvA)
      (by rw [hRB1]; exact Nat.le_trans (Nat.add_le_add_left hAWLe _) hHpB)
      (fun hPos => by
        rw [hReg1_Out, hRP1, ← hAnsBitsLen]
        have hLenPos : 0 < (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length := by
          cases hL : (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length with
          | zero =>
              rw [hRP1, ← hAnsBitsLen, hL] at hPos
              have hW0 : wordsFor w 0 = 0 := by
                unfold wordsFor; simp only [Nat.ne_of_gt hwPos, ↓reduceIte, Nat.zero_add]
                exact Nat.div_eq_of_lt (Nat.sub_lt hwPos Nat.zero_lt_one)
              rw [hW0] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
          | succ _ => exact Nat.succ_pos _
        exact Nat.le_trans (hOutPtrB hLenPos) hDisj) with
    ⟨st2, hFn2, hPC2, hHp2, hB02, hMem2, dCopyA⟩
  have hFp2 : st2.fp = drvFP := dCopyA.hFp.trans hFp1
  have hCS2 : st2.callStack = [] := dCopyA.hCS.trans hCS1
  have dMov0 := drvStep_mov E (st := st2) (by rw [hFn2, hPC2]; exact hCMov0)
    (by rw [hFp2]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hFp2]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS2]; simp)
  let st3 := { st2.setReg 0 (st2.reg drvRSite) with pc := st2.pc + 1, steps := st2.steps + 1 }
  have hFp3 : st3.fp = drvFP := hFp2
  have hPC3 : st3.pc = basePC + stmtCodeLen (drvEncodeAnsStmt rt (wordsFor w advAMaxBits) advQS advAS) + 9 := by
    change st2.pc + 1 = _; rw [hPC2]
  have dMov4 := drvStep_mov E (st := st3) (by rw [show st3.curFn = drvFn from hFn2, hPC3]; exact hCMov4)
    (by rw [hFp3]; exact fp_reg_le hMaxSc (by decide))
    (by rw [hFp3]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st3.callStack = [] from hCS2]; simp)
  let st4 := { st3.setReg 4 (st3.reg drvRPos) with pc := st3.pc + 1, steps := st3.steps + 1 }
  have hFp4 : st4.fp = drvFP := hFp2
  have hHp4 : st4.hp = st0.hp + wordsFor w advAMaxBits := hHp2.trans hHp1
  have hPres04 : ∀ a, lo ≤ a → a < st0.hp → st4.mem a = st0.mem a := fun a h1 h2 => by
    have h42 : st4.mem a = st2.mem a := by
      simp only [st4, st3, VMState.setReg, hFp2,
        Function.update_of_ne (fp_reg_ne_of_lo (r := 4) hLoSc (by decide) h1),
        Function.update_of_ne (fp_reg_ne_of_lo (r := 0) hLoSc (by decide) h1)]
    rw [h42, hMem2 a (fp_reg_ne_of_lo hLoSc (by decide) h1) (fp_reg_ne_of_lo hLoSc (by decide) h1) (fp_reg_ne_of_lo hLoSc (by decide) h1),
        hMem1 a (Or.inr ⟨h1, h2⟩)]
  have dAll : DrvDet E st0 st4 (10 + drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits)
      (wordsFor w advAMaxBits) (wordsFor w advAMaxBits) :=
    (((dEncA.trans dCopyA).trans dMov0).trans dMov4).weaken
      (Nat.le_of_eq (by change _ + 8 + 1 + 1 = (8 + 1 + 1) + _; ac_rfl)) (by rw [Nat.zero_add]; exact hAWLe)
      le_rfl
  refine ⟨st4, hFn2, by change st3.pc + 1 = _; rw [hPC3], hFp4, hCS2, hHp4, ?_, ?_, ?_,
    unitAt_of_agree hUnit0 (hPres04 lo le_rfl hUnit0.1) (by rw [hHp4]; exact Nat.le_add_right _ _), ?_, dAll⟩
  · unfold VMState.reg; rw [hFp4]
    simp only [st4, st3, VMState.setReg, hFp2,
      Function.update_of_ne (by decide : drvFP + 0 ≠ drvFP + 4), Function.update_self]
    unfold VMState.reg; rw [hFp2, hMem2 _ (by decide) (by decide) (by decide)]
    simpa [VMState.reg, hFp1] using hReg1_Site
  · unfold VMState.reg; rw [hFp4]
    simp only [st4, VMState.setReg, hFp3, Function.update_self]
    unfold VMState.reg; rw [hFp3]
    simp only [st3, VMState.setReg, hFp2, Function.update_of_ne (by decide : drvFP + drvRPos ≠ drvFP + 0)]
    rw [hMem2 _ (by decide) (by decide) (by decide), hAnsBitsLen]
    simpa [VMState.reg, hFp1] using hRP1
  · change st2.bank0 = _
    rw [hB02, hB01, hReg1_Out, hRB1, hRP1, ← hAnsBitsLen]
    exact copyToBank0_eq_writeWords hwPos st0.bank0 st1.mem (st0.reg drvROutPtr) st0.hp
      (wordsFor w advAMaxBits) (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))
      hBF1 (by rw [← hAnsEq]; exact hSlice1) (by rw [hAnsBitsLen]; exact hBZ1)
      (by rw [hAnsBitsLen]; exact WireCodec.wordsFor_mono hAnsLenLe)
  · have hSt4 : st4.reg drvRSt = st0.reg drvRSt := by
      unfold VMState.reg; rw [hFp4]
      simp only [st4, st3, VMState.setReg, hFp2,
        Function.update_of_ne (by decide : drvFP + drvRSt ≠ drvFP + 4),
        Function.update_of_ne (by decide : drvFP + drvRSt ≠ drvFP + 0)]
      rw [hMem2 _ (by decide) (by decide) (by decide)]
      simpa [VMState.reg, hFp1] using hRg1 drvRSt (by decide) (by decide) (by decide)
    rw [hSt4]; exact hReprSt.mono_hp (by rw [hHp4]; exact Nat.le_add_right _ _) hPres04

/-- Inductive core of `drvLoopAndFinishStmt` starting at `whilePC = loopPC + 1` with `reg drvRZero = 0`,
    using split-aware `QueryCostWithin` budgets `(stepB, bulkB, qB, heapB)`. -/
theorem drvLoopYieldInv_of_regs {ιG : Type} {G : OracleSpec ιG} {AdvSt : Type}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w addrBound n_adv qBound stepB bulkB qB heapB curSite : Nat}
    {ansBG : G.Domain → Nat} {handleCost : G.Domain → FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    {st0 st1 : VMState} {cur : AdvCursor AdvSt} {y : CompYield G Bool}
    (hB0 : st1.bank0 = st0.bank0) (hRegs : ∀ r < 5, st1.reg r = st0.reg r)
    (hInv : DrvLoopYieldInv w addrBound n_adv ansBG handleCost burst qBound stepB bulkB qB heapB st0 curSite cur y) :
    DrvLoopYieldInv w addrBound n_adv ansBG handleCost burst qBound stepB bulkB qB heapB st1 curSite cur y := by
  cases y with
  | halt aOut =>
      rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h1, h2, (hRegs 0 (by decide)).trans h3, (hRegs 2 (by decide)).trans h4,
        by rw [hRegs 2 (by decide)]; exact h5,
        by rw [hRegs 1 (by decide), hRegs 2 (by decide)]; exact h6,
        by rw [hB0, hRegs 1 (by decide), hRegs 2 (by decide)]; exact h7,
        by rw [hB0]; exact h8⟩
  | query q kq =>
      rcases hInv with ⟨q0, res0, h1, h2, h3, h4, h5, h6, h7, h8, hS, hB, hQ, hH, h9, h10⟩
      refine ⟨q0, res0, h1, h2, h3, (hRegs 0 (by decide)).trans h4,
        by rw [hRegs 2 (by decide)]; exact h5,
        by rw [hRegs 2 (by decide)]; exact h6,
        by rw [hRegs 1 (by decide), hRegs 2 (by decide)]; exact h7,
        by rw [hB0, hRegs 1 (by decide), hRegs 2 (by decide)]; exact h8,
        hS, hB, hQ, hH,
        fun a hSa => by rw [hB0, hRegs 3 (by decide)]; exact h9 a hSa,
        by rw [hB0]; exact h10⟩

private theorem nat_hp_pre_bound {hp0 q' a b c heapB finHp maxA : Nat}
    (hB : hp0 + (q' + 1) * (a + b + c) + heapB + finHp ≤ maxA) :
    hp0 + (a + b) ≤ maxA := by
  have h1 : a + b ≤ (q' + 1) * (a + b + c) :=
    Nat.le_trans (Nat.le_add_right (a + b) c) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  exact Nat.le_trans (Nat.add_le_add_left h1 hp0) (Nat.le_trans (Nat.le_add_right _ heapB) (Nat.le_trans (Nat.le_add_right _ finHp) hB))

private theorem nat_hp_call_bound {hp0 hp8 q' a b c curH heapB finHp maxA : Nat}
    (h8 : hp8 ≤ hp0 + (a + b)) (hCur : curH ≤ heapB)
    (hB : hp0 + (q' + 1) * (a + b + c) + heapB + finHp ≤ maxA) :
    hp8 + curH ≤ maxA := by
  have h1 : a + b ≤ (q' + 1) * (a + b + c) :=
    Nat.le_trans (Nat.le_add_right (a + b) c) (Nat.le_mul_of_pos_left _ (Nat.succ_pos q'))
  have h2 : hp8 + curH ≤ hp0 + (q' + 1) * (a + b + c) + heapB :=
    Nat.add_le_add (Nat.le_trans h8 (Nat.add_le_add_left h1 hp0)) hCur
  exact Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ finHp) hB)

private theorem nat_hp_encA_bound {hp0 hp9 q' a b c curH heapB finHp maxA : Nat}
    (h9 : hp9 ≤ hp0 + (a + b + curH)) (hCur : curH ≤ heapB)
    (hB : hp0 + (q' + 1) * (a + b + c) + heapB + finHp ≤ maxA) :
    hp9 + c ≤ maxA := by
  have h1 : (a + b + curH) + c = (a + b + c) + curH := by
    rw [Nat.add_assoc (a + b), Nat.add_comm curH c, ← Nat.add_assoc]
  have h2 : hp9 + c ≤ hp0 + ((a + b + c) + curH) := by
    rw [← h1, ← Nat.add_assoc hp0]; exact Nat.add_le_add_right h9 c
  have h3 : (a + b + c) + curH ≤ (q' + 1) * (a + b + c) + heapB :=
    Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos q')) hCur
  exact Nat.le_trans h2 (Nat.le_trans (by rw [Nat.add_assoc hp0]; exact Nat.add_le_add_left h3 hp0) (Nat.le_trans (Nat.le_add_right _ finHp) hB))

private theorem nat_sf_cur_bound {q' iter mult cur tot fin sf : Nat}
    (hCur : cur ≤ tot) (hFuel : (q' + 1) * iter + mult * tot + fin ≤ sf) :
    iter + mult * cur ≤ sf :=
  Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos q')) (Nat.mul_le_mul_left mult hCur))
    (Nat.le_trans (Nat.le_add_right _ fin) hFuel)

private theorem nat_pre_step_le (d : Nat) : 1 + (14 + d) ≤ 15 + d := by
  rw [← Nat.add_assoc]

private theorem nat_post_step_le (e : Nat) : 2 + (10 + e) ≤ 12 + e := by
  rw [← Nat.add_assoc]

private theorem nat_iter_hp_eq (a b c d : Nat) : (a + b) + d + c = (a + b + c) + d := by
  rw [Nat.add_assoc (a + b), Nat.add_comm d c, ← Nat.add_assoc]

private theorem nat_iter_bk_eq (a b c : Nat) : a + b + c = (a + c) + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem drvLoop_core {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {Out St AdvSt : Type} [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat}
    {drvFn loopPC advAMaxBits outMaxBits handleId finishId handleFuel finishFuel callDepth : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W}
    {advQS advAS outS : WireSchema} {stInv : St → FVal → Prop} {qVal : G.Domain → FVal}
    {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {handleCost : G.Domain → FCost} {finishCost : FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (C : DrvLoopCtx G W w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords
      drvFn loopPC advAMaxBits outMaxBits handleId finishId handleFuel finishFuel callDepth
      layout prog ansBG ansBW p oracleSem advQS advAS outS stInv qVal handle finish handleCost finishCost)
    (hBSafe : Bank0BurstSafe G w addrBound n_adv ansBG burst) :
    ∀ (qBound : Nat) {stepB bulkB qB heapB yf sf curSite : Nat} {st0 : VMState} {cur : AdvCursor AdvSt}
      {s : St} {stVal : FVal} {y : CompYield G Bool},
      qBound ≤ yf →
      st0.curFn = drvFn → st0.pc = loopPC + 1 → st0.fp = drvFP → st0.callStack = [] →
      lo ≤ st0.hp →
      st0.hp + qBound * drvLoopIterBaseHeap w n_adv advAMaxBits advQS + heapB +
        drvLoopFinHeap w outMaxBits finishCost ≤ maxAddr →
      UnitAt lo st0 → stInv s stVal →
      ReprFVal w st0.mem lo st0.hp (st0.reg drvRSt) stVal →
      st0.reg drvRZero = 0 →
      DrvLoopYieldInv w addrBound n_adv ansBG handleCost burst qBound stepB bulkB qB heapB st0 curSite cur y →
      qBound * drvLoopIterBaseSteps w n_adv advAMaxBits p handleId advQS advAS +
        progStepMult p * stepB + drvLoopFinSteps w outMaxBits p finishId outS finishCost ≤ sf →
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st0 curSite cur ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 cur)
        (simulateQ (restrictAnsAt (spec := W) ansBW) (drvLoopYieldSpec handle finish s y))
        (DrvLoopPost w st0
          (qBound * drvLoopIterBaseSteps w n_adv advAMaxBits p handleId advQS advAS +
            progStepMult p * stepB + drvLoopFinSteps w outMaxBits p finishId outS finishCost)
          (qBound * drvLoopIterBaseBulk w n_adv advAMaxBits + bulkB +
            drvLoopFinBulk w outMaxBits finishCost)
          (qB + finishCost.q)
          (qBound * drvLoopIterBaseHeap w n_adv advAMaxBits advQS + heapB +
            drvLoopFinHeap w outMaxBits finishCost)) := by
  intro qBound
  induction qBound with
  | zero =>
      intro stepB bulkB qB heapB yf sf curSite st0 cur s stVal y _ hFn0 hPC0 hFp0 hCS0 hLoHp hHpB hUnit0 hStInv hReprSt hRegZ hYInv hFuel
      cases y with
      | query q kq => rcases hYInv with ⟨_, _, hEq, _⟩; cases hEq
      | halt aOut =>
          rcases hYInv with ⟨rfl, rfl, hReg0, hLen1, hFitA, hPtrB, hUnp, hFitB0⟩
          have hH := drvLoopHalt_sound (burst := burst) (yf := yf) (sf := sf) C hFn0 hPC0 hFp0 hCS0 hLoHp
            (nat_add_le_of_add3 hHpB) hUnit0 hStInv hReprSt hReg0 hRegZ hLen1 hFitA hPtrB hUnp hFitB0
            (Nat.le_trans (Nat.le_add_left _ _) hFuel)
          exact ⟨hH.1, coupledR_weaken hH.2 fun _ _ hP =>
            hP.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩
  | succ q' ih =>
      intro stepB bulkB qB heapB yf sf curSite st0 cur s stVal y hYf hFn0 hPC0 hFp0 hCS0 hLoHp hHpB hUnit0 hStInv hReprSt hRegZ hYInv hFuel
      cases y with
      | halt aOut =>
          rcases hYInv with ⟨rfl, rfl, hReg0, hLen1, hFitA, hPtrB, hUnp, hFitB0⟩
          have hH := drvLoopHalt_sound (burst := burst) (yf := yf) (sf := sf) C hFn0 hPC0 hFp0 hCS0 hLoHp
            (nat_add_le_of_add3 hHpB) hUnit0 hStInv
            hReprSt hReg0 hRegZ hLen1 hFitA hPtrB hUnp hFitB0
            (Nat.le_trans (Nat.le_add_left _ _) hFuel)
          exact ⟨hH.1, coupledR_weaken hH.2 fun _ _ hP =>
            hP.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩
      | query q kq =>
          rcases hYInv with ⟨q'', res, hQEq, rfl, hSiteNe, hReg0, hQLenLe, hFitQ, hQPtrB, hUnpQ,
            hStepQ, hBulkQ, hQQQ, hHeapQ, hAnsRef, hFitB0⟩
          injection hQEq with hQEq'; subst hQEq'
          let iterBaseSt := drvLoopIterBaseSteps w n_adv advAMaxBits p handleId advQS advAS
          let iterBaseBk := drvLoopIterBaseBulk w n_adv advAMaxBits
          let iterBaseHp := drvLoopIterBaseHeap w n_adv advAMaxBits advQS
          let finSt := drvLoopFinSteps w outMaxBits p finishId outS finishCost
          let finBk := drvLoopFinBulk w outMaxBits finishCost
          let finHp := drvLoopFinHeap w outMaxBits finishCost
          let stepB' := stepB - (handleCost q).steps
          let bulkB' := bulkB - (handleCost q).bulk
          let qB' := qB - (handleCost q).q
          let heapB' := heapB - (handleCost q).heap
          change st0.hp + (q' + 1) * iterBaseHp + heapB + finHp ≤ maxAddr at hHpB
          change (q' + 1) * iterBaseSt + progStepMult p * stepB + finSt ≤ sf at hFuel
          have hStepCur : (15 + drvDecodeSteps advQS n_adv) + drvCallSteps p handleId (handleCost q) +
              (12 + drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits) + 3 =
              iterBaseSt + progStepMult p * (handleCost q).steps :=
            nat_loop_iter_steps _ _ _ _ _
          have hLoSc : drvFP + drvScratch ≤ lo := drvSc_base_le C.hLoSc
          have hLoMax : lo ≤ maxAddr := drv_lo_le_max3 hLoHp hHpB
          have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc hLoMax
          have hQLenEq : st0.reg 2 = (BitCodec.encode q).length := hUnpQ.1
          have hQBitsLe : (BitCodec.encode q).length ≤ n_adv := hQLenEq ▸ hQLenLe
          rcases drvLoopAndFinish_carve_body C.hCode with
            ⟨exitTgt, decQEnd, encAEnd, hCBr, hCMovSite, hCMovOut, hCCopyQ, hCDecQ, hDecQEq,
             hCMovQ, hCMovA0, hCMovA1, hCCallH, hCLoadSt, hCLoadVal, hCEncA, hEncAEq,
             hCCopyA, hCMov0, hCMov4, hCYield, hCZeroEnd, hCJmpEnd⟩
          have hStopLt : decQEnd + 4 < (prog[drvFn]'C.hDrvLt).size :=
            fetchInstr_pc_lt C.hDrvLt hCLoadSt
          have dBr := drvStep_brEq C.E (st := st0) (by rw [hFn0, hPC0]; exact hCBr)
            (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide))
            (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS0]; simp)
          let st1 := { st0 with pc := if st0.reg 0 = st0.reg drvRZero then exitTgt else st0.pc + 1, steps := st0.steps + 1 }
          have hNe0 : st0.reg 0 ≠ st0.reg drvRZero := by rw [hReg0, hRegZ]; exact hSiteNe
          have hPC1 : st1.pc = loopPC + 2 := by simp [st1, hNe0, hPC0, Nat.add_assoc]
          have hLoScAdvQ : drvFP + drvScratch + decScratchRegs advQS + rtMaxRegs ≤ lo :=
            drvSc_le_of_le C.hLoSc le_max5_1
          have hHpPreB : st1.hp + (wordsFor w n_adv + decHeapBound advQS n_adv) ≤ maxAddr :=
            nat_hp_pre_bound hHpB
          rcases drvQueryPre_exec (st0 := st1) C.E C.hDisj C.hAdvQS hLoScAdvQ
              hCMovSite hCMovOut hCCopyQ hCDecQ
              (by simpa [hDecQEq, Nat.add_assoc] using hCMovQ)
              (by simpa [hDecQEq, Nat.add_assoc] using hCMovA0)
              (by simpa [hDecQEq, Nat.add_assoc] using hCMovA1)
              hFn0 hPC1 hFp0 hCS0 hLoHp hHpPreB hUnit0 hReprSt
              hQLenLe hFitQ hQPtrB hUnpQ hFitB0 (C.hQCodec q hQBitsLe).1 with
            ⟨st8, hFn8, hPC8', hFp8, hCS8, hB08, hLoHp8, hHp8Le, hUnit8, hReg8_Site, hReg8_Out,
             hReprQ8, hArg8_0, hArg8_1, _, dPreQ⟩
          have hPC8 : st8.pc = decQEnd + 3 := by simpa [hDecQEq, Nat.add_assoc] using hPC8'
          have dPreH : DrvDet C.E st0 st8 (15 + drvDecodeSteps advQS n_adv) (wordsFor w n_adv)
              (wordsFor w n_adv + decHeapBound advQS n_adv) :=
            (dBr.trans dPreQ).weaken (nat_pre_step_le _) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])
          have hArgs8 := reprArgs2 C.hHandleArity (base := drvFP + drvScratch) hArg8_0 hArg8_1
          have hSfCur : (15 + drvDecodeSteps advQS n_adv) + drvCallSteps p handleId (handleCost q) +
              (12 + drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits) + 3 ≤ sf :=
            hStepCur ▸ nat_sf_cur_bound hStepQ hFuel
          apply dPreH.coro trivial
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 3) hSfCur)))
          change VMCoroSafe _ _ _ _ _ _ _ _ _ _ _ _ ∧
            CoupledR _ (simulateQ (restrictAnsAt (spec := W) ansBW)
              ((handle s q) >>= fun p =>
                do let (aOut, sFin) ← (simulateQ (transducer1Impl handle) (kq p.1)).run p.2; finish sFin aOut)) _
          rw [simulateQ_bind]
          have hHpCallB : st8.hp + (handleCost q).heap ≤ maxAddr :=
            nat_hp_call_bound hHp8Le hHeapQ hHpB
          apply drvCall_coro C.E C.hDrvGe C.hDrvLt hStopLt C.hOracle C.hHandleId hCCallH
            hFn8 hPC8 hFp8 hCS8 (by simp [C.hHandleArity]) C.hStackH hLoHp8 hHpCallB C.hCSH hUnit8 hArgs8
            (C.hHandleOk s stVal q hStInv hQBitsLe)
            (nat_fuel_sub1 dPreH.hStB (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 3) hSfCur)))
          intro st9 env9 c9 hRes hP9 ⟨stVal', aVal, aBits, hTupEq, hStInv', hShortAns, hEncA, hAnsEq, hAnsLenLe⟩
          rcases drvUnpackTuple_exec C.E hLoSc le_rfl (by decide) hCLoadSt hCLoadVal
              hP9.hFn hP9.hPC hP9.hFp hP9.hCS hP9.hHpMax (hTupEq ▸ hP9.hRet) with
            ⟨st11, hFn11, hPC11, hFp11, hCS11, hB011, hHp11, hReprSt11, hReprA11, hMem11, dUnp⟩
          have hReprQ11 : ReprFVal w st11.mem lo st11.hp (st11.reg drvRQ) (qVal q) := by
            have hV : st11.reg drvRQ = st8.reg drvRQ := by
              unfold VMState.reg; rw [hFp11, hFp8, hMem11 _ (by decide) (by decide)]
              exact hP9.hPres.1 (drvFP + drvRQ) (Nat.add_lt_add_left (by decide) drvFP)
            rw [hV, hHp11]
            exact hReprQ8.mono_hp hP9.hHpLe (fun a h1 h2 =>
              (hMem11 a (fp_reg_ne_of_lo hLoSc (by decide) h1) (fp_reg_ne_of_lo hLoSc (by decide) h1)).trans (hP9.hPres.2 a h1 h2))
          have hReg11_Site : st11.reg drvRSite = curSite := by
            unfold VMState.reg; rw [hFp11, hMem11 _ (by decide) (by decide),
              hP9.hPres.1 _ (Nat.add_lt_add_left (by decide) drvFP)]
            have hS : st8.mem (drvFP + drvRSite) = st0.reg 0 := by simpa [VMState.reg, hFp8] using hReg8_Site
            exact hS.trans hReg0
          have hReg11_Out : st11.reg drvROutPtr = st0.reg 3 := by
            unfold VMState.reg; rw [hFp11, hMem11 _ (by decide) (by decide),
              hP9.hPres.1 _ (Nat.add_lt_add_left (by decide) drvFP)]
            simpa [VMState.reg, hFp8] using hReg8_Out
          have hUnit11 : UnitAt lo st11 :=
            unitAt_of_agree hP9.hUnit (hMem11 lo (fp_reg_ne_of_lo hLoSc (by decide) le_rfl)
              (fp_reg_ne_of_lo hLoSc (by decide) le_rfl)) (by rw [hHp11])
          rcases hAnsRef hRes.1 hShortAns with
            ⟨hOutPtrB, hQStepK, hQBulkK, hQQK, hQHeapK, aStNext, hResNext, hRefNext⟩
          have hLoScEncQ : drvFP + drvScratch + encScratchRegs advQS + rtMaxRegs ≤ lo :=
            drvSc_le_of_le C.hLoSc le_max5_2
          have hLoScEncA : drvFP + drvScratch + encScratchRegs advAS + rtMaxRegs ≤ lo :=
            drvSc_le_of_le C.hLoSc le_max5_3
          have hHpEncAB : st11.hp + wordsFor w advAMaxBits ≤ maxAddr := by
            rw [hHp11]
            exact nat_hp_encA_bound (nat_le_add_of_sub_le (nat_chain2 dPreH.hHpB hP9.hHpB)) hHeapQ hHpB
          rcases drvAnsPost_exec C.E C.hDisj C.hAdvQS C.hAdvAS hLoScEncQ hLoScEncA C.hFitAdvA C.hFitAdvAW
              hCEncA (by simpa [hEncAEq] using hCCopyA)
              (by simpa [hEncAEq] using hCMov0) (by simpa [hEncAEq] using hCMov4)
              hFn11 (by simpa [Nat.add_assoc] using hPC11) hFp11 hCS11
              (by rw [hHp11]; exact Nat.le_trans hLoHp8 hP9.hHpLe) hHpEncAB hUnit11
              hReprSt11 hReprQ11 hReprA11 (C.hQCodec q hQBitsLe).2 hEncA hAnsEq hQBitsLe hAnsLenLe
              (by rw [hReg11_Out]; exact hOutPtrB) with
            ⟨st15, hFn15, hPC15', hFp15, hCS15, hHp15, hReg15_0', hReg15_4, hB0_15', hUnit15, hReprSt15, dAns⟩
          have hPC15 : st15.pc = encAEnd + 10 := by simpa [hEncAEq] using hPC15'
          have hReg15_0 : st15.reg 0 = curSite := hReg15_0'.trans hReg11_Site
          have hB0_15 : st15.bank0 = writeWords st0.bank0 (st0.reg 3)
              (packBits w (BitCodec.encode (⟨q, hRes.1⟩ : Σ q' : G.Domain, G.Range q'))) := by
            rw [hB0_15', hReg11_Out, hB011, hP9.hB0, hB08]
          have dPostH : DrvDet C.E st9 st15
              (12 + drvEncodeAnsSteps (wordsFor w advAMaxBits) advQS advAS n_adv advAMaxBits)
              (wordsFor w advAMaxBits) (wordsFor w advAMaxBits) :=
            (dUnp.trans dAns).weaken (nat_post_step_le _) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])
          apply dPostH.coro trivial
            (nat_fuel_sub2 dPreH.hStB hP9.hStB (Nat.le_trans (Nat.le_add_right _ 3) hSfCur))
          rw [drvLoopSpec_unfold ansBW handle finish (kq hRes.1) hRes.2]
          have hRemSf : 1 + (2 + (q' * iterBaseSt + progStepMult p * stepB' + finSt)) ≤
              sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) :=
            nat_fuel_sub3 dPreH.hStB hP9.hStB dPostH.hStB
              (nat_split_rem_sf hStepQ (Nat.le_of_eq hStepCur) hFuel)
          have hRemHp : st15.hp + q' * iterBaseHp + heapB' + finHp ≤ maxAddr :=
            nat_split_rem_hp hHeapQ
              (by change st15.hp ≤ st0.hp + (wordsFor w n_adv + decHeapBound advQS n_adv + wordsFor w advAMaxBits + (handleCost q).heap)
                  rw [← nat_iter_hp_eq]
                  exact nat_le_add_of_sub_le (nat_chain3 dPreH.hHpB hP9.hHpB dPostH.hHpB))
              hHpB
          have hDrv4 : drvFP + 4 ≤ maxAddr := fp_reg_le hMaxSc (by decide)
          have hClosePostYield : ∀ {curSite' : Nat} {cur' : AdvCursor AdvSt} {y' : CompYield G Bool}
              {site' qPtr' qLen' outPtr' : Nat} {b0' : Nat → Nat},
              DrvLoopYieldInv w addrBound n_adv ansBG handleCost burst q' stepB' bulkB' qB' heapB'
                (setYieldRegs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0') curSite' cur' y' →
              VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf
                (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) - 1)
                (setYieldRegs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0') curSite' cur' ∧
              CoupledR (W := specAnsAt W ansBW)
                (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst yf
                  (sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) - 1)
                  (setYieldRegs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0') cur')
                (simulateQ (restrictAnsAt (spec := W) ansBW) (drvLoopYieldSpec handle finish hRes.2 y'))
                (DrvLoopPost w st0
                  ((q' + 1) * iterBaseSt + progStepMult p * stepB + finSt)
                  ((q' + 1) * iterBaseBk + bulkB + finBk)
                  (qB + finishCost.q)
                  ((q' + 1) * iterBaseHp + heapB + finHp)) := by
            intro curSite' cur' y' site' qPtr' qLen' outPtr' b0' hInv'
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
            have hRec := ih (stepB := stepB') (bulkB := bulkB') (qB := qB') (heapB := heapB') (yf := yf')
              (sf := sf - (st8.steps - st0.steps) - (st9.steps - st8.steps) - (st15.steps - st9.steps) - 1 - (stN2.steps - stN.steps))
              (st0 := stN2) (s := hRes.2) (stVal := stVal') (y := y')
              (Nat.le_of_add_le_add_right hYf) hFnN rfl hFpN hCSN
              (Nat.le_trans hLoHp (Nat.le_trans dPreH.hHpLe (Nat.le_trans hP9.hHpLe dPostH.hHpLe)))
              hRemHp (unitAt_of_agree hUnit15 (hMem15_N2 lo le_rfl hUnit15.1) le_rfl) hStInv'
              (by rw [hRegN2_St]; exact hReprSt15.mono_hp le_rfl hMem15_N2)
              (by unfold VMState.reg; rw [show stN2.fp = drvFP from hFpN]; simp only [stN2, stN1, VMState.setReg, hFpN, Function.update_self])
              hInvN2 (by rw [hSubN2]; exact Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' hRemSf))
            refine ⟨hRec.1, coupledR_weaken hRec.2 fun r? yOut hPostRec =>
              DrvLoopPost.cons_split (stN2 := stN2)
                (curSt := iterBaseSt + progStepMult p * (handleCost q).steps)
                (curBk := iterBaseBk + (handleCost q).bulk)
                (curHp := iterBaseHp + (handleCost q).heap)
                dPreH.hStLe dPreH.hStB hP9.hStLe hP9.hStB dPostH.hStLe dPostH.hStB
                (by change st15.steps + 1 + 1 + 1 = st15.steps + 3; simp only [Nat.add_assoc])
                (Nat.le_of_eq hStepCur) (nat_split_sum_mul hStepQ)
                dPreH.hBkLe dPreH.hBkB hP9.hBkLe hP9.hBkB dPostH.hBkLe dPostH.hBkB rfl
                (Nat.le_of_eq (nat_iter_bk_eq _ _ _)) (nat_split_sum_lin hBulkQ)
                dPreH.hQ hP9.hQLe hP9.hQB dPostH.hQ rfl
                (by rw [← Nat.add_assoc, Nat.add_sub_cancel' hQQQ])
                dPreH.hHpLe dPreH.hHpB hP9.hHpLe hP9.hHpB dPostH.hHpLe dPostH.hHpB rfl
                (Nat.le_of_eq (nat_iter_hp_eq _ _ _ _)) (nat_split_sum_lin hHeapQ)
                hPostRec⟩
          -- Finally execute `drvYield_coro` at `encAEnd + 10`!
          apply drvYield_coro C.E C.hLawG hRefNext hBSafe hCYield hFn15 hPC15 hFp15 hCS15
            hDrv4 hReg15_0 (by change res st15.bank0 (st15.reg 4) = some aStNext; rw [hB0_15, hReg15_4]; exact hResNext)
            (Nat.le_trans (Nat.le_add_right 1 _) hRemSf)
          · intro q1 hQ1Eq qNext kqNext site' qPtr' qLen' outPtr' b0' res' hMemSplit
              hSN hQL hFQ hQPB hUnp' hAns' hFB0'
            have hQ1Sub : q' - 1 = q1 := by rw [hQ1Eq, Nat.add_sub_cancel]
            have ⟨_, hSq', hSk'⟩ := queryCostWithin_splitBurst hQStepK (.query qNext kqNext) hMemSplit
            have ⟨_, hBq', hBk'⟩ := queryCostWithin_splitBurst hQBulkK (.query qNext kqNext) hMemSplit
            have ⟨_, hQq', hQk'⟩ := queryCostWithin_splitBurst hQQK (.query qNext kqNext) hMemSplit
            have ⟨_, hHq', hHk'⟩ := queryCostWithin_splitBurst hQHeapK (.query qNext kqNext) hMemSplit
            have hRegs := setYieldRegs_regs (yieldState st15) site' qPtr' qLen' outPtr' 0 b0'
            exact hClosePostYield (curSite' := site') (cur' := .awaitingAns res') (y' := .query qNext kqNext)
              ⟨q1, res', hQ1Eq, rfl, hSN, hRegs.1, hRegs.2.2.1.symm ▸ hQL, hRegs.2.2.1.symm ▸ hFQ,
               by rw [hRegs.2.1, hRegs.2.2.1]; exact hQPB,
               by rw [hRegs.2.1, hRegs.2.2.1]; exact hUnp',
               hSq', hBq', hQq', hHq',
               fun a hSa => by
                 rw [hRegs.2.2.2.1]
                 have hA := hAns' a hSa
                 exact ⟨hA.1, hQ1Sub ▸ hSk' a hSa, hQ1Sub ▸ hBk' a hSa, hQ1Sub ▸ hQk' a hSa,
                   hQ1Sub ▸ hHk' a hSa, hA.2⟩,
               hFB0'⟩
          · intro aOut' aPtr' aLen' b0' hL1 hFA hPB hUnp' hFB0'
            have hRegs := setYieldRegs_regs (yieldState st15) 0 aPtr' aLen' 0 0 b0'
            exact hClosePostYield (curSite' := 0) (cur' := .halted) (y' := .halt aOut')
              ⟨rfl, rfl, hRegs.1, hRegs.2.2.1.symm ▸ hL1, hRegs.2.2.1.symm ▸ hFA,
               by rw [hRegs.2.1, hRegs.2.2.1]; exact hPB,
               by rw [hRegs.2.1, hRegs.2.2.1]; exact hUnp', hFB0'⟩

/-- Shared entry point into `drvLoopAndFinishStmt`: executes `.yieldAdv` at `yieldPC` (where
    `yieldPC + 1 = loopPC`) followed by `.const drvRZero 0` and the full `drvLoopAndFinishStmt`
    loop + finish tail, coupling against `simulateQ (transducer1Impl handle) oa` + `finish`
    with split-aware `QueryCostWithin` resource accounting. -/
theorem drvLoop_sound {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {Out St AdvSt : Type} [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords : Nat}
    {drvFn yieldPC advAMaxBits outMaxBits handleId finishId handleFuel finishFuel callDepth : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {p : FProg} {oracleSem : OracleHandler W}
    {advQS advAS outS : WireSchema} {stInv : St → FVal → Prop} {qVal : G.Domain → FVal}
    {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {handleCost : G.Domain → FCost} {finishCost : FCost}
    {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))}
    (C : DrvLoopCtx G W w vmBase addrBound n_adv lo maxAddr maxCallDepth maxAnsWords
      drvFn (yieldPC + 1) advAMaxBits outMaxBits handleId finishId handleFuel finishFuel callDepth
      layout prog ansBG ansBW p oracleSem advQS advAS outS stInv qVal handle finish handleCost finishCost)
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
    (hHpB : st0.hp + qMax * drvLoopIterBaseHeap w n_adv advAMaxBits advQS + heapB +
      drvLoopFinHeap w outMaxBits finishCost ≤ maxAddr)
    (hUnit0 : UnitAt lo st0) (hStInv : stInv s stVal)
    (hReprSt : ReprFVal w st0.mem lo st0.hp (st0.reg drvRSt) stVal)
    (hSite0 : st0.reg 0 = curSite)
    (hCur0 : match cur with
      | .ready a0 => a0 = aSt
      | .awaitingAns res => res st0.bank0 (st0.reg 4) = some aSt
      | .halted => False)
    (hFuel : 2 + qMax * drvLoopIterBaseSteps w n_adv advAMaxBits p handleId advQS advAS +
      progStepMult p * stepB + drvLoopFinSteps w outMaxBits p finishId outS finishCost ≤ sf) :
    VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst (yf + 1) sf st0 curSite cur ∧
    CoupledR (W := specAnsAt W ansBW)
      (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) sf st0 cur)
      (simulateQ (restrictAnsAt (spec := W) ansBW)
        (do let (aOut, sFin) ← (simulateQ (transducer1Impl handle) oa).run s; finish sFin aOut))
      (DrvLoopPost w st0
        (2 + qMax * drvLoopIterBaseSteps w n_adv advAMaxBits p handleId advQS advAS +
          progStepMult p * stepB + drvLoopFinSteps w outMaxBits p finishId outS finishCost)
        (qMax * drvLoopIterBaseBulk w n_adv advAMaxBits + bulkB +
          drvLoopFinBulk w outMaxBits finishCost)
        (qB + finishCost.q)
        (qMax * drvLoopIterBaseHeap w n_adv advAMaxBits advQS + heapB +
          drvLoopFinHeap w outMaxBits finishCost)) := by
  have hLoSc0 : drvFP + drvScratch ≤ lo := drvSc_base_le C.hLoSc
  have hLoMax : lo ≤ maxAddr := drv_lo_le_max3 hLoHp hHpB
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc0 hLoMax
  have hFuel2 : 2 ≤ sf :=
    Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hFuel))
  have hCZero0 : fetchInstr prog drvFn (yieldPC + 1) = some (.const drvRZero 0) :=
    (Stmt.CodeAt_seq_left C.hCode).singleton
  rw [drvLoopSpec_unfold ansBW handle finish oa s]
  have hClose : ∀ {curSite' : Nat} {cur' : AdvCursor AdvSt} {y' : CompYield G Bool}
      {site' qPtr' qLen' outPtr' : Nat} {b0' : Nat → Nat},
      DrvLoopYieldInv w addrBound n_adv ansBG handleCost burst qMax stepB bulkB qB heapB
        (setYieldRegs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0') curSite' cur' y' →
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf (sf - 1)
        (setYieldRegs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0') curSite' cur' ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst yf (sf - 1)
          (setYieldRegs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0') cur')
        (simulateQ (restrictAnsAt (spec := W) ansBW) (drvLoopYieldSpec handle finish s y'))
        (DrvLoopPost w st0
          (2 + qMax * drvLoopIterBaseSteps w n_adv advAMaxBits p handleId advQS advAS +
            progStepMult p * stepB + drvLoopFinSteps w outMaxBits p finishId outS finishCost)
          (qMax * drvLoopIterBaseBulk w n_adv advAMaxBits + bulkB +
            drvLoopFinBulk w outMaxBits finishCost)
          (qB + finishCost.q)
          (qMax * drvLoopIterBaseHeap w n_adv advAMaxBits advQS + heapB +
            drvLoopFinHeap w outMaxBits finishCost)) := by
    intro curSite' cur' y' site' qPtr' qLen' outPtr' b0' hInv'
    let stN := setYieldRegs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0'
    have hFnN : stN.curFn = drvFn := hFn0
    have hFpN : stN.fp = drvFP := hFp0
    have hCSN : stN.callStack = [] := hCS0
    have hPCN : stN.pc = yieldPC + 1 := by change st0.pc + 1 = yieldPC + 1; rw [hPC0]
    have dZ := drvStep_const C.E (st := stN) (by rw [hFnN, hPCN]; exact hCZero0)
      (CompileOps.fits_of_lt_pow32 C.E.hw (by decide)) (by rw [hFpN]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCSN]; simp)
    let stN1 := { stN.setReg drvRZero 0 with pc := stN.pc + 1, steps := stN.steps + 1 }
    obtain ⟨yf', rfl⟩ : ∃ yf', yf = yf' + 1 := ⟨yf - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 _) hYf)).symm⟩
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
    have hRec := drvLoop_core C hBSafe qMax (stepB := stepB) (bulkB := bulkB) (qB := qB) (heapB := heapB)
      (yf := yf') (sf := sf - 1 - (stN1.steps - stN.steps))
      (st0 := stN1) (s := s) (stVal := stVal) (y := y')
      (Nat.le_of_add_le_add_right hYf) hFnN (by change stN.pc + 1 = yieldPC + 1 + 1; rw [hPCN]) hFpN hCSN
      hLoHp hHpB (unitAt_of_agree hUnit0 (hMem0_N1 lo le_rfl hUnit0.1) le_rfl) hStInv
      (by rw [hRegN1_St]; exact hReprSt.mono_hp le_rfl hMem0_N1)
      (by change stN1.mem (stN1.fp + drvRZero) = 0; rw [show stN1.fp = drvFP from hFpN]; simp only [stN1, VMState.setReg, hFpN, Function.update_self])
      hInvN1 (by rw [hSubN1, Nat.sub_sub]; exact Nat.le_sub_of_add_le' (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hFuel))
    refine ⟨hRec.1, coupledR_weaken hRec.2 fun r? yOut hPostRec => ?_⟩
    rcases hPostRec with ⟨stH, ptr, len, curH, hEq, hUnp, hS1, hSB, hB1, hBB, hQ1, hQB, hH1, hHB⟩
    have hSt0_N1 : stN1.steps = st0.steps + 2 := by
      simp only [stN1, stN, setYieldRegs, VMState.setReg]
    exact ⟨stH, ptr, len, curH, hEq, hUnp,
      Nat.le_trans (hSt0_N1 ▸ Nat.le_add_right st0.steps 2) hS1,
      by
        have hCh := nat_chain2 (b := stN1.steps) (by rw [hSt0_N1, Nat.add_sub_cancel_left]) hSB
        simpa only [Nat.add_assoc] using hCh,
      hB1, hBB, hQ1, hQB, hH1, hHB⟩
  apply drvYield_coro C.E C.hLawG hRef hBSafe hFetchY hFn0 hPC0 hFp0 hCS0
    (fp_reg_le hMaxSc (by decide)) hSite0 hCur0 (Nat.le_trans (by decide : 1 ≤ 2) hFuel2)
  · intro q1 hQ1Eq qNext kqNext site' qPtr' qLen' outPtr' b0' res' hMemSplit
      hSN hQL hFQ hQPB hUnp' hAns' hFB0'
    have hQ1Sub : qMax - 1 = q1 := by rw [hQ1Eq, Nat.add_sub_cancel]
    have ⟨_, hSq', hSk'⟩ := queryCostWithin_splitBurst hQStep (.query qNext kqNext) hMemSplit
    have ⟨_, hBq', hBk'⟩ := queryCostWithin_splitBurst hQBulk (.query qNext kqNext) hMemSplit
    have ⟨_, hQq', hQk'⟩ := queryCostWithin_splitBurst hQQ (.query qNext kqNext) hMemSplit
    have ⟨_, hHq', hHk'⟩ := queryCostWithin_splitBurst hQHeap (.query qNext kqNext) hMemSplit
    have hRegs := setYieldRegs_regs (yieldState st0) site' qPtr' qLen' outPtr' 0 b0'
    exact hClose (curSite' := site') (cur' := .awaitingAns res') (y' := .query qNext kqNext)
      ⟨q1, res', hQ1Eq, rfl, hSN, hRegs.1, hRegs.2.2.1.symm ▸ hQL, hRegs.2.2.1.symm ▸ hFQ,
       by rw [hRegs.2.1, hRegs.2.2.1]; exact hQPB,
       by rw [hRegs.2.1, hRegs.2.2.1]; exact hUnp',
       hSq', hBq', hQq', hHq',
       fun a hSa => by
         rw [hRegs.2.2.2.1]
         have hA := hAns' a hSa
         exact ⟨hA.1, hQ1Sub ▸ hSk' a hSa, hQ1Sub ▸ hBk' a hSa, hQ1Sub ▸ hQk' a hSa,
           hQ1Sub ▸ hHk' a hSa, hA.2⟩,
       hFB0'⟩
  · intro aOut' aPtr' aLen' b0' hL1 hFA hPB hUnp' hFB0'
    have hRegs := setYieldRegs_regs (yieldState st0) 0 aPtr' aLen' 0 0 b0'
    exact hClose (curSite' := 0) (cur' := .halted) (y' := .halt aOut')
      ⟨rfl, rfl, hRegs.1, hRegs.2.2.1.symm ▸ hL1, hRegs.2.2.1.symm ▸ hFA,
       by rw [hRegs.2.1, hRegs.2.2.1]; exact hPB,
       by rw [hRegs.2.1, hRegs.2.2.1]; exact hUnp', hFB0'⟩

end SharedLoop

section SharedInitHelpers
open scoped Soundness1

/-- Lift `specAnsAt W ansBW` back to `W`, mapping out-of-budget answers to an arbitrary short witness. -/
private noncomputable def unrestrictAnsAt {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBW : W.Domain → Nat}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) :
    QueryImpl (unifSpec + specAnsAt W ansBW) (OracleComp (unifSpec + W)) where
  toFun
  | .inl u => query (spec := unifSpec + W) (.inl u)
  | .inr q => (query (spec := unifSpec + W) (.inr q)) >>= fun a =>
      if h : ShortAnsAt W ansBW q a then pure ⟨a, h⟩
      else pure ⟨Classical.choose (hNE q), Classical.choose_spec (hNE q)⟩

private theorem simulateQ_restrictAnsAt_unrestrict {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBW : W.Domain → Nat}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) :
    ∀ {α : Type} (c : OracleComp (unifSpec + specAnsAt W ansBW) α),
      simulateQ (restrictAnsAt (spec := W) ansBW) (simulateQ (unrestrictAnsAt hNE) c) = c := by
  intro α c
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_bind]
      have hQ : simulateQ (restrictAnsAt (spec := W) ansBW)
          (simulateQ (unrestrictAnsAt hNE) (liftM (OracleSpec.query t))) =
          liftM (OracleSpec.query t) := by
        cases t with
        | inl u =>
            rw [simulateQ_spec_query]
            dsimp only [unrestrictAnsAt]
            rw [simulateQ_HasQuery_query]
            dsimp only [restrictAnsAt]
            rw [HasQuery.instOfMonadLift_query]
        | inr q =>
            rw [simulateQ_spec_query]
            dsimp only [unrestrictAnsAt]
            rw [simulateQ_bind, simulateQ_HasQuery_query]
            dsimp only [restrictAnsAt]
            rw [bind_map_left, HasQuery.instOfMonadLift_query]
            trans (liftM (OracleSpec.query (Sum.inr q)) >>= pure)
            · congr 1; funext ⟨a, ha⟩
              simp only [dite_eq_left ha, simulateQ_pure]
            · exact bind_pure _
      rw [hQ]
      congr 1; funext x; exact ih x

/-- Lift a `CoupledR` witness over `specAnsAt W ansBW` to `CoupledOnAns` over `W`. -/
theorem coupledOnAns_of_coupledR {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBW : W.Domain → Nat} {α β : Type}
    {m₁ : OracleComp (unifSpec + W) α} {m₂ : OracleComp (unifSpec + W) β}
    {R : α → β → Prop}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hC : CoupledR (W := specAnsAt W ansBW)
      (simulateQ (restrictAnsAt (spec := W) ansBW) m₁)
      (simulateQ (restrictAnsAt (spec := W) ansBW) m₂) R) :
    CoupledOnAns (W := W) ansBW m₁ m₂ R := by
  rcases hC with ⟨c, h1, h2, hSup⟩
  refine ⟨simulateQ (unrestrictAnsAt hNE) c, ?_, ?_, ?_⟩
  · show simulateQ (restrictAnsAt (spec := W) ansBW) m₁ =
      simulateQ (restrictAnsAt (spec := W) ansBW) (Prod.fst <$> simulateQ (unrestrictAnsAt hNE) c)
    rw [simulateQ_map, simulateQ_restrictAnsAt_unrestrict hNE, h1]
  · show simulateQ (restrictAnsAt (spec := W) ansBW) m₂ =
      simulateQ (restrictAnsAt (spec := W) ansBW) (Prod.snd <$> simulateQ (unrestrictAnsAt hNE) c)
    rw [simulateQ_map, simulateQ_restrictAnsAt_unrestrict hNE, h2]
  · intro p hp
    unfold supportAnsAt at hp
    rw [simulateQ_restrictAnsAt_unrestrict hNE] at hp
    exact hSup p hp

theorem writeWords_of_lt (mem : Nat → Nat)
    (base : Nat) (ws : List Nat) {a : Nat} (hlt : a < base) :
    writeWords mem base ws a = mem a := by
  unfold writeWords
  simp only [show ¬(base ≤ a ∧ a < base + ws.length) from fun h => Nat.not_le.mpr hlt h.1, ↓reduceIte]

/-- Basic invariants of `stage1InitVMState w fnId drvFP (lo + 1) bs` (reused by 1-stage and Stage 1). -/
theorem stage1InitVMState_props {w fnId lo maxAnsWords : Nat} (hw : 0 < w)
    (hLo : drvFP + 2 < lo) (bs : List Bool) :
    let st0 := stage1InitVMState w fnId drvFP (lo + 1) bs
    st0.curFn = fnId ∧ st0.pc = 0 ∧ st0.fp = drvFP ∧ st0.callStack = [] ∧
    st0.hp = lo + 1 + wordsFor w bs.length ∧
    st0.steps = 0 ∧ st0.bulkWords = 0 ∧ st0.queries = 0 ∧
    vmBudget maxAnsWords st0 = 0 ∧
    st0.reg 1 = lo + 1 ∧ st0.reg 2 = bs.length ∧
    UnitAt lo st0 ∧
    BufFits w st0.mem (lo + 1) (wordsFor w bs.length) ∧
    BufSliceEq w st0.mem (lo + 1) 0 bs := by
  intro st0
  have hLen : (packBits w bs).length = wordsFor w bs.length := WireCodec.packBits_length hw bs
  have hAgree : ∀ a, lo + 1 ≤ a → st0.mem a = writeWords (fun _ => 0) (lo + 1) (packBits w bs) a := by
    intro a ha
    simp only [st0, stage1InitVMState,
      Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hLo (Nat.le_trans (Nat.le_succ lo) ha)) : a ≠ drvFP + 2),
      Function.update_of_ne (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self (drvFP + 1)) (Nat.lt_of_lt_of_le hLo (Nat.le_trans (Nat.le_succ lo) ha))) : a ≠ drvFP + 1)]
  refine ⟨rfl, rfl, rfl, rfl, by simp only [st0, stage1InitVMState, hLen],
    rfl, rfl, rfl, by simp [vmBudget, st0, stage1InitVMState], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [st0, stage1InitVMState, VMState.reg,
      Function.update_of_ne (by decide : drvFP + 1 ≠ drvFP + 2), Function.update_self]
  · simp only [st0, stage1InitVMState, VMState.reg, Function.update_self]
  · refine ⟨by simp only [st0, stage1InitVMState]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self lo) (Nat.le_add_right _ _), ?_⟩
    simp only [st0, stage1InitVMState,
      Function.update_of_ne (Nat.ne_of_gt hLo : lo ≠ drvFP + 2),
      Function.update_of_ne (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self (drvFP + 1)) hLo) : lo ≠ drvFP + 1)]
    exact writeWords_of_lt (fun _ => 0) (lo + 1) (packBits w bs) (Nat.lt_succ_self lo)
  · intro j hj
    rw [hAgree (lo + 1 + j) (Nat.le_add_right _ _)]
    exact WireCodec.bufFits_writeWords_packBits hw (fun _ => 0) (lo + 1) bs j hj
  · intro k hk
    have hEqW : st0.mem (lo + 1 + k / w) =
        writeWords (fun _ => 0) (lo + 1) (packBits w bs) (lo + 1 + k / w) :=
      hAgree _ (Nat.le_add_right _ _)
    have hS := WireCodec.bufSliceEq_writeWords_packBits hw (fun _ => 0) (lo + 1) bs k hk
    simpa only [WireCodec.memBit, Nat.zero_add, hEqW] using hS

/-- Reusable input-decode + arg-setup block: `drvDecodeStmt rt inS 1 2 ;; .mov drvScratch drvRVal`. -/
theorem drvInitPre_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn n_in : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {inS : WireSchema} {bs : List Bool} {v : FVal}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hInS : inS.fitsW w)
    (hLoSc : drvFP + drvScratch + decScratchRegs inS + rtMaxRegs ≤ lo)
    {st0 : VMState} {inBuf : Nat}
    (hCDec : CodeAt prog drvFn 0 (compileStmt 0 (drvDecodeStmt rt inS 1 2)))
    (hCMov : fetchInstr prog drvFn (stmtCodeLen (drvDecodeStmt rt inS 1 2)) = some (.mov drvScratch drvRVal))
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = 0) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hLoBuf : lo ≤ inBuf)
    (hBufHp : inBuf + wordsFor w bs.length ≤ st0.hp)
    (hHpB : st0.hp + decHeapBound inS n_in ≤ maxAddr)
    (hUnit0 : UnitAt lo st0)
    (hR1 : st0.reg 1 = inBuf) (hR2 : st0.reg 2 = bs.length)
    (hBitsLe : bs.length ≤ n_in) (hFitLen : Fits w bs.length)
    (hBF : BufFits w st0.mem inBuf (wordsFor w bs.length))
    (hSlice : BufSliceEq w st0.mem inBuf 0 bs)
    (hDec : WireCodec.decodeW w inS bs = some (v, [])) :
    ∃ st2 : VMState,
      st2.curFn = drvFn ∧
      st2.pc = stmtCodeLen (drvDecodeStmt rt inS 1 2) + 1 ∧
      st2.fp = drvFP ∧ st2.callStack = [] ∧ st2.bank0 = st0.bank0 ∧
      lo ≤ st2.hp ∧ st2.hp ≤ st0.hp + decHeapBound inS n_in ∧
      UnitAt lo st2 ∧
      ReprFVal w st2.mem lo st2.hp (st2.mem (drvFP + drvScratch)) v ∧
      (∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st2.mem a = st0.mem a) ∧
      DrvDet E st0 st2 (1 + drvDecodeSteps inS n_in) 0 (decHeapBound inS n_in) := by
  have hLoHp : lo ≤ st0.hp := Nat.le_trans hLoBuf (Nat.le_trans (Nat.le_add_right _ _) hBufHp)
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans (drvSc_base_le hLoSc) (drv_lo_le_max hLoHp hHpB)
  rcases drvDecode_exec (maxBits := n_in) E hCDec hFn0 hPC0 hFp0 hCS0 hInS
      (by decide) (by decide) (by decide) (by decide) hLoSc hLoHp hHpB hLoBuf
      hBufHp hR1 hR2 hBitsLe hFitLen hBF hSlice hDec with
    ⟨st1, hFn1, hPC1, hB01, hHp1Le, hRepr1, hMem1, _, dDec⟩
  have hFp1 : st1.fp = drvFP := dDec.hFp.trans hFp0
  have hCS1 : st1.callStack = [] := dDec.hCS.trans hCS0
  have hPC1' : st1.pc = stmtCodeLen (drvDecodeStmt rt inS 1 2) := by simpa using hPC1
  have dMov := drvStep_mov E (st := st1) (by rw [hFn1, hPC1']; exact hCMov)
    (by rw [hFp1]; exact hMaxSc) (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide)) (by rw [hCS1]; simp)
  let st2 := { st1.setReg drvScratch (st1.reg drvRVal) with pc := st1.pc + 1, steps := st1.steps + 1 }
  have hFp2 : st2.fp = drvFP := hFp1
  have hMem21 : ∀ a, a < drvFP ∨ lo ≤ a → st2.mem a = st1.mem a := fun a ha => by
    simp only [st2, VMState.setReg, hFp1,
      Function.update_of_ne (fp_sc_ne_of_lt_or_lo hLoSc (by decide) ha)]
  have hMem20 : ∀ a, a < drvFP ∨ (lo ≤ a ∧ a < st0.hp) → st2.mem a = st0.mem a := fun a ha => by
    rw [hMem21 a (ha.elim Or.inl (fun h => Or.inr h.1)), hMem1 a ha]
  have dAll : DrvDet E st0 st2 (1 + drvDecodeSteps inS n_in) 0 (decHeapBound inS n_in) :=
    (dDec.trans dMov).weaken (Nat.le_of_eq (Nat.add_comm _ 1)) le_rfl (by rw [Nat.add_zero])
  refine ⟨st2, hFn1, by change st1.pc + 1 = _; rw [hPC1'], hFp2, hCS1, hB01,
    Nat.le_trans hLoHp dAll.hHpLe, nat_le_add_of_sub_le dAll.hHpB,
    unitAt_of_agree hUnit0 (hMem20 lo (Or.inr ⟨le_rfl, hUnit0.1⟩)) dAll.hHpLe, ?_, hMem20, dAll⟩
  have hVal : st2.mem (drvFP + drvScratch) = st1.reg drvRVal := by
    simp only [st2, VMState.setReg, hFp1, Function.update_self]
  rw [hVal]; exact hRepr1.mono_hp le_rfl (fun a h1 _ => hMem21 a (Or.inr h1))

/-- Reusable post-init setup block: `.mov drvRSt drvScratch ;; .const 0 0 ;; .const 4 0`. -/
theorem drvPostInit_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w vmBase lo maxAddr maxCallDepth maxAnsWords drvFn basePC : Nat}
    {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat}
    {p : FProg} {rt : WireRTIds} {stVal : FVal}
    (E : DrvEnv W w vmBase lo maxAddr maxCallDepth maxAnsWords layout prog ansBW p rt)
    (hLoSc : drvFP + drvScratch ≤ lo)
    {st0 : VMState}
    (hCMov : fetchInstr prog drvFn basePC = some (.mov drvRSt drvScratch))
    (hC0 : fetchInstr prog drvFn (basePC + 1) = some (.const 0 0))
    (hC4 : fetchInstr prog drvFn (basePC + 2) = some (.const 4 0))
    (hFn0 : st0.curFn = drvFn) (hPC0 : st0.pc = basePC) (hFp0 : st0.fp = drvFP)
    (hCS0 : st0.callStack = []) (hLoHp : lo ≤ st0.hp) (hHpMax : st0.hp ≤ maxAddr)
    (hUnit0 : UnitAt lo st0)
    (hRet : ReprFVal w st0.mem lo st0.hp (st0.reg drvScratch) stVal) :
    ∃ st3 : VMState,
      st3.curFn = drvFn ∧ st3.pc = basePC + 3 ∧ st3.fp = drvFP ∧ st3.callStack = [] ∧
      st3.bank0 = st0.bank0 ∧ st3.hp = st0.hp ∧
      st3.reg 0 = 0 ∧ st3.reg 4 = 0 ∧
      UnitAt lo st3 ∧
      ReprFVal w st3.mem lo st3.hp (st3.reg drvRSt) stVal ∧
      DrvDet E st0 st3 3 0 0 := by
  have hMaxSc : drvFP + drvScratch ≤ maxAddr := Nat.le_trans hLoSc (Nat.le_trans hLoHp hHpMax)
  have d1 := drvStep_mov E (st := st0) (by rw [hFn0, hPC0]; exact hCMov)
    (by rw [hFp0]; exact fp_reg_le hMaxSc (by decide)) (by rw [hFp0]; exact hMaxSc) (by rw [hCS0]; simp)
  let st1 := { st0.setReg drvRSt (st0.reg drvScratch) with pc := st0.pc + 1, steps := st0.steps + 1 }
  have hFp1 : st1.fp = drvFP := hFp0
  have hPC1 : st1.pc = basePC + 1 := by change st0.pc + 1 = basePC + 1; rw [hPC0]
  have d2 := drvStep_const E (st := st1) (by rw [show st1.curFn = drvFn from hFn0, hPC1]; exact hC0)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp1]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st1.callStack = [] from hCS0]; simp)
  let st2 := { st1.setReg 0 0 with pc := st1.pc + 1, steps := st1.steps + 1 }
  have hFp2 : st2.fp = drvFP := hFp0
  have hPC2 : st2.pc = basePC + 2 := by change st1.pc + 1 = basePC + 2; rw [hPC1]
  have d3 := drvStep_const E (st := st2) (by rw [show st2.curFn = drvFn from hFn0, hPC2]; exact hC4)
    (CompileOps.fits_of_lt_pow32 E.hw (by decide)) (by rw [hFp2]; exact fp_reg_le hMaxSc (by decide)) (by rw [show st2.callStack = [] from hCS0]; simp)
  let st3 := { st2.setReg 4 0 with pc := st2.pc + 1, steps := st2.steps + 1 }
  have hFp3 : st3.fp = drvFP := hFp0
  have hMemHeap : ∀ a, lo ≤ a → a < st0.hp → st3.mem a = st0.mem a := fun a h1 _ => by
    simp only [st3, st2, st1, VMState.setReg, hFp0,
      Function.update_of_ne (fp_reg_ne_of_lo (r := 4) hLoSc (by decide) h1),
      Function.update_of_ne (fp_reg_ne_of_lo (r := 0) hLoSc (by decide) h1),
      Function.update_of_ne (fp_reg_ne_of_lo (r := drvRSt) hLoSc (by decide) h1)]
  refine ⟨st3, hFn0, by change st2.pc + 1 = basePC + 3; rw [hPC2], hFp3, hCS0, rfl, rfl, ?_, ?_,
    unitAt_of_agree hUnit0 (hMemHeap lo le_rfl hUnit0.1) le_rfl, ?_, (d1.trans d2).trans d3⟩
  · change st3.mem (st3.fp + 0) = 0; rw [hFp3]
    simp only [st3, st2, VMState.setReg, hFp1,
      Function.update_of_ne (by decide : drvFP + 0 ≠ drvFP + 4), Function.update_self]
  · change st3.mem (st3.fp + 4) = 0; rw [hFp3]
    simp only [st3, VMState.setReg, hFp2, Function.update_self]
  · have hSt : st3.reg drvRSt = st0.reg drvScratch := by
      change st3.mem (st3.fp + drvRSt) = _; rw [hFp3]
      simp only [st3, st2, st1, VMState.setReg, hFp0,
        Function.update_of_ne (by decide : drvFP + drvRSt ≠ drvFP + 4),
        Function.update_of_ne (by decide : drvFP + drvRSt ≠ drvFP + 0), Function.update_self]
    rw [hSt]; exact hRet.mono_hp le_rfl hMemHeap

end SharedInitHelpers

end

end Computational.Proofs.WordRAMVM.FunVM.DriverBase
