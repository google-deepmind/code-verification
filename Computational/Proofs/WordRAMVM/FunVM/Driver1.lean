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
# FunVM Generic 1-Stage Coroutine Driver (`FunVM.Driver1`)

Connects any compiled `FunVM` program (`Compile.compileFProg` + `Compile.compileFProg_sound`)
and `WireCodecRT` wire schemas to `CoreLink.core_linked1_targetRAMWithin` with split-aware
`QueryCostWithin` resource accounting (`FunDriver1Spec`, `funVM_linked1_targetRAMWithin`).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Driver1

open MainSecurity (Fits wordsFor BitCodec LawfulBitCodec ShortAnsAt specAnsAt restrictAnsAt
  GameAdvRAMWithinAt TargetRAMWithin ramLinkFactor)
open Computational.Proofs.WordRAMVM.ISA (VMProg fetchInstr)
open Computational.Proofs.WordRAMVM.Stmt (Stmt compileStmt compileFunc stmtCodeLen CodeAt)
open Computational.Proofs.WordRAMVM.InterpreterBulk (VMLayout totalInstrs progFitsW)
open Computational.Proofs.WordRAMVM.Soundness1 (stage1InitVMState simulateQ_restrictAnsAt_vmRunWithAdv)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (CoupledOnAns transducer1Impl runTransducer1
  QueryCostWithin Bank0YieldOp VMCoroResult vmRunWithAdv ValUnpacked Bank0CoroRefines)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FCost FProg WireSchema OracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.Repr (ReprFVal)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (WireRTIds rtMaxRegs
  compileEncSchema compileDecSchema encScratchRegs decScratchRegs decHeapBound
  stmtCodeLen_compileEncSchema_le stmtCodeLen_compileDecSchema_le)
open Computational.Proofs.WordRAMVM.FunVM.Compile (wireRTIdsAt compileFProg
  funProgLoaded_compileFProg funProgLoaded_append compileFProg_size wireRTIdsAt_fitsW
  progMaxLocals progMaxOwnRegs progSumLocals progStepMult
  totalInstrs_compileFProg_le progFitsW_compileFProg OracleHandlerSoundOnAns)
open Computational.Proofs.WordRAMVM.FunVM.CoreLink (bootLen dispatchOverhead vmBudget
  Bank0BurstSafe VMCoroSafe CoreLinked1 core_linked1_targetRAMWithin)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (drvFP drvRSt drvRBuf drvRPos drvRQ drvROk drvRVal
  drvScratch mkFunVMLayout mkFunVMLayout_wf mkFunVMLayout_stackCap
  drvDecodeStmt drvLoopAndFinishStmt
  stmtCodeLen_drvCopyFromBank0 stmtCodeLen_drvCopyToBank0 stmtCodeLen_drvDecode
  stmtCodeLen_drvEncode stmtCodeLen_drvEncodeAns
  totalInstrs_append totalInstrs_singleton compileFunc_size
  DrvStmtFitsW drvStmtFitsW_compileFunc fits_lt32
  stmtFitsW_drvDecode stmtFitsW_drvLoopAndFinish progFitsW_append progFitsW_singleton
  drvSc_lt_of_le drvSc_base_le nat_le_add_of_sub_le nat_chain2 nat_chain4
  nat_fuel_sub1 nat_fuel_sub2 nat_fuel_sub3
  CoupledR coupledR_weaken DrvEnv drvDecodeSteps drvCallSteps FunCallOk
  drvCall_coro fetchInstr_pc_lt
  drvLoopIterBaseSteps drvLoopIterBaseBulk drvLoopIterBaseHeap
  drvLoopFinSteps drvLoopFinBulk drvLoopFinHeap
  DrvLoopCtx codeAt_cast stmtCodeLen_mov stmtCodeLen_const stmtCodeLen_call stmtCodeLen_yieldAdv
  drvLoop_sound coupledOnAns_of_coupledR stage1InitVMState_props drvInitPre_exec drvPostInit_exec)

local infixr:65 " ;; " => Stmt.seq

public section

open scoped Soundness1

/-- 1-stage driver entry function body (`init` → initial yield → `drvLoopAndFinishStmt`). -/
@[expose] def drv1EntryStmt (rt : WireRTIds) (w : Nat)
    (inS advQS advAS outS : WireSchema) (advAMaxBits outMaxBits initId handleId finishId : Nat) : Stmt :=
  drvDecodeStmt rt inS 1 2 ;;
  .mov drvScratch drvRVal ;;
  .call initId drvScratch ;;
  .mov drvRSt drvScratch ;;
  .const 0 0 ;;
  .const 4 0 ;;
  .yieldAdv ;;
  drvLoopAndFinishStmt rt w advQS advAS outS advAMaxBits outMaxBits handleId finishId

/-- 1-stage linked `VMProg`: `compileFProg w lo p` plus entry function at index `Array.size p + 9`. -/
@[expose] def drv1Prog (w lo : Nat) (p : FProg)
    (inS advQS advAS outS : WireSchema) (advAMaxBits outMaxBits initId handleId finishId : Nat) : VMProg :=
  compileFProg w lo p ++
    #[compileFunc (drv1EntryStmt (wireRTIdsAt (Array.size p)) w inS advQS advAS outS
        advAMaxBits outMaxBits initId handleId finishId)]

/-- Scratch register budget needed above `drvScratch` for 1-stage codecs + runtime. -/
@[expose] def drv1CodecRegs (inS advQS advAS outS : WireSchema) : Nat :=
  max (max (decScratchRegs inS) (decScratchRegs advQS))
      (max (max (decScratchRegs .bool) (encScratchRegs advQS))
           (max (encScratchRegs advAS) (encScratchRegs outS))) + rtMaxRegs

/-- Minimum `lo` (`hp₀ = lo + 1`) needed by the 1-stage driver frame + `FunVM` call stack. -/
@[expose] def drv1MinLo (p : FProg) (maxCallDepth : Nat) (inS advQS advAS outS : WireSchema) : Nat :=
  drvFP + drvScratch +
    max (progMaxOwnRegs p + maxCallDepth * (progMaxLocals p + 8)) (drv1CodecRegs inS advQS advAS outS)

/-- Upper bound on `totalInstrs` of `drv1Prog`. -/
@[expose] def drv1TotalInstrsBound (p : FProg) (inS advQS advAS outS : WireSchema) : Nat :=
  50 * FProg.size p + progSumLocals p + Array.size p + 440 +
    50 * inS.size + 75 * advQS.size + 25 * advAS.size + 25 * outS.size

theorem drv1EntryStmt_codeLen_le (rt : WireRTIds) (w : Nat)
    (inS advQS advAS outS : WireSchema) (advAMaxBits outMaxBits initId handleId finishId : Nat) :
    stmtCodeLen (drv1EntryStmt rt w inS advQS advAS outS advAMaxBits outMaxBits initId handleId finishId) ≤
      115 + 50 * inS.size + 75 * advQS.size + 25 * advAS.size + 25 * outS.size := by
  have h1 := stmtCodeLen_compileDecSchema_le rt inS 1 drvRPos 2 drvROk drvRVal drvScratch
  have h2 := stmtCodeLen_compileDecSchema_le rt advQS drvRBuf drvRPos 2 drvROk drvRVal drvScratch
  have h3 := stmtCodeLen_compileDecSchema_le rt .bool drvRBuf drvRPos 2 drvROk drvRVal drvScratch
  have h4 := stmtCodeLen_compileEncSchema_le rt advQS drvRQ drvRBuf drvRPos drvScratch
  have h5 := stmtCodeLen_compileEncSchema_le rt advAS drvRVal drvRBuf drvRPos drvScratch
  have h6 := stmtCodeLen_compileEncSchema_le rt outS drvRVal drvRBuf drvRPos drvScratch
  simp only [drv1EntryStmt, drvLoopAndFinishStmt, stmtCodeLen,
    stmtCodeLen_drvDecode, stmtCodeLen_drvEncode, stmtCodeLen_drvEncodeAns,
    stmtCodeLen_drvCopyFromBank0, stmtCodeLen_drvCopyToBank0]
  simp only [WireSchema.size] at h3
  generalize stmtCodeLen (compileDecSchema rt inS 1 drvRPos 2 drvROk drvRVal drvScratch) = a1 at h1 ⊢
  generalize stmtCodeLen (compileDecSchema rt advQS drvRBuf drvRPos 2 drvROk drvRVal drvScratch) = a2 at h2 ⊢
  generalize stmtCodeLen (compileDecSchema rt .bool drvRBuf drvRPos 2 drvROk drvRVal drvScratch) = a3 at h3 ⊢
  generalize stmtCodeLen (compileEncSchema rt advQS drvRQ drvRBuf drvRPos drvScratch) = a4 at h4 ⊢
  generalize stmtCodeLen (compileEncSchema rt advAS drvRVal drvRBuf drvRPos drvScratch) = a5 at h5 ⊢
  generalize stmtCodeLen (compileEncSchema rt outS drvRVal drvRBuf drvRPos drvScratch) = a6 at h6 ⊢
  omega

theorem drv1Prog_totalInstrs_le (w lo : Nat) (p : FProg)
    (inS advQS advAS outS : WireSchema) (advAMaxBits outMaxBits initId handleId finishId : Nat) :
    totalInstrs (drv1Prog w lo p inS advQS advAS outS advAMaxBits outMaxBits initId handleId finishId) ≤
      drv1TotalInstrsBound p inS advQS advAS outS := by
  unfold drv1Prog drv1TotalInstrsBound
  rw [totalInstrs_append, totalInstrs_singleton, compileFunc_size]
  have hP := totalInstrs_compileFProg_le w lo p
  have hE := drv1EntryStmt_codeLen_le (wireRTIdsAt (Array.size p)) w inS advQS advAS outS
    advAMaxBits outMaxBits initId handleId finishId
  omega

private theorem drv1CodecRegs_le_inner {a1 a2 b1 b2 b3 b4 : Nat} :
    a1 ≤ max (max a1 a2) (max (max b1 b2) (max b3 b4)) ∧
    a2 ≤ max (max a1 a2) (max (max b1 b2) (max b3 b4)) ∧
    b1 ≤ max (max a1 a2) (max (max b1 b2) (max b3 b4)) ∧
    b2 ≤ max (max a1 a2) (max (max b1 b2) (max b3 b4)) ∧
    b3 ≤ max (max a1 a2) (max (max b1 b2) (max b3 b4)) ∧
    b4 ≤ max (max a1 a2) (max (max b1 b2) (max b3 b4)) :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
   Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)⟩

private theorem drv1CodecRegs_loop_le {a1 a2 b1 b2 b3 b4 : Nat} :
    max a2 (max b2 (max b3 (max b1 b4))) ≤
      max (max a1 a2) (max (max b1 b2) (max b3 b4)) := by
  have h := drv1CodecRegs_le_inner (a1 := a1) (a2 := a2) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4)
  exact Nat.max_le.mpr ⟨h.2.1, Nat.max_le.mpr ⟨h.2.2.2.1, Nat.max_le.mpr ⟨h.2.2.2.2.1, Nat.max_le.mpr ⟨h.2.2.1, h.2.2.2.2.2⟩⟩⟩⟩

private theorem drv1MinLo_ge_codec {p : FProg} {d : Nat} {inS advQS advAS outS : WireSchema}
    {k : Nat} (hk : k ≤ drv1CodecRegs inS advQS advAS outS) :
    drvFP + drvScratch + k ≤ drv1MinLo p d inS advQS advAS outS :=
  Nat.add_le_add_left (Nat.le_trans hk (Nat.le_max_right _ _)) _

private theorem drv1MinLo_ge_reg {p : FProg} {d : Nat} {inS advQS advAS outS : WireSchema}
    {k : Nat} (hk : k + rtMaxRegs ≤ drv1CodecRegs inS advQS advAS outS) :
    drvFP + drvScratch + k + rtMaxRegs ≤ drv1MinLo p d inS advQS advAS outS := by
  rw [Nat.add_assoc]; exact drv1MinLo_ge_codec hk

private theorem drv1MinLo_ge_stack (p : FProg) (d : Nat) (inS advQS advAS outS : WireSchema) :
    drvFP + drvScratch + progMaxOwnRegs p + d * (progMaxLocals p + 8) ≤
      drv1MinLo p d inS advQS advAS outS := by
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_max_left _ _) _

theorem drv1Prog_fitsW {w lo advAMaxBits outMaxBits initId handleId finishId : Nat}
    {p : FProg} {inS advQS advAS outS : WireSchema}
    (hw : 64 ≤ w) (hW : Fits w w) (hLo : Fits w lo) (hWF : p.wf w)
    (hSize : Fits w (Array.size p + 9))
    (hRegs : progMaxOwnRegs p + progMaxLocals p < 2 ^ 32)
    (hCodeFit : ∀ i (hi : i < Array.size p), Fits w (p[i].nLocals + 50 * p[i].body.size + 1))
    (hIS : inS.fitsW w) (hQS : advQS.fitsW w) (hAS : advAS.fitsW w) (hOS : outS.fitsW w)
    (hIds : initId < Array.size p ∧ handleId < Array.size p ∧ finishId < Array.size p)
    (hFitAW : Fits w (wordsFor w advAMaxBits)) (hFitOW : Fits w (wordsFor w outMaxBits))
    (hSc : drvScratch + drv1CodecRegs inS advQS advAS outS < 2 ^ 32)
    (hDrvLen : Fits w (116 + 50 * inS.size + 75 * advQS.size + 25 * advAS.size + 25 * outS.size)) :
    progFitsW w (drv1Prog w lo p inS advQS advAS outS advAMaxBits outMaxBits initId handleId finishId) := by
  apply progFitsW_append (progFitsW_compileFProg hw hW hLo hWF hSize hRegs hCodeFit)
  apply progFitsW_singleton
  have hRT := wireRTIdsAt_fitsW hSize
  have f : ∀ x, x < 2 ^ 32 → Fits w x := fun _ hx => fits_lt32 hw hx
  have hBody : DrvStmtFitsW w (drv1EntryStmt (wireRTIdsAt (Array.size p)) w inS advQS advAS outS
      advAMaxBits outMaxBits initId handleId finishId) := by
    have hM := drv1CodecRegs_le_inner (a1 := decScratchRegs inS) (a2 := decScratchRegs advQS)
      (b1 := decScratchRegs .bool) (b2 := encScratchRegs advQS)
      (b3 := encScratchRegs advAS) (b4 := encScratchRegs outS)
    have hSc' : drvScratch + (max (max (decScratchRegs inS) (decScratchRegs advQS))
        (max (max (decScratchRegs .bool) (encScratchRegs advQS))
          (max (encScratchRegs advAS) (encScratchRegs outS))) + rtMaxRegs) < 2 ^ 32 := hSc
    refine ⟨stmtFitsW_drvDecode hw hRT hIS (by decide) (by decide) (drvSc_lt_of_le hSc' hM.1),
      ⟨f _ (by decide), f _ (by decide)⟩,
      ⟨CompileOps.fits_of_le (Nat.le_trans (Nat.le_of_lt hIds.1) (Nat.le_add_right _ 9)) hSize, f _ (by decide)⟩,
      ⟨f _ (by decide), f _ (by decide)⟩,
      ⟨f _ (by decide), f _ (by decide)⟩,
      ⟨f _ (by decide), f _ (by decide)⟩,
      trivial,
      stmtFitsW_drvLoopAndFinish hw hW hRT hQS hAS hOS
        (CompileOps.fits_of_le (Nat.le_trans (Nat.le_of_lt hIds.2.1) (Nat.le_add_right _ 9)) hSize)
        (CompileOps.fits_of_le (Nat.le_trans (Nat.le_of_lt hIds.2.2) (Nat.le_add_right _ 9)) hSize)
        hFitAW hFitOW
        (drvSc_lt_of_le hSc' hM.2.1) (drvSc_lt_of_le hSc' hM.2.2.2.1)
        (drvSc_lt_of_le hSc' hM.2.2.2.2.1) (drvSc_lt_of_le hSc' hM.2.2.2.2.2)⟩
  have hCL := drv1EntryStmt_codeLen_le (wireRTIdsAt (Array.size p)) w inS advQS advAS outS
    advAMaxBits outMaxBits initId handleId finishId
  exact drvStmtFitsW_compileFunc hBody (CompileOps.fits_of_le (by clear * - hCL; omega) hDrvLen)

theorem drv1Prog_size (w lo : Nat) (p : FProg)
    (inS advQS advAS outS : WireSchema) (advAMaxBits outMaxBits initId handleId finishId : Nat) :
    (drv1Prog w lo p inS advQS advAS outS advAMaxBits outMaxBits initId handleId finishId).size =
      Array.size p + 10 := by
  simp [drv1Prog, compileFProg_size]

theorem drv1Prog_entry (w lo : Nat) (p : FProg)
    (inS advQS advAS outS : WireSchema) (advAMaxBits outMaxBits initId handleId finishId : Nat) :
    (drv1Prog w lo p inS advQS advAS outS advAMaxBits outMaxBits initId handleId finishId)[Array.size p + 9]? =
      some (compileFunc (drv1EntryStmt (wireRTIdsAt (Array.size p)) w inS advQS advAS outS
        advAMaxBits outMaxBits initId handleId finishId)) := by
  unfold drv1Prog
  rw [Array.getElem?_append_right (by rw [compileFProg_size])]
  simp [compileFProg_size]

theorem bootLen_drv1Prog_le (w lo : Nat) (p : FProg)
    (inS advQS advAS outS : WireSchema) (advAMaxBits outMaxBits initId handleId finishId : Nat) :
    bootLen (drv1Prog w lo p inS advQS advAS outS advAMaxBits outMaxBits initId handleId finishId) ≤
      46 + 3 * (Array.size p + 10) + 12 * drv1TotalInstrsBound p inS advQS advAS outS := by
  unfold bootLen
  rw [drv1Prog_size]
  have hT := drv1Prog_totalInstrs_le w lo p inS advQS advAS outS advAMaxBits outMaxBits initId handleId finishId
  omega

set_option genInjectivity false in
set_option genSizeOf false in
/-- Complete split-aware 1-stage `FunVM` transducer specification feeding directly into
    `funVM_linked1_targetRAMWithin`. `handleCost : G.Domain → FCost` bounds per-query handler costs,
    and `(stepB, bulkB, qB, heapB)` bound the aggregate handler costs across all adversary queries
    via `QueryCostWithin` (eliminating uniform `Q_A * max_q handleCost` cross-terms). -/
structure FunDriver1Spec {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    {In Out St : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w n_adv n_in Q_A stepB bulkB qB heapB : Nat)
    (ansBG : G.Domain → Nat) (ansBW : W.Domain → Nat)
    (init : In → OracleComp (unifSpec + W) St)
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (finish : St → Bool → OracleComp (unifSpec + W) Out) : Type where
  p : FProg
  oracleSem : OracleHandler W
  inS : WireSchema
  advQS : WireSchema
  advAS : WireSchema
  outS : WireSchema
  advAMaxBits : Nat
  outMaxBits : Nat
  maxAnsWords : Nat
  initId : Nat
  handleId : Nat
  finishId : Nat
  initFuel : Nat
  handleFuel : Nat
  finishFuel : Nat
  callDepth : Nat
  initCost : FCost
  handleCost : G.Domain → FCost
  finishCost : FCost
  stInv : St → FVal → Prop
  inVal : In → FVal
  qVal : G.Domain → FVal
  hProgWF : p.wf w
  hSize : Fits w (Array.size p + 9)
  hRegs : progMaxOwnRegs p + progMaxLocals p < 2 ^ 32
  hCodeFit : ∀ i (hi : i < Array.size p), Fits w (p[i].nLocals + 50 * p[i].body.size + 1)
  hOracle : OracleHandlerSoundOnAns ansBW w maxAnsWords (progStepMult p) oracleSem
  hInitId : initId < Array.size p
  hInitArity : p[initId].arity = 1
  hHandleId : handleId < Array.size p
  hHandleArity : p[handleId].arity = 2
  hFinishId : finishId < Array.size p
  hFinishArity : p[finishId].arity = 2
  hInS : inS.fitsW w
  hAdvQS : advQS.fitsW w
  hAdvAS : advAS.fitsW w
  hOutS : outS.fitsW w
  hScFit : drvScratch + drv1CodecRegs inS advQS advAS outS < 2 ^ 32
  hDrvLen : Fits w (116 + 50 * inS.size + 75 * advQS.size + 25 * advAS.size + 25 * outS.size)
  hFitAdvA : Fits w (advAMaxBits + (w - 1))
  hFitAdvAW : Fits w (wordsFor w advAMaxBits)
  hFitOut : Fits w (outMaxBits + (w - 1))
  hFitOutW : Fits w (wordsFor w outMaxBits)
  hInCodec : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
    WireCodec.decodeW w inS (BitCodec.encode x) = some (inVal x, [])
  hQCodec : ∀ q : G.Domain, (BitCodec.encode q).length ≤ n_adv →
    WireCodec.decodeW w advQS (BitCodec.encode q) = some (qVal q, []) ∧
    WireCodec.encode advQS (qVal q) = some (BitCodec.encode q)
  hInitOk : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
    FunCallOk w ansBW oracleSem p hInitId initFuel callDepth [inVal x] (init x) initCost
      (fun s retVal => stInv s retVal)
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

section FunDriver1Defs

variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
  {In Out St : Type} [BitCodec In] [BitCodec Out]
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {w n_adv n_in Q_A stepB bulkB wqB heapB : Nat} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
  {init : In → OracleComp (unifSpec + W) St}
  {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
  {finish : St → Bool → OracleComp (unifSpec + W) Out}

local notation "Spec1" =>
  FunDriver1Spec G W w n_adv n_in Q_A stepB bulkB wqB heapB ansBG ansBW init handle finish

@[expose] def FunDriver1Spec.lo (D : Spec1) : Nat :=
  drv1MinLo D.p D.callDepth D.inS D.advQS D.advAS D.outS

@[expose] def FunDriver1Spec.prog (D : Spec1) : VMProg :=
  drv1Prog w D.lo D.p D.inS D.advQS D.advAS D.outS D.advAMaxBits D.outMaxBits D.initId D.handleId D.finishId

@[expose] def FunDriver1Spec.layout (D : Spec1) : VMLayout :=
  mkFunVMLayout D.prog 0 (D.callDepth + 2)

@[expose] def FunDriver1Spec.maxAddr (D : Spec1) : Nat :=
  D.lo + 1 + wordsFor w n_in + decHeapBound D.inS n_in + D.initCost.heap +
    Q_A * drvLoopIterBaseHeap w n_adv D.advAMaxBits D.advQS + heapB +
    drvLoopFinHeap w D.outMaxBits D.finishCost

@[expose] def FunDriver1Spec.stepFuel (D : Spec1) : Nat :=
  6 + drvDecodeSteps D.inS n_in + drvCallSteps D.p D.initId D.initCost +
    Q_A * drvLoopIterBaseSteps w n_adv D.advAMaxBits D.p D.handleId D.advQS D.advAS +
    progStepMult D.p * stepB +
    drvLoopFinSteps w D.outMaxBits D.p D.finishId D.outS D.finishCost

@[expose] def FunDriver1Spec.bulkBound (D : Spec1) : Nat :=
  D.initCost.bulk + Q_A * drvLoopIterBaseBulk w n_adv D.advAMaxBits + bulkB +
    drvLoopFinBulk w D.outMaxBits D.finishCost

@[expose] def FunDriver1Spec.qB (D : Spec1) : Nat :=
  D.initCost.q + wqB + D.finishCost.q

@[expose] def FunDriver1Spec.budgetB (D : Spec1) : Nat :=
  161 * D.stepFuel + 16 * D.bulkBound + D.maxAnsWords * D.qB

end FunDriver1Defs

private theorem funDriver1_coro {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In Out St AdvSt : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in Q_A stepB bulkB qB heapB : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In → OracleComp (unifSpec + W) St}
    {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {oa : OracleComp (unifSpec + G) Bool}
    (hLawG : LawfulBitCodec G.Domain)
    (D : FunDriver1Spec G W w n_adv n_in Q_A stepB bulkB qB heapB ansBG ansBW init handle finish)
    (hQStep : QueryCostWithin ansBG (fun q => (D.handleCost q).steps) oa Q_A stepB)
    (hQBulk : QueryCostWithin ansBG (fun q => (D.handleCost q).bulk) oa Q_A bulkB)
    (hQQ : QueryCostWithin ansBG (fun q => (D.handleCost q).q) oa Q_A qB)
    (hQHeap : QueryCostWithin ansBG (fun q => (D.handleCost q).heap) oa Q_A heapB)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitIn : Fits w (n_in + (w - 1)))
    (hFitAddr : Fits w (vmBase + D.layout.frameBase + D.maxAddr))
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt)))
    (aSt0 : AdvSt)
    (hRef : Bank0CoroRefines w ansBG burst Q_A aSt0 oa)
    (hBSafe : Bank0BurstSafe G w addrBound n_adv ansBG burst)
    (x : In) (hXLen : (BitCodec.encode x).length ≤ n_in) :
    let st0 := stage1InitVMState w (Array.size D.p + 9) drvFP (D.lo + 1) (BitCodec.encode x)
    VMCoroSafe (W := W) w vmBase D.layout D.prog ansBW D.maxAnsWords burst
      (Q_A + 1 + 1) D.stepFuel st0 0 (.ready aSt0) ∧
    CoupledOnAns (W := W) ansBW
      (vmRunWithAdv (W := W) w D.prog burst (Q_A + 1 + 1) D.stepFuel st0 (.ready aSt0))
      (runTransducer1 init handle finish oa x)
      (fun r? y => ∃ stH ptr len curH,
        r? = some (.halted stH ptr len curH) ∧
        ValUnpacked w stH.mem ptr len y ∧
        vmBudget D.maxAnsWords stH ≤ D.budgetB ∧
        stH.queries ≤ D.qB) := by
  dsimp only
  have hwPos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
  have hW : Fits w w := CompileOps.fits_of_lt_pow32 hw64 (Nat.lt_of_le_of_lt hw192 (by decide))
  have hLoFit : Fits w D.lo := CompileOps.fits_of_le (by clear * -; unfold FunDriver1Spec.maxAddr; omega) hFitAddr
  have hMaxFit : Fits w D.maxAddr := CompileOps.fits_of_le (Nat.le_add_left _ _) hFitAddr
  have hProgFit : progFitsW w D.prog :=
    drv1Prog_fitsW hw64 hW hLoFit D.hProgWF D.hSize D.hRegs D.hCodeFit
      D.hInS D.hAdvQS D.hAdvAS D.hOutS ⟨D.hInitId, D.hHandleId, D.hFinishId⟩
      D.hFitAdvAW D.hFitOutW D.hScFit D.hDrvLen
  have hMaxLoc : progMaxLocals D.p + 8 < 2 ^ 32 := by
    have h1 := Compile.progMaxLocals_add_le_ownRegs D.p D.hInitId
    have h2 := D.hRegs; clear * - h1 h2; omega
  have hFnCodeFit : ∀ i (hi : i < Array.size D.p),
      Fits w (stmtCodeLen (Compile.compileFFuncBody (wireRTIdsAt (Array.size D.p)) w D.lo D.p[i]) + 1) := by
    intro i hi
    have hSz := Compile.compileFFunc_size_le (wireRTIdsAt (Array.size D.p)) w D.lo D.p[i]
    rw [show (Compile.compileFFunc (wireRTIdsAt (Array.size D.p)) w D.lo D.p[i]).size =
        stmtCodeLen (Compile.compileFFuncBody (wireRTIdsAt (Array.size D.p)) w D.lo D.p[i]) + 1 from
      compileFunc_size _] at hSz
    exact CompileOps.fits_of_le hSz (D.hCodeFit i hi)
  have hDrvLt : Array.size D.p + 9 < D.prog.size := by
    unfold FunDriver1Spec.prog; rw [drv1Prog_size]; exact Nat.lt_succ_self _
  let p := D.p; let lo := D.lo; let maxAddr := D.maxAddr; let maxAnsWords := D.maxAnsWords
  let layout := D.layout; let prog := D.prog; let callDepth := D.callDepth
  have E : DrvEnv W w vmBase lo maxAddr (callDepth + 2) maxAnsWords
      layout prog ansBW p (wireRTIdsAt (Array.size p)) :=
    { hw := hw64, hWFit := hW
      hLo := Nat.le_trans (by decide : 1 ≤ drvFP + drvScratch) (Nat.le_add_right _ _)
      hFitLo := hLoFit, hFitMax := hMaxFit, hFitFrameMax := hFitAddr
      hWF := mkFunVMLayout_wf prog 0 (callDepth + 2)
      hProgFit := hProgFit
      hStackCap := mkFunVMLayout_stackCap prog 0 (callDepth + 2)
      hProgWF := D.hProgWF
      hLoaded := funProgLoaded_append (funProgLoaded_compileFProg w lo p)
      hMaxLoc := hMaxLoc, hFnCodeFit := hFnCodeFit, hCallDepth := Nat.le_add_left 2 callDepth, hNE := hNE }
  -- Carve `CodeAt` slices for `drv1EntryStmt` with opaque `decInEnd` so `isDefEq` never unfolds schemas
  have hEntryCode : CodeAt D.prog (Array.size D.p + 9) 0
      (compileStmt 0 (drv1EntryStmt (wireRTIdsAt (Array.size D.p)) w D.inS D.advQS D.advAS D.outS
        D.advAMaxBits D.outMaxBits D.initId D.handleId D.finishId)) :=
    Stmt.CodeAt_compileFunc_body (drv1Prog_entry w D.lo D.p D.inS D.advQS D.advAS D.outS
      D.advAMaxBits D.outMaxBits D.initId D.handleId D.finishId)
  have hCDec : CodeAt D.prog (Array.size D.p + 9) 0
      (compileStmt 0 (drvDecodeStmt (wireRTIdsAt (Array.size D.p)) D.inS 1 2)) :=
    Stmt.CodeAt_seq_left hEntryCode
  have hR1_0 := Stmt.CodeAt_seq_right hEntryCode
  generalize hDecEq : stmtCodeLen (drvDecodeStmt (wireRTIdsAt (Array.size D.p)) D.inS 1 2) = decInEnd
  have hR1 := codeAt_cast decInEnd hR1_0 (by rw [hDecEq, Nat.zero_add])
  have hCMovArg : fetchInstr D.prog (Array.size D.p + 9) decInEnd = some (.mov drvScratch drvRVal) :=
    (Stmt.CodeAt_seq_left hR1).singleton
  have hR2 := codeAt_cast (decInEnd + 1) (Stmt.CodeAt_seq_right hR1) (by rw [stmtCodeLen_mov])
  have hCCallInit : fetchInstr D.prog (Array.size D.p + 9) (decInEnd + 1) = some (.call D.initId drvScratch) :=
    (Stmt.CodeAt_seq_left hR2).singleton
  have hR3 := codeAt_cast (decInEnd + 2) (Stmt.CodeAt_seq_right hR2) (by rw [stmtCodeLen_call])
  have hCMovSt : fetchInstr D.prog (Array.size D.p + 9) (decInEnd + 2) = some (.mov drvRSt drvScratch) :=
    (Stmt.CodeAt_seq_left hR3).singleton
  have hR4 := codeAt_cast (decInEnd + 3) (Stmt.CodeAt_seq_right hR3) (by rw [stmtCodeLen_mov])
  have hCC0 : fetchInstr D.prog (Array.size D.p + 9) (decInEnd + 3) = some (.const 0 0) :=
    (Stmt.CodeAt_seq_left hR4).singleton
  have hR5 := codeAt_cast (decInEnd + 4) (Stmt.CodeAt_seq_right hR4) (by rw [stmtCodeLen_const])
  have hCC4 : fetchInstr D.prog (Array.size D.p + 9) (decInEnd + 4) = some (.const 4 0) :=
    (Stmt.CodeAt_seq_left hR5).singleton
  have hR6 := codeAt_cast (decInEnd + 5) (Stmt.CodeAt_seq_right hR5) (by rw [stmtCodeLen_const])
  have hCYield : fetchInstr D.prog (Array.size D.p + 9) (decInEnd + 5) = some .yieldAdv :=
    (Stmt.CodeAt_seq_left hR6).singleton
  have hCLoop := codeAt_cast (decInEnd + 5 + 1) (Stmt.CodeAt_seq_right hR6) (by rw [stmtCodeLen_yieldAdv])
  have hStopLt : decInEnd + 2 < (D.prog[Array.size D.p + 9]'hDrvLt).size :=
    fetchInstr_pc_lt hDrvLt hCMovSt
  have hLoScIn : drvFP + drvScratch + decScratchRegs D.inS + rtMaxRegs ≤ D.lo :=
    drv1MinLo_ge_reg (Nat.add_le_add_right drv1CodecRegs_le_inner.1 rtMaxRegs)
  have hStackH : drvFP + drvScratch + progMaxOwnRegs D.p + D.callDepth * (progMaxLocals D.p + 8) ≤ D.lo :=
    drv1MinLo_ge_stack D.p D.callDepth D.inS D.advQS D.advAS D.outS
  have C : DrvLoopCtx G W w vmBase addrBound n_adv D.lo D.maxAddr (D.callDepth + 2) D.maxAnsWords
      (Array.size D.p + 9) (decInEnd + 5 + 1) D.advAMaxBits D.outMaxBits
      D.handleId D.finishId D.handleFuel D.finishFuel D.callDepth
      D.layout D.prog ansBG ansBW D.p D.oracleSem D.advQS D.advAS D.outS
      D.stInv D.qVal handle finish D.handleCost D.finishCost :=
    { E := E, hLawG := hLawG, hDisj := hDisj, hOracle := D.hOracle
      hDrvGe := le_rfl, hDrvLt := hDrvLt, hCode := hCLoop
      hHandleId := D.hHandleId, hHandleArity := D.hHandleArity
      hFinishId := D.hFinishId, hFinishArity := D.hFinishArity
      hAdvQS := D.hAdvQS, hAdvAS := D.hAdvAS, hOutS := D.hOutS
      hLoSc := drv1MinLo_ge_reg (Nat.add_le_add_right drv1CodecRegs_loop_le rtMaxRegs)
      hStackH := hStackH, hCSH := le_rfl
      hFitAdvA := D.hFitAdvA, hFitAdvAW := D.hFitAdvAW
      hFitOut := D.hFitOut, hFitOutW := D.hFitOutW
      hQCodec := D.hQCodec, hHandleOk := D.hHandleOk, hFinishOk := D.hFinishOk }
  -- Step 0: Initial state properties (opaque `st0`)
  have hInitProps := stage1InitVMState_props (fnId := Array.size D.p + 9) (lo := D.lo)
    (maxAnsWords := D.maxAnsWords) hwPos
    (Nat.lt_of_lt_of_le (by decide : drvFP + 2 < drvFP + drvScratch) (Nat.le_add_right _ _))
    (BitCodec.encode x)
  generalize stage1InitVMState w (Array.size D.p + 9) drvFP (D.lo + 1) (BitCodec.encode x) = st0 at hInitProps ⊢
  rcases hInitProps with
    ⟨hFn0, hPC0, hFp0, hCS0, hHp0, hSt0, hBk0, hQ0, hBud0, hR1_0, hR2_0, hUnit0, hBF0, hSlice0⟩
  have hInWLe : wordsFor w (BitCodec.encode x).length ≤ wordsFor w n_in :=
    WireCodec.wordsFor_mono hXLen
  -- Step 1: Decode input + move arg0 (`st0 → st2`)
  rcases drvInitPre_exec (n_in := n_in) E D.hInS hLoScIn hCDec (by rw [hDecEq]; exact hCMovArg)
      hFn0 hPC0 hFp0 hCS0 (Nat.le_succ D.lo) (by rw [hHp0])
      (by dsimp only [lo, maxAddr]; rw [hHp0]; clear * - hInWLe; unfold FunDriver1Spec.maxAddr; omega)
      hUnit0 hR1_0 hR2_0 hXLen (CompileOps.fits_of_le (by clear * - hXLen; omega) hFitIn) hBF0 hSlice0 (D.hInCodec x hXLen) with
    ⟨st2, hFn2, hPC2', hFp2, hCS2, hB02, hLoHp2, hHp2Le, hUnit2, hArg0_2, _, dPre⟩
  have hPC2 : st2.pc = decInEnd + 1 := by rw [hPC2', hDecEq]
  have hBoth : VMCoroSafe (W := W) w vmBase D.layout D.prog ansBW D.maxAnsWords burst
        (Q_A + 1 + 1) D.stepFuel st0 0 (.ready aSt0) ∧
      CoupledR (W := specAnsAt W ansBW)
        (vmRunWithAdv (W := specAnsAt W ansBW) w D.prog burst (Q_A + 1 + 1) D.stepFuel st0 (.ready aSt0))
        (simulateQ (restrictAnsAt (spec := W) ansBW) (runTransducer1 init handle finish oa x))
        (fun r? y => ∃ stH ptr len curH,
          r? = some (.halted stH ptr len curH) ∧
          ValUnpacked w stH.mem ptr len y ∧
          vmBudget D.maxAnsWords stH ≤ D.budgetB ∧
          stH.queries ≤ D.qB) := by
    apply dPre.coro hB02 (by clear * -; unfold FunDriver1Spec.stepFuel; omega)
    change VMCoroSafe _ _ _ _ _ _ _ _ _ _ _ _ ∧
      CoupledR _ (simulateQ (restrictAnsAt (spec := W) ansBW)
        ((init x) >>= fun s => do let (aOut, sFin) ← (simulateQ (transducer1Impl handle) oa).run s; finish sFin aOut)) _
    rw [simulateQ_bind]
    have hArgs2 : ∀ i (hi : i < (D.p[D.initId]'D.hInitId).arity),
        ReprFVal w st2.mem D.lo st2.hp (st2.mem (drvFP + drvScratch + i))
          (([D.inVal x] : List FVal)[i]'(by change i < 1; rw [← D.hInitArity]; exact hi)) := by
      intro i hi; rw [D.hInitArity] at hi
      match i with | 0 => exact hArg0_2
    -- Step 2: Call `initId` (`st2 → st3`)
    apply drvCall_coro E le_rfl hDrvLt hStopLt D.hOracle D.hInitId hCCallInit
      hFn2 hPC2 hFp2 hCS2 (by simp [p, D.hInitArity]) hStackH hLoHp2
      (by dsimp only [lo, maxAddr]; clear * - hHp0 hHp2Le hInWLe; unfold FunDriver1Spec.maxAddr; omega)
      le_rfl hUnit2 hArgs2 (D.hInitOk x hXLen)
      (nat_fuel_sub1 dPre.hStB (by dsimp only [p]; clear * -; unfold FunDriver1Spec.stepFuel; omega))
    intro st3 env3 c3 s hP3 hStInv3
    -- Step 3: Post-init regs (`st3 → st6`)
    rcases drvPostInit_exec E (drvSc_base_le hLoScIn) hCMovSt hCC0 hCC4
        hP3.hFn hP3.hPC hP3.hFp hP3.hCS (Nat.le_trans hLoHp2 hP3.hHpLe) hP3.hHpMax
        hP3.hUnit hP3.hRet with
      ⟨st6, hFn6, hPC6, hFp6, hCS6, hB06, hHp6, hR0_6, _, hUnit6, hReprSt6, dPost⟩
    apply dPost.coro hB06 (nat_fuel_sub2 dPre.hStB hP3.hStB (by dsimp only [p]; clear * -; unfold FunDriver1Spec.stepFuel; omega))
    -- Step 4: Shared split-aware query loop + finish tail (`drvLoop_sound`)
    have hHp3B : st3.hp ≤ st2.hp + D.initCost.heap := nat_le_add_of_sub_le hP3.hHpB
    have hLoop := drvLoop_sound C hBSafe hRef hQStep hQBulk hQQ hQHeap (yf := Q_A + 1) (cur := .ready aSt0)
      (sf := D.stepFuel - (st2.steps - st0.steps) - (st3.steps - st2.steps) - (st6.steps - st3.steps))
      le_rfl hCYield
      hFn6 (by rw [hPC6, Nat.add_assoc]) hFp6 hCS6
      (by rw [hHp6]; exact Nat.le_trans hLoHp2 hP3.hHpLe)
      (by rw [hHp6]; clear * - hHp0 hHp2Le hHp3B hInWLe; unfold FunDriver1Spec.maxAddr; omega)
      hUnit6 hStInv3 hReprSt6 hR0_6 rfl
      (nat_fuel_sub3 dPre.hStB hP3.hStB dPost.hStB (by dsimp only [p]; clear * -; unfold FunDriver1Spec.stepFuel; omega))
    refine ⟨hLoop.1, coupledR_weaken hLoop.2 fun r? y hPL => ?_⟩
    rcases hPL with ⟨stH, ptr, len, curH, hEq, hUnp, hS1, hSB, hB1, hBB, hQ1, hQB, _, _⟩
    have hStH : stH.steps ≤ D.stepFuel := by
      have h := nat_le_add_of_sub_le (nat_chain4 dPre.hStB hP3.hStB dPost.hStB hSB)
      rw [hSt0, Nat.zero_add] at h
      exact Nat.le_trans h (by dsimp only [p]; clear * -; unfold FunDriver1Spec.stepFuel; omega)
    have hBkH : stH.bulkWords ≤ D.bulkBound := by
      have h := nat_le_add_of_sub_le (nat_chain4 dPre.hBkB hP3.hBkB dPost.hBkB hBB)
      rw [hBk0, Nat.zero_add] at h
      exact Nat.le_trans h (by clear * -; unfold FunDriver1Spec.bulkBound; omega)
    have hQH : stH.queries ≤ D.qB := by
      have hQ60 : st6.queries - st0.queries ≤ D.initCost.q := by rw [dPost.hQ, ← dPre.hQ]; exact hP3.hQB
      have h := nat_le_add_of_sub_le (nat_chain2 hQ60 hQB)
      rw [hQ0, Nat.zero_add] at h
      exact Nat.le_trans h (by clear * -; unfold FunDriver1Spec.qB; omega)
    have hBudH : vmBudget D.maxAnsWords stH ≤ D.budgetB :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 161 hStH) (Nat.mul_le_mul_left 16 hBkH))
        (Nat.mul_le_mul_left D.maxAnsWords hQH)
    exact ⟨stH, ptr, len, curH, hEq, hUnp, hBudH, hQH⟩
  refine ⟨hBoth.1, coupledOnAns_of_coupledR hNE ?_⟩
  rw [simulateQ_restrictAnsAt_vmRunWithAdv]
  exact hBoth.2

private def funDriver1_coreLinked1 {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In Out St : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in Q_A stepB bulkB qB heapB : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In → OracleComp (unifSpec + W) St}
    {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {oa : OracleComp (unifSpec + G) Bool}
    (hLawG : LawfulBitCodec G.Domain)
    (D : FunDriver1Spec G W w n_adv n_in Q_A stepB bulkB qB heapB ansBG ansBW init handle finish)
    (hQStep : QueryCostWithin ansBG (fun q => (D.handleCost q).steps) oa Q_A stepB)
    (hQBulk : QueryCostWithin ansBG (fun q => (D.handleCost q).bulk) oa Q_A bulkB)
    (hQQ : QueryCostWithin ansBG (fun q => (D.handleCost q).q) oa Q_A qB)
    (hQHeap : QueryCostWithin ansBG (fun q => (D.handleCost q).heap) oa Q_A heapB)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitIn : Fits w (n_in + (w - 1)))
    (hFitAddr : Fits w (vmBase + D.layout.frameBase + D.maxAddr))
    (hBootLenB : bootLen D.prog < 2 ^ 32) :
    CoreLinked1 G W addrBound w vmBase n_adv n_in Q_A ansBG ansBW oa
      (runTransducer1 init handle finish oa) where
  prog := D.prog
  layout := D.layout
  entryFnId := Array.size D.p + 9
  fp₀ := drvFP
  hp₀ := D.lo + 1
  yieldFuel := Q_A + 1
  stepFuel := D.stepFuel
  budgetB := D.budgetB
  qB := D.qB
  maxAnsWords := D.maxAnsWords
  hWF := mkFunVMLayout_wf D.prog 0 (D.callDepth + 2)
  hProgFit := by
    have hW : Fits w w := CompileOps.fits_of_lt_pow32 hw64 (Nat.lt_of_le_of_lt hw192 (by decide))
    have hLo : Fits w D.lo := CompileOps.fits_of_le (by clear * -; unfold FunDriver1Spec.maxAddr; omega) hFitAddr
    exact drv1Prog_fitsW hw64 hW hLo D.hProgWF D.hSize D.hRegs D.hCodeFit
      D.hInS D.hAdvQS D.hAdvAS D.hOutS ⟨D.hInitId, D.hHandleId, D.hFinishId⟩
      D.hFitAdvAW D.hFitOutW D.hScFit D.hDrvLen
  hFpLt := Nat.lt_of_lt_of_le (by decide : drvFP + 2 < drvFP + drvScratch)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  hFitEntry := D.hSize
  hFitFrameHP := CompileOps.fits_of_le (by clear * -; unfold FunDriver1Spec.maxAddr; omega) hFitAddr
  hBootLenB := hBootLenB
  hCoro := fun burst aSt0 hRef hBSafe x hXLen =>
    funDriver1_coro hLawG D hQStep hQBulk hQQ hQHeap hw64 hw192 hDisj hNE hFitIn hFitAddr burst aSt0 hRef hBSafe x hXLen

/-- **Headline 1-Stage FunVM Soundness (`funVM_linked1_targetRAMWithin`)**:
    compiles any verified split-aware `FunDriver1Spec` and native `GameAdvRAMWithinAt` adversary `oa`
    satisfying the 4 `QueryCostWithin` bounds directly into a native macro-free `TargetRAMWithin`
    witness for `runTransducer1 init handle finish oa`. -/
theorem funVM_linked1_targetRAMWithin {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In Out St : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in T_A Q_A stepB bulkB qB heapB D_A T_out Q_out D_out : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In → OracleComp (unifSpec + W) St}
    {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out}
    {oa : OracleComp (unifSpec + G) Bool}
    (hLawG : LawfulBitCodec G.Domain) (hLawOut : LawfulBitCodec Out) (dOut : Out)
    (D : FunDriver1Spec G W w n_adv n_in Q_A stepB bulkB qB heapB ansBG ansBW init handle finish)
    (hAdv : GameAdvRAMWithinAt G addrBound w n_adv ansBG T_A Q_A D_A oa)
    (hQStep : QueryCostWithin ansBG (fun q => (D.handleCost q).steps) oa Q_A stepB)
    (hQBulk : QueryCostWithin ansBG (fun q => (D.handleCost q).bulk) oa Q_A bulkB)
    (hQQ : QueryCostWithin ansBG (fun q => (D.handleCost q).q) oa Q_A qB)
    (hQHeap : QueryCostWithin ansBG (fun q => (D.handleCost q).heap) oa Q_A heapB)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitN : Fits w (n_adv + (w - 1)))
    (hFitIn : Fits w (n_in + (w - 1)))
    (hInSmall : wordsFor w n_in + 1 ≤ vmBase)
    (hFitDA : Fits w D_A)
    (hFitAddr : Fits w (vmBase + D.layout.frameBase + D.maxAddr))
    (hBootLenB : bootLen D.prog < 2 ^ 32)
    (hTime : bootLen D.prog + (12 * wordsFor w n_in + 39) + T_A + D.budgetB +
      dispatchOverhead D_A * (Q_A + 1) ≤ T_out)
    (hQ : D.qB ≤ Q_out)
    (hD : ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size + 2 ^ 20 +
      (BitCodec.encode dOut).length ≤ D_out) :
    TargetRAMWithin W w n_in ansBW T_out Q_out D_out (runTransducer1 init handle finish oa) :=
  core_linked1_targetRAMWithin hLawG hLawOut dOut
    (funDriver1_coreLinked1 hLawG D hQStep hQBulk hQQ hQHeap hw64 hw192 hDisj hNE hFitIn hFitAddr hBootLenB)
    hAdv hw64 hw192 hDisj hNE hFitN hFitIn hInSmall hFitDA hTime hQ hD

end

end Computational.Proofs.WordRAMVM.FunVM.Driver1
