/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiSavedAbove, KiCfg, KiProg, KiReg appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import applyConsts appears in public applyConsts_eq_of_not_mem_fst signature
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import ProgAllowed appears in public theorem signatures
public import Computational.Specifications.Composition.AbstractInSec
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose

/-!
# Shared Flat-Closer Gadgets & Capped-Query Direct Engine (`FlatKeyIndCloseCommon`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Shared building blocks for `AutoFlatlinkKiClose`, `FlatKeyIndClose1*`, and `FlatKeyIndClose2*`:
* Top-level registers `fR 100..109`, Bank-`14` slots `24..31`, `kiAbortCode`, and `kiKindGuardCode`.
* Thin adapters around `TransducerCompose`'s word-level 1-bit shift gadgets: `fastShiftLeft1Code`
  (`32` instrs), `shr1FromRegCode` (`28` instrs), and `fastShiftRight1Code` (`27` instrs).
* Multi-block syntactic `IsQueryBoundP` (`threeBlock_isQueryBoundP_fourSum2`,
  `twoBlock_isQueryBoundP_twoSum_anySnap`).
* Stateful cap-guarded phase evaluator `evalPhaseAbort` and `kiRPrimCall_exec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMMacros RAMProgram RAMSnapshot
  ShortAnsAt evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma natToBits packBits
  ramInstrPreCost ramStep restrictAnsAt specAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery Setup keyIndSpec)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (ramWireMin)
open _root_.SignalPqxdh.NativeCodecs (enc)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  ramExec ramExec_det_halt)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ValidCapTarget
  WellFormedCapProg WellFormedDispatchProg bootPrefixOK_const boot_step_pc_const capReg
  capReg_ne_fR clsPredFourSum2 clsPredTwoSum constBootHeader fR fR_injective fR_ne_fA
  isProtectedCapReg isQueryBoundP_evalOracleRAM_of_wellFormed
  isQueryBoundP_evalRAMPhase_of_wellFormed leafBitTag linkRegs modeNumClasses modeSpec_fourSum2
  modeSpec_twoSum not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_length
  queryDispatchCode queryDispatchCode_length queryDispatchLen regALen regAOut
  regAPtr regBank regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1
  regTmp2 regTmp3 regW regZero sysReg sysReg_ne unpackWords_getElem unpackWords_length wordsFor_ge
  wordsFor_le_self wordsFor_mono wordsFor_succ writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed
  ProgAt.instrAllowed_of_range advDispFuel advHaltSitesAux advQuerySitesAux
  capInertInstr_of_instrAllowed progAllowed_append unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStubsAux_length
  compileCallQStubsAux_length queryDispatch_exec_short wordShiftLeft1Code wordShiftLeft1Code_exec
  wordShiftLeft1Code_length wordShiftLeft1Code_progAllowed wordShiftRight1PackCode
  wordShiftRight1PackCode_exec wordShiftRight1PackCode_length wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  ProgSmallC bankSz embStage hubBuf1Addr hubBuf2Addr immCapC progSmallC_append rChain
  regSmall_fR_chain sBit slotBase stageBank wordShiftLeft1Code_progSmallC
  wordShiftRight1PackCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageUnitLen2 stageUnitLen2_def)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (binTreeAux_length_of_eq_len
  callDispLeaves2 callInstrLen2 compileCallBodyAux2_length relocCallUnit2)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (KiCfg KiOutComp KiProg KiReg
  KiSavedAbove KiSimOut)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery applyConsts
  applyConsts_eq_of_not_mem capDecFall_dnq capDecJump_dnq capReg_val
  dnq_branch_eq_false dnq_branch_eq_true fA_val fR_val instrNoMemOp instrNoStore instrWrittenRegs
  reg_ne_of_val reg_not_mem_of_val reg_update_apply straightCfgRun straightCfgRun_dnq
  straightCfgRun_dnq_branch_eq straightCfgRun_dnq_jump straightCfgRun_mem
  straightCfgRun_queries straightCfgRun_reg_frame straightCfgRun_touched
  straightCfgStep straightRunOK straightRunOK_pc straightRunOK_time straightStepOK sysReg_val
  writtenRegs)

/-! ## §1. Top-Level Registers, Slots, Macros & Basic Helpers -/

section SharedGadgets

@[expose] def regKiFuel    {r_A : ℕ} : KiReg r_A := fR ⟨100, by decide⟩
@[expose] def regKiRem0    {r_A : ℕ} : KiReg r_A := fR ⟨101, by decide⟩
@[expose] def regKiRem1    {r_A : ℕ} : KiReg r_A := fR ⟨102, by decide⟩
@[expose] def regKiPrimRem {r_A : ℕ} : KiReg r_A := fR ⟨103, by decide⟩
@[expose] def regKiSigRem  {r_A : ℕ} : KiReg r_A := fR ⟨104, by decide⟩
@[expose] def regKiDdhRem  {r_A : ℕ} : KiReg r_A := fR ⟨105, by decide⟩
@[expose] def regKiSaveOut {r_A : ℕ} : KiReg r_A := fR ⟨106, by decide⟩
@[expose] def regKiSavePh  {r_A : ℕ} : KiReg r_A := fR ⟨107, by decide⟩
@[expose] def regKiMode    {r_A : ℕ} : KiReg r_A := fR ⟨108, by decide⟩
@[expose] def regKi3       {r_A : ℕ} : KiReg r_A := fR ⟨109, by decide⟩

theorem regKiFuel_val    {r_A : ℕ} : (regKiFuel    (r_A := r_A)).val = 122 := rfl
theorem regKiRem0_val    {r_A : ℕ} : (regKiRem0    (r_A := r_A)).val = 123 := rfl
theorem regKiRem1_val    {r_A : ℕ} : (regKiRem1    (r_A := r_A)).val = 124 := rfl
theorem regKiPrimRem_val {r_A : ℕ} : (regKiPrimRem (r_A := r_A)).val = 125 := rfl
theorem regKiSigRem_val  {r_A : ℕ} : (regKiSigRem  (r_A := r_A)).val = 126 := rfl
theorem regKiDdhRem_val  {r_A : ℕ} : (regKiDdhRem  (r_A := r_A)).val = 127 := rfl
theorem regKiSaveOut_val {r_A : ℕ} : (regKiSaveOut (r_A := r_A)).val = 128 := rfl
theorem regKiSavePh_val  {r_A : ℕ} : (regKiSavePh  (r_A := r_A)).val = 129 := rfl
theorem regKiMode_val    {r_A : ℕ} : (regKiMode    (r_A := r_A)).val = 130 := rfl
theorem regKi3_val       {r_A : ℕ} : (regKi3       (r_A := r_A)).val = 131 := rfl

@[expose] def kiInSlot       (w slotWords : ℕ) : ℕ := slotBase w slotWords 24
@[expose] def kiBank0BakSlot (w slotWords : ℕ) : ℕ := slotBase w slotWords 26
@[expose] def kiAbortSlot    (w slotWords : ℕ) : ℕ := slotBase w slotWords 30

theorem kiReg_kiSavedAbove {r_A depth k : ℕ} (hd : depth ≤ 6) (hk1 : 100 ≤ k) (hk2 : k < 112) :
    KiSavedAbove (r_A := r_A) depth (fR ⟨k, by unfold rChain; omega⟩) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨k, by unfold rChain; omega⟩, Or.inl (by dsimp; omega), rfl⟩))),
    (capReg_ne_fR 1 _).symm⟩

theorem kiReg_ne_isSavedBelow {r_A depth k : ℕ} (hd : depth ≤ 6) (hk1 : 100 ≤ k) (hk2 : k < 112)
    {rg : KiReg r_A} (h : IsSavedBelow depth rg) :
    rg ≠ fR ⟨k, by unfold rChain; omega⟩ := by
  rcases h with ⟨iA, rfl⟩ | ⟨iR, hiR, rfl⟩
  · exact (fR_ne_fA _ iA).symm
  · intro hEq
    have hVal := congrArg Fin.val (fR_injective hEq)
    dsimp at hVal; rcases hiR with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem kiReg_ne_of_ne {r_A k₁ k₂ : ℕ} (hk₁ : k₁ < rChain) (hk₂ : k₂ < rChain) (hne : k₁ ≠ k₂) :
    fR (r_A := r_A) ⟨k₁, hk₁⟩ ≠ fR ⟨k₂, hk₂⟩ :=
  fun hEq => hne (congrArg Fin.val (fR_injective hEq))

theorem sBit_val {r_A : ℕ} (j : Fin 8) :
    (sBit (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 7) := rfl

theorem embStage_fR_val {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (i : Fin r₀) :
    (fR (r_A := r_A) (embStage j hr₀ i)).val = 22 + (128 + 256 * j.val + i.val) := rfl

local macro "kic_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      sysReg_val, capReg_val, embStage_fR_val, sBit_val, fR_val, fA_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val, regKi3_val,
      rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

local macro "kic_ne" : tactic => `(tactic| exact reg_ne_of_val (by kic_reg_val))
local macro "kic_nm" : tactic => `(tactic| exact reg_not_mem_of_val (by kic_reg_val))

local macro "kic_simp_regs" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val, regKi3_val,
      Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, $xs,*])

local macro "kic_simp_regs_at" h:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (revert $h:ident; simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val, regKi3_val,
      Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, $xs,*]; intro $h:ident))

theorem mkGInv_frame {r_A w : ℕ} {c c' : KiCfg r_A} {W : List (KiReg r_A)}
    (hG : GlobalStateInv w c) (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ W) (hO : regOne ∉ W) (hW : regW ∉ W)
    (hCap : ∀ cls : Fin 4, Fits w (c'.data.regs (capReg cls)))
    (hMem : ∀ a, c'.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨(hFr regZero hZ).trans hG.hZero, (hFr regOne hO).trans hG.hOne, (hFr regW hW).trans hG.hW,
   hMem, hTc, hCap⟩

theorem mkGInv_frame_caps {r_A w : ℕ} {c c' : KiCfg r_A} {W : List (KiReg r_A)}
    (hG : GlobalStateInv w c) (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ W) (hO : regOne ∉ W) (hW : regW ∉ W)
    (hCap : ∀ cls : Fin 4, capReg cls ∉ W)
    (hMem : ∀ a, c'.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  mkGInv_frame hG hFr hZ hO hW
    (fun cls => by rw [hFr (capReg cls) (hCap cls)]; exact hG.hCapsFit cls) hMem hTc

theorem ki_stageBank_bounds {w : ℕ} (j : Fin 8) :
    4 * bankSz w ≤ stageBank w j ∧ stageBank w j + bankSz w ≤ 12 * bankSz w := by
  have hj := j.isLt
  have h1 := Nat.mul_le_mul_right (bankSz w) (show 4 ≤ 4 + j.val by omega)
  have h2 := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val + 1 ≤ 12 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2; exact ⟨h1, h2⟩

theorem ki_fits_of_lt_64 {w n : ℕ} (hw : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw)

theorem ki_len_le_w_mul_wordsFor {w : ℕ} (hw : 0 < w) (n : ℕ) : n ≤ w * wordsFor w n := by
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
  have := Nat.div_add_mod (n + w - 1) w; have := Nat.mod_lt (n + w - 1) hw; omega

theorem ki_wordsFor_pos_of_pos {w m : ℕ} (hw : 0 < w) (hm : 1 ≤ m) : 1 ≤ wordsFor w m := by
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw

theorem ki_nodup_of_val_map {r : ℕ} {l : List (Fin r)} (h : (l.map Fin.val).Nodup) : l.Nodup :=
  List.Nodup.of_map Fin.val h

theorem ki_copyRegs_std {r_A : ℕ} :
    CopyWordsRegs (r := linkRegs rChain r_A) regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 := by
  constructor <;> exact sysReg_ne (by decide)

theorem ki_phaseRet_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime phaseRetPC t0 t1 t2 : ℕ} {p : KiProg r_A} (phIdx : Fin 3)
    (hPRetPh : ProgAt p phaseRetPC
      [.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1, .jump t2])
    (c_r : KiCfg r_A) (hpcR : c_r.pc = phaseRetPC) (hZR : c_r.data.regs regZero = 0)
    (hOR : c_r.data.regs regOne = 1) (hPhR : c_r.data.regs regKiSavePh = phIdx.val)
    (hTR : c_r.time + 3 ≤ maxTime) :
    ∃ c_d : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c_r = ramExec (spec := spec) w p maxTime c_d ∧
      c_d.pc = (match phIdx.val with | 0 => t0 | 1 => t1 | _ => t2) ∧
      c_d.data = c_r.data ∧ c_d.queries = c_r.queries ∧
      c_d.touched = c_r.touched ∧ c_d.time ≤ c_r.time + 3 := by
  fin_cases phIdx
  · have d := dnq_branch_eq_true (w := w) (maxTime := maxTime) c_r
      (by rw [hpcR]; simpa using hPRetPh 0 (by simp)) (by rw [hPhR, hZR]) (by omega)
    exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, by dsimp; omega⟩
  · have hP2 := (ProgAt.split_append
      (s₁ := [.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1])
      (s₂ := [.jump t2]) hPRetPh).1
    have d := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime)
      [.branch (.eq regKiSavePh regZero) t0] regKiSavePh regOne c_r hP2 hpcR (by simp; omega)
      ⟨by simp [straightStepOK, hPhR, hZR], trivial⟩ (by simp [straightCfgRun, straightCfgStep, hPhR, hOR])
    exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, by dsimp [straightCfgRun, straightCfgStep]; omega⟩
  · have d := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime)
      [.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1] c_r hPRetPh hpcR (by simp; omega)
      ⟨by simp [straightStepOK, hPhR, hZR], by simp [straightStepOK, straightCfgStep, hPhR, hOR], trivial⟩
    exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, by dsimp [straightCfgRun, straightCfgStep]; omega⟩

private theorem straight_summary {r_A w maxTime pc k : ℕ} {p seg : KiProg r_A}
    (hLen : seg.length = k) (c : KiCfg r_A) (hP : ProgAt p pc seg) (hpc : c.pc = pc)
    (hTime : c.time + k ≤ maxTime) (hOK : straightRunOK w seg c) :
    DetNonQuery w p maxTime c (straightCfgRun seg c) ∧
      (straightCfgRun seg c).pc = pc + k ∧
      (straightCfgRun seg c).time = c.time + k ∧
      (straightCfgRun seg c).queries = c.queries :=
  ⟨straightCfgRun_dnq seg c hP hpc (by omega) hOK,
   by rw [straightRunOK_pc seg c hOK, hpc, hLen],
   by rw [straightRunOK_time seg c hOK, hLen], straightCfgRun_queries seg c⟩

theorem ki_geom_immCapC {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (j : Fin 8) :
    2 ^ w ≤ immCapC ∧ stageBank w j < immCapC ∧ bankSz w < immCapC ∧
    hubBuf1Addr w < immCapC ∧ hubBuf2Addr w < immCapC ∧ upGQSlot w slotWords j.val < immCapC ∧
    2 ^ (w - 1) - 1 < immCapC ∧ 1 + wordsFor w ramWireMin < immCapC := by
  have hw64 := G_geom.hw_lo; have hw192 := G_geom.hw_hi; have hPow := G_geom.pow_eq
  have hj8 := j.isLt; have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hPow192 : 2 ^ w ≤ immCapC := Nat.pow_le_pow_right (by decide) (by omega)
  have hBankLt : stageBank w j < immCapC := by
    have := Nat.mul_lt_mul_of_pos_right (show 4 + j.val < 16 by omega) hPosB
    unfold stageBank; omega
  have hMask : 2 ^ (w - 1) - 1 < immCapC := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show w - 1 ≤ w by omega); omega
  have hInW : 1 + wordsFor w ramWireMin < immCapC := by
    have := wordsFor_le_self w ramWireMin; unfold ramWireMin immCapC at *; omega
  exact ⟨hPow192, hBankLt, by omega, by unfold hubBuf1Addr; omega, by unfold hubBuf2Addr; omega,
    G_geom.slot_lt_immCap (by omega), hMask, hInW⟩

/-! ## §2. `kiAbortCode`, `kiKeyIndRoTag_iff`, & `kiKindGuardCode` -/

@[expose] def kiAbortCode {r_A : ℕ} (w slotWords outLen : ℕ) : KiProg r_A :=
  [.const regAPtr (kiAbortSlot w slotWords), .store regAPtr regZero, .const regALen outLen, .halt regAPtr regALen]

@[simp] theorem kiAbortCode_length {r_A : ℕ} (w slotWords outLen : ℕ) :
    (kiAbortCode (r_A := r_A) w slotWords outLen).length = 4 := rfl

theorem kiAbortCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords outLen : ℕ) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (kiAbortCode w slotWords outLen) := by
  simp [kiAbortCode, ProgAllowed, InstrAllowed, regAPtr, regALen, not_isProtectedCapReg_sys]

theorem kiAbortCode_progSmallC {r_A w slotWords outLen : ℕ} (G_geom : BankGeom w slotWords)
    (hLen : outLen < immCapC) : ProgSmallC (kiAbortCode (r_A := r_A) w slotWords outLen) := by
  simp [kiAbortCode, kiAbortSlot, ProgSmallC, InstrSmallC, regSmall_sys,
    G_geom.slot_lt_immCap (s := 30) (by decide), hLen]

theorem kiAbortCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime abortPC outLen : ℕ} {p : KiProg r_A}
    (G_geom : BankGeom w slotWords) (hOutPos : 1 ≤ outLen) (hOutLe : outLen ≤ 2)
    (hProg : ProgAt p abortPC (kiAbortCode w slotWords outLen))
    (c : KiCfg r_A) (hpc : c.pc = abortPC) (hGInv : GlobalStateInv w c) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c_end : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = pure (some (List.replicate outLen false, c_end)) ∧
      c_end.time ≤ c.time + 5 ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      c_end.data.mem = Function.update c.data.mem (kiAbortSlot w slotWords) 0 ∧
      (∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_end.data.regs rg = c.data.regs rg) := by
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hAbEnd : kiAbortSlot w slotWords + 1 ≤ 15 * bankSz w := by unfold kiAbortSlot slotBase; omega
  have hWf : wordsFor w outLen = 1 := by
    unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  let pre : KiProg r_A := [.const regAPtr (kiAbortSlot w slotWords), .store regAPtr regZero, .const regALen outLen]
  have hP3 : ProgAt p abortPC pre := (ProgAt.split_append (s₁ := pre) (s₂ := [.halt regAPtr regALen]) hProg).1
  have hOK : straightRunOK w pre c := by
    kic_simp_regs [pre]; exact ⟨by unfold Fits; omega, trivial, ki_fits_of_lt_64 hw64 (by omega), trivial⟩
  let c₃ := straightCfgRun pre c
  obtain ⟨dPre, hpc3, ht3, hq3⟩ := straight_summary (maxTime := maxTime) (k := 3) rfl c hP3 hpc (by omega) hOK
  change c₃.pc = abortPC + 3 at hpc3; change c₃.time = c.time + 3 at ht3
  have hC3AP : c₃.data.regs regAPtr = kiAbortSlot w slotWords := by kic_simp_regs [c₃, pre]
  have hC3AL : c₃.data.regs regALen = outLen := by kic_simp_regs [c₃, pre]
  have hC3Mem : c₃.data.mem = Function.update c.data.mem (kiAbortSlot w slotWords) 0 := by
    kic_simp_regs [c₃, pre, hGInv.hZero]
  have hOutEq : unpackWords w c₃.data.mem (kiAbortSlot w slotWords) outLen = List.replicate outLen false := by
    refine List.ext_getElem (by rw [unpackWords_length hw0, List.length_replicate]) fun i hi1 _ => ?_
    have hiL : i < outLen := by rw [unpackWords_length hw0] at hi1; exact hi1
    rw [List.getElem_replicate, unpackWords_getElem hw0 _ _ _ i hiL, Nat.div_eq_of_lt (by omega),
      Nat.add_zero, hC3Mem, Function.update_self, Nat.zero_testBit]
  let c_end : KiCfg r_A := ⟨c₃.pc, c₃.data, c₃.time + 2, c₃.queries,
    c₃.touched ∪ Finset.Ico (kiAbortSlot w slotWords) (kiAbortSlot w slotWords + 1)⟩
  have hp3 : p[abortPC + 3]? = some (.halt regAPtr regALen) := by simpa [kiAbortCode] using hProg 3 (by simp [kiAbortCode])
  have hs4 : ramExec (spec := spec) w p maxTime c₃ = pure (some (List.replicate outLen false, c_end)) :=
    ramExec_det_halt (by rw [hpc3]; exact hp3) (by dsimp [ramInstrPreCost]; rw [hC3AL, hWf, ht3]; omega)
      (by dsimp only [ramStep]; rw [hpc3, hp3]; dsimp only; rw [hC3AP, hC3AL, hWf, hOutEq]
          simp [show Fits w (kiAbortSlot w slotWords + 1) by unfold Fits; omega, c_end, hpc3])
      (by dsimp [c_end]; omega)
  refine ⟨c_end, (dPre.ramExec_eq (spec := spec)).trans hs4, by dsimp [c_end]; omega, hq3,
    fun a ha => ?_, hC3Mem,
    fun rg h1 h2 => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, h1, h2])⟩
  kic_simp_regs_at ha [c_end, c₃, pre, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
  rcases ha with (rfl | haC) | ⟨_, _⟩
  · omega
  · exact hGInv.hTouched a haC
  · omega

private theorem kiKeyIndRoTag_iff {S : Setup} {w addr len : ℕ} {mem : ℕ → ℕ}
    {kq : KeyIndQuery S} (hw : 6 ≤ w) (hU : unpackWords w mem addr len = BitCodec.encode kq) :
    (mem addr &&& 63 = 23) ↔ keyIndQueryKind kq = 1 := by
  have hw0 : 0 < w := by omega
  have hLenEq : len = (BitCodec.encode kq).length := by
    have := congrArg List.length hU; rwa [unpackWords_length hw0] at this
  have hBit : ∀ (i : ℕ) (hi : i < (BitCodec.encode kq).length), i < w →
      (mem addr).testBit i = (BitCodec.encode kq)[i]'hi := fun i hi hiw => by
    have hgi := unpackWords_getElem hw0 mem addr len i (by rw [hLenEq]; exact hi)
    rw [Nat.div_eq_of_lt hiw, Nat.add_zero, Nat.mod_eq_of_lt hiw] at hgi; rw [← hgi]; simp [hU]
  have hTag : ∃ (t : Fin 14) (tl : List Bool),
      BitCodec.encode kq = enc t.val ++ tl ∧ (keyIndQueryKind kq = 1 ↔ t.val = 9) := by
    cases kq with
    | initPrin u => exact ⟨⟨0, by decide⟩, enc u, rfl, by simp [keyIndQueryKind]⟩
    | corruptIK u => exact ⟨⟨1, by decide⟩, enc u, rfl, by simp [keyIndQueryKind]⟩
    | genSPK u j => exact ⟨⟨2, by decide⟩, enc u ++ enc j, by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | genOPK u j o => exact ⟨⟨3, by decide⟩, enc u ++ enc j ++ enc o, by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | initiateOPK u i b => exact ⟨⟨4, by decide⟩, enc u ++ enc i ++ enc b, by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | initiateNoOPK u i b => exact ⟨⟨5, by decide⟩, enc u ++ enc i ++ enc b, by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | acceptOPK k j o h => exact ⟨⟨6, by decide⟩, enc k ++ enc j ++ enc o ++ enc h, by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | acceptNoOPK k j l h => exact ⟨⟨7, by decide⟩, enc k ++ enc j ++ enc l ++ enc h, by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | testSession sid => exact ⟨⟨8, by decide⟩, enc sid, rfl, by simp [keyIndQueryKind]⟩
    | roQuery s => exact ⟨⟨9, by decide⟩, enc s, rfl, by simp [keyIndQueryKind]⟩
    | revealDhSecrets => exact ⟨⟨10, by decide⟩, [], by simp [BitCodec.encode], by simp [keyIndQueryKind]⟩
    | revealSessionKey sid => exact ⟨⟨11, by decide⟩, enc sid, rfl, by simp [keyIndQueryKind]⟩
    | registerKey sk => exact ⟨⟨12, by decide⟩, enc sk, rfl, by simp [keyIndQueryKind]⟩
    | revealSpkSk u j => exact ⟨⟨13, by decide⟩, enc u ++ enc j, by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
  obtain ⟨t, tl, hKqEq, hKindIff⟩ := hTag; rw [hKindIff]
  by_cases ht9 : t.val = 9
  · simp only [ht9, iff_true]
    have hE9 : ∀ i < 6, (enc 9)[i]? = some ((23 : ℕ).testBit i) := by
      have h9 : enc (9 : ℕ) = [true, true, true, false, true, false, true, true, false, false] := by
        simp [enc, BitCodec.encode, natToBits]
      rw [h9]; decide
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases hi6 : i < 6
    · have hiP : i < (enc 9).length := (List.getElem?_eq_some_iff.1 (hE9 i hi6)).1
      have hiLen : i < (BitCodec.encode kq).length := by rw [hKqEq, ht9, List.length_append]; omega
      have hOpt : (BitCodec.encode kq)[i]? = some ((23 : ℕ).testBit i) := by
        rw [hKqEq, ht9, List.getElem?_append_left hiP]; exact hE9 i hi6
      rw [List.getElem?_eq_getElem hiLen, Option.some.injEq] at hOpt
      have hM63 : ∀ j < 6, (63 : ℕ).testBit j = true := by decide
      rw [hBit i hiLen (by omega), hOpt, hM63 i hi6, Bool.and_true]
    · have hLt : ∀ n < 64, n.testBit i = false := fun n hn =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)))
      rw [hLt 63 (by decide), Bool.and_false, hLt 23 (by decide)]
  · simp only [ht9, iff_false]
    let idxOf : Fin 14 → ℕ := ![0, 2, 1, 3, 1, 5, 1, 3, 1, 0, 1, 3, 1, 5]
    let bitOf : Fin 14 → Bool := ![false, false, false, true, false, true, false, true, false, false, false, true, false, true]
    have hPfx : (enc t.val)[idxOf t]? = some (bitOf t) := by
      fin_cases t <;> first | exact absurd rfl ht9 | simp [idxOf, bitOf, enc, BitCodec.encode, natToBits]
    have hHi6 : idxOf t < 6 := by fin_cases t <;> decide
    have hNe : (bitOf t && (63 : ℕ).testBit (idxOf t)) ≠ (23 : ℕ).testBit (idxOf t) := by
      fin_cases t <;> first | exact absurd rfl ht9 | decide
    intro hEq
    have hiP := (List.getElem?_eq_some_iff.1 hPfx).1
    have hiLen : idxOf t < (BitCodec.encode kq).length := by rw [hKqEq, List.length_append]; omega
    have hOpt : (BitCodec.encode kq)[idxOf t]? = some (bitOf t) := by
      rw [hKqEq, List.getElem?_append_left hiP]; exact hPfx
    rw [List.getElem?_eq_getElem hiLen, Option.some.injEq] at hOpt
    have hTest := congrArg (fun x => x.testBit (idxOf t)) hEq
    rw [Nat.testBit_and, hBit (idxOf t) hiLen (by omega), hOpt] at hTest; exact hNe hTest

@[expose] def kiKindGuardCode {r_A : ℕ} (gqAddr abortPC basePC : ℕ) : KiProg r_A :=
  [.const regTmp1 gqAddr, .load regTmp1 regTmp1, .const regTmp2 63,
   .bin .and regTmp1 regTmp1 regTmp2, .const regTmp2 23,
   .branch (.eq regTmp1 regTmp2) (basePC + 9),
   .branch (.eq regKiRem0 regZero) abortPC, .bin .sub regKiRem0 regKiRem0 regOne, .jump (basePC + 11),
   .branch (.eq regKiRem1 regZero) abortPC, .bin .sub regKiRem1 regKiRem1 regOne]

@[simp] theorem kiKindGuardCode_length {r_A : ℕ} (gqAddr abortPC basePC : ℕ) :
    (kiKindGuardCode (r_A := r_A) gqAddr abortPC basePC).length = 11 := rfl

theorem kiKindGuardCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (gqAddr abortPC basePC : ℕ)
    (hAb : tgtOK abortPC) (h9 : tgtOK (basePC + 9)) (h11 : tgtOK (basePC + 11)) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (kiKindGuardCode gqAddr abortPC basePC) := by
  simp [kiKindGuardCode, ProgAllowed, InstrAllowed, regTmp1, regTmp2, regKiRem0, regKiRem1,
    not_isProtectedCapReg_sys, not_isProtectedCapReg_fR, hAb, h9, h11]

theorem kiKindGuardCode_progSmallC {r_A gqAddr abortPC basePC : ℕ}
    (hGQ : gqAddr < immCapC) (hAb : abortPC < immCapC) (hPC : basePC + 11 < immCapC) :
    ProgSmallC (kiKindGuardCode (r_A := r_A) gqAddr abortPC basePC) := by
  have h63 : (63 : ℕ) < immCapC := by unfold immCapC; decide
  have h23 : (23 : ℕ) < immCapC := by unfold immCapC; decide
  simp [kiKindGuardCode, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
    regKiRem0, regKiRem1, hGQ, hAb, h63, h23, show basePC + 9 < immCapC by omega, hPC]

theorem kiKindGuardCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {r_A w maxTime gqAddr abortPC basePC len : ℕ}
    {p : KiProg r_A} {kq : KeyIndQuery S} (hw : 64 ≤ w) (hFitGQ : Fits w gqAddr)
    (hProg : ProgAt p basePC (kiKindGuardCode gqAddr abortPC basePC))
    (c : KiCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (_hMemW : c.data.mem gqAddr < 2 ^ w)
    (hUnp : unpackWords w c.data.mem gqAddr len = BitCodec.encode kq)
    (hR0Fit : Fits w (c.data.regs regKiRem0)) (hR1Fit : Fits w (c.data.regs regKiRem1))
    (hTime : c.time + 9 ≤ maxTime) :
    let k : Fin 2 := keyIndQueryKind kq
    let rCur := if k = 0 then c.data.regs regKiRem0 else c.data.regs regKiRem1
    if rCur = 0 then
      ∃ c' : KiCfg r_A,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = abortPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
        c'.touched ⊆ insert gqAddr c.touched ∧ c'.time ≤ c.time + 7 ∧
        (∀ rg, rg ∉ ([regTmp1, regTmp2] : List _) → c'.data.regs rg = c.data.regs rg)
    else
      ∃ c' : KiCfg r_A,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 11 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
        c'.touched ⊆ insert gqAddr c.touched ∧ c'.time ≤ c.time + 9 ∧
        c'.data.regs regKiRem0 = (if k = 0 then c.data.regs regKiRem0 - 1 else c.data.regs regKiRem0) ∧
        c'.data.regs regKiRem1 = (if k = 1 then c.data.regs regKiRem1 - 1 else c.data.regs regKiRem1) ∧
        (∀ rg, rg ∉ ([regTmp1, regTmp2, regKiRem0, regKiRem1] : List _) →
          c'.data.regs rg = c.data.regs rg) := by
  dsimp only
  let pre : KiProg r_A := [.const regTmp1 gqAddr, .load regTmp1 regTmp1, .const regTmp2 63,
    .bin .and regTmp1 regTmp1 regTmp2, .const regTmp2 23]
  have hP5 : ProgAt p basePC pre := (ProgAt.split_append (s₁ := pre) (s₂ :=
    [.branch (.eq regTmp1 regTmp2) (basePC + 9), .branch (.eq regKiRem0 regZero) abortPC,
     .bin .sub regKiRem0 regKiRem0 regOne, .jump (basePC + 11),
     .branch (.eq regKiRem1 regZero) abortPC, .bin .sub regKiRem1 regKiRem1 regOne]) hProg).1
  have hFit63 : Fits w 63 := ki_fits_of_lt_64 hw (by decide)
  have hOK5 : straightRunOK w pre c := by
    kic_simp_regs [pre]
    exact ⟨hFitGQ, trivial, hFit63, Nat.lt_of_le_of_lt Nat.and_le_right hFit63,
      ki_fits_of_lt_64 hw (by decide), trivial⟩
  let c₅ := straightCfgRun pre c
  obtain ⟨d5, hpc5, ht5, hq5⟩ := straight_summary (maxTime := maxTime) (k := 5) rfl c hP5 hpc (by omega) hOK5
  change c₅.pc = basePC + 5 at hpc5; change c₅.time = c.time + 5 at ht5; change c₅.queries = c.queries at hq5
  have hm5 : c₅.data.mem = c.data.mem := straightCfgRun_mem pre c (by simp [pre, instrNoStore])
  have hTc5 : c₅.touched ⊆ insert gqAddr c.touched := by kic_simp_regs [c₅, pre]; exact Finset.Subset.rfl
  have hFr5 : ∀ rg : KiReg r_A, rg ∉ ([regTmp1, regTmp2] : List _) → c₅.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [pre, writtenRegs, instrWrittenRegs, hrg])
  have hC5T1 : c₅.data.regs regTmp1 = c.data.mem gqAddr &&& 63 := by kic_simp_regs [c₅, pre]
  have hC5T2 : c₅.data.regs regTmp2 = 23 := by kic_simp_regs [c₅, pre]
  have hC5Z : c₅.data.regs regZero = 0 := (hFr5 _ (by kic_nm)).trans hZero
  have hC5O : c₅.data.regs regOne = 1 := (hFr5 _ (by kic_nm)).trans hOne
  have hC5R0 : c₅.data.regs regKiRem0 = c.data.regs regKiRem0 := hFr5 _ (by kic_nm)
  have hC5R1 : c₅.data.regs regKiRem1 = c.data.regs regKiRem1 := hFr5 _ (by kic_nm)
  have hTag := kiKeyIndRoTag_iff (by omega : 6 ≤ w) hUnp
  rcases hK : keyIndQueryKind kq with ⟨_ | _ | m, hkv⟩
  · have hNe23 : c.data.mem gqAddr &&& 63 ≠ 23 :=
      fun hEq => absurd ((show keyIndQueryKind kq = 0 by rw [hK]; rfl) ▸ hTag.1 hEq) (by decide)
    simp only [show (⟨0, hkv⟩ : Fin 2) = 0 from rfl, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide]
    let c₆ : KiCfg r_A := ⟨basePC + 6, c₅.data, c₅.time + 1, c₅.queries, c₅.touched⟩
    have d6 : DetNonQuery w p maxTime c₅ c₆ := by
      simpa [c₆, hpc5] using dnq_branch_eq_false (w := w) (maxTime := maxTime) c₅
        (by rw [hpc5]; simpa [kiKindGuardCode] using hProg 5 (by simp [kiKindGuardCode]))
        (by rw [hC5T1, hC5T2]; exact hNe23) (by omega)
    have hP0 : ProgAt p (basePC + 6) [.branch (.eq regKiRem0 regZero) abortPC,
        .bin .sub regKiRem0 regKiRem0 regOne, .jump (basePC + 11)] := fun i hi => by
      have := hProg (6 + i) (by simp [kiKindGuardCode] at hi ⊢; omega)
      rw [Nat.add_assoc]; rcases i with _ | _ | _ | i <;> first | exact this | (simp at hi; omega)
    have hDec := capDecJump_dnq (w := w) (maxTime := maxTime) regKiRem0 regZero regOne c₆ hP0 rfl hC5Z hC5O
      (by change Fits w (c₅.data.regs regKiRem0 - 1); rw [hC5R0]; unfold Fits at hR0Fit ⊢; omega) (by dsimp [c₆]; omega)
    change (if c₅.data.regs regKiRem0 = 0 then _ else _) at hDec; rw [hC5R0] at hDec
    split_ifs with hr0 <;> simp only [hr0, ↓reduceIte] at hDec
    · exact ⟨_, ((d5.trans d6).trans hDec).ramExec_eq (spec := spec), rfl, hm5, hq5, hTc5, by dsimp [c₆]; omega, hFr5⟩
    · refine ⟨_, ((d5.trans d6).trans hDec).ramExec_eq (spec := spec), rfl, hm5, hq5, hTc5, by dsimp [c₆]; omega,
        by simp [c₆, RAMData.set], by kic_simp_regs [c₆, hC5R1], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [c₆, RAMData.set, Function.update_of_ne hrg.2.2.1]; exact hFr5 rg (by simp [hrg])⟩
  · have hEq23 : c.data.mem gqAddr &&& 63 = 23 := hTag.2 (by rw [hK]; rfl)
    simp only [show (⟨1, hkv⟩ : Fin 2) = 1 from rfl, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    let c₆ : KiCfg r_A := ⟨basePC + 9, c₅.data, c₅.time + 1, c₅.queries, c₅.touched⟩
    have d6 : DetNonQuery w p maxTime c₅ c₆ := dnq_branch_eq_true c₅
      (by rw [hpc5]; simpa [kiKindGuardCode] using hProg 5 (by simp [kiKindGuardCode]))
      (by rw [hC5T1, hC5T2]; exact hEq23) (by omega)
    have hP1 : ProgAt p (basePC + 9)
        [.branch (.eq regKiRem1 regZero) abortPC, .bin .sub regKiRem1 regKiRem1 regOne] := fun i hi => by
      have := hProg (9 + i) (by simp [kiKindGuardCode] at hi ⊢; omega)
      rw [Nat.add_assoc]; rcases i with _ | _ | i <;> first | exact this | (simp at hi)
    have hDec := capDecFall_dnq (w := w) (maxTime := maxTime) regKiRem1 regZero regOne c₆ hP1 rfl hC5Z hC5O
      (by change Fits w (c₅.data.regs regKiRem1 - 1); rw [hC5R1]; unfold Fits at hR1Fit ⊢; omega) (by dsimp [c₆]; omega)
    change (if c₅.data.regs regKiRem1 = 0 then _ else _) at hDec; rw [hC5R1] at hDec
    split_ifs with hr1 <;> simp only [hr1, ↓reduceIte] at hDec
    · exact ⟨_, ((d5.trans d6).trans hDec).ramExec_eq (spec := spec), rfl, hm5, hq5, hTc5, by dsimp [c₆]; omega, hFr5⟩
    · refine ⟨_, ((d5.trans d6).trans hDec).ramExec_eq (spec := spec), rfl, hm5, hq5, hTc5, by dsimp [c₆]; omega,
        by kic_simp_regs [c₆, hC5R0], by simp [c₆, RAMData.set], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [c₆, RAMData.set, Function.update_of_ne hrg.2.2.2]; exact hFr5 rg (by simp [hrg])⟩
  · omega

/-! ## §3. Word-Level Shift Adapters (`fastShiftLeft1Code`, `shr1FromRegCode`, `fastShiftRight1Code`) -/

@[expose] def fastShiftLeft1Code {r_A : ℕ} (dstBase basePC : ℕ) : KiProg r_A :=
  [.copy regKiSaveOut regAOut, .copy regOutPtr regAPtr, .copy regOutLen regALen,
   .const regStage dstBase, .const regPaused 0] ++
  wordShiftLeft1Code (basePC + 5) ++ [.copy regALen regSrcB]

@[simp] theorem fastShiftLeft1Code_length {r_A : ℕ} (dstBase basePC : ℕ) :
    (fastShiftLeft1Code (r_A := r_A) dstBase basePC).length = 32 := by
  simp [fastShiftLeft1Code, wordShiftLeft1Code_length]

theorem fastShiftLeft1Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (dstBase basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 32 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (fastShiftLeft1Code dstBase basePC) := by
  refine progAllowed_append (progAllowed_append ?_ ?_) ?_
  · simp [ProgAllowed, InstrAllowed, regKiSaveOut, regOutPtr, regOutLen, regStage, regPaused,
      not_isProtectedCapReg_sys, not_isProtectedCapReg_fR]
  · exact wordShiftLeft1Code_progAllowed (basePC + 5)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, regALen, not_isProtectedCapReg_sys]

theorem fastShiftLeft1Code_progSmallC {r_A dstBase basePC : ℕ}
    (hDst : dstBase < immCapC) (hPC : basePC + 32 < immCapC) :
    ProgSmallC (fastShiftLeft1Code (r_A := r_A) dstBase basePC) := by
  have h0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  refine progSmallC_append (progSmallC_append ?_ (wordShiftLeft1Code_progSmallC (by omega))) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSaveOut, hDst, h0]
  · simp [ProgSmallC, InstrSmallC, regSmall_sys]

theorem fastShiftLeft1Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime dstBase basePC : ℕ} {p : KiProg r_A}
    (hw : 64 ≤ w) (hProg : ProgAt p basePC (fastShiftLeft1Code dstBase basePC))
    (c : KiCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hFitLen1 : Fits w (c.data.regs regALen + 1))
    (hWordsFit : ∀ j < wordsFor w (c.data.regs regALen), c.data.mem (c.data.regs regAPtr + j) < 2 ^ w)
    (hDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ dstBase ∨
      dstBase + (c.data.regs regALen / w + 1) ≤ c.data.regs regAPtr)
    (hFitSrc : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hFitDst : Fits w (dstBase + (c.data.regs regALen / w + 1)))
    (hTime : c.time + 11 * wordsFor w (c.data.regs regALen) + 22 ≤ maxTime) :
    let srcBase := c.data.regs regAPtr; let srcLen := c.data.regs regALen
    let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 32 ∧ c'.data.regs regKiSaveOut = c.data.regs regAOut ∧
      c'.data.regs regALen = srcLen + 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (false :: bs)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + (srcLen / w + 1)) ∧
      c'.time ≤ c.time + 11 * wordsFor w srcLen + 22 ∧
      ∀ rg : KiReg r_A,
        rg ∉ ([regKiSaveOut, regALen, regOutPtr, regOutLen, regStage, regCur, regPaused,
          regSrcB, regTmp1, regTmp2, regTmp3] : List _) →
          c'.data.regs rg = c.data.regs rg := by
  dsimp only
  have hw0 : 0 < w := by omega
  have hDivLe : c.data.regs regALen / w ≤ wordsFor w (c.data.regs regALen) := wordsFor_ge hw0 _
  let pre5 : KiProg r_A := [.copy regKiSaveOut regAOut, .copy regOutPtr regAPtr,
    .copy regOutLen regALen, .const regStage dstBase, .const regPaused 0]
  let post1 : KiProg r_A := [.copy regALen regSrcB]
  unfold fastShiftLeft1Code at hProg
  obtain ⟨h01, hPost0⟩ := ProgAt.split_append hProg
  obtain ⟨hPre, hCore0⟩ := ProgAt.split_append (s₁ := pre5) (s₂ := wordShiftLeft1Code (basePC + 5)) h01
  have hCore : ProgAt p (basePC + 5) (wordShiftLeft1Code (basePC + 5)) := by simpa [pre5] using hCore0
  have hPost : ProgAt p (basePC + 31) post1 := by
    simpa [pre5, post1, wordShiftLeft1Code_length, Nat.add_assoc] using hPost0
  have hOK5 : straightRunOK w pre5 c := by
    kic_simp_regs [pre5]
    exact ⟨trivial, trivial, trivial, lt_of_le_of_lt (Nat.le_add_right _ _) hFitDst,
      Nat.two_pow_pos w, trivial⟩
  let s5 := straightCfgRun pre5 c
  obtain ⟨dS5, hpc5, ht5, hq5⟩ := straight_summary (maxTime := maxTime) (k := 5) rfl c hPre hpc (by omega) hOK5
  change s5.pc = basePC + 5 at hpc5; change s5.time = c.time + 5 at ht5; change s5.queries = c.queries at hq5
  have hm5 : s5.data.mem = c.data.mem := straightCfgRun_mem pre5 c (by simp [pre5, instrNoStore])
  have htc5 : s5.touched = c.touched := straightCfgRun_touched pre5 c (by simp [pre5, instrNoMemOp])
  have hFr5 : ∀ rg : KiReg r_A, rg ∉ ([regKiSaveOut, regOutPtr, regOutLen, regStage, regPaused] : List _) →
      s5.data.regs rg = c.data.regs rg := fun rg hrg => straightCfgRun_reg_frame pre5 c rg (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [pre5, writtenRegs, instrWrittenRegs, hrg])
  have hS5_SO : s5.data.regs regKiSaveOut = c.data.regs regAOut := by kic_simp_regs [s5, pre5]
  have hS5_OP : s5.data.regs regOutPtr = c.data.regs regAPtr := by kic_simp_regs [s5, pre5]
  have hS5_OL : s5.data.regs regOutLen = c.data.regs regALen := by kic_simp_regs [s5, pre5]
  have hS5_St : s5.data.regs regStage = dstBase := by kic_simp_regs [s5, pre5]
  have hS5_Pa : s5.data.regs regPaused = 0 := by kic_simp_regs [s5, pre5]
  obtain ⟨c1, hs1, hpc1, _, hSB1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
    wordShiftLeft1Code_exec (spec := spec) (maxTime := maxTime) (by omega) hCore false s5 hpc5
      ((hFr5 _ (by kic_nm)).trans hZero) ((hFr5 _ (by kic_nm)).trans hOne)
      ((hFr5 _ (by kic_nm)).trans hW) (by simpa using hS5_Pa)
      (by rw [hS5_OL]; exact hFitLen1) (by rw [hm5, hS5_OP, hS5_OL]; exact hWordsFit)
      (by rw [hS5_OP, hS5_OL, hS5_St]; exact hDisj) (by rw [hS5_OP, hS5_OL]; exact hFitSrc)
      (by rw [hS5_St, hS5_OL]; exact hFitDst) (by rw [ht5, hS5_OL]; omega)
  let c2 := straightCfgRun post1 c1
  obtain ⟨dPost, hpc2, ht2, hq2⟩ := straight_summary (maxTime := maxTime) (k := 1) rfl c1 hPost
    (by omega) (by rw [hS5_OL] at ht1; omega) (by simp [post1, straightRunOK, straightStepOK])
  have hm2 : c2.data.mem = c1.data.mem := straightCfgRun_mem post1 c1 (by simp [post1, instrNoStore])
  have htc2 : c2.touched = c1.touched := straightCfgRun_touched post1 c1 (by simp [post1, instrNoMemOp])
  have hFr2 : ∀ rg : KiReg r_A, rg ≠ regALen → c2.data.regs rg = c1.data.regs rg :=
    fun rg hne => straightCfgRun_reg_frame post1 c1 rg (by simp [post1, writtenRegs, instrWrittenRegs, hne])
  refine ⟨c2, ((dS5.ramExec_eq (spec := spec)).trans hs1).trans (dPost.ramExec_eq (spec := spec)),
    by omega,
    (hFr2 _ (by kic_ne)).trans ((hFr1 _ (by kic_nm)).trans hS5_SO),
    by kic_simp_regs [c2, post1, hSB1, hS5_OL],
    by rw [hm2, hMem1, hm5, hS5_OP, hS5_OL, hS5_St],
    hq2.trans (hq1.trans hq5),
    by rw [htc2]; simpa [htc5, hS5_OP, hS5_OL, hS5_St] using hTc1,
    by rw [hS5_OL] at ht1; change c2.time = c1.time + 1 at ht2; omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr2 rg hrg.2.1).trans ((hFr1 rg (by simp [hrg])).trans (hFr5 rg (by simp [hrg])))⟩

private theorem wordShr1_wrap_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC k srcBase srcLen dstBase : ℕ} {p pre : KiProg r_A}
    {Wpre : List (KiReg r_A)}
    (hw : 64 ≤ w) (hLen : pre.length = k)
    (hProg : ProgAt p basePC (pre ++ wordShiftRight1PackCode (basePC + k) ++ [.copy regOutLen regSrcB]))
    (c : KiCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hOKPre : straightRunOK w pre c)
    (hNoStore : pre.all instrNoStore = true) (hNoMem : pre.all instrNoMemOp = true)
    (hFrPre : ∀ rg, rg ∉ Wpre → (straightCfgRun pre c).data.regs rg = c.data.regs rg)
    (hZPre : regZero ∉ Wpre) (hOPre : regOne ∉ Wpre) (hWPre : regW ∉ Wpre)
    (hOP : (straightCfgRun pre c).data.regs regOutPtr = srcBase)
    (hOL : (straightCfgRun pre c).data.regs regOutLen = srcLen)
    (hSt : (straightCfgRun pre c).data.regs regStage = dstBase)
    (hPos : 1 ≤ srcLen) (hFitLen : Fits w srcLen)
    (hWordsFit : ∀ j < wordsFor w srcLen, c.data.mem (srcBase + j) < 2 ^ w)
    (hDisj : srcBase + wordsFor w srcLen ≤ dstBase ∨ dstBase + wordsFor w (srcLen - 1) ≤ srcBase)
    (hFitSrc : Fits w (srcBase + wordsFor w srcLen))
    (hFitDst : Fits w (dstBase + wordsFor w (srcLen - 1)))
    (hTime : c.time + 11 * wordsFor w (srcLen - 1) + (k + 15) ≤ maxTime) :
    let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + (k + 25) ∧ c'.data.regs regOutLen = srcLen - 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (bs.drop 1)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
      c'.time ≤ c.time + 11 * wordsFor w (srcLen - 1) + (k + 15) ∧
      ∀ rg : KiReg r_A, rg ∉ Wpre →
        rg ∉ ([regSrcB, regTmp3, regPaused, regCur, regOutPtr, regOutLen, regTmp1, regTmp2] : List _) →
          c'.data.regs rg = c.data.regs rg := by
  dsimp only
  have hw0 : 0 < w := by omega
  have hDivLe : (srcLen - 1) / w ≤ wordsFor w (srcLen - 1) := wordsFor_ge hw0 _
  let post1 : KiProg r_A := [.copy regOutLen regSrcB]
  obtain ⟨h01, hPost0⟩ := ProgAt.split_append hProg
  obtain ⟨hPre, hCore0⟩ := ProgAt.split_append h01
  have hCore : ProgAt p (basePC + k) (wordShiftRight1PackCode (basePC + k)) := by simpa [hLen] using hCore0
  have hPost : ProgAt p (basePC + k + 24) post1 := by
    simpa [hLen, post1, wordShiftRight1PackCode_length, Nat.add_assoc] using hPost0
  let sK := straightCfgRun pre c
  obtain ⟨dPre, hpcK, htK, hqK⟩ := straight_summary (maxTime := maxTime) hLen c hPre hpc (by omega) hOKPre
  change sK.pc = basePC + k at hpcK; change sK.time = c.time + k at htK; change sK.queries = c.queries at hqK
  change sK.data.regs regOutPtr = srcBase at hOP
  change sK.data.regs regOutLen = srcLen at hOL
  change sK.data.regs regStage = dstBase at hSt
  have hmK : sK.data.mem = c.data.mem := straightCfgRun_mem pre c hNoStore
  have htcK : sK.touched = c.touched := straightCfgRun_touched pre c hNoMem
  obtain ⟨c1, hs1, hpc1, _, hSB1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) (by omega) hCore sK hpcK
      ((hFrPre _ hZPre).trans hZero) ((hFrPre _ hOPre).trans hOne) ((hFrPre _ hWPre).trans hW)
      (by rw [hOL]; exact hPos) (by rw [hOL]; exact hFitLen) (by rw [hmK, hOP, hOL]; exact hWordsFit)
      (by rw [hOP, hOL, hSt]; exact hDisj) (by rw [hOP, hOL]; exact hFitSrc)
      (by rw [hSt, hOL]; exact hFitDst) (by rw [htK, hOL]; omega)
  let c2 := straightCfgRun post1 c1
  obtain ⟨dPost, hpc2, ht2, hq2⟩ := straight_summary (maxTime := maxTime) (k := 1) rfl c1 hPost
    (by omega) (by rw [hOL] at ht1; omega) (by simp [post1, straightRunOK, straightStepOK])
  have hm2 : c2.data.mem = c1.data.mem := straightCfgRun_mem post1 c1 (by simp [post1, instrNoStore])
  have htc2 : c2.touched = c1.touched := straightCfgRun_touched post1 c1 (by simp [post1, instrNoMemOp])
  have hFr2 : ∀ rg : KiReg r_A, rg ≠ regOutLen → c2.data.regs rg = c1.data.regs rg :=
    fun rg hne => straightCfgRun_reg_frame post1 c1 rg (by simp [post1, writtenRegs, instrWrittenRegs, hne])
  refine ⟨c2, ((dPre.ramExec_eq (spec := spec)).trans hs1).trans (dPost.ramExec_eq (spec := spec)),
    by omega, by kic_simp_regs [c2, post1, hSB1, hOL],
    by rw [hm2, hMem1, hmK, hOP, hOL, hSt], hq2.trans (hq1.trans hqK),
    by rw [htc2]; simpa [htcK, hOP, hOL, hSt] using hTc1,
    by rw [hOL] at ht1; change c2.time = c1.time + 1 at ht2; omega,
    fun rg hNotPre hNotCore => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotCore
      exact (hFr2 rg hNotCore.2.2.2.2.2.1).trans
        ((hFr1 rg (by simp [hNotCore])).trans (hFrPre rg hNotPre))⟩

@[expose] def shr1FromRegCode {r_A : ℕ} (basePC : ℕ) : KiProg r_A :=
  [.copy regStage regOutPtr, .copy regOutPtr regAPtr, .copy regOutLen regALen] ++
  wordShiftRight1PackCode (basePC + 3) ++ [.copy regOutLen regSrcB]

@[simp] theorem shr1FromRegCode_length {r_A : ℕ} (basePC : ℕ) :
    (shr1FromRegCode (r_A := r_A) basePC).length = 28 := by
  simp [shr1FromRegCode, wordShiftRight1PackCode_length]

theorem shr1FromRegCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 28 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (shr1FromRegCode basePC) := by
  refine progAllowed_append (progAllowed_append ?_ ?_) ?_
  · simp [ProgAllowed, InstrAllowed, regStage, regOutPtr, regOutLen, not_isProtectedCapReg_sys]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 3)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, regOutLen, not_isProtectedCapReg_sys]

theorem shr1FromRegCode_progSmallC {r_A basePC : ℕ} (hPC : basePC + 28 < immCapC) :
    ProgSmallC (shr1FromRegCode (r_A := r_A) basePC) := by
  refine progSmallC_append (progSmallC_append ?_ (wordShiftRight1PackCode_progSmallC (by omega))) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys]
  · simp [ProgSmallC, InstrSmallC, regSmall_sys]

theorem shr1FromRegCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC : ℕ} {p : KiProg r_A}
    (hw : 64 ≤ w) (hProg : ProgAt p basePC (shr1FromRegCode basePC))
    (c : KiCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hPos : 1 ≤ c.data.regs regALen) (hFitLen : Fits w (c.data.regs regALen))
    (hWordsFit : ∀ j < wordsFor w (c.data.regs regALen), c.data.mem (c.data.regs regAPtr + j) < 2 ^ w)
    (hDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ c.data.regs regOutPtr ∨
      c.data.regs regOutPtr + wordsFor w (c.data.regs regALen - 1) ≤ c.data.regs regAPtr)
    (hFitSrc : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hFitDst : Fits w (c.data.regs regOutPtr + wordsFor w (c.data.regs regALen - 1)))
    (hTime : c.time + 11 * wordsFor w (c.data.regs regALen - 1) + 18 ≤ maxTime) :
    let srcBase := c.data.regs regAPtr; let srcLen := c.data.regs regALen
    let dstBase := c.data.regs regOutPtr; let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.regs regOutLen = srcLen - 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (bs.drop 1)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
      c'.time ≤ c.time + 11 * wordsFor w (srcLen - 1) + 18 ∧
      ∀ rg : KiReg r_A,
        rg ∉ ([regStage, regOutPtr, regOutLen, regCur, regPaused, regSrcB, regTmp1, regTmp2,
          regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  dsimp only
  let pre3 : KiProg r_A := [.copy regStage regOutPtr, .copy regOutPtr regAPtr, .copy regOutLen regALen]
  obtain ⟨c', hs, hpc', hOL, hMem, hq, hTc, ht, hFr⟩ :=
    wordShr1_wrap_exec (spec := spec) (maxTime := maxTime) (pre := pre3) (k := 3)
      (Wpre := [regStage, regOutPtr, regOutLen]) hw rfl hProg c hpc hZero hOne hW
      (by simp [pre3, straightRunOK, straightStepOK]) (by simp [pre3, instrNoStore])
      (by simp [pre3, instrNoMemOp])
      (fun rg hrg => straightCfgRun_reg_frame pre3 c rg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [pre3, writtenRegs, instrWrittenRegs, hrg]))
      (by kic_nm) (by kic_nm) (by kic_nm)
      (by kic_simp_regs [pre3]) (by kic_simp_regs [pre3]) (by kic_simp_regs [pre3])
      hPos hFitLen hWordsFit hDisj hFitSrc hFitDst hTime
  exact ⟨c', hs, hpc', hOL, hMem, hq, hTc, ht, fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact hFr rg (by simp [hrg]) (by simp [hrg])⟩

@[expose] def fastShiftRight1Code {r_A : ℕ} (srcBase basePC : ℕ) : KiProg r_A :=
  [.const regOutPtr srcBase, .copy regStage regKiSaveOut] ++
  wordShiftRight1PackCode (basePC + 2) ++ [.copy regOutLen regSrcB]

@[simp] theorem fastShiftRight1Code_length {r_A : ℕ} (srcBase basePC : ℕ) :
    (fastShiftRight1Code (r_A := r_A) srcBase basePC).length = 27 := by
  simp [fastShiftRight1Code, wordShiftRight1PackCode_length]

theorem fastShiftRight1Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (srcBase basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 27 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (fastShiftRight1Code srcBase basePC) := by
  refine progAllowed_append (progAllowed_append ?_ ?_) ?_
  · simp [ProgAllowed, InstrAllowed, regOutPtr, regStage, not_isProtectedCapReg_sys]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 2)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, regOutLen, not_isProtectedCapReg_sys]

theorem fastShiftRight1Code_progSmallC {r_A srcBase basePC : ℕ}
    (hSrc : srcBase < immCapC) (hPC : basePC + 27 < immCapC) :
    ProgSmallC (fastShiftRight1Code (r_A := r_A) srcBase basePC) := by
  refine progSmallC_append (progSmallC_append ?_ (wordShiftRight1PackCode_progSmallC (by omega))) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSaveOut, hSrc]
  · simp [ProgSmallC, InstrSmallC, regSmall_sys]

theorem fastShiftRight1Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime srcBase basePC : ℕ} {p : KiProg r_A}
    (hw : 64 ≤ w) (hProg : ProgAt p basePC (fastShiftRight1Code srcBase basePC))
    (c : KiCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hPos : 1 ≤ c.data.regs regOutLen) (hFitLen : Fits w (c.data.regs regOutLen))
    (hWordsFit : ∀ j < wordsFor w (c.data.regs regOutLen), c.data.mem (srcBase + j) < 2 ^ w)
    (hDisj : srcBase + wordsFor w (c.data.regs regOutLen) ≤ c.data.regs regKiSaveOut ∨
      c.data.regs regKiSaveOut + wordsFor w (c.data.regs regOutLen - 1) ≤ srcBase)
    (hFitSrc : Fits w (srcBase + wordsFor w (c.data.regs regOutLen)))
    (hFitDst : Fits w (c.data.regs regKiSaveOut + wordsFor w (c.data.regs regOutLen - 1)))
    (hTime : c.time + 11 * wordsFor w (c.data.regs regOutLen - 1) + 17 ≤ maxTime) :
    let srcLen := c.data.regs regOutLen; let dstBase := c.data.regs regKiSaveOut
    let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 27 ∧ c'.data.regs regOutLen = srcLen - 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (bs.drop 1)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
      c'.time ≤ c.time + 11 * wordsFor w (srcLen - 1) + 17 ∧
      ∀ rg : KiReg r_A,
        rg ∉ ([regStage, regOutPtr, regOutLen, regCur, regPaused, regSrcB, regTmp1, regTmp2,
          regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  dsimp only
  let pre2 : KiProg r_A := [.const regOutPtr srcBase, .copy regStage regKiSaveOut]
  obtain ⟨c', hs, hpc', hOL, hMem, hq, hTc, ht, hFr⟩ :=
    wordShr1_wrap_exec (spec := spec) (maxTime := maxTime) (pre := pre2) (k := 2)
      (Wpre := [regOutPtr, regStage]) hw rfl hProg c hpc hZero hOne hW
      (by kic_simp_regs [pre2]; exact ⟨by unfold Fits at hFitSrc ⊢; omega, trivial, trivial⟩)
      (by simp [pre2, instrNoStore]) (by simp [pre2, instrNoMemOp])
      (fun rg hrg => straightCfgRun_reg_frame pre2 c rg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [pre2, writtenRegs, instrWrittenRegs, hrg]))
      (by kic_nm) (by kic_nm) (by kic_nm)
      (by kic_simp_regs [pre2]) (by kic_simp_regs [pre2]) (by kic_simp_regs [pre2])
      hPos hFitLen hWordsFit hDisj hFitSrc hFitDst hTime
  exact ⟨c', hs, hpc', hOL, hMem, hq, hTc, ht, fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact hFr rg (by simp [hrg]) (by simp [hrg])⟩

/-! ## §4. Multi-Block Syntactic `IsQueryBoundP` -/

private theorem constBootHeader_noQuery {r_R r_A w cap0 cap1 cap2 cap3 : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)} (hBoot : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3)) :
    ∀ pc < 6, ∀ ptr len o ol, p[pc]? ≠ some (.query ptr len o ol) := fun pc hpc ptr len o ol hp => by
  have hAt := hBoot pc (by simp; exact hpc); rw [Nat.zero_add] at hAt
  rcases pc with _ | _ | _ | _ | _ | _ | _
  any_goals omega
  all_goals (simp [constBootHeader] at hAt; rw [hp] at hAt; cases hAt)

private theorem mkWellFormedDispatch_const {r_R r_A w cap0 cap1 cap2 cap3 abortPC : ℕ}
    {mode : CapMode} {p : RAMProgram (linkRegs r_R r_A)} {ds : List ℕ}
    (hBoot : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3)) (hGe : ∀ d ∈ ds, 6 ≤ d)
    (hDisj : ds.Pairwise fun a b => a + queryDispatchLen mode ≤ b ∨ b + queryDispatchLen mode ≤ a)
    (hAbVal : ValidCapTarget 6 (queryDispatchLen mode) ds abortPC)
    (hDAt : ∀ d ∈ ds, ProgAt p d (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d))
    (hInert : ∀ pc (hpc : pc < p.length), 6 ≤ pc →
      (∀ d ∈ ds, ¬ (d ≤ pc ∧ pc < d + queryDispatchLen mode)) →
      InstrAllowed (fun rg : Fin (linkRegs r_R r_A) => !isProtectedCapReg rg)
        (ValidCapTarget 6 (queryDispatchLen mode) ds) (p[pc]'hpc)) :
    WellFormedDispatchProg w (2 ^ w - 1) mode p 6
      (ds.map fun d => (d, regALen, regOutLen, abortPC)) :=
  { bootDone_pos := by decide
    no_boot_query := constBootHeader_noQuery hBoot
    boot_step_pc := fun hpc hst => boot_step_pc_const hBoot hpc hst
    blocks_ge := fun _ hmem => by obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hmem; exact hGe d hd
    blocks_disj := by rw [List.map_map]; simpa [Function.comp_def] using hDisj
    blocks_ok := fun _ hmem => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hmem
      exact ⟨hDAt d hd, rfl, sysReg_ne (by decide), sysReg_ne (by decide), rfl,
        by simpa [List.map_map, Function.comp_def] using hAbVal⟩
    inert_outside := fun pc hpc hge hOut => capInertInstr_of_instrAllowed (by
      simpa [List.map_map, Function.comp_def] using hInert pc hpc hge fun d hd =>
        hOut d (List.mem_map.2 ⟨(d, regALen, regOutLen, abortPC), List.mem_map.2 ⟨d, hd, rfl⟩, rfl⟩)) }

private def interleaveDisp {r_R r_A : ℕ} (w abortPC : ℕ) (mode : CapMode) :
    ℕ → RAMProgram (linkRegs r_R r_A) → List (RAMProgram (linkRegs r_R r_A)) → RAMProgram (linkRegs r_R r_A)
  | _, acc, [] => acc
  | base, acc, seg :: rest =>
      interleaveDisp w abortPC mode (base + queryDispatchLen mode + seg.length)
        (acc ++ queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC base ++ seg) rest

private def interleavePCs {r : ℕ} (letD : ℕ) : ℕ → List (RAMProgram r) → List ℕ
  | _, [] => []
  | base, seg :: rest => base :: interleavePCs letD (base + letD + seg.length) rest

private theorem getLastD_mem_cons {α : Type} (x : α) (xs : List α) : xs.getLastD x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih => simp only [List.getLastD_cons]; exact List.mem_cons_of_mem _ (ih y)

private theorem interleaveDisp_props {r_R r_A w abortPC : ℕ} {mode : CapMode} :
    ∀ (rest : List (RAMProgram (linkRegs r_R r_A))) (base : ℕ)
      (acc : RAMProgram (linkRegs r_R r_A)), acc.length = base →
      let p := interleaveDisp w abortPC mode base acc rest
      let ds := interleavePCs (queryDispatchLen mode) base rest
      let endPC := ds.getLastD (base - queryDispatchLen mode) + queryDispatchLen mode
      (∀ d ∈ ds, base ≤ d ∧ ProgAt p d (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d)) ∧
      (ds.Pairwise fun a b => a + queryDispatchLen mode ≤ b ∨ b + queryDispatchLen mode ≤ a) ∧
      (∀ d ∈ ds, d + queryDispatchLen mode ≤ endPC) ∧ ProgAt p 0 acc ∧
      (∀ (tgtOK : ℕ → Prop),
        (∀ s ∈ rest, ProgAllowed (fun rg : Fin (linkRegs r_R r_A) => !isProtectedCapReg rg) tgtOK s) →
        ∀ pc (hpc : pc < p.length), base ≤ pc →
          (∀ d ∈ ds, ¬ (d ≤ pc ∧ pc < d + queryDispatchLen mode)) →
          InstrAllowed (fun rg : Fin (linkRegs r_R r_A) => !isProtectedCapReg rg) tgtOK (p[pc]'hpc))
  | [], base, acc, hAcc => by
      refine ⟨fun _ h => by simp [interleavePCs] at h, List.Pairwise.nil,
        fun _ h => by simp [interleavePCs] at h,
        fun i hi => by rw [interleaveDisp, Nat.zero_add, List.getElem?_eq_getElem hi],
        fun _ _ pc hpc hge _ => by simp [interleaveDisp, hAcc] at hpc; omega⟩
  | seg :: rest, base, acc, hAcc => by
      let letD := queryDispatchLen mode
      let disp := queryDispatchCode (r_R := r_R) (r_A := r_A) w (2 ^ w - 1) mode regALen regOutLen abortPC base
      have hAcc' : (acc ++ disp ++ seg).length = base + letD + seg.length := by
        simp [disp, letD, queryDispatchCode_length, hAcc, Nat.add_assoc]
      obtain ⟨hD, hPair, hEnd, hPAcc', hInert⟩ := interleaveDisp_props rest (base + letD + seg.length) (acc ++ disp ++ seg) hAcc'
      obtain ⟨hPAccDisp, hPSeg0⟩ := ProgAt.split_append hPAcc'
      obtain ⟨hPAcc, hPDisp0⟩ := ProgAt.split_append hPAccDisp
      have hPDisp : ProgAt (interleaveDisp w abortPC mode (base + letD + seg.length) (acc ++ disp ++ seg) rest) base disp := by
        simpa [hAcc] using hPDisp0
      have hPSeg : ProgAt (interleaveDisp w abortPC mode (base + letD + seg.length) (acc ++ disp ++ seg) rest) (base + letD) seg := by
        simpa [disp, letD, queryDispatchCode_length, hAcc] using hPSeg0
      have hLastGe : base + letD ≤ (interleavePCs letD base (seg :: rest)).getLastD (base - letD) + letD := by
        cases rest with
        | nil => simp [interleavePCs]
        | cons s2 r2 =>
            simp only [interleavePCs, List.getLastD_cons]
            have := (hD _ (getLastD_mem_cons _ _)).1; dsimp only [letD] at this ⊢; omega
      refine ⟨fun d hd => ?_, ?_, fun d hd => ?_, hPAcc, fun tgtOK hAll pc hpc hge hOut => ?_⟩
      · simp only [interleavePCs, List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact ⟨le_rfl, hPDisp⟩
        · exact ⟨by have := (hD d hd').1; omega, (hD d hd').2⟩
      · simp only [interleavePCs, List.pairwise_cons]
        exact ⟨fun b hb => Or.inl (by have := (hD b hb).1; omega), hPair⟩
      · simp only [interleavePCs, List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact hLastGe
        · cases rest with
          | nil => simp [interleavePCs] at hd'
          | cons s2 r2 =>
              have hEqL : (interleavePCs letD base (seg :: s2 :: r2)).getLastD (base - letD) =
                  (interleavePCs letD (base + letD + seg.length) (s2 :: r2)).getLastD (base + letD + seg.length - letD) := by
                simp only [interleavePCs, List.getLastD_eq_getLast?, List.getLast?_cons_cons]
                cases (interleavePCs letD (base + letD + seg.length + letD + s2.length) r2).getLast? <;> rfl
              rw [hEqL]; exact hEnd d hd'
      · have hNotBase : ¬ (base ≤ pc ∧ pc < base + letD) := hOut base (by simp [interleavePCs])
        by_cases hlt : pc < base + letD + seg.length
        · exact ProgAt.instrAllowed_of_range hPSeg (hAll seg (by simp)) hpc (by omega) (by omega)
        · exact hInert tgtOK (fun s hs => hAll s (by simp [hs])) pc hpc (by omega)
            fun d hd => hOut d (List.mem_cons_of_mem _ hd)

private theorem interleaved_mkWellFormedDispatch {r_R r_A w cap0 cap1 cap2 cap3 abortPC : ℕ}
    {mode : CapMode} {seg0 : RAMProgram (linkRegs r_R r_A)} {rest : List (RAMProgram (linkRegs r_R r_A))}
    (hAbort : (interleavePCs (queryDispatchLen mode) (6 + seg0.length) rest).getLastD
      (6 + seg0.length - queryDispatchLen mode) + queryDispatchLen mode ≤ abortPC)
    (hAllow0 : ProgAllowed (fun rg : Fin (linkRegs r_R r_A) => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) (interleavePCs (queryDispatchLen mode) (6 + seg0.length) rest)) seg0)
    (hAllowRest : ∀ s ∈ rest, ProgAllowed (fun rg : Fin (linkRegs r_R r_A) => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) (interleavePCs (queryDispatchLen mode) (6 + seg0.length) rest)) s) :
    WellFormedDispatchProg w (2 ^ w - 1) mode
      (interleaveDisp w abortPC mode (6 + seg0.length)
        (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0) rest) 6
      ((interleavePCs (queryDispatchLen mode) (6 + seg0.length) rest).map fun d => (d, regALen, regOutLen, abortPC)) := by
  have hAcc : (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0).length = 6 + seg0.length := by
    simp [constBootHeader]; omega
  obtain ⟨hD, hPair, hEnd, hPAcc, hInert⟩ :=
    interleaveDisp_props (w := w) (abortPC := abortPC) (mode := mode) rest (6 + seg0.length) _ hAcc
  obtain ⟨hBoot, hS0_0⟩ := ProgAt.split_append hPAcc
  have hS0 : ProgAt (interleaveDisp w abortPC mode (6 + seg0.length)
      (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0) rest) 6 seg0 := by
    simpa [constBootHeader] using hS0_0
  exact mkWellFormedDispatch_const hBoot (fun d hd => by have := (hD d hd).1; omega) hPair
    ⟨by cases rest with
        | nil => simp [interleavePCs] at hAbort; omega
        | cons s1 r1 => have := hEnd (6 + seg0.length) (by simp [interleavePCs]); omega,
     fun d hd => by have := hEnd d hd; omega⟩
    (fun d hd => (hD d hd).2)
    (fun pc hpc hge hOut => by
      by_cases hlt : pc < 6 + seg0.length
      · exact ProgAt.instrAllowed_of_range hS0 hAllow0 hpc hge (by omega)
      · exact hInert _ hAllowRest pc hpc (by omega) hOut)

theorem threeBlock_isQueryBoundP_fourSum2 {ι₀ ι₁ ι₂ ι₃ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁) (S₂ : OracleSpec ι₂) (S₃ : OracleSpec ι₃)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec S₀.Domain] [BitCodec S₁.Domain] [BitCodec S₂.Domain] [BitCodec S₃.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec (Σ q : S₂.Domain, S₂.Range q)] [BitCodec (Σ q : S₃.Domain, S₃.Range q)]
    {r_R r_A w cap0 cap1 cap2 cap3 abortPC T : ℕ}
    {seg0 seg1 seg2 seg3 : RAMProgram (linkRegs r_R r_A)}
    (hw : 2 ≤ w) (cls : Fin 4) (dOut : Out) (x : In) :
    let letD := queryDispatchLen .fourSum2
    let d₀ := 6 + seg0.length; let d₁ := d₀ + letD + seg1.length; let d₂ := d₁ + letD + seg2.length
    d₂ + letD ≤ abortPC →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg0 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg1 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg2 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg3 →
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0 ++
      queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen abortPC d₀ ++ seg1 ++
      queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen abortPC d₁ ++ seg2 ++
      queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen abortPC d₂ ++ seg3
    IsQueryBoundP (evalOracleRAM (spec := (S₀ + S₁) + (S₂ + S₃)) w RAMMacros.none p dOut T x)
      (fun t => liftPred (clsPredFourSum2 cls) t = true)
      ((![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls) := by
  intro letD d₀ d₁ d₂ hAb hA0 hA1 hA2 hA3 p
  have hWF := interleaved_mkWellFormedDispatch (w := w) (cap0 := cap0) (cap1 := cap1) (cap2 := cap2)
    (cap3 := cap3) (abortPC := abortPC) (mode := .fourSum2) (seg0 := seg0) (rest := [seg1, seg2, seg3])
    (by simpa [interleavePCs, d₀, d₁, d₂, letD] using hAb) hA0
    (by intro s hs; rcases List.mem_cons.1 hs with rfl | hs; exact hA1
        rcases List.mem_cons.1 hs with rfl | hs; exact hA2
        rcases List.mem_cons.1 hs with rfl | hs; exact hA3; cases hs)
  have hBoot : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3) := by
    have hAll : ProgAt p 0 p := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    exact (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append
      (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append hAll).1).1).1).1).1).1).1
  exact isQueryBoundP_evalOracleRAM_of_wellFormed
    (WellFormedCapProg.mk hWF (bootPrefixOK_const ((S₀ + S₁) + (S₂ + S₃)) w T p ![cap0, cap1, cap2, cap3] cls hBoot)
      (modeSpec_fourSum2 S₀ S₁ S₂ S₃ hw) (by have := cls.isLt; simp [modeNumClasses])) dOut x

theorem twoBlock_isQueryBoundP_twoSum_anySnap {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_R r_A w cap0 cap1 abortPC T : ℕ} {seg0 seg1 seg2 : RAMProgram (linkRegs r_R r_A)}
    (hw : 1 ≤ w) (cls : Fin 2) (snap : RAMSnapshot (linkRegs r_R r_A)) (bs : List Bool) :
    let letD := queryDispatchLen .twoSum
    let d₀ := 6 + seg0.length; let d₁ := d₀ + letD + seg1.length
    d₁ + letD ≤ abortPC →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg0 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg1 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg2 →
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ seg0 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++ seg1 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁ ++ seg2
    IsQueryBoundP (evalRAMPhase (spec := S₀ + S₁) w RAMMacros.none p T snap bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![cap0, cap1, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := by
  intro letD d₀ d₁ hAb hA0 hA1 hA2 p
  have hWF := interleaved_mkWellFormedDispatch (w := w) (cap0 := cap0) (cap1 := cap1) (cap2 := 0)
    (cap3 := 0) (abortPC := abortPC) (mode := .twoSum) (seg0 := seg0) (rest := [seg1, seg2])
    (by simpa [interleavePCs, d₀, d₁, letD] using hAb) hA0
    (by intro s hs; rcases List.mem_cons.1 hs with rfl | hs; exact hA1
        rcases List.mem_cons.1 hs with rfl | hs; exact hA2; cases hs)
  have hBoot : ProgAt p 0 (constBootHeader w cap0 cap1 0 0) := by
    have hAll : ProgAt p 0 p := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    exact (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append
      (ProgAt.split_append (ProgAt.split_append hAll).1).1).1).1).1
  exact isQueryBoundP_evalRAMPhase_of_wellFormed
    (WellFormedCapProg.mk hWF (bootPrefixOK_const (S₀ + S₁) w T p ![cap0, cap1, 0, 0] ⟨cls.val, by omega⟩ hBoot)
      (modeSpec_twoSum S₀ S₁ hw) (by have := cls.isLt; simp [modeNumClasses]; omega)) snap bs

/-! ## §5. `evalPhaseAbort` & `kiRPrimCall_exec` -/

section PhaseAbortAndPrimCall
variable {ιSrc ιOut : Type} {spec_src : OracleSpec.{0, 0} ιSrc} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}

@[expose] def evalPhaseAbort {α β : Type} (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      KiOutComp spec_out ansOut { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (K_abort : KiOutComp spec_out ansOut β)
    (K_done : α → (Fin 4 → ℕ) → KiOutComp spec_out ansOut β)
    (Z : OracleComp (unifSpec + specAnsAt spec_src ansSrc) α) :
    (Fin 4 → ℕ) → KiOutComp spec_out ansOut β :=
  OracleComp.construct (C := fun _ => (Fin 4 → ℕ) → KiOutComp spec_out ansOut β)
    (fun a rCaps => K_done a rCaps)
    (fun t _ rec rCaps => match t with
      | .inl u => (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
          KiOutComp spec_out ansOut (unifSpec.Range u)) >>= fun v => rec v rCaps
      | .inr q => let cls := srcCls q
          if rCaps cls = 0 then K_abort
          else simSrc q >>= fun ans => rec ans (Function.update rCaps cls (rCaps cls - 1))) Z

theorem evalPhaseAbort_pure {α β : Type} (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      KiOutComp spec_out ansOut { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (K_abort : KiOutComp spec_out ansOut β)
    (K_done : α → (Fin 4 → ℕ) → KiOutComp spec_out ansOut β) (a : α) (rCaps : Fin 4 → ℕ) :
    evalPhaseAbort srcCls simSrc K_abort K_done (Pure.pure a) rCaps = K_done a rCaps := rfl

theorem isQueryBoundP_evalPhaseAbort {clsP : Fin 4 → spec_out.Domain → Bool} {α β : Type}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      KiOutComp spec_out ansOut { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (hSimBind : ∀ (q : spec_src.Domain)
        (K : { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a } → KiOutComp spec_out ansOut β)
        (caps : Fin 4 → ℕ), 0 < caps (srcCls q) →
      (∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsP cls) t = true)
        (Function.update caps (srcCls q) (caps (srcCls q) - 1) cls)) →
      ∀ cls, IsQueryBoundP (simSrc q >>= K) (fun t => liftPred (clsP cls) t = true) (caps cls))
    (K_abort : KiOutComp spec_out ansOut β)
    (K_done : α → (Fin 4 → ℕ) → KiOutComp spec_out ansOut β) (extra : Fin 4 → ℕ)
    (hAbortQB : ∀ cls, IsQueryBoundP K_abort (fun t => liftPred (clsP cls) t = true) (extra cls))
    (Z : OracleComp (unifSpec + specAnsAt spec_src ansSrc) α) (rCaps : Fin 4 → ℕ)
    (hDoneQB : ∀ a rCaps', (∀ cls, rCaps' cls ≤ rCaps cls) →
      ∀ cls, IsQueryBoundP (K_done a rCaps') (fun t => liftPred (clsP cls) t = true)
        (rCaps' cls + extra cls)) :
    ∀ cls : Fin 4, IsQueryBoundP (evalPhaseAbort srcCls simSrc K_abort K_done Z rCaps)
      (fun t => liftPred (clsP cls) t = true) (rCaps cls + extra cls) := by
  induction Z using OracleComp.inductionOn generalizing rCaps with
  | pure a => exact hDoneQB a rCaps fun _ => le_rfl
  | query_bind t mx ih =>
      rcases t with u | q
      · intro cls
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt spec_out ansOut).query (.inl u)) >>=
          fun v => evalPhaseAbort srcCls simSrc K_abort K_done (mx v) rCaps) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [liftPred, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v rCaps hDoneQB cls
      · change ∀ cls, IsQueryBoundP (if rCaps (srcCls q) = 0 then K_abort
          else simSrc q >>= fun ans => evalPhaseAbort srcCls simSrc K_abort K_done (mx ans)
            (Function.update rCaps (srcCls q) (rCaps (srcCls q) - 1))) _ _
        split_ifs with h0
        · exact fun cls => isQueryBoundP_mono_nat (hAbortQB cls) (Nat.le_add_left _ _)
        · let rCaps' := Function.update rCaps (srcCls q) (rCaps (srcCls q) - 1)
          have hLe : ∀ cls, rCaps' cls ≤ rCaps cls := fun cls => by
            dsimp [rCaps']; by_cases hc : cls = srcCls q
            · subst hc; rw [Function.update_self]; omega
            · rw [Function.update_of_ne hc]
          refine hSimBind q _ (fun cls => rCaps cls + extra cls) (by omega) fun ans cls => ?_
          have hUpd : Function.update (fun c => rCaps c + extra c) (srcCls q)
              (rCaps (srcCls q) + extra (srcCls q) - 1) cls = rCaps' cls + extra cls := by
            dsimp [rCaps']; by_cases hc : cls = srcCls q
            · subst hc; rw [Function.update_self, Function.update_self]; omega
            · rw [Function.update_of_ne hc, Function.update_of_ne hc]
          rw [hUpd]
          exact ih ans rCaps' (fun a rc hrc => hDoneQB a rc fun c => le_trans (hrc c) (hLe c)) cls

theorem kiRPrimCall_exec {r_A w slotWords maxTime abortPC prePC : ℕ}
    {mode : CapMode} {p : KiProg r_A}
    (G_geom : BankGeom w slotWords) (hNotU : mode ≠ .uncapped) (hCls0 : 0 < modeNumClasses mode)
    (hProgShl : ProgAt p prePC (fastShiftLeft1Code (hubBuf1Addr w) prePC))
    (hProgPrep : ProgAt p (prePC + 32) [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)])
    (hProgDisp : ProgAt p (prePC + 34) (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC (prePC + 34)))
    (hProgShr : ProgAt p (prePC + 34 + queryDispatchLen mode)
      (fastShiftRight1Code (hubBuf2Addr w) (prePC + 34 + queryDispatchLen mode)))
    {q_src : spec_src.Domain} {q_out : spec_out.Domain} {rem : List Bool}
    (hFwdDec : ∀ bs, BitCodec.decode (α := spec_src.Domain) bs = some (q_src, rem) →
      BitCodec.decode (α := spec_out.Domain) (false :: bs) = some (q_out, rem))
    (hTag0 : ∀ v, v < 2 ^ w → v.testBit 0 = false → v.testBit 1 = false → leafBitTag mode 0 v)
    (hCast : spec_out.Range q_out → spec_src.Range q_src)
    (hCastBits : ∀ a : spec_out.Range q_out,
      BitCodec.encode (⟨q_out, a⟩ : Σ q', spec_out.Range q') =
        false :: BitCodec.encode (⟨q_src, hCast a⟩ : Σ q', spec_src.Range q'))
    (c : KiCfg r_A) (hGInv : GlobalStateInv w c) (hpc : c.pc = prePC)
    (hCapPos : 0 < c.data.regs (capReg 0))
    (hInBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hOutBank : c.data.regs regAOut < 12 * bankSz w)
    (hLenFit1 : Fits w (c.data.regs regALen + 1)) (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bankSz w)
    (hDec : BitCodec.decode (α := spec_src.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (q_src, rem))
    (hUnpPrefix : mode = .fourSum2 →
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).head? = some false)
    (hAnsFit : ∀ a : spec_out.Range q_out, ShortAnsAt spec_out ansOut q_out a →
      let outBits := BitCodec.encode (⟨q_src, hCast a⟩ : Σ q', spec_src.Range q')
      Fits w (outBits.length + 1) ∧ wordsFor w (outBits.length + 1) ≤ bankSz w ∧
      c.data.regs regAOut + wordsFor w outBits.length ≤ 12 * bankSz w ∧
      c.time + 12 * wordsFor w (c.data.regs regALen) + 12 * wordsFor w outBits.length + 55 ≤ maxTime)
    (hPreTime : c.time + 12 * wordsFor w (c.data.regs regALen) + 39 ≤ maxTime) :
    ∃ nextC : { a : spec_out.Range q_out // ShortAnsAt spec_out ansOut q_out a } → KiCfg r_A,
      KiSimOut spec_out ansOut w p maxTime c =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inr q_out) :
          KiOutComp spec_out ansOut { a : spec_out.Range q_out // ShortAnsAt spec_out ansOut q_out a }) >>=
          fun ans => KiSimOut spec_out ansOut w p maxTime (nextC ans)) ∧
      ∀ ans : { a : spec_out.Range q_out // ShortAnsAt spec_out ansOut q_out a },
        let bits := BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')
        GlobalStateInv w (nextC ans) ∧ (nextC ans).pc = prePC + 34 + queryDispatchLen mode + 27 ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg : KiReg r_A,
          rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regStage, regCur, regPaused,
            regSrcB, regTmp1, regTmp2, regTmp3, capReg 0] : List _) →
            (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length), (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) → (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).time ≤ c.time + 12 * wordsFor w (c.data.regs regALen) + 12 * wordsFor w bits.length + 55 := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hFitB1 : Fits w (hubBuf1Addr w) := by unfold Fits hubBuf1Addr; omega
  have hFitB2 : Fits w (hubBuf2Addr w) := by unfold Fits hubBuf2Addr; omega
  have hWfSucc : c.data.regs regALen / w + 1 = wordsFor w (c.data.regs regALen + 1) := (wordsFor_succ hw0 _).symm
  have hWfSuccLe : wordsFor w (c.data.regs regALen + 1) ≤ wordsFor w (c.data.regs regALen) + 1 := by
    rw [wordsFor_succ hw0]; have := wordsFor_ge hw0 (c.data.regs regALen); omega
  obtain ⟨c₁, hs1, hpc1, hSO1, hAL1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
    fastShiftLeft1Code_exec (spec := spec_out) (maxTime := maxTime) hw64 hProgShl c hpc
      hGInv.hZero hGInv.hOne hGInv.hW hLenFit1 (fun _ _ => hGInv.hMemFits _)
      (Or.inl (by unfold hubBuf1Addr; exact hInBank)) (by unfold Fits; omega) (by unfold Fits hubBuf1Addr; omega) (by omega)
  let prep : KiProg r_A := [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)]
  let c₃ := straightCfgRun prep c₁
  obtain ⟨dPrep, hpc3, ht3, hq3⟩ := straight_summary (maxTime := maxTime) (k := 2) rfl c₁ hProgPrep hpc1 (by omega) ⟨hFitB1, hFitB2, trivial⟩
  change c₃.pc = prePC + 34 at hpc3; change c₃.time = c₁.time + 2 at ht3; change c₃.queries = c₁.queries at hq3
  have hm3 : c₃.data.mem = c₁.data.mem := straightCfgRun_mem prep c₁ (by simp [prep, instrNoStore])
  have htc3 : c₃.touched = c₁.touched := straightCfgRun_touched prep c₁ (by simp [prep, instrNoMemOp])
  have hFr3 : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c₃.data.regs rg = c₁.data.regs rg :=
    fun rg h1 h2 => straightCfgRun_reg_frame prep c₁ rg (by simp [prep, writtenRegs, instrWrittenRegs, h1, h2])
  have hC3MemFits : ∀ a, c₃.data.mem a < 2 ^ w := fun a => by rw [hm3, hMem1]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a
  have hC3Unp : unpackWords w c₃.data.mem (hubBuf1Addr w) (c.data.regs regALen + 1) =
      false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) := by
    rw [hm3, hMem1, ← show (false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).length = c.data.regs regALen + 1 by
      rw [List.length_cons, unpackWords_length hw0], unpackWords_writeWords_packBits hw0]
  have hC3Bit0 : (c₃.data.mem (hubBuf1Addr w)).testBit 0 = false := by
    have hG := unpackWords_getElem hw0 c₃.data.mem (hubBuf1Addr w) (c.data.regs regALen + 1) 0 (by omega)
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod] at hG; rw [← hG]; simp [hC3Unp]
  have hC3Tag : leafBitTag mode 0 (c₃.data.mem (hubBuf1Addr w)) := by
    by_cases hM : mode = .fourSum2
    · have hHd := hUnpPrefix hM
      cases hU : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) with
      | nil => rw [hU] at hHd; simp at hHd
      | cons b0 tl =>
          rw [hU] at hHd; simp only [List.head?_cons, Option.some.injEq] at hHd; subst hHd
          have hLenPos : 1 ≤ c.data.regs regALen := by
            have := congrArg List.length hU; rw [unpackWords_length hw0] at this; simp at this; omega
          have hBit1 : (c₃.data.mem (hubBuf1Addr w)).testBit 1 = false := by
            have hG := unpackWords_getElem hw0 c₃.data.mem (hubBuf1Addr w) (c.data.regs regALen + 1) 1 (by omega)
            simp only [Nat.div_eq_of_lt (by omega : 1 < w), Nat.add_zero,
              Nat.mod_eq_of_lt (by omega : 1 < w)] at hG
            rw [← hG]; simp [hC3Unp, hU]
          exact hTag0 _ (hC3MemFits _) hC3Bit0 hBit1
    · rcases mode with _ | _ | _ | _ | _ <;> first | exact absurd rfl hNotU | exact absurd rfl hM | trivial
  have hFr31 : ∀ rg : KiReg r_A, rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen,
      regStage, regCur, regPaused, regSrcB, regTmp1, regTmp2, regTmp3] : List _) →
      c₃.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFr3 rg hrg.2.2.2.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.2.2.2.1).trans (hFr1 rg (by simp [hrg]))
  have hC3T1 : c₃.data.regs regTmp1 = hubBuf1Addr w := by kic_simp_regs [c₃, prep]
  have hC3T2 : c₃.data.regs regTmp2 = hubBuf2Addr w := by kic_simp_regs [c₃, prep]
  have hC3AL : c₃.data.regs regALen = c.data.regs regALen + 1 := (hFr3 _ (by kic_ne) (by kic_ne)).trans hAL1
  have hC3SO : c₃.data.regs regKiSaveOut = c.data.regs regAOut := (hFr3 _ (by kic_ne) (by kic_ne)).trans hSO1
  have hC3Z : c₃.data.regs regZero = 0 := (hFr31 _ (by kic_nm)).trans hGInv.hZero
  have hC3O : c₃.data.regs regOne = 1 := (hFr31 _ (by kic_nm)).trans hGInv.hOne
  have hC3Cap : c₃.data.regs (capReg 0) = c.data.regs (capReg 0) := hFr31 _ (by kic_nm)
  obtain ⟨c4Fn, hSimD, hOutD⟩ :=
    queryDispatch_exec_short (spec := spec_out) (maxTime := maxTime) (ansBudget := ansOut) (clsL := 0)
      hw2 hNotU hCls0 hProgDisp c₃ hpc3 hC3Z hC3O (by rw [hC3Cap]; exact hCapPos)
      (by rw [hC3Cap]; exact hGInv.hCapsFit 0) (by rw [hC3AL]; exact hLenFit1)
      (by rw [hC3T1, hC3AL]; unfold Fits hubBuf1Addr; omega) (by rw [hC3T1]; exact hC3MemFits _)
      (by rw [hC3T1]; exact hC3Tag) (by rw [hC3T1, hC3AL, hC3Unp]; exact hFwdDec _ hDec)
      (fun ans => by
        obtain ⟨hF1, hBuf1, _, hTm⟩ := hAnsFit ans.1 ans.2
        have hCLen : (BitCodec.encode (⟨q_out, ans.1⟩ : Σ q', spec_out.Range q')).length =
            (BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')).length + 1 := by rw [hCastBits ans.1, List.length_cons]
        have hPackLe : (packBits w (BitCodec.encode (⟨q_out, ans.1⟩ : Σ q', spec_out.Range q'))).length ≤
            wordsFor w (BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')).length + 1 := by
          rw [packBits_length hw0, hCLen, wordsFor_succ hw0]
          have := wordsFor_ge hw0 (BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')).length; omega
        exact ⟨by rw [hCLen]; exact hF1, by rw [hC3T2, packBits_length hw0, hCLen]; unfold Fits hubBuf2Addr; omega,
          by rw [hC3AL]; omega⟩)
      (by rw [hC3AL]; omega)
  have hStep4 : ∀ ans : { a : spec_out.Range q_out // ShortAnsAt spec_out ansOut q_out a },
      let bits := BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')
      ∃ c5 : KiCfg r_A, ramExec (spec := spec_out) w p maxTime (c4Fn ans) = ramExec (spec := spec_out) w p maxTime c5 ∧
        GlobalStateInv w c5 ∧ c5.pc = prePC + 34 + queryDispatchLen mode + 27 ∧
        c5.data.regs regOutLen = bits.length ∧ c5.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg, rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regStage, regCur,
          regPaused, regSrcB, regTmp1, regTmp2, regTmp3, capReg 0] : List _) →
          c5.data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length), c5.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) → c5.data.mem a = c.data.mem a) ∧
        c5.queries = c.queries + 1 ∧
        c5.time ≤ c.time + 12 * wordsFor w (c.data.regs regALen) + 12 * wordsFor w bits.length + 55 := fun ans => by
    set bits := BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')
    obtain ⟨hF1, hBuf1, hOutEnd, hTm⟩ := hAnsFit ans.1 ans.2
    obtain ⟨hpc4, hOL4, hCap4, hFr4, hMem4, hq4, hTc4, ht4⟩ := hOutD ans
    have hFr40 : ∀ rg, rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regStage,
        regCur, regPaused, regSrcB, regTmp1, regTmp2, regTmp3, capReg 0] : List _) →
        (c4Fn ans).data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr4 rg (by simp [hrg])).trans (hFr31 rg (by simp [hrg]))
    have hBitsOut : BitCodec.encode (⟨q_out, ans.1⟩ : Σ q', spec_out.Range q') = false :: bits := hCastBits ans.1
    have hOL4' : (c4Fn ans).data.regs regOutLen = bits.length + 1 := by rw [hOL4, hBitsOut, List.length_cons]
    have hC4MemFits : ∀ a, (c4Fn ans).data.mem a < 2 ^ w := fun a => by rw [hMem4]; exact writeWords_packBits_lt hC3MemFits _ _ a
    have hC4SO : (c4Fn ans).data.regs regKiSaveOut = c.data.regs regAOut :=
      (hFr4 _ (by kic_nm)).trans hC3SO
    have hPackOutLe : (packBits w (BitCodec.encode (⟨q_out, ans.1⟩ : Σ q', spec_out.Range q'))).length ≤ wordsFor w bits.length + 1 := by
      rw [packBits_length hw0, hBitsOut, List.length_cons, wordsFor_succ hw0]; have := wordsFor_ge hw0 bits.length; omega
    have hWfBitsLe : wordsFor w bits.length ≤ wordsFor w (bits.length + 1) := wordsFor_mono w (Nat.le_succ _)
    obtain ⟨c5, hs5, hpc5, hOL5, hMem5, hq5, hTc5, ht5, hFr5⟩ :=
      fastShiftRight1Code_exec (spec := spec_out) (maxTime := maxTime) hw64 hProgShr (c4Fn ans) hpc4
        ((hFr40 _ (by kic_nm)).trans hGInv.hZero)
        ((hFr40 _ (by kic_nm)).trans hGInv.hOne)
        ((hFr40 _ (by kic_nm)).trans hGInv.hW)
        (by rw [hOL4']; omega) (by rw [hOL4']; exact hF1) (fun _ _ => hC4MemFits _)
        (Or.inr (by rw [hC4SO, hOL4', Nat.add_sub_cancel]; dsimp only [bits, hubBuf2Addr]; omega))
        (by rw [hOL4']; unfold Fits; dsimp only [bits, hubBuf2Addr]; omega)
        (by rw [hC4SO, hOL4', Nat.add_sub_cancel]; unfold Fits; dsimp only [bits]; omega)
        (by rw [hOL4', Nat.add_sub_cancel]; rw [hC3AL] at ht4; dsimp only [bits] at hPackOutLe hWfBitsLe ⊢; omega)
    have hUnp4 : unpackWords w (c4Fn ans).data.mem (hubBuf2Addr w) (bits.length + 1) = false :: bits := by
      rw [hMem4, hC3T2, hBitsOut, ← show (false :: bits).length = bits.length + 1 from rfl, unpackWords_writeWords_packBits hw0]
    have hMem5Eq : c5.data.mem = writeWords (c4Fn ans).data.mem (c.data.regs regAOut) (packBits w bits) := by
      rw [hMem5, hC4SO, hOL4', hUnp4]; rfl
    have hFrAll : ∀ rg, rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regStage,
        regCur, regPaused, regSrcB, regTmp1, regTmp2, regTmp3, capReg 0] : List _) →
        c5.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr5 rg (by simp [hrg])).trans (hFr40 rg (by simp [hrg]))
    have hCap5 : c5.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 := by
      rw [hFr5 (capReg 0) (by kic_nm), hCap4, hC3Cap]
    have hG5 : GlobalStateInv w c5 := mkGInv_frame hGInv hFrAll (by kic_nm) (by kic_nm) (by kic_nm)
      (fun cls => by
        by_cases h0 : cls = 0
        · subst h0; rw [hCap5]; have := hGInv.hCapsFit 0; unfold Fits at this ⊢; omega
        · rw [hFrAll (capReg cls) (reg_not_mem_of_val (by have : cls.val ≠ 0 := fun h => h0 (Fin.ext h); kic_reg_val))]
          exact hGInv.hCapsFit cls)
      (fun a => by rw [hMem5Eq]; exact writeWords_packBits_lt hC4MemFits _ _ a)
      (fun a ha => by
        have ha' := hTc5 ha; rw [hC4SO, hOL4', Nat.add_sub_cancel] at ha'
        simp only [Finset.mem_union, Finset.mem_Ico] at ha'
        rcases ha' with (ha4 | ⟨_, hHi⟩) | ⟨_, hHi⟩
        · have ha4' := hTc4 ha4; rw [hC3T1, hC3T2, hC3AL] at ha4'
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha4'
          rcases ha4' with ((rfl | ha3) | ⟨_, hHi⟩) | ⟨_, hHi⟩
          · unfold hubBuf1Addr; omega
          · rw [htc3] at ha3; have ha1' := hTc1 ha3; simp only [Finset.mem_union, Finset.mem_Ico] at ha1'
            rcases ha1' with (haC | ⟨_, _⟩) | ⟨_, hHi⟩
            · exact hGInv.hTouched a haC
            · omega
            · unfold hubBuf1Addr at hHi; omega
          · unfold hubBuf1Addr at hHi; omega
          · rw [packBits_length hw0, hBitsOut, List.length_cons] at hHi; dsimp only [bits, hubBuf2Addr] at hHi; omega
        · dsimp only [bits, hubBuf2Addr] at hHi; omega
        · dsimp only [bits] at hHi; omega)
    refine ⟨c5, hs5, hG5, hpc5, by rw [hOL5, hOL4', Nat.add_sub_cancel], hCap5, hFrAll,
      fun j hj => by rw [hMem5Eq]; exact writeWords_in _ _ _ j hj,
      fun a hOutH hOutA => by
        rw [hMem5Eq, writeWords_out _ _ _ a hOutA, hMem4, hC3T2,
          writeWords_out _ _ _ a (by rw [packBits_length hw0, hBitsOut, List.length_cons]
                                     rcases hOutH with h | h <;> [left; right] <;> (dsimp only [bits, hubBuf1Addr, hubBuf2Addr] at h ⊢; omega)),
          hm3, hMem1, writeWords_out _ _ _ a (by rw [packBits_length hw0, List.length_cons, unpackWords_length hw0]
                                                 rcases hOutH with h | h <;> [left; right] <;> (dsimp only [bits, hubBuf1Addr, hubBuf2Addr] at h ⊢; omega))],
      by rw [hq5, hq4, hq3, hq1],
      by rw [hOL4', Nat.add_sub_cancel] at ht5; rw [hC3AL] at ht4; dsimp only [bits] at hPackOutLe hWfBitsLe ht5 ⊢; omega⟩
  refine ⟨fun ans => (hStep4 ans).choose, ?_, fun ans => (hStep4 ans).choose_spec.2⟩
  dsimp only [KiSimOut]; rw [hs1, dPrep.ramExec_eq (spec := spec_out), hSimD]
  exact bind_congr fun ans => congrArg (simulateQ (restrictAnsAt (spec := spec_out) ansOut)) (hStep4 ans).choose_spec.1

end PhaseAbortAndPrimCall

@[simp] theorem relocCallUnit2_regBank_length {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) (embStage j hr₀) regBank bankBase bankSize basePC qCallPC
      exitPC faultPC p₀).length = stageUnitLen2 r_A j hr₀ p₀ := by
  rw [stageUnitLen2_def]; dsimp only [relocCallUnit2]
  simp only [List.length_append, compileCallBodyAux2_length, compileCallQStubsAux_length, compileCallHStubsAux_length]
  have hBT := binTreeAux_length_of_eq_len (r := linkRegs rChain r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p₀).length)
    0 (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p₀).length + 5 * (advHaltSitesAux 0 p₀).length)
    0 (0 + (p₀.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p₀).length + 5 * (advHaltSitesAux 0 p₀).length)
    (callDispLeaves2 (embStage j hr₀) basePC p₀ (advQuerySitesAux 0 p₀))
    (callDispLeaves2 (embStage j hr₀) 0 p₀ (advQuerySitesAux 0 p₀))
    (by simp [callDispLeaves2])
  omega

theorem applyConsts_eq_of_not_mem_fst {r : ℕ} (regs : Fin r → ℕ)
    (pairs : List (Fin r × ℕ)) (rg : Fin r) (h : rg ∉ pairs.map Prod.fst) :
    applyConsts regs pairs rg = regs rg :=
  applyConsts_eq_of_not_mem regs pairs rg fun kv hkv heq => h (List.mem_map.2 ⟨kv, hkv, heq.symm⟩)

theorem shortAnsAt_keyInd_of_enc {S : Setup} {n : ℕ} {kq : KeyIndQuery S} {bs : List Bool}
    (hLen : bs.length ≤ n) (hEnc : bs = BitCodec.encode ((keyIndGame S).decR kq bs)) :
    ShortAnsAt (keyIndSpec S) (fun _ => n) kq ((keyIndGame S).decR kq bs) := by
  unfold ShortAnsAt
  change (BitCodec.encode kq ++ BitCodec.encode ((keyIndGame S).decR kq bs)).length ≤ (BitCodec.encode kq).length + n
  rw [List.length_append, ← hEnc]; exact Nat.add_le_add_left hLen _

end SharedGadgets

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon
