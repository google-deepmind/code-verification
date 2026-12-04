/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import FlatHybMPrimEnv, flatRShift, flatCtrl, flatSlot, fc*, flatHybCallCode appear in public definitions and signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Shared Bank-`0..3` Prologue & Stage-2 Coroutine Gadgets (`FlatSessionPrologueGadgets`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Modular Bank-`0..3` building blocks shared by both `FlatSessionPrologueModel`
(`A → R_pref → Session`) and `FlatSessionPrologueCli` (`A → R_adapt → R_pref → Session`):

1. `flatAdvQBridgeCode` (`56` instrs): Bank-`0` adversary query bridge saving `qBits` to
   `flatSlot 0` and loading `dstBank` via `ramLoadAtBankCode`.
2. `flatAdvQRetCode` (`52` instrs): Bank-`0` adversary answer bridge concatenating
   `flatSlot 0 ++ (regAPtr, regALen)` into `fcAdvSaveOut` and jumping to `advDispPC`.
3. `flatAdvHaltCode` (`12` instrs): bool extraction + fuel-zero fallback + `loadBoolAtBankCode`.
4. `flatPreExitCode` (`64` instrs): `R_pref.handlePreP` output tag splitter (`true :: chBits`
   pause into `flatSlot 3` → `extractCtxPC`; `false :: respBits` continue into `flatSlot 3` →
   `contPC`).
5. `flatR2SessBridgeCode` (`60` instrs) & `flatR2SessRetCode` (`51` instrs): Stage-2 `R_pref`
   `MPrimGA`/`SessGA` tag router and `concatPackToACode` return bridge via `flatSlot 1`.
6. `flatR1GameQCode` (`87` instrs) & `flatR1GameRetCode` (`59` instrs): CLI `R_adapt` `G₁`
   query bridge (`flatSlot 2` + `flatSlot 4`) and 3-phase `idxTableCode` resume return.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMInstr RAMProgram RAMSnapshot
  ShortAnsAt decodeOrDefault natFieldBits packBits ramInstrBits ramLoad unpackWords wordsFor
  writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (StreamAppendRegs capReg capReg_ne_fA
  capReg_ne_fR capReg_ne_sys concatPackToACode concatPackToACode_exec concatPackToACode_length
  exec_bin exec_branch_eq_false exec_branch_eq_true exec_const exec_copy exec_jump exec_load
  fA fR isProtectedCapReg linkRegs packBits_length packBits_mem_lt packBits_nil ramLoadAtBankCode
  ramLoadAtBankCode_exec ramLoadAtBankCode_length regALen regAOut regAPtr regBank regCur regOne
  regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  streamAppendCode streamAppendCode_exec streamAppendCode_length sysReg sysReg_ne sysReg_ne_fA
  sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length wordsFor_le_self
  wordsFor_mono wordsFor_succ writeWords_cons writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed
  concatPackToACode_progAllowed progAllowed_append ramLoadAtBankCode_progAllowed
  streamAppendCode_progAllowed unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed idxTableCode
  idxTableCode_exec idxTableCode_length idxTableCode_progAllowed loadBoolAtBankCode
  loadBoolAtBankCode_exec loadBoolAtBankCode_length loadBoolAtBankCode_progAllowed
  wordShiftRight1PackCode wordShiftRight1PackCode_exec wordShiftRight1PackCode_length
  wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  IsSavedAbove IsSavedMemAbove ProgSmallC bankSz concatPackToACode_progSmallC
  extractBoolBitCode_progSmallC idxTableCode_progSmallC immCapC isSavedAbove_ne_fA
  isSavedAbove_ne_sys_work loadBoolAtBankCode_progSmallC progSmallC_append rChain
  ramLoadAtBankCode_progSmallC slotBase streamAppendCode_progSmallC wordShiftRight1PackCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (upGQSlot)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (fcAdvSaveOut
  fcAdvSaveQLen fcAdvSaveRet fcBit1 fcBit2 fcFuel1A fcFuel1P fcFuel2P fcPaused fcR1SaveOut
  fcR1SavePh fcR1SaveQLen fcR1SaveRet fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl
  flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatRShift flatSlot flatSlot_end_le_four_bank
  flatSlot_ge_three_bank flatSlot_lt_immCapC regSmall_flatCtrl)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery straightCfgRun
  straightCfgRun_dnq straightCfgRun_dnq_branch_eq straightCfgRun_dnq_jump straightCfgRun_mem
  straightCfgRun_pc straightCfgRun_queries straightCfgRun_reg_frame straightCfgRun_time
  straightCfgRun_touched straightCfgStep straightRunOK straightStepOK writtenRegs
  instrWrittenRegs)

/-! ## §0. Shared Private Stepping, Frame & Invariant Helpers -/

section SharedHelpers

private abbrev FG (r_A : ℕ) := Fin (linkRegs rChain (flatRShift + r_A))

private theorem capReg_ne_of_ne_sys {r_A : ℕ} {rg : FG r_A}
    (h : ∀ k hk, rg ≠ sysReg k hk) (cls : Fin 4) : capReg cls ≠ rg := by
  fin_cases cls <;> exact (h _ (by decide)).symm

private abbrev NotCore {r_A : ℕ} (rg : FG r_A) : Prop :=
  rg ≠ regZero ∧ rg ≠ regOne ∧ rg ≠ regW ∧ ∀ cls : Fin 4, rg ≠ capReg cls

private theorem notCore_sys {r_A k : ℕ} {hk : k < 22}
    (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) :
    NotCore (r_A := r_A) (sysReg k hk) :=
  ⟨sysReg_ne h.1, sysReg_ne h.2.1, sysReg_ne h.2.2.1,
    fun cls => by fin_cases cls <;> exact sysReg_ne (hb := by decide) (by omega)⟩

private theorem notCore_of_ne_sys {r_A : ℕ} {rg : FG r_A}
    (h : ∀ k hk, rg ≠ sysReg k hk) : NotCore rg :=
  ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide),
    fun cls => (capReg_ne_of_ne_sys h cls).symm⟩

private theorem notCore_flatCtrl {r_A k : ℕ} (hk : k < 32) :
    NotCore (r_A := r_A) (flatCtrl k hk) :=
  notCore_of_ne_sys fun j hj => flatCtrl_ne_sys k hk j hj

private theorem mkGlobalStateInv_of_frame {r_A w : ℕ}
    {c c' : RAMCfg (linkRegs rChain (flatRShift + r_A))} {W : List (FG r_A)}
    (hGInv : GlobalStateInv w c)
    (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hNotW : ∀ rg ∈ W, NotCore rg)
    (hMemFits : ∀ a, c'.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  { hZero := (hFr regZero fun h => (hNotW _ h).1 rfl).trans hGInv.hZero
    hOne := (hFr regOne fun h => (hNotW _ h).2.1 rfl).trans hGInv.hOne
    hW := (hFr regW fun h => (hNotW _ h).2.2.1 rfl).trans hGInv.hW
    hMemFits := hMemFits
    hTouched := hTouched
    hCapsFit := fun cls => by
      rw [hFr (capReg cls) fun h => (hNotW _ h).2.2.2 cls rfl]; exact hGInv.hCapsFit cls }

private theorem writeWords_cons_packBits_lt {w dst head : ℕ} {mem : ℕ → ℕ} {bs : List Bool}
    (hMem : ∀ a, mem a < 2 ^ w) (hHead : Fits w head) (a : ℕ) :
    writeWords mem dst (head :: packBits w bs) a < 2 ^ w := by
  rw [writeWords_cons]
  exact writeWords_packBits_lt (fun x => by
    by_cases hx : x = dst
    · subst hx; rw [Function.update_self]; exact hHead
    · rw [Function.update_of_ne hx]; exact hMem x) _ _ a

private theorem bit0_of_unpackWords_cons {w addr len : ℕ} {mem : ℕ → ℕ} {b : Bool} {tl : List Bool}
    (hw : 0 < w) (h : unpackWords w mem addr len = b :: tl) :
    mem addr % 2 = if b then 1 else 0 := by
  have hLen : len = tl.length + 1 := by
    have := unpackWords_length hw mem addr len; rw [h] at this; simp at this; omega
  have h0 := congrArg (fun l => l[0]?) h
  rw [List.getElem?_eq_getElem (by rw [unpackWords_length hw]; omega),
    unpackWords_getElem hw mem addr len 0 (by omega)] at h0
  simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
  cases b <;> simp at h0 ⊢ <;> omega

private theorem isProt_flatCtrl {r_A k : ℕ} (hk : k < 32) :
    isProtectedCapReg (r_R := rChain) (r_A := flatRShift + r_A) (flatCtrl k hk) = false := by
  simp [isProtectedCapReg, flatCtrl_ne_sys k hk]
private theorem isProt_regBank {r_A : ℕ} : isProtectedCapReg (regBank (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regStage {r_A : ℕ} : isProtectedCapReg (regStage (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regAPtr {r_A : ℕ} : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regALen {r_A : ℕ} : isProtectedCapReg (regALen (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regAOut {r_A : ℕ} : isProtectedCapReg (regAOut (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regRetIdx {r_A : ℕ} : isProtectedCapReg (regRetIdx (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regOutPtr {r_A : ℕ} : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regOutLen {r_A : ℕ} : isProtectedCapReg (regOutLen (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regTmp1 {r_A : ℕ} : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
private theorem isProt_regSrcB {r_A : ℕ} : isProtectedCapReg (regSrcB (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl

private theorem flatSAR {r_A : ℕ} :
    StreamAppendRegs (r := linkRegs rChain (flatRShift + r_A))
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 := by
  refine ⟨by simp [sysReg_ne], ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysReg_ne]

/-- Shared `24`-instruction save-to-slot step:
`[.const regOutPtr saveSlot, .const regSrcB 0] ++ streamAppendCode ... (basePC + 2)`. -/
private theorem step_streamToSlot {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC saveSlot : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hw0 : 0 < w)
    (hProg : ProgAt p basePC
      ([.const regOutPtr saveSlot, .const regSrcB 0] ++
        streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
          regCur regTmp1 regTmp2 regTmp3 (basePC + 2)))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ saveSlot)
    (hFitLen : Fits w (c.data.regs regALen))
    (hFitSrcEnd : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hFitDstEnd : Fits w (saveSlot + wordsFor w (c.data.regs regALen)))
    (hTime : c.time + (21 * c.data.regs regALen + 4) ≤ maxTime) :
    let bits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 24 ∧
      c'.data.regs regOutPtr = saveSlot ∧
      c'.data.mem = writeWords c.data.mem saveSlot (packBits w bits) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico saveSlot (saveSlot + wordsFor w (c.data.regs regALen)) ∧
      c'.time ≤ c.time + (21 * c.data.regs regALen + 4) ∧
      ∀ rg : FG r_A, rg ∉ ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  have hFitSlot : Fits w saveSlot := by unfold Fits at hFitDstEnd ⊢; omega
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr saveSlot, .const regSrcB 0]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨hFitSlot, Nat.two_pow_pos w, trivial⟩
  let s2 := straightCfgRun pre c
  have hS2_pc : s2.pc = basePC + 2 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have hS2_t : s2.time = c.time + 2 := straightCfgRun_time pre c rfl
  have hS2_m : s2.data.mem = c.data.mem := straightCfgRun_mem pre c rfl
  have hS2_q : s2.queries = c.queries := straightCfgRun_queries pre c
  have hS2_tc : s2.touched = c.touched := straightCfgRun_touched pre c rfl
  have hS2_fr : ∀ rg : FG r_A, rg ≠ regOutPtr → rg ≠ regSrcB → s2.data.regs rg = c.data.regs rg :=
    fun rg h1' h2' => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, h1', h2'])
  have hS2_OP : s2.data.regs regOutPtr = saveSlot := by
    simp [s2, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regSrcB)]
  have hS2_SB : s2.data.regs regSrcB = 0 := by simp [s2, pre, straightCfgRun, straightCfgStep, RAMData.set]
  have hS2_AP : s2.data.regs regAPtr = c.data.regs regAPtr := hS2_fr regAPtr (sysReg_ne (by decide)) (sysReg_ne (by decide))
  have hS2_AL : s2.data.regs regALen = c.data.regs regALen := hS2_fr regALen (sysReg_ne (by decide)) (sysReg_ne (by decide))
  obtain ⟨c', eSA, hpc', _, hmem', hq', htc', ht', hFr'⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime) hw0 flatSAR hP1 c.data.mem [] s2 hS2_pc
      ((hS2_fr regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ)
      ((hS2_fr regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans h1)
      ((hS2_fr regW (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hW)
      hS2_SB (by rw [hS2_m, packBits_nil, writeWords_nil])
      (by rw [hS2_OP, hS2_AP, hS2_AL]; left; exact hDisj)
      (by rw [hS2_AL]; exact hFitLen)
      (by rw [hS2_AP, hS2_AL]; exact hFitSrcEnd)
      (by rw [hS2_AL]; simpa using hFitLen)
      (by rw [hS2_OP, hS2_AL]; simpa using hFitDstEnd)
      (by rw [hS2_AL, hS2_t]; omega)
  rw [hS2_AP, hS2_AL, hS2_OP] at hmem' htc'
  rw [hS2_AL, hS2_t] at ht'
  rw [hS2_q] at hq'
  rw [hS2_tc] at htc'
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmem' htc'
  refine ⟨c', (dPre.ramExec_eq (spec := spec)).trans eSA, by omega,
    (hFr' regOutPtr (by simp [sysReg_ne])).trans hS2_OP, hmem', hq', htc', by omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nOP, nSB, nCu, nT1, nT2, nT3⟩
      exact (hFr' rg (by simp [nSB, nCu, nT1, nT2, nT3])).trans (hS2_fr rg nOP nSB)⟩

/-- Shared `27`-instruction shift-right-1 slot step:
`[.const regOutPtr srcSlot, .copy regOutLen lenReg, .const regStage dstSlot] ++ wordShiftRight1PackCode (basePC + 3)`. -/
private theorem step_shiftSlot {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC srcSlot dstSlot : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (lenReg : FG r_A) (hLenNeOP : lenReg ≠ regOutPtr)
    (hw2 : 2 ≤ w)
    (hProg : ProgAt p basePC
      ([.const regOutPtr srcSlot, .copy regOutLen lenReg, .const regStage dstSlot] ++
        wordShiftRight1PackCode (basePC + 3)))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hLenPos : 0 < c.data.regs lenReg) (hFitLen : Fits w (c.data.regs lenReg))
    (hDisj : srcSlot + wordsFor w (c.data.regs lenReg) ≤ dstSlot)
    (hFitSrcEnd : Fits w (srcSlot + wordsFor w (c.data.regs lenReg)))
    (hFitDstEnd : Fits w (dstSlot + wordsFor w (c.data.regs lenReg - 1)))
    (hTime : c.time + (11 * ((c.data.regs lenReg - 1) / w) + 17) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 27 ∧
      c'.data.regs regStage = dstSlot ∧
      c'.data.regs regSrcB = c.data.regs lenReg - 1 ∧
      c'.data.mem = writeWords c.data.mem dstSlot
        (packBits w (List.drop 1 (unpackWords w c.data.mem srcSlot (c.data.regs lenReg)))) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico srcSlot (srcSlot + wordsFor w (c.data.regs lenReg)) ∪
        Finset.Ico dstSlot (dstSlot + wordsFor w (c.data.regs lenReg - 1)) ∧
      c'.time ≤ c.time + (11 * ((c.data.regs lenReg - 1) / w) + 17) ∧
      ∀ rg : FG r_A, rg ∉ ([regOutPtr, regOutLen, regStage, regSrcB, regPaused, regCur,
                            regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  have hFitSrc : Fits w srcSlot := by unfold Fits at hFitSrcEnd ⊢; omega
  have hFitDst : Fits w dstSlot := by unfold Fits at hFitDstEnd ⊢; omega
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr srcSlot, .copy regOutLen lenReg, .const regStage dstSlot]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨hFitSrc, trivial, hFitDst, trivial⟩
  let s3 := straightCfgRun pre c
  have hS3_pc : s3.pc = basePC + 3 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have hS3_t : s3.time = c.time + 3 := straightCfgRun_time pre c rfl
  have hS3_m : s3.data.mem = c.data.mem := straightCfgRun_mem pre c rfl
  have hS3_q : s3.queries = c.queries := straightCfgRun_queries pre c
  have hS3_tc : s3.touched = c.touched := straightCfgRun_touched pre c rfl
  have hS3_fr : ∀ rg : FG r_A, rg ≠ regOutPtr → rg ≠ regOutLen → rg ≠ regStage →
      s3.data.regs rg = c.data.regs rg :=
    fun rg h1' h2' h3' => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, h1', h2', h3'])
  have hS3_OP : s3.data.regs regOutPtr = srcSlot := by
    simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hS3_OL : s3.data.regs regOutLen = c.data.regs lenReg := by
    simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage),
      Function.update_of_ne hLenNeOP]
  have hS3_St : s3.data.regs regStage = dstSlot := by simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set]
  obtain ⟨c', eShr, hpc', hSt', hSB', hmem', hq', htc', ht', hFr'⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) hw2 hP1 s3 hS3_pc
      ((hS3_fr regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ)
      ((hS3_fr regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans h1)
      ((hS3_fr regW (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hW)
      (by rw [hS3_OL]; exact hLenPos) (by rw [hS3_OL]; exact hFitLen)
      (fun a _ => by rw [hS3_m]; exact hMemFits (s3.data.regs regOutPtr + a))
      (by rw [hS3_OP, hS3_OL, hS3_St]; left; exact hDisj)
      (by rw [hS3_OP, hS3_OL]; exact hFitSrcEnd)
      (by rw [hS3_St, hS3_OL]; exact hFitDstEnd)
      (by rw [hS3_OL, hS3_t]; omega)
  rw [hS3_St] at hSt'
  rw [hS3_OL] at hSB' ht'
  rw [hS3_OP, hS3_OL, hS3_St, hS3_m] at hmem'
  rw [hS3_OP, hS3_OL, hS3_St, hS3_tc] at htc'
  rw [hS3_q] at hq'
  rw [hS3_t] at ht'
  refine ⟨c', (dPre.ramExec_eq (spec := spec)).trans eShr, by omega, hSt', hSB', hmem', hq', htc',
    by omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
      exact (hFr' rg (by simp [nSB, nT3, nPa, nCu, nOP, nT1, nT2])).trans (hS3_fr rg nOP nOL nSt)⟩

/-- Shared `27`-instruction load-bank + set-phase step:
`[.const regBank dstBank] ++ ramLoadAtBankCode ptrReg lenReg (basePC + 1) ++ [.const phReg phVal]`. -/
private theorem step_loadBankSetPh {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC dstBank phVal : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (ptrReg lenReg phReg : FG r_A)
    (hPtrNeBk : ptrReg ≠ regBank) (hLenNeBk : lenReg ≠ regBank)
    (hDisjRegs : ∀ x ∈ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List (FG r_A)),
      ptrReg ≠ x ∧ lenReg ≠ x)
    (hw0 : 0 < w)
    (hProg : ProgAt p basePC
      ([.const regBank dstBank] ++ ramLoadAtBankCode ptrReg lenReg (basePC + 1) ++ [.const phReg phVal]))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hFitDst : Fits w dstBank) (hFitPh : Fits w phVal)
    (hDisj : dstBank + 1 + wordsFor w (c.data.regs lenReg) ≤ c.data.regs ptrReg)
    (hFitLen : Fits w (c.data.regs lenReg))
    (hFitSrcEnd : Fits w (c.data.regs ptrReg + wordsFor w (c.data.regs lenReg)))
    (hFitDstEnd : Fits w (dstBank + 1 + wordsFor w (c.data.regs lenReg)))
    (hTime : c.time + (21 * c.data.regs lenReg + 7) ≤ maxTime) :
    let bits := unpackWords w c.data.mem (c.data.regs ptrReg) (c.data.regs lenReg)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 27 ∧
      c'.data.regs phReg = phVal ∧
      c'.data.mem = writeWords c.data.mem dstBank (c.data.regs lenReg :: packBits w bits) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert dstBank c.touched ∪
        Finset.Ico (c.data.regs ptrReg) (c.data.regs ptrReg + wordsFor w (c.data.regs lenReg)) ∪
        Finset.Ico (dstBank + 1) (dstBank + 1 + wordsFor w (c.data.regs lenReg)) ∧
      c'.time ≤ c.time + (21 * c.data.regs lenReg + 7) ∧
      ∀ rg : FG r_A, rg ∉ ([regBank, phReg, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  have hP2' : ProgAt p (basePC + 26) [.const phReg phVal] := by
    simpa [ramLoadAtBankCode_length, Nat.add_assoc] using hP2
  let s1 := RAMCfg.mk (basePC + 1) (c.data.set regBank dstBank) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; exact hP0 0 (by simp)) hFitDst (by omega)
  have hS1_ptr : s1.data.regs ptrReg = c.data.regs ptrReg := by simp [s1, RAMData.set, Function.update_of_ne hPtrNeBk]
  have hS1_len : s1.data.regs lenReg = c.data.regs lenReg := by simp [s1, RAMData.set, Function.update_of_ne hLenNeBk]
  have hS1_bk : s1.data.regs regBank = dstBank := by simp [s1, RAMData.set]
  obtain ⟨s26, eLoad, hpc26, hmem26, hq26, htc26, ht26, hFr26⟩ :=
    ramLoadAtBankCode_exec (spec := spec) (w := w) (maxTime := maxTime) ptrReg lenReg (basePC + 1) hw0
      hDisjRegs hP1 s1 rfl
      (by simp [s1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regBank), hZ])
      (by simp [s1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regBank), h1])
      (by simp [s1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regBank), hW])
      (by rw [hS1_ptr, hS1_len, hS1_bk]; right; exact hDisj)
      (by rw [hS1_len]; exact hFitLen)
      (by rw [hS1_ptr, hS1_len]; exact hFitSrcEnd)
      (by rw [hS1_bk, hS1_len]; exact hFitDstEnd)
      (by rw [hS1_len]; dsimp [s1]; omega)
  rw [hS1_ptr, hS1_len, hS1_bk] at hmem26 htc26
  rw [hS1_len] at ht26
  let c' := RAMCfg.mk (basePC + 27) (s26.data.set phReg phVal) (s26.time + 1) s26.queries s26.touched
  have ePh : ramExec (spec := spec) w p maxTime s26 = ramExec w p maxTime c' := by
    simpa [c', hpc26, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) s26
      (by rw [hpc26]; exact hP2' 0 (by simp)) hFitPh (by dsimp [s1] at ht26; omega)
  refine ⟨c', e0.trans (eLoad.trans ePh), rfl, by simp [c', RAMData.set],
    by simpa [c', s1, unpackWords_length hw0] using hmem26, hq26, htc26,
    by dsimp [c', s1] at ht26 ⊢; omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nBk, nPh, nOL, nSB, nCu, nT1, nT2, nT3⟩
      simp only [c', RAMData.set, Function.update_of_ne nPh,
        hFr26 rg (by simp [nSB, nOL, nCu, nT1, nT2, nT3]), s1, Function.update_of_ne nBk]⟩

/-- Shared `50`-instruction concat-return core unifying `flatAdvQRetCode`, `flatR2SessRetCode`,
and `flatR1GameRetCode`. -/
private theorem flatRetConcatCore_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC slotIdx outBound : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords) (hSlotLt : slotIdx < 5) (hOutBound : outBound ≤ 3 * bankSz w)
    (qLenReg outReg : FG r_A)
    (hQNeSys : ∀ k hk, qLenReg ≠ sysReg k hk) (hONeSys : ∀ k hk, outReg ≠ sysReg k hk)
    (hProg : ProgAt p basePC
      ([.copy regOutPtr regAPtr, .copy regOutLen regALen,
        .const regStage (flatSlot w slotWords slotIdx),
        .copy regALen qLenReg, .copy regAOut outReg] ++
       concatPackToACode (basePC + 5)))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs qLenReg) ≤ slotWords)
    (hRespGe : outBound ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 15 * bankSz w)
    (hOutEnd : c.data.regs outReg + wordsFor w (c.data.regs qLenReg + c.data.regs regALen) ≤ outBound)
    (hFitTot : Fits w (c.data.regs qLenReg + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs qLenReg + c.data.regs regALen) + 10) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (flatSlot w slotWords slotIdx) (c.data.regs qLenReg)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 50 ∧
      c'.data.regs regSrcB = (qBits ++ respBits).length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs outReg) (packBits w (qBits ++ respBits)) ∧
      c'.queries = c.queries ∧
      (∀ a ∈ c'.touched, a < 15 * bankSz w) ∧
      c'.time ≤ c.time + (21 * (c.data.regs qLenReg + c.data.regs regALen) + 10) ∧
      ∀ rg : FG r_A, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
                            regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hSlotGe : 3 * bankSz w ≤ flatSlot w slotWords slotIdx := flatSlot_ge_three_bank w slotWords slotIdx
  have hSlotEnd : flatSlot w slotWords slotIdx + wordsFor w (c.data.regs qLenReg) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := slotIdx) (by omega); omega
  have hFitSlot : Fits w (flatSlot w slotWords slotIdx) := by unfold Fits; omega
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen,
     .const regStage (flatSlot w slotWords slotIdx),
     .copy regALen qLenReg, .copy regAOut outReg]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨trivial, trivial, hFitSlot, trivial, trivial, trivial⟩
  let s5 := straightCfgRun pre c
  have hS5_pc : s5.pc = basePC + 5 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have hS5_t : s5.time = c.time + 5 := straightCfgRun_time pre c rfl
  have hS5_m : s5.data.mem = c.data.mem := straightCfgRun_mem pre c rfl
  have hS5_q : s5.queries = c.queries := straightCfgRun_queries pre c
  have hS5_tc : s5.touched = c.touched := straightCfgRun_touched pre c rfl
  have hS5_fr : ∀ rg : FG r_A, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut] : List _) →
      s5.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by simpa [pre, writtenRegs, instrWrittenRegs] using hrg)
  have hS5_St : s5.data.regs regStage = flatSlot w slotWords slotIdx := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regAOut),
      Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regALen)]
  have hS5_AL : s5.data.regs regALen = c.data.regs qLenReg := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regAOut),
      Function.update_of_ne (hQNeSys 5 (by decide)),
      Function.update_of_ne (hQNeSys 15 (by decide)),
      Function.update_of_ne (hQNeSys 14 (by decide))]
  have hS5_OP : s5.data.regs regOutPtr = c.data.regs regAPtr := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regAOut),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regALen),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hS5_OL : s5.data.regs regOutLen = c.data.regs regALen := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regAOut),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regALen),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr)]
  have hS5_AO : s5.data.regs regAOut = c.data.regs outReg := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (hONeSys 11 (by decide)),
      Function.update_of_ne (hONeSys 5 (by decide)),
      Function.update_of_ne (hONeSys 15 (by decide)),
      Function.update_of_ne (hONeSys 14 (by decide))]
  have hWLe : wordsFor w (c.data.regs qLenReg) ≤ wordsFor w (c.data.regs qLenReg + c.data.regs regALen) :=
    wordsFor_mono w (Nat.le_add_right _ _)
  obtain ⟨s50, eCat, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    concatPackToACode_exec (spec := spec) (w := w) (maxTime := maxTime) hw0 hP1 s5 hS5_pc
      ((hS5_fr regZero (by simp [sysReg_ne])).trans hGInv.hZero)
      ((hS5_fr regOne (by simp [sysReg_ne])).trans hGInv.hOne)
      ((hS5_fr regW (by simp [sysReg_ne])).trans hGInv.hW)
      (by rw [hS5_St, hS5_AL, hS5_AO]; right; omega)
      (by rw [hS5_OP, hS5_OL, hS5_AL, hS5_AO]; right; omega)
      (by rw [hS5_AL]; unfold Fits at hFitTot ⊢; omega)
      (by rw [hS5_St, hS5_AL]; unfold Fits; omega)
      (by rw [hS5_OL]; unfold Fits at hFitTot ⊢; omega)
      (by rw [hS5_OP, hS5_OL]; unfold Fits; omega)
      (by rw [hS5_AL, hS5_OL]; exact hFitTot)
      (by rw [hS5_AO, hS5_AL, hS5_OL]; unfold Fits; omega)
      (by rw [hS5_AL, hS5_OL, hS5_t]; omega)
  rw [hS5_St, hS5_AL, hS5_OP, hS5_OL, hS5_m] at hSB50
  rw [hS5_St, hS5_AL, hS5_OP, hS5_OL, hS5_AO, hS5_m] at hmem50
  rw [hS5_St, hS5_AL, hS5_OP, hS5_OL, hS5_AO, hS5_tc] at htc50
  rw [hS5_AL, hS5_OL, hS5_t] at ht50
  rw [hS5_q] at hq50
  refine ⟨s50, (dPre.ramExec_eq (spec := spec)).trans eCat, by omega, hSB50, hmem50, hq50,
    fun a ha => by
      have h1 := htc50 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with ((ha0 | haQ) | haR) | haO
      · exact hGInv.hTouched a ha0
      · omega
      · omega
      · omega,
    by omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3⟩
      exact (hFr50 rg (by simp [nSB, nCu, nT1, nT2, nT3])).trans
        (hS5_fr rg (by simp [nOP, nOL, nSt, nAL, nAO]))⟩

/-- Shared `30`-instruction tail unifying both `true` and `false` branches of `flatPreExitCode`. -/
private theorem flatPreExitTail_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime subPC jmpPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p subPC
      ([.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)] ++
       wordShiftRight1PackCode (subPC + 3) ++
       [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump jmpPC]))
    (tag : Bool) (tl : List Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = subPC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = tag :: tl)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 3 * bankSz w)
    (hTlSlot : wordsFor w tl.length ≤ slotWords)
    (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (11 * (tl.length / w) + 20) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = jmpPC ∧
      c'.data.regs regAPtr = flatSlot w slotWords 3 ∧
      c'.data.regs regALen = tl.length ∧
      c'.data.mem = writeWords c.data.mem (flatSlot w slotWords 3) (packBits w tl) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (11 * (tl.length / w) + 20) ∧
      ∀ rg : FG r_A, rg ∉ ([regAPtr, regALen, regOutPtr, regOutLen, regStage,
                            regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hLenEq : c.data.regs regALen = tl.length + 1 := by
    have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hUnp] at h1; simp at h1; omega
  have hS3Ge : 3 * bankSz w ≤ flatSlot w slotWords 3 := flatSlot_ge_three_bank w slotWords 3
  have hS3End : flatSlot w slotWords 3 + wordsFor w tl.length ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega
  have hFitS3 : Fits w (flatSlot w slotWords 3) := by unfold Fits; omega
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  have hP2' : ProgAt p (subPC + 27)
      [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump jmpPC] := by
    simpa [wordShiftRight1PackCode_length, Nat.add_assoc] using hP2
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨trivial, trivial, hFitS3, trivial⟩
  let s3 := straightCfgRun pre c
  have hS3_pc : s3.pc = subPC + 3 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have hS3_t : s3.time = c.time + 3 := straightCfgRun_time pre c rfl
  have hS3_m : s3.data.mem = c.data.mem := straightCfgRun_mem pre c rfl
  have hS3_q : s3.queries = c.queries := straightCfgRun_queries pre c
  have hS3_tc : s3.touched = c.touched := straightCfgRun_touched pre c rfl
  have hS3_fr : ∀ rg : FG r_A, rg ≠ regOutPtr → rg ≠ regOutLen → rg ≠ regStage →
      s3.data.regs rg = c.data.regs rg :=
    fun rg h1' h2' h3' => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, h1', h2', h3'])
  have hS3_OP : s3.data.regs regOutPtr = c.data.regs regAPtr := by
    simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hS3_OL : s3.data.regs regOutLen = c.data.regs regALen := by
    simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr)]
  have hS3_St : s3.data.regs regStage = flatSlot w slotWords 3 := by simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set]
  obtain ⟨s27, eShr, hpc27, _, hSB27, hmem27, hq27, htc27, ht27, hFr27⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) hw2 hP1 s3 hS3_pc
      ((hS3_fr regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGInv.hZero)
      ((hS3_fr regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGInv.hOne)
      ((hS3_fr regW (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGInv.hW)
      (by rw [hS3_OL, hLenEq]; omega) (by rw [hS3_OL]; exact hFitLen)
      (fun a _ => by rw [hS3_m]; exact hGInv.hMemFits (s3.data.regs regOutPtr + a))
      (by rw [hS3_OP, hS3_OL, hS3_St]; left; omega)
      (by rw [hS3_OP, hS3_OL]; unfold Fits; omega)
      (by rw [hS3_St, hS3_OL, hLenEq, Nat.add_sub_cancel]; unfold Fits; omega)
      (by rw [hS3_OL, hLenEq, Nat.add_sub_cancel, hS3_t]; omega)
  rw [hS3_OL, hLenEq, Nat.add_sub_cancel] at hSB27 ht27
  rw [hS3_OP, hS3_OL, hS3_St, hS3_m, hUnp] at hmem27
  rw [hS3_OP, hS3_OL, hS3_St, hS3_tc] at htc27
  rw [hS3_q] at hq27; rw [hS3_t] at ht27
  simp only [List.drop_succ_cons, List.drop_zero] at hmem27
  let suf : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB]
  have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) suf s27
    (by simpa [suf] using hP2') (by omega) (by simp [suf]; omega) ⟨hFitS3, trivial, trivial⟩
  let s29 := straightCfgRun suf s27
  let c' : RAMCfg (linkRegs rChain (flatRShift + r_A)) :=
    ⟨jmpPC, s29.data, s29.time + 1, s29.queries, s29.touched⟩
  have hFrAll : ∀ rg : FG r_A, rg ∉ ([regAPtr, regALen, regOutPtr, regOutLen, regStage,
      regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
    exact (straightCfgRun_reg_frame suf s27 rg (by simp [suf, writtenRegs, instrWrittenRegs, nAP, nAL])).trans
      ((hFr27 rg (by simp [nSB, nT3, nPa, nCu, nOP, nT1, nT2])).trans (hS3_fr rg nOP nOL nSt))
  have hS29_m : c'.data.mem = s27.data.mem := straightCfgRun_mem suf s27 rfl
  have hS29_tc : c'.touched = s27.touched := straightCfgRun_touched suf s27 rfl
  have hS29_t : s29.time = s27.time + 2 := straightCfgRun_time suf s27 rfl
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFrAll
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact notCore_sys (by decide))
    (fun a => by rw [hS29_m, hmem27]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
    (fun a ha => by
      rw [hS29_tc] at ha; have h1 := htc27 ha
      simp only [Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with (ha0 | haS) | haD
      · exact hGInv.hTouched a ha0
      · omega
      · rw [hLenEq, Nat.add_sub_cancel] at haD; omega)
  refine ⟨c', ((dPre.ramExec_eq (spec := spec)).trans eShr).trans (dSuf.ramExec_eq (spec := spec)),
    hG', rfl,
    by simp [c', s29, suf, straightCfgRun, straightCfgStep, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regALen)],
    by simp [c', s29, suf, straightCfgRun, straightCfgStep, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regAPtr), hSB27],
    by rw [hS29_m, hmem27], by rw [show c'.queries = s27.queries from straightCfgRun_queries suf s27, hq27],
    by dsimp [c']; rw [hS29_t]; omega, hFrAll⟩

end SharedHelpers

/-! ## §1. Bank-`0` Adversary Query Bridge (`flatAdvQBridgeCode`) & Return (`flatAdvQRetCode`) -/

section AdvQGadgets

/-- `56`-instruction Bank-`0` adversary query bridge: checks `fuelReg = 0` → `fuelZeroPC`,
decrements `fuelReg`, saves `(regAOut, regRetIdx, regALen)` to `(fcAdvSaveOut, fcAdvSaveRet,
fcAdvSaveQLen)`, packs `qBits` into `flatSlot 0`, loads `qBits` into `dstBank` via
`ramLoadAtBankCode`, and sets `phaseReg := phaseVal`. -/
@[expose] def flatAdvQBridgeCode {r_A : ℕ}
    (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ)
    (fuelReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  [ .branch (.eq fuelReg regZero) fuelZeroPC,
    .bin .sub fuelReg fuelReg regOne,
    .copy fcAdvSaveOut regAOut,
    .copy fcAdvSaveRet regRetIdx,
    .copy fcAdvSaveQLen regALen,
    .const regOutPtr (flatSlot w slotWords 0),
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (basePC + 7) ++
  [ .const regBank dstBank ] ++
  ramLoadAtBankCode regOutPtr fcAdvSaveQLen (basePC + 30) ++
  [ .const phaseReg phaseVal ]

@[simp] theorem flatAdvQBridgeCode_length {r_A : ℕ}
    (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ)
    (fuelReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))) :
    (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg).length = 56 := by
  simp [flatAdvQBridgeCode, streamAppendCode_length, ramLoadAtBankCode_length]

theorem flatAdvQBridgeCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ)
    (fuelReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A)))
    (hFuel : isProtectedCapReg fuelReg = false)
    (hPh : isProtectedCapReg phaseReg = false)
    (hFZ : tgtOK fuelZeroPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 56 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg) := by
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, hFuel, hFZ, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      isProt_flatCtrl, isProt_regOutPtr, isProt_regSrcB]
  · exact streamAppendCode_progAllowed regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 7) rfl rfl rfl rfl rfl
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regBank]
  · exact ramLoadAtBankCode_progAllowed regOutPtr fcAdvSaveQLen (basePC + 30)
      rfl rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hPh]

theorem flatAdvQBridgeCode_progSmallC {r_A w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ}
    (G_geom : BankGeom w slotWords)
    (fuelReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A)))
    (hFuelSm : RegSmall fuelReg = true) (hPhSm : RegSmall phaseReg = true)
    (hDst : dstBank < immCapC) (hPhVal : phaseVal < immCapC)
    (hFZ : fuelZeroPC < immCapC) (hEnd : basePC + 56 < immCapC) :
    ProgSmallC (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS0 : flatSlot w slotWords 0 < immCapC := flatSlot_lt_immCapC G_geom (by decide)
  refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcAdvSaveOut, fcAdvSaveRet,
      fcAdvSaveQLen, hFuelSm, hFZ, hS0, c0]
  · exact streamAppendCode_progSmallC regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 7)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hDst]
  · exact ramLoadAtBankCode_progSmallC regOutPtr fcAdvSaveQLen (basePC + 30)
      (regSmall_sys _) (regSmall_flatCtrl _ _) (by omega)
  · simp [ProgSmallC, InstrSmallC, hPhSm, hPhVal]

/-- Fuel-zero execution of `flatAdvQBridgeCode`: jumps to `fuelZeroPC` in `1` step, preserving
all registers and memory. -/
theorem flatAdvQBridgeCode_exec_zero {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords dstBank phaseVal maxTime basePC fuelZeroPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {fuelReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (hProg : ProgAt p basePC (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0) (hF0 : c.data.regs fuelReg = 0)
    (hTime : c.time + 1 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = fuelZeroPC ∧ c'.data = c.data ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time = c.time + 1 := by
  let c' := RAMCfg.mk fuelZeroPC c.data (c.time + 1) c.queries c.touched
  have hp0 : p[basePC]? = some (.branch (.eq fuelReg regZero) fuelZeroPC) := hProg 0 (by simp [flatAdvQBridgeCode])
  refine ⟨c', ?_, rfl, rfl, rfl, rfl, rfl⟩
  simpa [c', hpc] using exec_branch_eq_true (spec := spec) (maxTime := maxTime) c
    (by rw [hpc]; exact hp0) (by rw [hF0, hZ]) hTime

/-- Positive-fuel execution of `flatAdvQBridgeCode`: decrements `fuelReg`, saves `qBits` to
`flatSlot 0`, writes `qBits.length :: packBits w qBits` to `dstBank`, sets `phaseReg := phaseVal`,
and reaches `basePC + 56` in `≤ 42 * qLen + 17` steps. -/
theorem flatAdvQBridgeCode_exec_pos_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords dstBank phaseVal maxTime basePC fuelZeroPC fuel advEnd : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {fuelReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hFuelNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFuelNeSave : fuelReg ≠ fcAdvSaveOut ∧ fuelReg ≠ fcAdvSaveRet ∧ fuelReg ≠ fcAdvSaveQLen)
    (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
    (hPhNeSave : phaseReg ≠ fcAdvSaveOut ∧ phaseReg ≠ fcAdvSaveRet ∧ phaseReg ≠ fcAdvSaveQLen)
    (hPhNeFuel : phaseReg ≠ fuelReg)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC) (hFuel : c.data.regs fuelReg = fuel + 1)
    (hFitFuel : Fits w fuel) (hFitPh : Fits w phaseVal)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ advEnd)
    (hQLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords)
    (hQLenBank : 1 + wordsFor w (c.data.regs regALen) ≤ bankSz w)
    (hFitQLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (42 * c.data.regs regALen + 17) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 56 ∧
      c'.data.regs fuelReg = fuel ∧
      c'.data.regs fcAdvSaveOut = c.data.regs regAOut ∧
      c'.data.regs fcAdvSaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcAdvSaveQLen = c.data.regs regALen ∧
      c'.data.regs phaseReg = phaseVal ∧
      c'.data.mem = writeWords (writeWords c.data.mem (flatSlot w slotWords 0) (packBits w qBits))
        dstBank (qBits.length :: packBits w qBits) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * c.data.regs regALen + 17) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([fuelReg, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, phaseReg,
               regOutPtr, regOutLen, regBank, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hS0Ge : 3 * bankSz w ≤ flatSlot w slotWords 0 := flatSlot_ge_three_bank w slotWords 0
  have hS0End : flatSlot w slotWords 0 + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
     .copy fcAdvSaveOut regAOut, .copy fcAdvSaveRet regRetIdx, .copy fcAdvSaveQLen regALen]
  let segSA : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr (flatSlot w slotWords 0), .const regSrcB 0] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (basePC + 7)
  let segLd : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regBank dstBank] ++ ramLoadAtBankCode regOutPtr fcAdvSaveQLen (basePC + 30) ++ [.const phaseReg phaseVal]
  have hSplit : flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg =
      pre ++ (segSA ++ segLd) := by simp [flatAdvQBridgeCode, pre, segSA, segLd, List.append_assoc]
  rw [hSplit] at hProg
  obtain ⟨hP0, hP12⟩ := ProgAt.split_append hProg
  obtain ⟨hP1, hP2⟩ := ProgAt.split_append hP12
  have hP1' : ProgAt p (basePC + 5) segSA := by simpa [pre] using hP1
  have hP2' : ProgAt p (basePC + 29) segLd := by
    simpa [pre, segSA, streamAppendCode_length, Nat.add_assoc] using hP2
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨by simp [straightStepOK, hFuel, hGInv.hZero],
     by simpa [straightStepOK, straightCfgStep, RAMBinOp.eval, hFuel, hGInv.hOne] using hFitFuel,
     trivial, trivial, trivial, trivial⟩
  let s5 := straightCfgRun pre c
  have hS5_pc : s5.pc = basePC + 5 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have hS5_t : s5.time = c.time + 5 := straightCfgRun_time pre c rfl
  have hS5_m : s5.data.mem = c.data.mem := straightCfgRun_mem pre c rfl
  have hS5_q : s5.queries = c.queries := straightCfgRun_queries pre c
  have hS5_tc : s5.touched = c.touched := straightCfgRun_touched pre c rfl
  have hS5_fr : ∀ rg : FG r_A, rg ∉ ([fuelReg, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen] : List _) →
      s5.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by simpa [pre, writtenRegs, instrWrittenRegs] using hrg)
  have hS5_sys : ∀ k hk, s5.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk =>
    hS5_fr _ (by simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, (hFuelNeSys k hk).symm, (flatCtrl_ne_sys _ _ k hk).symm])
  have hS5_F : s5.data.regs fuelReg = fuel := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval, hFuel, hGInv.hOne,
      Function.update_of_ne hFuelNeSave.2.2, Function.update_of_ne hFuelNeSave.2.1, Function.update_of_ne hFuelNeSave.1]
  have hS5_SO : s5.data.regs fcAdvSaveOut = c.data.regs regAOut := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 10) (c₂ := 12) (by decide) (by decide) (by decide)),
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 10) (c₂ := 11) (by decide) (by decide) (by decide)),
      Function.update_of_ne (hFuelNeSys 12 (by decide)).symm]
  have hS5_SR : s5.data.regs fcAdvSaveRet = c.data.regs regRetIdx := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 11) (c₂ := 12) (by decide) (by decide) (by decide)),
      Function.update_of_ne (flatCtrl_ne_sys 10 (by decide) 13 (by decide)).symm,
      Function.update_of_ne (hFuelNeSys 13 (by decide)).symm]
  have hS5_SQ : s5.data.regs fcAdvSaveQLen = c.data.regs regALen := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      Function.update_of_ne (flatCtrl_ne_sys 11 (by decide) 11 (by decide)).symm,
      Function.update_of_ne (flatCtrl_ne_sys 10 (by decide) 11 (by decide)).symm,
      Function.update_of_ne (hFuelNeSys 11 (by decide)).symm]
  have hS5_AP : s5.data.regs regAPtr = c.data.regs regAPtr := hS5_sys 10 (by decide)
  have hS5_AL : s5.data.regs regALen = c.data.regs regALen := hS5_sys 11 (by decide)
  obtain ⟨s29, eSA, hpc29, hOP29, hmem29, hq29, htc29, ht29, hFr29⟩ :=
    step_streamToSlot (spec := spec) (maxTime := maxTime) hw0 (by simpa [segSA, Nat.add_assoc] using hP1') s5 hS5_pc
      ((hS5_sys 0 (by decide)).trans hGInv.hZero) ((hS5_sys 1 (by decide)).trans hGInv.hOne)
      ((hS5_sys 2 (by decide)).trans hGInv.hW)
      (by rw [hS5_AP, hS5_AL]; omega) (by rw [hS5_AL]; exact hFitQLen)
      (by rw [hS5_AP, hS5_AL]; unfold Fits; omega) (by rw [hS5_AL]; unfold Fits; omega)
      (by rw [hS5_AL, hS5_t]; omega)
  rw [hS5_AP, hS5_AL, hS5_m] at hmem29; rw [hS5_AP, hS5_AL, hS5_tc] at htc29
  rw [hS5_AL, hS5_t] at ht29; rw [hS5_q] at hq29
  have hS29_SQ : s29.data.regs fcAdvSaveQLen = c.data.regs regALen :=
    (hFr29 _ (by simp [fcAdvSaveQLen, flatCtrl_ne_sys])).trans hS5_SQ
  obtain ⟨c', eLd, hpc', hPh', hmem', hq', htc', ht', hFr'⟩ :=
    step_loadBankSetPh (spec := spec) (maxTime := maxTime) regOutPtr fcAdvSaveQLen phaseReg
      (sysReg_ne (by decide)) (flatCtrl_ne_sys 12 (by decide) 3 (by decide))
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                        exact ⟨sysReg_ne (by decide), flatCtrl_ne_sys 12 (by decide) _ (by decide)⟩)
      hw0 (by simpa [segLd, Nat.add_assoc] using hP2') s29 (by omega)
      ((hFr29 regZero (by simp [sysReg_ne])).trans ((hS5_sys 0 (by decide)).trans hGInv.hZero))
      ((hFr29 regOne (by simp [sysReg_ne])).trans ((hS5_sys 1 (by decide)).trans hGInv.hOne))
      ((hFr29 regW (by simp [sysReg_ne])).trans ((hS5_sys 2 (by decide)).trans hGInv.hW))
      (by unfold Fits; omega) hFitPh
      (by rw [hOP29, hS29_SQ]; omega) (by rw [hS29_SQ]; exact hFitQLen)
      (by rw [hOP29, hS29_SQ]; unfold Fits; omega) (by rw [hS29_SQ]; unfold Fits; omega)
      (by rw [hS29_SQ]; omega)
  rw [hOP29, hS29_SQ] at hmem' htc'; rw [hS29_SQ] at ht'; rw [hq29] at hq'
  let qBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
  have hLenQ : qBits.length = c.data.regs regALen := unpackWords_length hw0 _ _ _
  have hUnp29 : unpackWords w s29.data.mem (flatSlot w slotWords 0) qBits.length = qBits := by
    rw [hmem29]; exact unpackWords_writeWords_packBits hw0 _ _ qBits
  rw [← hLenQ, hUnp29, hmem29] at hmem'
  have hFrAll : ∀ rg : FG r_A,
      rg ∉ ([fuelReg, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, phaseReg,
             regOutPtr, regOutLen, regBank, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nF, nSO, nSR, nSQ, nPh, nOP, nOL, nBk, nSB, nCu, nT1, nT2, nT3⟩
    exact (hFr' rg (by simp [nBk, nPh, nOL, nSB, nCu, nT1, nT2, nT3])).trans
      ((hFr29 rg (by simp [nOP, nSB, nCu, nT1, nT2, nT3])).trans (hS5_fr rg (by simp [nF, nSO, nSR, nSQ])))
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFrAll
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact notCore_of_ne_sys hFuelNeSys
        · exact notCore_flatCtrl _
        · exact notCore_flatCtrl _
        · exact notCore_flatCtrl _
        · exact notCore_of_ne_sys hPhNeSys
        all_goals exact notCore_sys (by decide))
    (fun a => by
      rw [hmem']
      exact writeWords_cons_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) (by rw [hLenQ]; exact hFitQLen) a)
    (fun a ha => by
      have h1 := htc' ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
      rcases h1 with ((rfl | ha29) | haS) | haD
      · omega
      · have h2 := htc29 ha29; simp only [Finset.mem_union, Finset.mem_Ico] at h2
        rcases h2 with (ha0 | haA) | haB
        · exact hGInv.hTouched a ha0
        · omega
        · omega
      · omega
      · omega)
  refine ⟨c', ((dPre.ramExec_eq (spec := spec)).trans eSA).trans eLd, hG', by omega,
    (hFr' fuelReg (by simp [hFuelNeSys, hPhNeFuel.symm])).trans ((hFr29 fuelReg (by simp [hFuelNeSys])).trans hS5_F),
    (hFr' _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, hPhNeSave.1.symm, not_false_eq_true]; simp [fcAdvSaveOut, flatCtrl_ne_sys])).trans
      ((hFr29 _ (by simp [fcAdvSaveOut, flatCtrl_ne_sys])).trans hS5_SO),
    (hFr' _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, hPhNeSave.2.1.symm, not_false_eq_true]; simp [fcAdvSaveRet, flatCtrl_ne_sys])).trans
      ((hFr29 _ (by simp [fcAdvSaveRet, flatCtrl_ne_sys])).trans hS5_SR),
    (hFr' _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, hPhNeSave.2.2.symm, not_false_eq_true]; simp [fcAdvSaveQLen, flatCtrl_ne_sys])).trans hS29_SQ,
    hPh', hmem', hq', by omega, hFrAll⟩

theorem flatAdvQBridgeCode_exec_pos {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords dstBank phaseVal maxTime basePC fuelZeroPC fuel : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {fuelReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hFuelNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFuelNeSave : fuelReg ≠ fcAdvSaveOut ∧ fuelReg ≠ fcAdvSaveRet ∧ fuelReg ≠ fcAdvSaveQLen)
    (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
    (hPhNeSave : phaseReg ≠ fcAdvSaveOut ∧ phaseReg ≠ fcAdvSaveRet ∧ phaseReg ≠ fcAdvSaveQLen)
    (hPhNeFuel : phaseReg ≠ fuelReg)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC) (hFuel : c.data.regs fuelReg = fuel + 1)
    (hFitFuel : Fits w fuel) (hFitPh : Fits w phaseVal)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ bankSz w)
    (hQLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords)
    (hQLenBank : 1 + wordsFor w (c.data.regs regALen) ≤ bankSz w)
    (hFitQLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (42 * c.data.regs regALen + 17) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 56 ∧
      c'.data.regs fuelReg = fuel ∧
      c'.data.regs fcAdvSaveOut = c.data.regs regAOut ∧
      c'.data.regs fcAdvSaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcAdvSaveQLen = c.data.regs regALen ∧
      c'.data.regs phaseReg = phaseVal ∧
      c'.data.mem = writeWords (writeWords c.data.mem (flatSlot w slotWords 0) (packBits w qBits))
        dstBank (qBits.length :: packBits w qBits) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * c.data.regs regALen + 17) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([fuelReg, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, phaseReg,
               regOutPtr, regOutLen, regBank, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg :=
  flatAdvQBridgeCode_exec_pos_at G_geom (by omega : bankSz w ≤ 3 * bankSz w)
    hFuelNeSys hFuelNeSave hPhNeSys hPhNeSave hPhNeFuel hDstBank hProg c hGInv hpc hFuel
    hFitFuel hFitPh hSrcEnd hQLenSlot hQLenBank hFitQLen hTime

/-- `52`-instruction Bank-`0` adversary answer bridge: concatenates `flatSlot 0` (`qBits`, len
`fcAdvSaveQLen`) ++ `(regAPtr, regALen)` (`respBits`) into `fcAdvSaveOut` (Bank `0`), leaving
total length in `regSrcB`, restores `regRetIdx := fcAdvSaveRet`, and jumps to `advDispPC`. -/
@[expose] def flatAdvQRetCode {r_A : ℕ} (w slotWords basePC advDispPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  [ .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .const regStage (flatSlot w slotWords 0),
    .copy regALen fcAdvSaveQLen,
    .copy regAOut fcAdvSaveOut ] ++
  concatPackToACode (basePC + 5) ++
  [ .copy regRetIdx fcAdvSaveRet,
    .jump advDispPC ]

@[simp] theorem flatAdvQRetCode_length {r_A : ℕ} (w slotWords basePC advDispPC : ℕ) :
    (flatAdvQRetCode (r_A := r_A) w slotWords basePC advDispPC).length = 52 := by
  simp [flatAdvQRetCode, concatPackToACode_length]

theorem flatAdvQRetCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords basePC advDispPC : ℕ)
    (hDisp : tgtOK advDispPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 52 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatAdvQRetCode w slotWords basePC advDispPC) := by
  refine progAllowed_append (progAllowed_append ?_ ?_) ?_
  · simp [ProgAllowed, InstrAllowed, isProt_regOutPtr, isProt_regOutLen, isProt_regStage,
      isProt_regALen, isProt_regAOut]
  · exact concatPackToACode_progAllowed (basePC + 5) rfl rfl rfl rfl rfl
      (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regRetIdx, hDisp]

theorem flatAdvQRetCode_progSmallC {r_A w slotWords basePC advDispPC : ℕ}
    (G_geom : BankGeom w slotWords) (hDisp : advDispPC < immCapC) (hEnd : basePC + 52 < immCapC) :
    ProgSmallC (flatAdvQRetCode (r_A := r_A) w slotWords basePC advDispPC) := by
  have hS0 : flatSlot w slotWords 0 < immCapC := flatSlot_lt_immCapC G_geom (by decide)
  refine progSmallC_append (progSmallC_append ?_ ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcAdvSaveQLen, fcAdvSaveOut, hS0]
  · exact concatPackToACode_progSmallC (basePC := basePC + 5) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcAdvSaveRet, hDisp]

theorem flatAdvQRetCode_exec_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC advDispPC advEnd : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvQRetCode w slotWords basePC advDispPC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs fcAdvSaveQLen) ≤ slotWords)
    (hRespGe : advEnd ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hOutEnd : c.data.regs fcAdvSaveOut + wordsFor w (c.data.regs fcAdvSaveQLen + c.data.regs regALen) ≤ advEnd)
    (hFitTot : Fits w (c.data.regs fcAdvSaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcAdvSaveQLen + c.data.regs regALen) + 12) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (flatSlot w slotWords 0) (c.data.regs fcAdvSaveQLen)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = advDispPC ∧
      c'.data.regs regSrcB = (qBits ++ respBits).length ∧
      c'.data.regs regRetIdx = c.data.regs fcAdvSaveRet ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcAdvSaveOut) (packBits w (qBits ++ respBits)) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (c.data.regs fcAdvSaveQLen + c.data.regs regALen) + 12) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
               regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  have hP2' : ProgAt p (basePC + 50) [.copy regRetIdx fcAdvSaveRet, .jump advDispPC] := by
    simpa [concatPackToACode_length, Nat.add_assoc] using hP2
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide) hAdvEnd
      fcAdvSaveQLen fcAdvSaveOut (flatCtrl_ne_sys 12 (by decide)) (flatCtrl_ne_sys 10 (by decide))
      hP01 c hGInv hpc hQLenSlot hRespGe (by omega) hOutEnd hFitTot (by omega)
  have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.copy regRetIdx fcAdvSaveRet] s50
    hP2' hpc50 (by simp; omega) ⟨trivial, trivial⟩
  let s51 := straightCfgRun [.copy regRetIdx fcAdvSaveRet] s50
  let c' : RAMCfg (linkRegs rChain (flatRShift + r_A)) :=
    ⟨advDispPC, s51.data, s51.time + 1, s51.queries, s51.touched⟩
  have hFrAll : ∀ rg : FG r_A, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) → c'.data.regs rg = c.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3, nRI⟩
    exact (straightCfgRun_reg_frame [.copy regRetIdx fcAdvSaveRet] s50 rg
      (by simp [writtenRegs, instrWrittenRegs, nRI])).trans
      (hFr50 rg (by simp [nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3]))
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFrAll
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact notCore_sys (by decide))
    (fun a => by rw [show c'.data.mem = s50.data.mem from rfl, hmem50]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
    htc50
  refine ⟨c', eCore.trans (dSuf.ramExec_eq (spec := spec)), hG', rfl,
    by simp [c', s51, straightCfgRun, straightCfgStep, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regRetIdx), hSB50],
    by simp [c', s51, straightCfgRun, straightCfgStep, RAMData.set,
        hFr50 fcAdvSaveRet (by simp [fcAdvSaveRet, flatCtrl_ne_sys])],
    hmem50, hq50, by dsimp [c', s51, straightCfgRun, straightCfgStep]; omega, hFrAll⟩

theorem flatAdvQRetCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC advDispPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatAdvQRetCode w slotWords basePC advDispPC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs fcAdvSaveQLen) ≤ slotWords)
    (hRespGe : bankSz w ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hOutEnd : c.data.regs fcAdvSaveOut + wordsFor w (c.data.regs fcAdvSaveQLen + c.data.regs regALen) ≤ bankSz w)
    (hFitTot : Fits w (c.data.regs fcAdvSaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcAdvSaveQLen + c.data.regs regALen) + 12) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (flatSlot w slotWords 0) (c.data.regs fcAdvSaveQLen)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = advDispPC ∧
      c'.data.regs regSrcB = (qBits ++ respBits).length ∧
      c'.data.regs regRetIdx = c.data.regs fcAdvSaveRet ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcAdvSaveOut) (packBits w (qBits ++ respBits)) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (c.data.regs fcAdvSaveQLen + c.data.regs regALen) + 12) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
               regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg :=
  flatAdvQRetCode_exec_at G_geom (by omega : bankSz w ≤ 3 * bankSz w)
    hProg c hGInv hpc hQLenSlot hRespGe hRespEnd hOutEnd hFitTot hTime

/-- `12`-instruction adversary-halt / fuel-zero bool loader:
- entry at `basePC`: extracts `decodeOrDefault false` from `(regAPtr, regALen)` into `bitReg`,
  jumps to `basePC + 7`;
- `fuelZeroPC = basePC + 6`: sets `bitReg := 0`;
- `loadPC = basePC + 7`: sets `regBank := dstBank`, runs `loadBoolAtBankCode bitReg`, sets
  `phaseReg := phaseVal`. -/
@[expose] def flatAdvHaltCode {r_A : ℕ}
    (dstBank phaseVal basePC : ℕ)
    (bitReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  extractBoolBitCode bitReg basePC ++
  [ .jump (basePC + 7),
    .const bitReg 0,
    .const regBank dstBank ] ++
  loadBoolAtBankCode bitReg ++
  [ .const phaseReg phaseVal ]

@[simp] theorem flatAdvHaltCode_length {r_A : ℕ} (dstBank phaseVal basePC : ℕ)
    (bitReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))) :
    (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg).length = 12 := by
  simp [flatAdvHaltCode, extractBoolBitCode_length, loadBoolAtBankCode_length]

theorem flatAdvHaltCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (dstBank phaseVal basePC : ℕ)
    (bitReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A)))
    (hBit : isProtectedCapReg bitReg = false) (hPh : isProtectedCapReg phaseReg = false)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 12 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg) := by
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · exact extractBoolBitCode_progAllowed bitReg basePC (by simp [hBit]) (hIn (basePC + 5) (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hBit, isProt_regBank, hIn (basePC + 7) (by omega) (by omega)]
  · exact loadBoolAtBankCode_progAllowed bitReg
  · simp [ProgAllowed, InstrAllowed, hPh]

theorem flatAdvHaltCode_progSmallC {r_A dstBank phaseVal basePC : ℕ}
    (bitReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A)))
    (hBitSm : RegSmall bitReg = true) (hPhSm : RegSmall phaseReg = true)
    (hDst : dstBank < immCapC) (hPhVal : phaseVal < immCapC) (hEnd : basePC + 12 < immCapC) :
    ProgSmallC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  refine progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_
  · exact extractBoolBitCode_progSmallC bitReg basePC hBitSm (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hBitSm, c0, hDst, show basePC + 7 < immCapC by omega]
  · exact loadBoolAtBankCode_progSmallC bitReg hBitSm
  · simp [ProgSmallC, InstrSmallC, hPhSm, hPhVal]

/-- Shared tail execution of `flatAdvHaltCode` starting at `basePC + 7` (`bitReg = if b then 1 else 0`). -/
theorem flatAdvHaltCode_exec_load {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_A w slotWords dstBank phaseVal maxTime basePC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {bitReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hBitNeSys : ∀ k hk, bitReg ≠ sysReg k hk)
    (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
    (hPhNeBit : phaseReg ≠ bitReg)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg))
    (snap : RAMSnapshot r₀) (b : Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC + 7)
    (hBit : c.data.regs bitReg = if b then 1 else 0)
    (hFitPh : Fits w phaseVal)
    (hMemSnap : ∀ u < bankSz w, c.data.mem (dstBank + u) = snap.data.mem u)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ (c₀ : RAMCfg r₀) (c' : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      ramLoad w snap [b] = some c₀ ∧
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 12 ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c'.data.regs bitReg = (if b then 1 else 0) ∧
      c'.data.regs phaseReg = phaseVal ∧
      (∀ u < bankSz w, c'.data.mem (dstBank + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < dstBank ∨ dstBank + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 5 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hB2 : 2 ≤ bankSz w := by
    have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega)
    omega
  obtain ⟨hP02, hP3⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
  obtain ⟨_, hP1⟩ := ProgAt.split_append hP01
  have hpBk : p[basePC + 7]? = some (.const regBank dstBank) := by
    simpa [extractBoolBitCode_length, Nat.add_assoc] using hP1 2 (by simp)
  have hP2' : ProgAt p (basePC + 8) (loadBoolAtBankCode bitReg) := by
    simpa [extractBoolBitCode_length, Nat.add_assoc] using hP2
  have hpPh : p[basePC + 11]? = some (.const phaseReg phaseVal) := by
    simpa [extractBoolBitCode_length, loadBoolAtBankCode_length, Nat.add_assoc] using hP3 0 (by simp)
  let s1 := RAMCfg.mk (basePC + 8) (c.data.set regBank dstBank) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; exact hpBk) (by unfold Fits; omega) (by omega)
  obtain ⟨c₀, s4, hLoad, eLoad, hpc4, hpc0, ht0, hq0, hregs0, hMemIn, hMemOut, hMemFits, hFr4, hq4, htc4, ht4⟩ :=
    loadBoolAtBankCode_exec (spec := spec) (w := w) (maxTime := maxTime) (bankSize := bankSz w)
      hw2 (hBitNeSys 16 (by decide)) hB2 (by omega) hP2' snap b s1 rfl
      (by simp [s1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regBank), hGInv.hOne])
      (by simp [s1, RAMData.set])
      (by simp [s1, RAMData.set, Function.update_of_ne (hBitNeSys 3 (by decide)), hBit])
      hMemSnap (by dsimp [s1]; omega)
  let c' := RAMCfg.mk (basePC + 12) (s4.data.set phaseReg phaseVal) (s4.time + 1) s4.queries s4.touched
  have ePh : ramExec (spec := spec) w p maxTime s4 = ramExec w p maxTime c' := by
    simpa [c', hpc4, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) s4
      (by rw [hpc4]; exact hpPh) hFitPh (by dsimp [s1] at ht4; omega)
  have hFrAll : ∀ rg : FG r_A, rg ∉ ([regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg := by
    intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nBk, nT1, nPh⟩
    simp only [c', RAMData.set, Function.update_of_ne nPh]; rw [hFr4 rg nT1]; simp [s1, RAMData.set, Function.update_of_ne nBk]
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFrAll
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl
        · exact notCore_sys (by decide)
        · exact notCore_sys (by decide)
        · exact notCore_of_ne_sys hPhNeSys)
    (fun a => hMemFits a (hGInv.hMemFits a))
    (fun a ha => by
      have h1 := htc4 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with ha0 | haIco
      · exact hGInv.hTouched a ha0
      · omega)
  refine ⟨c₀, c', hLoad, e0.trans (eLoad.trans ePh), hG', rfl, hpc0, ht0, hq0, hregs0,
    (hFrAll bitReg (by simp [hBitNeSys, hPhNeBit.symm])).trans hBit,
    by simp [c', RAMData.set], hMemIn, hMemOut, hq4, by dsimp [c', s1] at ht4 ⊢; omega, hFrAll⟩

/-- Adversary-halt entry execution of `flatAdvHaltCode` starting at `basePC`: extracts
`b := decodeOrDefault false (unpackWords w c.data.mem (regs regAPtr) (regs regALen))` into `bitReg`,
loads `[b]` at `dstBank`, and sets `phaseReg := phaseVal` in `≤ 11` steps. -/
theorem flatAdvHaltCode_exec_halt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_A w slotWords dstBank phaseVal maxTime basePC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {bitReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hBitNeSys : ∀ k hk, bitReg ≠ sysReg k hk)
    (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
    (hPhNeBit : phaseReg ≠ bitReg)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg))
    (snap : RAMSnapshot r₀)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w)
    (hFitPh : Fits w phaseVal)
    (hMemSnap : ∀ u < bankSz w, c.data.mem (dstBank + u) = snap.data.mem u)
    (hTime : c.time + 11 ≤ maxTime) :
    let b := decodeOrDefault false (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))
    ∃ (c₀ : RAMCfg r₀) (c' : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      ramLoad w snap [b] = some c₀ ∧
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 12 ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c'.data.regs bitReg = (if b then 1 else 0) ∧
      c'.data.regs phaseReg = phaseVal ∧
      (∀ u < bankSz w, c'.data.mem (dstBank + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < dstBank ∨ dstBank + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 11 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([bitReg, regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨hP02, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  obtain ⟨s5, eExt, hpc5, hBit5, hFr5, hmem5, hq5, _, htc5, ht5⟩ :=
    extractBoolBitCode_exec (spec := spec) (w := w) (maxTime := maxTime) hw1
      (hBitNeSys 0 (by decide)).symm (hBitNeSys 1 (by decide)).symm
      (hBitNeSys 10 (by decide)).symm (hBitNeSys 11 (by decide)).symm
      hP0 c hpc hGInv.hZero hGInv.hOne (by omega)
  let s6 := RAMCfg.mk (basePC + 7) s5.data (s5.time + 1) s5.queries s5.touched
  have eJmp : ramExec (spec := spec) w p maxTime s5 = ramExec w p maxTime s6 := by
    simpa [s6, hpc5] using exec_jump (spec := spec) (maxTime := maxTime) s5
      (by rw [hpc5]; simpa [extractBoolBitCode_length] using hP1 0 (by simp)) (by omega)
  have hGS6 : GlobalStateInv w s6 := mkGlobalStateInv_of_frame (W := [bitReg]) hGInv
    (fun rg hrg => hFr5 rg (by simpa using hrg))
    (fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact notCore_of_ne_sys hBitNeSys)
    (fun a => by change s5.data.mem a < 2 ^ w; rw [hmem5]; exact hGInv.hMemFits a)
    (fun a ha => by rcases Finset.mem_insert.1 (htc5 ha) with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0)
  obtain ⟨c₀, c', hLoad, eTail, hG', hpc', hpc0, ht0, hq0, hregs0, hBit', hPh', hMemIn, hMemOut, hq', ht', hFr'⟩ :=
    flatAdvHaltCode_exec_load (spec := spec) (maxTime := maxTime) G_geom hBitNeSys hPhNeSys hPhNeBit hDstBank hProg snap _ s6 hGS6 rfl
      hBit5 hFitPh (fun u hu => by change s5.data.mem _ = _; rw [hmem5]; exact hMemSnap u hu) (by dsimp [s6]; omega)
  refine ⟨c₀, c', hLoad, eExt.trans (eJmp.trans eTail), hG', hpc', hpc0, ht0, hq0, hregs0,
    hBit', hPh', hMemIn, fun a ha => (hMemOut a ha).trans (by change s5.data.mem a = _; rw [hmem5]),
    by rw [hq']; exact hq5, by dsimp [s6] at ht'; omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nB, nBk, nT1, nPh⟩
      exact (hFr' rg (by simp [nBk, nT1, nPh])).trans (hFr5 rg nB)⟩

/-- Fuel-zero entry execution of `flatAdvHaltCode` starting at `basePC + 6`: sets `bitReg := 0`,
loads `[false]` at `dstBank`, and sets `phaseReg := phaseVal` in `≤ 6` steps. -/
theorem flatAdvHaltCode_exec_fuelZero {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_A w slotWords dstBank phaseVal maxTime basePC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {bitReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hBitNeSys : ∀ k hk, bitReg ≠ sysReg k hk)
    (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
    (hPhNeBit : phaseReg ≠ bitReg)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg))
    (snap : RAMSnapshot r₀)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC + 6)
    (hFitPh : Fits w phaseVal)
    (hMemSnap : ∀ u < bankSz w, c.data.mem (dstBank + u) = snap.data.mem u)
    (hTime : c.time + 6 ≤ maxTime) :
    ∃ (c₀ : RAMCfg r₀) (c' : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      ramLoad w snap [false] = some c₀ ∧
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 12 ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c'.data.regs bitReg = 0 ∧
      c'.data.regs phaseReg = phaseVal ∧
      (∀ u < bankSz w, c'.data.mem (dstBank + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < dstBank ∨ dstBank + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 6 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([bitReg, regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP02, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
  obtain ⟨_, hP1⟩ := ProgAt.split_append hP01
  let s1 := RAMCfg.mk (basePC + 7) (c.data.set bitReg 0) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; simpa [extractBoolBitCode_length, Nat.add_assoc] using hP1 1 (by simp))
      (Nat.two_pow_pos w) (by omega)
  have hGS1 : GlobalStateInv w s1 := mkGlobalStateInv_of_frame (W := [bitReg]) hGInv
    (fun rg hrg => by simp [s1, RAMData.set, Function.update_of_ne (by simpa using hrg)])
    (fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact notCore_of_ne_sys hBitNeSys)
    hGInv.hMemFits hGInv.hTouched
  obtain ⟨c₀, c', hLoad, eTail, hG', hpc', hpc0, ht0, hq0, hregs0, hBit', hPh', hMemIn, hMemOut, hq', ht', hFr'⟩ :=
    flatAdvHaltCode_exec_load (spec := spec) (maxTime := maxTime) G_geom hBitNeSys hPhNeSys hPhNeBit hDstBank hProg snap false s1 hGS1 rfl
      (by simp [s1, RAMData.set]) hFitPh hMemSnap (by dsimp [s1]; omega)
  refine ⟨c₀, c', hLoad, e0.trans eTail, hG', hpc', hpc0, ht0, hq0, hregs0, by simpa using hBit',
    hPh', hMemIn, hMemOut, hq', by dsimp [s1] at ht'; omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nB, nBk, nT1, nPh⟩
      exact (hFr' rg (by simp [nBk, nT1, nPh])).trans (by simp [s1, RAMData.set, Function.update_of_ne nB])⟩

end AdvQGadgets

/-! ## §2. `R_pref.handlePreP` Tag Splitter (`flatPreExitCode`) -/

section PreExitGadget

/-- `64`-instruction `R_pref.handlePreP` output tag splitter:
inspects bit `0` of `mem[regAPtr]` (`outBits` in Bank `2`):
- bit `0 = 1` (`true :: chBits`): sets `fcPaused := 1`, shifts right 1 into `flatSlot 3`,
  sets `(regAPtr, regALen) := (flatSlot 3, chBits.length)`, jumps to `extractCtxPC`;
- bit `0 = 0` (`false :: respBits`): shifts right 1 into `flatSlot 3`, sets
  `(regAPtr, regALen) := (flatSlot 3, respBits.length)`, jumps to `contPC`. -/
@[expose] def flatPreExitCode {r_A : ℕ} (w slotWords basePC extractCtxPC contPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  [ .load regTmp1 regAPtr,
    .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) (basePC + 34),
    .const fcPaused 1,
    .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .const regStage (flatSlot w slotWords 3) ] ++
  wordShiftRight1PackCode (basePC + 7) ++
  [ .const regAPtr (flatSlot w slotWords 3),
    .copy regALen regSrcB,
    .jump extractCtxPC,
    .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .const regStage (flatSlot w slotWords 3) ] ++
  wordShiftRight1PackCode (basePC + 37) ++
  [ .const regAPtr (flatSlot w slotWords 3),
    .copy regALen regSrcB,
    .jump contPC ]

@[simp] theorem flatPreExitCode_length {r_A : ℕ} (w slotWords basePC extractCtxPC contPC : ℕ) :
    (flatPreExitCode (r_A := r_A) w slotWords basePC extractCtxPC contPC).length = 64 := by
  simp [flatPreExitCode, wordShiftRight1PackCode_length]

theorem flatPreExitCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords basePC extractCtxPC contPC : ℕ)
    (hExt : tgtOK extractCtxPC) (hCont : tgtOK contPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 64 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatPreExitCode w slotWords basePC extractCtxPC contPC) := by
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, fcPaused, isProt_flatCtrl, isProt_regTmp1, isProt_regOutPtr,
      isProt_regOutLen, isProt_regStage, hIn (basePC + 34) (by omega) (by omega)]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 7)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regAPtr, isProt_regALen, isProt_regOutPtr,
      isProt_regOutLen, isProt_regStage, hExt]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 37)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regAPtr, isProt_regALen, hCont]

theorem flatPreExitCode_progSmallC {r_A w slotWords basePC extractCtxPC contPC : ℕ}
    (G_geom : BankGeom w slotWords)
    (hExt : extractCtxPC < immCapC) (hCont : contPC < immCapC) (hEnd : basePC + 64 < immCapC) :
    ProgSmallC (flatPreExitCode (r_A := r_A) w slotWords basePC extractCtxPC contPC) := by
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have hS3 : flatSlot w slotWords 3 < immCapC := flatSlot_lt_immCapC G_geom (by decide)
  refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcPaused, c1, hS3, show basePC + 34 < immCapC by omega]
  · exact wordShiftRight1PackCode_progSmallC (basePC := basePC + 7) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hS3, hExt]
  · exact wordShiftRight1PackCode_progSmallC (basePC := basePC + 37) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hS3, hCont]

theorem flatPreExitCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC extractCtxPC contPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatPreExitCode w slotWords basePC extractCtxPC contPC))
    (tag : Bool) (tl : List Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = tag :: tl)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 3 * bankSz w)
    (hTlSlot : wordsFor w tl.length ≤ slotWords)
    (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (11 * (tl.length / w) + 24) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = (if tag then extractCtxPC else contPC) ∧
      c'.data.regs regAPtr = flatSlot w slotWords 3 ∧
      c'.data.regs regALen = tl.length ∧
      (tag = true → c'.data.regs fcPaused = 1) ∧
      (tag = false → c'.data.regs fcPaused = c.data.regs fcPaused) ∧
      c'.data.mem = writeWords c.data.mem (flatSlot w slotWords 3) (packBits w tl) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (11 * (tl.length / w) + 24) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([fcPaused, regAPtr, regALen, regOutPtr, regOutLen, regStage,
               regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hLenEq : c.data.regs regALen = tl.length + 1 := by
    have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hUnp] at h1; simp at h1; omega
  have hBit0 := bit0_of_unpackWords_cons hw0 hUnp
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hAPtrLt : c.data.regs regAPtr < 15 * bankSz w := by
    have : 1 ≤ wordsFor w (c.data.regs regALen) := by rw [hLenEq, wordsFor_succ hw0]; omega
    omega
  let tailT : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)] ++
      wordShiftRight1PackCode (basePC + 7) ++
      [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump extractCtxPC]
  let tailF : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)] ++
      wordShiftRight1PackCode (basePC + 37) ++
      [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump contPC]
  have hSplit : flatPreExitCode (r_A := r_A) w slotWords basePC extractCtxPC contPC =
      [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
       .branch (.eq regTmp1 regZero) (basePC + 34), .const fcPaused 1] ++ (tailT ++ tailF) := by
    simp [flatPreExitCode, tailT, tailF, List.append_assoc]
  rw [hSplit] at hProg
  obtain ⟨hP0, hPTF⟩ := ProgAt.split_append hProg
  obtain ⟨hPT, hPF⟩ := ProgAt.split_append hPTF
  have hPT' : ProgAt p (basePC + 4) tailT := by simpa using hPT
  have hPF' : ProgAt p (basePC + 34) tailF := by
    simpa [tailT, wordShiftRight1PackCode_length, Nat.add_assoc] using hPF
  have hAndVal : (c.data.mem (c.data.regs regAPtr) &&& 1) = (if tag then 1 else 0) := by
    rw [Nat.and_one_is_mod, hBit0]
  cases tag with
  | true =>
      have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime)
        [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
         .branch (.eq regTmp1 regZero) (basePC + 34), .const fcPaused 1] c hP0 hpc (by simp; omega)
        ⟨trivial,
         by simpa [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hGInv.hOne, hAndVal] using hFit1,
         by simp [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
              Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hGInv.hOne, hGInv.hZero, hAndVal],
         hFit1, trivial⟩
      let s4 := straightCfgRun [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
        .branch (.eq regTmp1 regZero) (basePC + 34), .const fcPaused 1] c
      have hS4_fr : ∀ rg : FG r_A, rg ≠ regTmp1 → rg ≠ fcPaused → s4.data.regs rg = c.data.regs rg :=
        fun rg h1' h2' => straightCfgRun_reg_frame _ c rg (by simp [writtenRegs, instrWrittenRegs, h1', h2'])
      have hGS4 : GlobalStateInv w s4 := mkGlobalStateInv_of_frame (W := [regTmp1, fcPaused]) hGInv
        (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hS4_fr rg hrg.1 hrg.2)
        (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                          rcases hrg with rfl | rfl; exact notCore_sys (by decide); exact notCore_flatCtrl _)
        hGInv.hMemFits
        (fun a ha => by
          dsimp [s4, straightCfgRun, straightCfgStep] at ha
          rcases Finset.mem_insert.1 ha with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0)
      have hS4_AP : s4.data.regs regAPtr = c.data.regs regAPtr := hS4_fr regAPtr (sysReg_ne (by decide)) (flatCtrl_ne_sys 2 (by decide) 10 (by decide)).symm
      have hS4_AL : s4.data.regs regALen = c.data.regs regALen := hS4_fr regALen (sysReg_ne (by decide)) (flatCtrl_ne_sys 2 (by decide) 11 (by decide)).symm
      obtain ⟨c', eT, hG', hpc', hAP', hAL', hmem', hq', ht', hFr'⟩ :=
        flatPreExitTail_exec (spec := spec) (maxTime := maxTime) G_geom (by simpa [tailT, Nat.add_assoc] using hPT')
          true tl s4 hGS4 (by rw [straightCfgRun_pc _ c rfl, hpc]; rfl)
          (by rw [hS4_AP, hS4_AL]; exact hUnp) (by rw [hS4_AP, hS4_AL]; exact hSrcEnd)
          hTlSlot (by rw [hS4_AL]; exact hFitLen) (by rw [straightCfgRun_time _ c rfl]; simp; omega)
      refine ⟨c', (dPre.ramExec_eq (spec := spec)).trans eT, hG', hpc', hAP', hAL',
        fun _ => (hFr' fcPaused (by simp [fcPaused, flatCtrl_ne_sys])).trans
          (by simp [s4, straightCfgRun, straightCfgStep, RAMData.set]),
        fun h => Bool.noConfusion h, hmem', hq',
        by rw [straightCfgRun_time _ c rfl] at ht'; simp at ht'; omega, fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          rcases hrg with ⟨nFP, nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
          exact (hFr' rg (by simp [nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3])).trans (hS4_fr rg nT1 nFP)⟩
  | false =>
      have hP0' : ProgAt p basePC [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
          .branch (.eq regTmp1 regZero) (basePC + 34)] :=
        (ProgAt.split_append (s₁ := [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
          .branch (.eq regTmp1 regZero) (basePC + 34)]) (s₂ := [.const fcPaused 1]) hP0).1
      have dPre := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime)
        [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne] regTmp1 regZero c hP0' hpc (by simp; omega)
        ⟨trivial,
         by simp only [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hGInv.hOne, hAndVal]
            exact Nat.two_pow_pos w,
         trivial⟩
        (by simp [straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
              Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hGInv.hOne, hGInv.hZero, hAndVal])
      let s2 := straightCfgRun [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne] c
      let s34 : RAMCfg (linkRegs rChain (flatRShift + r_A)) := ⟨basePC + 34, s2.data, s2.time + 1, s2.queries, s2.touched⟩
      have hS34_fr : ∀ rg : FG r_A, rg ≠ regTmp1 → s34.data.regs rg = c.data.regs rg :=
        fun rg h1' => straightCfgRun_reg_frame _ c rg (by simp [writtenRegs, instrWrittenRegs, h1'])
      have hGS34 : GlobalStateInv w s34 := mkGlobalStateInv_of_frame (W := [regTmp1]) hGInv
        (fun rg hrg => hS34_fr rg (by simpa using hrg))
        (fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact notCore_sys (by decide))
        hGInv.hMemFits
        (fun a ha => by
          dsimp [s34, s2, straightCfgRun, straightCfgStep] at ha
          rcases Finset.mem_insert.1 ha with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0)
      have hS34_AP : s34.data.regs regAPtr = c.data.regs regAPtr := hS34_fr regAPtr (sysReg_ne (by decide))
      have hS34_AL : s34.data.regs regALen = c.data.regs regALen := hS34_fr regALen (sysReg_ne (by decide))
      obtain ⟨c', eT, hG', hpc', hAP', hAL', hmem', hq', ht', hFr'⟩ :=
        flatPreExitTail_exec (spec := spec) (maxTime := maxTime) G_geom (by simpa [tailF, Nat.add_assoc] using hPF')
          false tl s34 hGS34 rfl
          (by rw [hS34_AP, hS34_AL]; exact hUnp) (by rw [hS34_AP, hS34_AL]; exact hSrcEnd)
          hTlSlot (by rw [hS34_AL]; exact hFitLen) (by dsimp [s34]; rw [straightCfgRun_time _ c rfl]; simp; omega)
      refine ⟨c', (dPre.ramExec_eq (spec := spec)).trans eT, hG', hpc', hAP', hAL',
        fun h => Bool.noConfusion h,
        fun _ => (hFr' fcPaused (by simp [fcPaused, flatCtrl_ne_sys])).trans (hS34_fr fcPaused (flatCtrl_ne_sys 2 (by decide) 16 (by decide))),
        hmem', hq', by dsimp [s34] at ht'; rw [straightCfgRun_time _ c rfl] at ht'; simp at ht'; omega, fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          rcases hrg with ⟨_, nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
          exact (hFr' rg (by simp [nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3])).trans (hS34_fr rg nT1)⟩

end PreExitGadget

/-! ## §3. Stage-2 `R_pref` `MPrimGA + SessGA` Router (`flatR2SessBridgeCode`) & Return (`flatR2SessRetCode`) -/

section R2SessGadgets

/-- `60`-instruction Stage-2 `R_pref` query router (`MPrimGA + SessGA`):
saves `(fcR2SaveRet, fcR2SaveOut) := (regRetIdx, regAOut)`, inspects bit `0` of `mem[regAPtr]`:
- bit `0 = 0` (`MPrimGA`): jumps to `primCallPC`;
- bit `0 = 1` (`SessGA` `true :: sqBits`): saves `true :: sqBits` in `flatSlot 1` (`fcR2SaveQLen`),
  strips bit `0` into `upGQSlot w slotWords 0`, sets `(regOutPtr, regOutLen) := (upGQSlot 0, sqBits.length)`,
  and jumps to `qUpPC`. -/
@[expose] def flatR2SessBridgeCode {r_A : ℕ} (w slotWords basePC primCallPC qUpPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  [ .copy fcR2SaveRet regRetIdx,
    .copy fcR2SaveOut regAOut,
    .load regTmp1 regAPtr,
    .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) primCallPC,
    .copy fcR2SaveQLen regALen,
    .const regOutPtr (flatSlot w slotWords 1),
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (basePC + 8) ++
  [ .const regOutPtr (flatSlot w slotWords 1),
    .copy regOutLen fcR2SaveQLen,
    .const regStage (upGQSlot w slotWords 0) ] ++
  wordShiftRight1PackCode (basePC + 33) ++
  [ .const regOutPtr (upGQSlot w slotWords 0),
    .copy regOutLen regSrcB,
    .jump qUpPC ]

@[simp] theorem flatR2SessBridgeCode_length {r_A : ℕ} (w slotWords basePC primCallPC qUpPC : ℕ) :
    (flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC).length = 60 := by
  simp [flatR2SessBridgeCode, streamAppendCode_length, wordShiftRight1PackCode_length]

theorem flatR2SessBridgeCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords basePC primCallPC qUpPC : ℕ)
    (hPrim : tgtOK primCallPC) (hQUp : tgtOK qUpPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 60 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC) := by
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, isProt_flatCtrl,
      isProt_regTmp1, isProt_regOutPtr, isProt_regSrcB, hPrim]
  · exact streamAppendCode_progAllowed regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 8) rfl rfl rfl rfl rfl
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regOutPtr, isProt_regOutLen, isProt_regStage]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 33)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regOutPtr, isProt_regOutLen, hQUp]

theorem flatR2SessBridgeCode_progSmallC {r_A w slotWords basePC primCallPC qUpPC : ℕ}
    (G_geom : BankGeom w slotWords)
    (hPrim : primCallPC < immCapC) (hQUp : qUpPC < immCapC) (hEnd : basePC + 60 < immCapC) :
    ProgSmallC (flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS1 : flatSlot w slotWords 1 < immCapC := flatSlot_lt_immCapC G_geom (by decide)
  have hUp : upGQSlot w slotWords 0 < immCapC := G_geom.slot_lt_immCap (by decide)
  refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR2SaveOut, fcR2SaveRet,
      fcR2SaveQLen, hPrim, hS1, c0]
  · exact streamAppendCode_progSmallC regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 8)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR2SaveQLen, hS1, hUp]
  · exact wordShiftRight1PackCode_progSmallC (basePC := basePC + 33) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hUp, hQUp]

/-- `MPrimGA` (`bit 0 = 0`) execution of `flatR2SessBridgeCode`: saves `(fcR2SaveRet, fcR2SaveOut)`
and jumps to `primCallPC` in `5` steps. -/
theorem flatR2SessBridgeCode_exec_mprim {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC primCallPC qUpPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC))
    (tl : List Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = primCallPC ∧
      c'.data.regs fcR2SaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcR2SaveOut = c.data.regs regAOut ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.time = c.time + 5 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([fcR2SaveRet, fcR2SaveOut, regTmp1] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hBit0 := bit0_of_unpackWords_cons hw0 hUnp
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut,
     .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
  have hP0 : ProgAt p basePC (pre ++ [.branch (.eq regTmp1 regZero) primCallPC]) := by
    have hSp : flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC =
        (pre ++ [.branch (.eq regTmp1 regZero) primCallPC]) ++
        ([.copy fcR2SaveQLen regALen, .const regOutPtr (flatSlot w slotWords 1), .const regSrcB 0] ++
          streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
            regCur regTmp1 regTmp2 regTmp3 (basePC + 8) ++
          [.const regOutPtr (flatSlot w slotWords 1), .copy regOutLen fcR2SaveQLen,
           .const regStage (upGQSlot w slotWords 0)] ++
          wordShiftRight1PackCode (basePC + 33) ++
          [.const regOutPtr (upGQSlot w slotWords 0), .copy regOutLen regSrcB, .jump qUpPC]) := by
      simp [flatR2SessBridgeCode, pre, List.append_assoc]
    rw [hSp] at hProg; exact (ProgAt.split_append hProg).1
  have hAnd0 : (c.data.mem (c.data.regs regAPtr) &&& 1) = 0 := by rw [Nat.and_one_is_mod, hBit0]; rfl
  have dPre := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime) pre regTmp1 regZero c hP0 hpc
    (by simp [pre]; omega)
    ⟨trivial, trivial, trivial,
     by simp only [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval, fcR2SaveRet, fcR2SaveOut,
          Function.update_self,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 1 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 1 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 10 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 10 (by decide)).symm,
          hGInv.hOne, hAnd0]
        exact Nat.two_pow_pos w, trivial⟩
    (by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval, fcR2SaveRet, fcR2SaveOut,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1),
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 0 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 0 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 1 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 1 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 10 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 10 (by decide)).symm,
          hGInv.hOne, hGInv.hZero, hAnd0])
  let s4 := straightCfgRun pre c
  let c' : RAMCfg (linkRegs rChain (flatRShift + r_A)) := ⟨primCallPC, s4.data, s4.time + 1, s4.queries, s4.touched⟩
  have hFr : ∀ rg : FG r_A, rg ∉ ([fcR2SaveRet, fcR2SaveOut, regTmp1] : List _) → c'.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by
      simp only [pre, writtenRegs, instrWrittenRegs, List.cons_append, List.nil_append,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢
      exact ⟨hrg.1, hrg.2.1, hrg.2.2, hrg.2.2⟩)
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFr
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl; exact notCore_flatCtrl _; exact notCore_flatCtrl _; exact notCore_sys (by decide))
    hGInv.hMemFits
    (fun a ha => by
      dsimp [c', s4, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut, regAPtr] at ha
      rw [Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 10 (by decide)).symm,
        Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 10 (by decide)).symm] at ha
      rcases Finset.mem_insert.1 ha with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0)
  refine ⟨c', dPre.ramExec_eq (spec := spec), hG', rfl,
    by simp [c', s4, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut,
        Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 16 (by decide)),
        Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 18) (c₂ := 17) (by decide) (by decide) (by decide))],
    by simp [c', s4, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut,
        Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 16 (by decide)),
        Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 12 (by decide)).symm],
    rfl, rfl, by dsimp [c']; rw [straightCfgRun_time pre c rfl]; rfl, hFr⟩

/-- `SessGA` (`bit 0 = 1`, `true :: sqBits`) execution of `flatR2SessBridgeCode`: saves `true :: sqBits`
to `flatSlot 1`, strips bit `0` into `upGQSlot w slotWords 0`, sets `(regOutPtr, regOutLen) :=
(upGQSlot 0, sqBits.length)`, and jumps to `qUpPC` in `≤ 21 * (sqBits.length + 1) + 11 * (sqBits.length / w) + 32` steps. -/
theorem flatR2SessBridgeCode_exec_sess {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC primCallPC qUpPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC))
    (sqBits : List Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: sqBits)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 3 * bankSz w)
    (hLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords)
    (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (21 * (sqBits.length + 1) + 11 * (sqBits.length / w) + 32) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = qUpPC ∧
      c'.data.regs fcR2SaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcR2SaveOut = c.data.regs regAOut ∧
      c'.data.regs fcR2SaveQLen = sqBits.length + 1 ∧
      c'.data.regs regOutPtr = upGQSlot w slotWords 0 ∧
      c'.data.regs regOutLen = sqBits.length ∧
      c'.data.mem = writeWords (writeWords c.data.mem (flatSlot w slotWords 1) (packBits w (true :: sqBits)))
        (upGQSlot w slotWords 0) (packBits w sqBits) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (sqBits.length + 1) + 11 * (sqBits.length / w) + 32) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regOutPtr, regOutLen, regStage,
               regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hLenEq : c.data.regs regALen = sqBits.length + 1 := by
    have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hUnp] at h1; simp at h1; omega
  have hBit0 := bit0_of_unpackWords_cons hw0 hUnp
  have hS1Ge : 3 * bankSz w ≤ flatSlot w slotWords 1 := flatSlot_ge_three_bank w slotWords 1
  have hS1End : flatSlot w slotWords 1 + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 1) (by decide); omega
  have hUpGe : 14 * bankSz w ≤ upGQSlot w slotWords 0 := by unfold upGQSlot slotBase; omega
  have hUpEnd : upGQSlot w slotWords 0 + wordsFor w sqBits.length ≤ 15 * bankSz w := by
    have := G_geom.hSlot_fit
    have hWL : wordsFor w sqBits.length ≤ wordsFor w (c.data.regs regALen) := wordsFor_mono w (by omega)
    unfold upGQSlot slotBase; omega
  have hFitUp : Fits w (upGQSlot w slotWords 0) := by unfold Fits; omega
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hAPtrLt : c.data.regs regAPtr < 15 * bankSz w := by
    have : 1 ≤ wordsFor w (c.data.regs regALen) := by rw [hLenEq, wordsFor_succ hw0]; omega
    omega
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut, .load regTmp1 regAPtr,
     .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC,
     .copy fcR2SaveQLen regALen]
  let segSA : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr (flatSlot w slotWords 1), .const regSrcB 0] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (basePC + 8)
  let segSh : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr (flatSlot w slotWords 1), .copy regOutLen fcR2SaveQLen,
     .const regStage (upGQSlot w slotWords 0)] ++ wordShiftRight1PackCode (basePC + 33)
  let suf : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr (upGQSlot w slotWords 0), .copy regOutLen regSrcB]
  have hSplit : flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC =
      pre ++ (segSA ++ (segSh ++ (suf ++ [.jump qUpPC]))) := by
    simp [flatR2SessBridgeCode, pre, segSA, segSh, suf, List.append_assoc]
  rw [hSplit] at hProg
  obtain ⟨hP0, hP123⟩ := ProgAt.split_append hProg
  obtain ⟨hP1, hP23⟩ := ProgAt.split_append hP123
  obtain ⟨hP2, hP3⟩ := ProgAt.split_append hP23
  have hP1' : ProgAt p (basePC + 6) segSA := by simpa [pre] using hP1
  have hP2' : ProgAt p (basePC + 30) segSh := by simpa [pre, segSA, streamAppendCode_length, Nat.add_assoc] using hP2
  have hP3' : ProgAt p (basePC + 57) (suf ++ [.jump qUpPC]) := by
    simpa [pre, segSA, segSh, streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP3
  have hAnd1 : (c.data.mem (c.data.regs regAPtr) &&& 1) = 1 := by rw [Nat.and_one_is_mod, hBit0]; rfl
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨trivial, trivial, trivial,
     by simpa [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval, fcR2SaveRet, fcR2SaveOut,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 1 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 1 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 10 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 10 (by decide)).symm,
          hGInv.hOne, hAnd1] using hFit1,
     by simp [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval, fcR2SaveRet, fcR2SaveOut,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1),
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 0 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 0 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 1 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 1 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 10 (by decide)).symm,
          Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 10 (by decide)).symm,
          hGInv.hOne, hGInv.hZero, hAnd1],
     trivial, trivial⟩
  let s6 := straightCfgRun pre c
  have hS6_pc : s6.pc = basePC + 6 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have hS6_t : s6.time = c.time + 6 := straightCfgRun_time pre c rfl
  have hS6_m : s6.data.mem = c.data.mem := straightCfgRun_mem pre c rfl
  have hS6_q : s6.queries = c.queries := straightCfgRun_queries pre c
  have hS6_fr : ∀ rg : FG r_A, rg ∉ ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regTmp1] : List _) →
      s6.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by
      simp only [pre, writtenRegs, instrWrittenRegs, List.cons_append, List.nil_append, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢
      exact ⟨hrg.1, hrg.2.1, hrg.2.2.2, hrg.2.2.2, hrg.2.2.1⟩)
  have hS6_sys : ∀ k hk, k ≠ 16 → s6.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk h16 =>
    hS6_fr _ (by simp [fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, (flatCtrl_ne_sys _ _ k hk).symm,
      show sysReg k hk ≠ regTmp1 from sysReg_ne h16])
  have hS6_SR : s6.data.regs fcR2SaveRet = c.data.regs regRetIdx := by
    simp [s6, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen,
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 18) (c₂ := 19) (by decide) (by decide) (by decide)),
      Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 16 (by decide)),
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 18) (c₂ := 17) (by decide) (by decide) (by decide))]
  have hS6_SO : s6.data.regs fcR2SaveOut = c.data.regs regAOut := by
    simp [s6, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen,
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 17) (c₂ := 19) (by decide) (by decide) (by decide)),
      Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 16 (by decide)),
      Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 12 (by decide)).symm]
  have hS6_SQ : s6.data.regs fcR2SaveQLen = c.data.regs regALen := by
    simp [s6, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen,
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp1),
      Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 11 (by decide)).symm,
      Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 11 (by decide)).symm]
  have hS6_AP : s6.data.regs regAPtr = c.data.regs regAPtr := hS6_sys 10 (by decide) (by decide)
  have hS6_AL : s6.data.regs regALen = c.data.regs regALen := hS6_sys 11 (by decide) (by decide)
  obtain ⟨s30, eSA, hpc30, _, hmem30, hq30, htc30, ht30, hFr30⟩ :=
    step_streamToSlot (spec := spec) (maxTime := maxTime) hw0 (by simpa [segSA, Nat.add_assoc] using hP1') s6 hS6_pc
      ((hS6_sys 0 (by decide) (by decide)).trans hGInv.hZero) ((hS6_sys 1 (by decide) (by decide)).trans hGInv.hOne)
      ((hS6_sys 2 (by decide) (by decide)).trans hGInv.hW)
      (by rw [hS6_AP, hS6_AL]; omega) (by rw [hS6_AL]; exact hFitLen)
      (by rw [hS6_AP, hS6_AL]; unfold Fits; omega) (by rw [hS6_AL]; unfold Fits; omega)
      (by rw [hS6_AL, hLenEq, hS6_t]; omega)
  rw [hS6_AP, hS6_AL, hS6_m, hUnp] at hmem30
  rw [hS6_AP, hS6_AL] at htc30; rw [hS6_AL, hS6_t] at ht30; rw [hS6_q] at hq30
  have hS30_SQ : s30.data.regs fcR2SaveQLen = c.data.regs regALen :=
    (hFr30 _ (by simp [fcR2SaveQLen, flatCtrl_ne_sys])).trans hS6_SQ
  have hMem30Fits : ∀ a, s30.data.mem a < 2 ^ w := fun a => by
    rw [hmem30]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a
  obtain ⟨s57, eSh, hpc57, _, hSB57, hmem57, hq57, htc57, ht57, hFr57⟩ :=
    step_shiftSlot (spec := spec) (maxTime := maxTime) fcR2SaveQLen (flatCtrl_ne_sys 19 (by decide) 14 (by decide))
      hw2 (by simpa [segSh, Nat.add_assoc] using hP2') s30 (by omega)
      ((hFr30 regZero (by simp [sysReg_ne])).trans ((hS6_sys 0 (by decide) (by decide)).trans hGInv.hZero))
      ((hFr30 regOne (by simp [sysReg_ne])).trans ((hS6_sys 1 (by decide) (by decide)).trans hGInv.hOne))
      ((hFr30 regW (by simp [sysReg_ne])).trans ((hS6_sys 2 (by decide) (by decide)).trans hGInv.hW))
      hMem30Fits (by rw [hS30_SQ, hLenEq]; omega) (by rw [hS30_SQ]; exact hFitLen)
      (by rw [hS30_SQ]; omega) (by rw [hS30_SQ]; unfold Fits; omega)
      (by rw [hS30_SQ, hLenEq, Nat.add_sub_cancel]; unfold Fits; omega)
      (by rw [hS30_SQ, hLenEq, Nat.add_sub_cancel]; omega)
  rw [hS30_SQ, hLenEq, Nat.add_sub_cancel] at hSB57 ht57
  rw [hS30_SQ, hmem30, hLenEq, ← List.length_cons (a := true) (as := sqBits),
    unpackWords_writeWords_packBits hw0] at hmem57
  rw [hS30_SQ] at htc57; rw [hq30] at hq57
  simp only [List.drop_succ_cons, List.drop_zero] at hmem57
  have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) suf s57 hP3' (by omega)
    (by simp [suf]; omega) ⟨hFitUp, trivial, trivial⟩
  let s59 := straightCfgRun suf s57
  let c' : RAMCfg (linkRegs rChain (flatRShift + r_A)) := ⟨qUpPC, s59.data, s59.time + 1, s59.queries, s59.touched⟩
  have hS59_fr : ∀ rg : FG r_A, rg ≠ regOutPtr → rg ≠ regOutLen → c'.data.regs rg = s57.data.regs rg :=
    fun rg h1' h2' => straightCfgRun_reg_frame suf s57 rg (by simp [suf, writtenRegs, instrWrittenRegs, h1', h2'])
  have hFrAll : ∀ rg : FG r_A,
      rg ∉ ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regOutPtr, regOutLen, regStage,
             regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nSR, nSO, nSQ, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
    exact (hS59_fr rg nOP nOL).trans
      ((hFr57 rg (by simp [nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3])).trans
        ((hFr30 rg (by simp [nOP, nSB, nCu, nT1, nT2, nT3])).trans (hS6_fr rg (by simp [nSR, nSO, nSQ, nT1]))))
  have hS59_m : c'.data.mem = s57.data.mem := straightCfgRun_mem suf s57 rfl
  have hS59_tc : c'.touched = s57.touched := straightCfgRun_touched suf s57 rfl
  have hS59_t : s59.time = s57.time + 2 := straightCfgRun_time suf s57 rfl
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFrAll
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact notCore_flatCtrl _
        · exact notCore_flatCtrl _
        · exact notCore_flatCtrl _
        all_goals exact notCore_sys (by decide))
    (fun a => by rw [hS59_m, hmem57]; exact writeWords_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) _ _ a)
    (fun a ha => by
      rw [hS59_tc] at ha; have h1 := htc57 ha
      simp only [Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with (ha30 | haS1) | haUp
      · have h2 := htc30 ha30; simp only [Finset.mem_union, Finset.mem_Ico] at h2
        rcases h2 with (ha6 | haA) | haB
        · dsimp [s6, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut, regAPtr] at ha6
          rw [Function.update_of_ne (flatCtrl_ne_sys 17 (by decide) 10 (by decide)).symm,
            Function.update_of_ne (flatCtrl_ne_sys 18 (by decide) 10 (by decide)).symm] at ha6
          rcases Finset.mem_insert.1 ha6 with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0
        · omega
        · omega
      · omega
      · rw [hLenEq, Nat.add_sub_cancel] at haUp; omega)
  refine ⟨c', (((dPre.ramExec_eq (spec := spec)).trans eSA).trans eSh).trans (dSuf.ramExec_eq (spec := spec)),
    hG', rfl,
    (hS59_fr _ (flatCtrl_ne_sys 18 (by decide) 14 (by decide)) (flatCtrl_ne_sys 18 (by decide) 15 (by decide))).trans
      ((hFr57 _ (by simp [flatCtrl_ne_sys])).trans
        ((hFr30 _ (by simp [flatCtrl_ne_sys])).trans hS6_SR)),
    (hS59_fr _ (flatCtrl_ne_sys 17 (by decide) 14 (by decide)) (flatCtrl_ne_sys 17 (by decide) 15 (by decide))).trans
      ((hFr57 _ (by simp [flatCtrl_ne_sys])).trans
        ((hFr30 _ (by simp [flatCtrl_ne_sys])).trans hS6_SO)),
    (hS59_fr _ (flatCtrl_ne_sys 19 (by decide) 14 (by decide)) (flatCtrl_ne_sys 19 (by decide) 15 (by decide))).trans
      ((hFr57 _ (by simp [flatCtrl_ne_sys])).trans (hS30_SQ.trans hLenEq)),
    by simp [c', s59, suf, straightCfgRun, straightCfgStep, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)],
    by simp [c', s59, suf, straightCfgRun, straightCfgStep, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regOutPtr), hSB57],
    by rw [hS59_m, hmem57],
    by rw [show c'.queries = s57.queries from straightCfgRun_queries suf s57, hq57],
    by dsimp [c']; rw [hS59_t]; omega, hFrAll⟩

/-- `51`-instruction Stage-2 `SessGA` answer return bridge (`qRetOff`):
concatenates `flatSlot 1` (`true :: sqBits`, len `fcR2SaveQLen`) ++ `(regAPtr, regALen)` (`ansBits`
from Session parent in Banks `4..14`) into `fcR2SaveOut` (Bank `2`), leaving total length in `regOutLen`. -/
@[expose] def flatR2SessRetCode {r_A : ℕ} (w slotWords basePC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  [ .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .const regStage (flatSlot w slotWords 1),
    .copy regALen fcR2SaveQLen,
    .copy regAOut fcR2SaveOut ] ++
  concatPackToACode (basePC + 5) ++
  [ .copy regOutLen regSrcB ]

@[simp] theorem flatR2SessRetCode_length {r_A : ℕ} (w slotWords basePC : ℕ) :
    (flatR2SessRetCode (r_A := r_A) w slotWords basePC).length = 51 := by
  simp [flatR2SessRetCode, concatPackToACode_length]

theorem flatR2SessRetCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 51 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatR2SessRetCode w slotWords basePC) := by
  refine progAllowed_append (progAllowed_append ?_ ?_) ?_
  · simp [ProgAllowed, InstrAllowed, isProt_regOutPtr, isProt_regOutLen, isProt_regStage,
      isProt_regALen, isProt_regAOut]
  · exact concatPackToACode_progAllowed (basePC + 5) rfl rfl rfl rfl rfl
      (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regOutLen]

theorem flatR2SessRetCode_progSmallC {r_A w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hEnd : basePC + 51 < immCapC) :
    ProgSmallC (flatR2SessRetCode (r_A := r_A) w slotWords basePC) := by
  have hS1 : flatSlot w slotWords 1 < immCapC := flatSlot_lt_immCapC G_geom (by decide)
  refine progSmallC_append (progSmallC_append ?_ ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR2SaveQLen, fcR2SaveOut, hS1]
  · exact concatPackToACode_progSmallC (basePC := basePC + 5) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys]

theorem flatR2SessRetCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR2SessRetCode w slotWords basePC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs fcR2SaveQLen) ≤ slotWords)
    (hAnsGe : 4 * bankSz w ≤ c.data.regs regAPtr)
    (hAnsEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 15 * bankSz w)
    (hOutEnd : c.data.regs fcR2SaveOut + wordsFor w (c.data.regs fcR2SaveQLen + c.data.regs regALen) ≤ 3 * bankSz w)
    (hFitTot : Fits w (c.data.regs fcR2SaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcR2SaveQLen + c.data.regs regALen) + 11) ≤ maxTime) :
    let rawQBits := unpackWords w c.data.mem (flatSlot w slotWords 1) (c.data.regs fcR2SaveQLen)
    let ansBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 51 ∧
      c'.data.regs regOutLen = (rawQBits ++ ansBits).length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcR2SaveOut) (packBits w (rawQBits ++ ansBits)) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (c.data.regs fcR2SaveQLen + c.data.regs regALen) + 11) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
               regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  have hP2' : ProgAt p (basePC + 50) [.copy regOutLen regSrcB] := by
    simpa [concatPackToACode_length, Nat.add_assoc] using hP2
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide) (le_refl _)
      fcR2SaveQLen fcR2SaveOut (flatCtrl_ne_sys 19 (by decide)) (flatCtrl_ne_sys 17 (by decide))
      hP01 c hGInv hpc hQLenSlot (by omega) hAnsEnd hOutEnd hFitTot (by omega)
  have dSuf := straightCfgRun_dnq (w := w) (maxTime := maxTime) [.copy regOutLen regSrcB] s50
    hP2' hpc50 (by simp; omega) ⟨trivial, trivial⟩
  let c' := straightCfgRun [.copy regOutLen regSrcB] s50
  have hFrAll : ∀ rg : FG r_A, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3⟩
    exact (straightCfgRun_reg_frame [.copy regOutLen regSrcB] s50 rg
      (by simp [writtenRegs, instrWrittenRegs, nOL])).trans
      (hFr50 rg (by simp [nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3]))
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFrAll
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact notCore_sys (by decide))
    (fun a => by rw [show c'.data.mem = s50.data.mem from rfl, hmem50]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
    htc50
  refine ⟨c', eCore.trans (dSuf.ramExec_eq (spec := spec)), hG',
    by rw [straightCfgRun_pc _ s50 rfl, hpc50]; rfl,
    by simp [c', straightCfgRun, straightCfgStep, RAMData.set, hSB50],
    hmem50, hq50, by rw [straightCfgRun_time _ s50 rfl]; simp; omega, hFrAll⟩

end R2SessGadgets

/-! ## §4. CLI `R_adapt` `G₁` Query Bridge (`flatR1GameQCode`) & Return (`flatR1GameRetCode`) -/

section R1GameGadgets

/-- `87`-instruction CLI `R_adapt` query router & `G₁` bridge:
inspects bit `0` of `mem[regAPtr]` (`R_adapt` query in Bank `1`):
- bit `0 = 0` (`MPrimGA`): jumps to `primCallPC`;
- bit `0 = 1` (`G₁` `true :: g1Bits`): checks `fuelReg = 0` → `fuelZeroPC`, decrements `fuelReg`,
  saves `(fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen) := (regAOut, regRetIdx, regALen)`,
  saves `true :: g1Bits` in `flatSlot 2`, shifts right 1 into `flatSlot 4`, loads `g1Bits` into
  Bank `2` (`2 * bankSz w`) via `ramLoadAtBankCode`, and sets `fcR2SavePh := r2PhVal`. -/
@[expose] def flatR1GameQCode {r_A : ℕ}
    (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ)
    (fuelReg : Fin (linkRegs rChain (flatRShift + r_A))) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  [ .load regTmp1 regAPtr,
    .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) primCallPC,
    .branch (.eq fuelReg regZero) fuelZeroPC,
    .bin .sub fuelReg fuelReg regOne,
    .copy fcR1SaveOut regAOut,
    .copy fcR1SaveRet regRetIdx,
    .copy fcR1SaveQLen regALen,
    .const regOutPtr (flatSlot w slotWords 2),
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (basePC + 10) ++
  [ .const regOutPtr (flatSlot w slotWords 2),
    .copy regOutLen fcR1SaveQLen,
    .const regStage (flatSlot w slotWords 4) ] ++
  wordShiftRight1PackCode (basePC + 35) ++
  [ .copy regALen regSrcB,
    .const regBank (2 * bankSz w) ] ++
  ramLoadAtBankCode regStage regALen (basePC + 61) ++
  [ .const fcR2SavePh r2PhVal ]

@[simp] theorem flatR1GameQCode_length {r_A : ℕ}
    (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ)
    (fuelReg : Fin (linkRegs rChain (flatRShift + r_A))) :
    (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg).length = 87 := by
  simp [flatR1GameQCode, streamAppendCode_length, wordShiftRight1PackCode_length, ramLoadAtBankCode_length]

theorem flatR1GameQCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ)
    (fuelReg : Fin (linkRegs rChain (flatRShift + r_A)))
    (hFuel : isProtectedCapReg fuelReg = false)
    (hPrim : tgtOK primCallPC) (hFZ : tgtOK fuelZeroPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 87 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg) := by
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, hFuel, hPrim, hFZ, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen,
      isProt_flatCtrl, isProt_regTmp1, isProt_regOutPtr, isProt_regSrcB]
  · exact streamAppendCode_progAllowed regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 10) rfl rfl rfl rfl rfl
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regOutPtr, isProt_regOutLen, isProt_regStage]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 35)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regALen, isProt_regBank]
  · exact ramLoadAtBankCode_progAllowed regStage regALen (basePC + 61)
      rfl rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, fcR2SavePh, isProt_flatCtrl]

theorem flatR1GameQCode_progSmallC {r_A w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ}
    (G_geom : BankGeom w slotWords)
    (fuelReg : Fin (linkRegs rChain (flatRShift + r_A))) (hFuelSm : RegSmall fuelReg = true)
    (hPhVal : r2PhVal < immCapC) (hPrim : primCallPC < immCapC)
    (hFZ : fuelZeroPC < immCapC) (hEnd : basePC + 87 < immCapC) :
    ProgSmallC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS2 : flatSlot w slotWords 2 < immCapC := flatSlot_lt_immCapC G_geom (by decide)
  have hS4 : flatSlot w slotWords 4 < immCapC := flatSlot_lt_immCapC G_geom (by decide)
  have hB2 : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
  refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
    (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveOut, fcR1SaveRet,
      fcR1SaveQLen, hFuelSm, hPrim, hFZ, hS2, c0]
  · exact streamAppendCode_progSmallC regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 10)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveQLen, hS2, hS4]
  · exact wordShiftRight1PackCode_progSmallC (basePC := basePC + 35) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hB2]
  · exact ramLoadAtBankCode_progSmallC regStage regALen (basePC + 61)
      (regSmall_sys _) (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcR2SavePh, hPhVal]

/-- `MPrimGA` (`bit 0 = 0`) execution of `flatR1GameQCode`: jumps to `primCallPC` in `3` steps. -/
theorem flatR1GameQCode_exec_mprim {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {fuelReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (tl : List Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w)
    (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = primCallPC ∧ c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧ c'.time = c.time + 3 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hAnd0 : (c.data.mem (c.data.regs regAPtr) &&& 1) = 0 := by
    rw [Nat.and_one_is_mod, bit0_of_unpackWords_cons hw0 hUnp]; rfl
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
  have hP0 : ProgAt p basePC (pre ++ [.branch (.eq regTmp1 regZero) primCallPC]) := by
    obtain ⟨hP05, _⟩ := ProgAt.split_append hProg
    obtain ⟨hP04, _⟩ := ProgAt.split_append hP05
    obtain ⟨hP03, _⟩ := ProgAt.split_append hP04
    obtain ⟨hP02, _⟩ := ProgAt.split_append hP03
    obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
    obtain ⟨hP0', _⟩ := ProgAt.split_append hP01
    exact (ProgAt.split_append (s₁ := pre ++ [.branch (.eq regTmp1 regZero) primCallPC])
      (s₂ := [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
              .copy fcR1SaveOut regAOut, .copy fcR1SaveRet regRetIdx, .copy fcR1SaveQLen regALen,
              .const regOutPtr (flatSlot w slotWords 2), .const regSrcB 0]) hP0').1
  have dPre := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime) pre regTmp1 regZero c hP0 hpc
    (by simp [pre]; omega)
    ⟨trivial,
     by simp only [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_self,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hGInv.hOne, hAnd0]
        exact Nat.two_pow_pos w,
     trivial⟩
    (by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hGInv.hOne, hGInv.hZero, hAnd0])
  let s2 := straightCfgRun pre c
  let c' : RAMCfg (linkRegs rChain (flatRShift + r_A)) := ⟨primCallPC, s2.data, s2.time + 1, s2.queries, s2.touched⟩
  have hFr : ∀ rg : FG r_A, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg :=
    fun rg hne => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, hne])
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame (W := [regTmp1]) hGInv
    (fun rg hrg => hFr rg (by simpa using hrg))
    (fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact notCore_sys (by decide))
    hGInv.hMemFits
    (fun a ha => by
      dsimp [c', s2, pre, straightCfgRun, straightCfgStep] at ha
      rcases Finset.mem_insert.1 ha with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0)
  exact ⟨c', dPre.ramExec_eq (spec := spec), hG', rfl, rfl, rfl,
    by dsimp [c']; rw [straightCfgRun_time pre c rfl]; rfl, hFr⟩

/-- `G₁` (`bit 0 = 1`) fuel-zero execution of `flatR1GameQCode`: jumps to `fuelZeroPC` in `4` steps. -/
theorem flatR1GameQCode_exec_fuelZero {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {fuelReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hFuelNeT1 : fuelReg ≠ regTmp1)
    (hProg : ProgAt p basePC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (g1Bits : List Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: g1Bits)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w)
    (hF0 : c.data.regs fuelReg = 0)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = fuelZeroPC ∧ c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧ c'.time = c.time + 4 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hAnd1 : (c.data.mem (c.data.regs regAPtr) &&& 1) = 1 := by
    rw [Nat.and_one_is_mod, bit0_of_unpackWords_cons hw0 hUnp]; rfl
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC]
  have hP0 : ProgAt p basePC (pre ++ [.branch (.eq fuelReg regZero) fuelZeroPC]) := by
    obtain ⟨hP05, _⟩ := ProgAt.split_append hProg
    obtain ⟨hP04, _⟩ := ProgAt.split_append hP05
    obtain ⟨hP03, _⟩ := ProgAt.split_append hP04
    obtain ⟨hP02, _⟩ := ProgAt.split_append hP03
    obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
    obtain ⟨hP0', _⟩ := ProgAt.split_append hP01
    exact (ProgAt.split_append (s₁ := pre ++ [.branch (.eq fuelReg regZero) fuelZeroPC])
      (s₂ := [.bin .sub fuelReg fuelReg regOne, .copy fcR1SaveOut regAOut, .copy fcR1SaveRet regRetIdx,
              .copy fcR1SaveQLen regALen, .const regOutPtr (flatSlot w slotWords 2), .const regSrcB 0]) hP0').1
  have dPre := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime) pre fuelReg regZero c hP0 hpc
    (by simp [pre]; omega)
    ⟨trivial,
     by simpa [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hGInv.hOne, hAnd1] using hFit1,
     by simp [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hGInv.hOne, hGInv.hZero, hAnd1],
     trivial⟩
    (by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne hFuelNeT1,
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hF0, hGInv.hZero])
  let s3 := straightCfgRun pre c
  let c' : RAMCfg (linkRegs rChain (flatRShift + r_A)) := ⟨fuelZeroPC, s3.data, s3.time + 1, s3.queries, s3.touched⟩
  have hFr : ∀ rg : FG r_A, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg :=
    fun rg hne => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, hne])
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame (W := [regTmp1]) hGInv
    (fun rg hrg => hFr rg (by simpa using hrg))
    (fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact notCore_sys (by decide))
    hGInv.hMemFits
    (fun a ha => by
      dsimp [c', s3, pre, straightCfgRun, straightCfgStep] at ha
      rcases Finset.mem_insert.1 ha with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0)
  exact ⟨c', dPre.ramExec_eq (spec := spec), hG', rfl, rfl, rfl,
    by dsimp [c']; rw [straightCfgRun_time pre c rfl]; rfl, hFr⟩

/-- `G₁` (`bit 0 = 1`) positive-fuel execution of `flatR1GameQCode`: saves `true :: g1Bits` in
`flatSlot 2`, strips bit `0` into `flatSlot 4`, loads `g1Bits` into Bank `2` (`2 * bankSz w`),
sets `fcR2SavePh := r2PhVal`, and reaches `basePC + 87` in
`≤ 42 * g1Bits.length + 11 * (g1Bits.length / w) + 58` steps. -/
theorem flatR1GameQCode_exec_pos {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC fuel : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {fuelReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hFuelNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFuelNeCtrl : fuelReg ≠ fcR1SaveOut ∧ fuelReg ≠ fcR1SaveRet ∧ fuelReg ≠ fcR1SaveQLen ∧ fuelReg ≠ fcR2SavePh)
    (hProg : ProgAt p basePC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (g1Bits : List Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hFuel : c.data.regs fuelReg = fuel + 1) (hFitFuel : Fits w fuel) (hFitPh : Fits w r2PhVal)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: g1Bits)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 2 * bankSz w)
    (hLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords)
    (hLenBank : 1 + wordsFor w g1Bits.length ≤ bankSz w)
    (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (42 * g1Bits.length + 11 * (g1Bits.length / w) + 58) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 87 ∧
      c'.data.regs fuelReg = fuel ∧
      c'.data.regs fcR1SaveOut = c.data.regs regAOut ∧
      c'.data.regs fcR1SaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcR1SaveQLen = g1Bits.length + 1 ∧
      c'.data.regs fcR2SavePh = r2PhVal ∧
      c'.data.mem = writeWords
        (writeWords (writeWords c.data.mem (flatSlot w slotWords 2) (packBits w (true :: g1Bits)))
          (flatSlot w slotWords 4) (packBits w g1Bits))
        (2 * bankSz w) (g1Bits.length :: packBits w g1Bits) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * g1Bits.length + 11 * (g1Bits.length / w) + 58) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
               regOutPtr, regOutLen, regStage, regALen, regBank,
               regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hLenEq : c.data.regs regALen = g1Bits.length + 1 := by
    have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hUnp] at h1; simp at h1; omega
  have hAnd1 : (c.data.mem (c.data.regs regAPtr) &&& 1) = 1 := by
    rw [Nat.and_one_is_mod, bit0_of_unpackWords_cons hw0 hUnp]; rfl
  have hS2Ge : 3 * bankSz w ≤ flatSlot w slotWords 2 := flatSlot_ge_three_bank w slotWords 2
  have hS2End : flatSlot w slotWords 2 + wordsFor w (c.data.regs regALen) ≤ flatSlot w slotWords 4 := by
    unfold flatSlot; omega
  have hS4Ge : 3 * bankSz w ≤ flatSlot w slotWords 4 := flatSlot_ge_three_bank w slotWords 4
  have hWLe : wordsFor w g1Bits.length ≤ wordsFor w (c.data.regs regALen) := wordsFor_mono w (by omega)
  have hS4End : flatSlot w slotWords 4 + wordsFor w g1Bits.length ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 4) (by decide); omega
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hFitG1 : Fits w g1Bits.length := by unfold Fits at hFitLen ⊢; omega
  have hAPtrLt : c.data.regs regAPtr < 15 * bankSz w := by
    have : 1 ≤ wordsFor w (c.data.regs regALen) := by rw [hLenEq, wordsFor_succ hw0]; omega
    omega
  let pre : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
     .branch (.eq regTmp1 regZero) primCallPC, .branch (.eq fuelReg regZero) fuelZeroPC,
     .bin .sub fuelReg fuelReg regOne, .copy fcR1SaveOut regAOut,
     .copy fcR1SaveRet regRetIdx, .copy fcR1SaveQLen regALen]
  let segSA : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr (flatSlot w slotWords 2), .const regSrcB 0] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (basePC + 10)
  let segSh : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr (flatSlot w slotWords 2), .copy regOutLen fcR1SaveQLen,
     .const regStage (flatSlot w slotWords 4)] ++ wordShiftRight1PackCode (basePC + 35)
  let segLd : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regBank (2 * bankSz w)] ++ ramLoadAtBankCode regStage regALen (basePC + 61) ++ [.const fcR2SavePh r2PhVal]
  have hSplit : flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg =
      pre ++ (segSA ++ (segSh ++ ([.copy regALen regSrcB] ++ segLd))) := by
    simp [flatR1GameQCode, pre, segSA, segSh, segLd, List.append_assoc]
  rw [hSplit] at hProg
  obtain ⟨hP0, hP1234⟩ := ProgAt.split_append hProg
  obtain ⟨hP1, hP234⟩ := ProgAt.split_append hP1234
  obtain ⟨hP2, hP34⟩ := ProgAt.split_append hP234
  obtain ⟨hP3, hP4⟩ := ProgAt.split_append hP34
  have hP1' : ProgAt p (basePC + 8) segSA := by simpa [pre] using hP1
  have hP2' : ProgAt p (basePC + 32) segSh := by simpa [pre, segSA, streamAppendCode_length, Nat.add_assoc] using hP2
  have hP3' : ProgAt p (basePC + 59) [.copy regALen regSrcB] := by
    simpa [pre, segSA, segSh, streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP3
  have hP4' : ProgAt p (basePC + 60) segLd := by
    simpa [pre, segSA, segSh, streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP4
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨trivial,
     by simpa [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hGInv.hOne, hAnd1] using hFit1,
     by simp [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hGInv.hOne, hGInv.hZero, hAnd1],
     by simp [straightStepOK, straightCfgStep, RAMData.set, Function.update_of_ne (hFuelNeSys 16 (by decide)),
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hFuel, hGInv.hZero],
     by simpa [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval, Function.update_of_ne (hFuelNeSys 16 (by decide)),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hFuel, hGInv.hOne] using hFitFuel,
     trivial, trivial, trivial, trivial⟩
  let s8 := straightCfgRun pre c
  have hS8_pc : s8.pc = basePC + 8 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have hS8_t : s8.time = c.time + 8 := straightCfgRun_time pre c rfl
  have hS8_m : s8.data.mem = c.data.mem := straightCfgRun_mem pre c rfl
  have hS8_q : s8.queries = c.queries := straightCfgRun_queries pre c
  have hS8_fr : ∀ rg : FG r_A, rg ∉ ([fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, regTmp1] : List _) →
      s8.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by
      simp only [pre, writtenRegs, instrWrittenRegs, List.cons_append, List.nil_append, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢
      exact ⟨hrg.2.2.2.2, hrg.2.2.2.2, hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1⟩)
  have hS8_sys : ∀ k hk, k ≠ 16 → s8.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk h16 =>
    hS8_fr _ (by simp [fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, (hFuelNeSys k hk).symm,
      (flatCtrl_ne_sys _ _ k hk).symm, show sysReg k hk ≠ regTmp1 from sysReg_ne h16])
  have hS8_F : s8.data.regs fuelReg = fuel := by
    simp [s8, pre, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
      Function.update_of_ne hFuelNeCtrl.2.2.1, Function.update_of_ne hFuelNeCtrl.2.1,
      Function.update_of_ne hFuelNeCtrl.1, Function.update_of_ne (hFuelNeSys 16 (by decide)),
      Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hFuel, hGInv.hOne]
  have hS8_SO : s8.data.regs fcR1SaveOut = c.data.regs regAOut := by
    simp [s8, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen,
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 13) (c₂ := 15) (by decide) (by decide) (by decide)),
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 13) (c₂ := 14) (by decide) (by decide) (by decide)),
      Function.update_of_ne (hFuelNeSys 12 (by decide)).symm,
      Function.update_of_ne (sysReg_ne (by decide) : regAOut ≠ regTmp1)]
  have hS8_SR : s8.data.regs fcR1SaveRet = c.data.regs regRetIdx := by
    simp [s8, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen,
      Function.update_of_ne (flatCtrl_ne_flatCtrl (c₁ := 14) (c₂ := 15) (by decide) (by decide) (by decide)),
      Function.update_of_ne (flatCtrl_ne_sys 13 (by decide) 13 (by decide)).symm,
      Function.update_of_ne (hFuelNeSys 13 (by decide)).symm,
      Function.update_of_ne (sysReg_ne (by decide) : regRetIdx ≠ regTmp1)]
  have hS8_SQ : s8.data.regs fcR1SaveQLen = c.data.regs regALen := by
    simp [s8, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen,
      Function.update_of_ne (flatCtrl_ne_sys 14 (by decide) 11 (by decide)).symm,
      Function.update_of_ne (flatCtrl_ne_sys 13 (by decide) 11 (by decide)).symm,
      Function.update_of_ne (hFuelNeSys 11 (by decide)).symm,
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp1)]
  have hS8_AP : s8.data.regs regAPtr = c.data.regs regAPtr := hS8_sys 10 (by decide) (by decide)
  have hS8_AL : s8.data.regs regALen = c.data.regs regALen := hS8_sys 11 (by decide) (by decide)
  obtain ⟨s32, eSA, hpc32, _, hmem32, hq32, htc32, ht32, hFr32⟩ :=
    step_streamToSlot (spec := spec) (maxTime := maxTime) hw0 (by simpa [segSA, Nat.add_assoc] using hP1') s8 hS8_pc
      ((hS8_sys 0 (by decide) (by decide)).trans hGInv.hZero) ((hS8_sys 1 (by decide) (by decide)).trans hGInv.hOne)
      ((hS8_sys 2 (by decide) (by decide)).trans hGInv.hW)
      (by rw [hS8_AP, hS8_AL]; omega) (by rw [hS8_AL]; exact hFitLen)
      (by rw [hS8_AP, hS8_AL]; unfold Fits; omega) (by rw [hS8_AL]; unfold Fits; omega)
      (by rw [hS8_AL, hLenEq, hS8_t]; omega)
  rw [hS8_AP, hS8_AL, hS8_m, hUnp] at hmem32
  rw [hS8_AP, hS8_AL] at htc32; rw [hS8_AL, hS8_t] at ht32; rw [hS8_q] at hq32
  have hS32_SQ : s32.data.regs fcR1SaveQLen = c.data.regs regALen :=
    (hFr32 _ (by simp [fcR1SaveQLen, flatCtrl_ne_sys])).trans hS8_SQ
  have hMem32Fits : ∀ a, s32.data.mem a < 2 ^ w := fun a => by
    rw [hmem32]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a
  obtain ⟨s59, eSh, hpc59, hSt59, hSB59, hmem59, hq59, htc59, ht59, hFr59⟩ :=
    step_shiftSlot (spec := spec) (maxTime := maxTime) fcR1SaveQLen (flatCtrl_ne_sys 15 (by decide) 14 (by decide))
      hw2 (by simpa [segSh, Nat.add_assoc] using hP2') s32 (by omega)
      ((hFr32 regZero (by simp [sysReg_ne])).trans ((hS8_sys 0 (by decide) (by decide)).trans hGInv.hZero))
      ((hFr32 regOne (by simp [sysReg_ne])).trans ((hS8_sys 1 (by decide) (by decide)).trans hGInv.hOne))
      ((hFr32 regW (by simp [sysReg_ne])).trans ((hS8_sys 2 (by decide) (by decide)).trans hGInv.hW))
      hMem32Fits (by rw [hS32_SQ, hLenEq]; omega) (by rw [hS32_SQ]; exact hFitLen)
      (by rw [hS32_SQ]; omega) (by rw [hS32_SQ]; unfold Fits; omega)
      (by rw [hS32_SQ, hLenEq, Nat.add_sub_cancel]; unfold Fits; omega)
      (by rw [hS32_SQ, hLenEq, Nat.add_sub_cancel]; omega)
  rw [hS32_SQ, hLenEq, Nat.add_sub_cancel] at hSB59 ht59
  rw [hS32_SQ, hmem32, hLenEq, ← List.length_cons (a := true) (as := g1Bits),
    unpackWords_writeWords_packBits hw0] at hmem59
  rw [hS32_SQ] at htc59; rw [hq32] at hq59
  simp only [List.drop_succ_cons, List.drop_zero] at hmem59
  let s60 := RAMCfg.mk (basePC + 60) (s59.data.set regALen g1Bits.length) (s59.time + 1) s59.queries s59.touched
  have e59 : ramExec (spec := spec) w p maxTime s59 = ramExec w p maxTime s60 := by
    simpa [s60, hpc59, Nat.add_assoc] using exec_copy (spec := spec) (maxTime := maxTime) s59
      (by rw [hpc59]; exact hP3' 0 (by simp)) hSB59 (by omega)
  have hS60_St : s60.data.regs regStage = flatSlot w slotWords 4 := by
    simp [s60, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regALen), hSt59]
  have hS60_AL : s60.data.regs regALen = g1Bits.length := by simp [s60, RAMData.set]
  obtain ⟨c', eLd, hpc', hPh', hmem', hq', htc', ht', hFr'⟩ :=
    step_loadBankSetPh (spec := spec) (maxTime := maxTime) regStage regALen fcR2SavePh
      (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                        exact ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩)
      hw0 (by simpa [segLd, Nat.add_assoc] using hP4') s60 rfl
      (by simp only [s60, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regALen)]
          exact (hFr59 regZero (by simp [sysReg_ne])).trans ((hFr32 regZero (by simp [sysReg_ne])).trans
            ((hS8_sys 0 (by decide) (by decide)).trans hGInv.hZero)))
      (by simp only [s60, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regALen)]
          exact (hFr59 regOne (by simp [sysReg_ne])).trans ((hFr32 regOne (by simp [sysReg_ne])).trans
            ((hS8_sys 1 (by decide) (by decide)).trans hGInv.hOne)))
      (by simp only [s60, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regALen)]
          exact (hFr59 regW (by simp [sysReg_ne])).trans ((hFr32 regW (by simp [sysReg_ne])).trans
            ((hS8_sys 2 (by decide) (by decide)).trans hGInv.hW)))
      (by unfold Fits; omega) hFitPh
      (by rw [hS60_St, hS60_AL]; omega) (by rw [hS60_AL]; exact hFitG1)
      (by rw [hS60_St, hS60_AL]; unfold Fits; omega) (by rw [hS60_AL]; unfold Fits; omega)
      (by rw [hS60_AL]; dsimp [s60]; omega)
  rw [hS60_St, hS60_AL] at hmem' htc'; rw [hS60_AL] at ht'
  have hUnp60 : unpackWords w s60.data.mem (flatSlot w slotWords 4) g1Bits.length = g1Bits := by
    change unpackWords w s59.data.mem (flatSlot w slotWords 4) g1Bits.length = g1Bits
    rw [hmem59]; exact unpackWords_writeWords_packBits hw0 _ _ g1Bits
  rw [hUnp60] at hmem'
  have hmem'' : c'.data.mem = writeWords
      (writeWords (writeWords c.data.mem (flatSlot w slotWords 2) (packBits w (true :: g1Bits)))
        (flatSlot w slotWords 4) (packBits w g1Bits))
      (2 * bankSz w) (g1Bits.length :: packBits w g1Bits) := by
    rw [hmem']; change writeWords s59.data.mem _ _ = _; rw [hmem59]
  have hFrAll : ∀ rg : FG r_A,
      rg ∉ ([fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
             regOutPtr, regOutLen, regStage, regALen, regBank,
             regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nF, nSO, nSR, nSQ, nPh, nOP, nOL, nSt, nAL, nBk, nSB, nPa, nCu, nT1, nT2, nT3⟩
    exact (hFr' rg (by simp [nBk, nPh, nOL, nSB, nCu, nT1, nT2, nT3])).trans
      ((show s60.data.regs rg = s59.data.regs rg by simp [s60, RAMData.set, Function.update_of_ne nAL]).trans
        ((hFr59 rg (by simp [nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3])).trans
          ((hFr32 rg (by simp [nOP, nSB, nCu, nT1, nT2, nT3])).trans (hS8_fr rg (by simp [nF, nSO, nSR, nSQ, nT1])))))
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFrAll
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact notCore_of_ne_sys hFuelNeSys
        · exact notCore_flatCtrl _
        · exact notCore_flatCtrl _
        · exact notCore_flatCtrl _
        · exact notCore_flatCtrl _
        all_goals exact notCore_sys (by decide))
    (fun a => by
      rw [hmem'']
      exact writeWords_cons_packBits_lt
        (writeWords_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) _ _) hFitG1 a)
    (fun a ha => by
      have h1 := htc' ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
      rcases h1 with ((rfl | ha59) | haS4) | haB2
      · omega
      · have h2 := htc59 ha59; simp only [Finset.mem_union, Finset.mem_Ico] at h2
        rcases h2 with (ha32 | haS2) | haD4
        · have h3 := htc32 ha32; simp only [Finset.mem_union, Finset.mem_Ico] at h3
          rcases h3 with (ha8 | haA) | haB
          · dsimp [s8, pre, straightCfgRun, straightCfgStep] at ha8
            rcases Finset.mem_insert.1 ha8 with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0
          · omega
          · omega
        · omega
        · rw [hLenEq, Nat.add_sub_cancel] at haD4; omega
      · omega
      · omega)
  refine ⟨c', ((((dPre.ramExec_eq (spec := spec)).trans eSA).trans eSh).trans e59).trans eLd,
    hG', by omega,
    (hFr' fuelReg (by simp [hFuelNeSys, hFuelNeCtrl.2.2.2])).trans
      ((show s60.data.regs fuelReg = s59.data.regs fuelReg by simp [s60, RAMData.set, Function.update_of_ne (hFuelNeSys 11 (by decide))]).trans
        ((hFr59 fuelReg (by simp [hFuelNeSys])).trans ((hFr32 fuelReg (by simp [hFuelNeSys])).trans hS8_F))),
    (hFr' _ (by simp [fcR1SaveOut, fcR2SavePh, flatCtrl_ne_sys,
        flatCtrl_ne_flatCtrl (c₁ := 13) (c₂ := 20) (by decide) (by decide) (by decide)])).trans
      ((show s60.data.regs fcR1SaveOut = s59.data.regs fcR1SaveOut by simp [s60, RAMData.set, fcR1SaveOut, Function.update_of_ne (flatCtrl_ne_sys 13 (by decide) 11 (by decide))]).trans
        ((hFr59 _ (by simp [fcR1SaveOut, flatCtrl_ne_sys])).trans
          ((hFr32 _ (by simp [fcR1SaveOut, flatCtrl_ne_sys])).trans hS8_SO))),
    (hFr' _ (by simp [fcR1SaveRet, fcR2SavePh, flatCtrl_ne_sys,
        flatCtrl_ne_flatCtrl (c₁ := 14) (c₂ := 20) (by decide) (by decide) (by decide)])).trans
      ((show s60.data.regs fcR1SaveRet = s59.data.regs fcR1SaveRet by simp [s60, RAMData.set, fcR1SaveRet, Function.update_of_ne (flatCtrl_ne_sys 14 (by decide) 11 (by decide))]).trans
        ((hFr59 _ (by simp [fcR1SaveRet, flatCtrl_ne_sys])).trans
          ((hFr32 _ (by simp [fcR1SaveRet, flatCtrl_ne_sys])).trans hS8_SR))),
    (hFr' _ (by simp [fcR1SaveQLen, fcR2SavePh, flatCtrl_ne_sys,
        flatCtrl_ne_flatCtrl (c₁ := 15) (c₂ := 20) (by decide) (by decide) (by decide)])).trans
      ((show s60.data.regs fcR1SaveQLen = s59.data.regs fcR1SaveQLen by simp [s60, RAMData.set, fcR1SaveQLen, Function.update_of_ne (flatCtrl_ne_sys 15 (by decide) 11 (by decide))]).trans
        ((hFr59 _ (by simp [fcR1SaveQLen, flatCtrl_ne_sys])).trans (hS32_SQ.trans hLenEq))),
    hPh', hmem'', by rw [hq', show s60.queries = s59.queries from rfl, hq59],
    by dsimp [s60] at ht'; omega, hFrAll⟩

/-- `59`-instruction CLI `R_adapt` `G₁` answer return bridge:
concatenates `flatSlot 2` (`true :: g1Bits`, len `fcR1SaveQLen`) ++ `(regAPtr, regALen)` (`respBits`)
into `fcR1SaveOut` (Bank `1`), sets `regOutLen := regSrcB`, restores `regRetIdx := fcR1SaveRet`,
and dispatches to `R_adapt`'s phase (`fcR1SavePh ∈ {0, 1, 2}`) via `idxTableCode`. -/
@[expose] def flatR1GameRetCode {r_A : ℕ}
    (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  [ .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .const regStage (flatSlot w slotWords 2),
    .copy regALen fcR1SaveQLen,
    .copy regAOut fcR1SaveOut ] ++
  concatPackToACode (basePC + 5) ++
  [ .copy regOutLen regSrcB,
    .copy regRetIdx fcR1SaveRet ] ++
  idxTableCode fcR1SavePh regTmp1 0 [r1InitDisp, r1HandleDisp, r1FinDisp] faultPC

@[simp] theorem flatR1GameRetCode_length {r_A : ℕ}
    (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ) :
    (flatR1GameRetCode (r_A := r_A) w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC).length = 59 := by
  simp [flatR1GameRetCode, concatPackToACode_length, idxTableCode_length]

theorem flatR1GameRetCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ)
    (hD0 : tgtOK r1InitDisp) (hD1 : tgtOK r1HandleDisp) (hD2 : tgtOK r1FinDisp)
    (hFlt : tgtOK faultPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 59 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatR1GameRetCode w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC) := by
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, isProt_regOutPtr, isProt_regOutLen, isProt_regStage,
      isProt_regALen, isProt_regAOut]
  · exact concatPackToACode_progAllowed (basePC + 5) rfl rfl rfl rfl rfl
      (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_regOutLen, isProt_regRetIdx]
  · exact idxTableCode_progAllowed fcR1SavePh regTmp1 rfl hFlt 0 [r1InitDisp, r1HandleDisp, r1FinDisp]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> assumption)

theorem flatR1GameRetCode_progSmallC {r_A w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ}
    (G_geom : BankGeom w slotWords)
    (hD0 : r1InitDisp < immCapC) (hD1 : r1HandleDisp < immCapC) (hD2 : r1FinDisp < immCapC)
    (hFlt : faultPC < immCapC) (hEnd : basePC + 59 < immCapC) :
    ProgSmallC (flatR1GameRetCode (r_A := r_A) w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC) := by
  have hS2 : flatSlot w slotWords 2 < immCapC := flatSlot_lt_immCapC G_geom (by decide)
  refine progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveQLen, fcR1SaveOut, hS2]
  · exact concatPackToACode_progSmallC (basePC := basePC + 5) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveRet]
  · exact idxTableCode_progSmallC fcR1SavePh regTmp1 (regSmall_flatCtrl _ _) (regSmall_sys _)
      0 [r1InitDisp, r1HandleDisp, r1FinDisp] faultPC (by simp; unfold immCapC; decide) hFlt
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> assumption)

theorem flatR1GameRetCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR1GameRetCode w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC))
    (ph : Fin 3)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC) (hPh : c.data.regs fcR1SavePh = ph.val)
    (hQLenSlot : wordsFor w (c.data.regs fcR1SaveQLen) ≤ slotWords)
    (hRespGe : 2 * bankSz w ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hOutEnd : c.data.regs fcR1SaveOut + wordsFor w (c.data.regs fcR1SaveQLen + c.data.regs regALen) ≤ 2 * bankSz w)
    (hFitTot : Fits w (c.data.regs fcR1SaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcR1SaveQLen + c.data.regs regALen) + 18) ≤ maxTime) :
    let rawQBits := unpackWords w c.data.mem (flatSlot w slotWords 2) (c.data.regs fcR1SaveQLen)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = ([r1InitDisp, r1HandleDisp, r1FinDisp][ph.val]'(by simp [ph.isLt])) ∧
      c'.data.regs regOutLen = (rawQBits ++ respBits).length ∧
      c'.data.regs regRetIdx = c.data.regs fcR1SaveRet ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcR1SaveOut) (packBits w (rawQBits ++ respBits)) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (c.data.regs fcR1SaveQLen + c.data.regs regALen) + 18) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
               regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP02, hP3⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
  have hP2' : ProgAt p (basePC + 50) [.copy regOutLen regSrcB, .copy regRetIdx fcR1SaveRet] := by
    simpa [concatPackToACode_length, Nat.add_assoc] using hP2
  have hP3' : ProgAt p (basePC + 52)
      (idxTableCode fcR1SavePh regTmp1 0 [r1InitDisp, r1HandleDisp, r1FinDisp] faultPC) := by
    simpa [concatPackToACode_length, Nat.add_assoc] using hP3
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide) (by omega)
      fcR1SaveQLen fcR1SaveOut (flatCtrl_ne_sys 15 (by decide)) (flatCtrl_ne_sys 13 (by decide))
      hP01 c hGInv hpc hQLenSlot hRespGe (by omega) hOutEnd hFitTot (by omega)
  let mid : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.copy regOutLen regSrcB, .copy regRetIdx fcR1SaveRet]
  have dMid := straightCfgRun_dnq (w := w) (maxTime := maxTime) mid s50 hP2' hpc50 (by simp [mid]; omega)
    ⟨trivial, trivial, trivial⟩
  let s52 := straightCfgRun mid s50
  have hS52_fr : ∀ rg : FG r_A, rg ≠ regOutLen → rg ≠ regRetIdx → s52.data.regs rg = s50.data.regs rg :=
    fun rg h1' h2' => straightCfgRun_reg_frame mid s50 rg (by simp [mid, writtenRegs, instrWrittenRegs, h1', h2'])
  have hFitPh : Fits w (0 + ph.val) := by
    have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
    unfold Fits; omega
  obtain ⟨c', eIdx, hpc', hFrIdx, hmemIdx, hqIdx, htcIdx, htIdx⟩ :=
    idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      (flatCtrl_ne_sys 16 (by decide) 16 (by decide)) 0 ph.val (basePC + 52) faultPC
      [r1InitDisp, r1HandleDisp, r1FinDisp] (by simp [ph.isLt]) hP3' s52
      (by rw [straightCfgRun_pc mid s50 rfl, hpc50]; rfl)
      ((hS52_fr fcR1SavePh (flatCtrl_ne_sys 16 (by decide) 15 (by decide))
        (flatCtrl_ne_sys 16 (by decide) 13 (by decide))).trans
        ((hFr50 fcR1SavePh (by simp [fcR1SavePh, flatCtrl_ne_sys])).trans (by rw [Nat.zero_add]; exact hPh)))
      hFitPh (by rw [straightCfgRun_time mid s50 rfl]; simp [mid]; have := ph.isLt; omega)
  have hFrAll : ∀ rg : FG r_A, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) → c'.data.regs rg = c.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3, nRI⟩
    exact (hFrIdx rg nT1).trans ((hS52_fr rg nOL nRI).trans
      (hFr50 rg (by simp [nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3])))
  have hG' : GlobalStateInv w c' := mkGlobalStateInv_of_frame hGInv hFrAll
    (by intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact notCore_sys (by decide))
    (fun a => by rw [hmemIdx, show s52.data.mem = s50.data.mem from rfl, hmem50]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
    (fun a ha => by rw [htcIdx] at ha; exact htc50 a ha)
  refine ⟨c', (eCore.trans (dMid.ramExec_eq (spec := spec))).trans eIdx, hG', hpc',
    by rw [hFrIdx regOutLen (sysReg_ne (by decide))]
       simp [s52, mid, straightCfgRun, straightCfgStep, RAMData.set,
         Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regRetIdx), hSB50],
    by rw [hFrIdx regRetIdx (sysReg_ne (by decide))]
       simp [s52, mid, straightCfgRun, straightCfgStep, RAMData.set,
         Function.update_of_ne (show (fcR1SaveRet : FG r_A) ≠ regOutLen from flatCtrl_ne_sys 14 (by decide) 15 (by decide)),
         hFr50 fcR1SaveRet (by simp [fcR1SaveRet, flatCtrl_ne_sys])],
    by rw [hmemIdx]; exact hmem50, by rw [hqIdx]; exact hq50,
    by rw [htIdx, straightCfgRun_time mid s50 rfl]; simp [mid]; have := ph.isLt; omega, hFrAll⟩

end R1GameGadgets

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
