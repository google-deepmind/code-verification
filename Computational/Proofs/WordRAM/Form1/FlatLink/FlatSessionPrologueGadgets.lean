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
Modular Bank-`0..3` building blocks shared by Model and CLI flat-linked Session prologues:
`flatAdvQBridgeCode`, `flatAdvQRetCode`, `flatAdvHaltCode`, `flatPreExitCode`,
`flatR2SessBridgeCode`, `flatR2SessRetCode`, `flatR1GameQCode`, `flatR1GameRetCode`.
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
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_branch_eq_false
  dnq_branch_eq_true straightCfgRun straightCfgRun_dnq straightCfgRun_dnq_jump straightCfgRun_mem
  straightCfgRun_pc straightCfgRun_queries straightCfgRun_reg_frame straightCfgRun_time
  straightCfgRun_touched straightCfgStep straightRunOK straightStepOK writtenRegs instrWrittenRegs)

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r_A : ℕ}

local notation "FG" => Fin (linkRegs rChain (flatRShift + r_A))
local notation "FCfg" => RAMCfg (linkRegs rChain (flatRShift + r_A))
local notation "FProg" => RAMProgram (linkRegs rChain (flatRShift + r_A))

/-! ## §0. Shared Private Stepping, Register-Inequality & Frame Helpers -/

section SharedHelpers

private theorem sysReg_eq_iff {a b : ℕ} {ha : a < 22} {hb : b < 22} :
    (sysReg (r_R := rChain) (r_A := flatRShift + r_A) a ha = sysReg b hb) ↔ a = b :=
  ⟨fun h => by by_contra hne; exact sysReg_ne hne h, fun h => by subst h; rfl⟩

private theorem flatCtrl_eq_iff {a b : ℕ} {ha : a < 32} {hb : b < 32} :
    (flatCtrl (r_A := r_A) a ha = flatCtrl b hb) ↔ a = b :=
  ⟨fun h => by by_contra hne; exact flatCtrl_ne_flatCtrl ha hb hne h, fun h => by subst h; rfl⟩

private theorem flatCtrl_eq_sys_false {c k : ℕ} {hc : c < 32} {hk : k < 22} :
    (flatCtrl (r_A := r_A) c hc = sysReg k hk) ↔ False :=
  ⟨flatCtrl_ne_sys c hc k hk, False.elim⟩

private theorem sys_eq_flatCtrl_false {c k : ℕ} {hc : c < 32} {hk : k < 22} :
    (sysReg k hk = flatCtrl (r_A := r_A) c hc) ↔ False :=
  ⟨(flatCtrl_ne_sys c hc k hk).symm, False.elim⟩

private def NotCore (rg : FG) : Prop :=
  rg ≠ regZero ∧ rg ≠ regOne ∧ rg ≠ regW ∧ ∀ cls : Fin 4, rg ≠ capReg cls

private theorem notCore_sys {k : ℕ} {hk : k < 22}
    (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) :
    NotCore (r_A := r_A) (sysReg k hk) :=
  ⟨sysReg_ne h.1, sysReg_ne h.2.1, sysReg_ne h.2.2.1,
    fun cls => by fin_cases cls <;> exact sysReg_ne (hb := by decide) (by omega)⟩

private theorem notCore_of_ne_sys {rg : FG} (h : ∀ k hk, rg ≠ sysReg k hk) : NotCore rg :=
  ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide),
    fun cls => by fin_cases cls <;> exact h _ (by decide)⟩

private theorem notCore_flatCtrl {k : ℕ} (hk : k < 32) : NotCore (r_A := r_A) (flatCtrl k hk) :=
  notCore_of_ne_sys fun j hj => flatCtrl_ne_sys k hk j hj

private theorem mkGlobalStateInv_of_frame {w : ℕ} {c c' : FCfg} {W : List FG}
    (hGInv : GlobalStateInv w c) (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hNotW : ∀ rg ∈ W, NotCore rg) (hMemFits : ∀ a, c'.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c'.touched, a < 15 * bankSz w) : GlobalStateInv w c' :=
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

private theorem isProt_flatCtrl {k : ℕ} (hk : k < 32) :
    isProtectedCapReg (r_R := rChain) (r_A := flatRShift + r_A) (flatCtrl k hk) = false := by
  simp [isProtectedCapReg, flatCtrl_ne_sys k hk]

private theorem isProt_sys_nonCap {k : ℕ} {hk : k < 22}
    (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) :
    isProtectedCapReg (r_R := rChain) (r_A := flatRShift + r_A) (sysReg k hk) = false := by
  simp [isProtectedCapReg, sysReg_eq_iff, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

private theorem flatSAR :
    StreamAppendRegs (r := linkRegs rChain (flatRShift + r_A))
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
  ⟨by simp [sysReg_ne], fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysReg_ne]⟩

private theorem flatSA_progAllowed {tgtOK : ℕ → Prop} (pc : ℕ)
    (hIn : ∀ t, pc ≤ t → t ≤ pc + 22 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 pc) :=
  streamAppendCode_progAllowed regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 pc rfl rfl rfl rfl rfl
    (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
    (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))

private theorem flatSA_progSmallC {pc : ℕ} (hEnd : pc + 23 < immCapC) :
    ProgSmallC (streamAppendCode (r := linkRegs rChain (flatRShift + r_A))
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 pc) :=
  streamAppendCode_progSmallC regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 pc
    (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
    (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
    (regSmall_sys _) hEnd

/-- Unified `3`-instruction bit-`0` tag test. -/
private theorem step_tagBit0 {w maxTime basePC zeroPC : ℕ} {p : FProg}
    (hw0 : 0 < w)
    (hProg : ProgAt p basePC
      [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) zeroPC])
    (tag : Bool) (tl : List Bool) (c : FCfg)
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = tag :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = (if tag then basePC + 3 else zeroPC) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 3 ∧
      ∀ rg : FG, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have hAndVal : (c.data.mem (c.data.regs regAPtr) &&& 1) = (if tag then 1 else 0) := by
    rw [Nat.and_one_is_mod, bit0_of_unpackWords_cons hw0 hUnp]
  have hFitVal : Fits w (if tag then 1 else 0) := by
    cases tag <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact Nat.two_pow_pos w
    · unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  let pre : FProg := [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
  obtain ⟨hPre, hBr⟩ := ProgAt.split_append (s₁ := pre) hProg
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hPre hpc (by simp [pre]; omega)
    ⟨trivial, by simpa [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
      sysReg_eq_iff, regOne, regTmp1, hGInv.hOne, hAndVal] using hFitVal, trivial⟩
  let s2 := straightCfgRun pre c
  have hpc2 : s2.pc = basePC + 2 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have ht2 : s2.time = c.time + 2 := straightCfgRun_time pre c rfl
  have hFr2 : ∀ rg : FG, rg ≠ regTmp1 → s2.data.regs rg = c.data.regs rg :=
    fun rg hne => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, hne])
  have hT1 : s2.data.regs regTmp1 = if tag then 1 else 0 := by
    simp [s2, pre, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
      sysReg_eq_iff, regOne, regTmp1, hGInv.hOne, hAndVal]
  have hZ2 : s2.data.regs regZero = 0 := (hFr2 regZero (sysReg_ne (by decide))).trans hGInv.hZero
  have hBrAt : p[s2.pc]? = some (.branch (.eq regTmp1 regZero) zeroPC) := by
    rw [hpc2]; exact hBr 0 (by simp)
  have dBr : DetNonQuery w p maxTime s2 ⟨if tag then basePC + 3 else zeroPC, s2.data, s2.time + 1, s2.queries, s2.touched⟩ := by
    cases tag with
    | true =>
        simpa [hpc2, Nat.add_assoc] using
          dnq_branch_eq_false (w := w) (maxTime := maxTime) s2 hBrAt (by rw [hT1, hZ2]; decide) (by omega)
    | false =>
        simpa using dnq_branch_eq_true (w := w) (maxTime := maxTime) s2 hBrAt (by rw [hT1, hZ2]; rfl) (by omega)
  refine ⟨_, (dPre.trans dBr).ramExec_eq (spec := spec),
    mkGlobalStateInv_of_frame (W := [regTmp1]) hGInv (fun rg h => hFr2 rg (by simpa using h))
      (by intro rg h; simp only [List.mem_singleton] at h; subst h; exact notCore_sys (by decide))
      hGInv.hMemFits (fun a ha => by
        dsimp [s2, pre, straightCfgRun, straightCfgStep] at ha
        rcases Finset.mem_insert.1 ha with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0),
    rfl, rfl, rfl, by dsimp; omega, hFr2⟩

/-- Shared `5`-instruction fuel-check + save-3-regs step (`flatAdvQBridgeCode`, `flatR1GameQCode`). -/
private theorem step_saveFuel3 {w maxTime basePC fuelZeroPC fuel : ℕ} {p : FProg}
    (fuelReg saveOut saveRet saveQLen : FG)
    (hFNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFNeS : fuelReg ≠ saveOut ∧ fuelReg ≠ saveRet ∧ fuelReg ≠ saveQLen)
    (hSNeSys : ∀ s ∈ ([saveOut, saveRet, saveQLen] : List FG), ∀ k hk, s ≠ sysReg k hk)
    (hSDist : saveOut ≠ saveRet ∧ saveOut ≠ saveQLen ∧ saveRet ≠ saveQLen)
    (hProg : ProgAt p basePC
      [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
       .copy saveOut regAOut, .copy saveRet regRetIdx, .copy saveQLen regALen])
    (c : FCfg) (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hFuel : c.data.regs fuelReg = fuel + 1) (hFitFuel : Fits w fuel) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 5 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time = c.time + 5 ∧
      c'.data.regs fuelReg = fuel ∧ c'.data.regs saveOut = c.data.regs regAOut ∧
      c'.data.regs saveRet = c.data.regs regRetIdx ∧ c'.data.regs saveQLen = c.data.regs regALen ∧
      ∀ rg : FG, rg ∉ ([fuelReg, saveOut, saveRet, saveQLen] : List _) → c'.data.regs rg = c.data.regs rg := by
  let pre : FProg :=
    [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
     .copy saveOut regAOut, .copy saveRet regRetIdx, .copy saveQLen regALen]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hProg hpc (by simp [pre]; omega)
    ⟨by simp [straightStepOK, hFuel, hZ],
     by simpa [straightStepOK, straightCfgStep, RAMBinOp.eval, hFuel, h1] using hFitFuel,
     trivial, trivial, trivial, trivial⟩
  have hSO_sys := hSNeSys saveOut (by simp)
  have hSR_sys := hSNeSys saveRet (by simp)
  have hSQ_sys := hSNeSys saveQLen (by simp)
  exact ⟨straightCfgRun pre c, dPre.ramExec_eq (spec := spec),
    by rw [straightCfgRun_pc pre c rfl, hpc]; rfl, straightCfgRun_mem pre c rfl,
    straightCfgRun_queries pre c, straightCfgRun_touched pre c rfl, straightCfgRun_time pre c rfl,
    by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval, hFuel, h1, hFNeS.1, hFNeS.2.1, hFNeS.2.2],
    by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, hSDist.1, hSDist.2.1, (hFNeSys 12 (by decide)).symm],
    by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, hSDist.2.2, (hSO_sys 13 (by decide)).symm, (hFNeSys 13 (by decide)).symm],
    by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, (hSR_sys 11 (by decide)).symm, (hSO_sys 11 (by decide)).symm, (hFNeSys 11 (by decide)).symm],
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by simpa [pre, writtenRegs, instrWrittenRegs] using hrg)⟩

/-- Shared `24`-instruction save-to-slot step. -/
private theorem step_streamToSlot {w maxTime basePC saveSlot : ℕ} {p : FProg}
    (hw0 : 0 < w)
    (hProg : ProgAt p basePC
      ([.const regOutPtr saveSlot, .const regSrcB 0] ++
        streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
          regCur regTmp1 regTmp2 regTmp3 (basePC + 2)))
    (c : FCfg) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ saveSlot)
    (hFitLen : Fits w (c.data.regs regALen))
    (hFitSrcEnd : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hFitDstEnd : Fits w (saveSlot + wordsFor w (c.data.regs regALen)))
    (hTime : c.time + (21 * c.data.regs regALen + 4) ≤ maxTime) :
    let bits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 24 ∧ c'.data.regs regOutPtr = saveSlot ∧
      c'.data.mem = writeWords c.data.mem saveSlot (packBits w bits) ∧ c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico saveSlot (saveSlot + wordsFor w (c.data.regs regALen)) ∧
      c'.time ≤ c.time + (21 * c.data.regs regALen + 4) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : FProg := [.const regOutPtr saveSlot, .const regSrcB 0]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨by simp [straightStepOK, Fits] at hFitDstEnd ⊢; omega, Nat.two_pow_pos w, trivial⟩
  let s2 := straightCfgRun pre c
  have hS2_t : s2.time = c.time + 2 := straightCfgRun_time pre c rfl
  have hS2_fr : ∀ rg : FG, rg ≠ regOutPtr → rg ≠ regSrcB → s2.data.regs rg = c.data.regs rg :=
    fun rg h1' h2' => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, h1', h2'])
  have hS2_OP : s2.data.regs regOutPtr = saveSlot := by
    simp [s2, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutPtr, regSrcB]
  have hS2_AP : s2.data.regs regAPtr = c.data.regs regAPtr := hS2_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide))
  have hS2_AL : s2.data.regs regALen = c.data.regs regALen := hS2_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide))
  obtain ⟨c', eSA, hpc', _, hmem', hq', htc', ht', hFr'⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime) hw0 flatSAR hP1 c.data.mem [] s2
      (by rw [straightCfgRun_pc pre c rfl, hpc])
      ((hS2_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ)
      ((hS2_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans h1)
      ((hS2_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hW)
      (by simp [s2, pre, straightCfgRun, straightCfgStep, RAMData.set])
      (by change c.data.mem = _; rw [packBits_nil, writeWords_nil])
      (by rw [hS2_OP, hS2_AP, hS2_AL]; left; exact hDisj)
      (by rw [hS2_AL]; exact hFitLen) (by rw [hS2_AP, hS2_AL]; exact hFitSrcEnd)
      (by rw [hS2_AL]; simpa using hFitLen) (by rw [hS2_OP, hS2_AL]; simpa using hFitDstEnd)
      (by rw [hS2_AL, hS2_t]; omega)
  rw [hS2_AP, hS2_AL, hS2_OP] at hmem' htc'; rw [hS2_AL, hS2_t] at ht'
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmem' htc'
  exact ⟨c', (dPre.ramExec_eq (spec := spec)).trans eSA, by omega,
    (hFr' regOutPtr (by simp [sysReg_ne])).trans hS2_OP, hmem', hq', htc', by omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nOP, nSB, nCu, nT1, nT2, nT3⟩
      exact (hFr' rg (by simp [nSB, nCu, nT1, nT2, nT3])).trans (hS2_fr rg nOP nSB)⟩

/-- Shared `27`-instruction shift-right-1 slot step. -/
private theorem step_shiftSlot {w maxTime basePC srcSlot dstSlot : ℕ} {p : FProg}
    (lenReg : FG) (hLenNeOP : lenReg ≠ regOutPtr) (hw2 : 2 ≤ w)
    (hProg : ProgAt p basePC
      ([.const regOutPtr srcSlot, .copy regOutLen lenReg, .const regStage dstSlot] ++
        wordShiftRight1PackCode (basePC + 3)))
    (c : FCfg) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w) (hLenPos : 0 < c.data.regs lenReg)
    (hFitLen : Fits w (c.data.regs lenReg)) (hDisj : srcSlot + wordsFor w (c.data.regs lenReg) ≤ dstSlot)
    (hFitSrcEnd : Fits w (srcSlot + wordsFor w (c.data.regs lenReg)))
    (hFitDstEnd : Fits w (dstSlot + wordsFor w (c.data.regs lenReg - 1)))
    (hTime : c.time + (11 * ((c.data.regs lenReg - 1) / w) + 17) ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 27 ∧ c'.data.regs regStage = dstSlot ∧ c'.data.regs regSrcB = c.data.regs lenReg - 1 ∧
      c'.data.mem = writeWords c.data.mem dstSlot
        (packBits w (List.drop 1 (unpackWords w c.data.mem srcSlot (c.data.regs lenReg)))) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico srcSlot (srcSlot + wordsFor w (c.data.regs lenReg)) ∪
        Finset.Ico dstSlot (dstSlot + wordsFor w (c.data.regs lenReg - 1)) ∧
      c'.time ≤ c.time + (11 * ((c.data.regs lenReg - 1) / w) + 17) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regSrcB, regPaused, regCur,
                         regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : FProg := [.const regOutPtr srcSlot, .copy regOutLen lenReg, .const regStage dstSlot]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨by simp [straightStepOK, Fits] at hFitSrcEnd ⊢; omega, trivial, by simp [straightStepOK, Fits] at hFitDstEnd ⊢; omega, trivial⟩
  let s3 := straightCfgRun pre c
  have hS3_t : s3.time = c.time + 3 := straightCfgRun_time pre c rfl
  have hS3_fr : ∀ rg : FG, rg ≠ regOutPtr → rg ≠ regOutLen → rg ≠ regStage → s3.data.regs rg = c.data.regs rg :=
    fun rg h1' h2' h3' => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, h1', h2', h3'])
  have hS3_OP : s3.data.regs regOutPtr = srcSlot := by
    simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutPtr, regOutLen, regStage]
  have hS3_OL : s3.data.regs regOutLen = c.data.regs lenReg := by
    simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutLen, regStage, hLenNeOP]
  have hS3_St : s3.data.regs regStage = dstSlot := by simp [s3, pre, straightCfgRun, straightCfgStep, RAMData.set]
  obtain ⟨c', eShr, hpc', hSt', hSB', hmem', hq', htc', ht', hFr'⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) hw2 hP1 s3
      (by rw [straightCfgRun_pc pre c rfl, hpc])
      ((hS3_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ)
      ((hS3_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans h1)
      ((hS3_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hW)
      (by rw [hS3_OL]; exact hLenPos) (by rw [hS3_OL]; exact hFitLen) (fun a _ => hMemFits (s3.data.regs regOutPtr + a))
      (by rw [hS3_OP, hS3_OL, hS3_St]; left; exact hDisj)
      (by rw [hS3_OP, hS3_OL]; exact hFitSrcEnd) (by rw [hS3_St, hS3_OL]; exact hFitDstEnd)
      (by rw [hS3_OL, hS3_t]; omega)
  rw [hS3_St] at hSt'; rw [hS3_OL] at hSB' ht'; rw [hS3_OP, hS3_OL, hS3_St] at hmem' htc'; rw [hS3_t] at ht'
  exact ⟨c', (dPre.ramExec_eq (spec := spec)).trans eShr, by omega, hSt', hSB', hmem', hq', htc', by omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
      exact (hFr' rg (by simp [nSB, nT3, nPa, nCu, nOP, nT1, nT2])).trans (hS3_fr rg nOP nOL nSt)⟩

/-- Shared `27`-instruction load-bank + set-phase step. -/
private theorem step_loadBankSetPh {w maxTime basePC dstBank phVal : ℕ} {p : FProg}
    (ptrReg lenReg phReg : FG) (hPtrNeBk : ptrReg ≠ regBank) (hLenNeBk : lenReg ≠ regBank)
    (hDisjRegs : ∀ x ∈ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List FG),
      ptrReg ≠ x ∧ lenReg ≠ x)
    (hw0 : 0 < w)
    (hProg : ProgAt p basePC ([.const regBank dstBank] ++ ramLoadAtBankCode ptrReg lenReg (basePC + 1) ++ [.const phReg phVal]))
    (c : FCfg) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hFitDst : Fits w dstBank) (hFitPh : Fits w phVal)
    (hDisj : dstBank + 1 + wordsFor w (c.data.regs lenReg) ≤ c.data.regs ptrReg)
    (hFitLen : Fits w (c.data.regs lenReg))
    (hFitSrcEnd : Fits w (c.data.regs ptrReg + wordsFor w (c.data.regs lenReg)))
    (hFitDstEnd : Fits w (dstBank + 1 + wordsFor w (c.data.regs lenReg)))
    (hTime : c.time + (21 * c.data.regs lenReg + 7) ≤ maxTime) :
    let bits := unpackWords w c.data.mem (c.data.regs ptrReg) (c.data.regs lenReg)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 27 ∧ c'.data.regs phReg = phVal ∧
      c'.data.mem = writeWords c.data.mem dstBank (c.data.regs lenReg :: packBits w bits) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert dstBank c.touched ∪
        Finset.Ico (c.data.regs ptrReg) (c.data.regs ptrReg + wordsFor w (c.data.regs lenReg)) ∪
        Finset.Ico (dstBank + 1) (dstBank + 1 + wordsFor w (c.data.regs lenReg)) ∧
      c'.time ≤ c.time + (21 * c.data.regs lenReg + 7) ∧
      ∀ rg : FG, rg ∉ ([regBank, phReg, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  have hP2' : ProgAt p (basePC + 26) [.const phReg phVal] := by simpa [ramLoadAtBankCode_length, Nat.add_assoc] using hP2
  let s1 := RAMCfg.mk (basePC + 1) (c.data.set regBank dstBank) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc] using exec_const (spec := spec) (maxTime := maxTime) c (by rw [hpc]; exact hP0 0 (by simp)) hFitDst (by omega)
  have hS1_ptr : s1.data.regs ptrReg = c.data.regs ptrReg := by simp [s1, RAMData.set, Function.update_of_ne hPtrNeBk]
  have hS1_len : s1.data.regs lenReg = c.data.regs lenReg := by simp [s1, RAMData.set, Function.update_of_ne hLenNeBk]
  have hS1_bk : s1.data.regs regBank = dstBank := by simp [s1, RAMData.set]
  obtain ⟨s26, eLoad, hpc26, hmem26, hq26, htc26, ht26, hFr26⟩ :=
    ramLoadAtBankCode_exec (spec := spec) (w := w) (maxTime := maxTime) ptrReg lenReg (basePC + 1) hw0
      hDisjRegs hP1 s1 rfl (by simp [s1, RAMData.set, sysReg_eq_iff, regZero, regBank, hZ])
      (by simp [s1, RAMData.set, sysReg_eq_iff, regOne, regBank, h1])
      (by simp [s1, RAMData.set, sysReg_eq_iff, regW, regBank, hW])
      (by rw [hS1_ptr, hS1_len, hS1_bk]; right; exact hDisj) (by rw [hS1_len]; exact hFitLen)
      (by rw [hS1_ptr, hS1_len]; exact hFitSrcEnd) (by rw [hS1_bk, hS1_len]; exact hFitDstEnd)
      (by rw [hS1_len]; dsimp [s1]; omega)
  rw [hS1_ptr, hS1_len, hS1_bk] at hmem26 htc26; rw [hS1_len] at ht26
  let c' := RAMCfg.mk (basePC + 27) (s26.data.set phReg phVal) (s26.time + 1) s26.queries s26.touched
  have ePh : ramExec (spec := spec) w p maxTime s26 = ramExec w p maxTime c' := by
    simpa [c', hpc26, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) s26
      (by rw [hpc26]; exact hP2' 0 (by simp)) hFitPh (by dsimp [s1] at ht26; omega)
  exact ⟨c', e0.trans (eLoad.trans ePh), rfl, by simp [c', RAMData.set],
    by simpa [c', s1, unpackWords_length hw0] using hmem26, hq26, htc26, by dsimp [c', s1] at ht26 ⊢; omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nBk, nPh, nOL, nSB, nCu, nT1, nT2, nT3⟩
      simp only [c', RAMData.set, Function.update_of_ne nPh,
        hFr26 rg (by simp [nSB, nOL, nCu, nT1, nT2, nT3]), s1, Function.update_of_ne nBk]⟩

/-- Shared `50`-instruction concat-return core unifying `flatAdvQRetCode`, `flatR2SessRetCode`,
and `flatR1GameRetCode`. -/
private theorem flatRetConcatCore_exec {w slotWords maxTime basePC slotIdx outBound : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords) (hSlotLt : slotIdx < 5) (hOutBound : outBound ≤ 3 * bankSz w)
    (qLenReg outReg : FG) (hQNeSys : ∀ k hk, qLenReg ≠ sysReg k hk) (hONeSys : ∀ k hk, outReg ≠ sysReg k hk)
    (hProg : ProgAt p basePC
      ([.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords slotIdx),
        .copy regALen qLenReg, .copy regAOut outReg] ++ concatPackToACode (basePC + 5)))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs qLenReg) ≤ slotWords) (hRespGe : outBound ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 15 * bankSz w)
    (hOutEnd : c.data.regs outReg + wordsFor w (c.data.regs qLenReg + c.data.regs regALen) ≤ outBound)
    (hFitTot : Fits w (c.data.regs qLenReg + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs qLenReg + c.data.regs regALen) + 10) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (flatSlot w slotWords slotIdx) (c.data.regs qLenReg)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 50 ∧ c'.data.regs regSrcB = (qBits ++ respBits).length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs outReg) (packBits w (qBits ++ respBits)) ∧
      c'.queries = c.queries ∧ (∀ a ∈ c'.touched, a < 15 * bankSz w) ∧
      c'.time ≤ c.time + (21 * (c.data.regs qLenReg + c.data.regs regALen) + 10) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
                         regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hSlotGe := flatSlot_ge_three_bank w slotWords slotIdx
  have hSlotEnd : flatSlot w slotWords slotIdx + wordsFor w (c.data.regs qLenReg) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := slotIdx) (by omega); omega
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : FProg :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords slotIdx),
     .copy regALen qLenReg, .copy regAOut outReg]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨trivial, trivial, by simp [straightStepOK, Fits]; omega, trivial, trivial, trivial⟩
  let s5 := straightCfgRun pre c
  have hS5_t : s5.time = c.time + 5 := straightCfgRun_time pre c rfl
  have hS5_fr : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut] : List _) → s5.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by simpa [pre, writtenRegs, instrWrittenRegs] using hrg)
  have hS5_St : s5.data.regs regStage = flatSlot w slotWords slotIdx := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regStage, regAOut, regALen]
  have hS5_AL : s5.data.regs regALen = c.data.regs qLenReg := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regALen, regAOut, regStage, regOutLen, regOutPtr, hQNeSys]
  have hS5_OP : s5.data.regs regOutPtr = c.data.regs regAPtr := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutPtr, regAOut, regALen, regStage, regOutLen]
  have hS5_OL : s5.data.regs regOutLen = c.data.regs regALen := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutLen, regAOut, regALen, regStage, regOutPtr]
  have hS5_AO : s5.data.regs regAOut = c.data.regs outReg := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regAOut, regALen, regStage, regOutLen, regOutPtr, hONeSys]
  have hWLe := wordsFor_mono w (Nat.le_add_right (c.data.regs qLenReg) (c.data.regs regALen))
  obtain ⟨s50, eCat, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    concatPackToACode_exec (spec := spec) (w := w) (maxTime := maxTime) hw0 hP1 s5
      (by rw [straightCfgRun_pc pre c rfl, hpc])
      ((hS5_fr regZero (by simp [sysReg_ne])).trans hGInv.hZero)
      ((hS5_fr regOne (by simp [sysReg_ne])).trans hGInv.hOne)
      ((hS5_fr regW (by simp [sysReg_ne])).trans hGInv.hW)
      (by rw [hS5_St, hS5_AL, hS5_AO]; right; omega) (by rw [hS5_OP, hS5_OL, hS5_AL, hS5_AO]; right; omega)
      (by rw [hS5_AL]; unfold Fits at hFitTot ⊢; omega) (by rw [hS5_St, hS5_AL]; unfold Fits; omega)
      (by rw [hS5_OL]; unfold Fits at hFitTot ⊢; omega) (by rw [hS5_OP, hS5_OL]; unfold Fits; omega)
      (by rw [hS5_AL, hS5_OL]; exact hFitTot) (by rw [hS5_AO, hS5_AL, hS5_OL]; unfold Fits; omega)
      (by rw [hS5_AL, hS5_OL, hS5_t]; omega)
  rw [hS5_St, hS5_AL, hS5_OP, hS5_OL] at hSB50
  rw [hS5_St, hS5_AL, hS5_OP, hS5_OL, hS5_AO] at hmem50 htc50
  rw [hS5_AL, hS5_OL, hS5_t] at ht50
  exact ⟨s50, (dPre.ramExec_eq (spec := spec)).trans eCat, by omega, hSB50, hmem50, hq50,
    fun a ha => by
      have h1 := htc50 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with ((ha0 | haQ) | haR) | haO; exact hGInv.hTouched a ha0; all_goals omega,
    by omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3⟩
      exact (hFr50 rg (by simp [nSB, nCu, nT1, nT2, nT3])).trans (hS5_fr rg (by simp [nOP, nOL, nSt, nAL, nAO]))⟩

end SharedHelpers

local macro "fg_notCore" : tactic =>
  `(tactic| (
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' (with_reducible apply And.intro)
    all_goals first
      | apply notCore_flatCtrl
      | (apply notCore_sys; decide)
      | (apply notCore_of_ne_sys; assumption)))

/-! ## §1. Bank-`0` Adversary Query Bridge (`flatAdvQBridgeCode`), Return (`flatAdvQRetCode`) & Halt (`flatAdvHaltCode`) -/

section AdvQGadgets

/-- `56`-instruction Bank-`0` adversary query bridge. -/
@[expose] def flatAdvQBridgeCode (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ)
    (fuelReg phaseReg : FG) : FProg :=
  [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
   .copy fcAdvSaveOut regAOut, .copy fcAdvSaveRet regRetIdx, .copy fcAdvSaveQLen regALen,
   .const regOutPtr (flatSlot w slotWords 0), .const regSrcB 0] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 7) ++
  [.const regBank dstBank] ++ ramLoadAtBankCode regOutPtr fcAdvSaveQLen (basePC + 30) ++ [.const phaseReg phaseVal]

@[simp] theorem flatAdvQBridgeCode_length (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ)
    (fuelReg phaseReg : FG) :
    (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg).length = 56 := by
  simp [flatAdvQBridgeCode, streamAppendCode_length, ramLoadAtBankCode_length]

theorem flatAdvQBridgeCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ) (fuelReg phaseReg : FG)
    (hFuel : isProtectedCapReg fuelReg = false) (hPh : isProtectedCapReg phaseReg = false)
    (hFZ : tgtOK fuelZeroPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 56 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg) := by
  unfold flatAdvQBridgeCode; repeat' (with_reducible apply progAllowed_append)
  · simp [ProgAllowed, InstrAllowed, hFuel, hFZ, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, isProt_flatCtrl, isProt_sys_nonCap]
  · exact flatSA_progAllowed (basePC + 7) fun t h1 h2 => hIn t (by omega) (by omega)
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]
  · exact ramLoadAtBankCode_progAllowed regOutPtr fcAdvSaveQLen (basePC + 30) rfl rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hPh]

theorem flatAdvQBridgeCode_progSmallC {w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ}
    (G_geom : BankGeom w slotWords) (fuelReg phaseReg : FG)
    (hFuelSm : RegSmall fuelReg = true) (hPhSm : RegSmall phaseReg = true)
    (hDst : dstBank < immCapC) (hPhVal : phaseVal < immCapC) (hFZ : fuelZeroPC < immCapC) (hEnd : basePC + 56 < immCapC) :
    ProgSmallC (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS0 := flatSlot_lt_immCapC G_geom (s := 0) (by decide)
  unfold flatAdvQBridgeCode; repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, hFuelSm, hFZ, hS0, c0]
  · exact flatSA_progSmallC (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hDst]
  · exact ramLoadAtBankCode_progSmallC regOutPtr fcAdvSaveQLen (basePC + 30) (regSmall_sys _) (regSmall_flatCtrl _ _) (by omega)
  · simp [ProgSmallC, InstrSmallC, hPhSm, hPhVal]

theorem flatAdvQBridgeCode_exec_zero {w slotWords dstBank phaseVal maxTime basePC fuelZeroPC : ℕ}
    {p : FProg} {fuelReg phaseReg : FG}
    (hProg : ProgAt p basePC (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg))
    (c : FCfg) (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0) (hF0 : c.data.regs fuelReg = 0) (hTime : c.time + 1 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = fuelZeroPC ∧ c'.data = c.data ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧ c'.time = c.time + 1 :=
  ⟨⟨fuelZeroPC, c.data, c.time + 1, c.queries, c.touched⟩,
    (by
      simpa [hpc] using exec_branch_eq_true (spec := spec) (maxTime := maxTime) c
        (by rw [hpc]; exact hProg 0 (by simp [flatAdvQBridgeCode])) (by rw [hF0, hZ]) hTime),
    rfl, rfl, rfl, rfl, rfl⟩

theorem flatAdvQBridgeCode_exec_pos_at {w slotWords dstBank phaseVal maxTime basePC fuelZeroPC fuel advEnd : ℕ}
    {p : FProg} {fuelReg phaseReg : FG} (G_geom : BankGeom w slotWords) (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hFuelNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFuelNeSave : fuelReg ≠ fcAdvSaveOut ∧ fuelReg ≠ fcAdvSaveRet ∧ fuelReg ≠ fcAdvSaveQLen)
    (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
    (hPhNeSave : phaseReg ≠ fcAdvSaveOut ∧ phaseReg ≠ fcAdvSaveRet ∧ phaseReg ≠ fcAdvSaveQLen)
    (hPhNeFuel : phaseReg ≠ fuelReg) (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC) (hFuel : c.data.regs fuelReg = fuel + 1)
    (hFitFuel : Fits w fuel) (hFitPh : Fits w phaseVal)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ advEnd)
    (hQLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords) (hQLenBank : 1 + wordsFor w (c.data.regs regALen) ≤ bankSz w)
    (hFitQLen : Fits w (c.data.regs regALen)) (hTime : c.time + (42 * c.data.regs regALen + 17) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 56 ∧ c'.data.regs fuelReg = fuel ∧
      c'.data.regs fcAdvSaveOut = c.data.regs regAOut ∧ c'.data.regs fcAdvSaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcAdvSaveQLen = c.data.regs regALen ∧ c'.data.regs phaseReg = phaseVal ∧
      c'.data.mem = writeWords (writeWords c.data.mem (flatSlot w slotWords 0) (packBits w qBits)) dstBank (qBits.length :: packBits w qBits) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (42 * c.data.regs regALen + 17) ∧
      ∀ rg : FG, rg ∉ ([fuelReg, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, phaseReg,
                         regOutPtr, regOutLen, regBank, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hS0Ge := flatSlot_ge_three_bank w slotWords 0
  have hS0End : flatSlot w slotWords 0 + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega
  let pre : FProg :=
    [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
     .copy fcAdvSaveOut regAOut, .copy fcAdvSaveRet regRetIdx, .copy fcAdvSaveQLen regALen]
  let segSA : FProg :=
    [.const regOutPtr (flatSlot w slotWords 0), .const regSrcB 0] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 7)
  let segLd : FProg := [.const regBank dstBank] ++ ramLoadAtBankCode regOutPtr fcAdvSaveQLen (basePC + 30) ++ [.const phaseReg phaseVal]
  rw [show flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg = pre ++ (segSA ++ segLd) by
    simp [flatAdvQBridgeCode, pre, segSA, segLd, List.append_assoc]] at hProg
  obtain ⟨hP0, hP12⟩ := ProgAt.split_append hProg
  obtain ⟨hP1, hP2⟩ := ProgAt.split_append hP12
  obtain ⟨s5, ePre, hS5_pc, hS5_m, hS5_q, hS5_tc, hS5_t, hS5_F, hS5_SO, hS5_SR, hS5_SQ, hS5_fr⟩ :=
    step_saveFuel3 (spec := spec) (maxTime := maxTime) fuelReg fcAdvSaveOut fcAdvSaveRet fcAdvSaveQLen
      hFuelNeSys hFuelNeSave
      (fun s hs k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> exact flatCtrl_ne_sys _ (by decide) k hk)
      ⟨flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide), flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide), flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)⟩
      hP0 c hpc hGInv.hZero hGInv.hOne hFuel hFitFuel (by omega)
  have hS5_sys : ∀ k hk, s5.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk =>
    hS5_fr _ (by simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, (hFuelNeSys k hk).symm, sys_eq_flatCtrl_false])
  have hS5_AP : s5.data.regs regAPtr = c.data.regs regAPtr := hS5_sys 10 (by decide)
  have hS5_AL : s5.data.regs regALen = c.data.regs regALen := hS5_sys 11 (by decide)
  obtain ⟨s29, eSA, hpc29, hOP29, hmem29, hq29, htc29, ht29, hFr29⟩ :=
    step_streamToSlot (spec := spec) (maxTime := maxTime) hw0 (by simpa [pre, segSA, Nat.add_assoc] using hP1) s5 hS5_pc
      ((hS5_sys 0 (by decide)).trans hGInv.hZero) ((hS5_sys 1 (by decide)).trans hGInv.hOne) ((hS5_sys 2 (by decide)).trans hGInv.hW)
      (by rw [hS5_AP, hS5_AL]; omega) (by rw [hS5_AL]; exact hFitQLen)
      (by rw [hS5_AP, hS5_AL]; unfold Fits; omega) (by rw [hS5_AL]; unfold Fits; omega) (by rw [hS5_AL, hS5_t]; omega)
  rw [hS5_AP, hS5_AL, hS5_m] at hmem29; rw [hS5_AP, hS5_AL, hS5_tc] at htc29; rw [hS5_AL, hS5_t] at ht29
  have hS29_SQ : s29.data.regs fcAdvSaveQLen = c.data.regs regALen :=
    (hFr29 _ (by simp [fcAdvSaveQLen, flatCtrl_eq_sys_false])).trans hS5_SQ
  obtain ⟨c', eLd, hpc', hPh', hmem', hq', htc', ht', hFr'⟩ :=
    step_loadBankSetPh (spec := spec) (maxTime := maxTime) regOutPtr fcAdvSaveQLen phaseReg
      (sysReg_ne (by decide)) (flatCtrl_ne_sys 12 (by decide) 3 (by decide))
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨sysReg_ne (by decide), flatCtrl_ne_sys 12 (by decide) _ (by decide)⟩)
      hw0 (by simpa [pre, segSA, segLd, streamAppendCode_length, Nat.add_assoc] using hP2) s29 (by omega)
      ((hFr29 regZero (by simp [sysReg_ne])).trans ((hS5_sys 0 (by decide)).trans hGInv.hZero))
      ((hFr29 regOne (by simp [sysReg_ne])).trans ((hS5_sys 1 (by decide)).trans hGInv.hOne))
      ((hFr29 regW (by simp [sysReg_ne])).trans ((hS5_sys 2 (by decide)).trans hGInv.hW))
      (by unfold Fits; omega) hFitPh (by rw [hOP29, hS29_SQ]; omega) (by rw [hS29_SQ]; exact hFitQLen)
      (by rw [hOP29, hS29_SQ]; unfold Fits; omega) (by rw [hS29_SQ]; unfold Fits; omega) (by rw [hS29_SQ]; omega)
  rw [hOP29, hS29_SQ] at hmem' htc'; rw [hS29_SQ] at ht'
  let qBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
  have hLenQ : qBits.length = c.data.regs regALen := unpackWords_length hw0 _ _ _
  have hUnp29 : unpackWords w s29.data.mem (flatSlot w slotWords 0) qBits.length = qBits := by
    rw [hmem29]; exact unpackWords_writeWords_packBits hw0 _ _ qBits
  rw [← hLenQ, hUnp29, hmem29] at hmem'
  have hFrAll : ∀ rg : FG, rg ∉ ([fuelReg, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, phaseReg,
      regOutPtr, regOutLen, regBank, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
    intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nF, nSO, nSR, nSQ, nPh, nOP, nOL, nBk, nSB, nCu, nT1, nT2, nT3⟩
    exact (hFr' rg (by simp [nBk, nPh, nOL, nSB, nCu, nT1, nT2, nT3])).trans
      ((hFr29 rg (by simp [nOP, nSB, nCu, nT1, nT2, nT3])).trans (hS5_fr rg (by simp [nF, nSO, nSR, nSQ])))
  have hKeep : ∀ rg : FG, (∀ k hk, rg ≠ sysReg k hk) → rg ≠ phaseReg → c'.data.regs rg = s29.data.regs rg :=
    fun rg hne hnePh => hFr' rg (by simp [hne, hnePh])
  exact ⟨c', (ePre.trans eSA).trans eLd,
    mkGlobalStateInv_of_frame hGInv hFrAll (by fg_notCore)
      (fun a => by rw [hmem']; exact writeWords_cons_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) (by rw [hLenQ]; exact hFitQLen) a)
      (fun a ha => by
        have h1 := htc' ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
        rcases h1 with ((rfl | ha29) | haS) | haD
        · omega
        · have h2 := htc29 ha29; simp only [Finset.mem_union, Finset.mem_Ico] at h2
          rcases h2 with (ha0 | haA) | haB; exact hGInv.hTouched a ha0; omega; omega
        all_goals omega),
    by omega,
    (hKeep fuelReg hFuelNeSys hPhNeFuel.symm).trans ((hFr29 fuelReg (by simp [hFuelNeSys])).trans hS5_F),
    (hKeep _ (flatCtrl_ne_sys 10 (by decide)) hPhNeSave.1.symm).trans ((hFr29 _ (by simp [flatCtrl_eq_sys_false])).trans hS5_SO),
    (hKeep _ (flatCtrl_ne_sys 11 (by decide)) hPhNeSave.2.1.symm).trans ((hFr29 _ (by simp [flatCtrl_eq_sys_false])).trans hS5_SR),
    (hKeep _ (flatCtrl_ne_sys 12 (by decide)) hPhNeSave.2.2.symm).trans hS29_SQ,
    hPh', hmem', by rw [hq', hq29, hS5_q], by omega, hFrAll⟩

/-- `52`-instruction Bank-`0` adversary answer bridge. -/
@[expose] def flatAdvQRetCode (w slotWords basePC advDispPC : ℕ) : FProg :=
  [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 0),
   .copy regALen fcAdvSaveQLen, .copy regAOut fcAdvSaveOut] ++
  concatPackToACode (basePC + 5) ++ [.copy regRetIdx fcAdvSaveRet, .jump advDispPC]

@[simp] theorem flatAdvQRetCode_length (w slotWords basePC advDispPC : ℕ) :
    (flatAdvQRetCode (r_A := r_A) w slotWords basePC advDispPC).length = 52 := by
  simp [flatAdvQRetCode, concatPackToACode_length]

theorem flatAdvQRetCode_progAllowed {tgtOK : ℕ → Prop} (w slotWords basePC advDispPC : ℕ)
    (hDisp : tgtOK advDispPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 52 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK (flatAdvQRetCode w slotWords basePC advDispPC) := by
  unfold flatAdvQRetCode; repeat' (with_reducible apply progAllowed_append)
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]
  · exact concatPackToACode_progAllowed (basePC + 5) rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap, hDisp]

theorem flatAdvQRetCode_progSmallC {w slotWords basePC advDispPC : ℕ}
    (G_geom : BankGeom w slotWords) (hDisp : advDispPC < immCapC) (hEnd : basePC + 52 < immCapC) :
    ProgSmallC (flatAdvQRetCode (r_A := r_A) w slotWords basePC advDispPC) := by
  have hS0 := flatSlot_lt_immCapC G_geom (s := 0) (by decide)
  unfold flatAdvQRetCode; repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcAdvSaveQLen, fcAdvSaveOut, hS0]
  · exact concatPackToACode_progSmallC (basePC := basePC + 5) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcAdvSaveRet, hDisp]

theorem flatAdvQRetCode_exec_at {w slotWords maxTime basePC advDispPC advEnd : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords) (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvQRetCode w slotWords basePC advDispPC))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs fcAdvSaveQLen) ≤ slotWords) (hRespGe : advEnd ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hOutEnd : c.data.regs fcAdvSaveOut + wordsFor w (c.data.regs fcAdvSaveQLen + c.data.regs regALen) ≤ advEnd)
    (hFitTot : Fits w (c.data.regs fcAdvSaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcAdvSaveQLen + c.data.regs regALen) + 12) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (flatSlot w slotWords 0) (c.data.regs fcAdvSaveQLen)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = advDispPC ∧ c'.data.regs regSrcB = (qBits ++ respBits).length ∧
      c'.data.regs regRetIdx = c.data.regs fcAdvSaveRet ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcAdvSaveOut) (packBits w (qBits ++ respBits)) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (21 * (c.data.regs fcAdvSaveQLen + c.data.regs regALen) + 12) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
                         regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide) hAdvEnd
      fcAdvSaveQLen fcAdvSaveOut (flatCtrl_ne_sys 12 (by decide)) (flatCtrl_ne_sys 10 (by decide))
      hP01 c hGInv hpc hQLenSlot hRespGe (by omega) hOutEnd hFitTot (by omega)
  have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.copy regRetIdx fcAdvSaveRet] s50
    (by simpa [concatPackToACode_length, Nat.add_assoc] using hP2) hpc50 (by simp; omega) ⟨trivial, trivial⟩
  let s51 := straightCfgRun [.copy regRetIdx fcAdvSaveRet] s50
  let c' : FCfg := ⟨advDispPC, s51.data, s51.time + 1, s51.queries, s51.touched⟩
  have hFrAll : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) → c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3, nRI⟩
    exact (straightCfgRun_reg_frame [.copy regRetIdx fcAdvSaveRet] s50 rg (by simp [writtenRegs, instrWrittenRegs, nRI])).trans
      (hFr50 rg (by simp [nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3]))
  exact ⟨c', eCore.trans (dSuf.ramExec_eq (spec := spec)),
    mkGlobalStateInv_of_frame hGInv hFrAll (by fg_notCore)
      (fun a => by change s50.data.mem a < 2 ^ w; rw [hmem50]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a) htc50,
    rfl, by simp [c', s51, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regSrcB, regRetIdx, hSB50],
    by simp [c', s51, straightCfgRun, straightCfgStep, RAMData.set, hFr50 fcAdvSaveRet (by simp [fcAdvSaveRet, flatCtrl_eq_sys_false])],
    hmem50, hq50, by dsimp [c', s51, straightCfgRun, straightCfgStep]; omega, hFrAll⟩

/-- `12`-instruction adversary-halt / fuel-zero bool loader. -/
@[expose] def flatAdvHaltCode (dstBank phaseVal basePC : ℕ) (bitReg phaseReg : FG) : FProg :=
  extractBoolBitCode bitReg basePC ++ [.jump (basePC + 7), .const bitReg 0, .const regBank dstBank] ++
  loadBoolAtBankCode bitReg ++ [.const phaseReg phaseVal]

@[simp] theorem flatAdvHaltCode_length (dstBank phaseVal basePC : ℕ) (bitReg phaseReg : FG) :
    (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg).length = 12 := by
  simp [flatAdvHaltCode, extractBoolBitCode_length, loadBoolAtBankCode_length]

theorem flatAdvHaltCode_progAllowed {tgtOK : ℕ → Prop} (dstBank phaseVal basePC : ℕ)
    (bitReg phaseReg : FG) (hBit : isProtectedCapReg bitReg = false) (hPh : isProtectedCapReg phaseReg = false)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 12 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg) := by
  unfold flatAdvHaltCode; repeat' (with_reducible apply progAllowed_append)
  · exact extractBoolBitCode_progAllowed bitReg basePC (by simp [hBit]) (hIn (basePC + 5) (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hBit, isProt_sys_nonCap, hIn (basePC + 7) (by omega) (by omega)]
  · exact loadBoolAtBankCode_progAllowed bitReg
  · simp [ProgAllowed, InstrAllowed, hPh]

theorem flatAdvHaltCode_progSmallC {dstBank phaseVal basePC : ℕ} (bitReg phaseReg : FG)
    (hBitSm : RegSmall bitReg = true) (hPhSm : RegSmall phaseReg = true)
    (hDst : dstBank < immCapC) (hPhVal : phaseVal < immCapC) (hEnd : basePC + 12 < immCapC) :
    ProgSmallC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  unfold flatAdvHaltCode; repeat' (with_reducible apply progSmallC_append)
  · exact extractBoolBitCode_progSmallC bitReg basePC hBitSm (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hBitSm, c0, hDst, show basePC + 7 < immCapC by omega]
  · exact loadBoolAtBankCode_progSmallC bitReg hBitSm
  · simp [ProgSmallC, InstrSmallC, hPhSm, hPhVal]

private theorem flatAdvHaltCode_exec_load {r₀ w slotWords dstBank phaseVal maxTime basePC : ℕ}
    {p : FProg} {bitReg phaseReg : FG} (G_geom : BankGeom w slotWords)
    (hBitNeSys : ∀ k hk, bitReg ≠ sysReg k hk) (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk) (hPhNeBit : phaseReg ≠ bitReg)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg))
    (snap : RAMSnapshot r₀) (b : Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC + 7)
    (hBit : c.data.regs bitReg = if b then 1 else 0) (hFitPh : Fits w phaseVal)
    (hMemSnap : ∀ u < bankSz w, c.data.mem (dstBank + u) = snap.data.mem u) (hTime : c.time + 5 ≤ maxTime) :
    ∃ (c₀ : RAMCfg r₀) (c' : FCfg),
      ramLoad w snap [b] = some c₀ ∧ ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 12 ∧ c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c'.data.regs bitReg = (if b then 1 else 0) ∧ c'.data.regs phaseReg = phaseVal ∧
      (∀ u < bankSz w, c'.data.mem (dstBank + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < dstBank ∨ dstBank + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + 5 ∧
      ∀ rg : FG, rg ∉ ([regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hB2 : 2 ≤ bankSz w := by have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega); omega
  obtain ⟨hP02, hP3⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
  obtain ⟨_, hP1⟩ := ProgAt.split_append hP01
  let s1 := RAMCfg.mk (basePC + 8) (c.data.set regBank dstBank) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; simpa [extractBoolBitCode_length, Nat.add_assoc] using hP1 2 (by simp)) (by unfold Fits; omega) (by omega)
  obtain ⟨c₀, s4, hLoad, eLoad, hpc4, hpc0, ht0, hq0, hregs0, hMemIn, hMemOut, hMemFits, hFr4, hq4, htc4, ht4⟩ :=
    loadBoolAtBankCode_exec (spec := spec) (w := w) (maxTime := maxTime) (bankSize := bankSz w)
      hw2 (hBitNeSys 16 (by decide)) hB2 (by omega) (by simpa [extractBoolBitCode_length, Nat.add_assoc] using hP2) snap b s1 rfl
      (by simp [s1, RAMData.set, sysReg_eq_iff, regOne, regBank, hGInv.hOne]) (by simp [s1, RAMData.set])
      (by simp [s1, RAMData.set, Function.update_of_ne (hBitNeSys 3 (by decide)), hBit]) hMemSnap (by dsimp [s1]; omega)
  let c' := RAMCfg.mk (basePC + 12) (s4.data.set phaseReg phaseVal) (s4.time + 1) s4.queries s4.touched
  have ePh : ramExec (spec := spec) w p maxTime s4 = ramExec w p maxTime c' := by
    simpa [c', hpc4, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) s4
      (by rw [hpc4]; simpa [extractBoolBitCode_length, loadBoolAtBankCode_length, Nat.add_assoc] using hP3 0 (by simp)) hFitPh (by dsimp [s1] at ht4; omega)
  have hFrAll : ∀ rg : FG, rg ∉ ([regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nBk, nT1, nPh⟩
    simp only [c', RAMData.set, Function.update_of_ne nPh]; rw [hFr4 rg nT1]; simp [s1, RAMData.set, Function.update_of_ne nBk]
  exact ⟨c₀, c', hLoad, e0.trans (eLoad.trans ePh),
    mkGlobalStateInv_of_frame hGInv hFrAll (by fg_notCore) (fun a => hMemFits a (hGInv.hMemFits a))
      (fun a ha => by have h1 := htc4 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1; rcases h1 with ha0 | haIco; exact hGInv.hTouched a ha0; omega),
    rfl, hpc0, ht0, hq0, hregs0, (hFrAll bitReg (by simp [hBitNeSys, hPhNeBit.symm])).trans hBit,
    by simp [c', RAMData.set], hMemIn, hMemOut, hq4, by dsimp [c', s1] at ht4 ⊢; omega, hFrAll⟩

theorem flatAdvHaltCode_exec_halt {r₀ w slotWords dstBank phaseVal maxTime basePC : ℕ}
    {p : FProg} {bitReg phaseReg : FG} (G_geom : BankGeom w slotWords)
    (hBitNeSys : ∀ k hk, bitReg ≠ sysReg k hk) (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk) (hPhNeBit : phaseReg ≠ bitReg)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg))
    (snap : RAMSnapshot r₀) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hFitPh : Fits w phaseVal)
    (hMemSnap : ∀ u < bankSz w, c.data.mem (dstBank + u) = snap.data.mem u) (hTime : c.time + 11 ≤ maxTime) :
    let b := decodeOrDefault false (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))
    ∃ (c₀ : RAMCfg r₀) (c' : FCfg),
      ramLoad w snap [b] = some c₀ ∧ ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 12 ∧ c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c'.data.regs bitReg = (if b then 1 else 0) ∧ c'.data.regs phaseReg = phaseVal ∧
      (∀ u < bankSz w, c'.data.mem (dstBank + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < dstBank ∨ dstBank + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + 11 ∧
      ∀ rg : FG, rg ∉ ([bitReg, regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨hP02, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  obtain ⟨s5, eExt, hpc5, hBit5, hFr5, hmem5, hq5, _, htc5, ht5⟩ :=
    extractBoolBitCode_exec (spec := spec) (w := w) (maxTime := maxTime) hw1
      (hBitNeSys 0 (by decide)).symm (hBitNeSys 1 (by decide)).symm (hBitNeSys 10 (by decide)).symm (hBitNeSys 11 (by decide)).symm
      hP0 c hpc hGInv.hZero hGInv.hOne (by omega)
  let s6 := RAMCfg.mk (basePC + 7) s5.data (s5.time + 1) s5.queries s5.touched
  have eJmp : ramExec (spec := spec) w p maxTime s5 = ramExec w p maxTime s6 := by
    simpa [s6, hpc5] using exec_jump (spec := spec) (maxTime := maxTime) s5
      (by rw [hpc5]; simpa [extractBoolBitCode_length] using hP1 0 (by simp)) (by omega)
  have hGS6 : GlobalStateInv w s6 := mkGlobalStateInv_of_frame (W := [bitReg]) hGInv (fun rg hrg => hFr5 rg (by simpa using hrg))
    (by fg_notCore) (fun a => by change s5.data.mem a < 2 ^ w; rw [hmem5]; exact hGInv.hMemFits a)
    (fun a ha => by rcases Finset.mem_insert.1 (htc5 ha) with rfl | h0; exact hAPtrLt; exact hGInv.hTouched a h0)
  obtain ⟨c₀, c', hLoad, eTail, hG', hpc', hpc0, ht0, hq0, hregs0, hBit', hPh', hMemIn, hMemOut, hq', ht', hFr'⟩ :=
    flatAdvHaltCode_exec_load (spec := spec) (maxTime := maxTime) G_geom hBitNeSys hPhNeSys hPhNeBit hDstBank hProg
      snap _ s6 hGS6 rfl hBit5 hFitPh (fun u hu => by change s5.data.mem _ = _; rw [hmem5]; exact hMemSnap u hu) (by dsimp [s6]; omega)
  exact ⟨c₀, c', hLoad, eExt.trans (eJmp.trans eTail), hG', hpc', hpc0, ht0, hq0, hregs0,
    hBit', hPh', hMemIn, fun a ha => (hMemOut a ha).trans (by change s5.data.mem a = _; rw [hmem5]),
    by rw [hq']; exact hq5, by dsimp [s6] at ht'; omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nB, nBk, nT1, nPh⟩
      exact (hFr' rg (by simp [nBk, nT1, nPh])).trans (hFr5 rg nB)⟩

theorem flatAdvHaltCode_exec_fuelZero {r₀ w slotWords dstBank phaseVal maxTime basePC : ℕ}
    {p : FProg} {bitReg phaseReg : FG} (G_geom : BankGeom w slotWords)
    (hBitNeSys : ∀ k hk, bitReg ≠ sysReg k hk) (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk) (hPhNeBit : phaseReg ≠ bitReg)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg))
    (snap : RAMSnapshot r₀) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC + 6)
    (hFitPh : Fits w phaseVal) (hMemSnap : ∀ u < bankSz w, c.data.mem (dstBank + u) = snap.data.mem u) (hTime : c.time + 6 ≤ maxTime) :
    ∃ (c₀ : RAMCfg r₀) (c' : FCfg),
      ramLoad w snap [false] = some c₀ ∧ ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 12 ∧ c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c'.data.regs bitReg = 0 ∧ c'.data.regs phaseReg = phaseVal ∧
      (∀ u < bankSz w, c'.data.mem (dstBank + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < dstBank ∨ dstBank + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + 6 ∧
      ∀ rg : FG, rg ∉ ([bitReg, regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP02, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
  obtain ⟨_, hP1⟩ := ProgAt.split_append hP01
  let s1 := RAMCfg.mk (basePC + 7) (c.data.set bitReg 0) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; simpa [extractBoolBitCode_length, Nat.add_assoc] using hP1 1 (by simp)) (Nat.two_pow_pos w) (by omega)
  have hGS1 : GlobalStateInv w s1 := mkGlobalStateInv_of_frame (W := [bitReg]) hGInv
    (fun rg hrg => by simp [s1, RAMData.set, Function.update_of_ne (by simpa using hrg)]) (by fg_notCore) hGInv.hMemFits hGInv.hTouched
  obtain ⟨c₀, c', hLoad, eTail, hG', hpc', hpc0, ht0, hq0, hregs0, hBit', hPh', hMemIn, hMemOut, hq', ht', hFr'⟩ :=
    flatAdvHaltCode_exec_load (spec := spec) (maxTime := maxTime) G_geom hBitNeSys hPhNeSys hPhNeBit hDstBank hProg
      snap false s1 hGS1 rfl (by simp [s1, RAMData.set]) hFitPh hMemSnap (by dsimp [s1]; omega)
  exact ⟨c₀, c', hLoad, e0.trans eTail, hG', hpc', hpc0, ht0, hq0, hregs0, by simpa using hBit',
    hPh', hMemIn, hMemOut, hq', by dsimp [s1] at ht'; omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nB, nBk, nT1, nPh⟩
      exact (hFr' rg (by simp [nBk, nT1, nPh])).trans (by simp [s1, RAMData.set, Function.update_of_ne nB])⟩

end AdvQGadgets

/-! ## §2. `R_pref.handlePreP` Tag Splitter (`flatPreExitCode`) -/

section PreExitGadget

/-- `64`-instruction `R_pref.handlePreP` output tag splitter. -/
@[expose] def flatPreExitCode (w slotWords basePC extractCtxPC contPC : ℕ) : FProg :=
  [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) (basePC + 34),
   .const fcPaused 1, .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)] ++
  wordShiftRight1PackCode (basePC + 7) ++
  [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump extractCtxPC,
   .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)] ++
  wordShiftRight1PackCode (basePC + 37) ++
  [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump contPC]

@[simp] theorem flatPreExitCode_length (w slotWords basePC extractCtxPC contPC : ℕ) :
    (flatPreExitCode (r_A := r_A) w slotWords basePC extractCtxPC contPC).length = 64 := by
  simp [flatPreExitCode, wordShiftRight1PackCode_length]

theorem flatPreExitCode_progAllowed {tgtOK : ℕ → Prop} (w slotWords basePC extractCtxPC contPC : ℕ)
    (hExt : tgtOK extractCtxPC) (hCont : tgtOK contPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 64 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK (flatPreExitCode w slotWords basePC extractCtxPC contPC) := by
  unfold flatPreExitCode; repeat' (with_reducible apply progAllowed_append)
  · simp [ProgAllowed, InstrAllowed, fcPaused, isProt_flatCtrl, isProt_sys_nonCap, hIn (basePC + 34) (by omega) (by omega)]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 7) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap, hExt]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 37) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap, hCont]

theorem flatPreExitCode_progSmallC {w slotWords basePC extractCtxPC contPC : ℕ}
    (G_geom : BankGeom w slotWords) (hExt : extractCtxPC < immCapC) (hCont : contPC < immCapC) (hEnd : basePC + 64 < immCapC) :
    ProgSmallC (flatPreExitCode (r_A := r_A) w slotWords basePC extractCtxPC contPC) := by
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have hS3 := flatSlot_lt_immCapC G_geom (s := 3) (by decide)
  unfold flatPreExitCode; repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcPaused, c1, hS3, show basePC + 34 < immCapC by omega]
  · exact wordShiftRight1PackCode_progSmallC (basePC := basePC + 7) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hS3, hExt]
  · exact wordShiftRight1PackCode_progSmallC (basePC := basePC + 37) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hS3, hCont]

theorem flatPreExitCode_exec {w slotWords maxTime basePC extractCtxPC contPC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords) (hProg : ProgAt p basePC (flatPreExitCode w slotWords basePC extractCtxPC contPC))
    (tag : Bool) (tl : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = tag :: tl)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 3 * bankSz w)
    (hTlSlot : wordsFor w tl.length ≤ slotWords) (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (11 * (tl.length / w) + 24) ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = (if tag then extractCtxPC else contPC) ∧
      c'.data.regs regAPtr = flatSlot w slotWords 3 ∧ c'.data.regs regALen = tl.length ∧
      (tag = true → c'.data.regs fcPaused = 1) ∧ (tag = false → c'.data.regs fcPaused = c.data.regs fcPaused) ∧
      c'.data.mem = writeWords c.data.mem (flatSlot w slotWords 3) (packBits w tl) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (11 * (tl.length / w) + 24) ∧
      ∀ rg : FG, rg ∉ ([fcPaused, regAPtr, regALen, regOutPtr, regOutLen, regStage,
                         regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hLenEq : c.data.regs regALen = tl.length + 1 := by
    have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen); rw [hUnp] at h1; simp at h1; omega
  have hAPtrLt : c.data.regs regAPtr < 15 * bankSz w := by
    have : 1 ≤ wordsFor w (c.data.regs regALen) := by rw [hLenEq, wordsFor_succ hw0]; omega
    omega
  have hS3Ge := flatSlot_ge_three_bank w slotWords 3
  have hS3End : flatSlot w slotWords 3 + wordsFor w tl.length ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega
  have hFitS3 : Fits w (flatSlot w slotWords 3) := by unfold Fits; omega
  let mkTail : ℕ → ℕ → FProg := fun subPC jmpPC =>
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)] ++
      wordShiftRight1PackCode (subPC + 3) ++ [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump jmpPC]
  rw [show flatPreExitCode (r_A := r_A) w slotWords basePC extractCtxPC contPC =
      [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) (basePC + 34)] ++
      ([.const fcPaused 1] ++ (mkTail (basePC + 4) extractCtxPC ++ mkTail (basePC + 34) contPC)) by
    simp [flatPreExitCode, mkTail, List.append_assoc]] at hProg
  obtain ⟨hPTag, hPRest⟩ := ProgAt.split_append hProg
  obtain ⟨hPSet, hPTF⟩ := ProgAt.split_append hPRest
  obtain ⟨hPT, hPF⟩ := ProgAt.split_append hPTF
  obtain ⟨s3, eTag, hGS3, hpc3, hmem3, hq3, ht3, hFr3⟩ :=
    step_tagBit0 (spec := spec) (maxTime := maxTime) hw0 hPTag tag tl c hGInv hpc hUnp hAPtrLt (by omega)
  have hStepTail : ∀ (subPC jmpPC : ℕ) (s : FCfg),
      ProgAt p subPC (mkTail subPC jmpPC) → GlobalStateInv w s → s.pc = subPC →
      s.data.mem = c.data.mem → s.queries = c.queries → s.time ≤ c.time + 4 →
      s.data.regs regAPtr = c.data.regs regAPtr → s.data.regs regALen = c.data.regs regALen →
      ∃ c' : FCfg, ramExec (spec := spec) w p maxTime s = ramExec w p maxTime c' ∧ GlobalStateInv w c' ∧
        c'.pc = jmpPC ∧ c'.data.regs regAPtr = flatSlot w slotWords 3 ∧ c'.data.regs regALen = tl.length ∧
        c'.data.mem = writeWords c.data.mem (flatSlot w slotWords 3) (packBits w tl) ∧
        c'.queries = c.queries ∧ c'.time ≤ c.time + (11 * (tl.length / w) + 24) ∧
        ∀ rg : FG, rg ∉ ([regAPtr, regALen, regOutPtr, regOutLen, regStage, regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
          c'.data.regs rg = s.data.regs rg := by
    intro subPC jmpPC s hTail hGS hpcS hmemS hqS htS hSAP hSAL
    obtain ⟨hP01, hP2⟩ := ProgAt.split_append hTail
    obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
    have hP2' : ProgAt p (subPC + 27) [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump jmpPC] := by
      simpa [wordShiftRight1PackCode_length, Nat.add_assoc] using hP2
    let pre : FProg := [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)]
    have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre s hP0 hpcS (by simp [pre]; omega) ⟨trivial, trivial, hFitS3, trivial⟩
    let sP := straightCfgRun pre s
    have hSP_t : sP.time = s.time + 3 := straightCfgRun_time pre s rfl
    have hSP_fr : ∀ rg : FG, rg ≠ regOutPtr → rg ≠ regOutLen → rg ≠ regStage → sP.data.regs rg = s.data.regs rg :=
      fun rg h1' h2' h3' => straightCfgRun_reg_frame pre s rg (by simp [pre, writtenRegs, instrWrittenRegs, h1', h2', h3'])
    have hSP_OP : sP.data.regs regOutPtr = c.data.regs regAPtr := by
      simp [sP, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutPtr, regOutLen, regStage, hSAP]
    have hSP_OL : sP.data.regs regOutLen = c.data.regs regALen := by
      simp [sP, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutLen, regStage, regALen, regOutPtr, hSAL]
    have hSP_St : sP.data.regs regStage = flatSlot w slotWords 3 := by simp [sP, pre, straightCfgRun, straightCfgStep, RAMData.set]
    obtain ⟨s27, eShr, hpc27, _, hSB27, hmem27, hq27, htc27, ht27, hFr27⟩ :=
      wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) hw2 hP1 sP
        (by rw [straightCfgRun_pc pre s rfl, hpcS])
        ((hSP_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGS.hZero)
        ((hSP_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGS.hOne)
        ((hSP_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGS.hW)
        (by rw [hSP_OL, hLenEq]; omega) (by rw [hSP_OL]; exact hFitLen) (fun a _ => hGS.hMemFits (sP.data.regs regOutPtr + a))
        (by rw [hSP_OP, hSP_OL, hSP_St]; left; omega) (by rw [hSP_OP, hSP_OL]; unfold Fits; omega)
        (by rw [hSP_St, hSP_OL, hLenEq, Nat.add_sub_cancel]; unfold Fits; omega) (by rw [hSP_OL, hLenEq, Nat.add_sub_cancel, hSP_t]; omega)
    rw [hSP_OL, hLenEq, Nat.add_sub_cancel] at hSB27 ht27
    change s27.data.mem = writeWords s.data.mem _ (packBits w (List.drop 1 (unpackWords w s.data.mem _ _))) at hmem27
    rw [hSP_OP, hSP_OL, hSP_St, hmemS, hUnp] at hmem27
    rw [hSP_OP, hSP_OL, hSP_St] at htc27; rw [hSP_t] at ht27; simp only [List.drop_succ_cons, List.drop_zero] at hmem27
    let suf : FProg := [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB]
    have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) suf s27 (by simpa [suf] using hP2') (by omega) (by simp [suf]; omega) ⟨hFitS3, trivial, trivial⟩
    let s29 := straightCfgRun suf s27
    let c' : FCfg := ⟨jmpPC, s29.data, s29.time + 1, s29.queries, s29.touched⟩
    have hFrT : ∀ rg : FG, rg ∉ ([regAPtr, regALen, regOutPtr, regOutLen, regStage, regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = s.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
      exact (straightCfgRun_reg_frame suf s27 rg (by simp [suf, writtenRegs, instrWrittenRegs, nAP, nAL])).trans
        ((hFr27 rg (by simp [nSB, nT3, nPa, nCu, nOP, nT1, nT2])).trans (hSP_fr rg nOP nOL nSt))
    exact ⟨c', ((dPre.ramExec_eq (spec := spec)).trans eShr).trans (dSuf.ramExec_eq (spec := spec)),
      mkGlobalStateInv_of_frame hGS hFrT (by fg_notCore)
        (fun a => by change s27.data.mem a < 2 ^ w; rw [hmem27]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
        (fun a ha => by have h1 := htc27 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
                        rcases h1 with (ha0 | haS) | haD; exact hGS.hTouched a ha0; omega; (rw [hLenEq, Nat.add_sub_cancel] at haD; omega)),
      rfl, by simp [c', s29, suf, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regAPtr, regALen],
      by simp [c', s29, suf, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regSrcB, regAPtr, hSB27],
      hmem27, by rw [show c'.queries = s27.queries from rfl, hq27, show sP.queries = s.queries from rfl, hqS],
      by dsimp [c']; rw [straightCfgRun_time suf s27 rfl]; simp [suf]; omega, hFrT⟩
  have hS3_AP := hFr3 regAPtr (sysReg_ne (by decide)); have hS3_AL := hFr3 regALen (sysReg_ne (by decide))
  cases tag with
  | true =>
      have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
      let s4 := RAMCfg.mk (basePC + 4) (s3.data.set fcPaused 1) (s3.time + 1) s3.queries s3.touched
      have eSet : ramExec (spec := spec) w p maxTime s3 = ramExec w p maxTime s4 := by
        simpa [s4, hpc3, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) s3 (by rw [hpc3]; exact hPSet 0 (by simp)) hFit1 (by omega)
      have hFr4 : ∀ rg : FG, rg ≠ fcPaused → rg ≠ regTmp1 → s4.data.regs rg = c.data.regs rg :=
        fun rg h1 h2 => by simp [s4, RAMData.set, Function.update_of_ne h1, hFr3 rg h2]
      have hGS4 := mkGlobalStateInv_of_frame (c' := s4) (W := [fcPaused]) hGS3
        (fun rg h => by simp [s4, RAMData.set, Function.update_of_ne (by simpa using h)]) (by fg_notCore) hGS3.hMemFits hGS3.hTouched
      obtain ⟨c', eT, hG', hpc', hAP', hAL', hmem', hq', ht', hFr'⟩ :=
        hStepTail (basePC + 4) extractCtxPC s4 (by simpa [mkTail, Nat.add_assoc] using hPT) hGS4 rfl hmem3 hq3 (by dsimp [s4]; omega)
          (hFr4 regAPtr (flatCtrl_ne_sys 2 (by decide) 10 (by decide)).symm (sysReg_ne (by decide)))
          (hFr4 regALen (flatCtrl_ne_sys 2 (by decide) 11 (by decide)).symm (sysReg_ne (by decide)))
      exact ⟨c', eTag.trans (eSet.trans eT), hG', hpc', hAP', hAL',
        fun _ => (hFr' fcPaused (by simp [fcPaused, flatCtrl_eq_sys_false])).trans (by simp [s4, RAMData.set]),
        fun h => Bool.noConfusion h, hmem', hq', ht', fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          rcases hrg with ⟨nFP, nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
          exact (hFr' rg (by simp [nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3])).trans (hFr4 rg nFP nT1)⟩
  | false =>
      obtain ⟨c', eT, hG', hpc', hAP', hAL', hmem', hq', ht', hFr'⟩ :=
        hStepTail (basePC + 34) contPC s3 (by simpa [mkTail, wordShiftRight1PackCode_length, Nat.add_assoc] using hPF)
          hGS3 hpc3 hmem3 hq3 (by omega) hS3_AP hS3_AL
      exact ⟨c', eTag.trans eT, hG', hpc', hAP', hAL', fun h => Bool.noConfusion h,
        fun _ => (hFr' fcPaused (by simp [fcPaused, flatCtrl_eq_sys_false])).trans (hFr3 fcPaused (flatCtrl_ne_sys 2 (by decide) 16 (by decide))),
        hmem', hq', ht', fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          rcases hrg with ⟨_, nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
          exact (hFr' rg (by simp [nAP, nAL, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3])).trans (hFr3 rg nT1)⟩

end PreExitGadget

/-! ## §3. Stage-2 `R_pref` `MPrimGA + SessGA` Router (`flatR2SessBridgeCode`) & Return (`flatR2SessRetCode`) -/

section R2SessGadgets

/-- `60`-instruction Stage-2 `R_pref` query router (`MPrimGA + SessGA`). -/
@[expose] def flatR2SessBridgeCode (w slotWords basePC primCallPC qUpPC : ℕ) : FProg :=
  [.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut,
   .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC,
   .copy fcR2SaveQLen regALen, .const regOutPtr (flatSlot w slotWords 1), .const regSrcB 0] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 8) ++
  [.const regOutPtr (flatSlot w slotWords 1), .copy regOutLen fcR2SaveQLen, .const regStage (upGQSlot w slotWords 0)] ++
  wordShiftRight1PackCode (basePC + 33) ++
  [.const regOutPtr (upGQSlot w slotWords 0), .copy regOutLen regSrcB, .jump qUpPC]

@[simp] theorem flatR2SessBridgeCode_length (w slotWords basePC primCallPC qUpPC : ℕ) :
    (flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC).length = 60 := by
  simp [flatR2SessBridgeCode, streamAppendCode_length, wordShiftRight1PackCode_length]

theorem flatR2SessBridgeCode_progAllowed {tgtOK : ℕ → Prop} (w slotWords basePC primCallPC qUpPC : ℕ)
    (hPrim : tgtOK primCallPC) (hQUp : tgtOK qUpPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 60 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC) := by
  unfold flatR2SessBridgeCode; repeat' (with_reducible apply progAllowed_append)
  · simp [ProgAllowed, InstrAllowed, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, isProt_flatCtrl, isProt_sys_nonCap, hPrim]
  · exact flatSA_progAllowed (basePC + 8) fun t h1 h2 => hIn t (by omega) (by omega)
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 33) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap, hQUp]

theorem flatR2SessBridgeCode_progSmallC {w slotWords basePC primCallPC qUpPC : ℕ}
    (G_geom : BankGeom w slotWords) (hPrim : primCallPC < immCapC) (hQUp : qUpPC < immCapC) (hEnd : basePC + 60 < immCapC) :
    ProgSmallC (flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS1 := flatSlot_lt_immCapC G_geom (s := 1) (by decide)
  have hUp : upGQSlot w slotWords 0 < immCapC := G_geom.slot_lt_immCap (by decide)
  unfold flatR2SessBridgeCode; repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, hPrim, hS1, c0]
  · exact flatSA_progSmallC (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR2SaveQLen, hS1, hUp]
  · exact wordShiftRight1PackCode_progSmallC (basePC := basePC + 33) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hUp, hQUp]

private theorem flatR2SessBridge_pre {w maxTime basePC primCallPC : ℕ} {p : FProg} (hw0 : 0 < w)
    (hProg : ProgAt p basePC
      ([.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut] ++
       [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC]))
    (tag : Bool) (tl : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = tag :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = (if tag then basePC + 5 else primCallPC) ∧
      c'.data.regs fcR2SaveRet = c.data.regs regRetIdx ∧ c'.data.regs fcR2SaveOut = c.data.regs regAOut ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 5 ∧
      ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, regTmp1] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : FProg := [.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega) ⟨trivial, trivial, trivial⟩
  let s2 := straightCfgRun pre c
  have hS2_fr : ∀ rg : FG, rg ≠ fcR2SaveRet → rg ≠ fcR2SaveOut → s2.data.regs rg = c.data.regs rg :=
    fun rg h1 h2 => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, h1, h2])
  have hS2_sys : ∀ k hk, s2.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk =>
    hS2_fr _ (flatCtrl_ne_sys 18 (by decide) k hk).symm (flatCtrl_ne_sys 17 (by decide) k hk).symm
  have hGS2 := mkGlobalStateInv_of_frame (c' := s2) (W := [fcR2SaveRet, fcR2SaveOut]) hGInv
    (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hS2_fr rg h.1 h.2)
    (by fg_notCore) hGInv.hMemFits hGInv.hTouched
  obtain ⟨c', eTag, hG', hpc', hmem', hq', ht', hFr'⟩ :=
    step_tagBit0 (spec := spec) (maxTime := maxTime) hw0 hP1 tag tl s2 hGS2 (by rw [straightCfgRun_pc pre c rfl, hpc])
      (by rw [hS2_sys 10 (by decide), hS2_sys 11 (by decide)]; exact hUnp)
      (by rw [hS2_sys 10 (by decide)]; exact hAPtrLt) (by rw [straightCfgRun_time pre c rfl]; simp [pre]; omega)
  exact ⟨c', (dPre.ramExec_eq (spec := spec)).trans eTag, hG', by rw [hpc']; cases tag <;> simp [Nat.add_assoc],
    (hFr' fcR2SaveRet (flatCtrl_ne_sys 18 (by decide) 16 (by decide))).trans
      (by simp [s2, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut, flatCtrl_eq_iff]),
    (hFr' fcR2SaveOut (flatCtrl_ne_sys 17 (by decide) 16 (by decide))).trans
      (by simp [s2, pre, straightCfgRun, straightCfgStep, RAMData.set, fcR2SaveRet, fcR2SaveOut, sys_eq_flatCtrl_false]),
    hmem', hq', by rw [ht', straightCfgRun_time pre c rfl]; simp [pre], fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr' rg hrg.2.2).trans (hS2_fr rg hrg.1 hrg.2.1)⟩

theorem flatR2SessBridgeCode_exec_mprim {w slotWords maxTime basePC primCallPC qUpPC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords) (hProg : ProgAt p basePC (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC))
    (tl : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = primCallPC ∧
      c'.data.regs fcR2SaveRet = c.data.regs regRetIdx ∧ c'.data.regs fcR2SaveOut = c.data.regs regAOut ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 5 ∧
      ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, regTmp1] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hP0 : ProgAt p basePC
      ([.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut] ++
       [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC]) := by
    rw [show flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC =
        ([.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut] ++
         [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC]) ++
        ([.copy fcR2SaveQLen regALen, .const regOutPtr (flatSlot w slotWords 1), .const regSrcB 0] ++
          streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 8) ++
          [.const regOutPtr (flatSlot w slotWords 1), .copy regOutLen fcR2SaveQLen, .const regStage (upGQSlot w slotWords 0)] ++
          wordShiftRight1PackCode (basePC + 33) ++ [.const regOutPtr (upGQSlot w slotWords 0), .copy regOutLen regSrcB, .jump qUpPC]) by
      simp [flatR2SessBridgeCode, List.append_assoc]] at hProg
    exact (ProgAt.split_append hProg).1
  simpa using flatR2SessBridge_pre (spec := spec) (maxTime := maxTime) (by have := G_geom.hw_lo; omega)
    hP0 false tl c hGInv hpc hUnp hAPtrLt hTime

theorem flatR2SessBridgeCode_exec_sess {w slotWords maxTime basePC primCallPC qUpPC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords) (hProg : ProgAt p basePC (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC))
    (sqBits : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: sqBits)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 3 * bankSz w)
    (hLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords) (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (21 * (sqBits.length + 1) + 11 * (sqBits.length / w) + 32) ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = qUpPC ∧
      c'.data.regs fcR2SaveRet = c.data.regs regRetIdx ∧ c'.data.regs fcR2SaveOut = c.data.regs regAOut ∧
      c'.data.regs fcR2SaveQLen = sqBits.length + 1 ∧ c'.data.regs regOutPtr = upGQSlot w slotWords 0 ∧
      c'.data.regs regOutLen = sqBits.length ∧
      c'.data.mem = writeWords (writeWords c.data.mem (flatSlot w slotWords 1) (packBits w (true :: sqBits)))
        (upGQSlot w slotWords 0) (packBits w sqBits) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (21 * (sqBits.length + 1) + 11 * (sqBits.length / w) + 32) ∧
      ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regOutPtr, regOutLen, regStage,
                         regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hLenEq : c.data.regs regALen = sqBits.length + 1 := by
    have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen); rw [hUnp] at h1; simp at h1; omega
  have hS1Ge := flatSlot_ge_three_bank w slotWords 1
  have hS1End : flatSlot w slotWords 1 + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 1) (by decide); omega
  have hUpGe : 14 * bankSz w ≤ upGQSlot w slotWords 0 := by unfold upGQSlot slotBase; omega
  have hUpEnd : upGQSlot w slotWords 0 + wordsFor w sqBits.length ≤ 15 * bankSz w := by
    have := G_geom.hSlot_fit; have := wordsFor_mono w (show sqBits.length ≤ c.data.regs regALen by omega); unfold upGQSlot slotBase; omega
  have hAPtrLt : c.data.regs regAPtr < 15 * bankSz w := by
    have : 1 ≤ wordsFor w (c.data.regs regALen) := by rw [hLenEq, wordsFor_succ hw0]; omega
    omega
  let segPre : FProg :=
    [.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut] ++
    [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC]
  let segSA : FProg :=
    [.const regOutPtr (flatSlot w slotWords 1), .const regSrcB 0] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 8)
  let segSh : FProg :=
    [.const regOutPtr (flatSlot w slotWords 1), .copy regOutLen fcR2SaveQLen, .const regStage (upGQSlot w slotWords 0)] ++
      wordShiftRight1PackCode (basePC + 33)
  let suf : FProg := [.const regOutPtr (upGQSlot w slotWords 0), .copy regOutLen regSrcB]
  rw [show flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC =
      segPre ++ ([.copy fcR2SaveQLen regALen] ++ (segSA ++ (segSh ++ (suf ++ [.jump qUpPC])))) by
    simp [flatR2SessBridgeCode, segPre, segSA, segSh, suf, List.append_assoc]] at hProg
  obtain ⟨hP0, hPRest⟩ := ProgAt.split_append hProg
  obtain ⟨hPCopy, hP123⟩ := ProgAt.split_append hPRest
  obtain ⟨hP1, hP23⟩ := ProgAt.split_append hP123
  obtain ⟨hP2, hP3⟩ := ProgAt.split_append hP23
  obtain ⟨s5, ePre, hGS5, hpc5, hS5_SR, hS5_SO, hmem5, hq5, ht5, hFr5⟩ :=
    flatR2SessBridge_pre (spec := spec) (maxTime := maxTime) hw0 hP0 true sqBits c hGInv hpc hUnp hAPtrLt (by omega)
  have hS5_AL : s5.data.regs regALen = c.data.regs regALen :=
    hFr5 _ (by simp [fcR2SaveRet, fcR2SaveOut, sys_eq_flatCtrl_false, sysReg_eq_iff, regALen, regTmp1])
  let s6 := RAMCfg.mk (basePC + 6) (s5.data.set fcR2SaveQLen (c.data.regs regALen)) (s5.time + 1) s5.queries s5.touched
  have e6 : ramExec (spec := spec) w p maxTime s5 = ramExec w p maxTime s6 := by
    simpa [s6, hpc5, Nat.add_assoc] using exec_copy (spec := spec) (maxTime := maxTime) s5
      (by rw [hpc5]; simpa [segPre] using hPCopy 0 (by simp)) hS5_AL (by omega)
  have hS6_fr : ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regTmp1] : List _) → s6.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [s6, RAMData.set, Function.update_of_ne hrg.2.2.1, hFr5 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.2])]
  have hS6_sys : ∀ k hk, k ≠ 16 → s6.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk h16 =>
    hS6_fr _ (by simp [fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, sys_eq_flatCtrl_false, sysReg_ne h16])
  have hS6_AP : s6.data.regs regAPtr = c.data.regs regAPtr := hS6_sys 10 (by decide) (by decide)
  have hS6_AL : s6.data.regs regALen = c.data.regs regALen := hS6_sys 11 (by decide) (by decide)
  obtain ⟨s30, eSA, hpc30, _, hmem30, hq30, htc30, ht30, hFr30⟩ :=
    step_streamToSlot (spec := spec) (maxTime := maxTime) hw0 (by simpa [segPre, segSA, Nat.add_assoc] using hP1) s6 rfl
      ((hS6_sys 0 (by decide) (by decide)).trans hGInv.hZero) ((hS6_sys 1 (by decide) (by decide)).trans hGInv.hOne)
      ((hS6_sys 2 (by decide) (by decide)).trans hGInv.hW) (by rw [hS6_AP, hS6_AL]; omega) (by rw [hS6_AL]; exact hFitLen)
      (by rw [hS6_AP, hS6_AL]; unfold Fits; omega) (by rw [hS6_AL]; unfold Fits; omega) (by rw [hS6_AL, hLenEq]; dsimp [s6]; omega)
  change s30.data.mem = writeWords s5.data.mem _ (packBits w (unpackWords w s5.data.mem _ _)) at hmem30
  rw [hS6_AP, hS6_AL, hmem5, hUnp] at hmem30; rw [hS6_AP, hS6_AL] at htc30; rw [hS6_AL] at ht30
  have hS30_SQ : s30.data.regs fcR2SaveQLen = c.data.regs regALen :=
    (hFr30 _ (by simp [fcR2SaveQLen, flatCtrl_eq_sys_false])).trans (by simp [s6, RAMData.set])
  obtain ⟨s57, eSh, hpc57, _, hSB57, hmem57, hq57, htc57, ht57, hFr57⟩ :=
    step_shiftSlot (spec := spec) (maxTime := maxTime) fcR2SaveQLen (flatCtrl_ne_sys 19 (by decide) 14 (by decide))
      hw2 (by simpa [segPre, segSA, segSh, streamAppendCode_length, Nat.add_assoc] using hP2) s30 (by omega)
      ((hFr30 regZero (by simp [sysReg_ne])).trans ((hS6_sys 0 (by decide) (by decide)).trans hGInv.hZero))
      ((hFr30 regOne (by simp [sysReg_ne])).trans ((hS6_sys 1 (by decide) (by decide)).trans hGInv.hOne))
      ((hFr30 regW (by simp [sysReg_ne])).trans ((hS6_sys 2 (by decide) (by decide)).trans hGInv.hW))
      (fun a => by rw [hmem30]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
      (by rw [hS30_SQ, hLenEq]; omega) (by rw [hS30_SQ]; exact hFitLen) (by rw [hS30_SQ]; omega)
      (by rw [hS30_SQ]; unfold Fits; omega) (by rw [hS30_SQ, hLenEq, Nat.add_sub_cancel]; unfold Fits; omega)
      (by rw [hS30_SQ, hLenEq, Nat.add_sub_cancel]; dsimp [s6] at ht30; omega)
  rw [hS30_SQ, hLenEq, Nat.add_sub_cancel] at hSB57 ht57
  rw [hS30_SQ, hmem30, hLenEq, ← List.length_cons (a := true) (as := sqBits), unpackWords_writeWords_packBits hw0] at hmem57
  rw [hS30_SQ] at htc57; simp only [List.drop_succ_cons, List.drop_zero] at hmem57
  have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) suf s57
    (by simpa [segPre, segSA, segSh, streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP3)
    (by omega) (by simp [suf]; dsimp [s6] at ht30; omega) ⟨by simp [straightStepOK, Fits]; omega, trivial, trivial⟩
  let s59 := straightCfgRun suf s57
  let c' : FCfg := ⟨qUpPC, s59.data, s59.time + 1, s59.queries, s59.touched⟩
  have hS59_fr : ∀ rg : FG, rg ≠ regOutPtr → rg ≠ regOutLen → c'.data.regs rg = s57.data.regs rg :=
    fun rg h1 h2 => straightCfgRun_reg_frame suf s57 rg (by simp [suf, writtenRegs, instrWrittenRegs, h1, h2])
  have hFrAll : ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regOutPtr, regOutLen, regStage,
      regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nSR, nSO, nSQ, nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3⟩
    exact (hS59_fr rg nOP nOL).trans ((hFr57 rg (by simp [nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3])).trans
      ((hFr30 rg (by simp [nOP, nSB, nCu, nT1, nT2, nT3])).trans (hS6_fr rg (by simp [nSR, nSO, nSQ, nT1]))))
  have hKeepC : ∀ (k : ℕ) (hk : k < 32), c'.data.regs (flatCtrl k hk) = s30.data.regs (flatCtrl k hk) := fun k hk =>
    (hS59_fr _ (flatCtrl_ne_sys k hk 14 (by decide)) (flatCtrl_ne_sys k hk 15 (by decide))).trans
      (hFr57 _ (by simp [flatCtrl_eq_sys_false]))
  exact ⟨c', (((ePre.trans e6).trans eSA).trans eSh).trans (dSuf.ramExec_eq (spec := spec)),
    mkGlobalStateInv_of_frame hGInv hFrAll (by fg_notCore)
      (fun a => by change s57.data.mem a < 2 ^ w; rw [hmem57]; exact writeWords_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) _ _ a)
      (fun a ha => by
        have h1 := htc57 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
        rcases h1 with (ha30 | haS1) | haUp
        · have h2 := htc30 ha30; simp only [Finset.mem_union, Finset.mem_Ico] at h2
          rcases h2 with (ha6 | haA) | haB; exact hGS5.hTouched a ha6; omega; omega
        · omega
        · rw [hLenEq, Nat.add_sub_cancel] at haUp; omega),
    rfl,
    (hKeepC 18 (by decide)).trans ((hFr30 _ (by simp [flatCtrl_eq_sys_false])).trans
      (by dsimp only [s6, RAMData.set, fcR2SaveQLen]; rw [Function.update_of_ne (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))]; exact hS5_SR)),
    (hKeepC 17 (by decide)).trans ((hFr30 _ (by simp [flatCtrl_eq_sys_false])).trans
      (by dsimp only [s6, RAMData.set, fcR2SaveQLen]; rw [Function.update_of_ne (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))]; exact hS5_SO)),
    (hKeepC 19 (by decide)).trans (hS30_SQ.trans hLenEq),
    by simp [c', s59, suf, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutPtr, regOutLen],
    by simp [c', s59, suf, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regSrcB, regOutPtr, hSB57],
    hmem57, by rw [show c'.queries = s57.queries from straightCfgRun_queries suf s57, hq57, hq30]; exact hq5,
    by dsimp [c']; rw [straightCfgRun_time suf s57 rfl]; simp [suf]; dsimp [s6] at ht30; omega, hFrAll⟩

/-- `51`-instruction Stage-2 `SessGA` answer return bridge (`qRetOff`). -/
@[expose] def flatR2SessRetCode (w slotWords basePC : ℕ) : FProg :=
  [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 1),
   .copy regALen fcR2SaveQLen, .copy regAOut fcR2SaveOut] ++
  concatPackToACode (basePC + 5) ++ [.copy regOutLen regSrcB]

@[simp] theorem flatR2SessRetCode_length (w slotWords basePC : ℕ) :
    (flatR2SessRetCode (r_A := r_A) w slotWords basePC).length = 51 := by
  simp [flatR2SessRetCode, concatPackToACode_length]

theorem flatR2SessRetCode_progAllowed {tgtOK : ℕ → Prop} (w slotWords basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 51 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK (flatR2SessRetCode w slotWords basePC) := by
  unfold flatR2SessRetCode; repeat' (with_reducible apply progAllowed_append)
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]
  · exact concatPackToACode_progAllowed (basePC + 5) rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]

theorem flatR2SessRetCode_progSmallC {w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hEnd : basePC + 51 < immCapC) :
    ProgSmallC (flatR2SessRetCode (r_A := r_A) w slotWords basePC) := by
  have hS1 := flatSlot_lt_immCapC G_geom (s := 1) (by decide)
  unfold flatR2SessRetCode; repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR2SaveQLen, fcR2SaveOut, hS1]
  · exact concatPackToACode_progSmallC (basePC := basePC + 5) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys]

theorem flatR2SessRetCode_exec {w slotWords maxTime basePC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords) (hProg : ProgAt p basePC (flatR2SessRetCode w slotWords basePC))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs fcR2SaveQLen) ≤ slotWords) (hAnsGe : 4 * bankSz w ≤ c.data.regs regAPtr)
    (hAnsEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 15 * bankSz w)
    (hOutEnd : c.data.regs fcR2SaveOut + wordsFor w (c.data.regs fcR2SaveQLen + c.data.regs regALen) ≤ 3 * bankSz w)
    (hFitTot : Fits w (c.data.regs fcR2SaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcR2SaveQLen + c.data.regs regALen) + 11) ≤ maxTime) :
    let rawQBits := unpackWords w c.data.mem (flatSlot w slotWords 1) (c.data.regs fcR2SaveQLen)
    let ansBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 51 ∧ c'.data.regs regOutLen = (rawQBits ++ ansBits).length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcR2SaveOut) (packBits w (rawQBits ++ ansBits)) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (21 * (c.data.regs fcR2SaveQLen + c.data.regs regALen) + 11) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
                         regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide) (le_refl _)
      fcR2SaveQLen fcR2SaveOut (flatCtrl_ne_sys 19 (by decide)) (flatCtrl_ne_sys 17 (by decide))
      hP01 c hGInv hpc hQLenSlot (by omega) hAnsEnd hOutEnd hFitTot (by omega)
  have dSuf := straightCfgRun_dnq (w := w) (maxTime := maxTime) [.copy regOutLen regSrcB] s50
    (by simpa [concatPackToACode_length, Nat.add_assoc] using hP2) hpc50 (by simp; omega) ⟨trivial, trivial⟩
  let c' := straightCfgRun [.copy regOutLen regSrcB] s50
  have hFrAll : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3⟩
    exact (straightCfgRun_reg_frame [.copy regOutLen regSrcB] s50 rg (by simp [writtenRegs, instrWrittenRegs, nOL])).trans
      (hFr50 rg (by simp [nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3]))
  exact ⟨c', eCore.trans (dSuf.ramExec_eq (spec := spec)),
    mkGlobalStateInv_of_frame hGInv hFrAll (by fg_notCore)
      (fun a => by change s50.data.mem a < 2 ^ w; rw [hmem50]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a) htc50,
    by rw [straightCfgRun_pc _ s50 rfl, hpc50]; rfl, by simp [c', straightCfgRun, straightCfgStep, RAMData.set, hSB50],
    hmem50, hq50, by rw [straightCfgRun_time _ s50 rfl]; simp; omega, hFrAll⟩

end R2SessGadgets

/-! ## §4. CLI `R_adapt` `G₁` Query Bridge (`flatR1GameQCode`) & Return (`flatR1GameRetCode`) -/

section R1GameGadgets

/-- `87`-instruction CLI `R_adapt` query router & `G₁` bridge. -/
@[expose] def flatR1GameQCode (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ) (fuelReg : FG) : FProg :=
  [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC,
   .branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
   .copy fcR1SaveOut regAOut, .copy fcR1SaveRet regRetIdx, .copy fcR1SaveQLen regALen,
   .const regOutPtr (flatSlot w slotWords 2), .const regSrcB 0] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 10) ++
  [.const regOutPtr (flatSlot w slotWords 2), .copy regOutLen fcR1SaveQLen, .const regStage (flatSlot w slotWords 4)] ++
  wordShiftRight1PackCode (basePC + 35) ++
  [.copy regALen regSrcB, .const regBank (2 * bankSz w)] ++
  ramLoadAtBankCode regStage regALen (basePC + 61) ++ [.const fcR2SavePh r2PhVal]

@[simp] theorem flatR1GameQCode_length (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ) (fuelReg : FG) :
    (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg).length = 87 := by
  simp [flatR1GameQCode, streamAppendCode_length, wordShiftRight1PackCode_length, ramLoadAtBankCode_length]

theorem flatR1GameQCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ) (fuelReg : FG)
    (hFuel : isProtectedCapReg fuelReg = false) (hPrim : tgtOK primCallPC) (hFZ : tgtOK fuelZeroPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 87 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg) := by
  unfold flatR1GameQCode; repeat' (with_reducible apply progAllowed_append)
  · simp [ProgAllowed, InstrAllowed, hFuel, hPrim, hFZ, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, isProt_flatCtrl, isProt_sys_nonCap]
  · exact flatSA_progAllowed (basePC + 10) fun t h1 h2 => hIn t (by omega) (by omega)
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]
  · exact wordShiftRight1PackCode_progAllowed (basePC + 35) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]
  · exact ramLoadAtBankCode_progAllowed regStage regALen (basePC + 61) rfl rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, fcR2SavePh, isProt_flatCtrl]

theorem flatR1GameQCode_progSmallC {w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ}
    (G_geom : BankGeom w slotWords) (fuelReg : FG) (hFuelSm : RegSmall fuelReg = true)
    (hPhVal : r2PhVal < immCapC) (hPrim : primCallPC < immCapC) (hFZ : fuelZeroPC < immCapC) (hEnd : basePC + 87 < immCapC) :
    ProgSmallC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS2 := flatSlot_lt_immCapC G_geom (s := 2) (by decide)
  have hS4 := flatSlot_lt_immCapC G_geom (s := 4) (by decide)
  have hB2 : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
  unfold flatR1GameQCode; repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, hFuelSm, hPrim, hFZ, hS2, c0]
  · exact flatSA_progSmallC (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveQLen, hS2, hS4]
  · exact wordShiftRight1PackCode_progSmallC (basePC := basePC + 35) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hB2]
  · exact ramLoadAtBankCode_progSmallC regStage regALen (basePC + 61) (regSmall_sys _) (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcR2SavePh, hPhVal]

private theorem flatR1GameQ_progAt_tag {w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ}
    {p : FProg} {fuelReg : FG} (hProg : ProgAt p basePC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg)) :
    ProgAt p basePC [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC] ∧
    p[basePC + 3]? = some (.branch (.eq fuelReg regZero) fuelZeroPC) := by
  obtain ⟨hP05, _⟩ := ProgAt.split_append hProg; obtain ⟨hP04, _⟩ := ProgAt.split_append hP05
  obtain ⟨hP03, _⟩ := ProgAt.split_append hP04; obtain ⟨hP02, _⟩ := ProgAt.split_append hP03
  obtain ⟨hP01, _⟩ := ProgAt.split_append hP02; obtain ⟨hP0', _⟩ := ProgAt.split_append hP01
  exact ⟨(ProgAt.split_append (s₁ := [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC])
    (s₂ := [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne, .copy fcR1SaveOut regAOut,
            .copy fcR1SaveRet regRetIdx, .copy fcR1SaveQLen regALen, .const regOutPtr (flatSlot w slotWords 2), .const regSrcB 0]) hP0').1,
    hP0' 3 (by simp)⟩

theorem flatR1GameQCode_exec_mprim {w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC : ℕ}
    {p : FProg} {fuelReg : FG} (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (tl : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : FCfg, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = primCallPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 3 ∧
      ∀ rg : FG, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  simpa using step_tagBit0 (spec := spec) (maxTime := maxTime) (by have := G_geom.hw_lo; omega)
    (flatR1GameQ_progAt_tag hProg).1 false tl c hGInv hpc hUnp hAPtrLt hTime

theorem flatR1GameQCode_exec_fuelZero {w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC : ℕ}
    {p : FProg} {fuelReg : FG} (G_geom : BankGeom w slotWords) (hFuelNeT1 : fuelReg ≠ regTmp1)
    (hProg : ProgAt p basePC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (g1Bits : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: g1Bits)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hF0 : c.data.regs fuelReg = 0) (hTime : c.time + 4 ≤ maxTime) :
    ∃ c' : FCfg, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = fuelZeroPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 4 ∧
      ∀ rg : FG, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have ⟨hPTag, hpBr⟩ := flatR1GameQ_progAt_tag hProg
  obtain ⟨s3, eTag, hGS3, hpc3, hmem3, hq3, ht3, hFr3⟩ :=
    step_tagBit0 (spec := spec) (maxTime := maxTime) (by have := G_geom.hw_lo; omega) hPTag true g1Bits c hGInv hpc hUnp hAPtrLt (by omega)
  let c' : FCfg := ⟨fuelZeroPC, s3.data, s3.time + 1, s3.queries, s3.touched⟩
  have eBr : ramExec (spec := spec) w p maxTime s3 = ramExec w p maxTime c' := by
    simpa [c', hpc3] using exec_branch_eq_true (spec := spec) (maxTime := maxTime) s3
      (by rw [hpc3]; exact hpBr) (by rw [hFr3 fuelReg hFuelNeT1, hF0, hGS3.hZero]) (by omega)
  exact ⟨c', eTag.trans eBr, ⟨hGS3.hZero, hGS3.hOne, hGS3.hW, hGS3.hMemFits, hGS3.hTouched, hGS3.hCapsFit⟩, rfl, hmem3, hq3, by dsimp [c']; omega, hFr3⟩

theorem flatR1GameQCode_exec_pos {w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC fuel : ℕ}
    {p : FProg} {fuelReg : FG} (G_geom : BankGeom w slotWords) (hFuelNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFuelNeCtrl : fuelReg ≠ fcR1SaveOut ∧ fuelReg ≠ fcR1SaveRet ∧ fuelReg ≠ fcR1SaveQLen ∧ fuelReg ≠ fcR2SavePh)
    (hProg : ProgAt p basePC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (g1Bits : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hFuel : c.data.regs fuelReg = fuel + 1) (hFitFuel : Fits w fuel) (hFitPh : Fits w r2PhVal)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: g1Bits)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 2 * bankSz w)
    (hLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords) (hLenBank : 1 + wordsFor w g1Bits.length ≤ bankSz w)
    (hFitLen : Fits w (c.data.regs regALen)) (hTime : c.time + (42 * g1Bits.length + 11 * (g1Bits.length / w) + 58) ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 87 ∧ c'.data.regs fuelReg = fuel ∧
      c'.data.regs fcR1SaveOut = c.data.regs regAOut ∧ c'.data.regs fcR1SaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcR1SaveQLen = g1Bits.length + 1 ∧ c'.data.regs fcR2SavePh = r2PhVal ∧
      c'.data.mem = writeWords
        (writeWords (writeWords c.data.mem (flatSlot w slotWords 2) (packBits w (true :: g1Bits)))
          (flatSlot w slotWords 4) (packBits w g1Bits)) (2 * bankSz w) (g1Bits.length :: packBits w g1Bits) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (42 * g1Bits.length + 11 * (g1Bits.length / w) + 58) ∧
      ∀ rg : FG, rg ∉ ([fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
                         regOutPtr, regOutLen, regStage, regALen, regBank,
                         regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hLenEq : c.data.regs regALen = g1Bits.length + 1 := by
    have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen); rw [hUnp] at h1; simp at h1; omega
  have hS2Ge := flatSlot_ge_three_bank w slotWords 2
  have hS2End : flatSlot w slotWords 2 + wordsFor w (c.data.regs regALen) ≤ flatSlot w slotWords 4 := by unfold flatSlot; omega
  have hS4Ge := flatSlot_ge_three_bank w slotWords 4
  have hWLe := wordsFor_mono w (show g1Bits.length ≤ c.data.regs regALen by omega)
  have hS4End : flatSlot w slotWords 4 + wordsFor w g1Bits.length ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 4) (by decide); omega
  have hFitG1 : Fits w g1Bits.length := by unfold Fits at hFitLen ⊢; omega
  have hAPtrLt : c.data.regs regAPtr < 15 * bankSz w := by
    have : 1 ≤ wordsFor w (c.data.regs regALen) := by rw [hLenEq, wordsFor_succ hw0]; omega
    omega
  let segTag : FProg := [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) primCallPC]
  let segSave : FProg :=
    [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
     .copy fcR1SaveOut regAOut, .copy fcR1SaveRet regRetIdx, .copy fcR1SaveQLen regALen]
  let segSA : FProg :=
    [.const regOutPtr (flatSlot w slotWords 2), .const regSrcB 0] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 10)
  let segSh : FProg :=
    [.const regOutPtr (flatSlot w slotWords 2), .copy regOutLen fcR1SaveQLen, .const regStage (flatSlot w slotWords 4)] ++
      wordShiftRight1PackCode (basePC + 35)
  let segLd : FProg := [.const regBank (2 * bankSz w)] ++ ramLoadAtBankCode regStage regALen (basePC + 61) ++ [.const fcR2SavePh r2PhVal]
  rw [show flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg =
      segTag ++ (segSave ++ (segSA ++ (segSh ++ ([.copy regALen regSrcB] ++ segLd)))) by
    simp [flatR1GameQCode, segTag, segSave, segSA, segSh, segLd, List.append_assoc]] at hProg
  obtain ⟨hPTag, hP14⟩ := ProgAt.split_append hProg; obtain ⟨hPSave, hP24⟩ := ProgAt.split_append hP14
  obtain ⟨hP1, hP34⟩ := ProgAt.split_append hP24; obtain ⟨hP2, hP45⟩ := ProgAt.split_append hP34
  obtain ⟨hP3, hP4⟩ := ProgAt.split_append hP45
  obtain ⟨s3, eTag, hGS3, hpc3, hmem3, hq3, ht3, hFr3⟩ :=
    step_tagBit0 (spec := spec) (maxTime := maxTime) hw0 hPTag true g1Bits c hGInv hpc hUnp hAPtrLt (by omega)
  simp only [↓reduceIte] at hpc3
  obtain ⟨s8, eSave, hS8_pc, hS8_m, hS8_q, hS8_tc, hS8_t, hS8_F, hS8_SO0, hS8_SR0, hS8_SQ0, hS8_fr0⟩ :=
    step_saveFuel3 (spec := spec) (maxTime := maxTime) fuelReg fcR1SaveOut fcR1SaveRet fcR1SaveQLen
      hFuelNeSys ⟨hFuelNeCtrl.1, hFuelNeCtrl.2.1, hFuelNeCtrl.2.2.1⟩
      (fun s hs k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> exact flatCtrl_ne_sys _ (by decide) k hk)
      ⟨flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide), flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide), flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)⟩
      (by simpa [segTag] using hPSave) s3 hpc3 hGS3.hZero hGS3.hOne
      ((hFr3 fuelReg (hFuelNeSys 16 (by decide))).trans hFuel) hFitFuel (by omega)
  have hS8_SO : s8.data.regs fcR1SaveOut = c.data.regs regAOut := hS8_SO0.trans (hFr3 regAOut (sysReg_ne (by decide)))
  have hS8_SR : s8.data.regs fcR1SaveRet = c.data.regs regRetIdx := hS8_SR0.trans (hFr3 regRetIdx (sysReg_ne (by decide)))
  have hS8_SQ : s8.data.regs fcR1SaveQLen = c.data.regs regALen := hS8_SQ0.trans (hFr3 regALen (sysReg_ne (by decide)))
  have hS8_fr : ∀ rg : FG, rg ∉ ([fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, regTmp1] : List _) → s8.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hS8_fr0 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1])).trans (hFr3 rg hrg.2.2.2.2)
  have hS8_sys : ∀ k hk, k ≠ 16 → s8.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk h16 =>
    hS8_fr _ (by simp [fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, (hFuelNeSys k hk).symm, sys_eq_flatCtrl_false, sysReg_ne h16])
  have hS8_AP : s8.data.regs regAPtr = c.data.regs regAPtr := hS8_sys 10 (by decide) (by decide)
  have hS8_AL : s8.data.regs regALen = c.data.regs regALen := hS8_sys 11 (by decide) (by decide)
  obtain ⟨s32, eSA, hpc32, _, hmem32, hq32, htc32, ht32, hFr32⟩ :=
    step_streamToSlot (spec := spec) (maxTime := maxTime) hw0 (by simpa [segTag, segSave, segSA, Nat.add_assoc] using hP1)
      s8 hS8_pc ((hS8_sys 0 (by decide) (by decide)).trans hGInv.hZero)
      ((hS8_sys 1 (by decide) (by decide)).trans hGInv.hOne) ((hS8_sys 2 (by decide) (by decide)).trans hGInv.hW)
      (by rw [hS8_AP, hS8_AL]; omega) (by rw [hS8_AL]; exact hFitLen) (by rw [hS8_AP, hS8_AL]; unfold Fits; omega)
      (by rw [hS8_AL]; unfold Fits; omega) (by rw [hS8_AL, hLenEq, hS8_t, ht3]; omega)
  rw [hS8_AP, hS8_AL, hS8_m, hmem3, hUnp] at hmem32; rw [hS8_AP, hS8_AL, hS8_tc] at htc32; rw [hS8_AL, hS8_t, ht3] at ht32
  have hS32_SQ : s32.data.regs fcR1SaveQLen = c.data.regs regALen :=
    (hFr32 _ (by simp [fcR1SaveQLen, flatCtrl_eq_sys_false])).trans hS8_SQ
  obtain ⟨s59, eSh, hpc59, hSt59, hSB59, hmem59, hq59, htc59, ht59, hFr59⟩ :=
    step_shiftSlot (spec := spec) (maxTime := maxTime) fcR1SaveQLen (flatCtrl_ne_sys 15 (by decide) 14 (by decide))
      hw2 (by simpa [segTag, segSave, segSA, segSh, streamAppendCode_length, Nat.add_assoc] using hP2) s32 (by omega)
      ((hFr32 regZero (by simp [sysReg_ne])).trans ((hS8_sys 0 (by decide) (by decide)).trans hGInv.hZero))
      ((hFr32 regOne (by simp [sysReg_ne])).trans ((hS8_sys 1 (by decide) (by decide)).trans hGInv.hOne))
      ((hFr32 regW (by simp [sysReg_ne])).trans ((hS8_sys 2 (by decide) (by decide)).trans hGInv.hW))
      (fun a => by rw [hmem32]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
      (by rw [hS32_SQ, hLenEq]; omega) (by rw [hS32_SQ]; exact hFitLen) (by rw [hS32_SQ]; omega)
      (by rw [hS32_SQ]; unfold Fits; omega) (by rw [hS32_SQ, hLenEq, Nat.add_sub_cancel]; unfold Fits; omega)
      (by rw [hS32_SQ, hLenEq, Nat.add_sub_cancel]; omega)
  rw [hS32_SQ, hLenEq, Nat.add_sub_cancel] at hSB59 ht59
  rw [hS32_SQ, hmem32, hLenEq, ← List.length_cons (a := true) (as := g1Bits), unpackWords_writeWords_packBits hw0] at hmem59
  rw [hS32_SQ] at htc59; simp only [List.drop_succ_cons, List.drop_zero] at hmem59
  let s60 := RAMCfg.mk (basePC + 60) (s59.data.set regALen g1Bits.length) (s59.time + 1) s59.queries s59.touched
  have e59 : ramExec (spec := spec) w p maxTime s59 = ramExec w p maxTime s60 := by
    simpa [s60, hpc59, Nat.add_assoc] using exec_copy (spec := spec) (maxTime := maxTime) s59
      (by rw [hpc59]; simpa [segTag, segSave, segSA, segSh, streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP3 0 (by simp)) hSB59 (by omega)
  have hS60_St : s60.data.regs regStage = flatSlot w slotWords 4 := by simp [s60, RAMData.set, sysReg_eq_iff, regStage, regALen, hSt59]
  have hS60_AL : s60.data.regs regALen = g1Bits.length := by simp [s60, RAMData.set]
  obtain ⟨c', eLd, hpc', hPh', hmem', hq', htc', ht', hFr'⟩ :=
    step_loadBankSetPh (spec := spec) (maxTime := maxTime) regStage regALen fcR2SavePh
      (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩)
      hw0 (by simpa [segTag, segSave, segSA, segSh, segLd, streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP4) s60 rfl
      (by simp only [s60, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regALen)]
          exact (hFr59 regZero (by simp [sysReg_ne])).trans ((hFr32 regZero (by simp [sysReg_ne])).trans ((hS8_sys 0 (by decide) (by decide)).trans hGInv.hZero)))
      (by simp only [s60, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regALen)]
          exact (hFr59 regOne (by simp [sysReg_ne])).trans ((hFr32 regOne (by simp [sysReg_ne])).trans ((hS8_sys 1 (by decide) (by decide)).trans hGInv.hOne)))
      (by simp only [s60, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regALen)]
          exact (hFr59 regW (by simp [sysReg_ne])).trans ((hFr32 regW (by simp [sysReg_ne])).trans ((hS8_sys 2 (by decide) (by decide)).trans hGInv.hW)))
      (by unfold Fits; omega) hFitPh (by rw [hS60_St, hS60_AL]; omega) (by rw [hS60_AL]; exact hFitG1)
      (by rw [hS60_St, hS60_AL]; unfold Fits; omega) (by rw [hS60_AL]; unfold Fits; omega) (by rw [hS60_AL]; dsimp [s60]; omega)
  rw [hS60_St, hS60_AL] at hmem' htc'; rw [hS60_AL] at ht'
  have hmem'' : c'.data.mem = writeWords (writeWords (writeWords c.data.mem (flatSlot w slotWords 2) (packBits w (true :: g1Bits)))
      (flatSlot w slotWords 4) (packBits w g1Bits)) (2 * bankSz w) (g1Bits.length :: packBits w g1Bits) := by
    rw [hmem']; change writeWords s59.data.mem _ (_ :: packBits w (unpackWords w s59.data.mem _ _)) = _
    rw [hmem59, unpackWords_writeWords_packBits hw0]
  have hFrAll : ∀ rg : FG, rg ∉ ([fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
      regOutPtr, regOutLen, regStage, regALen, regBank, regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nF, nSO, nSR, nSQ, nPh, nOP, nOL, nSt, nAL, nBk, nSB, nPa, nCu, nT1, nT2, nT3⟩
    exact (hFr' rg (by simp [nBk, nPh, nOL, nSB, nCu, nT1, nT2, nT3])).trans
      ((show s60.data.regs rg = s59.data.regs rg by simp [s60, RAMData.set, Function.update_of_ne nAL]).trans
        ((hFr59 rg (by simp [nOP, nOL, nSt, nSB, nPa, nCu, nT1, nT2, nT3])).trans
          ((hFr32 rg (by simp [nOP, nSB, nCu, nT1, nT2, nT3])).trans (hS8_fr rg (by simp [nF, nSO, nSR, nSQ, nT1])))))
  have hKeep : ∀ rg : FG, (∀ k hk, rg ≠ sysReg k hk) → rg ≠ fcR2SavePh → c'.data.regs rg = s32.data.regs rg := fun rg hne hnePh =>
    (hFr' rg (by simp [hne, hnePh])).trans ((show s60.data.regs rg = s59.data.regs rg by simp [s60, RAMData.set, Function.update_of_ne (hne 11 (by decide))]).trans (hFr59 rg (by simp [hne])))
  exact ⟨c', ((((eTag.trans eSave).trans eSA).trans eSh).trans e59).trans eLd,
    mkGlobalStateInv_of_frame hGInv hFrAll (by fg_notCore)
      (fun a => by rw [hmem'']; exact writeWords_cons_packBits_lt (writeWords_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) _ _) hFitG1 a)
      (fun a ha => by
        have h1 := htc' ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
        rcases h1 with ((rfl | ha59) | haS4) | haB2
        · omega
        · have h2 := htc59 ha59; simp only [Finset.mem_union, Finset.mem_Ico] at h2
          rcases h2 with (ha32 | haS2) | haD4
          · have h3 := htc32 ha32; simp only [Finset.mem_union, Finset.mem_Ico] at h3
            rcases h3 with (ha8 | haA) | haB; exact hGS3.hTouched a ha8; omega; omega
          · omega
          · rw [hLenEq, Nat.add_sub_cancel] at haD4; omega
        all_goals omega),
    by omega,
    (hKeep fuelReg hFuelNeSys hFuelNeCtrl.2.2.2).trans ((hFr32 fuelReg (by simp [hFuelNeSys])).trans hS8_F),
    (hKeep _ (flatCtrl_ne_sys 13 (by decide)) (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans ((hFr32 _ (by simp [flatCtrl_eq_sys_false])).trans hS8_SO),
    (hKeep _ (flatCtrl_ne_sys 14 (by decide)) (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans ((hFr32 _ (by simp [flatCtrl_eq_sys_false])).trans hS8_SR),
    (hKeep _ (flatCtrl_ne_sys 15 (by decide)) (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans (hS32_SQ.trans hLenEq),
    hPh', hmem'', by rw [hq', show s60.queries = s59.queries from rfl, hq59, hq32, hS8_q, hq3], by dsimp [s60] at ht'; omega, hFrAll⟩

/-- `59`-instruction CLI `R_adapt` `G₁` answer return bridge. -/
@[expose] def flatR1GameRetCode (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ) : FProg :=
  [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 2),
   .copy regALen fcR1SaveQLen, .copy regAOut fcR1SaveOut] ++
  concatPackToACode (basePC + 5) ++ [.copy regOutLen regSrcB, .copy regRetIdx fcR1SaveRet] ++
  idxTableCode fcR1SavePh regTmp1 0 [r1InitDisp, r1HandleDisp, r1FinDisp] faultPC

@[simp] theorem flatR1GameRetCode_length (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ) :
    (flatR1GameRetCode (r_A := r_A) w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC).length = 59 := by
  simp [flatR1GameRetCode, concatPackToACode_length, idxTableCode_length]

theorem flatR1GameRetCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ)
    (hD0 : tgtOK r1InitDisp) (hD1 : tgtOK r1HandleDisp) (hD2 : tgtOK r1FinDisp)
    (hFlt : tgtOK faultPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 59 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatR1GameRetCode w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC) := by
  unfold flatR1GameRetCode; repeat' (with_reducible apply progAllowed_append)
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]
  · exact concatPackToACode_progAllowed (basePC + 5) rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]
  · exact idxTableCode_progAllowed fcR1SavePh regTmp1 rfl hFlt 0 [r1InitDisp, r1HandleDisp, r1FinDisp]
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> assumption)

theorem flatR1GameRetCode_progSmallC {w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ}
    (G_geom : BankGeom w slotWords) (hD0 : r1InitDisp < immCapC) (hD1 : r1HandleDisp < immCapC)
    (hD2 : r1FinDisp < immCapC) (hFlt : faultPC < immCapC) (hEnd : basePC + 59 < immCapC) :
    ProgSmallC (flatR1GameRetCode (r_A := r_A) w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC) := by
  have hS2 := flatSlot_lt_immCapC G_geom (s := 2) (by decide)
  unfold flatR1GameRetCode; repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveQLen, fcR1SaveOut, hS2]
  · exact concatPackToACode_progSmallC (basePC := basePC + 5) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveRet]
  · exact idxTableCode_progSmallC fcR1SavePh regTmp1 (regSmall_flatCtrl _ _) (regSmall_sys _) 0 [r1InitDisp, r1HandleDisp, r1FinDisp] faultPC
      (by simp; unfold immCapC; decide) hFlt
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> assumption)

theorem flatR1GameRetCode_exec {w slotWords maxTime basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR1GameRetCode w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC))
    (ph : Fin 3) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC) (hPh : c.data.regs fcR1SavePh = ph.val)
    (hQLenSlot : wordsFor w (c.data.regs fcR1SaveQLen) ≤ slotWords) (hRespGe : 2 * bankSz w ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hOutEnd : c.data.regs fcR1SaveOut + wordsFor w (c.data.regs fcR1SaveQLen + c.data.regs regALen) ≤ 2 * bankSz w)
    (hFitTot : Fits w (c.data.regs fcR1SaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcR1SaveQLen + c.data.regs regALen) + 18) ≤ maxTime) :
    let rawQBits := unpackWords w c.data.mem (flatSlot w slotWords 2) (c.data.regs fcR1SaveQLen)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = ([r1InitDisp, r1HandleDisp, r1FinDisp][ph.val]'(by simp [ph.isLt])) ∧
      c'.data.regs regOutLen = (rawQBits ++ respBits).length ∧ c'.data.regs regRetIdx = c.data.regs fcR1SaveRet ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcR1SaveOut) (packBits w (rawQBits ++ respBits)) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (21 * (c.data.regs fcR1SaveQLen + c.data.regs regALen) + 18) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
                         regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP02, hP3⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide) (by omega)
      fcR1SaveQLen fcR1SaveOut (flatCtrl_ne_sys 15 (by decide)) (flatCtrl_ne_sys 13 (by decide))
      hP01 c hGInv hpc hQLenSlot hRespGe (by omega) hOutEnd hFitTot (by omega)
  let mid : FProg := [.copy regOutLen regSrcB, .copy regRetIdx fcR1SaveRet]
  have dMid := straightCfgRun_dnq (w := w) (maxTime := maxTime) mid s50
    (by simpa [concatPackToACode_length, Nat.add_assoc] using hP2) hpc50 (by simp [mid]; omega) ⟨trivial, trivial, trivial⟩
  let s52 := straightCfgRun mid s50
  have hS52_fr : ∀ rg : FG, rg ≠ regOutLen → rg ≠ regRetIdx → s52.data.regs rg = s50.data.regs rg :=
    fun rg h1 h2 => straightCfgRun_reg_frame mid s50 rg (by simp [mid, writtenRegs, instrWrittenRegs, h1, h2])
  obtain ⟨c', eIdx, hpc', hFrIdx, hmemIdx, hqIdx, htcIdx, htIdx⟩ :=
    idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      (show fcR1SavePh ≠ regTmp1 from flatCtrl_ne_sys 16 (by decide) 16 (by decide)) 0 ph.val (basePC + 52) faultPC [r1InitDisp, r1HandleDisp, r1FinDisp] (by simp [ph.isLt])
      (by simpa [concatPackToACode_length, Nat.add_assoc] using hP3) s52 (by rw [straightCfgRun_pc mid s50 rfl, hpc50]; rfl)
      ((hS52_fr fcR1SavePh (flatCtrl_ne_sys 16 (by decide) 15 (by decide)) (flatCtrl_ne_sys 16 (by decide) 13 (by decide))).trans
        ((hFr50 fcR1SavePh (by simp [fcR1SavePh, flatCtrl_eq_sys_false])).trans (by rw [Nat.zero_add]; exact hPh)))
      (by have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo; unfold Fits; omega)
      (by rw [straightCfgRun_time mid s50 rfl]; simp [mid]; have := ph.isLt; omega)
  have hFrAll : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) → c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3, nRI⟩
    exact (hFrIdx rg nT1).trans ((hS52_fr rg nOL nRI).trans (hFr50 rg (by simp [nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3])))
  exact ⟨c', (eCore.trans (dMid.ramExec_eq (spec := spec))).trans eIdx,
    mkGlobalStateInv_of_frame hGInv hFrAll (by fg_notCore)
      (fun a => by rw [hmemIdx]; change s50.data.mem a < 2 ^ w; rw [hmem50]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
      (fun a ha => by rw [htcIdx] at ha; exact htc50 a ha),
    hpc',
    by rw [hFrIdx regOutLen (sysReg_ne (by decide))]; simp [s52, mid, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regOutLen, regRetIdx, hSB50],
    by rw [hFrIdx regRetIdx (sysReg_ne (by decide))]
       simp only [s52, mid, straightCfgRun, straightCfgStep, RAMData.set, Function.update_self, regOutLen, fcR1SaveRet]
       rw [Function.update_of_ne (flatCtrl_ne_sys 14 (by decide) 15 (by decide))]
       exact hFr50 fcR1SaveRet (by simp [fcR1SaveRet, flatCtrl_eq_sys_false]),
    by rw [hmemIdx]; exact hmem50, by rw [hqIdx]; exact hq50,
    by rw [htIdx, straightCfgRun_time mid s50 rfl]; simp [mid]; have := ph.isLt; omega, hFrAll⟩

end R1GameGadgets

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
