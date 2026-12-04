/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import LawfulBitCodec/bitsToNat helpers
public import Computational.Proofs.WordRAM.Link.NativeRelocCap  -- proof-setup: allow-public-import CfgQueryBudget, ramExec, ProgAt, ShortAns
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec

/-!
# Bank-Relocated Phase Compiler, Stream Bit-Packer, and In-RAM Query Capper (`NativePhaseReloc`)

Untrusted, proofs only (`0` `ReductionDsl` imports). Shared phase-relocation, word-copying,
bit-stream packing, and in-RAM query-capping engine for `TransducerLink1` and `TransducerLink2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.NativePhaseReloc

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram RAMData RAMCfg RAMStep
  RAMMacros RAMSnapshot bitsToNat natToBits natFieldBits ramInstrBits ramProgramBits wordsFor
  packBits packBitsAux wordBits unpackWords writeWords ramStep ramInstrPreCost ramStepWithin
  ramRunWithin ramLoad ramRunPhase supportAnsLe RAMPhaseHalts evalOracleRAM evalRAMPhase)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ShortAns ShortAnsNonempty specAnsLe
  restrictAnsLe eqOnAnsLe AllQueriesFit supportAnsLe_eq_support_restrictAnsLe supportAnsLe_bind
  supportAnsLe_subset_support ramQueryPreOK ramRunHalts RAMPhaseHaltsStep liftPred CfgQueryBudget
  isQueryBoundP_mono_nat isQueryBoundP_ramRunWithin_of_cfgBudget
  isQueryBoundP_ramRunPhase_of_cfgBudget isQueryBoundP_evalRAMPhase_of_cfgBudget
  isQueryBoundP_evalOracleRAM_of_cfgBudget ramStepWithin_mono ramRunWithin_mono
  ramRunWithin_eq_ramExec ramExec ramExec_step
  ramExec_det_next ramExec_det_halt ProgAt natToBits_length_le natFieldBits_le_of_lt_pow
  natFieldBits_mono binTreeAux)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_jump straightData straightData_mem_of_no_store straightData_regs_of_not_mem
  straightTouched straightWrittenRegs)

/-! ## 1. Combined register layout (`linkRegs r_R r_A = 22 + r_R + r_A`) & `ramExec` step rules -/

/-- Total register count of a linked `(R, p_A)` machine (`22` system registers + `r_R` + `r_A`). -/
@[expose, reducible] def linkRegs (r_R r_A : ℕ) : ℕ := 22 + r_R + r_A

/-- System / linker register `k < 22`. -/
@[expose] def sysReg {r_R r_A : ℕ} (k : ℕ) (hk : k < 22 := by decide) : Fin (linkRegs r_R r_A) :=
  ⟨k, by unfold linkRegs; omega⟩

/-- Embed a reduction register `i : Fin r_R` into `Fin (linkRegs r_R r_A)`. -/
@[expose] def fR {r_R r_A : ℕ} (i : Fin r_R) : Fin (linkRegs r_R r_A) :=
  ⟨22 + i.val, by unfold linkRegs; omega⟩

/-- Embed an adversary register `j : Fin r_A` into `Fin (linkRegs r_R r_A)`. -/
@[expose] def fA {r_R r_A : ℕ} (j : Fin r_A) : Fin (linkRegs r_R r_A) :=
  ⟨22 + r_R + j.val, by unfold linkRegs; omega⟩

abbrev regZero   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 0
abbrev regOne    {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 1
abbrev regW      {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 2
abbrev regBank   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 3
abbrev regBankSz {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 4
abbrev regStage  {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 5
abbrev regCap0   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 6
abbrev regCap1   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 7
abbrev regCap2   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 8
abbrev regCap3   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 9
abbrev regAPtr   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 10
abbrev regALen   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 11
abbrev regAOut   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 12
abbrev regRetIdx {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 13
abbrev regOutPtr {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 14
abbrev regOutLen {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 15
abbrev regTmp1   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 16
abbrev regTmp2   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 17
abbrev regTmp3   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 18
abbrev regCur    {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 19
abbrev regSrcB   {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 20
abbrev regPaused {r_R r_A : ℕ} : Fin (linkRegs r_R r_A) := sysReg 21

theorem sysReg_ne_fR {r_R r_A : ℕ} (k : ℕ) (hk : k < 22) (i : Fin r_R) :
    sysReg (r_R := r_R) (r_A := r_A) k hk ≠ fR i := by
  simp [sysReg, fR, Fin.ext_iff]; omega

theorem sysReg_ne_fA {r_R r_A : ℕ} (k : ℕ) (hk : k < 22) (j : Fin r_A) :
    sysReg (r_R := r_R) (r_A := r_A) k hk ≠ fA j := by
  simp [sysReg, fA, Fin.ext_iff]; omega

theorem fR_ne_fA {r_R r_A : ℕ} (i : Fin r_R) (j : Fin r_A) :
    fR (r_A := r_A) i ≠ fA j := by
  simp [fR, fA, Fin.ext_iff]; omega

theorem fR_injective {r_R r_A : ℕ} : Function.Injective (fR (r_R := r_R) (r_A := r_A)) := by
  intro i₁ i₂ h
  simp [fR, Fin.ext_iff] at h
  exact Fin.ext h

theorem fA_injective {r_R r_A : ℕ} : Function.Injective (fA (r_R := r_R) (r_A := r_A)) := by
  intro j₁ j₂ h
  simp [fA, Fin.ext_iff] at h
  exact Fin.ext h

theorem sysReg_ne {r_R r_A : ℕ} {a b : ℕ} {ha : a < 22} {hb : b < 22} (h : a ≠ b) :
    sysReg (r_R := r_R) (r_A := r_A) a ha ≠ sysReg b hb := by
  simp [sysReg, Fin.ext_iff, h]

section StepRules

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}

theorem exec_const (c : RAMCfg r) {d : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.const d v)) (hF : Fits w v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) (c.data.set d v) (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht
    (by unfold ramStep; rw [hp]; dsimp only; simp only [hF, ↓reduceIte]) ht

theorem exec_copy (c : RAMCfg r) {d s : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.copy d s)) (hs : c.data.regs s = v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) (c.data.set d v) (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht
    (by unfold ramStep; rw [hp]; dsimp only; rw [hs]) ht

theorem exec_bin (c : RAMCfg r) {f : RAMBinOp} {d i j : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.bin f d i j))
    (hv : f.eval (c.data.regs i) (c.data.regs j) = v)
    (hF : Fits w v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) (c.data.set d v) (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht
    (by unfold ramStep; rw [hp]; dsimp only; rw [hv]; simp only [hF, ↓reduceIte]) ht

theorem exec_load (c : RAMCfg r) {d a : Fin r} {addr v : ℕ}
    (hp : p[c.pc]? = some (.load d a))
    (ha : c.data.regs a = addr) (hv : c.data.mem addr = v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) (c.data.set d v) (c.time + 1) c.queries (insert addr c.touched)) :=
  ramExec_det_next hp ht
    (by unfold ramStep; rw [hp]; dsimp only; rw [ha, hv]) ht

theorem exec_store (c : RAMCfg r) {a s : Fin r} {addr v : ℕ}
    (hp : p[c.pc]? = some (.store a s))
    (ha : c.data.regs a = addr) (hs : c.data.regs s = v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) ⟨c.data.regs, Function.update c.data.mem addr v⟩ (c.time + 1)
          c.queries (insert addr c.touched)) :=
  ramExec_det_next hp ht
    (by unfold ramStep; rw [hp]; dsimp only; rw [ha, hs]) ht

theorem exec_jump (c : RAMCfg r) {t : ℕ}
    (hp : p[c.pc]? = some (.jump t)) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime (RAMCfg.mk t c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht
    (by unfold ramStep; rw [hp]) ht

theorem exec_branch_eq_true (c : RAMCfg r) {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq i j) t))
    (heq : c.data.regs i = c.data.regs j) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime (RAMCfg.mk t c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht
    (by unfold ramStep; rw [hp]; dsimp only; simp only [decide_eq_true heq, ↓reduceIte]) ht

theorem exec_branch_eq_false (c : RAMCfg r) {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq i j) t))
    (hne : c.data.regs i ≠ c.data.regs j) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht
    (by
      unfold ramStep; rw [hp]; dsimp only
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]) ht

theorem exec_branch_lt_true (c : RAMCfg r) {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.lt i j) t))
    (hlt : c.data.regs i < c.data.regs j) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime (RAMCfg.mk t c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht
    (by unfold ramStep; rw [hp]; dsimp only; simp only [decide_eq_true hlt, ↓reduceIte]) ht

theorem exec_branch_lt_false (c : RAMCfg r) {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.lt i j) t))
    (hnlt : ¬ (c.data.regs i < c.data.regs j)) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht
    (by
      unfold ramStep; rw [hp]; dsimp only
      simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte]) ht

end StepRules

/-! ## 2. Pure `OracleWordRAM` word-packing, bit-extraction, and `writeWords` algebra -/

theorem packBitsAux_length {w : ℕ} (hw : 0 < w) :
    ∀ (fuel : ℕ) (bs : List Bool),
      wordsFor w bs.length ≤ fuel →
      (packBitsAux w fuel bs).length = wordsFor w bs.length
  | fuel, [], _ => by
      have h0 : wordsFor w 0 = 0 := by
        simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
        exact Nat.div_eq_of_lt (by omega)
      cases fuel <;> simp [packBitsAux, h0]
  | 0, b :: bs, h => by
      exfalso
      have hpos : 1 ≤ wordsFor w (b :: bs).length := by
        simp only [wordsFor, show ¬ w = 0 by omega, ite_false, List.length_cons]
        exact Nat.div_pos (by omega) hw
      omega
  | fuel + 1, b :: bs, h => by
      simp only [packBitsAux, List.length_cons]
      have hdrop : wordsFor w ((b :: bs).drop w).length + 1 = wordsFor w (b :: bs).length := by
        simp only [wordsFor, show ¬ w = 0 by omega, ite_false, List.length_drop, List.length_cons]
        by_cases hle : bs.length + 1 ≤ w
        · have h1 : (bs.length + 1 - w + w - 1) / w = 0 := by
            rw [show bs.length + 1 - w + w - 1 = w - 1 by omega]
            exact Nat.div_eq_of_lt (by omega)
          have h2 : (bs.length + 1 + w - 1) / w = 1 := by
            apply le_antisymm
            · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
            · exact Nat.div_pos (by omega) hw
          omega
        · have heq : bs.length + 1 + w - 1 = (bs.length + 1 - w + w - 1) + w := by omega
          rw [heq, Nat.add_div_right _ hw]
      rw [packBitsAux_length hw fuel ((b :: bs).drop w) (by omega)]
      exact hdrop

theorem packBits_length {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packBits w bs).length = wordsFor w bs.length :=
  packBitsAux_length hw _ bs le_rfl

theorem packBits_nil (w : ℕ) : packBits w [] = [] := by
  unfold packBits
  cases wordsFor w ([] : List Bool).length <;> rfl

theorem packBitsAux_getElem {w : ℕ} :
    ∀ (fuel : ℕ) (bs : List Bool) (j : ℕ) (h : j < (packBitsAux w fuel bs).length),
      (packBitsAux w fuel bs)[j] = bitsToNat ((bs.drop (j * w)).take w)
  | 0, _, _, h => by simp [packBitsAux] at h
  | _ + 1, [], _, h => by simp [packBitsAux] at h
  | fuel + 1, b :: bs, j, h => by
      have hp : packBitsAux w (fuel + 1) (b :: bs) =
          bitsToNat ((b :: bs).take w) :: packBitsAux w fuel ((b :: bs).drop w) := rfl
      cases j with
      | zero => simp [hp]
      | succ j =>
          have h' : j < (packBitsAux w fuel ((b :: bs).drop w)).length := by
            rw [hp] at h; simpa using h
          simp only [hp, List.getElem_cons_succ]
          rw [packBitsAux_getElem fuel _ j h', List.drop_drop, Nat.succ_mul, Nat.add_comm w]

theorem packBits_getElem {w : ℕ} (bs : List Bool) (j : ℕ) (h : j < (packBits w bs).length) :
    (packBits w bs)[j] = bitsToNat ((bs.drop (j * w)).take w) :=
  packBitsAux_getElem _ bs j h

theorem wordsFor_zero (w : ℕ) : wordsFor w 0 = 0 := by
  by_cases hw : w = 0
  · simp [wordsFor, hw]
  · simp only [wordsFor, hw, ite_false]
    exact Nat.div_eq_of_lt (by omega)

theorem wordsFor_mono (w : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : wordsFor w n₁ ≤ wordsFor w n₂ := by
  by_cases hw : w = 0
  · simp [wordsFor, hw]
  · simp only [wordsFor, hw, ite_false]
    exact Nat.div_le_div_right (by omega)

theorem wordsFor_ge {w : ℕ} (hw : 0 < w) (n : ℕ) : n / w ≤ wordsFor w n := by
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
  exact Nat.div_le_div_right (by omega)

theorem wordsFor_le {w : ℕ} (hw : 0 < w) (n : ℕ) : wordsFor w n ≤ n / w + 1 := by
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
  calc (n + w - 1) / w ≤ (n + w) / w := Nat.div_le_div_right (by omega)
    _ = n / w + 1 := Nat.add_div_right n hw

theorem wordsFor_le_self (w n : ℕ) : wordsFor w n ≤ n := by
  by_cases hw : w = 0
  · simp [wordsFor, hw]
  · by_cases hn : n = 0
    · subst hn; simp [wordsFor_zero]
    · simp only [wordsFor, hw, ite_false]
      by_cases hw1 : w = 1
      · subst hw1; simp
      · obtain ⟨w', rfl⟩ : ∃ w', w = w' + 2 := ⟨w - 2, by omega⟩
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        refine Nat.div_le_of_le_mul ?_
        simp only [Nat.add_mul, Nat.mul_add]
        omega

theorem wordsFor_succ {w : ℕ} (hw : 0 < w) (n : ℕ) : wordsFor w (n + 1) = n / w + 1 := by
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false, show n + 1 + w - 1 = n + w by omega]
  exact Nat.add_div_right n hw

theorem wordsFor_gt_div_of_lt {w : ℕ} (hw : 0 < w) {i n : ℕ} (hi : i < n) :
    i / w < wordsFor w n := by
  have h1 : i / w + 1 = wordsFor w (i + 1) := (wordsFor_succ hw i).symm
  have h2 : wordsFor w (i + 1) ≤ wordsFor w n := wordsFor_mono w (by omega)
  omega

theorem wordsFor_of_mod_ne {w : ℕ} (hw : 0 < w) (n : ℕ) (h : n % w ≠ 0) :
    n / w < wordsFor w n := by
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
  have h1 := Nat.div_add_mod n w
  have h2 : n / w * w + w ≤ n + w - 1 := by rw [Nat.mul_comm]; omega
  have := Nat.div_le_div_right (c := w) h2
  rw [Nat.add_div_right _ hw, Nat.mul_div_cancel _ hw] at this
  omega

theorem writeWords_nil (m : ℕ → ℕ) (a : ℕ) : writeWords m a [] = m := by
  funext x
  simp [writeWords]

theorem writeWords_in (m : ℕ → ℕ) (a : ℕ) (ws : List ℕ) (j : ℕ) (hj : j < ws.length) :
    writeWords m a ws (a + j) = ws[j] := by
  simp [writeWords, show a ≤ a + j by omega, show a + j < a + ws.length by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem writeWords_out (m : ℕ → ℕ) (a : ℕ) (ws : List ℕ) (x : ℕ)
    (hx : x < a ∨ a + ws.length ≤ x) :
    writeWords m a ws x = m x := by
  have hnot : ¬ (a ≤ x ∧ x < a + ws.length) := by omega
  simp [writeWords, hnot]

theorem writeWords_cons (m : ℕ → ℕ) (a v : ℕ) (ws : List ℕ) :
    writeWords m a (v :: ws) = writeWords (Function.update m a v) (a + 1) ws := by
  funext x
  rcases eq_or_ne a x with rfl | h0
  · rw [writeWords_out _ (a + 1) ws a (Or.inl (by omega)), Function.update_self]
    simp [writeWords]
  · by_cases hin : a + 1 ≤ x ∧ x < a + 1 + ws.length
    · obtain ⟨j, rfl⟩ : ∃ j, x = a + 1 + j := ⟨x - (a + 1), by omega⟩
      have hj : j < ws.length := by omega
      rw [writeWords_in _ (a + 1) ws j hj]
      have hj1 : 1 + j < (v :: ws).length := by simp; omega
      have heq : a + 1 + j = a + (1 + j) := by omega
      rw [heq, writeWords_in m a (v :: ws) (1 + j) hj1]
      simp [Nat.add_comm 1 j]
    · rw [writeWords_out _ (a + 1) ws x (by omega), Function.update_of_ne h0.symm,
        writeWords_out m a (v :: ws) x (by simp; omega)]

theorem bitsToNat_append_single (xs : List Bool) (b : Bool) :
    bitsToNat (xs ++ [b]) = bitsToNat xs ||| ((if b then 1 else 0) <<< xs.length) := by
  have h : bitsToNat (xs ++ [b]) = (if b then 1 else 0) * 2 ^ xs.length + bitsToNat xs := by
    induction xs with
    | nil => cases b <;> simp [bitsToNat]
    | cons x xs ih =>
        simp only [List.cons_append, bitsToNat, ih, List.length_cons, Nat.pow_succ]
        cases b with
        | false => simp
        | true => simp; omega
  rw [h, ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt (bitsToNat_lt_two_pow xs), Nat.or_comm]

@[expose] def tailBits (w : ℕ) (acc : List Bool) : List Bool :=
  acc.drop (acc.length / w * w)

theorem tailBits_length (w : ℕ) (acc : List Bool) :
    (tailBits w acc).length = acc.length % w := by
  simp only [tailBits, List.length_drop]
  have := Nat.div_add_mod acc.length w
  rw [Nat.mul_comm] at this; omega

theorem tailBits_nil {w : ℕ} {acc : List Bool} (hr : acc.length % w = 0) :
    tailBits w acc = [] := by
  rw [← List.length_eq_zero_iff, tailBits_length w, hr]

theorem tail_word_lt {w : ℕ} (hw : 0 < w) (acc : List Bool) (b : Bool) :
    bitsToNat (tailBits w acc ++ [b]) < 2 ^ w := by
  have := bitsToNat_lt_two_pow (tailBits w acc ++ [b])
  simp only [List.length_append, List.length_singleton, tailBits_length w] at this
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (Nat.mod_lt _ hw))

theorem tail_word_writeWords {w : ℕ} (hw : 0 < w) (m0 : ℕ → ℕ) (a : ℕ) (acc : List Bool)
    (hr : acc.length % w ≠ 0) :
    writeWords m0 a (packBits w acc) (a + acc.length / w) = bitsToNat (tailBits w acc) := by
  have hl := packBits_length hw acc
  have hlt : acc.length / w < (packBits w acc).length := by
    rw [hl]; exact wordsFor_of_mod_ne hw acc.length hr
  rw [writeWords_in m0 a (packBits w acc) (acc.length / w) hlt,
    packBits_getElem acc (acc.length / w) hlt, tailBits, List.take_of_length_le]
  have := tailBits_length w acc
  unfold tailBits at this
  have := Nat.mod_lt acc.length hw
  omega

theorem writeWords_packBits_snoc {w : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (a : ℕ)
    (acc : List Bool) (b : Bool) :
    writeWords m a (packBits w (acc ++ [b])) =
      Function.update (writeWords m a (packBits w acc)) (a + acc.length / w)
        (bitsToNat (tailBits w acc ++ [b])) := by
  have hl1 := packBits_length hw acc
  have hl2 := packBits_length hw (acc ++ [b])
  rw [List.length_append, List.length_singleton, wordsFor_succ hw] at hl2
  have hge := wordsFor_ge hw acc.length
  have hle := wordsFor_le hw acc.length
  have hqw : acc.length / w * w ≤ acc.length := Nat.div_mul_le_self _ _
  have htl := tailBits_length w acc
  have hmod := Nat.mod_lt acc.length hw
  funext x
  by_cases hx : x = a + acc.length / w
  · subst hx
    rw [Function.update_self]
    have e1 : a ≤ a + acc.length / w := Nat.le_add_right _ _
    have e2 : a + acc.length / w < a + (acc.length / w + 1) :=
      Nat.add_lt_add_left (Nat.lt_succ_self _) a
    simp only [writeWords, e1, e2, hl2, and_self, ite_true,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, packBits_getElem,
      List.drop_append_of_le_length hqw, List.take_of_length_le]
    · rfl
    · simp only [List.length_append, List.length_drop, List.length_singleton]
      unfold tailBits at htl; simp only [List.length_drop] at htl; omega
  · rw [Function.update_of_ne hx]
    by_cases hin : a ≤ x ∧ x < a + acc.length / w
    · obtain ⟨j, rfl⟩ : ∃ j, x = a + j := ⟨x - a, by omega⟩
      have hj : j < acc.length / w := by omega
      have hjw : j * w + w ≤ acc.length := by
        have := Nat.mul_le_mul_right w (show j + 1 ≤ acc.length / w by omega)
        rw [Nat.succ_mul] at this; omega
      simp only [writeWords, show a ≤ a + j by omega, hl2, hl1,
        show a + j < a + (acc.length / w + 1) by omega,
        show a + j < a + wordsFor w acc.length by omega, and_self, ite_true,
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.getD_some, Option.getD_some, packBits_getElem, packBits_getElem,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
      simp only [List.length_drop]; omega
    · have h1 : ¬ (a ≤ x ∧ x < a + (packBits w (acc ++ [b])).length) := by
        rw [hl2]; omega
      have h2 : ¬ (a ≤ x ∧ x < a + (packBits w acc).length) := by
        rw [hl1]; omega
      simp only [writeWords, h1, h2, ite_false]

private theorem wordBits_length (w v : ℕ) : (wordBits w v).length = w := by
  simp [wordBits]

private theorem wordBits_getElem (w v i : ℕ) (hi : i < w) :
    (wordBits w v)[i]'(by rw [wordBits_length]; exact hi) = v.testBit i := by
  simp [wordBits]

private theorem flatMap_range_wordBits_length (w K : ℕ) (f : ℕ → ℕ) :
    ((List.range K).flatMap fun i => wordBits w (f i)).length = K * w := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        wordBits_length, Nat.succ_mul]

private theorem flatMap_range_wordBits_getElem {w K : ℕ} (hw : 0 < w) (f : ℕ → ℕ)
    (idx : ℕ) (hidx : idx < K * w) :
    ((List.range K).flatMap fun i => wordBits w (f i))[idx]'(by
      rw [flatMap_range_wordBits_length]; exact hidx) =
      (f (idx / w)).testBit (idx % w) := by
  induction K with
  | zero => simp at hidx
  | succ K ih =>
      have hsplit : (List.range (K + 1)).flatMap (fun i => wordBits w (f i)) =
          (List.range K).flatMap (fun i => wordBits w (f i)) ++ wordBits w (f K) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hget : ((List.range (K + 1)).flatMap (fun i => wordBits w (f i)))[idx]'(by
          rw [flatMap_range_wordBits_length]; exact hidx) =
          ((List.range K).flatMap (fun i => wordBits w (f i)) ++ wordBits w (f K))[idx]'(by
            rw [List.length_append, flatMap_range_wordBits_length, wordBits_length, ← Nat.succ_mul]
            exact hidx) := by
        congr 1
      rw [hget]
      by_cases hlt : idx < K * w
      · rw [List.getElem_append_left (by rw [flatMap_range_wordBits_length]; exact hlt)]
        exact ih hlt
      · have hlenL : ((List.range K).flatMap fun i => wordBits w (f i)).length = K * w :=
          flatMap_range_wordBits_length w K f
        rw [List.getElem_append_right (by rw [hlenL]; omega)]
        have hrem : idx - K * w < w := by rw [Nat.succ_mul] at hidx; omega
        have hwb : (wordBits w (f K))[idx - ((List.range K).flatMap fun i => wordBits w (f i)).length]'(by
            rw [hlenL, wordBits_length]; exact hrem) =
            (f K).testBit (idx - K * w) := by
          simp only [hlenL]
          exact wordBits_getElem w (f K) (idx - K * w) hrem
        rw [hwb]
        have hidx_eq : idx = (idx - K * w) + K * w := by omega
        have hdiv : idx / w = K := by
          rw [hidx_eq, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hrem, Nat.zero_add]
        have hmod : idx % w = idx - K * w := by
          conv_lhs => rw [hidx_eq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
        rw [hdiv, hmod]

theorem unpackWords_length {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (a n : ℕ) :
    (unpackWords w mem a n).length = n := by
  unfold unpackWords
  rw [List.length_take, Nat.min_eq_left]
  rw [flatMap_range_wordBits_length]
  by_cases hn : n = 0
  · subst hn; omega
  · simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
    have := Nat.div_add_mod (n + w - 1) w
    have hmod := Nat.mod_lt (n + w - 1) hw
    rw [Nat.mul_comm] at this
    omega

theorem unpackWords_zero (w : ℕ) (mem : ℕ → ℕ) (a : ℕ) :
    unpackWords w mem a 0 = [] := by
  simp [unpackWords]

theorem unpackWords_getElem {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (a n i : ℕ) (hi : i < n) :
    (unpackWords w mem a n)[i]'(by rw [unpackWords_length hw]; exact hi) =
      (mem (a + i / w)).testBit (i % w) := by
  have hnw : n ≤ wordsFor w n * w := by
    by_cases hn : n = 0
    · subst hn; omega
    · simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
      have hdm := Nat.div_add_mod (n + w - 1) w
      have hmd := Nat.mod_lt (n + w - 1) hw
      rw [Nat.mul_comm w] at hdm
      omega
  have hget : (unpackWords w mem a n)[i]'(by rw [unpackWords_length hw]; exact hi) =
      (((List.range (wordsFor w n)).flatMap fun j => wordBits w (mem (a + j))).take n)[i]'(by
        rw [List.length_take, flatMap_range_wordBits_length]; omega) := rfl
  rw [hget, List.getElem_take]
  exact flatMap_range_wordBits_getElem hw (fun j => mem (a + j)) i (lt_of_lt_of_le hi hnw)

theorem unpackWords_congr (w : ℕ) {mem₁ mem₂ : ℕ → ℕ} (a n : ℕ)
    (h : ∀ j < wordsFor w n, mem₁ (a + j) = mem₂ (a + j)) :
    unpackWords w mem₁ a n = unpackWords w mem₂ a n := by
  unfold unpackWords
  congr 1
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  rw [h j hj]

theorem and_two_pow_div (x k : ℕ) : (x &&& 2 ^ k) / 2 ^ k = if x.testBit k then 1 else 0 := by
  have h : x &&& 2 ^ k = if x.testBit k then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hik : k = i
    · subst hik; cases x.testBit k <;> simp
    · split <;> simp [hik]
  rw [h]
  split
  · exact Nat.div_self (Nat.two_pow_pos k)
  · simp

theorem and_one_eq_zero_iff (x : ℕ) : (x &&& 1 = 0) ↔ x.testBit 0 = false := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem and_two_eq_zero_iff (x : ℕ) : (x &&& 2 = 0) ↔ x.testBit 1 = false := by
  constructor
  · intro h
    have hi := congrArg (fun n => n.testBit 1) h
    have h21 : (2 : ℕ).testBit 1 = true := by decide
    simp only [Nat.testBit_and, h21, Bool.and_true, Nat.zero_testBit] at hi
    exact hi
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi1 : i = 1
    · subst hi1; simp [h]
    · have h2 : (2 : ℕ).testBit i = false := by
        change (2 ^ 1 : ℕ).testBit i = false
        rw [Nat.testBit_two_pow]
        simp [Ne.symm hi1]
      simp [h2]

/-! ## 3. Gadget A: Cap-clamping (`clampCapCode`) and word-block copy (`copyWordsCode`) -/

/-- Clamp register `rCap` to `min (regs rCap) capVal` in 3 instructions (`≤ 3` steps). -/
@[expose] def clampCapCode {r : ℕ} (rCap rTmp : Fin r) (capVal basePC : ℕ) : RAMProgram r :=
  [.const rTmp capVal, .branch (.lt rCap rTmp) (basePC + 3), .copy rCap rTmp]

@[simp] theorem clampCapCode_length {r : ℕ} (rCap rTmp : Fin r) (capVal basePC : ℕ) :
    (clampCapCode rCap rTmp capVal basePC).length = 3 := rfl

theorem clampCapCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}
    (rCap rTmp : Fin r) (capVal basePC : ℕ)
    (hNe : rCap ≠ rTmp) (hFits : Fits w capVal)
    (hProg : ProgAt p basePC (clampCapCode rCap rTmp capVal basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC) (htime : c.time + 3 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 3 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 3 ∧
      c'.data.regs rCap = min (c.data.regs rCap) capVal ∧
      ∀ rg : Fin r, rg ≠ rCap → rg ≠ rTmp → c'.data.regs rg = c.data.regs rg := by
  have hp0 : p[basePC]? = some (.const rTmp capVal) := hProg 0 (by simp)
  have hp1 : p[basePC + 1]? = some (.branch (.lt rCap rTmp) (basePC + 3)) := hProg 1 (by simp)
  have hp2 : p[basePC + 2]? = some (.copy rCap rTmp) := hProg 2 (by simp)
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set rTmp capVal) (c.time + 1) c.queries c.touched
  have h1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hp0) hFits (by omega)
  have hCap₁ : c₁.data.regs rCap = c.data.regs rCap := by
    simp [c₁, RAMData.set, Function.update_of_ne hNe]
  have hTmp₁ : c₁.data.regs rTmp = capVal := by simp [c₁, RAMData.set]
  by_cases hlt : c.data.regs rCap < capVal
  · let c₂ := RAMCfg.mk (basePC + 3) c₁.data (c₁.time + 1) c₁.queries c₁.touched
    have h2 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
      exec_branch_lt_true c₁ hp1 (by rw [hCap₁, hTmp₁]; exact hlt) (by dsimp [c₁]; omega)
    refine ⟨c₂, h1.trans h2, rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; omega, ?_, ?_⟩
    · change c₁.data.regs rCap = min (c.data.regs rCap) capVal
      rw [hCap₁, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · intro rg _ hrgTmp
      simp [c₂, c₁, RAMData.set, Function.update_of_ne hrgTmp]
  · let c₂ := RAMCfg.mk (basePC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
    let c₃ := RAMCfg.mk (basePC + 3) (c₂.data.set rCap capVal) (c₂.time + 1) c₂.queries c₂.touched
    have h2 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
      exec_branch_lt_false c₁ hp1 (by rw [hCap₁, hTmp₁]; exact hlt) (by dsimp [c₁]; omega)
    have h3 : ramExec (spec := spec) w p maxTime c₂ = ramExec (spec := spec) w p maxTime c₃ :=
      exec_copy c₂ hp2 hTmp₁ (by dsimp [c₂, c₁]; omega)
    refine ⟨c₃, h1.trans (h2.trans h3), rfl, rfl, rfl, rfl, by dsimp [c₃, c₂, c₁]; omega, ?_, ?_⟩
    · simp only [c₃, RAMData.set, Function.update_self]
      exact (Nat.min_eq_right (Nat.le_of_not_lt hlt)).symm
    · intro rg hrgCap hrgTmp
      simp [c₃, c₂, c₁, RAMData.set, Function.update_of_ne hrgCap, Function.update_of_ne hrgTmp]

/-- Pointwise memory result of copying `cnt` words from `src` to `dst`. -/
@[expose] def copyWordsMem (m : ℕ → ℕ) (src dst cnt : ℕ) : ℕ → ℕ :=
  fun x => if dst ≤ x ∧ x < dst + cnt then m (src + (x - dst)) else m x

@[simp] theorem copyWordsMem_zero (m : ℕ → ℕ) (src dst : ℕ) :
    copyWordsMem m src dst 0 = m := by
  funext x; simp [copyWordsMem]

theorem copyWordsMem_succ (m : ℕ → ℕ) (src dst k : ℕ) :
    Function.update (copyWordsMem m src dst k) (dst + k) (m (src + k)) =
      copyWordsMem m src dst (k + 1) := by
  funext x
  by_cases hx : x = dst + k
  · subst hx
    rw [Function.update_self]
    simp [copyWordsMem]
  · rw [Function.update_of_ne hx]
    unfold copyWordsMem
    by_cases h1 : dst ≤ x ∧ x < dst + k
    · have h2 : dst ≤ x ∧ x < dst + (k + 1) := ⟨h1.1, by omega⟩
      simp [h1, h2]
    · have h2 : ¬ (dst ≤ x ∧ x < dst + (k + 1)) := by omega
      simp [h1, h2]

/-- Copy `regs rCnt` words from `mem[regs rSrc ..)` to `mem[regs rDst ..)` in 8 instructions
(`≤ 7 * cnt + 2` steps). -/
@[expose] def copyWordsCode {r : ℕ} (rSrc rDst rCnt rOne rIdx rAddr rVal : Fin r) (basePC : ℕ) :
    RAMProgram r :=
  [ .const rIdx 0,
    .branch (.eq rIdx rCnt) (basePC + 8),
    .bin .add rAddr rSrc rIdx,
    .load rVal rAddr,
    .bin .add rAddr rDst rIdx,
    .store rAddr rVal,
    .bin .add rIdx rIdx rOne,
    .jump (basePC + 1) ]

@[simp] theorem copyWordsCode_length {r : ℕ} (rSrc rDst rCnt rOne rIdx rAddr rVal : Fin r)
    (basePC : ℕ) :
    (copyWordsCode rSrc rDst rCnt rOne rIdx rAddr rVal basePC).length = 8 := rfl

/-- Distinctness bundle for `copyWordsCode` scratch registers `(rIdx, rAddr, rVal)`. -/
structure CopyWordsRegs {r : ℕ} (rSrc rDst rCnt rOne rIdx rAddr rVal : Fin r) : Prop where
  idx_src : rIdx ≠ rSrc
  idx_dst : rIdx ≠ rDst
  idx_cnt : rIdx ≠ rCnt
  idx_one : rIdx ≠ rOne
  idx_addr : rIdx ≠ rAddr
  idx_val : rIdx ≠ rVal
  addr_src : rAddr ≠ rSrc
  addr_dst : rAddr ≠ rDst
  addr_cnt : rAddr ≠ rCnt
  addr_one : rAddr ≠ rOne
  addr_val : rAddr ≠ rVal
  val_src : rVal ≠ rSrc
  val_dst : rVal ≠ rDst
  val_cnt : rVal ≠ rCnt
  val_one : rVal ≠ rOne

private theorem copyWordsCode_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}
    {rSrc rDst rCnt rOne rIdx rAddr rVal : Fin r} {basePC : ℕ}
    (hR : CopyWordsRegs rSrc rDst rCnt rOne rIdx rAddr rVal)
    (hProg : ProgAt p basePC (copyWordsCode rSrc rDst rCnt rOne rIdx rAddr rVal basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hOne : r0 rOne = 1)
    (hDisj : r0 rSrc + r0 rCnt ≤ r0 rDst ∨ r0 rDst + r0 rCnt ≤ r0 rSrc)
    (hFitS : Fits w (r0 rSrc + r0 rCnt))
    (hFitD : Fits w (r0 rDst + r0 rCnt)) :
    ∀ (rem k : ℕ) (c : RAMCfg r),
      k + rem = r0 rCnt →
      c.pc = basePC + 1 →
      c.data.regs rIdx = k →
      c.data.mem = copyWordsMem m0 (r0 rSrc) (r0 rDst) k →
      (∀ rg : Fin r, rg ≠ rIdx → rg ≠ rAddr → rg ≠ rVal → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico (r0 rSrc) (r0 rSrc + r0 rCnt) ∪
        Finset.Ico (r0 rDst) (r0 rDst + r0 rCnt) →
      c.time + (7 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 8 ∧
        c'.data.mem = copyWordsMem m0 (r0 rSrc) (r0 rDst) (r0 rCnt) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico (r0 rSrc) (r0 rSrc + r0 rCnt) ∪
          Finset.Ico (r0 rDst) (r0 rDst + r0 rCnt) ∧
        c'.time ≤ c.time + (7 * rem + 1) ∧
        ∀ rg : Fin r, rg ≠ rIdx → rg ≠ rAddr → rg ≠ rVal → c'.data.regs rg = r0 rg
  | 0, k, c, hkrem, hpc, hIdx, hMem, hFrame, hTc, hTime => by
      have hk : k = r0 rCnt := by omega
      subst hk
      have hp1 : p[basePC + 1]? = some (.branch (.eq rIdx rCnt) (basePC + 8)) := hProg 1 (by simp)
      have hCnt : c.data.regs rCnt = r0 rCnt :=
        hFrame rCnt hR.idx_cnt.symm hR.addr_cnt.symm hR.val_cnt.symm
      let c₁ := RAMCfg.mk (basePC + 8) c.data (c.time + 1) c.queries c.touched
      have hStep : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
        exec_branch_eq_true c (by rw [hpc]; exact hp1) (by rw [hIdx, hCnt]) (by omega)
      exact ⟨c₁, hStep, rfl, hMem, rfl, hTc, by dsimp [c₁]; omega, hFrame⟩
  | rem + 1, k, c, hkrem, hpc, hIdx, hMem, hFrame, hTc, hTime => by
      have hk_lt : k < r0 rCnt := by omega
      have hSrc : c.data.regs rSrc = r0 rSrc := hFrame rSrc hR.idx_src.symm hR.addr_src.symm hR.val_src.symm
      have hDst : c.data.regs rDst = r0 rDst := hFrame rDst hR.idx_dst.symm hR.addr_dst.symm hR.val_dst.symm
      have hCnt : c.data.regs rCnt = r0 rCnt := hFrame rCnt hR.idx_cnt.symm hR.addr_cnt.symm hR.val_cnt.symm
      have hOneC : c.data.regs rOne = 1 := (hFrame rOne hR.idx_one.symm hR.addr_one.symm hR.val_one.symm).trans hOne
      have hFitSK : Fits w (r0 rSrc + k) := by unfold Fits at hFitS ⊢; omega
      have hFitDK : Fits w (r0 rDst + k) := by unfold Fits at hFitD ⊢; omega
      have hFitK1 : Fits w (k + 1) := by unfold Fits at hFitS ⊢; omega
      have hReadSrc : c.data.mem (r0 rSrc + k) = m0 (r0 rSrc + k) := by
        rw [hMem]; unfold copyWordsMem
        exact ite_eq_right_iff.2 fun h => by omega
      let segA : RAMProgram r :=
        [ .branch (.eq rIdx rCnt) (basePC + 8), .bin .add rAddr rSrc rIdx, .load rVal rAddr ]
      let segB : RAMProgram r :=
        [ .bin .add rAddr rDst rIdx, .store rAddr rVal, .bin .add rIdx rIdx rOne ]
      have hPA : ProgAt p (basePC + 1) segA := fun i hi => by
        rcases i with _ | _ | _ | _
        · simpa [segA, copyWordsCode] using hProg 1 (by simp)
        · simpa [segA, copyWordsCode, Nat.add_assoc] using hProg 2 (by simp)
        · simpa [segA, copyWordsCode, Nat.add_assoc] using hProg 3 (by simp)
        · simp [segA] at hi; omega
      have hPB : ProgAt p (basePC + 4) (segB ++ [.jump (basePC + 1)]) := fun i hi => by
        rcases i with _ | _ | _ | _ | _
        · simpa [segB, copyWordsCode, Nat.add_assoc] using hProg 4 (by simp)
        · simpa [segB, copyWordsCode, Nat.add_assoc] using hProg 5 (by simp)
        · simpa [segB, copyWordsCode, Nat.add_assoc] using hProg 6 (by simp)
        · simpa [segB, copyWordsCode, Nat.add_assoc] using hProg 7 (by simp)
        · simp [segB] at hi; omega
      let c₃ : RAMCfg r := ⟨basePC + 4, straightData segA c.data, c.time + 3, c.queries,
        straightTouched segA c.data c.touched⟩
      have hsA : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₃ :=
        ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := segA) hPA hpc
          ⟨by change _ ≠ _; rw [hIdx, hCnt]; omega,
           by dsimp only [RAMBinOp.eval]; rw [hSrc, hIdx]; exact hFitSK, trivial⟩
          (by dsimp only [segA, List.length]; omega)
      have hc3_mem : c₃.data.mem = c.data.mem := straightData_mem_of_no_store segA c.data rfl
      have hc3_val : c₃.data.regs rVal = m0 (r0 rSrc + k) := by
        simp [c₃, segA, straightData, RAMData.set, RAMBinOp.eval, hSrc, hIdx, hReadSrc]
      have hc3_fr : ∀ rg, rg ≠ rAddr → rg ≠ rVal → c₃.data.regs rg = c.data.regs rg := fun rg ha hv =>
        straightData_regs_of_not_mem segA c.data rg (by simp [segA, straightWrittenRegs, ha, hv])
      let c₇ : RAMCfg r := ⟨basePC + 1, straightData segB c₃.data, c₃.time + 4, c₃.queries,
        straightTouched segB c₃.data c₃.touched⟩
      have hsB : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₇ :=
        ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := segB) hPB rfl
          ⟨by dsimp only [RAMBinOp.eval]; rw [hc3_fr _ hR.addr_dst.symm hR.val_dst.symm, hc3_fr _ hR.idx_addr hR.idx_val, hDst, hIdx]; exact hFitDK,
           by dsimp only [straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_of_ne hR.idx_addr, Function.update_of_ne hR.addr_one.symm, hc3_fr _ hR.idx_addr hR.idx_val, hc3_fr _ hR.addr_one.symm hR.val_one.symm, hIdx, hOneC]; exact hFitK1,
           trivial⟩
          (by dsimp only [c₃, segB, List.length]; omega)
      have hMem₇ : c₇.data.mem = copyWordsMem m0 (r0 rSrc) (r0 rDst) (k + 1) := by
        change Function.update c₃.data.mem _ _ = _
        rw [hc3_mem, show c₃.data.regs rDst = r0 rDst from (hc3_fr _ hR.addr_dst.symm hR.val_dst.symm).trans hDst,
          show c₃.data.regs rIdx = k from (hc3_fr _ hR.idx_addr hR.idx_val).trans hIdx]
        simp only [RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne hR.addr_val.symm, hc3_val, hMem, copyWordsMem_succ]
      have hIdx₇ : c₇.data.regs rIdx = k + 1 := by
        simp [c₇, segB, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hR.idx_addr,
          Function.update_of_ne hR.addr_one.symm, hc3_fr _ hR.idx_addr hR.idx_val,
          hc3_fr _ hR.addr_one.symm hR.val_one.symm, hIdx, hOneC]
      have hFrame₇ : ∀ rg : Fin r, rg ≠ rIdx → rg ≠ rAddr → rg ≠ rVal → c₇.data.regs rg = r0 rg := fun rg h1 h2 h3 =>
        (straightData_regs_of_not_mem segB c₃.data rg (by simp [segB, straightWrittenRegs, h1, h2])).trans
          ((hc3_fr rg h2 h3).trans (hFrame rg h1 h2 h3))
      have hTc₇ : c₇.touched ⊆ t0 ∪ Finset.Ico (r0 rSrc) (r0 rSrc + r0 rCnt) ∪
          Finset.Ico (r0 rDst) (r0 rDst + r0 rCnt) := by
        intro x hx
        dsimp only [c₇, c₃, segA, segB, straightTouched, straightData, RAMData.set, RAMBinOp.eval] at hx
        simp only [Function.update_self, Function.update_of_ne hR.val_dst.symm, Function.update_of_ne hR.addr_dst.symm,
          Function.update_of_ne hR.idx_val, Function.update_of_ne hR.idx_addr, hSrc, hDst, hIdx, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
        · exact hTc hx
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        copyWordsCode_loop (spec := spec) (w := w) (maxTime := maxTime)
          hR hProg m0 r0 t0 hOne hDisj hFitS hFitD rem (k + 1) c₇ (by omega) rfl
          hIdx₇ hMem₇ hFrame₇ hTc₇ (by dsimp [c₇, c₃]; omega)
      exact ⟨c', hsA.trans (hsB.trans hc'), hpc', hmem', hq', htc', by dsimp [c₇, c₃] at ht'; omega, hrg'⟩

theorem copyWordsCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}
    {rSrc rDst rCnt rOne rIdx rAddr rVal : Fin r} {basePC : ℕ}
    (hR : CopyWordsRegs rSrc rDst rCnt rOne rIdx rAddr rVal)
    (hProg : ProgAt p basePC (copyWordsCode rSrc rDst rCnt rOne rIdx rAddr rVal basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hOne : c.data.regs rOne = 1)
    (hDisj : c.data.regs rSrc + c.data.regs rCnt ≤ c.data.regs rDst ∨
      c.data.regs rDst + c.data.regs rCnt ≤ c.data.regs rSrc)
    (hFitS : Fits w (c.data.regs rSrc + c.data.regs rCnt))
    (hFitD : Fits w (c.data.regs rDst + c.data.regs rCnt))
    (hTime : c.time + (7 * c.data.regs rCnt + 2) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 8 ∧
      c'.data.mem = copyWordsMem c.data.mem (c.data.regs rSrc) (c.data.regs rDst)
        (c.data.regs rCnt) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs rSrc) (c.data.regs rSrc + c.data.regs rCnt) ∪
        Finset.Ico (c.data.regs rDst) (c.data.regs rDst + c.data.regs rCnt) ∧
      c'.time ≤ c.time + (7 * c.data.regs rCnt + 2) ∧
      ∀ rg : Fin r, rg ≠ rIdx → rg ≠ rAddr → rg ≠ rVal → c'.data.regs rg = c.data.regs rg := by
  have hp0 : p[basePC]? = some (.const rIdx 0) := hProg 0 (by simp)
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set rIdx 0) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hp0) (Nat.two_pow_pos w) (by omega)
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
    copyWordsCode_loop (spec := spec) (w := w) (maxTime := maxTime)
      hR hProg c.data.mem c.data.regs c.touched hOne hDisj hFitS hFitD
      (c.data.regs rCnt) 0 c₁ (Nat.zero_add _) rfl (by simp [c₁, RAMData.set])
      (by simp [c₁, RAMData.set])
      (fun rg h1 _ _ => by simp [c₁, RAMData.set, Function.update_of_ne h1])
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (by dsimp [c₁]; omega)
  refine ⟨c', hs0.trans hc', hpc', hmem', hq', htc', ?_, hrg'⟩
  dsimp [c₁] at ht'
  omega

/-! ## 4. Gadget B: Disjoint-bank bit-stream packer (`streamAppendCode`) -/

/-- Append `regs rSrcLen` bits unpacked from `(regs rSrcBase, 0)` onto the packed stream at
`(regs rDstBase, regs rDstLen)` in 22 instructions (`≤ 21 * srcLen + 2` steps, 0 `.query`s). -/
@[expose] def streamAppendCode {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (basePC : ℕ) : RAMProgram r :=
  let o := basePC + 2
  [ .const rIdx 0,
    .branch (.eq rIdx rSrcLen) (basePC + 22),
    -- o + 0 .. 7: read bit `rIdx` of `rSrcBase` into `rTmp1`, increment `rIdx`
    .bin .mod rTmp1 rIdx rW,
    .bin .shiftLeft rTmp1 rOne rTmp1,
    .bin .div rTmp2 rIdx rW,
    .bin .add rTmp2 rSrcBase rTmp2,
    .load rTmp2 rTmp2,
    .bin .and rTmp2 rTmp2 rTmp1,
    .bin .div rTmp1 rTmp2 rTmp1,
    .bin .add rIdx rIdx rOne,
    -- o + 8 .. 18: append bit `rTmp1` to `(rDstBase, rDstLen)`, increment `rDstLen`
    .bin .div rTmp3 rDstLen rW,
    .bin .add rTmp3 rDstBase rTmp3,
    .bin .mod rTmp2 rDstLen rW,
    .branch (.eq rTmp2 rZero) (o + 13),
    .jump (o + 14),
    .store rTmp3 rZero,
    .bin .shiftLeft rTmp1 rTmp1 rTmp2,
    .load rTmp2 rTmp3,
    .bin .or rTmp2 rTmp2 rTmp1,
    .store rTmp3 rTmp2,
    .bin .add rDstLen rDstLen rOne,
    .jump (basePC + 1) ]

@[simp] theorem streamAppendCode_length {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (basePC : ℕ) :
    (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW
      rIdx rTmp1 rTmp2 rTmp3 basePC).length = 22 := rfl

/-- Distinctness bundle for `streamAppendCode` registers. -/
structure StreamAppendRegs {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r) : Prop where
  mut_distinct : [rDstLen, rIdx, rTmp1, rTmp2, rTmp3].Nodup
  ro_disjoint : ∀ x ∈ [rSrcBase, rSrcLen, rDstBase, rZero, rOne, rW],
    x ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3]

private theorem StreamAppendRegs.ne_of_ro {r : ℕ}
    {rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r}
    (h : StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3)
    (x y : Fin r) (hx : x ∈ [rSrcBase, rSrcLen, rDstBase, rZero, rOne, rW])
    (hy : y ∈ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3]) : x ≠ y := by
  intro heq; subst heq; exact h.ro_disjoint x hx hy

private theorem streamAppendCode_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r}
    {basePC : ℕ}
    (hw : 0 < w)
    (hR : StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3)
    (hProg : ProgAt p basePC (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen
      rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ) (acc : List Bool)
    (hZero : r0 rZero = 0) (hOne : r0 rOne = 1) (hW : r0 rW = w)
    (hDisj : r0 rSrcBase + wordsFor w (r0 rSrcLen) ≤ r0 rDstBase ∨
      r0 rDstBase + wordsFor w (acc.length + r0 rSrcLen) ≤ r0 rSrcBase)
    (hFitSLen : Fits w (r0 rSrcLen))
    (hFitSAddr : Fits w (r0 rSrcBase + wordsFor w (r0 rSrcLen)))
    (hFitDLen : Fits w (acc.length + r0 rSrcLen))
    (hFitDAddr : Fits w (r0 rDstBase + wordsFor w (acc.length + r0 rSrcLen))) :
    let bs := unpackWords w m0 (r0 rSrcBase) (r0 rSrcLen)
    ∀ (rem idx : ℕ) (c : RAMCfg r),
      idx + rem = r0 rSrcLen →
      c.pc = basePC + 1 →
      c.data.regs rIdx = idx →
      c.data.regs rDstLen = acc.length + idx →
      c.data.mem = writeWords m0 (r0 rDstBase) (packBits w (acc ++ bs.take idx)) →
      (∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) ∪
        Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (acc.length + r0 rSrcLen)) →
      c.time + (21 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 22 ∧
        c'.data.regs rDstLen = acc.length + r0 rSrcLen ∧
        c'.data.mem = writeWords m0 (r0 rDstBase) (packBits w (acc ++ bs)) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) ∪
          Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (acc.length + r0 rSrcLen)) ∧
        c'.time ≤ c.time + (21 * rem + 1) ∧
        ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c'.data.regs rg = r0 rg := by
  intro bs
  have hbs_len : bs.length = r0 rSrcLen := unpackWords_length hw m0 (r0 rSrcBase) (r0 rSrcLen)
  have hnd := hR.mut_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hDL_I, hDL_1, hDL_2, hDL_3⟩, ⟨hI_1, hI_2, hI_3⟩, ⟨h1_2, h1_3⟩, h2_3, -⟩ := hnd
  intro rem
  induction rem with
  | zero =>
      intro idx c hsum hpc hIdx hDL hMem hFrame hTc hTime
      have hidx : idx = r0 rSrcLen := by omega
      subst hidx
      have hp1 : p[basePC + 1]? = some (.branch (.eq rIdx rSrcLen) (basePC + 22)) :=
        hProg 1 (by simp)
      have hSL : c.data.regs rSrcLen = r0 rSrcLen :=
        hFrame rSrcLen (hR.ro_disjoint rSrcLen (by simp))
      let c₁ := RAMCfg.mk (basePC + 22) c.data (c.time + 1) c.queries c.touched
      have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
        exec_branch_eq_true c (by rw [hpc]; exact hp1) (by rw [hIdx, hSL]) (by omega)
      have htake : bs.take (r0 rSrcLen) = bs := List.take_of_length_le hbs_len.le
      rw [htake] at hMem
      exact ⟨c₁, hs1, rfl, hDL, hMem, rfl, hTc, by dsimp [c₁]; omega, hFrame⟩
  | succ rem ih =>
      intro idx c hsum hpc hIdx hDL hMem hFrame hTc hTime
      have hidx_lt : idx < r0 rSrcLen := by omega
      let o := basePC + 2
      have hRO_SB : c.data.regs rSrcBase = r0 rSrcBase := hFrame rSrcBase (hR.ro_disjoint rSrcBase (by simp))
      have hRO_SL : c.data.regs rSrcLen = r0 rSrcLen := hFrame rSrcLen (hR.ro_disjoint rSrcLen (by simp))
      have hRO_DB : c.data.regs rDstBase = r0 rDstBase := hFrame rDstBase (hR.ro_disjoint rDstBase (by simp))
      have hRO_Z : c.data.regs rZero = 0 := (hFrame rZero (hR.ro_disjoint rZero (by simp))).trans hZero
      have hRO_1 : c.data.regs rOne = 1 := (hFrame rOne (hR.ro_disjoint rOne (by simp))).trans hOne
      have hRO_W : c.data.regs rW = w := (hFrame rW (hR.ro_disjoint rW (by simp))).trans hW
      have hlt_pow : w < 2 ^ w := Nat.lt_two_pow_self
      have hIdxMod_lt : idx % w < w := Nat.mod_lt idx hw
      have hFitMod : Fits w (idx % w) := lt_of_lt_of_le hIdxMod_lt hlt_pow.le
      have hPowMod_lt : 2 ^ (idx % w) < 2 ^ w := Nat.pow_lt_pow_right (by omega) hIdxMod_lt
      have hFitPow : Fits w (1 <<< (idx % w)) := by unfold Fits; simpa [Nat.one_shiftLeft] using hPowMod_lt
      have hIdxDiv_lt : idx / w < wordsFor w (r0 rSrcLen) := wordsFor_gt_div_of_lt hw hidx_lt
      have hFitIdxDiv : Fits w (idx / w) := by unfold Fits at hFitSLen ⊢; have := Nat.div_le_self idx w; omega
      have hFitSrcW : Fits w (r0 rSrcBase + idx / w) := by unfold Fits at hFitSAddr ⊢; omega
      let srcWord := m0 (r0 rSrcBase + idx / w)
      let b : Bool := bs[idx]'(by rw [hbs_len]; exact hidx_lt)
      have hb_eq : srcWord.testBit (idx % w) = b :=
        (unpackWords_getElem hw m0 (r0 rSrcBase) (r0 rSrcLen) idx hidx_lt).symm
      have hReadSrc : c.data.mem (r0 rSrcBase + idx / w) = srcWord := by
        rw [hMem, writeWords_out]; rw [packBits_length hw]
        have hwf_le := wordsFor_mono w (show (acc ++ bs.take idx).length ≤ acc.length + r0 rSrcLen by
          rw [List.length_append, List.length_take, hbs_len]; omega)
        rcases hDisj with hd | hd
        · exact Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hIdxDiv_lt _) hd)
        · exact Or.inr (le_trans (Nat.add_le_add_left hwf_le _) (le_trans hd (Nat.le_add_right _ _)))
      have hAnd_lt : Fits w (srcWord &&& (1 <<< (idx % w))) := by
        unfold Fits; rw [Nat.one_shiftLeft]; exact lt_of_le_of_lt Nat.and_le_right hPowMod_lt
      have hBitVal : (srcWord &&& (1 <<< (idx % w))) / (1 <<< (idx % w)) = if b then 1 else 0 := by
        rw [Nat.one_shiftLeft, and_two_pow_div, hb_eq]
      have hFitBit : Fits w (if b then 1 else 0) := by
        unfold Fits; split <;> [exact Nat.one_lt_two_pow (by omega); exact Nat.two_pow_pos w]
      have hFitIdx1 : Fits w (idx + 1) := by unfold Fits at hFitSLen ⊢; omega
      let curAcc := acc ++ bs.take idx
      have hcur_len : curAcc.length = acc.length + idx := by
        dsimp only [curAcc]; rw [List.length_append, List.length_take_of_le (by rw [hbs_len]; omega)]
      have hCurDiv_lt : curAcc.length / w < wordsFor w (acc.length + r0 rSrcLen) :=
        wordsFor_gt_div_of_lt hw (by omega)
      have hFitCurDiv : Fits w (curAcc.length / w) := by unfold Fits at hFitDLen ⊢; have := Nat.div_le_self curAcc.length w; omega
      have hFitDstW : Fits w (r0 rDstBase + curAcc.length / w) := by unfold Fits at hFitDAddr ⊢; omega
      have hCurMod_lt : curAcc.length % w < w := Nat.mod_lt curAcc.length hw
      have hFitCurMod : Fits w (curAcc.length % w) := lt_of_lt_of_le hCurMod_lt hlt_pow.le
      have hFitShiftB : Fits w ((if b then 1 else 0) <<< (curAcc.length % w)) := by
        unfold Fits; cases b
        · simp [Nat.two_pow_pos w]
        · simpa [Nat.one_shiftLeft] using Nat.pow_lt_pow_right (by omega) hCurMod_lt
      have hFitNewWord : Fits w (bitsToNat (tailBits w curAcc ++ [b])) := tail_word_lt hw curAcc b
      have hFitCur1 : Fits w (curAcc.length + 1) := by unfold Fits at hFitDLen ⊢; omega
      have hROne : ∀ x y : Fin r, x ∈ [rSrcBase, rSrcLen, rDstBase, rZero, rOne, rW] →
          y ∈ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → x ≠ y := hR.ne_of_ro
      let preA : RAMProgram r :=
        [ .branch (.eq rIdx rSrcLen) (basePC + 22), .bin .mod rTmp1 rIdx rW,
          .bin .shiftLeft rTmp1 rOne rTmp1, .bin .div rTmp2 rIdx rW ]
      let preB : RAMProgram r :=
        [ .bin .add rTmp2 rSrcBase rTmp2, .load rTmp2 rTmp2,
          .bin .and rTmp2 rTmp2 rTmp1, .bin .div rTmp1 rTmp2 rTmp1 ]
      let preC : RAMProgram r :=
        [ .bin .add rIdx rIdx rOne, .bin .div rTmp3 rDstLen rW,
          .bin .add rTmp3 rDstBase rTmp3, .bin .mod rTmp2 rDstLen rW ]
      have hPA : ProgAt p (basePC + 1) preA := fun i hi => by
        rcases i with _ | _ | _ | _ | _
        · simpa [preA, streamAppendCode, Nat.add_assoc] using hProg 1 (by simp)
        · simpa [preA, streamAppendCode, Nat.add_assoc] using hProg 2 (by simp)
        · simpa [preA, streamAppendCode, Nat.add_assoc] using hProg 3 (by simp)
        · simpa [preA, streamAppendCode, Nat.add_assoc] using hProg 4 (by simp)
        · simp [preA] at hi; omega
      have hPB : ProgAt p (o + 3) preB := fun i hi => by
        rcases i with _ | _ | _ | _ | _
        · simpa [preB, streamAppendCode, o, Nat.add_assoc] using hProg 5 (by simp)
        · simpa [preB, streamAppendCode, o, Nat.add_assoc] using hProg 6 (by simp)
        · simpa [preB, streamAppendCode, o, Nat.add_assoc] using hProg 7 (by simp)
        · simpa [preB, streamAppendCode, o, Nat.add_assoc] using hProg 8 (by simp)
        · simp [preB] at hi; omega
      have hPC : ProgAt p (o + 7) preC := fun i hi => by
        rcases i with _ | _ | _ | _ | _
        · simpa [preC, streamAppendCode, o, Nat.add_assoc] using hProg 9 (by simp)
        · simpa [preC, streamAppendCode, o, Nat.add_assoc] using hProg 10 (by simp)
        · simpa [preC, streamAppendCode, o, Nat.add_assoc] using hProg 11 (by simp)
        · simpa [preC, streamAppendCode, o, Nat.add_assoc] using hProg 12 (by simp)
        · simp [preC] at hi; omega
      let c3 : RAMCfg r := ⟨o + 3, straightData preA c.data, c.time + 4, c.queries, straightTouched preA c.data c.touched⟩
      have hsA : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c3 :=
        ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := preA) hPA hpc
          ⟨by change _ ≠ _; rw [hIdx, hRO_SL]; omega,
           by dsimp only [RAMBinOp.eval]; rw [hIdx, hRO_W]; exact hFitMod,
           by simp only [RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne (hROne rOne rTmp1 (by simp) (by simp)), hRO_1, hIdx, hRO_W]; exact hFitPow,
           by simp only [RAMData.set, RAMBinOp.eval, Function.update_of_ne hI_1, Function.update_of_ne (hROne rW rTmp1 (by simp) (by simp)), hIdx, hRO_W]; exact hFitIdxDiv,
           trivial⟩ (by dsimp only [preA, List.length]; omega)
      have hc3_mem : c3.data.mem = c.data.mem := straightData_mem_of_no_store preA c.data rfl
      have hc3_tc : c3.touched = c.touched := rfl
      have hc3_t1 : c3.data.regs rTmp1 = 1 <<< (idx % w) := by
        simp [c3, preA, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne h1_2, Function.update_of_ne (hROne rOne rTmp1 (by simp) (by simp)), hRO_1, hIdx, hRO_W]
      have hc3_t2 : c3.data.regs rTmp2 = idx / w := by
        simp [c3, preA, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hI_1, Function.update_of_ne (hROne rW rTmp1 (by simp) (by simp)), hIdx, hRO_W]
      have hc3_fr : ∀ rg, rg ≠ rTmp1 → rg ≠ rTmp2 → c3.data.regs rg = c.data.regs rg := fun rg h1 h2 =>
        straightData_regs_of_not_mem preA c.data rg (by simp [preA, straightWrittenRegs, h1, h2])
      let c7 : RAMCfg r := ⟨o + 7, straightData preB c3.data, c3.time + 4, c3.queries, straightTouched preB c3.data c3.touched⟩
      have hsB : ramExec (spec := spec) w p maxTime c3 = ramExec (spec := spec) w p maxTime c7 :=
        ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := preB) hPB rfl
          ⟨by dsimp only [RAMBinOp.eval]; rw [hc3_fr _ (hROne rSrcBase rTmp1 (by simp) (by simp)) (hROne rSrcBase rTmp2 (by simp) (by simp)), hRO_SB, hc3_t2]; exact hFitSrcW,
           by simp only [RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne h1_2, hc3_fr _ (hROne rSrcBase rTmp1 (by simp) (by simp)) (hROne rSrcBase rTmp2 (by simp) (by simp)), hRO_SB, hc3_t2, hc3_t1, hc3_mem, hReadSrc]; exact hAnd_lt,
           by simp only [RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne h1_2, hc3_fr _ (hROne rSrcBase rTmp1 (by simp) (by simp)) (hROne rSrcBase rTmp2 (by simp) (by simp)), hRO_SB, hc3_t2, hc3_t1, hc3_mem, hReadSrc, hBitVal]; exact hFitBit,
           trivial⟩ (by dsimp only [c3, preB, List.length]; omega)
      have hc7_mem : c7.data.mem = c.data.mem := (straightData_mem_of_no_store preB c3.data rfl).trans hc3_mem
      have hc7_tc : c7.touched = insert (r0 rSrcBase + idx / w) c.touched := by
        dsimp only [c7, preB, straightTouched, straightData, RAMData.set, RAMBinOp.eval]
        rw [hc3_tc, Function.update_self, hc3_fr _ (hROne rSrcBase rTmp1 (by simp) (by simp)) (hROne rSrcBase rTmp2 (by simp) (by simp)), hRO_SB, hc3_t2]
      have hc7_t1 : c7.data.regs rTmp1 = if b then 1 else 0 := by
        simp only [c7, preB, straightData, RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne h1_2,
          hc3_fr _ (hROne rSrcBase rTmp1 (by simp) (by simp)) (hROne rSrcBase rTmp2 (by simp) (by simp)), hRO_SB, hc3_t2, hc3_t1, hc3_mem, hReadSrc, hBitVal]
      have hc7_fr : ∀ rg, rg ≠ rTmp1 → rg ≠ rTmp2 → c7.data.regs rg = c.data.regs rg := fun rg h1 h2 =>
        (straightData_regs_of_not_mem preB c3.data rg (by simp [preB, straightWrittenRegs, h1, h2])).trans (hc3_fr rg h1 h2)
      let c11 : RAMCfg r := ⟨o + 11, straightData preC c7.data, c7.time + 4, c7.queries, straightTouched preC c7.data c7.touched⟩
      have hsC : ramExec (spec := spec) w p maxTime c7 = ramExec (spec := spec) w p maxTime c11 :=
        ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := preC) hPC rfl
          ⟨by dsimp only [RAMBinOp.eval]; rw [hc7_fr _ hI_1 hI_2, hc7_fr _ (hROne rOne rTmp1 (by simp) (by simp)) (hROne rOne rTmp2 (by simp) (by simp)), hIdx, hRO_1]; exact hFitIdx1,
           by simp only [RAMData.set, RAMBinOp.eval, Function.update_of_ne hDL_I, Function.update_of_ne (hROne rW rIdx (by simp) (by simp)), hc7_fr _ hDL_1 hDL_2, hc7_fr _ (hROne rW rTmp1 (by simp) (by simp)) (hROne rW rTmp2 (by simp) (by simp)), hDL, ← hcur_len, hRO_W]; exact hFitCurDiv,
           by simp only [RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne hDL_I, Function.update_of_ne (hROne rDstBase rTmp3 (by simp) (by simp)), Function.update_of_ne (hROne rDstBase rIdx (by simp) (by simp)), Function.update_of_ne (hROne rW rIdx (by simp) (by simp)), hc7_fr _ (hROne rDstBase rTmp1 (by simp) (by simp)) (hROne rDstBase rTmp2 (by simp) (by simp)), hc7_fr _ hDL_1 hDL_2, hc7_fr _ (hROne rW rTmp1 (by simp) (by simp)) (hROne rW rTmp2 (by simp) (by simp)), hRO_DB, hDL, ← hcur_len, hRO_W]; exact hFitDstW,
           by simp only [RAMData.set, RAMBinOp.eval, Function.update_of_ne hDL_3, Function.update_of_ne hDL_I, Function.update_of_ne (hROne rW rTmp3 (by simp) (by simp)), Function.update_of_ne (hROne rW rIdx (by simp) (by simp)), hc7_fr _ hDL_1 hDL_2, hc7_fr _ (hROne rW rTmp1 (by simp) (by simp)) (hROne rW rTmp2 (by simp) (by simp)), hDL, ← hcur_len, hRO_W]; exact hFitCurMod,
           trivial⟩ (by dsimp only [c7, c3, preC, List.length]; omega)
      have hPre11 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c11 :=
        hsA.trans (hsB.trans hsC)
      have hc11_mem : c11.data.mem = c.data.mem := (straightData_mem_of_no_store preC c7.data rfl).trans hc7_mem
      have hc11_tc : c11.touched = insert (r0 rSrcBase + idx / w) c.touched := hc7_tc
      have hc11_fr : ∀ rg, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c11.data.regs rg = r0 rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        obtain ⟨h_dl, h_i, h_1, h_2, h_3⟩ := hrg
        exact (straightData_regs_of_not_mem preC c7.data rg (by simp [preC, straightWrittenRegs, h_i, h_2, h_3])).trans
          ((hc7_fr rg h_1 h_2).trans (hFrame rg (by simp [h_dl, h_i, h_1, h_2, h_3])))
      have hT11_1 : c11.data.regs rTmp1 = (if b then 1 else 0) :=
        (straightData_regs_of_not_mem preC c7.data rTmp1 (by simp [preC, straightWrittenRegs, Ne.symm hI_1, h1_2, h1_3])).trans hc7_t1
      have hT11_2 : c11.data.regs rTmp2 = curAcc.length % w := by
        simp [c11, preC, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hDL_3, Function.update_of_ne hDL_I,
          Function.update_of_ne (hROne rW rTmp3 (by simp) (by simp)), Function.update_of_ne (hROne rW rIdx (by simp) (by simp)),
          hc7_fr _ hDL_1 hDL_2, hc7_fr _ (hROne rW rTmp1 (by simp) (by simp)) (hROne rW rTmp2 (by simp) (by simp)), hDL, ← hcur_len, hRO_W]
      have hT11_3 : c11.data.regs rTmp3 = r0 rDstBase + curAcc.length / w := by
        simp [c11, preC, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne (Ne.symm h2_3), Function.update_of_ne hDL_I,
          Function.update_of_ne (hROne rDstBase rTmp3 (by simp) (by simp)), Function.update_of_ne (hROne rDstBase rIdx (by simp) (by simp)),
          Function.update_of_ne (hROne rW rIdx (by simp) (by simp)),
          hc7_fr _ (hROne rDstBase rTmp1 (by simp) (by simp)) (hROne rDstBase rTmp2 (by simp) (by simp)),
          hc7_fr _ hDL_1 hDL_2, hc7_fr _ (hROne rW rTmp1 (by simp) (by simp)) (hROne rW rTmp2 (by simp) (by simp)), hRO_DB, hDL, ← hcur_len, hRO_W]
      have hIdx11 : c11.data.regs rIdx = idx + 1 := by
        simp [c11, preC, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hI_2, Function.update_of_ne hI_3,
          hc7_fr _ hI_1 hI_2, hc7_fr _ (hROne rOne rTmp1 (by simp) (by simp)) (hROne rOne rTmp2 (by simp) (by simp)), hIdx, hRO_1]
      have hDL11 : c11.data.regs rDstLen = curAcc.length :=
        (straightData_regs_of_not_mem preC c7.data rDstLen (by simp [preC, straightWrittenRegs, hDL_I, hDL_2, hDL_3])).trans
          ((hc7_fr _ hDL_1 hDL_2).trans (hDL.trans hcur_len.symm))
      have hZ11 : c11.data.regs rZero = 0 := (hc11_fr rZero (hR.ro_disjoint rZero (by simp))).trans hZero
      have hO11 : c11.data.regs rOne = 1 := (hc11_fr rOne (hR.ro_disjoint rOne (by simp))).trans hOne

      have hBranch14 : ∃ c14 : RAMCfg r,
          ramExec (spec := spec) w p maxTime c11 = ramExec (spec := spec) w p maxTime c14 ∧
          c14.pc = o + 14 ∧ c14.data.regs = c11.data.regs ∧ c14.queries = c.queries ∧
          c14.time ≤ c.time + 14 ∧
          c14.touched ⊆ insert (r0 rDstBase + curAcc.length / w) c11.touched ∧
          c14.data.mem (r0 rDstBase + curAcc.length / w) |||
              ((if b then 1 else 0) <<< (curAcc.length % w)) =
            bitsToNat (tailBits w curAcc ++ [b]) ∧
          Function.update c14.data.mem (r0 rDstBase + curAcc.length / w)
              (bitsToNat (tailBits w curAcc ++ [b])) =
            writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) := by
        by_cases hmod0 : curAcc.length % w = 0
        · let c13 := RAMCfg.mk (o + 13) c11.data (c11.time + 1) c11.queries c11.touched
          let c14 := RAMCfg.mk (o + 14)
            ⟨c13.data.regs, Function.update c13.data.mem (r0 rDstBase + curAcc.length / w) 0⟩
            (c13.time + 1) c13.queries (insert (r0 rDstBase + curAcc.length / w) c13.touched)
          have hb1 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c11
            (by simpa [streamAppendCode, o, Nat.add_assoc] using hProg 13 (by simp)) (by rw [hT11_2, hZ11, hmod0]) (by dsimp [c11, c7, c3]; omega)
          have hb2 := exec_store (spec := spec) (w := w) (maxTime := maxTime) c13
            (by simpa [streamAppendCode, o, Nat.add_assoc] using hProg 15 (by simp)) hT11_3 hZ11 (by dsimp [c13, c11, c7, c3]; omega)
          refine ⟨c14, hb1.trans hb2, rfl, rfl, rfl, by dsimp [c14, c13, c11, c7, c3]; omega, Finset.Subset.refl _, ?_, ?_⟩
          · change Function.update c11.data.mem _ 0 _ ||| _ = _
            rw [Function.update_self, tailBits_nil hmod0, hmod0]; cases b <;> simp [bitsToNat]
          · change Function.update (Function.update c11.data.mem _ 0) _ _ = _
            rw [Function.update_idem, hc11_mem, hMem, writeWords_packBits_snoc hw]
        · let c12 := RAMCfg.mk (o + 12) c11.data (c11.time + 1) c11.queries c11.touched
          let c14 := RAMCfg.mk (o + 14) c12.data (c12.time + 1) c12.queries c12.touched
          have hb1 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c11
            (by simpa [streamAppendCode, o, Nat.add_assoc] using hProg 13 (by simp)) (by rw [hT11_2, hZ11]; exact hmod0) (by dsimp [c11, c7, c3]; omega)
          have hb2 := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c12
            (by simpa [streamAppendCode, o, Nat.add_assoc] using hProg 14 (by simp)) (by dsimp [c12, c11, c7, c3]; omega)
          refine ⟨c14, hb1.trans hb2, rfl, rfl, rfl, by dsimp [c14, c12, c11, c7, c3]; omega, Finset.subset_insert _ _, ?_, ?_⟩
          · change c11.data.mem (r0 rDstBase + curAcc.length / w) ||| _ = _
            rw [hc11_mem, hMem, tail_word_writeWords hw m0 (r0 rDstBase) curAcc hmod0, bitsToNat_append_single, tailBits_length]
          · change Function.update c11.data.mem _ _ = _
            rw [hc11_mem, hMem, writeWords_packBits_snoc hw]

      obtain ⟨c14, hs14, hpc14, hregs14, hq14, ht14, htc14, hOrWord, hUpdMem⟩ := hBranch14
      let postA : RAMProgram r :=
        [ .bin .shiftLeft rTmp1 rTmp1 rTmp2, .load rTmp2 rTmp3, .bin .or rTmp2 rTmp2 rTmp1 ]
      let postB : RAMProgram r :=
        [ .store rTmp3 rTmp2, .bin .add rDstLen rDstLen rOne ]
      have hPostA : ProgAt p (o + 14) postA := fun i hi => by
        rcases i with _ | _ | _ | _
        · simpa [postA, streamAppendCode, o, Nat.add_assoc] using hProg 16 (by simp)
        · simpa [postA, streamAppendCode, o, Nat.add_assoc] using hProg 17 (by simp)
        · simpa [postA, streamAppendCode, o, Nat.add_assoc] using hProg 18 (by simp)
        · simp [postA] at hi; omega
      have hPostB : ProgAt p (o + 17) (postB ++ [.jump (basePC + 1)]) := fun i hi => by
        rcases i with _ | _ | _ | _
        · simpa [postB, streamAppendCode, o, Nat.add_assoc] using hProg 19 (by simp)
        · simpa [postB, streamAppendCode, o, Nat.add_assoc] using hProg 20 (by simp)
        · simpa [postB, streamAppendCode, o, Nat.add_assoc] using hProg 21 (by simp)
        · simp [postB] at hi; omega
      let c17 : RAMCfg r := ⟨o + 17, straightData postA c14.data, c14.time + 3, c14.queries, straightTouched postA c14.data c14.touched⟩
      have hsPostA : ramExec (spec := spec) w p maxTime c14 = ramExec (spec := spec) w p maxTime c17 :=
        ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := postA) hPostA hpc14
          ⟨by dsimp only [RAMBinOp.eval]; rw [hregs14, hT11_1, hT11_2]; exact hFitShiftB,
           by simp only [RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne h1_2, Function.update_of_ne (Ne.symm h1_3), hregs14, hT11_1, hT11_2, hT11_3, hOrWord]; exact hFitNewWord,
           trivial⟩ (by dsimp only [postA, List.length]; omega)
      have hc17_mem : c17.data.mem = c14.data.mem := straightData_mem_of_no_store postA c14.data rfl
      have hc17_t2 : c17.data.regs rTmp2 = bitsToNat (tailBits w curAcc ++ [b]) := by
        simp only [c17, postA, straightData, RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne h1_2,
          Function.update_of_ne (Ne.symm h1_3), hregs14, hT11_1, hT11_2, hT11_3, hOrWord]
      have hc17_fr : ∀ rg, rg ≠ rTmp1 → rg ≠ rTmp2 → c17.data.regs rg = c11.data.regs rg := fun rg h1 h2 =>
        (straightData_regs_of_not_mem postA c14.data rg (by simp [postA, straightWrittenRegs, h1, h2])).trans (by rw [hregs14])
      have hc17_tc : c17.touched = insert (r0 rDstBase + curAcc.length / w) c14.touched := by
        dsimp only [c17, postA, straightTouched, straightData, RAMData.set]
        rw [Function.update_of_ne (Ne.symm h1_3), hregs14, hT11_3]
      let c20 : RAMCfg r := ⟨basePC + 1, straightData postB c17.data, c17.time + 3, c17.queries, straightTouched postB c17.data c17.touched⟩
      have hsPostB : ramExec (spec := spec) w p maxTime c17 = ramExec (spec := spec) w p maxTime c20 :=
        ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := postB) hPostB rfl
          ⟨by dsimp only [RAMBinOp.eval]; rw [hc17_fr _ hDL_1 hDL_2, hc17_fr _ (hROne rOne rTmp1 (by simp) (by simp)) (hROne rOne rTmp2 (by simp) (by simp)), hDL11, hO11]; exact hFitCur1,
           trivial⟩ (by dsimp only [c17, postB, List.length]; omega)
      have hTakeSucc : bs.take (idx + 1) = bs.take idx ++ [b] :=
        List.take_succ_eq_append_getElem (by rw [hbs_len]; exact hidx_lt)
      have hMem20 : c20.data.mem = writeWords m0 (r0 rDstBase) (packBits w (acc ++ bs.take (idx + 1))) := by
        change Function.update c17.data.mem (c17.data.regs rTmp3) (c17.data.regs rTmp2) = _
        rw [hc17_mem, hc17_fr _ (Ne.symm h1_3) (Ne.symm h2_3), hT11_3, hc17_t2, hUpdMem, hTakeSucc, ← List.append_assoc]
      have hIdx20 : c20.data.regs rIdx = idx + 1 :=
        (straightData_regs_of_not_mem postB c17.data rIdx (by simp [postB, straightWrittenRegs, Ne.symm hDL_I])).trans
          ((hc17_fr _ hI_1 hI_2).trans hIdx11)
      have hDL20 : c20.data.regs rDstLen = acc.length + (idx + 1) := by
        simp [c20, postB, straightData, RAMData.set, RAMBinOp.eval, hc17_fr _ hDL_1 hDL_2,
          hc17_fr _ (hROne rOne rTmp1 (by simp) (by simp)) (hROne rOne rTmp2 (by simp) (by simp)), hDL11, hO11, hcur_len, Nat.add_assoc]
      have hFrame20 : ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c20.data.regs rg = r0 rg := fun rg hrg => by
        have hrg' := hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg'
        exact (straightData_regs_of_not_mem postB c17.data rg (by simp [postB, straightWrittenRegs, hrg'.1])).trans
          ((hc17_fr rg hrg'.2.2.1 hrg'.2.2.2.1).trans (hc11_fr rg hrg))
      have hTc20 : c20.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) ∪
          Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (acc.length + r0 rSrcLen)) := by
        have hMemDst : r0 rDstBase + curAcc.length / w ∈ Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (acc.length + r0 rSrcLen)) :=
          Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hCurDiv_lt _⟩
        have hMemSrc : r0 rSrcBase + idx / w ∈ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) :=
          Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hIdxDiv_lt _⟩
        intro x hx
        dsimp only [c20, postB, straightTouched] at hx
        rw [hc17_fr _ (Ne.symm h1_3) (Ne.symm h2_3), hT11_3, hc17_tc] at hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact Finset.mem_union_right _ hMemDst
        · exact Finset.mem_union_right _ hMemDst
        · rcases Finset.mem_insert.1 (htc14 hx) with rfl | hx11
          · exact Finset.mem_union_right _ hMemDst
          · rw [hc11_tc] at hx11
            rcases Finset.mem_insert.1 hx11 with rfl | hx0
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hMemSrc)
            · exact hTc hx0
      obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
        ih (idx + 1) c20 (by omega) rfl hIdx20 hDL20 hMem20 hFrame20 hTc20 (by dsimp [c20, c17]; omega)
      exact ⟨c', hPre11.trans (hs14.trans (hsPostA.trans (hsPostB.trans hc'))), hpc', hdl', hmem',
        hq'.trans hq14, htc', by dsimp [c20, c17] at ht'; omega, hrg'⟩

theorem streamAppendCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r}
    {basePC : ℕ}
    (hw : 0 < w)
    (hR : StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3)
    (hProg : ProgAt p basePC (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen
      rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 basePC))
    (m0 : ℕ → ℕ) (acc : List Bool) (c : RAMCfg r)
    (hpc : c.pc = basePC)
    (hZero : c.data.regs rZero = 0) (hOne : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hDstLen : c.data.regs rDstLen = acc.length)
    (hMem : c.data.mem = writeWords m0 (c.data.regs rDstBase) (packBits w acc))
    (hDisj : c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen) ≤ c.data.regs rDstBase ∨
      c.data.regs rDstBase + wordsFor w (acc.length + c.data.regs rSrcLen) ≤ c.data.regs rSrcBase)
    (hFitSLen : Fits w (c.data.regs rSrcLen))
    (hFitSAddr : Fits w (c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen)))
    (hFitDLen : Fits w (acc.length + c.data.regs rSrcLen))
    (hFitDAddr : Fits w (c.data.regs rDstBase + wordsFor w (acc.length + c.data.regs rSrcLen)))
    (hTime : c.time + (21 * c.data.regs rSrcLen + 2) ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen)
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 22 ∧
      c'.data.regs rDstLen = acc.length + c.data.regs rSrcLen ∧
      c'.data.mem = writeWords m0 (c.data.regs rDstBase) (packBits w (acc ++ bs)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs rSrcBase)
          (c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen)) ∪
        Finset.Ico (c.data.regs rDstBase)
          (c.data.regs rDstBase + wordsFor w (acc.length + c.data.regs rSrcLen)) ∧
      c'.time ≤ c.time + (21 * c.data.regs rSrcLen + 2) ∧
      ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c'.data.regs rg = c.data.regs rg := by
  have hbs_eq : unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen) =
      unpackWords w m0 (c.data.regs rSrcBase) (c.data.regs rSrcLen) := by
    rw [hMem]
    refine unpackWords_congr w (c.data.regs rSrcBase) (c.data.regs rSrcLen) fun j hj => ?_
    apply writeWords_out
    rw [packBits_length hw]
    have := wordsFor_mono w (Nat.le_add_right acc.length (c.data.regs rSrcLen))
    omega
  dsimp only
  rw [hbs_eq]
  have hnd := hR.mut_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hDL_I : rDstLen ≠ rIdx := hnd.1.1
  have hp0 : p[basePC]? = some (.const rIdx 0) := hProg 0 (by simp)
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set rIdx 0) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hp0) (Nat.two_pow_pos w) (by omega)
  obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
    streamAppendCode_loop (spec := spec) (w := w) (maxTime := maxTime)
      hw hR hProg m0 c.data.regs c.touched acc hZero hOne hW hDisj hFitSLen hFitSAddr
      hFitDLen hFitDAddr (c.data.regs rSrcLen) 0 c₁ (Nat.zero_add _) rfl
      (by simp [c₁, RAMData.set])
      (by simp [c₁, RAMData.set, Function.update_of_ne hDL_I, hDstLen])
      (by simpa [c₁, RAMData.set] using hMem)
      (fun rg hrg => by
        simp only [List.mem_cons, not_or] at hrg
        simp [c₁, RAMData.set, Function.update_of_ne hrg.2.1])
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (by dsimp [c₁]; omega)
  refine ⟨c', hs0.trans hc', hpc', hdl', hmem', hq', htc', ?_, hrg'⟩
  dsimp [c₁] at ht'
  omega

/-- Emulate `ramLoad` shifted by `regBank`: write `mem[bankBase] := regs rSrcLen` and pack the
`regs rSrcLen` bits from `regs rSrcBase` into `mem[bankBase + 1 ..]` (`25` instructions,
`≤ 21 * srcLen + 5` steps), yielding exact `writeWords m bankBase (bs.length :: packBits w bs)`. -/
@[expose] def ramLoadAtBankCode {r_R r_A : ℕ}
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  [ .store regBank rSrcLen,
    .bin .add regSrcB regBank regOne,
    .const regOutLen 0 ] ++
  streamAppendCode rSrcBase rSrcLen regSrcB regOutLen regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (basePC + 3)

@[simp] theorem ramLoadAtBankCode_length {r_R r_A : ℕ}
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    (ramLoadAtBankCode rSrcBase rSrcLen basePC).length = 25 := rfl

theorem ramLoadAtBankCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (hw : 0 < w)
    (hSrcNotMut : ∀ x ∈ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] :
        List (Fin (linkRegs r_R r_A))), rSrcBase ≠ x ∧ rSrcLen ≠ x)
    (hProg : ProgAt p basePC (ramLoadAtBankCode rSrcBase rSrcLen basePC))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hDisj : c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen) ≤ c.data.regs regBank ∨
      c.data.regs regBank + 1 + wordsFor w (c.data.regs rSrcLen) ≤ c.data.regs rSrcBase)
    (hFitSLen : Fits w (c.data.regs rSrcLen))
    (hFitSAddr : Fits w (c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen)))
    (hFitBank : Fits w (c.data.regs regBank + 1 + wordsFor w (c.data.regs rSrcLen)))
    (hTime : c.time + (21 * c.data.regs rSrcLen + 5) ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen)
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 25 ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs regBank) (bs.length :: packBits w bs) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regBank) c.touched ∪
        Finset.Ico (c.data.regs rSrcBase)
          (c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen)) ∪
        Finset.Ico (c.data.regs regBank + 1)
          (c.data.regs regBank + 1 + wordsFor w (c.data.regs rSrcLen)) ∧
      c'.time ≤ c.time + (21 * c.data.regs rSrcLen + 5) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] :
          List (Fin (linkRegs r_R r_A))) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hPre, hApp⟩ := ProgAt.split_append hProg
  have hFitB1 : Fits w (c.data.regs regBank + 1) := by unfold Fits at hFitBank ⊢; omega
  let pre3 : RAMProgram (linkRegs r_R r_A) :=
    [.store regBank rSrcLen, .bin .add regSrcB regBank regOne, .const regOutLen 0]
  let m1 := Function.update c.data.mem (c.data.regs regBank) (c.data.regs rSrcLen)
  let c₃ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 3, straightData pre3 c.data, c.time + 3, c.queries,
    straightTouched pre3 c.data c.touched⟩
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₃ :=
    ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := pre3) hPre hpc
      ⟨by dsimp only [RAMBinOp.eval]; rw [hOne]; exact hFitB1, Nat.two_pow_pos w, trivial⟩
      (by dsimp only [pre3, List.length]; omega)
  have hSAR : StreamAppendRegs rSrcBase rSrcLen regSrcB regOutLen regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 := by
    refine ⟨by simp [List.nodup_cons, sysReg, Fin.ext_iff], fun x hx hm => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hm
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hSrcNotMut x (List.mem_cons_of_mem _ (by simp [hm]))).1 rfl
    · exact (hSrcNotMut x (List.mem_cons_of_mem _ (by simp [hm]))).2 rfl
    all_goals rcases hm with h | h | h | h | h <;> exact sysReg_ne (by decide) h
  have hc3_fr : ∀ rg, rg ≠ regSrcB → rg ≠ regOutLen → c₃.data.regs rg = c.data.regs rg := fun rg h1 h2 =>
    straightData_regs_of_not_mem pre3 c.data rg (by simp [pre3, straightWrittenRegs, h1, h2])
  have hSB3 : c₃.data.regs rSrcBase = c.data.regs rSrcBase :=
    hc3_fr _ (hSrcNotMut regSrcB (by simp)).1 (hSrcNotMut regOutLen (by simp)).1
  have hSL3 : c₃.data.regs rSrcLen = c.data.regs rSrcLen :=
    hc3_fr _ (hSrcNotMut regSrcB (by simp)).2 (hSrcNotMut regOutLen (by simp)).2
  have hDstB3 : c₃.data.regs regSrcB = c.data.regs regBank + 1 := by
    simp [c₃, pre3, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regOutLen), hOne]
  have hDstL3 : c₃.data.regs regOutLen = ([] : List Bool).length := by simp [c₃, pre3, straightData, RAMData.set]
  have hMem3 : c₃.data.mem = writeWords m1 (c₃.data.regs regSrcB) (packBits w []) := by
    simp [c₃, pre3, m1, straightData, RAMData.set, packBits_nil, writeWords_nil]
  have hbs3 : unpackWords w c₃.data.mem (c₃.data.regs rSrcBase) (c₃.data.regs rSrcLen) =
      unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen) := by
    rw [hSB3, hSL3]
    refine unpackWords_congr w (c.data.regs rSrcBase) (c.data.regs rSrcLen) fun j hj => ?_
    change Function.update c.data.mem (c.data.regs regBank) (c.data.regs rSrcLen) _ = _
    exact Function.update_of_ne (by rcases hDisj with hd | hd <;> omega) _ _
  obtain ⟨c', hc', hpc', _, hmem', hq', htc', ht', hrg'⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      hw hSAR (by simpa using hApp) m1 [] c₃ rfl
      ((hc3_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZero)
      ((hc3_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hOne)
      ((hc3_fr _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hW)
      hDstL3 hMem3
      (by rw [hSB3, hSL3, hDstB3]; simp only [List.length_nil, Nat.zero_add]; rcases hDisj with hd | hd <;> [left; right] <;> omega)
      (by rw [hSL3]; exact hFitSLen) (by rw [hSB3, hSL3]; exact hFitSAddr)
      (by rw [hSL3]; simpa using hFitSLen) (by rw [hDstB3, hSL3]; simpa using hFitBank)
      (by rw [hSL3]; dsimp [c₃]; omega)
  dsimp only
  let bs := unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen)
  have hbs_len : bs.length = c.data.regs rSrcLen := unpackWords_length hw c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen)
  refine ⟨c', hs0.trans hc', by omega, ?_, hq', ?_, by rw [hSL3] at ht'; dsimp [c₃] at ht'; omega, fun rg hrg => ?_⟩
  · rw [hmem', hbs3, List.nil_append, hDstB3]
    change writeWords (Function.update c.data.mem (c.data.regs regBank) (c.data.regs rSrcLen)) (c.data.regs regBank + 1) (packBits w bs) = _
    conv_lhs => rw [← hbs_len]; rw [← writeWords_cons]
  · rw [hSB3, hSL3, hDstB3] at htc'
    simpa [c₃, pre3, straightTouched] using htc'
  · rw [hrg' rg (fun hm => hrg (List.mem_cons_of_mem _ hm))]
    simp only [List.mem_cons, not_or] at hrg
    exact hc3_fr rg hrg.1 hrg.2.1

/-- Pack `qBits` from `(regStage, regALen)` concatenated with `outBits` from
`(regOutPtr, regOutLen)` into `mem[regs regAOut ..]`, leaving `(qBits ++ outBits).length` in
`regSrcB` (`45` instructions, `≤ 21 * (qLen + outLen) + 5` steps). -/
@[expose] def concatPackToACode {r_R r_A : ℕ} (basePC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  [.const regSrcB 0] ++
  streamAppendCode regStage regALen regAOut regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (basePC + 1) ++
  streamAppendCode regOutPtr regOutLen regAOut regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (basePC + 23)

@[simp] theorem concatPackToACode_length {r_R r_A : ℕ} (basePC : ℕ) :
    (concatPackToACode (r_R := r_R) (r_A := r_A) basePC).length = 45 := rfl

theorem concatPackToACode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} {basePC : ℕ}
    (hw : 0 < w)
    (hProg : ProgAt p basePC (concatPackToACode (r_R := r_R) (r_A := r_A) basePC))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hDisjQ : c.data.regs regStage + wordsFor w (c.data.regs regALen) ≤ c.data.regs regAOut ∨
      c.data.regs regAOut + wordsFor w (c.data.regs regALen) ≤ c.data.regs regStage)
    (hDisjO : c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen) ≤ c.data.regs regAOut ∨
      c.data.regs regAOut + wordsFor w (c.data.regs regALen + c.data.regs regOutLen) ≤
        c.data.regs regOutPtr)
    (hFitQLen : Fits w (c.data.regs regALen))
    (hFitQAddr : Fits w (c.data.regs regStage + wordsFor w (c.data.regs regALen)))
    (hFitOLen : Fits w (c.data.regs regOutLen))
    (hFitOAddr : Fits w (c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen)))
    (hFitTotLen : Fits w (c.data.regs regALen + c.data.regs regOutLen))
    (hFitTotAddr : Fits w (c.data.regs regAOut +
      wordsFor w (c.data.regs regALen + c.data.regs regOutLen)))
    (hTime : c.time + (21 * (c.data.regs regALen + c.data.regs regOutLen) + 5) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (c.data.regs regStage) (c.data.regs regALen)
    let outBits := unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 45 ∧
      c'.data.regs regSrcB = (qBits ++ outBits).length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs regAOut) (packBits w (qBits ++ outBits)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regStage)
          (c.data.regs regStage + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico (c.data.regs regOutPtr)
          (c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen)) ∪
        Finset.Ico (c.data.regs regAOut)
          (c.data.regs regAOut + wordsFor w (c.data.regs regALen + c.data.regs regOutLen)) ∧
      c'.time ≤ c.time + (21 * (c.data.regs regALen + c.data.regs regOutLen) + 5) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List (Fin (linkRegs r_R r_A))) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  let c₀ := RAMCfg.mk (basePC + 1) (c.data.set regSrcB 0) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₀ := by
    simpa [c₀, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hP0 0 (by simp)) (Nat.two_pow_pos w) (by omega)
  have hc0_eq : ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regSrcB → c₀.data.regs rg = c.data.regs rg :=
    fun rg h => by simp [c₀, RAMData.set, Function.update_of_ne h]
  have hSAR1 : StreamAppendRegs (r := linkRegs r_R r_A)
      regStage regALen regAOut regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
    ⟨by simp [List.nodup_cons, sysReg, Fin.ext_iff], fun x hx hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hm
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hm with h | h | h | h | h <;> exact sysReg_ne (by decide) h⟩
  have hSAR2 : StreamAppendRegs (r := linkRegs r_R r_A)
      regOutPtr regOutLen regAOut regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
    ⟨by simp [List.nodup_cons, sysReg, Fin.ext_iff], fun x hx hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hm
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hm with h | h | h | h | h <;> exact sysReg_ne (by decide) h⟩
  have hFitQDst : Fits w (c.data.regs regAOut + wordsFor w (c.data.regs regALen)) := by
    unfold Fits at hFitTotAddr ⊢
    have := wordsFor_mono w (Nat.le_add_right (c.data.regs regALen) (c.data.regs regOutLen)); omega
  have hSt0 := hc0_eq regStage (sysReg_ne (by decide))
  have hAL0 := hc0_eq regALen (sysReg_ne (by decide))
  have hAO0 := hc0_eq regAOut (sysReg_ne (by decide))
  obtain ⟨c₁, hs1, hpc1, hdl1, hmem1, hq1, htc1, ht1, hrg1⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      hw hSAR1 (by simpa using hP1) c.data.mem [] c₀ rfl
      ((hc0_eq _ (sysReg_ne (by decide))).trans hZero) ((hc0_eq _ (sysReg_ne (by decide))).trans hOne)
      ((hc0_eq _ (sysReg_ne (by decide))).trans hW) (by simp [c₀, RAMData.set])
      (by simp [c₀, RAMData.set, packBits_nil, writeWords_nil])
      (by rw [hSt0, hAL0, hAO0]; simpa only [List.length_nil, Nat.zero_add] using hDisjQ)
      (by rw [hAL0]; exact hFitQLen)
      (by rw [hSt0, hAL0]; exact hFitQAddr)
      (by rw [hAL0]; simpa only [List.length_nil, Nat.zero_add] using hFitQLen)
      (by rw [hAO0, hAL0]; simpa only [List.length_nil, Nat.zero_add] using hFitQDst)
      (by rw [hAL0]; dsimp [c₀]; omega)
  let qBits := unpackWords w c.data.mem (c.data.regs regStage) (c.data.regs regALen)
  have hqBits_len : qBits.length = c.data.regs regALen := unpackWords_length hw c.data.mem (c.data.regs regStage) (c.data.regs regALen)
  have hReg1 : ∀ rg : Fin (linkRegs r_R r_A),
      rg ∉ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) → c₁.data.regs rg = c.data.regs rg :=
    fun rg hrg => (hrg1 rg hrg).trans (hc0_eq rg (by simp only [List.mem_cons, not_or] at hrg; exact hrg.1))
  have hAOut1 := hReg1 regAOut (by simp [sysReg, Fin.ext_iff])
  have hOPtr1 := hReg1 regOutPtr (by simp [sysReg, Fin.ext_iff])
  have hOLen1 := hReg1 regOutLen (by simp [sysReg, Fin.ext_iff])
  have hMem1Clean : c₁.data.mem = writeWords c.data.mem (c₁.data.regs regAOut) (packBits w qBits) := by
    rw [hAOut1]; rw [hSt0, hAL0, hAO0, List.nil_append] at hmem1; exact hmem1
  have hDL1Clean : c₁.data.regs regSrcB = qBits.length := by rw [hqBits_len]; simpa [hAL0] using hdl1
  have hOutEq : unpackWords w c₁.data.mem (c₁.data.regs regOutPtr) (c₁.data.regs regOutLen) =
      unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) := by
    rw [hOPtr1, hOLen1, hMem1Clean, hAOut1]
    refine unpackWords_congr w (c.data.regs regOutPtr) (c.data.regs regOutLen) fun j hj => writeWords_out _ _ _ _ ?_
    rw [packBits_length hw, hqBits_len]
    have hwf_le := wordsFor_mono w (Nat.le_add_right (c.data.regs regALen) (c.data.regs regOutLen))
    rcases hDisjO with hd | hd
    · exact Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hj _) hd)
    · exact Or.inr (le_trans (Nat.add_le_add_left hwf_le _) (le_trans hd (Nat.le_add_right _ _)))
  obtain ⟨c₂, hs2, hpc2, hdl2, hmem2, hq2, htc2, ht2, hrg2⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      hw hSAR2 (by simpa using hP2) c.data.mem qBits c₁ (by omega)
      ((hReg1 regZero (by simp [sysReg, Fin.ext_iff])).trans hZero)
      ((hReg1 regOne (by simp [sysReg, Fin.ext_iff])).trans hOne)
      ((hReg1 regW (by simp [sysReg, Fin.ext_iff])).trans hW) hDL1Clean hMem1Clean
      (by rw [hOPtr1, hOLen1, hAOut1, hqBits_len]; exact hDisjO) (by rw [hOLen1]; exact hFitOLen)
      (by rw [hOPtr1, hOLen1]; exact hFitOAddr) (by rw [hqBits_len, hOLen1]; exact hFitTotLen)
      (by rw [hAOut1, hqBits_len, hOLen1]; exact hFitTotAddr)
      (by rw [hAL0] at ht1; dsimp [c₀] at ht1; rw [hOLen1]; omega)
  dsimp only
  have hout_len : (unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)).length = c.data.regs regOutLen :=
    unpackWords_length hw c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
  refine ⟨c₂, hs0.trans (hs1.trans hs2), by omega, by rw [hdl2, hOLen1, List.length_append, hout_len],
    by rw [hmem2, hAOut1, hOutEq], hq2.trans hq1, ?_, by rw [hAL0] at ht1; dsimp [c₀] at ht1; rw [hOLen1] at ht2; omega,
    fun rg hrg => (hrg2 rg hrg).trans (hReg1 rg hrg)⟩
  intro x hx
  have hx' := htc2 hx
  rw [hOPtr1, hOLen1, hAOut1, hqBits_len] at hx'
  simp only [Finset.mem_union] at hx' ⊢
  rcases hx' with (hx1 | hxO) | hxTot
  · have hx0 := htc1 hx1; rw [hSt0, hAL0, hAO0] at hx0
    simp only [c₀, List.length_nil, Nat.zero_add, Finset.mem_union] at hx0
    rcases hx0 with (hxC | hxQ) | hxA1
    · exact Or.inl (Or.inl (Or.inl hxC))
    · exact Or.inl (Or.inl (Or.inr hxQ))
    · right; simp only [Finset.mem_Ico] at hxA1 ⊢
      exact ⟨hxA1.1, lt_of_lt_of_le hxA1.2 (Nat.add_le_add_left (wordsFor_mono w (Nat.le_add_right _ _)) _)⟩
  · exact Or.inl (Or.inr hxO)
  · exact Or.inr hxTot

/-! ## 5. In-RAM Query Dispatch, Phase Relocation, and Syntactic `CfgQueryBudget` -/

theorem fits_min_two_pow_sub_one (w cap : ℕ) : Fits w (min cap (2 ^ w - 1)) := by
  unfold Fits
  have := Nat.two_pow_pos w
  omega

theorem isQueryBoundP_min {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {P : ι → Prop} [DecidablePred P] {a b : ℕ}
    (ha : IsQueryBoundP X P a) (hb : IsQueryBoundP X P b) :
    IsQueryBoundP X P (min a b) := by
  rcases le_total a b with h | h
  · simpa [Nat.min_eq_left h] using ha
  · simpa [Nat.min_eq_right h] using hb

theorem lt_two_pow_natToBits_length : ∀ n : ℕ, n < 2 ^ (natToBits n).length
  | 0 => by simp [natToBits]
  | n + 1 => by
      rw [natToBits]
      simp only [List.length_cons, Nat.pow_succ]
      have ih := lt_two_pow_natToBits_length ((n + 1) / 2)
      omega

theorem natFieldBits_add_le (a b : ℕ) :
    natFieldBits (a + b) ≤ natFieldBits a + natFieldBits b := by
  have ha := lt_two_pow_natToBits_length a
  have hb := lt_two_pow_natToBits_length b
  have hab : a + b < 2 ^ ((natToBits a).length + (natToBits b).length + 1) := by
    have h1 : 2 ^ (natToBits a).length ≤ 2 ^ ((natToBits a).length + (natToBits b).length) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have h2 : 2 ^ (natToBits b).length ≤ 2 ^ ((natToBits a).length + (natToBits b).length) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    rw [Nat.pow_succ]
    omega
  have hle := natFieldBits_le_of_lt_pow hab
  unfold natFieldBits at hle ⊢
  omega

theorem natFieldBits_sysReg_le {r_R r_A k : ℕ} (hk : k < 22) :
    natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 12 := by
  change natFieldBits k ≤ 12
  have hk32 : k < 2 ^ 5 := by omega
  have := natFieldBits_le_of_lt_pow hk32
  omega

theorem natFieldBits_fR_le {r_R r_A : ℕ} (i : Fin r_R) :
    natFieldBits (fR (r_A := r_A) i).val ≤ 12 + natFieldBits i.val := by
  change natFieldBits (22 + i.val) ≤ 12 + natFieldBits i.val
  have h22 : natFieldBits 22 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have := natFieldBits_add_le 22 i.val
  omega

theorem natFieldBits_fA_le {r_R r_A : ℕ} (j : Fin r_A) :
    natFieldBits (fA (r_R := r_R) j).val ≤ 12 + natFieldBits r_R + natFieldBits j.val := by
  change natFieldBits (22 + r_R + j.val) ≤ 12 + natFieldBits r_R + natFieldBits j.val
  have h22 : natFieldBits 22 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have h1 := natFieldBits_add_le (22 + r_R) j.val
  have h2 := natFieldBits_add_le 22 r_R
  omega

theorem natFieldBits_min_two_pow_sub_one_le (w cap : ℕ) :
    natFieldBits (min cap (2 ^ w - 1)) ≤ 2 * w + 2 :=
  natFieldBits_le_of_lt_pow (fits_min_two_pow_sub_one w cap)

/-- Oracle-class dispatch mode for in-RAM per-class query capping (`0..4` counters). -/
inductive CapMode : Type where
  | uncapped
  | one
  | twoSum
  | threeRightSum
  | fourSum2
  deriving DecidableEq, Repr

/-- Number of active cap classes in `mode`. -/
@[expose] def modeNumClasses : CapMode → ℕ
  | .uncapped => 0
  | .one => 1
  | .twoSum => 2
  | .threeRightSum => 3
  | .fourSum2 => 4

/-- Register holding cap counter `j : Fin 4` (`regCap0..regCap3`). -/
@[expose] def capReg {r_R r_A : ℕ} (j : Fin 4) : Fin (linkRegs r_R r_A) :=
  match j.val with
  | 0 => regCap0
  | 1 => regCap1
  | 2 => regCap2
  | _ => regCap3

theorem capReg_injective {r_R r_A : ℕ} :
    Function.Injective (capReg (r_R := r_R) (r_A := r_A)) := by
  rintro ⟨_ | _ | _ | _ | _, h1⟩ ⟨_ | _ | _ | _ | _, h2⟩ h <;>
    simp [capReg, regCap0, regCap1, regCap2, regCap3, sysReg, Fin.ext_iff] at h ⊢ <;> omega

theorem capReg_ne_fR {r_R r_A : ℕ} (j : Fin 4) (i : Fin r_R) :
    capReg (r_A := r_A) j ≠ fR i := by
  rcases j with ⟨_ | _ | _ | _, _⟩ <;> exact sysReg_ne_fR _ (by decide) i

theorem capReg_ne_fA {r_R r_A : ℕ} (j : Fin 4) (k : Fin r_A) :
    capReg (r_R := r_R) j ≠ fA k := by
  rcases j with ⟨_ | _ | _ | _, _⟩ <;> exact sysReg_ne_fA _ (by decide) k

theorem capReg_ne_sys {r_R r_A : ℕ} (j : Fin 4) {k : ℕ} {hk : k < 22}
    (h6 : k ≠ 6) (h7 : k ≠ 7) (h8 : k ≠ 8) (h9 : k ≠ 9) :
    capReg (r_R := r_R) (r_A := r_A) j ≠ sysReg k hk := by
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩
  · exact sysReg_ne (ha := by decide) (Ne.symm h6)
  · exact sysReg_ne (ha := by decide) (Ne.symm h7)
  · exact sysReg_ne (ha := by decide) (Ne.symm h8)
  · exact sysReg_ne (ha := by decide) (Ne.symm h9)
  · omega

/-- Low-bit tag predicate on `mem[qAddr]` characterizing leaf `j` of `queryDispatchCode mode`. -/
@[expose] def leafBitTag (mode : CapMode) (j : Fin 4) (w0 : ℕ) : Prop :=
  match mode, j.val with
  | .one, 0 => True
  | .twoSum, 0 => w0.testBit 0 = false
  | .twoSum, 1 => w0.testBit 0 = true
  | .threeRightSum, 0 => w0.testBit 0 = false
  | .threeRightSum, 1 => w0.testBit 0 = true ∧ w0.testBit 1 = false
  | .threeRightSum, 2 => w0.testBit 0 = true ∧ w0.testBit 1 = true
  | .fourSum2, 0 => w0.testBit 0 = false ∧ w0.testBit 1 = false
  | .fourSum2, 1 => w0.testBit 0 = false ∧ w0.testBit 1 = true
  | .fourSum2, 2 => w0.testBit 0 = true ∧ w0.testBit 1 = false
  | .fourSum2, 3 => w0.testBit 0 = true ∧ w0.testBit 1 = true
  | _, _ => False

theorem leafBitTag_disjoint {mode : CapMode} {j₁ j₂ : Fin 4} {w0 : ℕ}
    (hne : j₁ ≠ j₂) (h1 : leafBitTag mode j₁ w0) (h2 : leafBitTag mode j₂ w0) : False := by
  have hval : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  cases hb0 : w0.testBit 0 <;> cases hb1 : w0.testBit 1 <;>
    cases mode <;>
    rcases j₁ with ⟨_ | _ | _ | _ | _, hj1⟩ <;>
    rcases j₂ with ⟨_ | _ | _ | _ | _, hj2⟩ <;>
    simp_all [leafBitTag]

/-- Compatibility between `mode : CapMode`, `spec`, word width `w`, and per-class predicates
`clsPred : Fin 4 → spec.Domain → Bool`. -/
structure ModeSpec {ι : Type} (mode : CapMode) (spec : OracleSpec ι) [BitCodec spec.Domain]
    (w : ℕ) (clsPred : Fin 4 → spec.Domain → Bool) : Prop where
  w_ok : match mode with
    | .uncapped => True
    | .one | .twoSum => 1 ≤ w
    | .threeRightSum | .fourSum2 => 2 ≤ w
  decode_tag :
    ∀ {mem : ℕ → ℕ} {addr len : ℕ} {q : spec.Domain} {rem : List Bool} {j : Fin 4},
      j.val < modeNumClasses mode →
      BitCodec.decode (α := spec.Domain) (unpackWords w mem addr len) = some (q, rem) →
      clsPred j q = true →
      leafBitTag mode j (mem addr)
  complete_tag :
    ∀ (q : spec.Domain), mode ≠ .uncapped →
      ∃ j : Fin 4, j.val < modeNumClasses mode ∧ clsPred j q = true ∧
        ∀ j' : Fin 4, j'.val < modeNumClasses mode → clsPred j' q = decide (j' = j)

private theorem decode_sum_head {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {s : α ⊕ β}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (s, rem)) :
    ∃ rest : List Bool, bs = s.isRight :: rest ∧
      match s with
      | .inl a => BitCodec.decode (α := α) rest = some (a, rem)
      | .inr b => BitCodec.decode (α := β) rest = some (b, rem) := by
  rcases bs with _ | ⟨b0, rest⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨a, tail⟩, ha, heq⟩ := h
      cases heq
      exact ⟨rest, rfl, ha⟩
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨b, tail⟩, hb, heq⟩ := h
      cases heq
      exact ⟨rest, rfl, hb⟩

private theorem unpackWords_bit0_of_cons {w : ℕ} (hw : 1 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ}
    {b0 : Bool} {rest : List Bool}
    (h : unpackWords w mem addr len = b0 :: rest) :
    (mem addr).testBit 0 = b0 := by
  have hlen : 1 ≤ len := by
    have := congrArg List.length h
    rw [unpackWords_length hw] at this
    simp at this; omega
  have hget := unpackWords_getElem hw mem addr len 0 hlen
  have h0 : (unpackWords w mem addr len)[0]'(by rw [unpackWords_length hw]; exact hlen) = b0 := by
    simp [h]
  rw [h0, Nat.zero_div, Nat.zero_mod, Nat.add_zero] at hget
  exact hget.symm

private theorem unpackWords_bit1_of_cons2 {w : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ}
    {b0 b1 : Bool} {rest : List Bool}
    (h : unpackWords w mem addr len = b0 :: b1 :: rest) :
    (mem addr).testBit 0 = b0 ∧ (mem addr).testBit 1 = b1 := by
  have h0 := unpackWords_bit0_of_cons (by omega) h
  have hlen : 2 ≤ len := by
    have := congrArg List.length h
    rw [unpackWords_length (by omega : 0 < w)] at this
    simp at this; omega
  have hget := unpackWords_getElem (by omega : 0 < w) mem addr len 1 (by omega : 1 < len)
  have h1 : (unpackWords w mem addr len)[1]'(by
      rw [unpackWords_length (by omega : 0 < w)]; omega) = b1 := by
    simp [h]
  have hdiv : 1 / w = 0 := Nat.div_eq_of_lt (by omega : 1 < w)
  have hmod : 1 % w = 1 := Nat.mod_eq_of_lt (by omega : 1 < w)
  rw [h1, hdiv, hmod, Nat.add_zero] at hget
  exact ⟨h0, hget.symm⟩

theorem modeSpec_uncapped {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain] (w : ℕ) :
    ModeSpec .uncapped spec w (fun _ _ => false) where
  w_ok := trivial
  decode_tag hj := by simp [modeNumClasses] at hj
  complete_tag _ h := absurd rfl h

/-- Standard per-class predicate family for `CapMode.one`. -/
@[expose] def clsPredOne {ι : Type} : Fin 4 → ι → Bool :=
  fun j _ => decide (j.val = 0)

theorem modeSpec_one {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain] {w : ℕ}
    (hw : 1 ≤ w) :
    ModeSpec .one spec w clsPredOne where
  w_ok := hw
  decode_tag {mem addr len q rem j} hj _ _ := by
    have hj0 : j.val = 0 := by simp [modeNumClasses] at hj; omega
    simp [leafBitTag, hj0]
  complete_tag _ _ := ⟨0, by simp [modeNumClasses], rfl, fun j' hj' => by
    have : j'.val = 0 := by simp [modeNumClasses] at hj'; omega
    have hj'0 : j' = 0 := Fin.ext this
    subst hj'0; rfl⟩

/-- Standard per-class predicate family for `CapMode.twoSum` (`0 ↦ .inl`, `1 ↦ .inr`). -/
@[expose] def clsPredTwoSum {ι₀ ι₁ : Type} : Fin 4 → (ι₀ ⊕ ι₁) → Bool
  | ⟨0, _⟩, .inl _ => true
  | ⟨1, _⟩, .inr _ => true
  | _, _ => false

theorem modeSpec_twoSum {ι₀ ι₁ : Type} (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    [BitCodec S₀.Domain] [BitCodec S₁.Domain] {w : ℕ} (hw : 1 ≤ w) :
    ModeSpec .twoSum (S₀ + S₁) w clsPredTwoSum where
  w_ok := hw
  decode_tag {mem addr len q rem j} hj hDec hP := by
    obtain ⟨rest, hbs, _⟩ := decode_sum_head hDec
    have hb0 := unpackWords_bit0_of_cons hw hbs
    rcases j with ⟨_ | _ | _, hj'⟩
    · cases q with
      | inl _ => simp [leafBitTag, hb0]
      | inr _ => simp [clsPredTwoSum] at hP
    · cases q with
      | inl _ => simp [clsPredTwoSum] at hP
      | inr _ => simp [leafBitTag, hb0]
    · simp [modeNumClasses] at hj
  complete_tag q _ := by
    cases q with
    | inl _ =>
        refine ⟨0, by simp [modeNumClasses], rfl, fun j' hj' => ?_⟩
        rcases j' with ⟨_ | _ | _, _⟩
        · rfl
        · rfl
        · simp [modeNumClasses] at hj'
    | inr _ =>
        refine ⟨1, by simp [modeNumClasses], rfl, fun j' hj' => ?_⟩
        rcases j' with ⟨_ | _ | _, _⟩
        · rfl
        · rfl
        · simp [modeNumClasses] at hj'

/-- Standard per-class predicate family for `CapMode.threeRightSum`
(`0 ↦ .inl`, `1 ↦ .inr (.inl _)`, `2 ↦ .inr (.inr _)`). -/
@[expose] def clsPredThreeRightSum {ι₀ ι₁ ι₂ : Type} : Fin 4 → (ι₀ ⊕ (ι₁ ⊕ ι₂)) → Bool
  | ⟨0, _⟩, .inl _ => true
  | ⟨1, _⟩, .inr (.inl _) => true
  | ⟨2, _⟩, .inr (.inr _) => true
  | _, _ => false

theorem modeSpec_threeRightSum {ι₀ ι₁ ι₂ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁) (S₂ : OracleSpec ι₂)
    [BitCodec S₀.Domain] [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    {w : ℕ} (hw : 2 ≤ w) :
    ModeSpec .threeRightSum (S₀ + (S₁ + S₂)) w clsPredThreeRightSum where
  w_ok := hw
  decode_tag {mem addr len q rem j} hj hDec hP := by
    obtain ⟨rest, hbs, hSub⟩ := decode_sum_head hDec
    rcases q with q0 | q12
    · have hb0 := unpackWords_bit0_of_cons (by omega) hbs
      rcases j with ⟨_ | _ | _ | _ | _, _⟩
      · simp [leafBitTag, hb0]
      · simp [clsPredThreeRightSum] at hP
      · simp [clsPredThreeRightSum] at hP
      · simp [modeNumClasses] at hj
      · simp [modeNumClasses] at hj; omega
    · obtain ⟨rest2, hrest, _⟩ := decode_sum_head hSub
      rw [hrest] at hbs
      have hb01 := unpackWords_bit1_of_cons2 hw hbs
      rcases q12 with q1 | q2 <;> rcases j with ⟨_ | _ | _ | _ | _, _⟩
      · cases hP
      · exact hb01
      · cases hP
      · simp [modeNumClasses] at hj
      · simp [modeNumClasses] at hj; omega
      · cases hP
      · cases hP
      · exact hb01
      · simp [modeNumClasses] at hj
      · simp [modeNumClasses] at hj; omega
  complete_tag q _ := by
    rcases q with _ | (_ | _)
    · refine ⟨0, by simp [modeNumClasses], rfl, fun j' hj' => ?_⟩
      rcases j' with ⟨_ | _ | _ | _ | _, _⟩
      · rfl
      · rfl
      · rfl
      · simp [modeNumClasses] at hj'
      · simp [modeNumClasses] at hj'; omega
    · refine ⟨1, by simp [modeNumClasses], rfl, fun j' hj' => ?_⟩
      rcases j' with ⟨_ | _ | _ | _ | _, _⟩
      · rfl
      · rfl
      · rfl
      · simp [modeNumClasses] at hj'
      · simp [modeNumClasses] at hj'; omega
    · refine ⟨2, by simp [modeNumClasses], rfl, fun j' hj' => ?_⟩
      rcases j' with ⟨_ | _ | _ | _ | _, _⟩
      · rfl
      · rfl
      · rfl
      · simp [modeNumClasses] at hj'
      · simp [modeNumClasses] at hj'; omega

/-- Standard per-class predicate family for `CapMode.fourSum2`
(`0 ↦ .inl .inl`, `1 ↦ .inl .inr`, `2 ↦ .inr .inl`, `3 ↦ .inr .inr`). -/
@[expose] def clsPredFourSum2 {ι₀ ι₁ ι₂ ι₃ : Type} : Fin 4 → ((ι₀ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₃)) → Bool
  | ⟨0, _⟩, .inl (.inl _) => true
  | ⟨1, _⟩, .inl (.inr _) => true
  | ⟨2, _⟩, .inr (.inl _) => true
  | ⟨3, _⟩, .inr (.inr _) => true
  | _, _ => false

theorem modeSpec_fourSum2 {ι₀ ι₁ ι₂ ι₃ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁) (S₂ : OracleSpec ι₂) (S₃ : OracleSpec ι₃)
    [BitCodec S₀.Domain] [BitCodec S₁.Domain] [BitCodec S₂.Domain] [BitCodec S₃.Domain]
    {w : ℕ} (hw : 2 ≤ w) :
    ModeSpec .fourSum2 ((S₀ + S₁) + (S₂ + S₃)) w clsPredFourSum2 where
  w_ok := hw
  decode_tag {mem addr len q rem j} hj hDec hP := by
    obtain ⟨rest, hbs, hSub⟩ := decode_sum_head hDec
    rcases q with q01 | q23
    · obtain ⟨rest2, hrest, _⟩ := decode_sum_head hSub
      rw [hrest] at hbs
      have hb01 := unpackWords_bit1_of_cons2 hw hbs
      rcases q01 with _ | _ <;> rcases j with ⟨_ | _ | _ | _ | _, hlt⟩
      · exact hb01
      · cases hP
      · cases hP
      · cases hP
      · omega
      · cases hP
      · exact hb01
      · cases hP
      · cases hP
      · omega
    · obtain ⟨rest2, hrest, _⟩ := decode_sum_head hSub
      rw [hrest] at hbs
      have hb01 := unpackWords_bit1_of_cons2 hw hbs
      rcases q23 with _ | _ <;> rcases j with ⟨_ | _ | _ | _ | _, hlt⟩
      · cases hP
      · cases hP
      · exact hb01
      · cases hP
      · omega
      · cases hP
      · cases hP
      · cases hP
      · exact hb01
      · omega
  complete_tag q _ := by
    rcases q with (_ | _) | (_ | _)
    · refine ⟨0, by simp [modeNumClasses], rfl, fun j' _ => ?_⟩
      rcases j' with ⟨_ | _ | _ | _ | _, hj'⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    · refine ⟨1, by simp [modeNumClasses], rfl, fun j' _ => ?_⟩
      rcases j' with ⟨_ | _ | _ | _ | _, hj'⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    · refine ⟨2, by simp [modeNumClasses], rfl, fun j' _ => ?_⟩
      rcases j' with ⟨_ | _ | _ | _ | _, hj'⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    · refine ⟨3, by simp [modeNumClasses], rfl, fun j' _ => ?_⟩
      rcases j' with ⟨_ | _ | _ | _ | _, hj'⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega

/-- Length of `queryDispatchCode mode` (including the 2-instruction `rLen ≤ n_q` guard). -/
@[expose] def queryDispatchLen : CapMode → ℕ
  | .uncapped => 3
  | .one => 6
  | .twoSum => 13
  | .threeRightSum => 20
  | .fourSum2 => 27

/-- Length of `relocQueryCode mode` (`7 + queryDispatchLen mode ≤ 34`). -/
@[expose] def relocQueryLen (mode : CapMode) : ℕ :=
  7 + queryDispatchLen mode

/-- Bank-relocated query-address setup (`7` instructions, `≤ 6` steps, `0` `.const`s):
sets `regTmp1 := if regs rLen = 0 then regs regBank else regs rPtr + regs regBank` and
`regTmp2 := if regs rOutR < regs regBankSz then regs rOutR + regs regBank else regs regBank`. -/
@[expose] def queryAddrPre {r_R r_A : ℕ}
    (rPtr rLen rOutR : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .copy regTmp1 regBank,
    .branch (.eq rLen regZero) (basePC + 3),
    .bin .add regTmp1 rPtr regBank,
    .copy regTmp2 regBank,
    .branch (.lt rOutR regBankSz) (basePC + 6),
    .jump (basePC + 7),
    .bin .add regTmp2 rOutR regBank ]

@[simp] theorem queryAddrPre_length {r_R r_A : ℕ}
    (rPtr rLen rOutR : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    (queryAddrPre rPtr rLen rOutR basePC).length = 7 := rfl

/-- Single capped query leaf (`4` instructions): checks `capReg cls ≠ 0` (else jumps to `abortPC`),
decrements `capReg cls`, executes `.query regTmp1 rLen regTmp2 rOutLen`, and jumps to `donePC`. -/
@[expose] def capLeafCode {r_R r_A : ℕ}
    (rLen rOutLen : Fin (linkRegs r_R r_A)) (cls : Fin 4) (abortPC donePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .branch (.eq (capReg cls) regZero) abortPC,
    .bin .sub (capReg cls) (capReg cls) regOne,
    .query regTmp1 rLen regTmp2 rOutLen,
    .jump donePC ]

@[simp] theorem capLeafCode_length {r_R r_A : ℕ}
    (rLen rOutLen : Fin (linkRegs r_R r_A)) (cls : Fin 4) (abortPC donePC : ℕ) :
    (capLeafCode rLen rOutLen cls abortPC donePC).length = 4 := rfl

/-- Per-class in-RAM query dispatcher (`queryDispatchLen mode` instructions at `dPC`), starting with
a 2-instruction `regs rLen ≤ min n_q (2 ^ w - 1)` guard for syntactic `AllQueriesFit n_q`. -/
@[expose] def queryDispatchCode {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (rLen rOutLen : Fin (linkRegs r_R r_A)) (abortPC dPC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  let lenGuard : RAMProgram (linkRegs r_R r_A) :=
    [ .const regTmp3 (min n_q (2 ^ w - 1)),
      .branch (.lt regTmp3 rLen) abortPC ]
  let bPC := dPC + 2
  lenGuard ++
  match mode with
  | .uncapped =>
      [.query regTmp1 rLen regTmp2 rOutLen]
  | .one =>
      capLeafCode rLen rOutLen 0 abortPC (dPC + 6)
  | .twoSum =>
      let donePC := dPC + 13
      [ .load regCur regTmp1,
        .bin .and regTmp3 regCur regOne,
        .branch (.eq regTmp3 regZero) (bPC + 7) ] ++
      capLeafCode rLen rOutLen 1 abortPC donePC ++
      capLeafCode rLen rOutLen 0 abortPC donePC
  | .threeRightSum =>
      let donePC := dPC + 20
      [ .load regCur regTmp1,
        .bin .and regTmp3 regCur regOne,
        .branch (.eq regTmp3 regZero) (bPC + 14),
        .const regTmp3 2,
        .bin .and regTmp3 regCur regTmp3,
        .branch (.eq regTmp3 regZero) (bPC + 10) ] ++
      capLeafCode rLen rOutLen 2 abortPC donePC ++
      capLeafCode rLen rOutLen 1 abortPC donePC ++
      capLeafCode rLen rOutLen 0 abortPC donePC
  | .fourSum2 =>
      let donePC := dPC + 27
      [ .load regCur regTmp1,
        .bin .and regTmp3 regCur regOne,
        .branch (.eq regTmp3 regZero) (bPC + 14),
        .const regTmp3 2,
        .bin .and regTmp3 regCur regTmp3,
        .branch (.eq regTmp3 regZero) (bPC + 10) ] ++
      capLeafCode rLen rOutLen 3 abortPC donePC ++
      capLeafCode rLen rOutLen 2 abortPC donePC ++
      [ .const regTmp3 2,
        .bin .and regTmp3 regCur regTmp3,
        .branch (.eq regTmp3 regZero) (bPC + 21) ] ++
      capLeafCode rLen rOutLen 1 abortPC donePC ++
      capLeafCode rLen rOutLen 0 abortPC donePC

@[simp] theorem queryDispatchCode_length {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (rLen rOutLen : Fin (linkRegs r_R r_A)) (abortPC dPC : ℕ) :
    (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC).length = queryDispatchLen mode := by
  cases mode <;> rfl

/-- Complete relocated `.query` block (`relocQueryLen mode` instructions at `basePC`). -/
@[expose] def relocQueryCode {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (rPtr rLen rOutR rOutLen : Fin (linkRegs r_R r_A)) (abortPC basePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  queryAddrPre rPtr rLen rOutR basePC ++
    queryDispatchCode w n_q mode rLen rOutLen abortPC (basePC + 7)

@[simp] theorem relocQueryCode_length {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (rPtr rLen rOutR rOutLen : Fin (linkRegs r_R r_A)) (abortPC basePC : ℕ) :
    (relocQueryCode w n_q mode rPtr rLen rOutR rOutLen abortPC basePC).length =
      relocQueryLen mode := by
  simp [relocQueryCode, relocQueryLen]

/-- Relocated `.halt ptr len` block (`5` instructions, `≤ 5` steps): stores bank-relocated
output pointer/length in `(regOutPtr, regOutLen)` and jumps to `exitPC`. -/
@[expose] def relocHaltCode {r_R r_A : ℕ} (ptr len : Fin r_R) (exitPC basePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .copy regOutPtr regBank,
    .branch (.eq (fR len) regZero) (basePC + 3),
    .bin .add regOutPtr (fR ptr) regBank,
    .copy regOutLen (fR len),
    .jump exitPC ]

@[simp] theorem relocHaltCode_length {r_R r_A : ℕ} (ptr len : Fin r_R) (exitPC basePC : ℕ) :
    (relocHaltCode (r_A := r_A) ptr len exitPC basePC).length = 5 := rfl

/-- Relocated instruction length of a single `R` instruction. -/
@[expose] def relocInstrLen {r_R : ℕ} (mode : CapMode) : RAMInstr r_R → ℕ
  | .load _ _ => 2
  | .store _ _ => 2
  | .query _ _ _ _ => relocQueryLen mode
  | .halt _ _ => 5
  | _ => 1

theorem relocInstrLen_pos {r_R : ℕ} (mode : CapMode) (instr : RAMInstr r_R) :
    1 ≤ relocInstrLen mode instr := by
  cases instr <;> (simp [relocInstrLen, relocQueryLen]; try omega)

theorem relocInstrLen_le {r_R : ℕ} (mode : CapMode) (instr : RAMInstr r_R) :
    relocInstrLen mode instr ≤ 34 := by
  cases instr <;> cases mode <;> simp [relocInstrLen, relocQueryLen, queryDispatchLen]

/-- Cumulative instruction offset of `p_R[pc]` inside `relocProg` (relative to `basePC`). -/
@[expose] def relocOff {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R) (pc : ℕ) : ℕ :=
  ((p_R.take pc).map (relocInstrLen mode)).sum

@[simp] theorem relocOff_zero {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R) :
    relocOff mode p_R 0 = 0 := rfl

theorem relocOff_succ_of_lt {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R) {pc : ℕ}
    (hpc : pc < p_R.length) :
    relocOff mode p_R (pc + 1) = relocOff mode p_R pc + relocInstrLen mode p_R[pc] := by
  unfold relocOff
  rw [List.take_succ_eq_append_getElem hpc, List.map_append, List.sum_append]
  simp

/-- Relocated jump/branch target (`basePC + relocOff mode p_R t` when `t < p_R.length`, else `abortPC`). -/
@[expose] def relocTarget {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC abortPC t : ℕ) : ℕ :=
  if t < p_R.length then basePC + relocOff mode p_R t else abortPC

/-- Relocate a single instruction of `R` at `curPC`. -/
@[expose] def relocInstr {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC curPC : ℕ) : RAMInstr r_R → RAMProgram (linkRegs r_R r_A)
  | .const d v => [.const (fR d) v]
  | .copy d s => [.copy (fR d) (fR s)]
  | .bin op d i j => [.bin op (fR d) (fR i) (fR j)]
  | .load d a => [.bin .add regTmp1 (fR a) regBank, .load (fR d) regTmp1]
  | .store a s => [.bin .add regTmp1 (fR a) regBank, .store regTmp1 (fR s)]
  | .jump t => [.jump (relocTarget mode p_R basePC abortPC t)]
  | .branch (.eq i j) t => [.branch (.eq (fR i) (fR j)) (relocTarget mode p_R basePC abortPC t)]
  | .branch (.lt i j) t => [.branch (.lt (fR i) (fR j)) (relocTarget mode p_R basePC abortPC t)]
  | .rand d s => [.rand (fR d) (fR s)]
  | .query ptr len outR outLen =>
      relocQueryCode w n_q mode (fR ptr) (fR len) (fR outR) (fR outLen) abortPC curPC
  | .macro id ptr len outR outLen => [.macro id (fR ptr) (fR len) (fR outR) (fR outLen)]
  | .halt ptr len => relocHaltCode ptr len exitPC curPC

@[simp] theorem relocInstr_length {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC curPC : ℕ) (instr : RAMInstr r_R) :
    (relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC instr).length =
      relocInstrLen mode instr := by
  cases instr with
  | branch cnd _ => cases cnd <;> rfl
  | query _ _ _ _ => simp [relocInstr, relocInstrLen]
  | _ => rfl

/-- Tail-recursive relocation loop starting at `curPC`. -/
@[expose] def relocProgAux {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC : ℕ) : ℕ → RAMProgram r_R → RAMProgram (linkRegs r_R r_A)
  | _, [] => []
  | curPC, instr :: rest =>
      let seg := relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC instr
      seg ++ relocProgAux w n_q mode p_R basePC exitPC abortPC (curPC + seg.length) rest

/-- Bank-relocated, query-capped, and query-length-guarded compilation of an entire `R` phase
program `p_R` at `basePC`. -/
@[expose] def relocProg {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  relocProgAux w n_q mode p_R basePC exitPC abortPC basePC p_R

private theorem relocProgAux_length {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC : ℕ) :
    ∀ (curPC : ℕ) (rem : RAMProgram r_R),
      (relocProgAux (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC rem).length =
        (rem.map (relocInstrLen mode)).sum
  | _, [] => rfl
  | curPC, instr :: rest => by
      simp [relocProgAux, relocProgAux_length w n_q mode p_R basePC exitPC abortPC _ rest]

theorem relocProg_length {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC : ℕ) :
    (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length =
      (p_R.map (relocInstrLen mode)).sum :=
  relocProgAux_length w n_q mode p_R basePC exitPC abortPC basePC p_R

theorem relocProg_length_eq_relocOff {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC : ℕ) :
    (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length =
      relocOff mode p_R p_R.length := by
  rw [relocProg_length, relocOff, List.take_length]

private theorem relocProgAux_progAt {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC : ℕ) {p_L : RAMProgram (linkRegs r_R r_A)} :
    ∀ (curPC : ℕ) (rem : RAMProgram r_R) (pc : ℕ) (hpc : pc < rem.length),
      ProgAt p_L curPC (relocProgAux w n_q mode p_R basePC exitPC abortPC curPC rem) →
      let off := ((rem.take pc).map (relocInstrLen mode)).sum
      ProgAt p_L (curPC + off)
        (relocInstr w n_q mode p_R basePC exitPC abortPC (curPC + off) rem[pc])
  | _, [], _, hpc, _ => by simp at hpc
  | curPC, instr :: rest, 0, _, hProg => by
      obtain ⟨hSeg, _⟩ := ProgAt.split_append hProg
      simpa using hSeg
  | curPC, instr :: rest, pc + 1, hpc, hProg => by
      obtain ⟨_, hRest⟩ := ProgAt.split_append hProg
      have hpc' : pc < rest.length := by simp at hpc; omega
      have ih := relocProgAux_progAt w n_q mode p_R basePC exitPC abortPC
        (curPC + (relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC instr).length)
        rest pc hpc' hRest
      dsimp only at ih ⊢
      have heq : curPC + (relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC instr).length +
          ((rest.take pc).map (relocInstrLen mode)).sum =
          curPC + (((instr :: rest).take (pc + 1)).map (relocInstrLen mode)).sum := by
        simp [relocInstr_length, Nat.add_assoc]
      rw [← heq]
      exact ih

theorem relocProg_progAt {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC exitPC abortPC : ℕ) {p_L : RAMProgram (linkRegs r_R r_A)}
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    {pc : ℕ} (hpc : pc < p_R.length) :
    ProgAt p_L (basePC + relocOff mode p_R pc)
      (relocInstr w n_q mode p_R basePC exitPC abortPC (basePC + relocOff mode p_R pc) p_R[pc]) :=
  relocProgAux_progAt w n_q mode p_R basePC exitPC abortPC basePC p_R pc hpc hProg

/-- Stage-1 / 1-stage boot header (`6` instructions at PC `0..5`): initializes `regZero := 0`,
`regOne := 1`, and `regCap0..3 := min cap_j (2 ^ w - 1)`. -/
@[expose] def constBootHeader {r_R r_A : ℕ} (w cap0 cap1 cap2 cap3 : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .const regZero 0,
    .const regOne 1,
    .const regCap0 (min cap0 (2 ^ w - 1)),
    .const regCap1 (min cap1 (2 ^ w - 1)),
    .const regCap2 (min cap2 (2 ^ w - 1)),
    .const regCap3 (min cap3 (2 ^ w - 1)) ]

@[simp] theorem constBootHeader_length {r_R r_A : ℕ} (w cap0 cap1 cap2 cap3 : ℕ) :
    (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3).length = 6 := rfl

theorem constBootHeader_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {cap0 cap1 cap2 cap3 : ℕ}
    (hw : 1 ≤ w)
    (hProg : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = 0) (htime : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = 6 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time = c.time + 6 ∧
      c'.data.regs regZero = 0 ∧
      c'.data.regs regOne = 1 ∧
      c'.data.regs regCap0 = min cap0 (2 ^ w - 1) ∧
      c'.data.regs regCap1 = min cap1 (2 ^ w - 1) ∧
      c'.data.regs regCap2 = min cap2 (2 ^ w - 1) ∧
      c'.data.regs regCap3 = min cap3 (2 ^ w - 1) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regZero, regOne, regCap0, regCap1, regCap2, regCap3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hFit1 : Fits w 1 := by unfold Fits; exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  let c₆ : RAMCfg (linkRegs r_R r_A) :=
    ⟨6, straightData (constBootHeader w cap0 cap1 cap2 cap3) c.data, c.time + 6, c.queries,
     straightTouched (constBootHeader w cap0 cap1 cap2 cap3) c.data c.touched⟩
  have hs : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₆ :=
    ramExec_straight (spec := spec) (w := w) (maxTime := maxTime)
      (is := constBootHeader w cap0 cap1 cap2 cap3) hProg hpc
      ⟨Nat.two_pow_pos w, hFit1, fits_min_two_pow_sub_one w cap0, fits_min_two_pow_sub_one w cap1,
       fits_min_two_pow_sub_one w cap2, fits_min_two_pow_sub_one w cap3, trivial⟩
      (by dsimp only [constBootHeader, List.length]; omega)
  refine ⟨c₆, hs, rfl, straightData_mem_of_no_store _ _ rfl, rfl, rfl, rfl,
    by simp [c₆, constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [c₆, constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [c₆, constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [c₆, constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [c₆, constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [c₆, constBootHeader, straightData, RAMData.set],
    fun rg hrg => straightData_regs_of_not_mem _ _ rg (by simpa [constBootHeader, straightWrittenRegs] using hrg)⟩

/-- Stage-2 boot header (`14` instructions at PC `0..13`): sets `regZero := 0`, `regOne := 1`, and
clamps `regCap0..3` to `≤ min cap_j (2 ^ w - 1)` (preserving valid Stage-1 remaining budgets while
enforcing `CfgQueryBudget` on arbitrary snapshots). -/
@[expose] def clampBootHeader {r_R r_A : ℕ} (w cap0 cap1 cap2 cap3 : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .const regZero 0,
    .const regOne 1 ] ++
  clampCapCode regCap0 regTmp1 (min cap0 (2 ^ w - 1)) 2 ++
  clampCapCode regCap1 regTmp1 (min cap1 (2 ^ w - 1)) 5 ++
  clampCapCode regCap2 regTmp1 (min cap2 (2 ^ w - 1)) 8 ++
  clampCapCode regCap3 regTmp1 (min cap3 (2 ^ w - 1)) 11

@[simp] theorem clampBootHeader_length {r_R r_A : ℕ} (w cap0 cap1 cap2 cap3 : ℕ) :
    (clampBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3).length = 14 := rfl

theorem clampBootHeader_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {cap0 cap1 cap2 cap3 : ℕ}
    (hw : 1 ≤ w)
    (hProg : ProgAt p 0 (clampBootHeader w cap0 cap1 cap2 cap3))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = 0) (htime : c.time + 14 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = 14 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 14 ∧
      c'.data.regs regZero = 0 ∧
      c'.data.regs regOne = 1 ∧
      c'.data.regs regCap0 = min (c.data.regs regCap0) (min cap0 (2 ^ w - 1)) ∧
      c'.data.regs regCap1 = min (c.data.regs regCap1) (min cap1 (2 ^ w - 1)) ∧
      c'.data.regs regCap2 = min (c.data.regs regCap2) (min cap2 (2 ^ w - 1)) ∧
      c'.data.regs regCap3 = min (c.data.regs regCap3) (min cap3 (2 ^ w - 1)) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regZero, regOne, regCap0, regCap1, regCap2, regCap3, regTmp1] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP0123, hP4⟩ := ProgAt.split_append hProg
  obtain ⟨hP012, hP3⟩ := ProgAt.split_append hP0123
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP012
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  have hFit1 : Fits w 1 := by unfold Fits; exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  let c₂ : RAMCfg (linkRegs r_R r_A) :=
    ⟨2, straightData [.const regZero 0, .const regOne 1] c.data, c.time + 2, c.queries,
     straightTouched [.const regZero 0, .const regOne 1] c.data c.touched⟩
  have hs01 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ :=
    ramExec_straight (spec := spec) (w := w) (maxTime := maxTime)
      (is := [.const regZero 0, .const regOne 1]) hP0 hpc ⟨Nat.two_pow_pos w, hFit1, trivial⟩ (by dsimp only [List.length]; omega)
  obtain ⟨c₃, hs2, hpc3, hmem3, hq3, htc3, ht3, hcap0, hrg3⟩ :=
    clampCapCode_exec (spec := spec) (w := w) (maxTime := maxTime) regCap0 regTmp1 (min cap0 (2 ^ w - 1)) 2
      (sysReg_ne (by decide)) (fits_min_two_pow_sub_one w cap0) (by simpa using hP1) c₂ rfl (by dsimp [c₂]; omega)
  obtain ⟨c₄, hs3, hpc4, hmem4, hq4, htc4, ht4, hcap1, hrg4⟩ :=
    clampCapCode_exec (spec := spec) (w := w) (maxTime := maxTime) regCap1 regTmp1 (min cap1 (2 ^ w - 1)) 5
      (sysReg_ne (by decide)) (fits_min_two_pow_sub_one w cap1) (by simpa using hP2) c₃ hpc3 (by dsimp [c₂] at ht3; omega)
  obtain ⟨c₅, hs4, hpc5, hmem5, hq5, htc5, ht5, hcap2, hrg5⟩ :=
    clampCapCode_exec (spec := spec) (w := w) (maxTime := maxTime) regCap2 regTmp1 (min cap2 (2 ^ w - 1)) 8
      (sysReg_ne (by decide)) (fits_min_two_pow_sub_one w cap2) (by simpa using hP3) c₄ hpc4 (by dsimp [c₂] at ht3; omega)
  obtain ⟨c₆, hs5, hpc6, hmem6, hq6, htc6, ht6, hcap3, hrg6⟩ :=
    clampCapCode_exec (spec := spec) (w := w) (maxTime := maxTime) regCap3 regTmp1 (min cap3 (2 ^ w - 1)) 11
      (sysReg_ne (by decide)) (fits_min_two_pow_sub_one w cap3) (by simpa using hP4) c₅ hpc5 (by dsimp [c₂] at ht3; omega)
  refine ⟨c₆, hs01.trans (hs2.trans (hs3.trans (hs4.trans hs5))), hpc6,
    by rw [hmem6, hmem5, hmem4, hmem3]; exact straightData_mem_of_no_store _ _ rfl, by rw [hq6, hq5, hq4, hq3], by rw [htc6, htc5, htc4, htc3]; rfl,
    by dsimp [c₂] at ht3; omega,
    by rw [hrg6 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hrg5 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)),
           hrg4 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hrg3 _ (sysReg_ne (by decide)) (sysReg_ne (by decide))]
       simp [c₂, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by rw [hrg6 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hrg5 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)),
           hrg4 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hrg3 _ (sysReg_ne (by decide)) (sysReg_ne (by decide))]
       simp [c₂, straightData, RAMData.set],
    by rw [hrg6 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hrg5 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)),
           hrg4 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hcap0]; simp [c₂, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by rw [hrg6 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hrg5 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)),
           hcap1, hrg3 _ (sysReg_ne (by decide)) (sysReg_ne (by decide))]; simp [c₂, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by rw [hrg6 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hcap2,
           hrg4 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hrg3 _ (sysReg_ne (by decide)) (sysReg_ne (by decide))]
       simp [c₂, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by rw [hcap3, hrg5 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)),
           hrg4 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)), hrg3 _ (sysReg_ne (by decide)) (sysReg_ne (by decide))]
       simp [c₂, straightData, RAMData.set, sysReg, Fin.ext_iff],
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨h0, h1, h2, h3, h4, h5, h6⟩
      rw [hrg6 rg h5 h6, hrg5 rg h4 h6, hrg4 rg h3 h6, hrg3 rg h2 h6]
      exact straightData_regs_of_not_mem _ _ rg (by simp [straightWrittenRegs, h0, h1])⟩

/-! ### Step-inversion helper & `WellFormedCapProg` -/

private def evalCond {r : ℕ} : RAMCond r → (Fin r → ℕ) → Bool
  | .eq i j, regs => decide (regs i = regs j)
  | .lt i j, regs => decide (regs i < regs j)

private theorem next_of_ramStepWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c))
    (hp : p[c.pc]? = some instr) :
    match instr with
    | .const d v => Fits w v ∧ c'.pc = c.pc + 1 ∧ c'.data = c.data.set d v
    | .copy d s => c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (c.data.regs s)
    | .bin op d i j =>
        Fits w (op.eval (c.data.regs i) (c.data.regs j)) ∧
        c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (op.eval (c.data.regs i) (c.data.regs j))
    | .load d a =>
        c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (c.data.mem (c.data.regs a))
    | .store a s =>
        c'.pc = c.pc + 1 ∧ c'.data.regs = c.data.regs ∧
        c'.data.mem = Function.update c.data.mem (c.data.regs a) (c.data.regs s)
    | .jump t => c'.pc = t ∧ c'.data = c.data
    | .branch cnd t =>
        c'.pc = (if evalCond cnd c.data.regs then t else c.pc + 1) ∧ c'.data = c.data
    | .rand d _ => ∃ v, Fits w v ∧ c'.pc = c.pc + 1 ∧ c'.data = c.data.set d v
    | .query ptr len _ outLen =>
        ∃ q rem nBits m',
          BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) ∧
          c'.pc = c.pc + 1 ∧
          c'.data = ⟨Function.update c.data.regs outLen nBits, m'⟩
    | .macro _ _ _ _ _ => False
    | .halt _ _ => False := by
  unfold ramStepWithin at hst; simp only [hp] at hst
  split_ifs at hst with hpre
  · rw [mem_support_bind_iff] at hst; obtain ⟨s, hs0, hs1⟩ := hst
    unfold ramStep at hs0; rw [hp] at hs0
    have hNextEq : ∀ x : RAMCfg r, s = RAMStep.next x → c' = x := fun x hx => by
      subst hx; dsimp only at hs1; split_ifs at hs1 <;> simp at hs1; cases hs1; rfl
    have hNotFail : s ≠ RAMStep.fault := fun h => by subst h; simp at hs1
    have hNotHalt : ∀ bs c'', s ≠ RAMStep.halt bs c'' := fun bs c'' h => by
      subst h; dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
    cases instr with
    | const d v =>
        dsimp only at hs0 ⊢; split_ifs at hs0 with hF
        · cases hNextEq _ (by simpa using hs0); exact ⟨hF, rfl, rfl⟩
        · exact absurd (by simpa using hs0) hNotFail
    | copy d src => cases hNextEq _ (by simpa using hs0); exact ⟨rfl, rfl⟩
    | bin op d i j =>
        dsimp only at hs0 ⊢; split_ifs at hs0 with hF
        · cases hNextEq _ (by simpa using hs0); exact ⟨hF, rfl, rfl⟩
        · exact absurd (by simpa using hs0) hNotFail
    | load d a => cases hNextEq _ (by simpa using hs0); exact ⟨rfl, rfl⟩
    | store a src => cases hNextEq _ (by simpa using hs0); exact ⟨rfl, rfl, rfl⟩
    | jump t => cases hNextEq _ (by simpa using hs0); exact ⟨rfl, rfl⟩
    | branch cnd t =>
        cases cnd <;> { dsimp only [evalCond] at hs0 ⊢; split_ifs at hs0 with hcnd <;>
          (cases hNextEq _ (by simpa using hs0); exact ⟨by simp [hcnd], rfl⟩) }
    | rand d src =>
        dsimp only at hs0 ⊢; rw [mem_support_bind_iff] at hs0; obtain ⟨v, -, hv⟩ := hs0
        split_ifs at hv with hF
        · cases hNextEq _ (by simpa using hv); exact ⟨v.val, hF, rfl, rfl⟩
        · exact absurd (by simpa using hv) hNotFail
    | query ptr len outR outLen =>
        dsimp only at hs0 ⊢; split_ifs at hs0 with hFA
        · cases hDec : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
          | none => rw [hDec] at hs0; exact absurd (by simpa using hs0) hNotFail
          | some qr =>
              rw [hDec, mem_support_bind_iff] at hs0; obtain ⟨ans, -, hans⟩ := hs0
              split_ifs at hans with hFO
              · cases hNextEq _ (by simpa using hans); exact ⟨qr.1, qr.2, _, _, by simp, rfl, rfl⟩
              · exact absurd (by simpa using hans) hNotFail
        · exact absurd (by simpa using hs0) hNotFail
    | «macro» _ _ _ _ _ =>
        dsimp only at hs0; split_ifs at hs0 <;> exact absurd (by simpa [RAMMacros.none] using hs0) hNotFail
    | halt _ _ =>
        dsimp only at hs0; split_ifs at hs0 with hH
        · exact absurd (by simpa using hs0) (hNotHalt _ _)
        · exact absurd (by simpa using hs0) hNotFail
  · simp at hst

/-- Abstract boot-prefix contract on `[0, bootDonePC)` establishing `regZero = 0`, `regOne = 1`,
and `regs (capReg cls) ≤ capVal` at exit `pc = bootDonePC`. -/
structure BootPrefixOK {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w maxTime : ℕ) (p : RAMProgram (linkRegs r_R r_A))
    (cls : Fin 4) (capVal bootDonePC : ℕ)
    (BootInv : RAMCfg (linkRegs r_R r_A) → Prop) : Prop where
  bootDone_pos : 0 < bootDonePC
  init_inv : ∀ c : RAMCfg (linkRegs r_R r_A), c.pc = 0 → BootInv c
  no_query : ∀ pc < bootDonePC, ∀ ptr len o ol, p[pc]? ≠ some (.query ptr len o ol)
  step_boot :
    ∀ {c c' : RAMCfg (linkRegs r_R r_A)},
      c.pc < bootDonePC → BootInv c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      (c'.pc < bootDonePC ∧ BootInv c') ∨
      (c'.pc = bootDonePC ∧
       c'.data.regs regZero = 0 ∧
       c'.data.regs regOne = 1 ∧
       c'.data.regs (capReg cls) ≤ capVal)

/-- Boot invariant used by `bootPrefixOK_const`. -/
@[expose] def ConstBootInv {r_R r_A : ℕ} (cls : Fin 4) (capVal : ℕ)
    (c : RAMCfg (linkRegs r_R r_A)) : Prop :=
  (1 ≤ c.pc → c.data.regs regZero = 0) ∧
  (2 ≤ c.pc → c.data.regs regOne = 1) ∧
  (3 + cls.val ≤ c.pc → c.data.regs (capReg cls) ≤ capVal)

theorem bootPrefixOK_const {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w maxTime : ℕ) (p : RAMProgram (linkRegs r_R r_A))
    (caps : Fin 4 → ℕ) (cls : Fin 4)
    (hProg : ProgAt p 0 (constBootHeader w (caps 0) (caps 1) (caps 2) (caps 3))) :
    BootPrefixOK spec w maxTime p cls (caps cls) 6 (ConstBootInv cls (caps cls)) where
  bootDone_pos := by decide
  init_inv c hpc := ⟨by omega, by omega, by omega⟩
  no_query pc hpc ptr len o ol hp := by
    have hAt := hProg pc (by simp; exact hpc); rw [Nat.zero_add] at hAt
    rcases pc with _ | _ | _ | _ | _ | _ | pc'
    any_goals (simp [constBootHeader] at hAt; rw [hp] at hAt; cases hAt)
    omega
  step_boot {c c'} hpc hInv hst := by
    have hAt := hProg c.pc (by simp; exact hpc); rw [Nat.zero_add] at hAt
    have stepCap (j : Fin 4) (hpcj : c.pc = 2 + j.val)
        (hp : p[c.pc]? = some (.const (capReg j) (min (caps j) (2 ^ w - 1)))) :
        c'.pc = 3 + j.val ∧ c'.data.regs regZero = 0 ∧ c'.data.regs regOne = 1 ∧
        (3 + cls.val ≤ c'.pc → c'.data.regs (capReg cls) ≤ caps cls) := by
      obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
      refine ⟨by omega,
        by simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys j (k := 0) (by decide) (by decide) (by decide) (by decide)).symm, hInv.1 (by omega)],
        by simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys j (k := 1) (by decide) (by decide) (by decide) (by decide)).symm, hInv.2.1 (by omega)],
        fun hle => ?_⟩
      by_cases hj : cls = j
      · subst hj; simp [hd', RAMData.set]
      · simp only [hd', RAMData.set, Function.update_of_ne (fun h => hj (capReg_injective h))]
        exact hInv.2.2 (by have : cls.val ≠ j.val := fun h => hj (Fin.ext h); omega)
    rcases hpc_eq : c.pc with _ | _ | _ | _ | _ | _ | pc'
    · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by simpa [hpc_eq, constBootHeader] using hAt)
      exact Or.inl ⟨by omega, fun _ => by simp [hd', RAMData.set], by omega, by omega⟩
    · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by simpa [hpc_eq, constBootHeader] using hAt)
      exact Or.inl ⟨by omega,
        fun _ => by simp [hd', RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOne), hInv.1 (by omega)],
        fun _ => by simp [hd', RAMData.set], by omega⟩
    · obtain ⟨hpc', hz', ho', hc'⟩ := stepCap 0 hpc_eq (by simpa [hpc_eq, constBootHeader, capReg] using hAt)
      exact Or.inl ⟨by omega, fun _ => hz', fun _ => ho', hc'⟩
    · obtain ⟨hpc', hz', ho', hc'⟩ := stepCap 1 hpc_eq (by simpa [hpc_eq, constBootHeader, capReg] using hAt)
      exact Or.inl ⟨by omega, fun _ => hz', fun _ => ho', hc'⟩
    · obtain ⟨hpc', hz', ho', hc'⟩ := stepCap 2 hpc_eq (by simpa [hpc_eq, constBootHeader, capReg] using hAt)
      exact Or.inl ⟨by omega, fun _ => hz', fun _ => ho', hc'⟩
    · obtain ⟨hpc', hz', ho', hc'⟩ := stepCap 3 hpc_eq (by simpa [hpc_eq, constBootHeader, capReg] using hAt)
      exact Or.inr ⟨by omega, hz', ho', hc' (by have := cls.isLt; omega)⟩
    · omega

/-- Boot invariant used by `bootPrefixOK_clamp`. -/
@[expose] def ClampBootInv {r_R r_A : ℕ} (cls : Fin 4) (capVal : ℕ)
    (c : RAMCfg (linkRegs r_R r_A)) : Prop :=
  (1 ≤ c.pc → c.data.regs regZero = 0) ∧
  (2 ≤ c.pc → c.data.regs regOne = 1) ∧
  ((c.pc = 2 + 3 * cls.val + 1 ∨ c.pc = 2 + 3 * cls.val + 2) → c.data.regs regTmp1 ≤ capVal) ∧
  (2 + 3 * (cls.val + 1) ≤ c.pc → c.data.regs (capReg cls) ≤ capVal)

private theorem clampBoot_group_step {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {j cls : Fin 4} {capJ capVal : ℕ} {c c' : RAMCfg (linkRegs r_R r_A)}
    (hSub : ProgAt p (2 + 3 * j.val) (clampCapCode (capReg j) regTmp1 (min capJ (2 ^ w - 1)) (2 + 3 * j.val)))
    (heq : j = cls → capJ = capVal)
    (hRange : 2 + 3 * j.val ≤ c.pc ∧ c.pc < 2 + 3 * (j.val + 1))
    (hInv : ClampBootInv cls capVal c)
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    (c'.pc = 2 + 3 * j.val + 1 ∨ c'.pc = 2 + 3 * j.val + 2 ∨ c'.pc = 2 + 3 * (j.val + 1)) ∧
    c'.data.regs regZero = 0 ∧
    c'.data.regs regOne = 1 ∧
    ((c'.pc = 2 + 3 * cls.val + 1 ∨ c'.pc = 2 + 3 * cls.val + 2) → c'.data.regs regTmp1 ≤ capVal) ∧
    (2 + 3 * (cls.val + 1) ≤ c'.pc → c'.data.regs (capReg cls) ≤ capVal) := by
  have hz : c.data.regs regZero = 0 := hInv.1 (by omega)
  have ho : c.data.regs regOne = 1 := hInv.2.1 (by omega)
  have hNeZ_tmp : regZero ≠ (regTmp1 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hNeO_tmp : regOne ≠ (regTmp1 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hNeZ_cap : regZero ≠ (capReg j : Fin (linkRegs r_R r_A)) :=
    (capReg_ne_sys j (by decide) (by decide) (by decide) (by decide)).symm
  have hNeO_cap : regOne ≠ (capReg j : Fin (linkRegs r_R r_A)) :=
    (capReg_ne_sys j (by decide) (by decide) (by decide) (by decide)).symm
  have hNeCap_tmp : capReg cls ≠ (regTmp1 : Fin (linkRegs r_R r_A)) :=
    capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u, hu, hpc_u⟩ : ∃ u < 3, c.pc = 2 + 3 * j.val + u := ⟨c.pc - (2 + 3 * j.val), by omega, by omega⟩
  rcases u with _ | _ | _ | _
  · have hp : p[c.pc]? = some (.const regTmp1 (min capJ (2 ^ w - 1))) := by
      rw [hpc_u]; simpa [clampCapCode] using hSub 0 (by simp)
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    refine ⟨Or.inl (by omega), ?_, ?_, ?_, ?_⟩
    · simp [hd', RAMData.set, Function.update_of_ne hNeZ_tmp, hz]
    · simp [hd', RAMData.set, Function.update_of_ne hNeO_tmp, ho]
    · intro hpc_cls
      have hjv : j.val = cls.val := by omega
      have hcap := heq (Fin.ext hjv)
      simp [hd', RAMData.set, hcap]
    · intro hle
      simp [hd', RAMData.set, Function.update_of_ne hNeCap_tmp]
      exact hInv.2.2.2 (by omega)
  · have hp : p[c.pc]? = some (.branch (.lt (capReg j) regTmp1) (2 + 3 * j.val + 3)) := by
      rw [hpc_u]; simpa [clampCapCode] using hSub 1 (by simp)
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    have hpc'' : c'.pc = if c.data.regs (capReg j) < c.data.regs regTmp1 then
        2 + 3 * j.val + 3 else c.pc + 1 := by
      simpa [evalCond] using hpc'
    by_cases hlt : c.data.regs (capReg j) < c.data.regs regTmp1
    · rw [ite_eq_left_iff.2 fun h => absurd hlt h] at hpc''
      refine ⟨Or.inr (Or.inr (by omega)), by simp [hd', hz], by simp [hd', ho],
        fun h => by omega, fun hle => ?_⟩
      rw [hd']
      by_cases hj : j = cls
      · subst hj
        have htmp := hInv.2.2.1 (Or.inl hpc_u)
        omega
      · have hjv : j.val ≠ cls.val := fun h => hj (Fin.ext h)
        exact hInv.2.2.2 (by omega)
    · rw [ite_eq_right_iff.2 fun h => absurd h hlt] at hpc''
      refine ⟨Or.inr (Or.inl (by omega)), by simp [hd', hz], by simp [hd', ho],
        fun h => ?_, fun hle => ?_⟩
      · rw [hd']
        have hjv : j.val = cls.val := by omega
        exact hInv.2.2.1 (Or.inl (by omega))
      · rw [hd']
        exact hInv.2.2.2 (by omega)
  · have hp : p[c.pc]? = some (.copy (capReg j) regTmp1) := by
      rw [hpc_u]; simpa [clampCapCode] using hSub 2 (by simp)
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    refine ⟨Or.inr (Or.inr (by omega)),
      by simp [hd', RAMData.set, Function.update_of_ne hNeZ_cap, hz],
      by simp [hd', RAMData.set, Function.update_of_ne hNeO_cap, ho],
      fun h => by omega, fun hle => ?_⟩
    by_cases hj : j = cls
    · subst hj
      simp [hd', RAMData.set, hInv.2.2.1 (Or.inr hpc_u)]
    · have hne_cap : capReg cls ≠ (capReg j : Fin (linkRegs r_R r_A)) :=
        fun h => hj (capReg_injective h.symm)
      have hjv : j.val ≠ cls.val := fun h => hj (Fin.ext h)
      simp [hd', RAMData.set, Function.update_of_ne hne_cap]
      exact hInv.2.2.2 (by omega)
  · omega

theorem bootPrefixOK_clamp {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w maxTime : ℕ) (p : RAMProgram (linkRegs r_R r_A))
    (caps : Fin 4 → ℕ) (cls : Fin 4)
    (hProg : ProgAt p 0 (clampBootHeader w (caps 0) (caps 1) (caps 2) (caps 3))) :
    BootPrefixOK spec w maxTime p cls (caps cls) 14 (ClampBootInv cls (caps cls)) where
  bootDone_pos := by decide
  init_inv c hpc := ⟨by omega, by omega, by omega, by omega⟩
  no_query pc hpc ptr len o ol hp := by
    have hAt := hProg pc (by simp; exact hpc)
    rw [Nat.zero_add] at hAt
    rcases pc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | pc'
    any_goals (simp [clampBootHeader, clampCapCode] at hAt; rw [hp] at hAt; cases hAt)
    omega
  step_boot {c c'} hpc hInv hst := by
    obtain ⟨hP0123, hP4⟩ := ProgAt.split_append hProg
    obtain ⟨hP012, hP3⟩ := ProgAt.split_append hP0123
    obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP012
    obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
    have stepGrp (j : Fin 4) (hSub : ProgAt p (2 + 3 * j.val)
        (clampCapCode (capReg j) regTmp1 (min (caps j) (2 ^ w - 1)) (2 + 3 * j.val)))
        (hR : 2 + 3 * j.val ≤ c.pc ∧ c.pc < 2 + 3 * (j.val + 1)) :=
      clampBoot_group_step (j := j) (cls := cls) (capJ := caps j) (capVal := caps cls)
        hSub (fun h => by rw [← h]) hR hInv hst
    by_cases hc0 : c.pc = 0
    · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hc0]; simpa using hP0 0 (by simp))
      exact Or.inl ⟨by omega, fun _ => by simp [hd', RAMData.set], by omega, by omega, by omega⟩
    · by_cases hc1 : c.pc = 1
      · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hc1]; simpa using hP0 1 (by simp))
        exact Or.inl ⟨by omega,
          fun _ => by simp [hd', RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOne), hInv.1 (by omega)],
          fun _ => by simp [hd', RAMData.set], by omega, by omega⟩
      · by_cases hg0 : c.pc < 5
        · obtain ⟨hpc', hz', ho', ht', hc'⟩ := stepGrp 0 (by simpa [capReg] using hP1) ⟨by omega, hg0⟩
          exact Or.inl ⟨by rcases hpc' with h | h | h <;> omega, fun _ => hz', fun _ => ho', ht', hc'⟩
        · by_cases hg1 : c.pc < 8
          · obtain ⟨hpc', hz', ho', ht', hc'⟩ := stepGrp 1 (by simpa [capReg] using hP2) ⟨by omega, hg1⟩
            exact Or.inl ⟨by rcases hpc' with h | h | h <;> omega, fun _ => hz', fun _ => ho', ht', hc'⟩
          · by_cases hg2 : c.pc < 11
            · obtain ⟨hpc', hz', ho', ht', hc'⟩ := stepGrp 2 (by simpa [capReg] using hP3) ⟨by omega, hg2⟩
              exact Or.inl ⟨by rcases hpc' with h | h | h <;> omega, fun _ => hz', fun _ => ho', ht', hc'⟩
            · obtain ⟨hpc', hz', ho', ht', hc'⟩ := stepGrp 3 (by simpa [capReg] using hP4) ⟨by omega, hpc⟩
              rcases hpc' with h | h | h
              · exact Or.inl ⟨by omega, fun _ => hz', fun _ => ho', ht', hc'⟩
              · exact Or.inl ⟨by omega, fun _ => hz', fun _ => ho', ht', hc'⟩
              · exact Or.inr ⟨by simpa using h, hz', ho', hc' (by have := cls.isLt; omega)⟩

/-- Protected registers for `WellFormedCapProg` (`regZero`, `regOne`, `regCap0..3`). -/
@[expose] def isProtectedCapReg {r_R r_A : ℕ} (rg : Fin (linkRegs r_R r_A)) : Bool :=
  decide (rg = regZero ∨ rg = regOne ∨ rg = regCap0 ∨ rg = regCap1 ∨ rg = regCap2 ∨ rg = regCap3)

theorem not_isProtectedCapReg_fR {r_R r_A : ℕ} (i : Fin r_R) :
    isProtectedCapReg (fR (r_A := r_A) i) = false := by
  simp [isProtectedCapReg, sysReg, fR, Fin.ext_iff]; omega

theorem not_isProtectedCapReg_fA {r_R r_A : ℕ} (j : Fin r_A) :
    isProtectedCapReg (fA (r_R := r_R) j) = false := by
  simp [isProtectedCapReg, sysReg, fA, Fin.ext_iff]; omega

theorem not_isProtectedCapReg_sys {r_R r_A k : ℕ} {hk : k < 22}
    (h0 : k ≠ 0) (h1 : k ≠ 1) (h6 : k ≠ 6) (h7 : k ≠ 7) (h8 : k ≠ 8) (h9 : k ≠ 9) :
    isProtectedCapReg (sysReg (r_R := r_R) (r_A := r_A) k hk) = false := by
  simp [isProtectedCapReg, sysReg, Fin.ext_iff]; omega

/-- A jump/branch target `t` is valid if `bootDonePC ≤ t` and `t` never lands strictly inside any
`queryDispatchCode` block `(dPC, dPC + dLen)`. -/
@[expose] def ValidCapTarget (bootDonePC dLen : ℕ) (dPCs : List ℕ) (t : ℕ) : Prop :=
  bootDonePC ≤ t ∧ ∀ dPC ∈ dPCs, ¬ (dPC < t ∧ t < dPC + dLen)

/-- An instruction outside `[0, bootDonePC)` and outside all `[dPC, dPC + dLen)` is cap-inert if it
is not `.query`, does not write any protected cap register, and only jumps/branches to valid targets. -/
@[expose] def CapInertInstr {r_R r_A : ℕ} (bootDonePC dLen : ℕ) (dPCs : List ℕ) :
    RAMInstr (linkRegs r_R r_A) → Prop
  | .const d _ => isProtectedCapReg d = false
  | .copy d _ => isProtectedCapReg d = false
  | .bin _ d _ _ => isProtectedCapReg d = false
  | .load d _ => isProtectedCapReg d = false
  | .store _ _ => True
  | .jump t => ValidCapTarget bootDonePC dLen dPCs t
  | .branch _ t => ValidCapTarget bootDonePC dLen dPCs t
  | .rand d _ => isProtectedCapReg d = false
  | .query _ _ _ _ => False
  | .macro _ _ _ _ _ => True
  | .halt _ _ => True

/-! ### `DecodeEncodeLenLe` and canonical `BitCodec` instances -/

/-- Every successful `BitCodec.decode bs = some (x, rem)` consumes at least
`(BitCodec.encode x).length` bits (`(BitCodec.encode x).length + rem.length ≤ bs.length`). -/
@[expose] def DecodeEncodeLenLe (α : Type) [BitCodec α] : Prop :=
  ∀ {bs rem : List Bool} {x : α},
    BitCodec.decode bs = some (x, rem) →
    (BitCodec.encode x).length + rem.length ≤ bs.length

theorem decodeEncodeLenLe_unit : DecodeEncodeLenLe Unit := by
  intro bs rem x h
  cases x
  change some ((), bs) = some ((), rem) at h
  injection h with h'; injection h' with _ hrem
  subst hrem
  simp [BitCodec.encode]

theorem decodeEncodeLenLe_bool : DecodeEncodeLenLe Bool := by
  intro bs rem x h
  rcases bs with _ | ⟨b, tl⟩
  · simp [BitCodec.decode] at h
  · change some (b, tl) = some (x, rem) at h
    injection h with h'; injection h' with hx hrem
    subst hx; subst hrem
    simp [BitCodec.encode]; omega

private theorem decodeFramedBits_len :
    ∀ {bs rem bits : List Bool},
      MainSecurity.instBitCodecNat.decodeFramedBits bs = some (bits, rem) →
      2 * bits.length + 2 + rem.length = bs.length
  | [], _, _, h => by simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
  | [b], _, _, h => by cases b <;> simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
  | false :: false :: rest, rem, bits, h => by
      simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
      rcases h with ⟨rfl, rfl⟩; simp; omega
  | false :: true :: rest, _, _, h => by
      simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
  | true :: b :: rest, rem, bits, h => by
      simp only [MainSecurity.instBitCodecNat.decodeFramedBits, Option.map_eq_some_iff] at h
      obtain ⟨⟨acc, tail⟩, hsub, heq⟩ := h
      cases heq
      have ih := decodeFramedBits_len hsub
      simp at ih ⊢; omega

private theorem flatMap_two_bits_length (l : List Bool) :
    (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

theorem decodeEncodeLenLe_nat : DecodeEncodeLenLe ℕ := by
  intro bs rem x h
  simp only [BitCodec.decode, Option.map_eq_some_iff] at h
  obtain ⟨⟨bits, tail⟩, hfr, heq⟩ := h
  cases heq
  have hlen := decodeFramedBits_len hfr
  have hlt := bitsToNat_lt_two_pow bits
  have hnb := natToBits_length_le bits.length (bitsToNat bits) hlt
  change ((natToBits (bitsToNat bits)).flatMap (fun b => [true, b]) ++ [false, false]).length +
      tail.length ≤ bs.length
  rw [List.length_append, flatMap_two_bits_length]
  simp at hlen ⊢; omega

theorem decodeEncodeLenLe_fin (n : ℕ) : DecodeEncodeLenLe (Fin n) := by
  intro bs rem x h
  change (match BitCodec.decode (α := ℕ) bs with
    | some (v, rest) => if h : v < n then some (⟨v, h⟩, rest) else none
    | none => none) = some (x, rem) at h
  rcases hd : BitCodec.decode (α := ℕ) bs with _ | ⟨v, tail⟩
  · rw [hd] at h; simp at h
  · rw [hd] at h; dsimp only at h
    split_ifs at h with hv
    simp at h; rcases h with ⟨rfl, rfl⟩
    exact decodeEncodeLenLe_nat hd

theorem decodeEncodeLenLe_bitVec (w : ℕ) : DecodeEncodeLenLe (BitVec w) := by
  intro bs rem x h
  simp only [BitCodec.decode] at h
  split_ifs at h with hlt
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  simp [BitCodec.encode, List.length_drop]
  omega

theorem decodeEncodeLenLe_uint8 : DecodeEncodeLenLe UInt8 := by
  intro bs rem x h
  change (Option.map (fun (v, rest) => (UInt8.ofBitVec v, rest))
    (BitCodec.decode (α := BitVec 8) bs)) = some (x, rem) at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨bv, tail⟩, hbv, heq⟩ := h
  cases heq
  simpa [BitCodec.encode] using decodeEncodeLenLe_bitVec 8 hbv

theorem decodeEncodeLenLe_option {α : Type} [BitCodec α] (hα : DecodeEncodeLenLe α) :
    DecodeEncodeLenLe (Option α) := by
  intro bs rem x h
  rcases bs with _ | ⟨b, rest⟩
  · simp [BitCodec.decode] at h
  · cases b
    · simp [BitCodec.decode] at h
      rcases h with ⟨rfl, rfl⟩
      simp [BitCodec.encode]; omega
    · change (Option.map (fun (v, tail) => (some v, tail)) (BitCodec.decode (α := α) rest)) =
        some (x, rem) at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨v, tail⟩, hv, heq⟩ := h
      cases heq
      have := hα hv
      simp [BitCodec.encode]; omega

theorem decodeEncodeLenLe_prod {α β : Type} [BitCodec α] [BitCodec β]
    (hα : DecodeEncodeLenLe α) (hβ : DecodeEncodeLenLe β) :
    DecodeEncodeLenLe (α × β) := by
  intro bs rem x h
  change (do
    let (a, r1) ← BitCodec.decode (α := α) bs
    let (b, r2) ← BitCodec.decode (α := β) r1
    some ((a, b), r2)) = some (x, rem) at h
  rcases ha : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩
  · rw [ha] at h; simp at h
  · rw [ha] at h; dsimp only [ Bind.bind, Option.bind ] at h
    rcases hb : BitCodec.decode (α := β) r1 with _ | ⟨b, r2⟩
    · rw [hb] at h; simp at h
    · rw [hb] at h; simp at h
      rcases h with ⟨rfl, rfl⟩
      have h1 := hα ha
      have h2 := hβ hb
      simp [BitCodec.encode]; omega

theorem decodeEncodeLenLe_sum {α β : Type} [BitCodec α] [BitCodec β]
    (hα : DecodeEncodeLenLe α) (hβ : DecodeEncodeLenLe β) :
    DecodeEncodeLenLe (α ⊕ β) := by
  intro bs rem x h
  obtain ⟨rest, hbs, hSub⟩ := decode_sum_head h
  subst hbs
  cases x with
  | inl a =>
      have := hα hSub
      simp [BitCodec.encode]; omega
  | inr b =>
      have := hβ hSub
      simp [BitCodec.encode]; omega

private theorem decodeList_lenLe {α : Type} [BitCodec α] (hα : DecodeEncodeLenLe α) :
    ∀ (fuel : ℕ) {bs rem : List Bool} {xs : List α},
      MainSecurity.instBitCodecList.decodeList fuel bs = some (xs, rem) →
      (MainSecurity.instBitCodecList.encodeList xs).length + rem.length ≤ bs.length
  | 0, _, _, _, h => by simp [MainSecurity.instBitCodecList.decodeList] at h
  | _ + 1, [], _, _, h => by simp [MainSecurity.instBitCodecList.decodeList] at h
  | _ + 1, false :: rest, rem, xs, h => by
      simp [MainSecurity.instBitCodecList.decodeList] at h
      rcases h with ⟨rfl, rfl⟩
      simp [MainSecurity.instBitCodecList.encodeList]; omega
  | fuel + 1, true :: rest, rem, xs, h => by
      rw [MainSecurity.instBitCodecList.decodeList] at h
      rcases hx : BitCodec.decode (α := α) rest with _ | ⟨x, r1⟩
      · rw [hx] at h; simp at h
      · rw [hx] at h; dsimp only [Bind.bind, Option.bind] at h
        rcases hxs : MainSecurity.instBitCodecList.decodeList (α := α) fuel r1 with _ | ⟨tl, r2⟩
        · rw [hxs] at h; simp at h
        · rw [hxs] at h; simp at h
          rcases h with ⟨rfl, rfl⟩
          have h1 := hα hx
          have h2 := decodeList_lenLe hα fuel hxs
          simp [MainSecurity.instBitCodecList.encodeList]; omega

theorem decodeEncodeLenLe_list {α : Type} [BitCodec α] (hα : DecodeEncodeLenLe α) :
    DecodeEncodeLenLe (List α) :=
  fun h => decodeList_lenLe hα _ h

theorem decodeEncodeLenLe_of_via {α β : Type} [BitCodec α] (f : β → α) (g : α → β)
    (hgf : ∀ x, f (g x) = x) (hα : DecodeEncodeLenLe α) :
    @DecodeEncodeLenLe β
      { encode := fun b => BitCodec.encode (f b)
        decode := fun bs => (BitCodec.decode (α := α) bs).map fun (a, r) => (g a, r) } := by
  let _ : BitCodec β :=
    { encode := fun b => BitCodec.encode (f b)
      decode := fun bs => (BitCodec.decode (α := α) bs).map fun (a, r) => (g a, r) }
  intro bs rem x h
  change ((BitCodec.decode (α := α) bs).map fun (a, r) => (g a, r)) = some (x, rem) at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨a, tail⟩, ha, heq⟩ := h
  cases heq
  change (BitCodec.encode (f (g a))).length + rem.length ≤ bs.length
  rw [hgf a]
  exact hα ha

/-! ### Syntactic `WellFormedDispatchProg` (`AllQueriesFit` + `CfgQueryBudget`) -/

/-- Dispatch-block entry `(dPC, rLen, rOutLen, abortPC)`. -/
abbrev DEntry (r_R r_A : ℕ) : Type :=
  ℕ × Fin (linkRegs r_R r_A) × Fin (linkRegs r_R r_A) × ℕ

/-- Find the unique dispatch block `[dPC, dPC + dLen)` containing `pc`, if any. -/
@[expose] def findDBlock {r_R r_A : ℕ} (dLen pc : ℕ)
    (dBlocks : List (DEntry r_R r_A)) : Option (DEntry r_R r_A) :=
  dBlocks.find? (fun blk => decide (blk.1 ≤ pc ∧ pc < blk.1 + dLen))

private theorem findDBlock_eq_none_iff {r_R r_A : ℕ} {dLen pc : ℕ}
    {dBlocks : List (DEntry r_R r_A)} :
    findDBlock dLen pc dBlocks = none ↔
      ∀ dPC ∈ dBlocks.map Prod.fst, ¬ (dPC ≤ pc ∧ pc < dPC + dLen) := by
  simp [findDBlock, List.find?_eq_none]

private theorem findDBlock_some_mem {r_R r_A : ℕ} {dLen pc : ℕ}
    {dBlocks : List (DEntry r_R r_A)} {blk : DEntry r_R r_A}
    (h : findDBlock dLen pc dBlocks = some blk) :
    blk ∈ dBlocks ∧ blk.1 ≤ pc ∧ pc < blk.1 + dLen := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  exact ⟨hm, hp⟩

private theorem findDBlock_eq_some_of_mem {r_R r_A : ℕ} {dLen pc : ℕ}
    {dBlocks : List (DEntry r_R r_A)} {blk : DEntry r_R r_A}
    (hDisj : (dBlocks.map Prod.fst).Pairwise (fun d₁ d₂ => d₁ + dLen ≤ d₂ ∨ d₂ + dLen ≤ d₁))
    (hmem : blk ∈ dBlocks) (hrange : blk.1 ≤ pc ∧ pc < blk.1 + dLen) :
    findDBlock dLen pc dBlocks = some blk := by
  induction dBlocks with
  | nil => simp at hmem
  | cons hd tl ih =>
      simp only [List.map_cons, List.pairwise_cons] at hDisj
      unfold findDBlock
      rw [List.find?_cons]
      by_cases hhd : hd.1 ≤ pc ∧ pc < hd.1 + dLen
      · rw [decide_eq_true hhd]
        rcases List.mem_cons.1 hmem with rfl | htl
        · rfl
        · exfalso
          have := hDisj.1 blk.1 (List.mem_map_of_mem htl)
          omega
      · rw [decide_eq_false hhd]
        rcases List.mem_cons.1 hmem with rfl | htl
        · exact absurd hrange hhd
        · exact ih hDisj.2 htl

private theorem validCapTarget_findDBlock {r_R r_A : ℕ} {bootDonePC dLen pc' : ℕ}
    {dBlocks : List (DEntry r_R r_A)}
    (hv : ValidCapTarget bootDonePC dLen (dBlocks.map Prod.fst) pc') :
    bootDonePC ≤ pc' ∧
      ∀ blk, findDBlock dLen pc' dBlocks = some blk → pc' = blk.1 := by
  refine ⟨hv.1, fun blk hs => ?_⟩
  obtain ⟨hm, h1, h2⟩ := findDBlock_some_mem hs
  have hnv := hv.2 blk.1 (List.mem_map_of_mem hm)
  omega

private theorem validCapTarget_fallthrough {r_R r_A : ℕ} {bootDonePC dLen pc : ℕ}
    {dBlocks : List (DEntry r_R r_A)}
    (hge : bootDonePC ≤ pc) (hnone : findDBlock dLen pc dBlocks = none) :
    ValidCapTarget bootDonePC dLen (dBlocks.map Prod.fst) (pc + 1) := by
  rw [findDBlock_eq_none_iff] at hnone
  refine ⟨by omega, fun dPC hd ⟨h1, h2⟩ => hnone dPC hd ⟨by omega, by omega⟩⟩

private theorem pairwise_fst_disj_of_mem {r_R r_A : ℕ} {dLen : ℕ} :
    ∀ {dBlocks : List (DEntry r_R r_A)} {b₁ b₂ : DEntry r_R r_A},
      (dBlocks.map Prod.fst).Pairwise (fun d₁ d₂ => d₁ + dLen ≤ d₂ ∨ d₂ + dLen ≤ d₁) →
      b₁ ∈ dBlocks → b₂ ∈ dBlocks → b₁ ≠ b₂ →
      b₁.1 + dLen ≤ b₂.1 ∨ b₂.1 + dLen ≤ b₁.1
  | [], _, _, _, h1, _, _ => by simp at h1
  | hd :: tl, b₁, b₂, hP, h1, h2, hne => by
      simp only [List.map_cons, List.pairwise_cons] at hP
      rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
      · exact absurd rfl hne
      · exact hP.1 b₂.1 (List.mem_map_of_mem h2')
      · exact (hP.1 b₁.1 (List.mem_map_of_mem h1')).symm
      · exact pairwise_fst_disj_of_mem hP.2 h1' h2' hne

private theorem validCapTarget_donePC {r_R r_A : ℕ} {bootDonePC dLen : ℕ}
    {dBlocks : List (DEntry r_R r_A)} {blk : DEntry r_R r_A}
    (hGe : ∀ b ∈ dBlocks, bootDonePC ≤ b.1)
    (hDisj : (dBlocks.map Prod.fst).Pairwise (fun d₁ d₂ => d₁ + dLen ≤ d₂ ∨ d₂ + dLen ≤ d₁))
    (hmem : blk ∈ dBlocks) :
    ValidCapTarget bootDonePC dLen (dBlocks.map Prod.fst) (blk.1 + dLen) := by
  have hb := hGe blk hmem
  refine ⟨by omega, fun dPC hd ⟨h1, h2⟩ => ?_⟩
  obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hd
  by_cases heq : b' = blk
  · subst heq; omega
  · have hrel := pairwise_fst_disj_of_mem hDisj hb' hmem heq
    omega

/--Syntactic well-formedness of a linked program `p` with `queryDispatchCode w n_q mode` blocks
`dBlocks` and boot prefix `[0, bootDonePC)`. -/
structure WellFormedDispatchProg {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (p : RAMProgram (linkRegs r_R r_A)) (bootDonePC : ℕ)
    (dBlocks : List (DEntry r_R r_A)) : Prop where
  bootDone_pos : 0 < bootDonePC
  no_boot_query : ∀ pc < bootDonePC, ∀ ptr len o ol, p[pc]? ≠ some (.query ptr len o ol)
  boot_step_pc :
    ∀ {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
      {maxTime : ℕ} {c c' : RAMCfg (linkRegs r_R r_A)},
      c.pc < bootDonePC →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      c'.pc < bootDonePC ∨ c'.pc = bootDonePC
  blocks_ge : ∀ blk ∈ dBlocks, bootDonePC ≤ blk.1
  blocks_disj :
    (dBlocks.map Prod.fst).Pairwise
      (fun d₁ d₂ => d₁ + queryDispatchLen mode ≤ d₂ ∨ d₂ + queryDispatchLen mode ≤ d₁)
  blocks_ok :
    ∀ blk ∈ dBlocks,
      let (dPC, rLen, rOutLen, abortPC) := blk
      ProgAt p dPC (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC) ∧
      isProtectedCapReg rOutLen = false ∧
      rLen ≠ regTmp3 ∧ rLen ≠ regCur ∧ isProtectedCapReg rLen = false ∧
      ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) abortPC
  inert_outside :
    ∀ pc (hpc : pc < p.length),
      bootDonePC ≤ pc →
      (∀ dPC ∈ dBlocks.map Prod.fst, ¬ (dPC ≤ pc ∧ pc < dPC + queryDispatchLen mode)) →
      CapInertInstr bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) p[pc]

/-- Offsets `k < queryDispatchLen mode` that are `.jump donePC` immediately after `.query`. -/
@[expose] def isPostQueryJumpOffset : CapMode → ℕ → Bool
  | .uncapped, _ => false
  | .one, k => decide (k = 5)
  | .twoSum, k => decide (k = 8 ∨ k = 12)
  | .threeRightSum, k => decide (k = 11 ∨ k = 15 ∨ k = 19)
  | .fourSum2, k => decide (k = 11 ∨ k = 15 ∨ k = 22 ∨ k = 26)

/-- Configuration invariant for syntactic `AllQueriesFit n_q`. -/
@[expose] def LenGuardInv {r_R r_A : ℕ} (n_q : ℕ) (mode : CapMode)
    (dBlocks : List (DEntry r_R r_A)) (c : RAMCfg (linkRegs r_R r_A)) : Prop :=
  match findDBlock (queryDispatchLen mode) c.pc dBlocks with
  | none => True
  | some (dPC, rLen, _, _) =>
      let k := c.pc - dPC
      (k = 1 → c.data.regs regTmp3 ≤ n_q) ∧
      (2 ≤ k → isPostQueryJumpOffset mode k = false → c.data.regs rLen ≤ n_q)

private theorem lenGuardInv_of_validTarget {r_R r_A : ℕ} {bootDonePC n_q : ℕ} {mode : CapMode}
    {dBlocks : List (DEntry r_R r_A)} {c' : RAMCfg (linkRegs r_R r_A)}
    (hv : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) c'.pc) :
    LenGuardInv n_q mode dBlocks c' := by
  unfold LenGuardInv
  rcases hf : findDBlock (queryDispatchLen mode) c'.pc dBlocks with _ | ⟨dPC, rLen, rOutLen, abPC⟩
  · trivial
  · have hpc := (validCapTarget_findDBlock hv).2 _ hf
    dsimp only at hpc ⊢
    rw [hpc, Nat.sub_self]
    exact ⟨by omega, by omega⟩

private theorem not_protected_ne_capReg {r_R r_A : ℕ} {rg : Fin (linkRegs r_R r_A)}
    (h : isProtectedCapReg rg = false) (j : Fin 4) : rg ≠ capReg j := by
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩
  · intro heq; subst heq; simp [isProtectedCapReg, capReg] at h
  · intro heq; subst heq; simp [isProtectedCapReg, capReg] at h
  · intro heq; subst heq; simp [isProtectedCapReg, capReg] at h
  · intro heq; subst heq; simp [isProtectedCapReg, capReg] at h
  · omega

private theorem not_protected_ne_zero_one {r_R r_A : ℕ} {rg : Fin (linkRegs r_R r_A)}
    (h : isProtectedCapReg rg = false) : rg ≠ regZero ∧ rg ≠ regOne := by
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · subst heq; simp [isProtectedCapReg] at h
  · subst heq; simp [isProtectedCapReg] at h

private theorem queryDispatch_lenGuard_step {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q maxTime bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    (hWF : WellFormedDispatchProg w n_q mode p bootDonePC dBlocks)
    {c : RAMCfg (linkRegs r_R r_A)} {blk : DEntry r_R r_A}
    (hf : findDBlock (queryDispatchLen mode) c.pc dBlocks = some blk)
    (hInv : LenGuardInv n_q mode dBlocks c) :
    (∀ ptr len o ol, p[c.pc]? = some (.query ptr len o ol) → c.data.regs len ≤ n_q) ∧
    ∀ {c' : RAMCfg (linkRegs r_R r_A)},
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      LenGuardInv n_q mode dBlocks c' := by
  obtain ⟨hmem, hge_d, hlt_d⟩ := findDBlock_some_mem hf
  rcases blk with ⟨dPC, rLen, rOutLen, abortPC⟩
  dsimp only at hge_d hlt_d
  have hBlk := hWF.blocks_ok (dPC, rLen, rOutLen, abortPC) hmem
  rcases hBlk with ⟨hProg, _, hNeT3, hNeCur, hProtL, hAbValid⟩
  have hDoneValid := validCapTarget_donePC hWF.blocks_ge hWF.blocks_disj hmem
  dsimp only at hDoneValid
  obtain ⟨k, hpc_k⟩ : ∃ k, c.pc = dPC + k := ⟨c.pc - dPC, by omega⟩
  have hk_sub : c.pc - dPC = k := by omega
  have hInvK : (k = 1 → c.data.regs regTmp3 ≤ n_q) ∧
      (2 ≤ k → isPostQueryJumpOffset mode k = false → c.data.regs rLen ≤ n_q) := by
    unfold LenGuardInv at hInv
    rw [hf] at hInv
    dsimp only at hInv
    rwa [hk_sub] at hInv
  have hk_lt : k < queryDispatchLen mode := by omega
  have hAtJ : ∀ j (hj : j < queryDispatchLen mode),
      p[dPC + j]? = some ((queryDispatchCode w n_q mode rLen rOutLen abortPC dPC)[j]'(by
        rw [queryDispatchCode_length]; exact hj)) :=
    fun j hj => hProg j (by rw [queryDispatchCode_length]; exact hj)
  have mkInt : ∀ {c' : RAMCfg (linkRegs r_R r_A)} (k' : ℕ),
      k' < queryDispatchLen mode → c'.pc = dPC + k' →
      ((k' = 1 → c'.data.regs regTmp3 ≤ n_q) ∧
       (2 ≤ k' → isPostQueryJumpOffset mode k' = false → c'.data.regs rLen ≤ n_q)) →
      LenGuardInv n_q mode dBlocks c' := by
    intro c' k' hk' hpc' hcond
    have hf' : findDBlock (queryDispatchLen mode) c'.pc dBlocks =
        some (dPC, rLen, rOutLen, abortPC) :=
      findDBlock_eq_some_of_mem hWF.blocks_disj hmem ⟨by omega, by omega⟩
    unfold LenGuardInv
    rw [hf']
    dsimp only
    have hsub : c'.pc - dPC = k' := by omega
    simpa [hsub] using hcond
  have noQ : ∀ {ins : RAMInstr (linkRegs r_R r_A)},
      p[c.pc]? = some ins → (∀ ptr len o ol, ins ≠ .query ptr len o ol) →
      ∀ ptr len o ol, p[c.pc]? = some (.query ptr len o ol) → c.data.regs len ≤ n_q := by
    intro ins hp hne ptr len o ol hq
    rw [hp] at hq; injection hq with hq'; exact absurd hq' (hne ptr len o ol)
  by_cases hk0 : k = 0
  · have hp : p[c.pc]? = some (.const regTmp3 (min n_q (2 ^ w - 1))) := by
      rw [hpc_k, hk0]; cases mode <;> exact hAtJ 0 (by decide)
    refine ⟨noQ hp (by simp), fun {c'} hst => ?_⟩
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    refine mkInt 1 (by cases mode <;> simp [queryDispatchLen]) (by omega) ⟨fun _ => ?_, by omega⟩
    simp [hd', RAMData.set]
  · by_cases hk1 : k = 1
    · have hp : p[c.pc]? = some (.branch (.lt regTmp3 rLen) abortPC) := by
        rw [hpc_k, hk1]; cases mode <;> exact hAtJ 1 (by decide)
      refine ⟨noQ hp (by simp), fun {c'} hst => ?_⟩
      obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
      have hpc'' : c'.pc = if c.data.regs regTmp3 < c.data.regs rLen then abortPC else c.pc + 1 :=
        by simpa [evalCond] using hpc'
      by_cases hlt : c.data.regs regTmp3 < c.data.regs rLen
      · rw [ite_eq_left_iff.2 fun h => absurd hlt h] at hpc''
        exact lenGuardInv_of_validTarget (hpc'' ▸ hAbValid)
      · rw [ite_eq_right_iff.2 fun h => absurd h hlt] at hpc''
        have ht3 := hInvK.1 hk1
        refine mkInt 2 (by cases mode <;> simp [queryDispatchLen]) (by omega)
          ⟨by omega, fun _ _ => ?_⟩
        rw [hd']; omega
    · have hk2 : 2 ≤ k := by omega
      have stepReg : ∀ (k' : ℕ) (hk' : k' < queryDispatchLen mode) (hk2' : 2 ≤ k') (hL : c.data.regs rLen ≤ n_q)
          (ins : RAMInstr (linkRegs r_R r_A)) (hp : p[c.pc]? = some ins)
          (hStep : ∀ {c'}, RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
            c'.pc = dPC + k' ∧ c'.data.regs rLen = c.data.regs rLen)
          (hne : ∀ ptr len o ol, ins ≠ .query ptr len o ol),
          (∀ ptr len o ol, p[c.pc]? = some (.query ptr len o ol) → c.data.regs len ≤ n_q) ∧
          ∀ {c'}, RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
            LenGuardInv n_q mode dBlocks c' := fun k' hk' hk2' hL _ hp hStep hne =>
        ⟨noQ hp hne, fun hst => by
          obtain ⟨hpc', hrl'⟩ := hStep hst
          exact mkInt k' hk' hpc' ⟨by omega, fun _ _ => hrl' ▸ hL⟩⟩
      have stepLoad : ∀ (hk_eq : k = 2) (h3 : 3 < queryDispatchLen mode) (hL : c.data.regs rLen ≤ n_q)
          (hp : p[c.pc]? = some (.load regCur regTmp1)),
          (∀ ptr len o ol, p[c.pc]? = some (.query ptr len o ol) → c.data.regs len ≤ n_q) ∧
          ∀ {c'}, RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
            LenGuardInv n_q mode dBlocks c' := fun hk_eq h3 hL hp =>
        stepReg 3 h3 (by decide) hL _ hp (fun hst => by
          obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
          exact ⟨by omega, by simp [hd', RAMData.set, Function.update_of_ne hNeCur]⟩) (by simp)
      have stepT3 : ∀ (k' : ℕ) (hk_eq : k + 1 = k') (hk' : k' < queryDispatchLen mode)
          (hL : c.data.regs rLen ≤ n_q) (ins : RAMInstr (linkRegs r_R r_A)) (hp : p[c.pc]? = some ins)
          (hIs : (∃ v, ins = .const regTmp3 v) ∨ (∃ op a b, ins = .bin op regTmp3 a b)),
          (∀ ptr len o ol, p[c.pc]? = some (.query ptr len o ol) → c.data.regs len ≤ n_q) ∧
          ∀ {c'}, RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
            LenGuardInv n_q mode dBlocks c' :=
        fun k' hk_eq hk' hL ins hp hIs =>
          stepReg k' hk' (by omega) hL ins hp (fun hst => by
            rcases hIs with ⟨v, rfl⟩ | ⟨op, a, b, rfl⟩
            · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
              exact ⟨by omega, by simp [hd', RAMData.set, Function.update_of_ne hNeT3]⟩
            · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
              exact ⟨by omega, by simp [hd', RAMData.set, Function.update_of_ne hNeT3]⟩)
            (by rcases hIs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp)
      have stepBr : ∀ (t f : ℕ) (ht : t < queryDispatchLen mode) (ht2 : 2 ≤ t) (hf_lt : f < queryDispatchLen mode)
          (hf_eq : k + 1 = f) (hL : c.data.regs rLen ≤ n_q)
          (hp : p[c.pc]? = some (.branch (.eq regTmp3 regZero) (dPC + t))),
          (∀ ptr len o ol, p[c.pc]? = some (.query ptr len o ol) → c.data.regs len ≤ n_q) ∧
          ∀ {c'}, RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
            LenGuardInv n_q mode dBlocks c' :=
        fun t f ht ht2 hf_lt hf_eq hL hp =>
          ⟨noQ hp (by simp), fun {c'} hst => by
            obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
            split_ifs at hpc'
            · exact mkInt t ht (by omega) ⟨by omega, fun _ _ => by rw [hd']; exact hL⟩
            · exact mkInt f hf_lt (by omega) ⟨by omega, fun _ _ => by rw [hd']; exact hL⟩⟩
      have leafCase : ∀ (clsL : Fin 4) (s : ℕ),
          2 ≤ s → s + 4 ≤ queryDispatchLen mode →
          (∀ u < 3, isPostQueryJumpOffset mode (s + u) = false) →
          isPostQueryJumpOffset mode (s + 3) = true →
          s ≤ k → k < s + 4 →
          ProgAt p (dPC + s) (capLeafCode rLen rOutLen clsL abortPC (dPC + queryDispatchLen mode)) →
          (∀ ptr len o ol, p[c.pc]? = some (.query ptr len o ol) → c.data.regs len ≤ n_q) ∧
          ∀ {c' : RAMCfg (linkRegs r_R r_A)},
            RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
            LenGuardInv n_q mode dBlocks c' := by
        intro clsL s hs2 hs4 hNoJ hYesJ hsk hks hLeaf
        obtain ⟨u, hu, hk_eq⟩ : ∃ u < 4, k = s + u := ⟨k - s, by omega, by omega⟩
        have hpc_su : c.pc = dPC + s + u := by omega
        rcases u with _ | _ | _ | _ | _
        · have hp : p[c.pc]? = some (.branch (.eq (capReg clsL) regZero) abortPC) := by
            rw [hpc_su]; simpa [capLeafCode] using hLeaf 0 (by simp)
          refine ⟨noQ hp (by simp), fun {c'} hst => ?_⟩
          obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
          split_ifs at hpc'
          · exact lenGuardInv_of_validTarget (hpc' ▸ hAbValid)
          · exact mkInt (s + 1) (by omega) (by omega) ⟨by omega, fun _ _ => by rw [hd']; exact hInvK.2 hk2 (by rw [hk_eq]; exact hNoJ 0 (by decide))⟩
        · have hp : p[c.pc]? = some (.bin .sub (capReg clsL) (capReg clsL) regOne) := by
            rw [hpc_su]; simpa [capLeafCode] using hLeaf 1 (by simp)
          refine ⟨noQ hp (by simp), fun {c'} hst => ?_⟩
          obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
          exact mkInt (s + 2) (by omega) (by omega)
            ⟨by omega, fun _ _ => by simp [hd', RAMData.set, Function.update_of_ne (not_protected_ne_capReg hProtL clsL), hInvK.2 hk2 (by rw [hk_eq]; exact hNoJ 1 (by decide))]⟩
        · have hp : p[c.pc]? = some (.query regTmp1 rLen regTmp2 rOutLen) := by
            rw [hpc_su]; simpa [capLeafCode] using hLeaf 2 (by simp)
          have hL := hInvK.2 hk2 (by rw [hk_eq]; exact hNoJ 2 (by decide))
          refine ⟨fun _ _ _ _ hq => by rw [hp] at hq; cases hq; exact hL, fun {c'} hst => ?_⟩
          obtain ⟨_, _, _, _, _, hpc', _⟩ := next_of_ramStepWithin hst hp
          exact mkInt (s + 3) (by omega) (by omega) ⟨by omega, fun _ hpost => by rw [hYesJ] at hpost; cases hpost⟩
        · have hp : p[c.pc]? = some (.jump (dPC + queryDispatchLen mode)) := by
            rw [hpc_su]; simpa [capLeafCode] using hLeaf 3 (by simp)
          exact ⟨noQ hp (by simp), fun {c'} hst => by obtain ⟨hpc', _⟩ := next_of_ramStepWithin hst hp; exact lenGuardInv_of_validTarget (hpc' ▸ hDoneValid)⟩
        · omega
      cases mode with
      | uncapped =>
          have hk_eq : k = 2 := by simp [queryDispatchLen] at hk_lt; omega
          have hp : p[c.pc]? = some (.query regTmp1 rLen regTmp2 rOutLen) := by rw [hpc_k, hk_eq]; exact hAtJ 2 (by decide)
          refine ⟨fun _ _ _ _ hq => by rw [hp] at hq; cases hq; exact hInvK.2 hk2 (by rw [hk_eq]; rfl), fun {c'} hst => ?_⟩
          obtain ⟨_, _, _, _, _, hpc', _⟩ := next_of_ramStepWithin hst hp
          exact lenGuardInv_of_validTarget (show c'.pc = dPC + queryDispatchLen .uncapped by simp [queryDispatchLen]; omega ▸ hDoneValid)
      | one =>
          refine leafCase 0 2 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl hk2 hk_lt (fun i hi => ?_)
          rw [show dPC + 2 + i = dPC + (2 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      | twoSum =>
          by_cases hk5 : k < 5
          · have hL := hInvK.2 hk2 (by rcases k with _ | _ | _ | _ | _ | _ <;> first | rfl | omega)
            rcases hk_val : k with _ | _ | _ | _ | _ | _
            any_goals omega
            · exact stepLoad hk_val (by decide) hL (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide))
            · exact stepT3 4 (by omega) (by decide) hL _ (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide)) (Or.inr ⟨_, _, _, rfl⟩)
            · exact stepBr 9 5 (by decide) (by decide) (by decide) (by omega) hL (by rw [hpc_k, hk_val, show dPC + 9 = dPC + 2 + 7 by omega]; exact hAtJ 4 (by decide))
          · by_cases hk9 : k < 9
            · refine leafCase 1 5 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk9 (fun i hi => ?_)
              rw [show dPC + 5 + i = dPC + (5 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
            · refine leafCase 0 9 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk_lt (fun i hi => ?_)
              rw [show dPC + 9 + i = dPC + (9 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      | threeRightSum =>
          by_cases hk8 : k < 8
          · have hL := hInvK.2 hk2 (by rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega)
            rcases hk_val : k with _ | _ | _ | _ | _ | _ | _ | _ | _
            any_goals omega
            · exact stepLoad hk_val (by decide) hL (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide))
            · exact stepT3 4 (by omega) (by decide) hL _ (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide)) (Or.inr ⟨_, _, _, rfl⟩)
            · exact stepBr 16 5 (by decide) (by decide) (by decide) (by omega) hL (by rw [hpc_k, hk_val, show dPC + 16 = dPC + 2 + 14 by omega]; exact hAtJ 4 (by decide))
            · exact stepT3 6 (by omega) (by decide) hL _ (by rw [hpc_k, hk_val]; exact hAtJ 5 (by decide)) (Or.inl ⟨_, rfl⟩)
            · exact stepT3 7 (by omega) (by decide) hL _ (by rw [hpc_k, hk_val]; exact hAtJ 6 (by decide)) (Or.inr ⟨_, _, _, rfl⟩)
            · exact stepBr 12 8 (by decide) (by decide) (by decide) (by omega) hL (by rw [hpc_k, hk_val, show dPC + 12 = dPC + 2 + 10 by omega]; exact hAtJ 7 (by decide))
          · by_cases hk12 : k < 12
            · refine leafCase 2 8 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk12 (fun i hi => ?_)
              rw [show dPC + 8 + i = dPC + (8 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
            · by_cases hk16 : k < 16
              · refine leafCase 1 12 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk16 (fun i hi => ?_)
                rw [show dPC + 12 + i = dPC + (12 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
              · refine leafCase 0 16 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk_lt (fun i hi => ?_)
                rw [show dPC + 16 + i = dPC + (16 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      | fourSum2 =>
          by_cases hk8 : k < 8
          · have hL := hInvK.2 hk2 (by rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega)
            rcases hk_val : k with _ | _ | _ | _ | _ | _ | _ | _ | _
            any_goals omega
            · exact stepLoad hk_val (by decide) hL (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide))
            · exact stepT3 4 (by omega) (by decide) hL _ (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide)) (Or.inr ⟨_, _, _, rfl⟩)
            · exact stepBr 16 5 (by decide) (by decide) (by decide) (by omega) hL (by rw [hpc_k, hk_val, show dPC + 16 = dPC + 2 + 14 by omega]; exact hAtJ 4 (by decide))
            · exact stepT3 6 (by omega) (by decide) hL _ (by rw [hpc_k, hk_val]; exact hAtJ 5 (by decide)) (Or.inl ⟨_, rfl⟩)
            · exact stepT3 7 (by omega) (by decide) hL _ (by rw [hpc_k, hk_val]; exact hAtJ 6 (by decide)) (Or.inr ⟨_, _, _, rfl⟩)
            · exact stepBr 12 8 (by decide) (by decide) (by decide) (by omega) hL (by rw [hpc_k, hk_val, show dPC + 12 = dPC + 2 + 10 by omega]; exact hAtJ 7 (by decide))
          · by_cases hk12 : k < 12
            · refine leafCase 3 8 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk12 (fun i hi => ?_)
              rw [show dPC + 8 + i = dPC + (8 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
            · by_cases hk16 : k < 16
              · refine leafCase 2 12 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk16 (fun i hi => ?_)
                rw [show dPC + 12 + i = dPC + (12 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
              · by_cases hk19 : k < 19
                · obtain ⟨u, hu, hk_eq⟩ : ∃ u < 3, k = 16 + u := ⟨k - 16, by omega, by omega⟩
                  have hL := hInvK.2 hk2 (by rw [hk_eq]; rcases u with _ | _ | _ | _ <;> first | rfl | omega)
                  have hpc_u : c.pc = dPC + (16 + u) := by omega
                  rcases u with _ | _ | _ | _
                  · exact stepT3 17 (by omega) (by decide) hL _ (by rw [hpc_u]; exact hAtJ 16 (by decide)) (Or.inl ⟨_, rfl⟩)
                  · exact stepT3 18 (by omega) (by decide) hL _ (by rw [hpc_u]; exact hAtJ 17 (by decide)) (Or.inr ⟨_, _, _, rfl⟩)
                  · exact stepBr 23 19 (by decide) (by decide) (by decide) (by omega) hL (by rw [hpc_u, show dPC + 23 = dPC + 2 + 21 by omega]; exact hAtJ 18 (by decide))
                  · omega
                · by_cases hk23 : k < 23
                  · refine leafCase 1 19 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk23 (fun i hi => ?_)
                    rw [show dPC + 19 + i = dPC + (19 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
                  · refine leafCase 0 23 (by decide) (by decide) (by intro u hu; rcases u with _ | _ | _ | _ <;> first | rfl | omega) rfl (by omega) hk_lt (fun i hi => ?_)
                    rw [show dPC + 23 + i = dPC + (23 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)

private theorem allQueriesFit_bind {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α β : Type} {oa : OracleComp (unifSpec + G) α}
    {f : α → OracleComp (unifSpec + G) β}
    (hoa : AllQueriesFit n oa) (hf : ∀ a ∈ support oa, AllQueriesFit n (f a)) :
    AllQueriesFit n (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [pure_bind]
      exact hf a (by simp)
  | query_bind q mx ih =>
      simp only [bind_assoc]
      rcases q with u | t
      · change ∀ v, AllQueriesFit n (mx v >>= f)
        change ∀ v, AllQueriesFit n (mx v) at hoa
        intro v
        exact ih v (hoa v) fun a ha => hf a (by rw [mem_support_bind_iff]; exact ⟨v, by simp, ha⟩)
      · change (BitCodec.encode t).length ≤ n ∧ ∀ v, AllQueriesFit n (mx v >>= f)
        obtain ⟨ht, hmx⟩ : (BitCodec.encode t).length ≤ n ∧ ∀ v, AllQueriesFit n (mx v) := hoa
        exact ⟨ht, fun v =>
          ih v (hmx v) fun a ha => hf a (by rw [mem_support_bind_iff]; exact ⟨v, by simp, ha⟩)⟩

private theorem allQueriesFit_pure {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {α : Type} (x : α) : AllQueriesFit n (pure x : OracleComp (unifSpec + G) α) :=
  trivial

private theorem allQueriesFit_step_inl {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} (u : ℕ)
    (mx : (unifSpec + G).Range (.inl u) → OracleComp (unifSpec + G) α)
    (hmx : ∀ v, AllQueriesFit n (mx v)) :
    AllQueriesFit n
      ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
        OracleComp (unifSpec + G) ((unifSpec + G).Range (.inl u))) >>= mx) :=
  hmx

private theorem allQueriesFit_step_inr {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} (t : G.Domain)
    (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) α)
    (ht : (BitCodec.encode t).length ≤ n)
    (hmx : ∀ v, AllQueriesFit n (mx v)) :
    AllQueriesFit n
      ((OracleSpec.query (spec := unifSpec + G) (.inr t) :
        OracleComp (unifSpec + G) ((unifSpec + G).Range (.inr t))) >>= mx) :=
  ⟨ht, hmx⟩

/-- **Syntactic `AllQueriesFit n_q` theorem:** every execution of a `WellFormedDispatchProg` emits
only queries of encoded length `≤ n_q` along **all** branches (including arbitrary snapshots `st`
and oversized oracle answers). -/
theorem allQueriesFit_ramRunWithin_of_wellFormed {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q maxTime bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    (hw : 0 < w)
    (hDecLen : DecodeEncodeLenLe spec.Domain)
    (hWF : WellFormedDispatchProg w n_q mode p bootDonePC dBlocks) :
    ∀ (fuel : ℕ) {c : RAMCfg (linkRegs r_R r_A)},
      LenGuardInv n_q mode dBlocks c →
      AllQueriesFit n_q (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)
  | 0, _, _ => trivial
  | fuel + 1, c, hInv => by
      simp only [ramRunWithin]
      have hStepInv :
          (∀ ptr len o ol, p[c.pc]? = some (.query ptr len o ol) → c.data.regs len ≤ n_q) ∧
          ∀ {c' : RAMCfg (linkRegs r_R r_A)},
            RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
            LenGuardInv n_q mode dBlocks c' := by
        rcases hf : findDBlock (queryDispatchLen mode) c.pc dBlocks with _ | blk
        · by_cases hboot : c.pc < bootDonePC
          · refine ⟨fun ptr len o ol hp => absurd hp (hWF.no_boot_query c.pc hboot ptr len o ol),
              fun {c'} hst => ?_⟩
            rcases hWF.boot_step_pc hboot hst with hlt' | heq'
            · unfold LenGuardInv
              have hnone' : findDBlock (queryDispatchLen mode) c'.pc dBlocks = none := by
                rw [findDBlock_eq_none_iff]
                intro dPC hd ⟨h1, _⟩
                obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
                have := hWF.blocks_ge b hb
                omega
              rw [hnone']; trivial
            · exact lenGuardInv_of_validTarget (bootDonePC := bootDonePC)
                ⟨by omega, fun dPC hd ⟨h1, _⟩ => by
                  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
                  have := hWF.blocks_ge b hb
                  omega⟩
          · by_cases hp_lt : c.pc < p.length
            · have hInert := hWF.inert_outside c.pc hp_lt (by omega)
                (findDBlock_eq_none_iff.1 hf)
              have hp_eq : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hp_lt
              have hFall := validCapTarget_fallthrough (by omega : bootDonePC ≤ c.pc) hf
              refine ⟨fun ptr len o ol hq => ?_, fun {c'} hst => ?_⟩
              · rw [hp_eq] at hq; injection hq with hq'; rw [hq'] at hInert
                exact False.elim hInert
              · rcases hI : p[c.pc] with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
                · have hn := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
                  exact lenGuardInv_of_validTarget (hn.2.1 ▸ hFall)
                · have hn := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
                  exact lenGuardInv_of_validTarget (hn.1 ▸ hFall)
                · have hn := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
                  exact lenGuardInv_of_validTarget (hn.2.1 ▸ hFall)
                · have hn := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
                  exact lenGuardInv_of_validTarget (hn.1 ▸ hFall)
                · have hn := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
                  exact lenGuardInv_of_validTarget (hn.1 ▸ hFall)
                · rw [hI] at hInert
                  have hn := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
                  exact lenGuardInv_of_validTarget (hn.1 ▸ hInert)
                · rw [hI] at hInert
                  obtain ⟨hpc', _⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
                  split_ifs at hpc'
                  · exact lenGuardInv_of_validTarget (hpc' ▸ hInert)
                  · exact lenGuardInv_of_validTarget (hpc' ▸ hFall)
                · obtain ⟨_, _, hpc', _⟩ :=
                    next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
                  exact lenGuardInv_of_validTarget (hpc' ▸ hFall)
                · rw [hI] at hInert; exact False.elim hInert
                · exact False.elim (next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)))
                · exact False.elim (next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)))
            · have hp_none : p[c.pc]? = none := List.getElem?_eq_none (by omega)
              refine ⟨(fun _ _ _ _ hq => by rw [hp_none] at hq; cases hq), fun {c'} hst => ?_⟩
              unfold ramStepWithin at hst; simp [hp_none] at hst
        · exact queryDispatch_lenGuard_step hWF hf hInv
      refine allQueriesFit_bind ?_ fun st hst => ?_
      · unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | instr
        · exact allQueriesFit_pure _ _
        · dsimp only
          split_ifs with hpre
          · unfold ramStep; simp only [hp]
            cases instr with
            | const _ _ =>
                dsimp only; split_ifs <;> simp only [pure_bind] <;>
                  (try split_ifs) <;> exact allQueriesFit_pure _ _
            | copy _ _ =>
                simp only [pure_bind]; split_ifs <;> exact allQueriesFit_pure _ _
            | bin _ _ _ _ =>
                dsimp only; split_ifs <;> simp only [pure_bind] <;>
                  (try split_ifs) <;> exact allQueriesFit_pure _ _
            | load _ _ =>
                simp only [pure_bind]; split_ifs <;> exact allQueriesFit_pure _ _
            | store _ _ =>
                simp only [pure_bind]; split_ifs <;> exact allQueriesFit_pure _ _
            | jump _ =>
                simp only [pure_bind]; split_ifs <;> exact allQueriesFit_pure _ _
            | branch cnd _ =>
                cases cnd <;> (dsimp only; split_ifs <;> simp only [pure_bind] <;>
                  (try split_ifs) <;> exact allQueriesFit_pure _ _)
            | rand d s =>
                dsimp only; rw [bind_assoc]
                refine allQueriesFit_step_inl (c.data.regs s) _ fun _ => ?_
                split_ifs <;> simp only [pure_bind] <;>
                  (try split_ifs) <;> exact allQueriesFit_pure _ _
            | query ptr len outR outLen =>
                dsimp only
                split_ifs with hFA
                · cases hDec : BitCodec.decode (α := spec.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  | none => simp only [pure_bind]; exact allQueriesFit_pure _ _
                  | some qr =>
                      simp only [bind_assoc]
                      have hLenLe := hStepInv.1 ptr len outR outLen hp
                      have hEncLe := hDecLen hDec
                      rw [unpackWords_length hw] at hEncLe
                      refine allQueriesFit_step_inr qr.1 _ (by omega) fun _ => ?_
                      split_ifs <;> simp only [pure_bind] <;>
                        (try split_ifs) <;> exact allQueriesFit_pure _ _
                · simp only [pure_bind]; exact allQueriesFit_pure _ _
            | «macro» _ _ _ _ _ =>
                dsimp only; split_ifs <;> simp only [RAMMacros.none, pure_bind] <;>
                  exact allQueriesFit_pure _ _
            | halt _ _ =>
                dsimp only; split_ifs <;> simp only [pure_bind] <;>
                  (try split_ifs) <;> exact allQueriesFit_pure _ _
          · exact allQueriesFit_pure _ _
      · cases st with
        | next c' =>
            exact allQueriesFit_ramRunWithin_of_wellFormed hw hDecLen hWF fuel (hStepInv.2 hst)
        | halt _ _ => exact allQueriesFit_pure _ _
        | fault => exact allQueriesFit_pure _ _

theorem allQueriesFit_ramRunPhase_of_wellFormed {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q T bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    (hw : 0 < w) (hDecLen : DecodeEncodeLenLe spec.Domain)
    (hWF : WellFormedDispatchProg w n_q mode p bootDonePC dBlocks)
    (snap : RAMSnapshot (linkRegs r_R r_A)) (bs : List Bool) :
    AllQueriesFit n_q (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) := by
  unfold ramRunPhase
  cases hL : ramLoad w snap bs with
  | none => exact allQueriesFit_pure _ _
  | some c₀ =>
      have hpc0 : c₀.pc = 0 := by
        unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl
      have hInv0 : LenGuardInv n_q mode dBlocks c₀ := by
        unfold LenGuardInv
        have hnone : findDBlock (queryDispatchLen mode) c₀.pc dBlocks = none := by
          rw [hpc0, findDBlock_eq_none_iff]
          intro dPC hd ⟨h1, _⟩
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
          have := hWF.blocks_ge b hb
          have := hWF.bootDone_pos
          omega
        rw [hnone]; trivial
      exact allQueriesFit_ramRunWithin_of_wellFormed hw hDecLen hWF T hInv0

theorem allQueriesFit_evalOracleRAM_of_wellFormed {ι : Type} {spec : OracleSpec ι}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q T bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    (hw : 0 < w) (hDecLen : DecodeEncodeLenLe spec.Domain)
    (hWF : WellFormedDispatchProg w n_q mode p bootDonePC dBlocks)
    (dOut : Out) (x : In) :
    AllQueriesFit n_q (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) := by
  unfold evalOracleRAM
  refine allQueriesFit_bind (allQueriesFit_ramRunPhase_of_wellFormed hw hDecLen hWF _ _)
    fun o _ => ?_
  cases o with
  | none => exact allQueriesFit_pure _ _
  | some oc => dsimp only; split <;> exact allQueriesFit_pure _ _

/-! ### `WellFormedCapProg` and `wellFormedCapProg_cfgQueryBudget` -/

/-- Complete syntactic contract for per-class in-RAM query capping (`CfgQueryBudget`). -/
structure WellFormedCapProg {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w n_q maxTime : ℕ) (mode : CapMode)
    (p : RAMProgram (linkRegs r_R r_A)) (bootDonePC : ℕ)
    (dBlocks : List (DEntry r_R r_A))
    (clsPred : Fin 4 → spec.Domain → Bool) (cls : Fin 4) (capVal : ℕ)
    (BootInv : RAMCfg (linkRegs r_R r_A) → Prop) : Prop where
  wf_dispatch : WellFormedDispatchProg w n_q mode p bootDonePC dBlocks
  boot_ok : BootPrefixOK spec w maxTime p cls capVal bootDonePC BootInv
  mode_ok : ModeSpec mode spec w clsPred
  cls_lt : cls.val < modeNumClasses mode

/-- Local tag & positive-counter invariant at offset `k < queryDispatchLen mode` inside a
`queryDispatchCode` block (`w0 = c.data.mem (c.data.regs regTmp1)`). -/
@[expose] def DispatchTagInv {r_R r_A : ℕ} (mode : CapMode) (k : ℕ)
    (c : RAMCfg (linkRegs r_R r_A)) : Prop :=
  let w0 := c.data.mem (c.data.regs regTmp1)
  match mode with
  | .uncapped => True
  | .one =>
      k = 3 → 1 ≤ c.data.regs (capReg 0)
  | .twoSum =>
      (k = 3 → c.data.regs regCur = w0) ∧
      (k = 4 → c.data.regs regTmp3 = w0 &&& 1) ∧
      ((k = 5 ∨ k = 6 ∨ k = 7) → leafBitTag .twoSum 1 w0 ∧ (k = 6 → 1 ≤ c.data.regs (capReg 1))) ∧
      ((k = 9 ∨ k = 10 ∨ k = 11) → leafBitTag .twoSum 0 w0 ∧ (k = 10 → 1 ≤ c.data.regs (capReg 0)))
  | .threeRightSum =>
      (k = 3 → c.data.regs regCur = w0) ∧
      (k = 4 → c.data.regs regCur = w0 ∧ c.data.regs regTmp3 = w0 &&& 1) ∧
      (k = 5 → w0.testBit 0 = true ∧ c.data.regs regCur = w0) ∧
      (k = 6 → w0.testBit 0 = true ∧ c.data.regs regCur = w0 ∧ c.data.regs regTmp3 = 2) ∧
      (k = 7 → w0.testBit 0 = true ∧ c.data.regs regTmp3 = w0 &&& 2) ∧
      ((k = 8 ∨ k = 9 ∨ k = 10) →
        leafBitTag .threeRightSum 2 w0 ∧ (k = 9 → 1 ≤ c.data.regs (capReg 2))) ∧
      ((k = 12 ∨ k = 13 ∨ k = 14) →
        leafBitTag .threeRightSum 1 w0 ∧ (k = 13 → 1 ≤ c.data.regs (capReg 1))) ∧
      ((k = 16 ∨ k = 17 ∨ k = 18) →
        leafBitTag .threeRightSum 0 w0 ∧ (k = 17 → 1 ≤ c.data.regs (capReg 0)))
  | .fourSum2 =>
      (k = 3 → c.data.regs regCur = w0) ∧
      (k = 4 → c.data.regs regCur = w0 ∧ c.data.regs regTmp3 = w0 &&& 1) ∧
      (k = 5 → w0.testBit 0 = true ∧ c.data.regs regCur = w0) ∧
      (k = 6 → w0.testBit 0 = true ∧ c.data.regs regCur = w0 ∧ c.data.regs regTmp3 = 2) ∧
      (k = 7 → w0.testBit 0 = true ∧ c.data.regs regTmp3 = w0 &&& 2) ∧
      ((k = 8 ∨ k = 9 ∨ k = 10) →
        leafBitTag .fourSum2 3 w0 ∧ (k = 9 → 1 ≤ c.data.regs (capReg 3))) ∧
      ((k = 12 ∨ k = 13 ∨ k = 14) →
        leafBitTag .fourSum2 2 w0 ∧ (k = 13 → 1 ≤ c.data.regs (capReg 2))) ∧
      (k = 16 → w0.testBit 0 = false ∧ c.data.regs regCur = w0) ∧
      (k = 17 → w0.testBit 0 = false ∧ c.data.regs regCur = w0 ∧ c.data.regs regTmp3 = 2) ∧
      (k = 18 → w0.testBit 0 = false ∧ c.data.regs regTmp3 = w0 &&& 2) ∧
      ((k = 19 ∨ k = 20 ∨ k = 21) →
        leafBitTag .fourSum2 1 w0 ∧ (k = 20 → 1 ≤ c.data.regs (capReg 1))) ∧
      ((k = 23 ∨ k = 24 ∨ k = 25) →
        leafBitTag .fourSum2 0 w0 ∧ (k = 24 → 1 ≤ c.data.regs (capReg 0)))

/-- Offset `k` inside `queryDispatchCode mode` is right at `.query` after `capReg cls` was
decremented (`+1` in-flight budget). -/
@[expose] def isPostDecOffset (mode : CapMode) (cls : Fin 4) (k : ℕ) : Bool :=
  match mode with
  | .uncapped => false
  | .one => decide (cls.val = 0 ∧ k = 4)
  | .twoSum => decide ((cls.val = 1 ∧ k = 7) ∨ (cls.val = 0 ∧ k = 11))
  | .threeRightSum =>
      decide ((cls.val = 2 ∧ k = 10) ∨ (cls.val = 1 ∧ k = 14) ∨ (cls.val = 0 ∧ k = 18))
  | .fourSum2 =>
      decide ((cls.val = 3 ∧ k = 10) ∨ (cls.val = 2 ∧ k = 14) ∨
        (cls.val = 1 ∧ k = 21) ∨ (cls.val = 0 ∧ k = 25))

/-- Global invariant for `wellFormedCapProg_cfgQueryBudget`. -/
@[expose] def CapCfgInv {r_R r_A : ℕ} (mode : CapMode) (bootDonePC : ℕ)
    (dBlocks : List (DEntry r_R r_A))
    (BootInv : RAMCfg (linkRegs r_R r_A) → Prop)
    (c : RAMCfg (linkRegs r_R r_A)) : Prop :=
  if c.pc < bootDonePC then BootInv c
  else
    c.data.regs regZero = 0 ∧
    c.data.regs regOne = 1 ∧
    match findDBlock (queryDispatchLen mode) c.pc dBlocks with
    | none => True
    | some (dPC, _, _, _) => DispatchTagInv mode (c.pc - dPC) c

/-- Global remaining-query measure `B` for `wellFormedCapProg_cfgQueryBudget`. -/
@[expose] def CapCfgB {r_R r_A : ℕ} (mode : CapMode) (bootDonePC : ℕ)
    (dBlocks : List (DEntry r_R r_A)) (cls : Fin 4) (capVal : ℕ)
    (c : RAMCfg (linkRegs r_R r_A)) : ℕ :=
  if c.pc < bootDonePC then capVal
  else
    c.data.regs (capReg cls) +
      match findDBlock (queryDispatchLen mode) c.pc dBlocks with
      | none => 0
      | some (dPC, _, _, _) => if isPostDecOffset mode cls (c.pc - dPC) then 1 else 0

private theorem dispatchTagInv_zero {r_R r_A : ℕ} (mode : CapMode)
    (c : RAMCfg (linkRegs r_R r_A)) : DispatchTagInv mode 0 c := by
  cases mode <;> simp [DispatchTagInv]

private theorem dispatchTagInv_one {r_R r_A : ℕ} (mode : CapMode)
    (c : RAMCfg (linkRegs r_R r_A)) : DispatchTagInv mode 1 c := by
  cases mode <;> simp [DispatchTagInv]

private theorem dispatchTagInv_two {r_R r_A : ℕ} (mode : CapMode)
    (c : RAMCfg (linkRegs r_R r_A)) : DispatchTagInv mode 2 c := by
  cases mode <;> simp [DispatchTagInv]

private theorem isPostDecOffset_zero (mode : CapMode) (cls : Fin 4) :
    isPostDecOffset mode cls 0 = false := by
  cases mode <;> simp [isPostDecOffset]

private theorem isPostDecOffset_one (mode : CapMode) (cls : Fin 4) :
    isPostDecOffset mode cls 1 = false := by
  cases mode <;> simp [isPostDecOffset]

private theorem isPostDecOffset_two (mode : CapMode) (cls : Fin 4) :
    isPostDecOffset mode cls 2 = false := by
  cases mode <;> simp [isPostDecOffset]

private theorem capCfg_of_validTarget {r_R r_A : ℕ} {mode : CapMode} {bootDonePC : ℕ}
    {dBlocks : List (DEntry r_R r_A)} {cls : Fin 4} {capVal : ℕ}
    {BootInv : RAMCfg (linkRegs r_R r_A) → Prop}
    {c' : RAMCfg (linkRegs r_R r_A)}
    (hv : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) c'.pc)
    (hz : c'.data.regs regZero = 0) (ho : c'.data.regs regOne = 1) :
    CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
    CapCfgB mode bootDonePC dBlocks cls capVal c' = c'.data.regs (capReg cls) := by
  have hnot_lt : ¬ c'.pc < bootDonePC := by have := hv.1; omega
  unfold CapCfgInv CapCfgB
  simp only [hnot_lt, ↓reduceIte, hz, ho, true_and]
  rcases hf : findDBlock (queryDispatchLen mode) c'.pc dBlocks with _ | ⟨dPC, rLen, rOutLen, abPC⟩
  · simp
  · have hpc := (validCapTarget_findDBlock hv).2 _ hf
    dsimp only at hpc ⊢
    rw [hpc, Nat.sub_self, isPostDecOffset_zero]
    exact ⟨dispatchTagInv_zero mode c', by simp⟩

/-- Unified single-step obligation inside `wellFormedCapProg_cfgQueryBudget`. -/
private def CapStepPost {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w maxTime bootDonePC : ℕ) (mode : CapMode)
    (p : RAMProgram (linkRegs r_R r_A)) (dBlocks : List (DEntry r_R r_A))
    (clsPred : Fin 4 → spec.Domain → Bool) (cls : Fin 4) (capVal : ℕ)
    (BootInv : RAMCfg (linkRegs r_R r_A) → Prop)
    (c : RAMCfg (linkRegs r_R r_A)) : Prop :=
  (∀ {c' : RAMCfg (linkRegs r_R r_A)},
    RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
    CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
    CapCfgB mode bootDonePC dBlocks cls capVal c' ≤
      CapCfgB mode bootDonePC dBlocks cls capVal c) ∧
  (∀ {ptr len outR outLen : Fin (linkRegs r_R r_A)} {q : spec.Domain} {rem : List Bool},
    p[c.pc]? = some (.query ptr len outR outLen) →
    BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
    clsPred cls q = true →
    1 ≤ CapCfgB mode bootDonePC dBlocks cls capVal c ∧
    ∀ {c' : RAMCfg (linkRegs r_R r_A)},
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      CapCfgB mode bootDonePC dBlocks cls capVal c' + 1 ≤
        CapCfgB mode bootDonePC dBlocks cls capVal c)

private theorem capStep_outside {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q maxTime bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    {clsPred : Fin 4 → spec.Domain → Bool} {cls : Fin 4} {capVal : ℕ}
    {BootInv : RAMCfg (linkRegs r_R r_A) → Prop} {c : RAMCfg (linkRegs r_R r_A)}
    (hWF : WellFormedDispatchProg w n_q mode p bootDonePC dBlocks)
    (hboot : ¬ c.pc < bootDonePC)
    (hz : c.data.regs regZero = 0) (ho : c.data.regs regOne = 1)
    (hf : findDBlock (queryDispatchLen mode) c.pc dBlocks = none) :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
  have hBC : CapCfgB mode bootDonePC dBlocks cls capVal c = c.data.regs (capReg cls) := by
    simp [CapCfgB, hboot, hf]
  by_cases hp_lt : c.pc < p.length
  · have hInert := hWF.inert_outside c.pc hp_lt (by omega) (findDBlock_eq_none_iff.1 hf)
    have hp_eq : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hp_lt
    have hFall := validCapTarget_fallthrough (by omega : bootDonePC ≤ c.pc) hf
    have stepSet : ∀ {c' : RAMCfg (linkRegs r_R r_A)} {d : Fin (linkRegs r_R r_A)} {v : ℕ},
        isProtectedCapReg d = false → c'.pc = c.pc + 1 → c'.data = c.data.set d v →
        CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
        CapCfgB mode bootDonePC dBlocks cls capVal c' ≤ CapCfgB mode bootDonePC dBlocks cls capVal c := by
      intro c' d v hProt hpc' hd'
      obtain ⟨hZ, hO⟩ := not_protected_ne_zero_one hProt
      obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) (hpc' ▸ hFall)
        (by simp [hd', RAMData.set, Function.update_of_ne hZ.symm, hz])
        (by simp [hd', RAMData.set, Function.update_of_ne hO.symm, ho])
      exact ⟨hI', by rw [hB', hBC]; simp [hd', RAMData.set, Function.update_of_ne (not_protected_ne_capReg hProt cls).symm]⟩
    have stepSame : ∀ {c' : RAMCfg (linkRegs r_R r_A)},
        ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) c'.pc → c'.data.regs = c.data.regs →
        CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
        CapCfgB mode bootDonePC dBlocks cls capVal c' ≤ CapCfgB mode bootDonePC dBlocks cls capVal c := by
      intro c' hv' hr'
      obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) hv' (hr' ▸ hz) (hr' ▸ ho)
      exact ⟨hI', by rw [hB', hBC, hr']⟩
    refine ⟨fun {c'} hst => ?_, fun {ptr len o ol q rem} hq _ _ => by rw [hp_eq] at hq; injection hq with hq'; rw [hq'] at hInert; exact False.elim hInert⟩
    cases hI : p[c.pc] with
    | const d v => rw [hI] at hInert; obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | copy d s => rw [hI] at hInert; obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | bin op d i1 i2 => rw [hI] at hInert; obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | load d a => rw [hI] at hInert; obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | rand d s => rw [hI] at hInert; obtain ⟨_, _, hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | store a s => obtain ⟨hpc', hr', _⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSame (hpc' ▸ hFall) hr'
    | jump t => rw [hI] at hInert; obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSame (hpc' ▸ hInert) (congrArg RAMData.regs hd')
    | branch cnd t =>
        rw [hI] at hInert; obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
        exact stepSame (by split_ifs at hpc' <;> [exact hpc' ▸ hInert; exact hpc' ▸ hFall]) (congrArg RAMData.regs hd')
    | query _ _ _ _ => rw [hI] at hInert; exact False.elim hInert
    | «macro» _ _ _ _ _ => exact False.elim (next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)))
    | halt _ _ => exact False.elim (next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)))
  · have hp_none : p[c.pc]? = none := List.getElem?_eq_none (by omega)
    refine ⟨fun {c'} hst => ?_, fun hq _ _ => by rw [hp_none] at hq; cases hq⟩
    unfold ramStepWithin at hst; simp [hp_none] at hst

private theorem capStep_leaf {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    {clsPred : Fin 4 → spec.Domain → Bool} {cls : Fin 4} {capVal : ℕ}
    {BootInv : RAMCfg (linkRegs r_R r_A) → Prop} {c : RAMCfg (linkRegs r_R r_A)}
    {dPC k : ℕ} {rLen rOutLen : Fin (linkRegs r_R r_A)} {abortPC : ℕ}
    (hMode : ModeSpec mode spec w clsPred) (hCls : cls.val < modeNumClasses mode)
    (hProtOut : isProtectedCapReg rOutLen = false)
    (hAbValid : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) abortPC)
    (hDoneValid : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst)
      (dPC + queryDispatchLen mode))
    (hpc_k : c.pc = dPC + k) (hz : c.data.regs regZero = 0) (ho : c.data.regs regOne = 1)
    (hBC : CapCfgB mode bootDonePC dBlocks cls capVal c =
      c.data.regs (capReg cls) + if isPostDecOffset mode cls k then 1 else 0)
    (mkInt : ∀ (c' : RAMCfg (linkRegs r_R r_A)) (k' : ℕ),
      k' < queryDispatchLen mode → c'.pc = dPC + k' →
      c'.data.regs regZero = 0 → c'.data.regs regOne = 1 →
      DispatchTagInv mode k' c' →
      CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
      CapCfgB mode bootDonePC dBlocks cls capVal c' =
        c'.data.regs (capReg cls) + if isPostDecOffset mode cls k' then 1 else 0)
    (noQ : ∀ {ins : RAMInstr (linkRegs r_R r_A)},
      p[c.pc]? = some ins → (∀ ptr len o ol, ins ≠ .query ptr len o ol) →
      ∀ {ptr len outR outLen : Fin (linkRegs r_R r_A)} {q : spec.Domain} {rem : List Bool},
        p[c.pc]? = some (.query ptr len outR outLen) →
        BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
        clsPred cls q = true →
        1 ≤ CapCfgB mode bootDonePC dBlocks cls capVal c ∧
        ∀ {c' : RAMCfg (linkRegs r_R r_A)},
          RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
          CapCfgB mode bootDonePC dBlocks cls capVal c' + 1 ≤
            CapCfgB mode bootDonePC dBlocks cls capVal c)
    (clsL : Fin 4) (s : ℕ)
    (hs4 : s + 4 ≤ queryDispatchLen mode) (hsk : s ≤ k) (hks : k < s + 4)
    (hGetTag : ∀ u < 3, k = s + u →
      leafBitTag mode clsL (c.data.mem (c.data.regs regTmp1)) ∧
      (u = 1 → 1 ≤ c.data.regs (capReg clsL)))
    (hMkTag : ∀ {c' : RAMCfg (linkRegs r_R r_A)} (u : ℕ), u < 3 →
      leafBitTag mode clsL (c'.data.mem (c'.data.regs regTmp1)) →
      (u = 1 → 1 ≤ c'.data.regs (capReg clsL)) →
      DispatchTagInv mode (s + u) c')
    (hTag3 : DispatchTagInv (r_R := r_R) (r_A := r_A) mode (s + 3) = (fun _ => True))
    (hPDO : ∀ u < 4, isPostDecOffset mode cls (s + u) = decide (cls.val = clsL.val ∧ u = 2))
    (hLeaf : ProgAt p (dPC + s) (capLeafCode rLen rOutLen clsL abortPC (dPC + queryDispatchLen mode))) :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
  obtain ⟨u, hu, hk_eq⟩ : ∃ u < 4, k = s + u := ⟨k - s, by omega, by omega⟩
  have hpc_su : c.pc = dPC + s + u := by omega
  rcases u with _ | _ | _ | _ | _
  · have hp : p[c.pc]? = some (.branch (.eq (capReg clsL) regZero) abortPC) := by
      rw [hpc_su]; simpa [capLeafCode] using hLeaf 0 (by simp)
    have hPDO0 : isPostDecOffset mode cls k = false := by
      rw [hk_eq, hPDO 0 (by decide)]; simp
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    have hpc'' : c'.pc = if c.data.regs (capReg clsL) = c.data.regs regZero then
        abortPC else c.pc + 1 := by simpa [evalCond] using hpc'
    by_cases heq0 : c.data.regs (capReg clsL) = c.data.regs regZero
    · rw [ite_eq_left_iff.2 fun h => absurd heq0 h] at hpc''
      obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal)
        (BootInv := BootInv) (hpc'' ▸ hAbValid) (by rw [hd']; exact hz) (by rw [hd']; exact ho)
      exact ⟨hI', by rw [hB', hBC, hPDO0, hd']; simp⟩
    · rw [ite_eq_right_iff.2 fun h => absurd h heq0] at hpc''
      have hpos : 1 ≤ c.data.regs (capReg clsL) := by omega
      have htg := (hGetTag 0 (by decide) hk_eq).1
      obtain ⟨hI', hB'⟩ := mkInt c' (s + 1) (by omega) (by omega)
        (by rw [hd']; exact hz) (by rw [hd']; exact ho)
        (hMkTag 1 (by decide) (by rw [hd']; exact htg) (fun _ => by rw [hd']; exact hpos))
      have hPDO1 : isPostDecOffset mode cls (s + 1) = false := by
        rw [hPDO 1 (by decide)]; simp
      exact ⟨hI', by rw [hB', hBC, hPDO0, hPDO1, hd']⟩
  · have hp : p[c.pc]? = some (.bin .sub (capReg clsL) (capReg clsL) regOne) := by
      rw [hpc_su]; simpa [capLeafCode] using hLeaf 1 (by simp)
    have hPDO1 : isPostDecOffset mode cls k = false := by
      rw [hk_eq, hPDO 1 (by decide)]; simp
    obtain ⟨htg, hpos_fn⟩ := hGetTag 1 (by decide) hk_eq
    have hpos := hpos_fn rfl
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    have hNeZ : regZero ≠ (capReg clsL : Fin (linkRegs r_R r_A)) :=
      (capReg_ne_sys (r_R := r_R) (r_A := r_A) clsL (k := 0) (hk := by decide)
        (by decide) (by decide) (by decide) (by decide)).symm
    have hNeO : regOne ≠ (capReg clsL : Fin (linkRegs r_R r_A)) :=
      (capReg_ne_sys (r_R := r_R) (r_A := r_A) clsL (k := 1) (hk := by decide)
        (by decide) (by decide) (by decide) (by decide)).symm
    have hNeT1 : regTmp1 ≠ (capReg clsL : Fin (linkRegs r_R r_A)) :=
      (capReg_ne_sys (r_R := r_R) (r_A := r_A) clsL (k := 16) (hk := by decide)
        (by decide) (by decide) (by decide) (by decide)).symm
    have htg' : leafBitTag mode clsL (c'.data.mem (c'.data.regs regTmp1)) := by
      simpa [hd', RAMData.set, Function.update_of_ne hNeT1] using htg
    obtain ⟨hI', hB'⟩ := mkInt c' (s + 2) (by omega) (by omega)
      (by simp [hd', RAMData.set, Function.update_of_ne hNeZ, hz])
      (by simp [hd', RAMData.set, Function.update_of_ne hNeO, ho])
      (hMkTag 2 (by decide) htg' (by omega))
    refine ⟨hI', ?_⟩
    rw [hB', hBC, hPDO1, hPDO 2 (by decide)]
    by_cases hcls_eq : clsL = cls
    · subst hcls_eq
      simp [hd', RAMData.set, RAMBinOp.eval, ho]
      omega
    · have hne_val : cls.val ≠ clsL.val := fun h => hcls_eq (Fin.ext h.symm)
      have hne_reg : capReg cls ≠ (capReg clsL : Fin (linkRegs r_R r_A)) :=
        fun h => hcls_eq (capReg_injective h.symm)
      simp [hne_val, hd', RAMData.set, Function.update_of_ne hne_reg]
  · have hp : p[c.pc]? = some (.query regTmp1 rLen regTmp2 rOutLen) := by
      rw [hpc_su]; simpa [capLeafCode] using hLeaf 2 (by simp)
    have htg := (hGetTag 2 (by decide) hk_eq).1
    obtain ⟨hOutZ, hOutO⟩ := not_protected_ne_zero_one hProtOut
    have hOutC := not_protected_ne_capReg hProtOut cls
    have hPDO2 : isPostDecOffset mode cls k = decide (cls.val = clsL.val) := by
      rw [hk_eq, hPDO 2 (by decide)]; simp
    have hPDO3 : isPostDecOffset mode cls (s + 3) = false := by
      rw [hPDO 3 (by decide)]; simp
    have stepQ : ∀ {c' : RAMCfg (linkRegs r_R r_A)},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
        CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
        CapCfgB mode bootDonePC dBlocks cls capVal c' = c.data.regs (capReg cls) := by
      intro c' hst
      obtain ⟨_, _, nBits, m', _, hpc', hd'⟩ := next_of_ramStepWithin hst hp
      obtain ⟨hI', hB'⟩ := mkInt c' (s + 3) (by omega) (by omega)
        (by simp [hd', Function.update_of_ne hOutZ.symm, hz])
        (by simp [hd', Function.update_of_ne hOutO.symm, ho])
        (by rw [hTag3]; trivial)
      refine ⟨hI', ?_⟩
      rw [hB', hPDO3]
      simp [hd', Function.update_of_ne hOutC.symm]
    refine ⟨fun {c'} hst => ?_, fun {ptr len o ol q rem} hq hDec hPq => ?_⟩
    · obtain ⟨hI', hB'⟩ := stepQ hst
      exact ⟨hI', by rw [hB', hBC]; omega⟩
    · rw [hp] at hq
      injection hq with hq'
      injection hq' with hptr hlen _ _
      subst hptr; subst hlen
      by_cases hcls_eq : clsL = cls
      · subst hcls_eq
        simp at hPDO2
        refine ⟨by rw [hBC, hPDO2]; simp, fun {c'} hst => ?_⟩
        rw [(stepQ hst).2, hBC, hPDO2]; simp
      · exfalso
        have htg_cls := hMode.decode_tag hCls hDec hPq
        exact leafBitTag_disjoint hcls_eq htg htg_cls
  · have hp : p[c.pc]? = some (.jump (dPC + queryDispatchLen mode)) := by
      rw [hpc_su]; simpa [capLeafCode] using hLeaf 3 (by simp)
    have hPDO3 : isPostDecOffset mode cls k = false := by
      rw [hk_eq, hPDO 3 (by decide)]; simp
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal)
      (BootInv := BootInv) (hpc' ▸ hDoneValid) (by rw [hd']; exact hz) (by rw [hd']; exact ho)
    exact ⟨hI', by rw [hB', hBC, hPDO3, hd']; simp⟩
  · omega

set_option maxHeartbeats 600000 in
/-- **Main syntactic `CfgQueryBudget` theorem (`wellFormedCapProg_cfgQueryBudget`):**
any `WellFormedCapProg` satisfies `CfgQueryBudget` for `(clsPred cls)` with initial budget
`≤ capVal` at `pc = 0`. -/
theorem wellFormedCapProg_cfgQueryBudget {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q maxTime bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    {clsPred : Fin 4 → spec.Domain → Bool} {cls : Fin 4} {capVal : ℕ}
    {BootInv : RAMCfg (linkRegs r_R r_A) → Prop}
    (hCap : WellFormedCapProg spec w n_q maxTime mode p bootDonePC dBlocks clsPred cls capVal BootInv) :
    CfgQueryBudget spec w p maxTime (clsPred cls)
      (CapCfgInv mode bootDonePC dBlocks BootInv)
      (CapCfgB mode bootDonePC dBlocks cls capVal) ∧
    ∀ c₀ : RAMCfg (linkRegs r_R r_A), c₀.pc = 0 →
      CapCfgInv mode bootDonePC dBlocks BootInv c₀ ∧
      CapCfgB mode bootDonePC dBlocks cls capVal c₀ ≤ capVal := by
  have hWF := hCap.wf_dispatch
  have hBoot := hCap.boot_ok
  have hMode := hCap.mode_ok
  have hCls := hCap.cls_lt
  have hStepAll :
      ∀ {c : RAMCfg (linkRegs r_R r_A)},
        CapCfgInv mode bootDonePC dBlocks BootInv c →
        CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
    intro c hInv
    by_cases hboot : c.pc < bootDonePC
    · have hBInv : BootInv c := by simpa [CapCfgInv, hboot] using hInv
      have hBC : CapCfgB mode bootDonePC dBlocks cls capVal c = capVal := by simp [CapCfgB, hboot]
      refine ⟨fun {c'} hst => ?_, fun {ptr len o ol _ _} hp _ _ => absurd hp (hBoot.no_query c.pc hboot ptr len o ol)⟩
      rcases hBoot.step_boot hboot hBInv hst with ⟨hlt', hBI'⟩ | ⟨heq', hz', ho', hcap'⟩
      · exact ⟨by simp [CapCfgInv, hlt', hBI'], by simp [CapCfgB, hlt', hboot]⟩
      · have hv' : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) c'.pc :=
          ⟨by omega, fun dPC hd ⟨h1, _⟩ => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd; have := hWF.blocks_ge b hb; omega⟩
        obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) hv' hz' ho'
        exact ⟨hI', by rw [hB', hBC]; exact hcap'⟩
    · have hPost : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 ∧
          match findDBlock (queryDispatchLen mode) c.pc dBlocks with
          | none => True
          | some (dPC, _, _, _) => DispatchTagInv mode (c.pc - dPC) c := by simpa [CapCfgInv, hboot] using hInv
      rcases hPost with ⟨hz, ho, hTag⟩
      rcases hf : findDBlock (queryDispatchLen mode) c.pc dBlocks with _ | blk
      · exact capStep_outside hWF hboot hz ho hf
      · obtain ⟨hmem, hge_d, hlt_d⟩ := findDBlock_some_mem hf
        rcases blk with ⟨dPC, rLen, rOutLen, abortPC⟩
        dsimp only at hge_d hlt_d
        rcases hWF.blocks_ok (dPC, rLen, rOutLen, abortPC) hmem with ⟨hProg, hProtOut, _, _, _, hAbValid⟩
        have hDoneValid := validCapTarget_donePC hWF.blocks_ge hWF.blocks_disj hmem
        dsimp only at hDoneValid
        obtain ⟨k, hpc_k⟩ : ∃ k, c.pc = dPC + k := ⟨c.pc - dPC, by omega⟩
        have hk_sub : c.pc - dPC = k := by omega
        rw [hf] at hTag; dsimp only at hTag; rw [hk_sub] at hTag
        have hk_lt : k < queryDispatchLen mode := by omega
        have hBC : CapCfgB mode bootDonePC dBlocks cls capVal c =
            c.data.regs (capReg cls) + if isPostDecOffset mode cls k then 1 else 0 := by simp [CapCfgB, hboot, hf, hk_sub]
        have hAtJ : ∀ j (hj : j < queryDispatchLen mode),
            p[dPC + j]? = some ((queryDispatchCode w n_q mode rLen rOutLen abortPC dPC)[j]'(by rw [queryDispatchCode_length]; exact hj)) :=
          fun j hj => hProg j (by rw [queryDispatchCode_length]; exact hj)
        have mkInt : ∀ (c' : RAMCfg (linkRegs r_R r_A)) (k' : ℕ),
            k' < queryDispatchLen mode → c'.pc = dPC + k' →
            c'.data.regs regZero = 0 → c'.data.regs regOne = 1 → DispatchTagInv mode k' c' →
            CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
            CapCfgB mode bootDonePC dBlocks cls capVal c' =
              c'.data.regs (capReg cls) + if isPostDecOffset mode cls k' then 1 else 0 := by
          intro c' k' hk' hpc' hz' ho' hT'
          have hnot_b' : ¬ c'.pc < bootDonePC := by have := hWF.blocks_ge _ hmem; omega
          have hf' := findDBlock_eq_some_of_mem hWF.blocks_disj hmem (pc := c'.pc) ⟨by omega, by omega⟩
          have hsub' : c'.pc - dPC = k' := by omega
          exact ⟨by simp [CapCfgInv, hnot_b', hz', ho', hf', hsub', hT'], by simp [CapCfgB, hnot_b', hf', hsub']⟩
        have noQ : ∀ {ins : RAMInstr (linkRegs r_R r_A)},
            p[c.pc]? = some ins → (∀ ptr len o ol, ins ≠ .query ptr len o ol) →
            ∀ {ptr len outR outLen : Fin (linkRegs r_R r_A)} {q : spec.Domain} {rem : List Bool},
              p[c.pc]? = some (.query ptr len outR outLen) →
              BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
              clsPred cls q = true →
              1 ≤ CapCfgB mode bootDonePC dBlocks cls capVal c ∧
              ∀ {c' : RAMCfg (linkRegs r_R r_A)},
                RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
                CapCfgB mode bootDonePC dBlocks cls capVal c' + 1 ≤ CapCfgB mode bootDonePC dBlocks cls capVal c := by
          intro ins hp hne _ _ _ _ _ _ hq _ _; rw [hp] at hq; injection hq with hq'; exact absurd hq' (hne _ _ _ _)
        by_cases hk0 : k = 0
        · have hp : p[c.pc]? = some (.const regTmp3 (min n_q (2 ^ w - 1))) := by rw [hpc_k, hk0]; cases mode <;> exact hAtJ 0 (by decide)
          refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
          obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
          have hProtT3 : isProtectedCapReg (regTmp3 : Fin (linkRegs r_R r_A)) = false :=
            not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          obtain ⟨hZ, hO⟩ := not_protected_ne_zero_one hProtT3
          obtain ⟨hI', hB'⟩ := mkInt c' 1 (by cases mode <;> simp [queryDispatchLen]) (by omega)
            (by simp [hd', RAMData.set, Function.update_of_ne hZ.symm, hz])
            (by simp [hd', RAMData.set, Function.update_of_ne hO.symm, ho]) (dispatchTagInv_one mode c')
          exact ⟨hI', by rw [hB', hBC, hk0, isPostDecOffset_zero, isPostDecOffset_one]; simp [hd', RAMData.set, Function.update_of_ne (not_protected_ne_capReg hProtT3 cls).symm]⟩
        · by_cases hk1 : k = 1
          · have hp : p[c.pc]? = some (.branch (.lt regTmp3 rLen) abortPC) := by rw [hpc_k, hk1]; cases mode <;> exact hAtJ 1 (by decide)
            refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
            obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
            split_ifs at hpc'
            · obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) (hpc' ▸ hAbValid) (by rw [hd']; exact hz) (by rw [hd']; exact ho)
              exact ⟨hI', by rw [hB', hBC, hk1, isPostDecOffset_one, hd']; simp⟩
            · obtain ⟨hI', hB'⟩ := mkInt c' 2 (by cases mode <;> simp [queryDispatchLen]) (by omega) (by rw [hd']; exact hz) (by rw [hd']; exact ho) (dispatchTagInv_two mode c')
              exact ⟨hI', by rw [hB', hBC, hk1, isPostDecOffset_one, isPostDecOffset_two, hd']⟩
          · have hNotUncapped : mode ≠ .uncapped := by intro hm; subst hm; simp [modeNumClasses] at hCls
            have leafCap := capStep_leaf (rLen := rLen) hMode hCls hProtOut hAbValid hDoneValid hpc_k hz ho hBC mkInt noQ
            have hCurZ : regZero ≠ (regCur : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
            have hCurO : regOne ≠ (regCur : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
            have hCurT1 : regTmp1 ≠ (regCur : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
            have hCurC : capReg cls ≠ (regCur : Fin (linkRegs r_R r_A)) := capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)
            have hT3Z : regZero ≠ (regTmp3 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
            have hT3O : regOne ≠ (regTmp3 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
            have hT3T1 : regTmp1 ≠ (regTmp3 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
            have hT3Cur : regCur ≠ (regTmp3 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
            have hT3C : capReg cls ≠ (regTmp3 : Fin (linkRegs r_R r_A)) := capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)
            have stepSet : ∀ (k' : ℕ) (hk' : k' < queryDispatchLen mode) (hk1' : k + 1 = k')
                (hPD0 : isPostDecOffset mode cls k = false) (hPD1 : isPostDecOffset mode cls k' = false)
                (d : Fin (linkRegs r_R r_A)) (hdZ : regZero ≠ d) (hdO : regOne ≠ d) (hdC : capReg cls ≠ d)
                (ins : RAMInstr (linkRegs r_R r_A)) (hp : p[c.pc]? = some ins)
                (hne : ∀ ptr len o ol, ins ≠ .query ptr len o ol)
                (hStep : ∀ {c'}, RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
                  c'.pc = dPC + k' ∧ (∃ v, c'.data = c.data.set d v) ∧ DispatchTagInv mode k' c'),
                CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
              intro k' hk' _ hPD0 hPD1 d hdZ hdO hdC _ hp hne hStep
              refine ⟨fun {c'} hst => ?_, noQ hp hne⟩
              obtain ⟨hpc', ⟨v, hd'⟩, hT'⟩ := hStep hst
              obtain ⟨hI', hB'⟩ := mkInt c' k' hk' hpc' (by simp [hd', RAMData.set, Function.update_of_ne hdZ, hz])
                (by simp [hd', RAMData.set, Function.update_of_ne hdO, ho]) hT'
              exact ⟨hI', by rw [hB', hBC, hPD0, hPD1]; simp [hd', RAMData.set, Function.update_of_ne hdC]⟩
            have stepBr : ∀ (t f : ℕ) (ht : t < queryDispatchLen mode) (hf_lt : f < queryDispatchLen mode)
                (hf1 : k + 1 = f) (hPD0 : isPostDecOffset mode cls k = false)
                (hPDt : isPostDecOffset mode cls t = false) (hPDf : isPostDecOffset mode cls f = false)
                (hp : p[c.pc]? = some (.branch (.eq regTmp3 regZero) (dPC + t)))
                (hTrue : ∀ {c'}, c'.data = c.data → c.data.regs regTmp3 = 0 → DispatchTagInv mode t c')
                (hFalse : ∀ {c'}, c'.data = c.data → c.data.regs regTmp3 ≠ 0 → DispatchTagInv mode f c'),
                CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
              intro t f ht hf_lt hf1 hPD0 hPDt hPDf hp hTrue hFalse
              refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
              obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
              have hpc'' : c'.pc = if c.data.regs regTmp3 = c.data.regs regZero then dPC + t else c.pc + 1 := by simpa [evalCond] using hpc'
              by_cases hb : c.data.regs regTmp3 = c.data.regs regZero
              · rw [ite_eq_left_iff.2 fun h => absurd hb h] at hpc''
                obtain ⟨hI', hB'⟩ := mkInt c' t ht (by omega) (by rw [hd']; exact hz) (by rw [hd']; exact ho) (hTrue hd' (hb.trans hz))
                exact ⟨hI', by rw [hB', hBC, hPD0, hPDt, hd']⟩
              · rw [ite_eq_right_iff.2 fun h => absurd h hb] at hpc''
                obtain ⟨hI', hB'⟩ := mkInt c' f hf_lt (by omega) (by rw [hd']; exact hz) (by rw [hd']; exact ho) (hFalse hd' (by rw [← hz]; exact hb))
                exact ⟨hI', by rw [hB', hBC, hPD0, hPDf, hd']⟩
            have tb0_of : ∀ {w0 : ℕ}, c.data.regs regTmp3 = w0 &&& 1 → (c.data.regs regTmp3 = 0 → w0.testBit 0 = false) ∧ (c.data.regs regTmp3 ≠ 0 → w0.testBit 0 = true) :=
              fun {w0} hE => ⟨fun h0 => (and_one_eq_zero_iff w0).1 (hE ▸ h0), fun hne => by cases h : w0.testBit 0 <;> [exact absurd ((and_one_eq_zero_iff w0).2 h) (hE ▸ hne); rfl]⟩
            have tb1_of : ∀ {w0 : ℕ}, c.data.regs regTmp3 = w0 &&& 2 → (c.data.regs regTmp3 = 0 → w0.testBit 1 = false) ∧ (c.data.regs regTmp3 ≠ 0 → w0.testBit 1 = true) :=
              fun {w0} hE => ⟨fun h0 => (and_two_eq_zero_iff w0).1 (hE ▸ h0), fun hne => by cases h : w0.testBit 1 <;> [exact absurd ((and_two_eq_zero_iff w0).2 h) (hE ▸ hne); rfl]⟩
            cases mode with
            | uncapped => exact absurd rfl hNotUncapped
            | one =>
                refine leafCap 0 2 (by decide) (by omega) hk_lt
                  (fun u _ hk_eq => ⟨by simp [leafBitTag], fun hu1 => by subst hu1; exact hTag hk_eq⟩)
                  (fun _ _ _ hpos => by dsimp [DispatchTagInv]; intro h3; exact hpos (by omega))
                  (by funext c'; simp [DispatchTagInv])
                  (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                  (fun i hi => by rw [show dPC + 2 + i = dPC + (2 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
            | twoSum =>
                by_cases hk5 : k < 5
                · rcases hk_val : k with _ | _ | _ | _ | _ | _
                  any_goals omega
                  · refine stepSet 3 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regCur hCurZ hCurO hCurC (.load regCur regTmp1)
                      (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by simp [DispatchTagInv, hd', RAMData.set, Function.update_of_ne hCurT1]⟩
                  · refine stepSet 4 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.bin .and regTmp3 regCur regOne)
                      (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by simp [DispatchTagInv, hd', RAMData.set, RAMBinOp.eval, Function.update_of_ne hT3T1, hTag.1 hk_val, ho]⟩
                  · have hA := tb0_of (hTag.2.1 hk_val)
                    refine stepBr 9 5 (by decide) (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) (by simp [isPostDecOffset])
                      (by rw [hpc_k, hk_val, show dPC + 9 = dPC + 2 + 7 by omega]; exact hAtJ 4 (by decide))
                      (fun hd' h0 => by simp [DispatchTagInv, leafBitTag, hd', hA.1 h0])
                      (fun hd' hne => by simp [DispatchTagInv, leafBitTag, hd', hA.2 hne])
                · by_cases hk9 : k < 9
                  · refine leafCap 1 5 (by decide) (by omega) hk9
                      (fun _ _ _ => by obtain ⟨htg, hp6⟩ := hTag.2.2.1 (by omega); exact ⟨htg, fun hu1 => hp6 (by omega)⟩)
                      (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, fun _ => ⟨htg, fun h6 => hp1 (by omega)⟩, by omega⟩)
                      (by funext c'; simp [DispatchTagInv])
                      (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                      (fun i hi => by rw [show dPC + 5 + i = dPC + (5 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
                  · refine leafCap 0 9 (by decide) (by omega) hk_lt
                      (fun _ _ _ => by obtain ⟨htg, hp10⟩ := hTag.2.2.2 (by omega); exact ⟨htg, fun hu1 => hp10 (by omega)⟩)
                      (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, by omega, fun _ => ⟨htg, fun h10 => hp1 (by omega)⟩⟩)
                      (by funext c'; simp [DispatchTagInv])
                      (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                      (fun i hi => by rw [show dPC + 9 + i = dPC + (9 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
            | threeRightSum =>
                by_cases hk8 : k < 8
                · rcases hk_val : k with _ | _ | _ | _ | _ | _ | _ | _ | _
                  any_goals omega
                  · refine stepSet 3 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regCur hCurZ hCurO hCurC (.load regCur regTmp1)
                      (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨fun _ => by simp [hd', RAMData.set, Function.update_of_ne hCurT1], by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
                  · refine stepSet 4 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.bin .and regTmp3 regCur regOne)
                      (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨by omega, fun _ => by simp [hd', RAMData.set, RAMBinOp.eval, Function.update_of_ne hT3T1, Function.update_of_ne hT3Cur, hTag.1 hk_val, ho], by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
                  · obtain ⟨hCurEq, hAndEq⟩ := hTag.2.1 hk_val; have hA := tb0_of hAndEq
                    refine stepBr 16 5 (by decide) (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) (by simp [isPostDecOffset])
                      (by rw [hpc_k, hk_val, show dPC + 16 = dPC + 2 + 14 by omega]; exact hAtJ 4 (by decide))
                      (fun hd' h0 => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by simp [leafBitTag, hd', hA.1 h0], by omega⟩⟩)
                      (fun hd' hne => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, fun _ => ⟨by rw [hd']; exact hA.2 hne, by rw [hd']; exact hCurEq⟩, by omega, by omega, by omega, by omega, by omega⟩)
                  · obtain ⟨htb0, hCurEq⟩ := hTag.2.2.1 hk_val
                    refine stepSet 6 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.const regTmp3 2)
                      (by rw [hpc_k, hk_val]; exact hAtJ 5 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 5 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, fun _ => by simp [hd', RAMData.set, Function.update_of_ne hT3T1, Function.update_of_ne hT3Cur, htb0, hCurEq], by omega, by omega, by omega, by omega⟩⟩
                  · obtain ⟨htb0, hCurEq, hT3Eq⟩ := hTag.2.2.2.1 hk_val
                    refine stepSet 7 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.bin .and regTmp3 regCur regTmp3)
                      (by rw [hpc_k, hk_val]; exact hAtJ 6 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 6 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, fun _ => by simp [hd', RAMData.set, RAMBinOp.eval, Function.update_of_ne hT3T1, htb0, hCurEq, hT3Eq], by omega, by omega, by omega⟩⟩
                  · obtain ⟨htb0, hAnd2⟩ := hTag.2.2.2.2.1 hk_val; have hA := tb1_of hAnd2
                    refine stepBr 12 8 (by decide) (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) (by simp [isPostDecOffset])
                      (by rw [hpc_k, hk_val, show dPC + 12 = dPC + 2 + 10 by omega]; exact hAtJ 7 (by decide))
                      (fun hd' h0 => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by simp [leafBitTag, hd', htb0, hA.1 h0], by omega⟩, by omega⟩)
                      (fun hd' hne => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by simp [leafBitTag, hd', htb0, hA.2 hne], by omega⟩, by omega, by omega⟩)
                · by_cases hk12 : k < 12
                  · refine leafCap 2 8 (by decide) (by omega) hk12
                      (fun _ _ _ => by obtain ⟨htg, hp9⟩ := hTag.2.2.2.2.2.1 (by omega); exact ⟨htg, fun hu1 => hp9 (by omega)⟩)
                      (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ => ⟨htg, fun h9 => hp1 (by omega)⟩, by omega, by omega⟩)
                      (by funext c'; simp [DispatchTagInv])
                      (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                      (fun i hi => by rw [show dPC + 8 + i = dPC + (8 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
                  · by_cases hk16 : k < 16
                    · refine leafCap 1 12 (by decide) (by omega) hk16
                        (fun _ _ _ => by obtain ⟨htg, hp13⟩ := hTag.2.2.2.2.2.2.1 (by omega); exact ⟨htg, fun hu1 => hp13 (by omega)⟩)
                        (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨htg, fun h13 => hp1 (by omega)⟩, by omega⟩)
                        (by funext c'; simp [DispatchTagInv])
                        (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                        (fun i hi => by rw [show dPC + 12 + i = dPC + (12 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
                    · refine leafCap 0 16 (by decide) (by omega) hk_lt
                        (fun _ _ _ => by obtain ⟨htg, hp17⟩ := hTag.2.2.2.2.2.2.2 (by omega); exact ⟨htg, fun hu1 => hp17 (by omega)⟩)
                        (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨htg, fun h17 => hp1 (by omega)⟩⟩)
                        (by funext c'; simp [DispatchTagInv])
                        (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                        (fun i hi => by rw [show dPC + 16 + i = dPC + (16 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
            | fourSum2 =>
                by_cases hk8 : k < 8
                · rcases hk_val : k with _ | _ | _ | _ | _ | _ | _ | _ | _
                  any_goals omega
                  · refine stepSet 3 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regCur hCurZ hCurO hCurC (.load regCur regTmp1)
                      (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 2 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨fun _ => by simp [hd', RAMData.set, Function.update_of_ne hCurT1], by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
                  · refine stepSet 4 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.bin .and regTmp3 regCur regOne)
                      (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 3 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨by omega, fun _ => by simp [hd', RAMData.set, RAMBinOp.eval, Function.update_of_ne hT3T1, Function.update_of_ne hT3Cur, hTag.1 hk_val, ho], by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
                  · obtain ⟨hCurEq, hAndEq⟩ := hTag.2.1 hk_val; have hA := tb0_of hAndEq
                    refine stepBr 16 5 (by decide) (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) (by simp [isPostDecOffset])
                      (by rw [hpc_k, hk_val, show dPC + 16 = dPC + 2 + 14 by omega]; exact hAtJ 4 (by decide))
                      (fun hd' h0 => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by rw [hd']; exact hA.1 h0, by rw [hd']; exact hCurEq⟩, by omega, by omega, by omega, by omega⟩)
                      (fun hd' hne => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, fun _ => ⟨by rw [hd']; exact hA.2 hne, by rw [hd']; exact hCurEq⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
                  · obtain ⟨htb0, hCurEq⟩ := hTag.2.2.1 hk_val
                    refine stepSet 6 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.const regTmp3 2)
                      (by rw [hpc_k, hk_val]; exact hAtJ 5 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 5 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, fun _ => by simp [hd', RAMData.set, Function.update_of_ne hT3T1, Function.update_of_ne hT3Cur, htb0, hCurEq], by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
                  · obtain ⟨htb0, hCurEq, hT3Eq⟩ := hTag.2.2.2.1 hk_val
                    refine stepSet 7 (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.bin .and regTmp3 regCur regTmp3)
                      (by rw [hpc_k, hk_val]; exact hAtJ 6 (by decide)) (by simp) fun hst => ?_
                    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_k, hk_val]; exact hAtJ 6 (by decide))
                    exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, fun _ => by simp [hd', RAMData.set, RAMBinOp.eval, Function.update_of_ne hT3T1, htb0, hCurEq, hT3Eq], by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
                  · obtain ⟨htb0, hAnd2⟩ := hTag.2.2.2.2.1 hk_val; have hA := tb1_of hAnd2
                    refine stepBr 12 8 (by decide) (by decide) (by omega) (by simp [isPostDecOffset, hk_val]) (by simp [isPostDecOffset]) (by simp [isPostDecOffset])
                      (by rw [hpc_k, hk_val, show dPC + 12 = dPC + 2 + 10 by omega]; exact hAtJ 7 (by decide))
                      (fun hd' h0 => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by simp [leafBitTag, hd', htb0, hA.1 h0], by omega⟩, by omega, by omega, by omega, by omega, by omega⟩)
                      (fun hd' hne => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by simp [leafBitTag, hd', htb0, hA.2 hne], by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩)
                · by_cases hk12 : k < 12
                  · refine leafCap 3 8 (by decide) (by omega) hk12
                      (fun _ _ _ => by obtain ⟨htg, hp9⟩ := hTag.2.2.2.2.2.1 (by omega); exact ⟨htg, fun hu1 => hp9 (by omega)⟩)
                      (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ => ⟨htg, fun h9 => hp1 (by omega)⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩)
                      (by funext c'; simp [DispatchTagInv])
                      (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                      (fun i hi => by rw [show dPC + 8 + i = dPC + (8 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
                  · by_cases hk16 : k < 16
                    · refine leafCap 2 12 (by decide) (by omega) hk16
                        (fun _ _ _ => by obtain ⟨htg, hp13⟩ := hTag.2.2.2.2.2.2.1 (by omega); exact ⟨htg, fun hu1 => hp13 (by omega)⟩)
                        (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨htg, fun h13 => hp1 (by omega)⟩, by omega, by omega, by omega, by omega, by omega⟩)
                        (by funext c'; simp [DispatchTagInv])
                        (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                        (fun i hi => by rw [show dPC + 12 + i = dPC + (12 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
                    · by_cases hk19 : k < 19
                      · obtain ⟨u, hu, hk_eq⟩ : ∃ u < 3, k = 16 + u := ⟨k - 16, by omega, by omega⟩
                        have hpc_u : c.pc = dPC + (16 + u) := by omega
                        rcases u with _ | _ | _ | _
                        · obtain ⟨htb0, hCurEq⟩ := hTag.2.2.2.2.2.2.2.1 hk_eq
                          refine stepSet 17 (by decide) (by omega) (by simp [isPostDecOffset, hk_eq]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.const regTmp3 2)
                            (by rw [hpc_u]; exact hAtJ 16 (by decide)) (by simp) fun hst => ?_
                          obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_u]; exact hAtJ 16 (by decide))
                          exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by simp [hd', RAMData.set, Function.update_of_ne hT3T1, Function.update_of_ne hT3Cur, htb0, hCurEq], by omega, by omega, by omega⟩⟩
                        · obtain ⟨htb0, hCurEq, hT3Eq⟩ := hTag.2.2.2.2.2.2.2.2.1 hk_eq
                          refine stepSet 18 (by decide) (by omega) (by simp [isPostDecOffset, hk_eq]) (by simp [isPostDecOffset]) regTmp3 hT3Z hT3O hT3C (.bin .and regTmp3 regCur regTmp3)
                            (by rw [hpc_u]; exact hAtJ 17 (by decide)) (by simp) fun hst => ?_
                          obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_u]; exact hAtJ 17 (by decide))
                          exact ⟨by omega, ⟨_, hd'⟩, by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by simp [hd', RAMData.set, RAMBinOp.eval, Function.update_of_ne hT3T1, htb0, hCurEq, hT3Eq], by omega, by omega⟩⟩
                        · obtain ⟨htb0, hAnd2⟩ := hTag.2.2.2.2.2.2.2.2.2.1 hk_eq; have hA := tb1_of hAnd2
                          refine stepBr 23 19 (by decide) (by decide) (by omega) (by simp [isPostDecOffset, hk_eq]) (by simp [isPostDecOffset]) (by simp [isPostDecOffset])
                            (by rw [hpc_u, show dPC + 23 = dPC + 2 + 21 by omega]; exact hAtJ 18 (by decide))
                            (fun hd' h0 => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by simp [leafBitTag, hd', htb0, hA.1 h0], by omega⟩⟩)
                            (fun hd' hne => by dsimp only [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by simp [leafBitTag, hd', htb0, hA.2 hne], by omega⟩, by omega⟩)
                        · omega
                      · by_cases hk23 : k < 23
                        · refine leafCap 1 19 (by decide) (by omega) hk23
                            (fun _ _ _ => by obtain ⟨htg, hp20⟩ := hTag.2.2.2.2.2.2.2.2.2.2.1 (by omega); exact ⟨htg, fun hu1 => hp20 (by omega)⟩)
                            (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨htg, fun h20 => hp1 (by omega)⟩, by omega⟩)
                            (by funext c'; simp [DispatchTagInv])
                            (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                            (fun i hi => by rw [show dPC + 19 + i = dPC + (19 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
                        · refine leafCap 0 23 (by decide) (by omega) hk_lt
                            (fun _ _ _ => by obtain ⟨htg, hp24⟩ := hTag.2.2.2.2.2.2.2.2.2.2.2 (by omega); exact ⟨htg, fun hu1 => hp24 (by omega)⟩)
                            (fun _ _ htg hp1 => by dsimp [DispatchTagInv]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨htg, fun h24 => hp1 (by omega)⟩⟩)
                            (by funext c'; simp [DispatchTagInv])
                            (fun u hu => by rcases u with _ | _ | _ | _ | _ <;> first | omega | (dsimp [isPostDecOffset]; simp))
                            (fun i hi => by rw [show dPC + 23 + i = dPC + (23 + i) by omega]; rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega))
  refine ⟨⟨fun hI hst => (hStepAll hI).1 hst |>.1,
           fun hI hst => (hStepAll hI).1 hst |>.2,
           fun hI hp _ _ hDec hPq => (hStepAll hI).2 hp hDec hPq⟩,
          fun c₀ hpc0 => ?_⟩
  have hlt0 : c₀.pc < bootDonePC := hpc0 ▸ hBoot.bootDone_pos
  exact ⟨by simp [CapCfgInv, hlt0, hBoot.init_inv c₀ hpc0], by simp [CapCfgB, hlt0]⟩

theorem isQueryBoundP_evalRAMPhase_of_wellFormed {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q T bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    {clsPred : Fin 4 → spec.Domain → Bool} {cls : Fin 4} {capVal : ℕ}
    {BootInv : RAMCfg (linkRegs r_R r_A) → Prop}
    (hCap : WellFormedCapProg spec w n_q T mode p bootDonePC dBlocks clsPred cls capVal BootInv)
    (snap : RAMSnapshot (linkRegs r_R r_A)) (bs : List Bool) :
    IsQueryBoundP (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)
      (fun t => liftPred (clsPred cls) t = true) capVal := by
  obtain ⟨hB, hInit⟩ := wellFormedCapProg_cfgQueryBudget hCap
  refine isQueryBoundP_evalRAMPhase_of_cfgBudget hB fun c₀ hL => hInit c₀ ?_
  unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl

theorem isQueryBoundP_evalOracleRAM_of_wellFormed {ι : Type} {spec : OracleSpec ι}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q T bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    {clsPred : Fin 4 → spec.Domain → Bool} {cls : Fin 4} {capVal : ℕ}
    {BootInv : RAMCfg (linkRegs r_R r_A) → Prop}
    (hCap : WellFormedCapProg spec w n_q T mode p bootDonePC dBlocks clsPred cls capVal BootInv)
    (dOut : Out) (x : In) :
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun t => liftPred (clsPred cls) t = true) capVal := by
  obtain ⟨hB, hInit⟩ := wellFormedCapProg_cfgQueryBudget hCap
  refine isQueryBoundP_evalOracleRAM_of_cfgBudget hB fun c₀ hL => hInit c₀ ?_
  unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl

/-! ## 6a. `RAMDataFits`, per-query `ansBudget` (`ShortAnsAt`), and pure `OracleComp` coupling -/

/-- Every register and memory cell of `d` holds a `w`-bit word (`< 2 ^ w`). -/
@[expose] def RAMDataFits {r : ℕ} (w : ℕ) (d : RAMData r) : Prop :=
  (∀ i : Fin r, d.regs i < 2 ^ w) ∧ (∀ a : ℕ, d.mem a < 2 ^ w)

private theorem packBitsAux_mem_lt {w : ℕ} :
    ∀ (fuel : ℕ) (bs : List Bool) {u : ℕ}, u ∈ packBitsAux w fuel bs → u < 2 ^ w
  | 0, _, _, h => by simp [packBitsAux] at h
  | _ + 1, [], _, h => by simp [packBitsAux] at h
  | fuel + 1, b :: bs, u, h => by
      simp only [packBitsAux, List.mem_cons] at h
      rcases h with rfl | hrest
      · calc bitsToNat ((b :: bs).take w)
            < 2 ^ ((b :: bs).take w).length := bitsToNat_lt_two_pow _
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)
      · exact packBitsAux_mem_lt fuel ((b :: bs).drop w) hrest

theorem packBits_mem_lt {w : ℕ} (bs : List Bool) {u : ℕ} (hu : u ∈ packBits w bs) :
    u < 2 ^ w :=
  packBitsAux_mem_lt (wordsFor w bs.length) bs hu

private theorem writeWords_lt_of_mem_lt {w : ℕ} {mem : ℕ → ℕ} {base : ℕ} {ws : List ℕ}
    (hMem : ∀ a, mem a < 2 ^ w) (hWs : ∀ u ∈ ws, u < 2 ^ w) (a : ℕ) :
    writeWords mem base ws a < 2 ^ w := by
  unfold writeWords
  split_ifs with hRange
  · have hlt : a - base < ws.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact hWs ws[a - base] (List.getElem_mem hlt)
  · exact hMem a

theorem ramDataFits_empty (w r : ℕ) :
    RAMDataFits w (RAMSnapshot.empty r).data :=
  ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩

theorem ramDataFits_ramLoad {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hSnap : RAMDataFits w snap.data) (hLoad : ramLoad w snap bs = some c₀) :
    RAMDataFits w c₀.data := by
  unfold ramLoad at hLoad
  dsimp only at hLoad
  split_ifs at hLoad with hFits
  cases hLoad
  refine ⟨hSnap.1, writeWords_lt_of_mem_lt hSnap.2 ?_⟩
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hws
  · exact hFits.1
  · exact packBits_mem_lt bs hws

theorem ramDataFits_ramStep {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hFits : RAMDataFits w c.data)
    (hst : st ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    (∀ c', st = .next c' → RAMDataFits w c'.data) ∧
    (∀ out c', st = .halt out c' → RAMDataFits w c'.data) := by
  have setFits : ∀ (d : Fin r) (v : ℕ), Fits w v → RAMDataFits w (c.data.set d v) := fun d v hF =>
    ⟨fun i => by
      by_cases hi : i = d
      · subst hi; simpa [RAMData.set, Fits] using hF
      · simp [RAMData.set, Function.update_of_ne hi, hFits.1 i], hFits.2⟩
  unfold ramStep at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst; subst hst; simp
  · rw [hp] at hst
    cases instr with
    | const d v =>
        dsimp only at hst; split_ifs at hst with hF <;> simp only [support_pure, Set.mem_singleton_iff] at hst <;> subst hst
        · exact ⟨fun _ h => by cases h; exact setFits d v hF, by simp⟩
        · simp
    | copy d s =>
        dsimp only at hst; simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst
        exact ⟨fun _ h => by cases h; exact setFits d _ (hFits.1 s), by simp⟩
    | bin op d j₁ j₂ =>
        dsimp only at hst; split_ifs at hst with hF <;> simp only [support_pure, Set.mem_singleton_iff] at hst <;> subst hst
        · exact ⟨fun _ h => by cases h; exact setFits d _ hF, by simp⟩
        · simp
    | load d a =>
        dsimp only at hst; simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst
        exact ⟨fun _ h => by cases h; exact setFits d _ (hFits.2 _), by simp⟩
    | store a s =>
        dsimp only at hst; simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst
        exact ⟨fun _ h => by cases h; exact ⟨hFits.1, fun x => by
          by_cases hx : x = c.data.regs a
          · subst hx; simpa using hFits.1 s
          · simp [Function.update_of_ne hx, hFits.2 x]⟩, by simp⟩
    | jump _ | branch _ _ =>
        dsimp only at hst; simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst
        exact ⟨fun _ h => by cases h; exact hFits, by simp⟩
    | rand d s =>
        dsimp only at hst; rw [mem_support_bind_iff] at hst; obtain ⟨v, -, hv⟩ := hst
        split_ifs at hv with hF <;> simp only [support_pure, Set.mem_singleton_iff] at hv <;> subst hv
        · exact ⟨fun _ h => by cases h; exact setFits d v.val hF, by simp⟩
        · simp
    | query ptr len outR outLen =>
        dsimp only at hst; split_ifs at hst
        · split at hst
          · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp
          · rw [mem_support_bind_iff] at hst; obtain ⟨ans, -, hans⟩ := hst
            split_ifs at hans with hFO <;> simp only [support_pure, Set.mem_singleton_iff] at hans <;> subst hans
            · exact ⟨fun _ h => by cases h; exact ⟨(setFits outLen _ hFO.1).1, writeWords_lt_of_mem_lt hFits.2 (fun _ hu => packBits_mem_lt _ hu)⟩, by simp⟩
            · simp
        · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp
    | «macro» _ _ _ _ _ => dsimp only at hst; split_ifs at hst <;> simp [RAMMacros.none] at hst <;> subst hst <;> simp
    | halt _ _ =>
        dsimp only at hst; split_ifs at hst <;> simp only [support_pure, Set.mem_singleton_iff] at hst <;> subst hst
        · exact ⟨by simp, fun _ _ h => by cases h; exact hFits⟩
        · simp

theorem ramDataFits_ramStepWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hFits : RAMDataFits w c.data)
    (hst : st ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    (∀ c', st = .next c' → RAMDataFits w c'.data) ∧
    (∀ out c', st = .halt out c' → RAMDataFits w c'.data) := by
  unfold ramStepWithin at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst; subst hst; simp
  · simp only [hp] at hst
    split_ifs at hst
    · rw [mem_support_bind_iff] at hst
      obtain ⟨s, hs0, hs1⟩ := hst
      have hd := ramDataFits_ramStep hFits hs0
      cases s with
      | next c₁ =>
          dsimp only at hs1
          split_ifs at hs1 <;> simp only [support_pure, Set.mem_singleton_iff] at hs1 <;> subst hs1
          · exact ⟨fun c' h => by cases h; exact hd.1 c₁ rfl, by simp⟩
          · simp
      | halt out c₁ =>
          dsimp only at hs1
          split_ifs at hs1 <;> simp only [support_pure, Set.mem_singleton_iff] at hs1 <;> subst hs1
          · exact ⟨by simp, fun o' c' h => by cases h; exact hd.2 out c₁ rfl⟩
          · simp
      | fault => simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1; simp
    · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp

theorem ramDataFits_ramRunWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ {fuel : ℕ} {c c_end : RAMCfg r} {out : List Bool},
      RAMDataFits w c.data →
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
      RAMDataFits w c_end.data
  | 0, _, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, c_end, out, hF, h => by
      simp only [ramRunWithin, mem_support_bind_iff] at h
      obtain ⟨st, hst, hcont⟩ := h
      have hd := ramDataFits_ramStepWithin hF hst
      cases st with
      | next c' => exact ramDataFits_ramRunWithin (hd.1 c' rfl) hcont
      | halt o' c' =>
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont
          rcases hcont with ⟨rfl, rfl⟩
          exact hd.2 out c_end rfl
      | fault => simp at hcont

/-- Oracle answer `a` to query `q` fits within per-query answer-bit allowance `ansBudget q`. -/
@[expose, reducible] def ShortAnsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
    (BitCodec.encode q).length + ansBudget q

/-- Every query `q` admits at least one `ShortAnsAt spec ansBudget q` answer. -/
@[expose] def ShortAnsNonemptyAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) : Prop :=
  ∀ q : spec.Domain, ∃ a : spec.Range q, ShortAnsAt spec ansBudget q a

/-- Answer-restricted `OracleSpec` admitting only `ShortAnsAt spec ansBudget q` responses. -/
@[expose, reducible] def specAnsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) : OracleSpec ι :=
  fun q => { a : spec.Range q // ShortAnsAt spec ansBudget q a }

/-- Reroute `unifSpec + spec` into `unifSpec + specAnsAt spec ansBudget`, forgetting subtype proofs. -/
@[expose] def restrictAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specAnsAt spec ansBudget))
  | .inl u => (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inl u) :
      OracleComp (unifSpec + specAnsAt spec ansBudget) (unifSpec.Range u))
  | .inr q => Subtype.val <$>
      (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansBudget)
          { a : spec.Range q // ShortAnsAt spec ansBudget q a })

/-- Support of `oa` along execution paths satisfying `ShortAnsAt spec ansBudget`. -/
@[expose] def supportAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) : Set α :=
  support (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa)

/-- Per-query answer-bounded equivalence of two `OracleComp (unifSpec + spec)` computations. -/
@[expose] def eqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type}
    (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  simulateQ (restrictAnsAt (spec := spec) ansBudget) oa₁ =
    simulateQ (restrictAnsAt (spec := spec) ansBudget) oa₂

theorem supportAnsAt_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α β : Type}
    (oa : OracleComp (unifSpec + spec) α) (f : α → OracleComp (unifSpec + spec) β) :
    supportAnsAt (spec := spec) ansBudget (oa >>= f) =
      ⋃ a ∈ supportAnsAt (spec := spec) ansBudget oa, supportAnsAt (spec := spec) ansBudget (f a) := by
  simp only [supportAnsAt, simulateQ_bind, support_bind]

theorem supportAnsAt_query_inl_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + spec).Range (.inl u) → OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansBudget
        ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
          OracleComp (unifSpec + spec) ((unifSpec + spec).Range (.inl u))) >>= mx) =
      ⋃ v, supportAnsAt (spec := spec) ansBudget (mx v) := by
  simp [supportAnsAt, restrictAnsAt]

theorem supportAnsAt_query_inr_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (q : spec.Domain)
    (mx : (unifSpec + spec).Range (.inr q) → OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansBudget
        ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
          OracleComp (unifSpec + spec) ((unifSpec + spec).Range (.inr q))) >>= mx) =
      ⋃ (r : { a : spec.Range q // ShortAnsAt spec ansBudget q a }),
        supportAnsAt (spec := spec) ansBudget (mx r.val) := by
  simp [supportAnsAt, restrictAnsAt]

theorem supportAnsAt_subset_support {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansBudget oa ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [supportAnsAt]
  | query_bind t mx ih =>
      rcases t with u | q
      · intro z hz
        rw [supportAnsAt_query_inl_bind, Set.mem_iUnion] at hz
        obtain ⟨v, hz'⟩ := hz
        rw [support_bind]
        exact Set.mem_iUnion.2 ⟨v, Set.mem_iUnion.2 ⟨by simp, ih v hz'⟩⟩
      · intro z hz
        rw [supportAnsAt_query_inr_bind, Set.mem_iUnion] at hz
        obtain ⟨⟨r', _⟩, hz'⟩ := hz
        rw [support_bind]
        exact Set.mem_iUnion.2 ⟨r', Set.mem_iUnion.2 ⟨by simp, ih r' hz'⟩⟩

theorem supportAnsAt_nonempty {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} (hNE : ShortAnsNonemptyAt spec ansBudget)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    (supportAnsAt (spec := spec) ansBudget oa).Nonempty := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact ⟨x, by simp [supportAnsAt]⟩
  | query_bind t mx ih =>
      rcases t with u | q
      · obtain ⟨z, hz⟩ := ih ((0 : Fin (u + 1)) : (unifSpec + spec).Range (.inl u))
        exact ⟨z, by
          rw [supportAnsAt_query_inl_bind, Set.mem_iUnion]
          exact ⟨((0 : Fin (u + 1)) : (unifSpec + spec).Range (.inl u)), hz⟩⟩
      · obtain ⟨r₀, hr₀⟩ := hNE q
        obtain ⟨z, hz⟩ := ih r₀
        exact ⟨z, by rw [supportAnsAt_query_inr_bind, Set.mem_iUnion]; exact ⟨⟨r₀, hr₀⟩, hz⟩⟩

/-- Step-inductive halting certificate along `supportAnsAt ansBudget` branches (`RAMMacros.none`). -/
@[expose] def ramRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop) :
    ℕ → RAMCfg r → Prop
  | 0, _ => False
  | fuel + 1, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' => ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩

/-- Phase-level step-inductive halting obligation under per-query `ansBudget`. -/
@[expose] def RAMPhaseHaltsStepAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsAt spec w p T Q S ansBudget memOK post T c₀

private theorem mem_supportAnsAt_query_inr_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} (q : spec.Domain) (a₀ : spec.Range q)
    (ha₀ : ShortAnsAt spec ansBudget q a₀)
    (k : spec.Range q → OracleComp (unifSpec + spec) α) {z : α}
    (hz : z ∈ supportAnsAt (spec := spec) ansBudget (k a₀)) :
    z ∈ supportAnsAt (spec := spec) ansBudget
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= k) := by
  rw [supportAnsAt_query_inr_bind, Set.mem_iUnion]
  exact ⟨⟨a₀, ha₀⟩, hz⟩

private theorem query_step_has_short_next_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {ansBudget : spec.Domain → ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hNoFault : RAMStep.fault ∉
      supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ c₁, RAMStep.next c₁ ∈
        supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) ∧
      c₁.queries = c.queries + 1 ∧
      c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ⊆
        c₁.touched := by
  by_contra hContra
  apply hNoFault
  unfold ramStepWithin
  simp only [hp]
  split_ifs with hpre
  · unfold ramStep
    simp only [hp]
    split_ifs with hFitsA
    · cases hDec : BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
      | none => simp [supportAnsAt]
      | some qr =>
          obtain ⟨a₀, ha₀⟩ := hNE qr.1
          rw [bind_assoc]
          refine mem_supportAnsAt_query_inr_bind qr.1 a₀ ha₀ _ ?_
          split_ifs with hFitsOut
          · simp only [pure_bind]
            split_ifs with hTimeOut
            · exfalso
              apply hContra
              let bits₀ := BitCodec.encode (⟨qr.1, a₀⟩ : Σ q' : spec.Domain, spec.Range q')
              let ws₀ := packBits w bits₀
              let c₁ : RAMCfg r :=
                { pc := c.pc + 1
                  data := ⟨Function.update c.data.regs outLen bits₀.length,
                    writeWords c.data.mem (c.data.regs outR) ws₀⟩
                  time := c.time + 1 + wordsFor w (c.data.regs len) + ws₀.length
                  queries := c.queries + 1
                  touched := c.touched ∪
                    Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                    Finset.Ico (c.data.regs outR) (c.data.regs outR + ws₀.length) }
              refine ⟨c₁, ?_, rfl, Finset.subset_union_left⟩
              unfold ramStepWithin ramStep
              simp only [hp, hpre, ite_true, hFitsA, hDec, bind_assoc]
              refine mem_supportAnsAt_query_inr_bind qr.1 a₀ ha₀ _ ?_
              simp [hFitsOut, hTimeOut, supportAnsAt, c₁, ws₀, bits₀]
            · simp [supportAnsAt]
          · simp [supportAnsAt]
    · simp [supportAnsAt]
  · simp [supportAnsAt]

theorem ramRunHaltsAt_of_supportAnsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime Q S : ℕ} {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hMemDown : ∀ {s₁ s₂ : Finset ℕ}, s₁ ⊆ s₂ → memOK s₂ → memOK s₁) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      (∀ o ∈ supportAnsAt (spec := spec) ansBudget
          (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c),
        ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ maxTime ∧ c_end.queries ≤ Q ∧
          c_end.touched.card ≤ S ∧ post out ⟨c_end.data, c_end.touched⟩ ∧ memOK c_end.touched) →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, c, h => by
      obtain ⟨_, _, hEq, -⟩ := h none (by simp [ramRunWithin, supportAnsAt])
      cases hEq
  | fuel + 1, c, h => by
      obtain ⟨o₀, ho₀⟩ := supportAnsAt_nonempty hNE
        (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c)
      obtain ⟨out₀, c_end₀, rfl, ht₀, hq₀, hs₀, -, hm₀⟩ := h o₀ ho₀
      obtain ⟨hct, hcq, hcs⟩ := ramRunWithin_mono (supportAnsAt_subset_support ansBudget _ ho₀)
      have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
        intro hf
        have hNone : (none : Option (List Bool × RAMCfg r)) ∈ supportAnsAt (spec := spec) ansBudget
            (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c) := by
          simp only [ramRunWithin]
          rw [supportAnsAt_bind]
          exact Set.mem_iUnion.2 ⟨.fault, Set.mem_iUnion.2 ⟨hf, by simp [supportAnsAt]⟩⟩
        obtain ⟨_, _, hEq, -⟩ := h none hNone
        cases hEq
      have hPreOK : ramQueryPreOK w p Q S memOK c := by
        unfold ramQueryPreOK
        rcases hp : p[c.pc]? with _ | instr
        · trivial
        · cases instr with
          | query ptr len outR outLen =>
              obtain ⟨c₁, hc₁, hq₁, hSub₁⟩ := query_step_has_short_next_at hNE hp hNoFault
              obtain ⟨o₁, ho₁⟩ := supportAnsAt_nonempty hNE
                (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c₁)
              have ho₁_all : o₁ ∈ supportAnsAt (spec := spec) ansBudget
                  (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c) := by
                simp only [ramRunWithin]; rw [supportAnsAt_bind]
                exact Set.mem_iUnion.2 ⟨.next c₁, Set.mem_iUnion.2 ⟨hc₁, ho₁⟩⟩
              obtain ⟨_, c_end₁, rfl, -, hq_end, hs_end, -, hm_end⟩ := h o₁ ho₁_all
              obtain ⟨_, hcq₁, hcs₁⟩ := ramRunWithin_mono (supportAnsAt_subset_support ansBudget _ ho₁)
              have hSubEnd := Finset.Subset.trans hSub₁ hcs₁
              exact ⟨by omega, le_trans (Finset.card_le_card hSubEnd) hs_end,
                hMemDown hSubEnd hm_end⟩
          | _ => trivial
      refine ⟨le_trans hct ht₀, le_trans hcq hq₀, le_trans (Finset.card_le_card hcs) hs₀,
        hMemDown hcs hm₀, hPreOK, fun st hst => ?_⟩
      cases st with
      | fault => exact hNoFault hst
      | next c' =>
          refine ramRunHaltsAt_of_supportAnsAt spec hNE hMemDown fun o ho => h o ?_
          simp only [ramRunWithin]; rw [supportAnsAt_bind]
          exact Set.mem_iUnion.2 ⟨.next c', Set.mem_iUnion.2 ⟨hst, ho⟩⟩
      | halt out c' =>
          have hAll : some (out, c') ∈ supportAnsAt (spec := spec) ansBudget
              (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c) := by
            simp only [ramRunWithin]; rw [supportAnsAt_bind]
            exact Set.mem_iUnion.2 ⟨.halt out c', Set.mem_iUnion.2 ⟨hst, by simp [supportAnsAt]⟩⟩
          obtain ⟨out', c'', hEq, ht', hq', hs', hp', hm'⟩ := h _ hAll
          injection hEq with hEq'
          rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
          exact ⟨ht', hq', hs', hm', hp'⟩

/-- Pure `OracleComp` coupling (`CoupPure`) for simulation across both 1-stage and 2-stage phases. -/
@[expose] def CoupPure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (Rel : α → β → Prop) (x : OracleComp spec α) (y : OracleComp spec β) : Prop :=
  ∃ J : OracleComp spec (α × β),
    Prod.fst <$> J = x ∧ Prod.snd <$> J = y ∧ ∀ p ∈ support J, Rel p.1 p.2

theorem CoupPure.bind_query {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {Rel : α → β → Prop} (i : ι)
    {fx : spec.Range i → OracleComp spec α} {fy : spec.Range i → OracleComp spec β}
    (h : ∀ u, CoupPure Rel (fx u) (fy u)) :
    CoupPure Rel
      ((OracleSpec.query (spec := spec) i : OracleComp spec (spec.Range i)) >>= fx)
      ((OracleSpec.query (spec := spec) i : OracleComp spec (spec.Range i)) >>= fy) := by
  choose J h1 h2 hR using h
  refine ⟨(OracleSpec.query (spec := spec) i : OracleComp spec (spec.Range i)) >>= J,
    ?_, ?_, ?_⟩
  · rw [map_bind]; exact OracleComp.bind_congr_of_forall_mem_support _ fun u _ => h1 u
  · rw [map_bind]; exact OracleComp.bind_congr_of_forall_mem_support _ fun u _ => h2 u
  · intro p hp
    rw [mem_support_bind_iff] at hp
    obtain ⟨u, -, hpu⟩ := hp
    exact hR u p hpu

theorem CoupPure.eq_of_map {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {K : α → β} {x : OracleComp spec α} {y : OracleComp spec β}
    (h : CoupPure (fun a b => K a = b) x y) :
    K <$> x = y := by
  obtain ⟨J, h1, h2, hR⟩ := h
  rw [← h1, ← h2, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact OracleComp.bind_congr_of_forall_mem_support J fun p hp => congrArg pure (hR p hp)

/-! ## 6b. Compositional `relocDBlocks` & `CapInertInstr` helpers for `WellFormedDispatchProg` -/

/-- Collect all `DEntry` dispatch blocks inside `relocProgAux` starting at `curPC`. -/
@[expose] def relocDBlocksAux {r_R r_A : ℕ} (mode : CapMode) (abortPC : ℕ) :
    ℕ → RAMProgram r_R → List (DEntry r_R r_A)
  | _, [] => []
  | curPC, (.query _ len _ outLen) :: rest =>
      (curPC + 7, fR len, fR outLen, abortPC) ::
        relocDBlocksAux mode abortPC (curPC + relocQueryLen mode) rest
  | curPC, instr :: rest =>
      relocDBlocksAux mode abortPC (curPC + relocInstrLen mode instr) rest

/-- All `DEntry` dispatch blocks emitted by `relocProg w n_q mode p_R basePC exitPC abortPC`. -/
@[expose] def relocDBlocks {r_R r_A : ℕ} (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC abortPC : ℕ) : List (DEntry r_R r_A) :=
  relocDBlocksAux mode abortPC basePC p_R

private theorem relocDBlocksAux_bounds {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ)
    {p_L : RAMProgram (linkRegs r_R r_A)} :
    ∀ (curPC : ℕ) (rem : RAMProgram r_R),
      ProgAt p_L curPC (relocProgAux w n_q mode p_R basePC exitPC abortPC curPC rem) →
      (∀ blk ∈ relocDBlocksAux (r_A := r_A) mode abortPC curPC rem,
        curPC + 7 ≤ blk.1 ∧
        blk.1 + queryDispatchLen mode ≤ curPC + (rem.map (relocInstrLen mode)).sum ∧
        ProgAt p_L blk.1 (queryDispatchCode w n_q mode blk.2.1 blk.2.2.1 blk.2.2.2 blk.1) ∧
        isProtectedCapReg blk.2.2.1 = false ∧
        blk.2.1 ≠ regTmp3 ∧ blk.2.1 ≠ regCur ∧ isProtectedCapReg blk.2.1 = false ∧
        blk.2.2.2 = abortPC) ∧
      ((relocDBlocksAux (r_A := r_A) mode abortPC curPC rem).map Prod.fst).Pairwise
        (fun d₁ d₂ => d₁ + queryDispatchLen mode ≤ d₂ ∨ d₂ + queryDispatchLen mode ≤ d₁)
  | _, [], _ => ⟨by simp [relocDBlocksAux], List.Pairwise.nil⟩
  | curPC, instr :: rest, hProg => by
      obtain ⟨hSeg, hRest⟩ := ProgAt.split_append hProg
      rw [relocInstr_length] at hRest
      obtain ⟨hB_rest, hP_rest⟩ := relocDBlocksAux_bounds w n_q mode p_R basePC exitPC abortPC
        (curPC + relocInstrLen mode instr) rest hRest
      have hPos := relocInstrLen_pos mode instr
      cases instr with
      | query ptr len outR outLen =>
          simp only [relocDBlocksAux, List.map_cons, List.pairwise_cons]
          obtain ⟨_, hDisp⟩ := ProgAt.split_append hSeg
          simp only [queryAddrPre_length] at hDisp
          have hNotProtOut : isProtectedCapReg (fR (r_A := r_A) outLen) = false := by
            simp [isProtectedCapReg, fR, sysReg, Fin.ext_iff]; omega
          have hNotProtLen : isProtectedCapReg (fR (r_A := r_A) len) = false := by
            simp [isProtectedCapReg, fR, sysReg, Fin.ext_iff]; omega
          have hNeT3 : fR (r_A := r_A) len ≠ regTmp3 := (sysReg_ne_fR 18 (by decide) len).symm
          have hNeCur : fR (r_A := r_A) len ≠ regCur := (sysReg_ne_fR 19 (by decide) len).symm
          refine ⟨fun blk hmem => ?_, ⟨fun d₂ hd₂ => ?_, hP_rest⟩⟩
          · rcases List.mem_cons.1 hmem with rfl | hm'
            · refine ⟨le_rfl, ?_, hDisp, hNotProtOut, hNeT3, hNeCur, hNotProtLen, rfl⟩
              simp [relocInstrLen, relocQueryLen]; omega
            · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hB_rest blk hm'
              refine ⟨by simp [relocInstrLen] at h1; omega, ?_, h3, h4, h5, h6, h7, h8⟩
              simp [List.sum_cons, relocInstrLen] at h2 ⊢; omega
          · obtain ⟨b₂, hb₂, rfl⟩ := List.mem_map.1 hd₂
            have h1 := (hB_rest b₂ hb₂).1
            simp [relocInstrLen, relocQueryLen] at h1; left; omega
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
      | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          dsimp only [relocDBlocksAux]
          refine ⟨fun blk hm => ?_, hP_rest⟩
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hB_rest blk hm
          exact ⟨by omega, by simp [List.sum_cons]; omega, h3, h4, h5, h6, h7, h8⟩

private theorem relocOff_le_sum {r_R : ℕ} (mode : CapMode) :
    ∀ (p_R : RAMProgram r_R) (t : ℕ),
      relocOff mode p_R t ≤ (p_R.map (relocInstrLen mode)).sum
  | [], _ => by simp [relocOff]
  | _ :: _, 0 => by simp [relocOff]
  | hd :: tl, t + 1 => by
      simp only [relocOff, List.take_succ_cons, List.map_cons, List.sum_cons]
      have := relocOff_le_sum mode tl t
      unfold relocOff at this
      omega

private theorem relocOff_not_inside_aux {r_R r_A : ℕ} (mode : CapMode) (abortPC : ℕ) :
    ∀ (curPC : ℕ) (rem : RAMProgram r_R) (t : ℕ),
      t < rem.length →
      ∀ dPC ∈ (relocDBlocksAux (r_R := r_R) (r_A := r_A) mode abortPC curPC rem).map Prod.fst,
        ¬ (dPC < curPC + ((rem.take t).map (relocInstrLen mode)).sum ∧
          curPC + ((rem.take t).map (relocInstrLen mode)).sum < dPC + queryDispatchLen mode)
  | _, [], _, ht, _, _ => by simp at ht
  | curPC, instr :: rest, 0, _, dPC, hdPC => by
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hdPC
      have hge : ∀ (c : ℕ) (rm : RAMProgram r_R) (b : DEntry r_R r_A),
          b ∈ relocDBlocksAux (r_A := r_A) mode abortPC c rm → c + 7 ≤ b.1 := by
        intro c rm
        induction rm generalizing c with
        | nil => simp [relocDBlocksAux]
        | cons ins tl ih =>
            intro b hb
            have hp := relocInstrLen_pos mode ins
            cases ins with
            | query _ _ _ _ =>
                rcases List.mem_cons.1 hb with rfl | hb'
                · exact le_rfl
                · have := ih (c + relocQueryLen mode) b hb'
                  simp [relocQueryLen] at this; omega
            | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
            | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
                dsimp only [relocDBlocksAux] at hb
                have := ih _ b hb; omega
      have := hge curPC (instr :: rest) blk hblk
      omega
  | curPC, instr :: rest, t + 1, ht, dPC, hdPC => by
      have ht' : t < rest.length := by simp at ht; omega
      have hTargetEq : curPC + (((instr :: rest).take (t + 1)).map (relocInstrLen mode)).sum =
          (curPC + relocInstrLen mode instr) + ((rest.take t).map (relocInstrLen mode)).sum := by
        simp [List.take_succ_cons, Nat.add_assoc]
      rw [hTargetEq]
      cases instr with
      | query ptr len outR outLen =>
          simp only [relocDBlocksAux, List.map_cons, List.mem_cons] at hdPC
          rcases hdPC with rfl | hdRest
          · simp [relocInstrLen, relocQueryLen]; omega
          · exact relocOff_not_inside_aux mode abortPC
              (curPC + relocQueryLen mode) rest t ht' dPC hdRest
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
      | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          dsimp only [relocDBlocksAux] at hdPC
          exact relocOff_not_inside_aux mode abortPC
            (curPC + relocInstrLen mode _) rest t ht' dPC hdPC

/-- Compositional `WellFormedDispatchProg` segment certificate for `relocProg`:
verifies all `dBlocks` of `relocProg` AND proves `CapInertInstr` on every instruction of `relocProg`
outside `relocDBlocks`. -/
theorem relocProg_wf_segment {r_R r_A : ℕ} (w n_q bootDonePC : ℕ) (mode : CapMode)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ)
    {p_L : RAMProgram (linkRegs r_R r_A)} {allDPCs : List ℕ}
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hBaseGe : bootDonePC ≤ basePC)
    (hExitValid : ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs exitPC)
    (hAbValid : ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs abortPC)
    (hSubDPCs : ∀ blk ∈ relocDBlocks (r_A := r_A) mode p_R basePC abortPC, blk.1 ∈ allDPCs)
    (hSepDPCs : ∀ dPC ∈ allDPCs,
      dPC ∉ (relocDBlocks (r_A := r_A) mode p_R basePC abortPC).map Prod.fst →
      dPC + queryDispatchLen mode ≤ basePC ∨
      basePC + (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length ≤ dPC) :
    (∀ blk ∈ relocDBlocks (r_A := r_A) mode p_R basePC abortPC,
      basePC ≤ blk.1 ∧
      blk.1 + queryDispatchLen mode ≤
        basePC + (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length ∧
      ProgAt p_L blk.1 (queryDispatchCode w n_q mode blk.2.1 blk.2.2.1 blk.2.2.2 blk.1) ∧
      isProtectedCapReg blk.2.2.1 = false ∧
      blk.2.1 ≠ regTmp3 ∧ blk.2.1 ≠ regCur ∧ isProtectedCapReg blk.2.1 = false ∧
      ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs blk.2.2.2) ∧
    ((relocDBlocks (r_A := r_A) mode p_R basePC abortPC).map Prod.fst).Pairwise
      (fun d₁ d₂ => d₁ + queryDispatchLen mode ≤ d₂ ∨ d₂ + queryDispatchLen mode ≤ d₁) ∧
    (∀ pc (hpc : pc < p_L.length),
      basePC ≤ pc →
      pc < basePC + (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length →
      (∀ dPC ∈ allDPCs, ¬ (dPC ≤ pc ∧ pc < dPC + queryDispatchLen mode)) →
      CapInertInstr bootDonePC (queryDispatchLen mode) allDPCs p_L[pc]) := by
  obtain ⟨hBounds, hDisj⟩ :=
    relocDBlocksAux_bounds w n_q mode p_R basePC exitPC abortPC basePC p_R hProg
  have hRelTargetValid : ∀ t, ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs
      (relocTarget mode p_R basePC abortPC t) := by
    intro t
    unfold relocTarget
    split_ifs with ht
    · refine ⟨by omega, fun dPC hd ⟨h1, h2⟩ => ?_⟩
      by_cases hIn : dPC ∈ (relocDBlocks (r_A := r_A) mode p_R basePC abortPC).map Prod.fst
      · exact relocOff_not_inside_aux mode abortPC basePC p_R t ht dPC hIn ⟨h1, h2⟩
      · have hSep := hSepDPCs dPC hd hIn
        have hOffLe : relocOff mode p_R t ≤
            (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length := by
          rw [relocProg_length]
          exact relocOff_le_sum mode p_R t
        omega
    · exact hAbValid
  refine ⟨fun blk hm => ?_, hDisj, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hBounds blk hm
    rw [relocProg_length]
    exact ⟨by omega, h2, h3, h4, h5, h6, h7, h8 ▸ hAbValid⟩
  · -- Prove `CapInertInstr` by induction along `relocProgAux`!
    have hInertAux : ∀ (curPC : ℕ) (rem : RAMProgram r_R),
        basePC ≤ curPC →
        curPC + (rem.map (relocInstrLen mode)).sum ≤
          basePC + (p_R.map (relocInstrLen mode)).sum →
        ProgAt p_L curPC (relocProgAux w n_q mode p_R basePC exitPC abortPC curPC rem) →
        (∀ b ∈ relocDBlocksAux (r_A := r_A) mode abortPC curPC rem, b.1 ∈ allDPCs) →
        (∀ dPC ∈ allDPCs,
          dPC ∉ (relocDBlocksAux (r_A := r_A) mode abortPC curPC rem).map Prod.fst →
          dPC + queryDispatchLen mode ≤ curPC ∨
          curPC + (rem.map (relocInstrLen mode)).sum ≤ dPC) →
        ∀ pc (hpc : pc < p_L.length),
          curPC ≤ pc → pc < curPC + (rem.map (relocInstrLen mode)).sum →
          (∀ dPC ∈ allDPCs, ¬ (dPC ≤ pc ∧ pc < dPC + queryDispatchLen mode)) →
          CapInertInstr bootDonePC (queryDispatchLen mode) allDPCs p_L[pc] := by
      intro curPC rem
      induction rem generalizing curPC with
      | nil => intros _ _ _ _ _ _ _ h1 h2; simp at h2; omega
      | cons instr rest ih =>
          intro hCurGe hCurEnd hP hSubR hSepR pc hpc hge hlt hOut
          obtain ⟨hSeg, hRest⟩ := ProgAt.split_append hP
          rw [relocInstr_length] at hRest
          obtain ⟨hBRest, _⟩ :=
            relocDBlocksAux_bounds w n_q mode p_R basePC exitPC abortPC
              (curPC + relocInstrLen mode instr) rest hRest
          by_cases hInSeg : pc < curPC + relocInstrLen mode instr
          · obtain ⟨j, hj, hpc_j⟩ : ∃ j < relocInstrLen mode instr, pc = curPC + j :=
              ⟨pc - curPC, by omega, by omega⟩
            have hp_j := hSeg j (by rw [relocInstr_length]; exact hj)
            have hp_get : p_L[pc] = (relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC
                curPC instr)[j]'(by rw [relocInstr_length]; exact hj) := by
              have hsome := (List.getElem?_eq_getElem hpc).symm.trans (hpc_j ▸ hp_j)
              exact Option.some.inj hsome
            rw [hp_get]
            -- Check each constructor of `instr`!
            cases instr with
            | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
                have hj0 : j = 0 := by simp [relocInstrLen] at hj; omega
                subst hj0; simp [CapInertInstr, relocInstr, isProtectedCapReg, fR, sysReg, Fin.ext_iff]; omega
            | load d _ =>
                rcases j with _ | _ | _
                · simp [CapInertInstr, relocInstr, isProtectedCapReg, regTmp1, sysReg, Fin.ext_iff]
                · simp [CapInertInstr, relocInstr, isProtectedCapReg, fR, sysReg, Fin.ext_iff]; omega
                · simp [relocInstrLen] at hj
            | store _ _ =>
                rcases j with _ | _ | _
                · simp [CapInertInstr, relocInstr, isProtectedCapReg, regTmp1, sysReg, Fin.ext_iff]
                · simp [CapInertInstr, relocInstr]
                · simp [relocInstrLen] at hj
            | jump t =>
                have hj0 : j = 0 := by simp [relocInstrLen] at hj; omega
                subst hj0; simpa [CapInertInstr, relocInstr] using hRelTargetValid t
            | branch cnd t =>
                have hj0 : j = 0 := by simp [relocInstrLen] at hj; omega
                subst hj0; cases cnd <;> simpa [CapInertInstr, relocInstr] using hRelTargetValid t
            | «macro» _ _ _ _ _ =>
                have hj0 : j = 0 := by simp [relocInstrLen] at hj; omega
                subst hj0; simp [CapInertInstr, relocInstr]
            | halt _ _ =>
                have hValid3 : ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs (curPC + 3) := by
                  refine ⟨by omega, fun dPC hd ⟨h1, h2⟩ => ?_⟩
                  by_cases hm' : dPC ∈ (relocDBlocksAux (r_A := r_A) mode abortPC (curPC + 5) rest).map Prod.fst
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm'; have := (hBRest b hb).1; simp [relocInstrLen] at this; omega
                  · have hS := hSepR dPC hd hm'; simp [List.sum_cons, relocInstrLen] at hS; omega
                rcases j with _ | _ | _ | _ | _ | _
                · simp [CapInertInstr, relocInstr, relocHaltCode, isProtectedCapReg, regOutPtr, sysReg, Fin.ext_iff]
                · simpa [CapInertInstr, relocInstr, relocHaltCode] using hValid3
                · simp [CapInertInstr, relocInstr, relocHaltCode, isProtectedCapReg, regOutPtr, sysReg, Fin.ext_iff]
                · simp [CapInertInstr, relocInstr, relocHaltCode, isProtectedCapReg, regOutLen, sysReg, Fin.ext_iff]
                · simpa [CapInertInstr, relocInstr, relocHaltCode] using hExitValid
                · simp [relocInstrLen] at hj; omega
            | query ptr len outR outLen =>
                have hdIn : curPC + 7 ∈ allDPCs := hSubR (curPC + 7, fR len, fR outLen, abortPC) (by simp [relocDBlocksAux])
                have hj7 : j < 7 := by by_contra hge7; exact hOut (curPC + 7) hdIn ⟨by omega, by simp [relocInstrLen, relocQueryLen] at hj; omega⟩
                have hValidPre : ∀ u ≤ 7, ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs (curPC + u) := fun u hu => by
                  refine ⟨by omega, fun dPC hd ⟨h1, h2⟩ => ?_⟩
                  by_cases heqD : dPC = curPC + 7
                  · omega
                  · by_cases hm' : dPC ∈ (relocDBlocksAux (r_A := r_A) mode abortPC (curPC + relocQueryLen mode) rest).map Prod.fst
                    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm'; have := (hBRest b hb).1; simp [relocInstrLen, relocQueryLen] at this; omega
                    · have hS := hSepR dPC hd (by simp [relocDBlocksAux, heqD, hm'])
                      simp [List.sum_cons, relocInstrLen, relocQueryLen] at hS
                      have hPosD : 3 ≤ queryDispatchLen mode := by cases mode <;> decide
                      omega
                rcases j with _ | _ | _ | _ | _ | _ | _ | _
                · simp [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre, isProtectedCapReg, regTmp1, sysReg, Fin.ext_iff]
                · simpa [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre] using hValidPre 3 (by decide)
                · simp [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre, isProtectedCapReg, regTmp1, sysReg, Fin.ext_iff]
                · simp [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre, isProtectedCapReg, regTmp2, sysReg, Fin.ext_iff]
                · simpa [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre] using hValidPre 6 (by decide)
                · simpa [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre] using hValidPre 7 (by decide)
                · simp [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre, isProtectedCapReg, regTmp2, sysReg, Fin.ext_iff]
                · omega
          · -- In `rest`!
            refine ih (curPC + relocInstrLen mode instr) (by omega)
              (by simp [List.sum_cons] at hCurEnd; omega) hRest
              (fun b hb => hSubR b ?_) (fun dPC hd hnot => ?_) pc hpc (by omega)
              (by simp [List.sum_cons] at hlt; omega) hOut
            · cases instr with
              | query _ _ _ _ => exact List.mem_cons_of_mem _ hb
              | _ => exact hb
            · have hPosI := relocInstrLen_pos mode instr
              cases instr with
              | query ptr len outR outLen =>
                  by_cases heqD : dPC = curPC + 7
                  · left; subst heqD; simp [relocInstrLen, relocQueryLen]; omega
                  · have hNotC : dPC ∉ (relocDBlocksAux (r_A := r_A) mode abortPC curPC
                        (.query ptr len outR outLen :: rest)).map Prod.fst := by
                      simp only [relocDBlocksAux, List.map_cons, List.mem_cons, not_or]
                      exact ⟨heqD, hnot⟩
                    rcases hSepR dPC hd hNotC with hL | hR
                    · left; omega
                    · right; simp [List.map_cons, List.sum_cons] at hR; omega
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
              | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
                  dsimp only [relocDBlocksAux] at hSepR
                  rcases hSepR dPC hd hnot with hL | hR
                  · left; omega
                  · right; simp [List.map_cons, List.sum_cons] at hR; omega
    intro pc hpc hge hlt hOut
    rw [relocProg_length] at hlt hSepDPCs
    exact hInertAux basePC p_R le_rfl le_rfl hProg hSubDPCs hSepDPCs pc hpc hge hlt hOut

theorem boot_step_pc_const {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {cap0 cap1 cap2 cap3 : ℕ}
    (hProg : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3))
    {c c' : RAMCfg (linkRegs r_R r_A)}
    (hpc : c.pc < 6)
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc < 6 ∨ c'.pc = 6 := by
  have hAt : ∀ j (hj : j < 6),
      p[j]? = some ((constBootHeader w cap0 cap1 cap2 cap3)[j]'(by simp; exact hj)) := by
    intro j hj; have h := hProg j (by simp; exact hj); rwa [Nat.zero_add] at h
  rcases c with ⟨pc, data, time, queries, touched⟩
  dsimp only at hpc
  have hp := hAt pc hpc
  rcases pc with _ | _ | _ | _ | _ | _ | _
  any_goals omega
  all_goals
    simp [constBootHeader] at hp
    obtain ⟨_, hpc', _⟩ := next_of_ramStepWithin hst hp
    dsimp only at hpc'
    omega

theorem boot_step_pc_clamp {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {cap0 cap1 cap2 cap3 : ℕ}
    (hProg : ProgAt p 0 (clampBootHeader w cap0 cap1 cap2 cap3))
    {c c' : RAMCfg (linkRegs r_R r_A)}
    (hpc : c.pc < 14)
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc < 14 ∨ c'.pc = 14 := by
  have hAt : ∀ j (hj : j < 14),
      p[j]? = some ((clampBootHeader w cap0 cap1 cap2 cap3)[j]'(by simp; exact hj)) := by
    intro j hj; have h := hProg j (by simp; exact hj); rwa [Nat.zero_add] at h
  rcases c with ⟨pc, data, time, queries, touched⟩
  dsimp only at hpc
  have hp := hAt pc hpc
  rcases pc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  any_goals omega
  all_goals
    simp [clampBootHeader, clampCapCode] at hp
    first
      | (obtain ⟨_, hpc', _⟩ := next_of_ramStepWithin hst hp; dsimp only at hpc'; omega)
      | (obtain ⟨hpc', _⟩ := next_of_ramStepWithin hst hp; dsimp only at hpc'; omega)
      | (obtain ⟨hpc', _⟩ := next_of_ramStepWithin hst hp; dsimp only at hpc'; split_ifs at hpc' <;> omega)

/-! ## 6c. Relocation block execution helpers (`queryAddrPre`, `queryDispatchCode`, `relocHaltCode`) -/

theorem unpackWords_bank_eq {w bankBase bankSize : ℕ} {mem_R mem_L : ℕ → ℕ}
    {ptr len : ℕ} (hMem : ∀ addr < bankSize, mem_L (bankBase + addr) = mem_R addr)
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < bankSize) :
    unpackWords w mem_L (if len = 0 then bankBase else ptr + bankBase) len =
      unpackWords w mem_R ptr len := by
  by_cases hlen : len = 0
  · subst hlen; simp [unpackWords, wordsFor_zero]
  · rw [ite_eq_right_iff.2 fun h => absurd h hlen]
    unfold unpackWords
    congr 1
    refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    have hlt : ptr + i < bankSize := hRange (ptr + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    rw [show ptr + bankBase + i = bankBase + (ptr + i) by omega, hMem (ptr + i) hlt]

theorem writeWords_bank_eq {bankBase bankSize outR : ℕ} {mem_R mem_L : ℕ → ℕ} {ws : List ℕ}
    (hMem : ∀ addr < bankSize, mem_L (bankBase + addr) = mem_R addr)
    (hRange : ∀ x ∈ Finset.Ico outR (outR + ws.length), x < bankSize) :
    let outL := if outR < bankSize then outR + bankBase else bankBase
    (∀ addr < bankSize, writeWords mem_L outL ws (bankBase + addr) = writeWords mem_R outR ws addr) ∧
    (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
      writeWords mem_L outL ws addr = mem_L addr) := by
  dsimp only
  by_cases hout : outR < bankSize
  · rw [ite_eq_left_iff.2 fun h => absurd hout h]
    refine ⟨fun addr haddr => ?_, fun addr hOut => ?_⟩
    · unfold writeWords
      by_cases hr : outR ≤ addr ∧ addr < outR + ws.length
      · have hrL : outR + bankBase ≤ bankBase + addr ∧
            bankBase + addr < outR + bankBase + ws.length := ⟨by omega, by omega⟩
        simp only [hrL, hr, and_self, ↓reduceIte]
        congr 1; omega
      · have hrL : ¬ (outR + bankBase ≤ bankBase + addr ∧
            bankBase + addr < outR + bankBase + ws.length) := by omega
        simp [hrL, hr, hMem addr haddr]
    · unfold writeWords
      have hrL : ¬ (outR + bankBase ≤ addr ∧ addr < outR + bankBase + ws.length) := by
        rintro ⟨h1, h2⟩
        have hlt := hRange (addr - bankBase) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        omega
      simp [hrL]
  · rw [ite_eq_right_iff.2 fun h => absurd h hout]
    have hws0 : ws = [] := by
      cases ws with
      | nil => rfl
      | cons _ tl =>
          exfalso
          exact hout (hRange outR (Finset.mem_Ico.2 ⟨le_rfl, by simp⟩))
    subst hws0
    exact ⟨fun addr haddr => by simp [writeWords, hMem addr haddr],
           fun _ _ => by simp [writeWords]⟩

private theorem bankAddrLenZero_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime bankBase bankSize basePC : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)} {dst : Fin (linkRegs r_R r_A)} {ptr len : Fin r_R}
    (hp0 : p[basePC]? = some (.copy dst regBank))
    (hp1 : p[basePC + 1]? = some (.branch (.eq (fR len) regZero) (basePC + 3)))
    (hp2 : p[basePC + 2]? = some (.bin .add dst (fR ptr) regBank))
    (hNeZ : regZero ≠ dst) (hNeB : regBank ≠ dst) (hNeL : fR len ≠ dst) (hNeP : fR ptr ≠ dst)
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = basePC) (htime : c.time + 3 ≤ maxTime)
    (hz : c.data.regs regZero = 0) (hb : c.data.regs regBank = bankBase)
    (hFit : bankBase + bankSize ≤ 2 ^ w)
    (hPtr : 0 < c.data.regs (fR len) → c.data.regs (fR ptr) < bankSize) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 3 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 3 ∧
      c'.data.regs dst =
        (if c.data.regs (fR len) = 0 then bankBase else c.data.regs (fR ptr) + bankBase) ∧
      ∀ rg, rg ≠ dst → c'.data.regs rg = c.data.regs rg := by
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set dst bankBase) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    have h := exec_copy (spec := spec) (w := w) (maxTime := maxTime) c (by rw [hpc]; exact hp0) hb (by omega)
    rw [hpc] at h; exact h
  by_cases hlen0 : c.data.regs (fR len) = 0
  · let c₂ := RAMCfg.mk (basePC + 3) c₁.data (c₁.time + 1) c₁.queries c₁.touched
    have hs1 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c₁ hp1
      (by simp [c₁, RAMData.set, Function.update_of_ne hNeL, Function.update_of_ne hNeZ, hlen0, hz])
      (by dsimp [c₁]; omega)
    exact ⟨c₂, hs0.trans hs1, rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; omega,
      by simp [c₂, c₁, RAMData.set, hlen0],
      fun rg hne => by simp [c₂, c₁, RAMData.set, Function.update_of_ne hne]⟩
  · let c₂ := RAMCfg.mk (basePC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
    have hs1 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₁ hp1
      (by simp [c₁, RAMData.set, Function.update_of_ne hNeL, Function.update_of_ne hNeZ, hlen0, hz])
      (by dsimp [c₁]; omega)
    have hPtrLt := hPtr (by omega)
    let c₃ := RAMCfg.mk (basePC + 3) (c₂.data.set dst (c.data.regs (fR ptr) + bankBase))
      (c₂.time + 1) c₂.queries c₂.touched
    have hs2 := exec_bin (spec := spec) (w := w) (maxTime := maxTime) (v := c.data.regs (fR ptr) + bankBase) c₂ hp2
      (by simp [c₂, c₁, RAMData.set, RAMBinOp.eval, Function.update_of_ne hNeP, Function.update_of_ne hNeB, hb])
      (by unfold Fits; omega) (by dsimp [c₂, c₁]; omega)
    exact ⟨c₃, hs0.trans (hs1.trans hs2), rfl, rfl, rfl, rfl, by dsimp [c₃, c₂, c₁]; omega,
      by simp [c₃, RAMData.set, hlen0],
      fun rg hne => by simp [c₃, c₂, c₁, RAMData.set, Function.update_of_ne hne]⟩

theorem queryAddrPre_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime bankBase bankSize basePC : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)} {ptr len outR : Fin r_R}
    (hProg : ProgAt p basePC (queryAddrPre (fR ptr) (fR len) (fR outR) basePC))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = basePC) (htime : c.time + 6 ≤ maxTime)
    (hz : c.data.regs regZero = 0)
    (hb : c.data.regs regBank = bankBase)
    (hbs : c.data.regs regBankSz = bankSize)
    (hFit : bankBase + bankSize ≤ 2 ^ w)
    (hPtr : 0 < c.data.regs (fR len) → c.data.regs (fR ptr) < bankSize) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 7 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 6 ∧
      c'.data.regs regTmp1 =
        (if c.data.regs (fR len) = 0 then bankBase else c.data.regs (fR ptr) + bankBase) ∧
      c'.data.regs regTmp2 =
        (if c.data.regs (fR outR) < bankSize then c.data.regs (fR outR) + bankBase else bankBase) ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regTmp1 → rg ≠ regTmp2 →
        c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ j (hj : j < 7), p[basePC + j]? = some ((queryAddrPre (fR ptr) (fR len) (fR outR) basePC)[j]'(by simp [queryAddrPre]; omega)) :=
    fun j hj => hProg j (by simp [queryAddrPre]; omega)
  have hT1NeB : regBank ≠ (regTmp1 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT1NeBS : regBankSz ≠ (regTmp1 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT1NeR : ∀ u : Fin r_R, fR u ≠ (regTmp1 : Fin (linkRegs r_R r_A)) := fun u => (sysReg_ne_fR 16 (by decide) u).symm
  have hT2NeT1 : regTmp1 ≠ (regTmp2 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT2NeB : regBank ≠ (regTmp2 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT2NeBS : regBankSz ≠ (regTmp2 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT2NeR : ∀ u : Fin r_R, fR u ≠ (regTmp2 : Fin (linkRegs r_R r_A)) := fun u => (sysReg_ne_fR 17 (by decide) u).symm
  obtain ⟨c_mid, hsMid, hpcM, hmemM, hqM, htcM, htM, hT1M, hFrM⟩ :=
    bankAddrLenZero_exec (spec := spec) (w := w) (maxTime := maxTime) (dst := regTmp1)
      (by simpa [queryAddrPre] using hp 0 (by decide)) (by simpa [queryAddrPre] using hp 1 (by decide))
      (by simpa [queryAddrPre] using hp 2 (by decide))
      (sysReg_ne (by decide)) hT1NeB (hT1NeR len) (hT1NeR ptr) c hpc (by omega) hz hb hFit hPtr
  let c₄ := RAMCfg.mk (basePC + 4) (c_mid.data.set regTmp2 bankBase) (c_mid.time + 1) c_mid.queries c_mid.touched
  have hs3 : ramExec (spec := spec) w p maxTime c_mid = ramExec (spec := spec) w p maxTime c₄ := by
    have h := exec_copy (spec := spec) (w := w) (maxTime := maxTime) (v := bankBase) c_mid
      (by rw [hpcM]; simpa [queryAddrPre] using hp 3 (by decide)) ((hFrM regBank hT1NeB).trans hb) (by omega)
    rw [hpcM, show basePC + 3 + 1 = basePC + 4 by omega] at h; exact h
  by_cases houtLt : c.data.regs (fR outR) < bankSize
  · let c₅ := RAMCfg.mk (basePC + 6) c₄.data (c₄.time + 1) c₄.queries c₄.touched
    have hs4 := exec_branch_lt_true (spec := spec) (w := w) (maxTime := maxTime) c₄
      (by simpa [c₄, queryAddrPre] using hp 4 (by decide))
      (by simp [c₄, RAMData.set, Function.update_of_ne (hT2NeR outR), Function.update_of_ne hT2NeBS,
            hFrM _ (hT1NeR outR), hFrM _ hT1NeBS, hbs, houtLt]) (by dsimp [c₄]; omega)
    let c₆ := RAMCfg.mk (basePC + 7) (c₅.data.set regTmp2 (c.data.regs (fR outR) + bankBase))
      (c₅.time + 1) c₅.queries c₅.touched
    have hs6 := exec_bin (spec := spec) (w := w) (maxTime := maxTime) (v := c.data.regs (fR outR) + bankBase) c₅
      (by simpa [c₅, queryAddrPre] using hp 6 (by decide))
      (by simp [c₅, c₄, RAMData.set, RAMBinOp.eval, Function.update_of_ne (hT2NeR outR),
            Function.update_of_ne hT2NeB, hFrM _ (hT1NeR outR), hFrM _ hT1NeB, hb])
      (by unfold Fits; omega) (by dsimp [c₅, c₄]; omega)
    exact ⟨c₆, hsMid.trans (hs3.trans (hs4.trans hs6)), rfl, hmemM, hqM, htcM, by dsimp [c₆, c₅, c₄]; omega,
      by simp [c₆, c₅, c₄, RAMData.set, Function.update_of_ne hT2NeT1, hT1M],
      by simp [c₆, RAMData.set, houtLt],
      fun rg h1 h2 => by simp [c₆, c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩
  · let c₅ := RAMCfg.mk (basePC + 5) c₄.data (c₄.time + 1) c₄.queries c₄.touched
    have hs4 := exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime) c₄
      (by simpa [c₄, queryAddrPre] using hp 4 (by decide))
      (by simp [c₄, RAMData.set, Function.update_of_ne (hT2NeR outR), Function.update_of_ne hT2NeBS,
            hFrM _ (hT1NeR outR), hFrM _ hT1NeBS, hbs, houtLt]) (by dsimp [c₄]; omega)
    let c₆ := RAMCfg.mk (basePC + 7) c₅.data (c₅.time + 1) c₅.queries c₅.touched
    have hs5 := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c₅
      (by simpa [c₅, queryAddrPre] using hp 5 (by decide)) (by dsimp [c₅, c₄]; omega)
    exact ⟨c₆, hsMid.trans (hs3.trans (hs4.trans hs5)), rfl, hmemM, hqM, htcM, by dsimp [c₆, c₅, c₄]; omega,
      by simp [c₆, c₅, c₄, RAMData.set, Function.update_of_ne hT2NeT1, hT1M],
      by simp [c₆, c₅, c₄, RAMData.set, houtLt],
      fun rg h1 h2 => by simp [c₆, c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩

theorem relocHaltCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime bankBase bankSize exitPC basePC : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)} {ptr len : Fin r_R}
    (hProg : ProgAt p basePC (relocHaltCode ptr len exitPC basePC))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = basePC) (htime : c.time + 5 ≤ maxTime)
    (hz : c.data.regs regZero = 0)
    (hb : c.data.regs regBank = bankBase)
    (hFit : bankBase + bankSize ≤ 2 ^ w)
    (hPtr : 0 < c.data.regs (fR len) → c.data.regs (fR ptr) < bankSize) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 5 ∧
      c'.data.regs regOutPtr =
        (if c.data.regs (fR len) = 0 then bankBase else c.data.regs (fR ptr) + bankBase) ∧
      c'.data.regs regOutLen = c.data.regs (fR len) ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regOutPtr → rg ≠ regOutLen →
        c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ j (hj : j < 5), p[basePC + j]? = some ((relocHaltCode ptr len exitPC basePC)[j]'(by simp [relocHaltCode]; omega)) :=
    fun j hj => hProg j (by simp [relocHaltCode]; omega)
  have hOPNeR : ∀ u : Fin r_R, fR u ≠ (regOutPtr : Fin (linkRegs r_R r_A)) := fun u => (sysReg_ne_fR 14 (by decide) u).symm
  have hOLNeOP : regOutPtr ≠ (regOutLen : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  obtain ⟨c_mid, hsMid, hpcM, hmemM, hqM, htcM, htM, hOPM, hFrM⟩ :=
    bankAddrLenZero_exec (spec := spec) (w := w) (maxTime := maxTime) (dst := regOutPtr)
      (by simpa [relocHaltCode] using hp 0 (by decide)) (by simpa [relocHaltCode] using hp 1 (by decide))
      (by simpa [relocHaltCode] using hp 2 (by decide))
      (sysReg_ne (by decide)) (sysReg_ne (by decide)) (hOPNeR len) (hOPNeR ptr) c hpc (by omega) hz hb hFit hPtr
  let c₄ := RAMCfg.mk (basePC + 4) (c_mid.data.set regOutLen (c.data.regs (fR len)))
    (c_mid.time + 1) c_mid.queries c_mid.touched
  have hs3 : ramExec (spec := spec) w p maxTime c_mid = ramExec (spec := spec) w p maxTime c₄ := by
    have h := exec_copy (spec := spec) (w := w) (maxTime := maxTime) c_mid
      (by rw [hpcM]; simpa [relocHaltCode] using hp 3 (by decide)) (hFrM (fR len) (hOPNeR len)) (by omega)
    rw [hpcM] at h; exact h
  let c₅ := RAMCfg.mk exitPC c₄.data (c₄.time + 1) c₄.queries c₄.touched
  have hs4 := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c₄
    (by simpa [c₄, relocHaltCode] using hp 4 (by decide)) (by dsimp [c₄]; omega)
  exact ⟨c₅, hsMid.trans (hs3.trans hs4), rfl, hmemM, hqM, htcM, by dsimp [c₅, c₄]; omega,
    by simp [c₅, c₄, RAMData.set, Function.update_of_ne hOLNeOP, hOPM],
    by simp [c₅, c₄, RAMData.set],
    fun rg h1 h2 => by simp [c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩

/-- Offset inside `queryDispatchCode mode` of `capLeafCode` for leaf class `clsL`. -/
@[expose] def leafOff (mode : CapMode) (clsL : Fin 4) : ℕ :=
  match mode, clsL.val with
  | .one, 0 => 2
  | .twoSum, 1 => 5
  | .twoSum, 0 => 9
  | .threeRightSum, 2 => 8
  | .threeRightSum, 1 => 12
  | .threeRightSum, 0 => 16
  | .fourSum2, 3 => 8
  | .fourSum2, 2 => 12
  | .fourSum2, 1 => 19
  | .fourSum2, 0 => 23
  | _, _ => 2

theorem queryDispatch_tree_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q maxTime abortPC dPC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {rLen rOutLen : Fin (linkRegs r_R r_A)}
    {clsL : Fin 4}
    (hw : 2 ≤ w)
    (hNotU : mode ≠ .uncapped)
    (hCls : clsL.val < modeNumClasses mode)
    (hProg : ProgAt p dPC (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = dPC + 2) (htime : c.time + 6 ≤ maxTime)
    (hz : c.data.regs regZero = 0) (ho : c.data.regs regOne = 1)
    (_hFitMem : c.data.mem (c.data.regs regTmp1) < 2 ^ w)
    (hTag : leafBitTag mode clsL (c.data.mem (c.data.regs regTmp1))) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = dPC + leafOff mode clsL ∧
      ProgAt p (dPC + leafOff mode clsL)
        (capLeafCode rLen rOutLen clsL abortPC (dPC + queryDispatchLen mode)) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regTmp1) c.touched ∧
      c'.time ≤ c.time + 6 ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regCur → rg ≠ regTmp3 →
        c'.data.regs rg = c.data.regs rg := by
  have hAtJ : ∀ j (hj : j < queryDispatchLen mode),
      p[dPC + j]? = some ((queryDispatchCode w n_q mode rLen rOutLen abortPC dPC)[j]'(by
        rw [queryDispatchCode_length]; exact hj)) :=
    fun j hj => hProg j (by rw [queryDispatchCode_length]; exact hj)
  have hFit2 : Fits w 2 := by unfold Fits; exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hCurNeZ : regZero ≠ (regCur : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hCurNeO : regOne ≠ (regCur : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT3NeZ : regZero ≠ (regTmp3 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT3NeCur : regCur ≠ (regTmp3 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  let w0 := c.data.mem (c.data.regs regTmp1)
  have hFitAnd1 : Fits w (w0 &&& 1) := by
    unfold Fits; exact lt_of_le_of_lt Nat.and_le_right (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw))
  have hFitAnd2 : Fits w (w0 &&& 2) := by
    unfold Fits; exact lt_of_le_of_lt Nat.and_le_right (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw))
  let d1 := c.data.set regCur w0
  let d2 := d1.set regTmp3 (w0 &&& 1)
  let tc1 := insert (c.data.regs regTmp1) c.touched
  let execBit0 (tgt0 : ℕ) (b0 : Bool)
      (hp2 : p[dPC + 2]? = some (.load regCur regTmp1))
      (hp3 : p[dPC + 3]? = some (.bin .and regTmp3 regCur regOne))
      (hp4 : p[dPC + 4]? = some (.branch (.eq regTmp3 regZero) tgt0))
      (htb0 : w0.testBit 0 = b0) :
      ramExec (spec := spec) w p maxTime c =
        ramExec (spec := spec) w p maxTime (RAMCfg.mk (if b0 then dPC + 5 else tgt0) d2 (c.time + 3) c.queries tc1) := by
    let c₁ := RAMCfg.mk (dPC + 3) d1 (c.time + 1) c.queries tc1
    have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
      have h := exec_load (spec := spec) (w := w) (maxTime := maxTime) c (by rw [hpc]; exact hp2) rfl rfl (by omega)
      rw [hpc] at h; exact h
    let c₂ := RAMCfg.mk (dPC + 4) d2 (c₁.time + 1) c₁.queries c₁.touched
    have hs1 := exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₁ hp3
      (by simp [c₁, d1, RAMData.set, RAMBinOp.eval, Function.update_of_ne hCurNeO, ho]) hFitAnd1 (by dsimp [c₁]; omega)
    cases b0
    · have hb0 := (and_one_eq_zero_iff w0).2 htb0
      exact hs0.trans (hs1.trans (exec_branch_eq_true c₂ hp4
        (by simp [c₂, d2, d1, RAMData.set, Function.update_of_ne hT3NeZ, Function.update_of_ne hCurNeZ, hb0, hz])
        (by dsimp [c₂, c₁]; omega)))
    · have hb0 : w0 &&& 1 ≠ 0 := fun h => by rw [(and_one_eq_zero_iff w0).1 h] at htb0; cases htb0
      exact hs0.trans (hs1.trans (exec_branch_eq_false c₂ hp4
        (by simpa [c₂, c₁, d2, d1, RAMData.set, Function.update_of_ne hT3NeZ, Function.update_of_ne hCurNeZ, hz] using hb0)
        (by dsimp [c₂, c₁]; omega)))
  let execBit1 (off tgt1 : ℕ) (b1 : Bool)
      (hpA : p[dPC + off]? = some (.const regTmp3 2))
      (hpB : p[dPC + (off + 1)]? = some (.bin .and regTmp3 regCur regTmp3))
      (hpC : p[dPC + (off + 2)]? = some (.branch (.eq regTmp3 regZero) tgt1))
      (htb1 : w0.testBit 1 = b1) :
      ramExec (spec := spec) w p maxTime (RAMCfg.mk (dPC + off) d2 (c.time + 3) c.queries tc1) =
        ramExec (spec := spec) w p maxTime
          (RAMCfg.mk (if b1 then dPC + (off + 3) else tgt1) ((d2.set regTmp3 2).set regTmp3 (w0 &&& 2))
            (c.time + 6) c.queries tc1) := by
    let c₃ := RAMCfg.mk (dPC + off) d2 (c.time + 3) c.queries tc1
    let c₄ := RAMCfg.mk (dPC + (off + 1)) (d2.set regTmp3 2) (c₃.time + 1) c₃.queries c₃.touched
    have hs3 : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₄ := by
      have h := exec_const (spec := spec) (w := w) (maxTime := maxTime) c₃ hpA hFit2 (by dsimp [c₃]; omega)
      simpa [c₃, c₄, Nat.add_assoc] using h
    let c₅ := RAMCfg.mk (dPC + (off + 2)) (c₄.data.set regTmp3 (w0 &&& 2)) (c₄.time + 1) c₄.queries c₄.touched
    have hs4 : ramExec (spec := spec) w p maxTime c₄ = ramExec (spec := spec) w p maxTime c₅ := by
      have h := exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₄ hpB
        (by simp [c₄, d2, d1, RAMData.set, RAMBinOp.eval, Function.update_of_ne hT3NeCur]) hFitAnd2 (by dsimp [c₄, c₃]; omega)
      simpa [c₄, c₅, Nat.add_assoc] using h
    cases b1
    · have hb1 := (and_two_eq_zero_iff w0).2 htb1
      exact hs3.trans (hs4.trans (exec_branch_eq_true c₅ hpC
        (by simpa [c₅, c₄, c₃, d2, d1, RAMData.set, Function.update_of_ne hT3NeZ, Function.update_of_ne hCurNeZ, hz] using hb1)
        (by dsimp [c₅, c₄, c₃]; omega)))
    · have hb1 : w0 &&& 2 ≠ 0 := fun h => by rw [(and_two_eq_zero_iff w0).1 h] at htb1; cases htb1
      have hs5 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₅ hpC
        (by simpa [c₅, c₄, c₃, d2, d1, RAMData.set, Function.update_of_ne hT3NeZ, Function.update_of_ne hCurNeZ, hz] using hb1)
        (by dsimp [c₅, c₄, c₃]; omega)
      exact hs3.trans (hs4.trans (by simpa [c₅, c₄, c₃, Nat.add_assoc] using hs5))
  have hFr2 : ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regCur → rg ≠ regTmp3 → d2.regs rg = c.data.regs rg :=
    fun rg h1 h2 => by simp [d2, d1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]
  have hFr4 : ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regCur → rg ≠ regTmp3 →
      ((d2.set regTmp3 2).set regTmp3 (w0 &&& 2)).regs rg = c.data.regs rg :=
    fun rg h1 h2 => by simp [d2, d1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]
  cases mode with
  | uncapped => exact absurd rfl hNotU
  | one =>
      have h0 : clsL = 0 := by simp [modeNumClasses] at hCls; exact Fin.ext (by omega)
      subst h0
      refine ⟨c, rfl, hpc, fun i hi => ?_, rfl, rfl, Finset.subset_insert _ _, by omega, fun _ _ _ => rfl⟩
      rw [show leafOff .one 0 = 2 from rfl, show dPC + 2 + i = dPC + (2 + i) by omega]
      rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
  | twoSum =>
      rcases clsL with ⟨_ | _ | _, hltC⟩
      · refine ⟨_, execBit0 (dPC + 9) false (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide))
            (by simpa [leafBitTag] using hTag), rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr2⟩
        rw [show leafOff .twoSum ⟨0, hltC⟩ = 9 from rfl, show dPC + 9 + i = dPC + (9 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · refine ⟨_, execBit0 (dPC + 9) true (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide))
            (by simpa [leafBitTag] using hTag), rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr2⟩
        rw [show leafOff .twoSum ⟨1, hltC⟩ = 5 from rfl, show dPC + 5 + i = dPC + (5 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · simp [modeNumClasses] at hCls
  | threeRightSum =>
      rcases clsL with ⟨_ | _ | _ | _, hltC⟩
      · refine ⟨_, execBit0 (dPC + 16) false (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide))
            (by simpa [leafBitTag] using hTag), rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr2⟩
        rw [show leafOff .threeRightSum ⟨0, hltC⟩ = 16 from rfl, show dPC + 16 + i = dPC + (16 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = true ∧ w0.testBit 1 = false := by simpa [leafBitTag] using hTag
        refine ⟨_, (execBit0 (dPC + 16) true (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) hb0).trans
            (execBit1 5 (dPC + 12) false (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (hAtJ 7 (by decide)) hb1),
            rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr4⟩
        rw [show leafOff .threeRightSum ⟨1, hltC⟩ = 12 from rfl, show dPC + 12 + i = dPC + (12 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = true ∧ w0.testBit 1 = true := by simpa [leafBitTag] using hTag
        refine ⟨_, (execBit0 (dPC + 16) true (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) hb0).trans
            (execBit1 5 (dPC + 12) true (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (hAtJ 7 (by decide)) hb1),
            rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr4⟩
        rw [show leafOff .threeRightSum ⟨2, hltC⟩ = 8 from rfl, show dPC + 8 + i = dPC + (8 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · simp [modeNumClasses] at hCls; omega
  | fourSum2 =>
      rcases clsL with ⟨_ | _ | _ | _ | _, hltC⟩
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = false ∧ w0.testBit 1 = false := by simpa [leafBitTag] using hTag
        refine ⟨_, (execBit0 (dPC + 16) false (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) hb0).trans
            (execBit1 16 (dPC + 23) false (hAtJ 16 (by decide)) (hAtJ 17 (by decide)) (hAtJ 18 (by decide)) hb1),
            rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr4⟩
        rw [show leafOff .fourSum2 ⟨0, hltC⟩ = 23 from rfl, show dPC + 23 + i = dPC + (23 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = false ∧ w0.testBit 1 = true := by simpa [leafBitTag] using hTag
        refine ⟨_, (execBit0 (dPC + 16) false (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) hb0).trans
            (execBit1 16 (dPC + 23) true (hAtJ 16 (by decide)) (hAtJ 17 (by decide)) (hAtJ 18 (by decide)) hb1),
            rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr4⟩
        rw [show leafOff .fourSum2 ⟨1, hltC⟩ = 19 from rfl, show dPC + 19 + i = dPC + (19 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = true ∧ w0.testBit 1 = false := by simpa [leafBitTag] using hTag
        refine ⟨_, (execBit0 (dPC + 16) true (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) hb0).trans
            (execBit1 5 (dPC + 12) false (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (hAtJ 7 (by decide)) hb1),
            rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr4⟩
        rw [show leafOff .fourSum2 ⟨2, hltC⟩ = 12 from rfl, show dPC + 12 + i = dPC + (12 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = true ∧ w0.testBit 1 = true := by simpa [leafBitTag] using hTag
        refine ⟨_, (execBit0 (dPC + 16) true (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) hb0).trans
            (execBit1 5 (dPC + 12) true (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (hAtJ 7 (by decide)) hb1),
            rfl, fun i hi => ?_, rfl, rfl, le_rfl, by dsimp; omega, hFr4⟩
        rw [show leafOff .fourSum2 ⟨3, hltC⟩ = 8 from rfl, show dPC + 8 + i = dPC + (8 + i) by omega]
        rcases i with _ | _ | _ | _ | _ <;> first | exact hAtJ _ (by decide) | (simp at hi; omega)
      · omega

/-! ## 6d. Relocation program length & `ramInstrBits` description bounds -/

theorem relocProg_length_le {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ) :
    (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length ≤ 34 * p_R.length := by
  rw [relocProg_length]
  induction p_R with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      have := relocInstrLen_le mode hd
      omega

theorem natFieldBits_pos_two (n : ℕ) : 2 ≤ natFieldBits n := by
  unfold natFieldBits; omega

theorem ramInstrBits_ge_six {r : ℕ} (instr : RAMInstr r) : 6 ≤ ramInstrBits instr := by
  cases instr with
  | branch cnd _ => cases cnd <;> simp [ramInstrBits, natFieldBits] <;> omega
  | _ => simp [ramInstrBits, natFieldBits]; omega

theorem relocInstr_ramInstrBits_le {r_R r_A : ℕ} (w n_q B_pc : ℕ) (mode : CapMode)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC curPC : ℕ) (instr : RAMInstr r_R)
    (hExitB : natFieldBits exitPC ≤ B_pc)
    (hAbB : natFieldBits abortPC ≤ B_pc)
    (hCurB : ∀ u ≤ 34, natFieldBits (curPC + u) ≤ B_pc)
    (hOffB : ∀ t < p_R.length, natFieldBits (basePC + relocOff mode p_R t) ≤ B_pc) :
    ((relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC instr).map ramInstrBits).sum ≤
      1060 + 2 * w + 15 * B_pc + 10 * ramInstrBits instr ∧
    (w ≤ 192 → B_pc ≤ 96 →
      ((relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC instr).map ramInstrBits).sum ≤
        250 * ramInstrBits instr) := by
  have hZ : natFieldBits (regZero (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hO : natFieldBits (regOne (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hB : natFieldBits (regBank (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hBS : natFieldBits (regBankSz (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hOP : natFieldBits (regOutPtr (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hOL : natFieldBits (regOutLen (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hT2 : natFieldBits (regTmp2 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hT3 : natFieldBits (regTmp3 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hCur : natFieldBits (regCur (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hCap10 : ∀ j : Fin 4, natFieldBits (capReg (r_R := r_R) (r_A := r_A) j).val ≤ 10 := fun j => by
    fin_cases j <;> exact natFieldBits_le_of_lt_pow (k := 4) (by simp [capReg, sysReg])
  have hTargB : ∀ t, natFieldBits (relocTarget mode p_R basePC abortPC t) ≤ B_pc := fun t => by
    unfold relocTarget; split_ifs with ht <;> [exact hOffB t ht; exact hAbB]
  have hN2 : natFieldBits 2 ≤ 6 := natFieldBits_le_of_lt_pow (k := 2) (by decide)
  have hMinB := natFieldBits_min_two_pow_sub_one_le w n_q
  cases instr with
  | const d _ => have := natFieldBits_fR_le (r_A := r_A) d; simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; exact ⟨by omega, fun _ _ => by omega⟩
  | copy d s | load d s | store d s | rand d s =>
      have := natFieldBits_fR_le (r_A := r_A) d; have := natFieldBits_fR_le (r_A := r_A) s
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
      exact ⟨by omega, fun _ _ => by omega⟩
  | bin _ d i1 i2 =>
      have := natFieldBits_fR_le (r_A := r_A) d; have := natFieldBits_fR_le (r_A := r_A) i1; have := natFieldBits_fR_le (r_A := r_A) i2
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
      exact ⟨by omega, fun _ _ => by omega⟩
  | jump t =>
      have := hTargB t; have := natFieldBits_pos_two t
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
      exact ⟨by omega, fun _ _ => by omega⟩
  | branch cnd t =>
      have := hTargB t
      cases cnd with
      | eq i1 i2 | lt i1 i2 =>
          have := natFieldBits_fR_le (r_A := r_A) i1; have := natFieldBits_fR_le (r_A := r_A) i2
          have := natFieldBits_pos_two i1.val; have := natFieldBits_pos_two i2.val
          simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
          exact ⟨by omega, fun _ _ => by omega⟩
  | «macro» _ p1 p2 p3 p4 =>
      have := natFieldBits_fR_le (r_A := r_A) p1; have := natFieldBits_fR_le (r_A := r_A) p2
      have := natFieldBits_fR_le (r_A := r_A) p3; have := natFieldBits_fR_le (r_A := r_A) p4
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
      exact ⟨by omega, fun _ _ => by omega⟩
  | halt ptr len =>
      have := natFieldBits_fR_le (r_A := r_A) ptr; have := natFieldBits_fR_le (r_A := r_A) len
      have := natFieldBits_pos_two ptr.val; have := natFieldBits_pos_two len.val; have := hCurB 3 (by decide)
      simp only [relocInstr, relocHaltCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
      exact ⟨by omega, fun _ _ => by omega⟩
  | query ptr len outR outLen =>
      have := natFieldBits_fR_le (r_A := r_A) ptr; have := natFieldBits_fR_le (r_A := r_A) len
      have := natFieldBits_fR_le (r_A := r_A) outR; have := natFieldBits_fR_le (r_A := r_A) outLen
      have := natFieldBits_pos_two ptr.val; have := natFieldBits_pos_two len.val
      have := natFieldBits_pos_two outR.val; have := natFieldBits_pos_two outLen.val
      have hPreSum : ((queryAddrPre (r_A := r_A) (fR ptr) (fR len) (fR outR) curPC).map ramInstrBits).sum ≤
          206 + natFieldBits ptr.val + natFieldBits len.val + 2 * natFieldBits outR.val + 3 * B_pc := by
        have := hCurB 3 (by decide); have := hCurB 6 (by decide); have := hCurB 7 (by decide)
        simp only [queryAddrPre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      have hLeafSum : ∀ (cls : Fin 4) (u : ℕ), u ≤ 34 →
          ((capLeafCode (r_A := r_A) (fR len) (fR outLen) cls abortPC (curPC + u)).map ramInstrBits).sum ≤
            123 + natFieldBits len.val + natFieldBits outLen.val + 2 * B_pc := fun cls u hu => by
        have := hCurB u hu; have := hCap10 cls
        simp only [capLeafCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      have hDispSum : ((queryDispatchCode (r_A := r_A) w n_q mode (fR len) (fR outLen) abortPC (curPC + 7)).map ramInstrBits).sum ≤
          830 + 2 * w + 5 * natFieldBits len.val + 4 * natFieldBits outLen.val + 12 * B_pc := by
        cases mode with
        | uncapped => simp only [queryDispatchCode, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
        | one => have := hLeafSum 0 13 (by decide); simp only [queryDispatchCode, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; rw [show curPC + 7 + 6 = curPC + 13 by omega]; omega
        | twoSum => have := hLeafSum 1 20 (by decide); have := hLeafSum 0 20 (by decide); have := hCurB 16 (by decide); simp only [queryDispatchCode, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; rw [show curPC + 7 + 2 + 7 = curPC + 16 by omega, show curPC + 7 + 13 = curPC + 20 by omega]; omega
        | threeRightSum => have := hLeafSum 2 27 (by decide); have := hLeafSum 1 27 (by decide); have := hLeafSum 0 27 (by decide); have := hCurB 23 (by decide); have := hCurB 19 (by decide); simp only [queryDispatchCode, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; rw [show curPC + 7 + 2 + 14 = curPC + 23 by omega, show curPC + 7 + 2 + 10 = curPC + 19 by omega, show curPC + 7 + 20 = curPC + 27 by omega]; omega
        | fourSum2 => have := hLeafSum 3 34 (by decide); have := hLeafSum 2 34 (by decide); have := hLeafSum 1 34 (by decide); have := hLeafSum 0 34 (by decide); have := hCurB 23 (by decide); have := hCurB 19 (by decide); have := hCurB 30 (by decide); simp only [queryDispatchCode, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; rw [show curPC + 7 + 2 + 14 = curPC + 23 by omega, show curPC + 7 + 2 + 10 = curPC + 19 by omega, show curPC + 7 + 2 + 21 = curPC + 30 by omega, show curPC + 7 + 27 = curPC + 34 by omega]; omega
      simp only [relocInstr, relocQueryCode, List.map_append, List.sum_append]
      rw [show ramInstrBits (.query ptr len outR outLen) = 4 + natFieldBits ptr.val + natFieldBits len.val + natFieldBits outR.val + natFieldBits outLen.val from rfl]
      exact ⟨by omega, fun _ _ => by omega⟩

theorem relocProg_ramInstrBits_le {r_R r_A : ℕ} (w n_q B_pc : ℕ) (mode : CapMode)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ)
    (hExitB : natFieldBits exitPC ≤ B_pc)
    (hAbB : natFieldBits abortPC ≤ B_pc)
    (hMaxB : ∀ t ≤ basePC + 34 * p_R.length, natFieldBits t ≤ B_pc) :
    ((relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).map ramInstrBits).sum ≤
      (1060 + 2 * w + 15 * B_pc) * p_R.length + 10 * (p_R.map ramInstrBits).sum ∧
    (w ≤ 192 → B_pc ≤ 96 →
      ((relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).map ramInstrBits).sum ≤
        250 * (p_R.map ramInstrBits).sum) := by
  have hOffB : ∀ t < p_R.length, natFieldBits (basePC + relocOff mode p_R t) ≤ B_pc := by
    intro t _
    apply hMaxB
    have h1 : relocOff mode p_R t ≤ (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length := by
      rw [relocProg_length]
      exact relocOff_le_sum mode p_R t
    have h2 := relocProg_length_le (r_A := r_A) w n_q mode p_R basePC exitPC abortPC
    omega
  have hAux : ∀ (curPC : ℕ) (rem : RAMProgram r_R),
      curPC + 34 * rem.length ≤ basePC + 34 * p_R.length →
      ((relocProgAux (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC rem).map ramInstrBits).sum ≤
        (1060 + 2 * w + 15 * B_pc) * rem.length + 10 * (rem.map ramInstrBits).sum ∧
      (w ≤ 192 → B_pc ≤ 96 →
        ((relocProgAux (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC rem).map ramInstrBits).sum ≤
          250 * (rem.map ramInstrBits).sum) := by
    intro curPC rem
    induction rem generalizing curPC with
    | nil => intro _; simp [relocProgAux]
    | cons hd tl ih =>
        intro hBnd
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hBnd
        have hLenHd := relocInstrLen_le mode hd
        obtain ⟨hHd1, hHd2⟩ := relocInstr_ramInstrBits_le (r_A := r_A) w n_q B_pc mode p_R
          basePC exitPC abortPC curPC hd hExitB hAbB
          (fun u hu => hMaxB (curPC + u) (by omega)) hOffB
        obtain ⟨hTl1, hTl2⟩ := ih (curPC + (relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC
          abortPC curPC hd).length) (by rw [relocInstr_length]; omega)
        simp only [relocProgAux, List.map_append, List.sum_append, List.length_cons,
          List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
        exact ⟨by omega, fun hw hB => by have := hHd2 hw hB; have := hTl2 hw hB; omega⟩
  exact hAux basePC p_R le_rfl

/-! ## 6e. Full phase-relocation simulation (`PhaseRel`, `relocProg_halts_sim`, `relocProg_exec_coup`) -/

/-- State correspondence between `c_R` (running `p_R` in `[0, bankSize)`) and `c_L` (running
`relocProg` in `[bankBase, bankBase + bankSize)`). -/
structure PhaseRel {r_R r_A : ℕ} (w bankBase bankSize : ℕ)
    (c_R : RAMCfg r_R) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop where
  zero_ok : c_L.data.regs regZero = 0
  one_ok : c_L.data.regs regOne = 1
  bank_ok : c_L.data.regs regBank = bankBase
  banksz_ok : c_L.data.regs regBankSz = bankSize
  caps_fit : ∀ j : Fin 4, c_L.data.regs (capReg j) < 2 ^ w
  regs_eq : ∀ i : Fin r_R, c_L.data.regs (fR i) = c_R.data.regs i
  mem_eq : ∀ addr < bankSize, c_L.data.mem (bankBase + addr) = c_R.data.mem addr

theorem PhaseRel.of_data {r_R r_A w bankBase bankSize : ℕ}
    {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)}
    (h : PhaseRel w bankBase bankSize c_R c_L)
    (c_R' : RAMCfg r_R) (c_L' : RAMCfg (linkRegs r_R r_A))
    (hR : c_R'.data = c_R.data) (hL : c_L'.data = c_L.data) :
    PhaseRel w bankBase bankSize c_R' c_L' := by
  rcases h with ⟨h0, h1, hb, hbs, hc, hr, hm⟩
  exact ⟨by rw [hL]; exact h0, by rw [hL]; exact h1, by rw [hL]; exact hb,
    by rw [hL]; exact hbs, fun j => by rw [hL]; exact hc j,
    fun i => by rw [hL, hR]; exact hr i, fun a ha => by rw [hL, hR]; exact hm a ha⟩

theorem PhaseRel.set_fR {r_R r_A w bankBase bankSize : ℕ}
    {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)}
    (c_R' : RAMCfg r_R) (c_L' : RAMCfg (linkRegs r_R r_A))
    (d : Fin r_R) (v : ℕ)
    (hR : c_R'.data = c_R.data.set d v) (hL : c_L'.data = c_L.data.set (fR d) v)
    (h : PhaseRel w bankBase bankSize c_R c_L) :
    PhaseRel w bankBase bankSize c_R' c_L' where
  zero_ok := by
    rw [hL]; simp only [RAMData.set, Function.update_of_ne (sysReg_ne_fR 0 (by decide) d)]
    exact h.zero_ok
  one_ok := by
    rw [hL]; simp only [RAMData.set, Function.update_of_ne (sysReg_ne_fR 1 (by decide) d)]
    exact h.one_ok
  bank_ok := by
    rw [hL]; simp only [RAMData.set, Function.update_of_ne (sysReg_ne_fR 3 (by decide) d)]
    exact h.bank_ok
  banksz_ok := by
    rw [hL]; simp only [RAMData.set, Function.update_of_ne (sysReg_ne_fR 4 (by decide) d)]
    exact h.banksz_ok
  caps_fit j := by
    rw [hL]; simp only [RAMData.set, Function.update_of_ne (capReg_ne_fR j d)]
    exact h.caps_fit j
  regs_eq i := by
    rw [hL, hR]
    by_cases hi : i = d
    · subst hi; simp [RAMData.set]
    · have hne : fR (r_A := r_A) i ≠ fR d := fun heq => hi (fR_injective heq)
      simp only [RAMData.set, Function.update_of_ne hne, Function.update_of_ne hi]
      exact h.regs_eq i
  mem_eq a ha := by rw [hL, hR]; exact h.mem_eq a ha

/-- Registers in `linkRegs r_R r_A` never modified by `relocProg` (`fA j`, `regRetIdx`, `regAOut`,
`regAPtr`, `regStage`, `regALen`, `regSrcB`, `regW`, `regZero`, `regOne`, `regBank`, `regBankSz`,
and inactive `capReg j`). -/
@[expose] def IsRelocPreservedReg {r_R r_A : ℕ} (mode : CapMode)
    (rg : Fin (linkRegs r_R r_A)) : Prop :=
  rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ rg ≠ regTmp3 ∧ rg ≠ regCur ∧
  rg ≠ regOutPtr ∧ rg ≠ regOutLen ∧
  (∀ i : Fin r_R, rg ≠ fR i) ∧
  (∀ j : Fin 4, j.val < modeNumClasses mode → rg ≠ capReg j)

theorem capReg_ne_other_sys {r_R r_A : ℕ} (j : Fin 4) (k : ℕ) (hk : k < 22)
    (hnot : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) :
    capReg (r_R := r_R) (r_A := r_A) j ≠ sysReg k hk := by
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩
  · exact sysReg_ne (ha := by decide) hnot.1.symm
  · exact sysReg_ne (ha := by decide) hnot.2.1.symm
  · exact sysReg_ne (ha := by decide) hnot.2.2.1.symm
  · exact sysReg_ne (ha := by decide) hnot.2.2.2.symm
  · omega

theorem isRelocPreservedReg_fA {r_R r_A : ℕ} (mode : CapMode) (i : Fin r_A) :
    IsRelocPreservedReg mode (fA (r_R := r_R) i) :=
  ⟨(sysReg_ne_fA 16 (by decide) i).symm,
   (sysReg_ne_fA 17 (by decide) i).symm,
   (sysReg_ne_fA 18 (by decide) i).symm,
   (sysReg_ne_fA 19 (by decide) i).symm,
   (sysReg_ne_fA 14 (by decide) i).symm,
   (sysReg_ne_fA 15 (by decide) i).symm,
   fun u => (fR_ne_fA u i).symm,
   fun j _ => (capReg_ne_fA j i).symm⟩

theorem isRelocPreservedReg_sys {r_R r_A : ℕ} (mode : CapMode) (k : ℕ) (hk : k < 22)
    (hnot : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 18 ∧ k ≠ 19) :
    IsRelocPreservedReg (r_R := r_R) (r_A := r_A) mode (sysReg k hk) :=
  ⟨sysReg_ne (hb := by decide) hnot.2.2.2.2.2.2.1,
   sysReg_ne (hb := by decide) hnot.2.2.2.2.2.2.2.1,
   sysReg_ne (hb := by decide) hnot.2.2.2.2.2.2.2.2.1,
   sysReg_ne (hb := by decide) hnot.2.2.2.2.2.2.2.2.2,
   sysReg_ne (hb := by decide) hnot.2.2.2.2.1,
   sysReg_ne (hb := by decide) hnot.2.2.2.2.2.1,
   fun u => sysReg_ne_fR k hk u,
   fun j _ => (capReg_ne_other_sys j k hk ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1⟩).symm⟩

theorem isQueryBoundP_map_iff {ι : Type} {T : OracleSpec ι} {α β : Type}
    (f : α → β) (X : OracleComp T α) (P : ι → Prop) [DecidablePred P] (n : ℕ) :
    IsQueryBoundP (f <$> X) P n ↔ IsQueryBoundP X P n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [map_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      exact and_congr_right fun _ => forall_congr' fun u => ih u _

private theorem pc_lt_of_ramRunHaltsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime Q S : ℕ} {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {fuel : ℕ} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c) :
    c.pc < p.length := by
  cases fuel with
  | zero => exact False.elim h
  | succ _ =>
      by_contra hge
      have hNone : p[c.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      exact h.2.2.2.2.2 .fault (by simp [ramStepWithin, hNone, supportAnsAt])

private theorem mem_supportAnsAt_query_inl_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} (u : ℕ) (v : Fin (u + 1))
    (k : Fin (u + 1) → OracleComp (unifSpec + spec) α) {z : α}
    (hz : z ∈ supportAnsAt (spec := spec) ansBudget (k v)) :
    z ∈ supportAnsAt (spec := spec) ansBudget
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (Fin (u + 1))) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind]
  rw [support_bind]
  exact Set.mem_iUnion.2 ⟨v, Set.mem_iUnion.2 ⟨by simp [restrictAnsAt], hz⟩⟩

private theorem simulateQ_ramExec_rand {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    (c : RAMCfg r) {d s : Fin r} {u : ℕ}
    (hp : p[c.pc]? = some (.rand d s))
    (hu : c.data.regs s = u)
    (ht : c.time + 1 ≤ maxTime) (hs_fit : u < 2 ^ w) :
    simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
      (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inl u) :
        OracleComp (unifSpec + specAnsAt spec ansBudget) (unifSpec.Range u)) >>=
          fun v =>
            simulateQ (restrictAnsAt (spec := spec) ansBudget)
              (ramExec (spec := spec) w p maxTime
                (RAMCfg.mk (c.pc + 1) (c.data.set d v.val) (c.time + 1) c.queries c.touched)) := by
  subst hu
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, ht, ↓reduceIte, bind_assoc, simulateQ_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
  have hFv : Fits w v.val := by
    unfold Fits; have := v.isLt; omega
  simp [hFv, ht]

private theorem simulateQ_ramExec_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    (c : RAMCfg r) {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem))
    (hPost : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ maxTime) :
    simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
      (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansBudget)
          { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
          let ws := packBits w bits
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime
              { pc := c.pc + 1
                data := ⟨Function.update c.data.regs outLen bits.length,
                  writeWords c.data.mem (c.data.regs outR) ws⟩
                time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                queries := c.queries + 1
                touched := c.touched ∪
                  Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                  Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }) := by
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
  change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
      OracleComp (unifSpec + specAnsAt spec ansBudget)
        { a : spec.Range q // ShortAnsAt spec ansBudget q a })) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => ?_
  obtain ⟨hF1, hF2, hT⟩ := hPost ans
  simp [hF1, hF2, hT]

/-- Classified one-instruction lockstep outcome of `relocProg` simulating `p_R`. -/
inductive RelocStepOutcome {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode) (clsPred : Fin 4 → spec.Domain → Bool)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ)
    (p_L : RAMProgram (linkRegs r_R r_A))
    (maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (post_R : List Bool → RAMSnapshot r_R → Prop)
    (fuel : ℕ) (c_R : RAMCfg r_R) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop where
  | detNext (c_R' : RAMCfg r_R) (c_L' : RAMCfg (linkRegs r_R r_A))
      (hHalts' : ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R')
      (hFits' : RAMDataFits w c_R'.data)
      (hExecR : ramExec (spec := spec) w p_R maxTime_R c_R =
        ramExec (spec := spec) w p_R maxTime_R c_R')
      (hExecL : ramExec (spec := spec) w p_L maxTime_L c_L =
        ramExec (spec := spec) w p_L maxTime_L c_L')
      (hRel' : PhaseRel w bankBase bankSize c_R' c_L')
      (hpcL' : c_L'.pc = basePC + relocOff mode p_R c_R'.pc)
      (hTimeStep : c_L'.time ≤ c_L.time + 2 * (c_R'.time - c_R.time))
      (hTimeR : c_R.time < c_R'.time ∧ c_R'.time ≤ maxTime_R)
      (hQEq : c_R'.queries = c_R.queries ∧ c_L'.queries = c_L.queries)
      (hTouched : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize))
      (hMemOut : ∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c_L'.data.mem addr = c_L.data.mem addr)
      (hPres : ∀ rg, IsRelocPreservedReg mode rg → c_L'.data.regs rg = c_L.data.regs rg)
      (hCapEq : ∀ j : Fin 4, j.val < modeNumClasses mode →
        c_L'.data.regs (capReg j) = c_L.data.regs (capReg j))
  | randNext (s : Fin r_R)
      (nextR : unifSpec.Range (c_R.data.regs s) → RAMCfg r_R)
      (nextL : unifSpec.Range (c_R.data.regs s) → RAMCfg (linkRegs r_R r_A))
      (hSimR : simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_R maxTime_R c_R) =
        (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget)
          (.inl (c_R.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec ansBudget)
              (unifSpec.Range (c_R.data.regs s))) >>= fun v =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_R maxTime_R (nextR v)))
      (hSimL : simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_L maxTime_L c_L) =
        (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget)
          (.inl (c_R.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec ansBudget)
              (unifSpec.Range (c_R.data.regs s))) >>= fun v =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_L maxTime_L (nextL v)))
      (hBr : ∀ v,
        ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
          (fun s => ∀ a ∈ s, a < bankSize) post_R fuel (nextR v) ∧
        RAMDataFits w (nextR v).data ∧
        PhaseRel w bankBase bankSize (nextR v) (nextL v) ∧
        (nextL v).pc = basePC + relocOff mode p_R (nextR v).pc ∧
        (nextL v).time ≤ c_L.time + 2 * ((nextR v).time - c_R.time) ∧
        (c_R.time < (nextR v).time ∧ (nextR v).time ≤ maxTime_R) ∧
        ((nextR v).queries = c_R.queries ∧ (nextL v).queries = c_L.queries) ∧
        (nextL v).touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
          (nextL v).data.mem addr = c_L.data.mem addr) ∧
        (∀ rg, IsRelocPreservedReg mode rg → (nextL v).data.regs rg = c_L.data.regs rg) ∧
        (∀ j : Fin 4, j.val < modeNumClasses mode →
          (nextL v).data.regs (capReg j) = c_L.data.regs (capReg j)))
  | haltExit (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_exit : RAMCfg (linkRegs r_R r_A))
      (hExecR : ramExec (spec := spec) w p_R maxTime_R c_R = pure (some (out_R, c_R_end)))
      (hExecL : ramExec (spec := spec) w p_L maxTime_L c_L =
        ramExec (spec := spec) w p_L maxTime_L c_exit)
      (hEndR : c_R_end.time ≤ maxTime_R ∧ c_R_end.queries ≤ Q_R ∧ c_R_end.touched.card ≤ S_R ∧
        (∀ a ∈ c_R_end.touched, a < bankSize) ∧ post_R out_R ⟨c_R_end.data, c_R_end.touched⟩)
      (hFitsEnd : RAMDataFits w c_R_end.data)
      (hRelEnd : PhaseRel w bankBase bankSize c_R_end c_exit)
      (hpcEx : c_exit.pc = exitPC)
      (hOutEq : unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr)
        (c_exit.data.regs regOutLen) = out_R)
      (hOutBounds : bankBase ≤ c_exit.data.regs regOutPtr ∧
        c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤ bankBase + bankSize)
      (hTimeEx : c_exit.time + 2 * wordsFor w (c_exit.data.regs regOutLen) ≤
          c_L.time + 2 * (c_R_end.time - c_R.time) + 3 ∧
        c_R.time < c_R_end.time)
      (hQEx : c_R_end.queries = c_R.queries ∧ c_exit.queries = c_L.queries)
      (hTouchedEx : c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize))
      (hMemOutEx : ∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c_exit.data.mem addr = c_L.data.mem addr)
      (hPresEx : ∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg)
      (hCapEx : ∀ j : Fin 4, j.val < modeNumClasses mode →
        c_exit.data.regs (capReg j) = c_L.data.regs (capReg j))
  | abortExit (ptr len outR outLen : Fin r_R) (q : spec.Domain) (rem : List Bool)
      (nextR : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg r_R)
      (c_ab : RAMCfg (linkRegs r_R r_A))
      (hpR : p_R[c_R.pc]? = some (.query ptr len outR outLen))
      (hRangeIn : ∀ x ∈ Finset.Ico (c_R.data.regs ptr)
        (c_R.data.regs ptr + wordsFor w (c_R.data.regs len)), x < bankSize)
      (hDec : BitCodec.decode (α := spec.Domain)
        (unpackWords w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)) = some (q, rem))
      (hSimR : simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_R maxTime_R c_R) =
        (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_R maxTime_R (nextR ans)))
      (hGuardViol : (c_R.data.regs len ≤ min n_q (2 ^ w - 1) ∧
        ∀ j : Fin 4, j.val < modeNumClasses mode → clsPred j q = true →
          0 < c_L.data.regs (capReg j)) → False)
      (hExecAb : ramExec (spec := spec) w p_L maxTime_L c_L =
        ramExec (spec := spec) w p_L maxTime_L c_ab)
      (hpcAb : c_ab.pc = abortPC)
      (hzAb : c_ab.data.regs regZero = 0)
      (hTimeAb : c_ab.time ≤ c_L.time + 15 ∧ c_ab.time + 2 ≤ maxTime_L)
      (hQAb : c_ab.queries = c_L.queries)
      (hTouchedAb : c_ab.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize))
      (hMemOutAb : ∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c_ab.data.mem addr = c_L.data.mem addr)
      (hPresAb : ∀ rg, IsRelocPreservedReg mode rg → c_ab.data.regs rg = c_L.data.regs rg)
      (hCapAb : ∀ j : Fin 4, j.val < modeNumClasses mode →
        c_ab.data.regs (capReg j) = c_L.data.regs (capReg j))
  | queryStep (q : spec.Domain)
      (nextR : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg r_R)
      (nextL : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg (linkRegs r_R r_A))
      (hSimR : simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_R maxTime_R c_R) =
        (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_R maxTime_R (nextR ans)))
      (hSimL : simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_L maxTime_L c_L) =
        (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_L maxTime_L (nextL ans)))
      (hPosCap : mode ≠ .uncapped →
        ∃ clsL : Fin 4, clsL.val < modeNumClasses mode ∧ clsPred clsL q = true ∧
          0 < c_L.data.regs (capReg clsL) ∧
          ∀ j : Fin 4, j.val < modeNumClasses mode → clsPred j q = decide (j = clsL))
      (hBr : ∀ ans,
        ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
          (fun s => ∀ a ∈ s, a < bankSize) post_R fuel (nextR ans) ∧
        RAMDataFits w (nextR ans).data ∧
        PhaseRel w bankBase bankSize (nextR ans) (nextL ans) ∧
        (nextL ans).pc = basePC + relocOff mode p_R (nextR ans).pc ∧
        (nextL ans).time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 16 ∧
        (c_R.time < (nextR ans).time ∧ (nextR ans).time ≤ maxTime_R) ∧
        ((nextR ans).queries = c_R.queries + 1 ∧ (nextL ans).queries = c_L.queries + 1) ∧
        (nextL ans).touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
          (nextL ans).data.mem addr = c_L.data.mem addr) ∧
        (∀ rg, IsRelocPreservedReg mode rg → (nextL ans).data.regs rg = c_L.data.regs rg) ∧
        (∀ j : Fin 4, j.val < modeNumClasses mode →
          (nextL ans).data.regs (capReg j) =
            if clsPred j q = true then c_L.data.regs (capReg j) - 1
            else c_L.data.regs (capReg j)))

private theorem relocProg_step_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)}
    {ptr len outR outLen : Fin r_R}
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hHalts : ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
      (fun s => ∀ a ∈ s, a < bankSize) post_R (fuel + 1) c_R)
    (hFits_R : RAMDataFits w c_R.data)
    (hRel : PhaseRel w bankBase bankSize c_R c_L)
    (hpc_L : c_L.pc = basePC + relocOff mode p_R c_R.pc)
    (hTime_L : c_L.time + 2 * (maxTime_R - c_R.time) + 19 ≤ maxTime_L)
    (hp_R : p_R[c_R.pc]? = some (.query ptr len outR outLen)) :
    RelocStepOutcome spec w n_q mode clsPred p_R basePC exitPC abortPC p_L
      maxTime_R Q_R S_R maxTime_L bankBase bankSize ansBudget post_R fuel c_R c_L := by
  obtain ⟨_, _, _, _, hPreOK, hStep_R⟩ := hHalts
  have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := hStep_R .fault
  have hPreFact : c_R.queries + 1 ≤ Q_R ∧
      ∀ x ∈ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + wordsFor w (c_R.data.regs len)),
        x < bankSize := by
    unfold ramQueryPreOK at hPreOK
    rw [hp_R] at hPreOK
    exact ⟨hPreOK.1, fun x hx => hPreOK.2.2 x (Finset.mem_union_right _ hx)⟩
  obtain ⟨hq_lt, hRangeIn⟩ := hPreFact
  have hpre_R : c_R.time + (1 + wordsFor w (c_R.data.regs len)) ≤ maxTime_R := by
    by_contra hlt
    exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hlt, supportAnsAt])
  have hFitsIn_R : Fits w (c_R.data.regs ptr + wordsFor w (c_R.data.regs len)) := by
    by_contra hnf
    exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hnf, supportAnsAt])
  have hDecSome : (BitCodec.decode (α := spec.Domain)
      (unpackWords w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len))).isSome = true := by
    cases hD : BitCodec.decode (α := spec.Domain)
        (unpackWords w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)) with
    | none =>
        exfalso
        exact hNoFault (by
          simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hD, supportAnsAt])
    | some _ => rfl
  rcases Option.isSome_iff_exists.1 hDecSome with ⟨⟨q, rem⟩, hDec_R⟩
  -- Define `nextR` and verify all post-query properties on `R` for every `ShortAnsAt` answer!
  let nw := wordsFor w (c_R.data.regs len)
  let nextR : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg r_R := fun ans =>
    let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
    let ws := packBits w bits
    { pc := c_R.pc + 1
      data := ⟨Function.update c_R.data.regs outLen bits.length,
        writeWords c_R.data.mem (c_R.data.regs outR) ws⟩
      time := c_R.time + 1 + nw + ws.length
      queries := c_R.queries + 1
      touched := c_R.touched ∪ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw) ∪
        Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length) }
  have hAnsR : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c_R.data.regs outR + ws.length) ∧
      c_R.time + 1 + nw + ws.length ≤ maxTime_R ∧
      ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel (nextR ans) ∧
      RAMDataFits w (nextR ans).data ∧
      (∀ x ∈ Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length), x < bankSize) := by
    intro ans
    dsimp only
    let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
    let ws := packBits w bits
    have hFO : Fits w bits.length ∧ Fits w (c_R.data.regs outR + ws.length) := by
      by_contra hnf
      apply hNoFault
      unfold ramStepWithin ramStep
      simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc]
      refine mem_supportAnsAt_query_inr_bind q ans.1 ans.2 _ ?_
      change RAMStep.fault ∈ supportAnsAt (spec := spec) ansBudget
        ((if Fits w bits.length ∧ Fits w (c_R.data.regs outR + ws.length) then _ else pure RAMStep.fault) >>= _)
      simp [hnf, supportAnsAt]
    have hTR : c_R.time + 1 + nw + ws.length ≤ maxTime_R := by
      by_contra hnt
      apply hNoFault
      unfold ramStepWithin ramStep
      simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc]
      refine mem_supportAnsAt_query_inr_bind q ans.1 ans.2 _ ?_
      simp [hFO.1, hFO.2, hnt, nw, ws, bits, supportAnsAt]
    have hMemNext : RAMStep.next (nextR ans) ∈ supportAnsAt (spec := spec) ansBudget
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := by
      unfold ramStepWithin ramStep
      simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc]
      refine mem_supportAnsAt_query_inr_bind q ans.1 ans.2 _ ?_
      simp [hFO.1, hFO.2, hTR, nextR, nw, ws, bits, supportAnsAt]
    have hH' := hStep_R (.next (nextR ans)) hMemNext
    have hFits' := (ramDataFits_ramStepWithin hFits_R
      (supportAnsAt_subset_support ansBudget _ hMemNext)).1 (nextR ans) rfl
    have hROut : ∀ x ∈ Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length),
        x < bankSize := by
      cases fuel with
      | zero => exact False.elim hH'
      | succ _ => exact fun x hx => hH'.2.2.2.1 x (Finset.mem_union_right _ hx)
    exact ⟨hFO.1, hFO.2, hTR, hH', hFits', hROut⟩
  have hSimR : simulateQ (restrictAnsAt (spec := spec) ansBudget)
      (ramExec (spec := spec) w p_R maxTime_R c_R) =
      (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansBudget)
          { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
        simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_R maxTime_R (nextR ans)) :=
    simulateQ_ramExec_query w maxTime_R c_R hp_R hpre_R hFitsIn_R hDec_R
      (fun ans => ⟨(hAnsR ans).1, (hAnsR ans).2.1, (hAnsR ans).2.2.1⟩)
  -- Locate relocated block in `p_L`!
  obtain ⟨hpc_lt, hp_R_get⟩ := List.getElem?_eq_some_iff.1 hp_R
  have hSegL := relocProg_progAt w n_q mode p_R basePC exitPC abortPC hProg hpc_lt
  rw [hp_R_get] at hSegL
  let curPC := basePC + relocOff mode p_R c_R.pc
  let dPC := curPC + 7
  obtain ⟨hP_pre, hP_disp⟩ := ProgAt.split_append hSegL
  simp only [queryAddrPre_length] at hP_disp
  have hPtrLt : 0 < c_R.data.regs len → c_R.data.regs ptr < bankSize := by
    intro hpos
    have hwfPos : 1 ≤ nw := by
      dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_pos (by omega) (by omega)
    exact hRangeIn (c_R.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  -- Execute `queryAddrPre` on `c_L`!
  obtain ⟨c_pre, hs_pre, hpc_pre, hmem_pre, hq_pre, htc_pre, ht_pre, hT1_pre, hT2_pre, hFr_pre⟩ :=
    queryAddrPre_exec (spec := spec) (w := w) (maxTime := maxTime_L)
      (bankBase := bankBase) (bankSize := bankSize)
      hP_pre c_L hpc_L (by omega) hRel.zero_ok hRel.bank_ok hRel.banksz_ok (by omega)
      (by rw [hRel.regs_eq len, hRel.regs_eq ptr]; exact hPtrLt)
  rw [hRel.regs_eq len, hRel.regs_eq ptr] at hT1_pre
  rw [hRel.regs_eq outR] at hT2_pre
  -- Execute `lenGuard` (`dPC`, `dPC + 1`)!
  have hd0 : p_L[dPC]? = some (.const regTmp3 (min n_q (2 ^ w - 1))) := by
    have h := hP_disp 0 (by rw [queryDispatchCode_length]; cases mode <;> decide)
    rw [Nat.add_zero] at h
    cases mode <;> simpa [queryDispatchCode] using h
  have hd1 : p_L[dPC + 1]? = some (.branch (.lt regTmp3 (fR len)) abortPC) := by
    have h := hP_disp 1 (by rw [queryDispatchCode_length]; cases mode <;> decide)
    cases mode <;> simpa [queryDispatchCode] using h
  let c_lg := RAMCfg.mk (dPC + 1) (c_pre.data.set regTmp3 (min n_q (2 ^ w - 1)))
    (c_pre.time + 1) c_pre.queries c_pre.touched
  have hs_lg : ramExec (spec := spec) w p_L maxTime_L c_pre =
      ramExec (spec := spec) w p_L maxTime_L c_lg := by
    have h := exec_const (spec := spec) (w := w) (maxTime := maxTime_L) c_pre
      (by rw [hpc_pre]; exact hd0) (fits_min_two_pow_sub_one w n_q) (by omega)
    rw [hpc_pre] at h; exact h
  have hT3NeLen : regTmp3 ≠ (fR len : Fin (linkRegs r_R r_A)) := sysReg_ne_fR 18 (by decide) len
  have hT3NeZ : regTmp3 ≠ (regZero : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT1NeZ : regZero ≠ (regTmp1 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hT2NeZ : regZero ≠ (regTmp2 : Fin (linkRegs r_R r_A)) := sysReg_ne (by decide)
  have hLenPre : c_pre.data.regs (fR len) = c_R.data.regs len :=
    (hFr_pre (fR len) ((sysReg_ne_fR 16 (by decide) len).symm)
      ((sysReg_ne_fR 17 (by decide) len).symm)).trans (hRel.regs_eq len)
  by_cases hLenGt : min n_q (2 ^ w - 1) < c_R.data.regs len
  · -- Length guard triggers: jump to `abortPC`!
    let c_ab := RAMCfg.mk abortPC c_lg.data (c_lg.time + 1) c_lg.queries c_lg.touched
    have hs_ab : ramExec (spec := spec) w p_L maxTime_L c_lg =
        ramExec (spec := spec) w p_L maxTime_L c_ab :=
      exec_branch_lt_true c_lg hd1
        (by simp [c_lg, RAMData.set, Function.update_of_ne hT3NeLen.symm, hLenPre, hLenGt])
        (by dsimp [c_lg]; omega)
    exact .abortExit ptr len outR outLen q rem nextR c_ab hp_R hRangeIn hDec_R hSimR
      (fun ⟨hle, _⟩ => by omega)
      (hs_pre.trans (hs_lg.trans hs_ab)) rfl
      (by simp [c_ab, c_lg, RAMData.set, Function.update_of_ne hT3NeZ.symm,
            hFr_pre regZero hT1NeZ hT2NeZ, hRel.zero_ok])
      ⟨by dsimp [c_ab, c_lg]; omega, by dsimp [c_ab, c_lg]; omega⟩
      hq_pre (by rw [htc_pre]; exact Finset.subset_union_left)
      (fun addr _ => by simp [c_ab, c_lg, RAMData.set, hmem_pre])
      (fun rg hP => by
        simp [c_ab, c_lg, RAMData.set, Function.update_of_ne hP.2.2.1,
          hFr_pre rg hP.1 hP.2.1])
      (fun j _ => by
        simp [c_ab, c_lg, RAMData.set,
          Function.update_of_ne (capReg_ne_other_sys j 18 (by decide) (by decide)),
          hFr_pre (capReg j)
            (capReg_ne_other_sys j 16 (by decide) (by decide))
            (capReg_ne_other_sys j 17 (by decide) (by decide))])
  · -- Length guard passes: reach `c_b` at `dPC + 2`!
    let c_b := RAMCfg.mk (dPC + 2) c_lg.data (c_lg.time + 1) c_lg.queries c_lg.touched
    have hs_b : ramExec (spec := spec) w p_L maxTime_L c_lg =
        ramExec (spec := spec) w p_L maxTime_L c_b := by
      have h := exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime_L) c_lg hd1
        (by simp [c_lg, RAMData.set, Function.update_of_ne hT3NeLen.symm, hLenPre, hLenGt])
        (by dsimp [c_lg]; omega)
      simpa [c_lg, show dPC + 1 + 1 = dPC + 2 by omega] using h
    have hNextOff : basePC + relocOff mode p_R (c_R.pc + 1) = dPC + queryDispatchLen mode := by
      rw [relocOff_succ_of_lt mode p_R hpc_lt, hp_R_get]
      dsimp [dPC, curPC, relocInstrLen, relocQueryLen]; omega
    let a_L := if c_R.data.regs len = 0 then bankBase else c_R.data.regs ptr + bankBase
    let o_L := if c_R.data.regs outR < bankSize then c_R.data.regs outR + bankBase else bankBase
    have hFitsIn_L : Fits w (a_L + nw) ∧
        Finset.Ico a_L (a_L + nw) ⊆ Finset.Ico bankBase (bankBase + bankSize) := by
      by_cases hl0 : c_R.data.regs len = 0
      · have hnw0 : nw = 0 := by
          dsimp [nw]; rw [hl0]; simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
          exact Nat.div_eq_of_lt (by omega)
        simp only [a_L, hl0, ↓reduceIte, hnw0, Nat.add_zero, Finset.Ico_self]
        exact ⟨by unfold Fits; omega, Finset.empty_subset _⟩
      · have hposNw : 1 ≤ nw := by
          dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
          exact Nat.div_pos (by omega) (by omega)
        have hEndLt : c_R.data.regs ptr + nw - 1 < bankSize :=
          hRangeIn (c_R.data.regs ptr + nw - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        simp only [a_L, hl0, ↓reduceIte]
        refine ⟨by unfold Fits; omega, fun x hx => ?_⟩
        rw [Finset.mem_Ico] at hx ⊢; omega
    have hDec_L : BitCodec.decode (α := spec.Domain)
        (unpackWords w c_L.data.mem a_L (c_R.data.regs len)) = some (q, rem) := by
      rw [unpackWords_bank_eq hRel.mem_eq hRangeIn]
      exact hDec_R
    have hOutBounds_L : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
        let ws := packBits w bits
        Fits w (o_L + ws.length) ∧
        Finset.Ico o_L (o_L + ws.length) ⊆ Finset.Ico bankBase (bankBase + bankSize) := by
      intro ans
      have hROut := (hAnsR ans).2.2.2.2.2
      dsimp only at hROut ⊢
      set ws := packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q'))
      by_cases hw0 : ws.length = 0
      · simp only [hw0, Nat.add_zero, Finset.Ico_self]
        exact ⟨by dsimp [o_L]; unfold Fits; split_ifs <;> omega, Finset.empty_subset _⟩
      · have houtLt : c_R.data.regs outR < bankSize :=
          hROut (c_R.data.regs outR) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        have hEndLt : c_R.data.regs outR + ws.length - 1 < bankSize :=
          hROut (c_R.data.regs outR + ws.length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        simp only [o_L, houtLt, ↓reduceIte]
        refine ⟨by unfold Fits; omega, fun x hx => ?_⟩
        rw [Finset.mem_Ico] at hx ⊢; omega
    have hSlack21 : c_L.time + 21 + 2 * nw ≤ maxTime_L := by omega
    have ht_cb : c_b.time ≤ c_L.time + 8 := by dsimp [c_b, c_lg]; omega
    have hMemCb : c_b.data.mem = c_L.data.mem := hmem_pre
    have hRegCb : ∀ rg : Fin (linkRegs r_R r_A),
        rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c_b.data.regs rg = c_L.data.regs rg := by
      intro rg h1 h2 h3
      simp [c_b, c_lg, RAMData.set, Function.update_of_ne h3, hFr_pre rg h1 h2]
    have hT1Cb : c_b.data.regs regTmp1 = a_L := by
      simp [c_b, c_lg, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp3), hT1_pre, a_L]
    have hT2Cb : c_b.data.regs regTmp2 = o_L := by
      simp [c_b, c_lg, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regTmp3), hT2_pre, o_L]
    by_cases hModeU : mode = .uncapped
    · -- Uncapped mode: `.query` is directly at `dPC + 2`!
      subst hModeU
      have hqAt : p_L[c_b.pc]? = some (.query regTmp1 (fR len) regTmp2 (fR outLen)) := by
        simpa [c_b, queryDispatchCode] using hP_disp 2 (by rw [queryDispatchCode_length]; decide)
      have hLenCb : c_b.data.regs (fR len) = c_R.data.regs len :=
        (hRegCb (fR len) ((sysReg_ne_fR 16 (by decide) len).symm)
          ((sysReg_ne_fR 17 (by decide) len).symm) ((sysReg_ne_fR 18 (by decide) len).symm)).trans
          (hRel.regs_eq len)
      let nextL : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg (linkRegs r_R r_A) :=
        fun ans =>
          let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
          let ws := packBits w bits
          { pc := c_b.pc + 1
            data := ⟨Function.update c_b.data.regs (fR outLen) bits.length,
              writeWords c_b.data.mem (c_b.data.regs regTmp2) ws⟩
            time := c_b.time + 1 + wordsFor w (c_b.data.regs (fR len)) + ws.length
            queries := c_b.queries + 1
            touched := c_b.touched ∪
              Finset.Ico (c_b.data.regs regTmp1)
                (c_b.data.regs regTmp1 + wordsFor w (c_b.data.regs (fR len))) ∪
              Finset.Ico (c_b.data.regs regTmp2) (c_b.data.regs regTmp2 + ws.length) }
      have hSimCb := simulateQ_ramExec_query (ansBudget := ansBudget) w maxTime_L c_b hqAt
        (by rw [hLenCb]; clear * - ht_cb hSlack21; omega)
        (by rw [hT1Cb, hLenCb]; exact hFitsIn_L.1)
        (by rw [hMemCb, hT1Cb, hLenCb]; exact hDec_L)
        (fun ans => by
          obtain ⟨hF1, _, hTR, _⟩ := hAnsR ans
          obtain ⟨hF2, _⟩ := hOutBounds_L ans
          rw [hT2Cb, hLenCb]
          exact ⟨hF1, hF2, by clear * - ht_cb hTR hTime_L; omega⟩)
      refine .queryStep q nextR nextL hSimR
        (by rw [hs_pre, hs_lg, hs_b]; exact hSimCb)
        (fun h => absurd rfl h) fun ans => ?_
      obtain ⟨_, _, hTR, hH', hFits', hROut⟩ := hAnsR ans
      obtain ⟨_, hSubOut⟩ := hOutBounds_L ans
      obtain ⟨hMemBank, hMemOut⟩ := writeWords_bank_eq hRel.mem_eq hROut
      refine ⟨hH', hFits', ?_, ?_, ?_, ⟨by dsimp [nextR]; clear * -; omega, hTR⟩,
        ⟨rfl, by dsimp [nextL, c_b, c_lg]; rw [hq_pre]⟩, ?_, ?_, ?_,
        fun j hj => by simp [modeNumClasses] at hj⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [nextL, Function.update_of_ne (sysReg_ne_fR 0 (by decide) outLen),
            hRegCb regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)),
            hRel.zero_ok]
        · simp [nextL, Function.update_of_ne (sysReg_ne_fR 1 (by decide) outLen),
            hRegCb regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)),
            hRel.one_ok]
        · simp [nextL, Function.update_of_ne (sysReg_ne_fR 3 (by decide) outLen),
            hRegCb regBank (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)),
            hRel.bank_ok]
        · simp [nextL, Function.update_of_ne (sysReg_ne_fR 4 (by decide) outLen),
            hRegCb regBankSz (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)),
            hRel.banksz_ok]
        · intro j
          simp only [nextL, Function.update_of_ne (capReg_ne_fR j outLen)]
          rw [hRegCb (capReg j)
            (capReg_ne_other_sys j 16 (by decide) (by decide))
            (capReg_ne_other_sys j 17 (by decide) (by decide))
            (capReg_ne_other_sys j 18 (by decide) (by decide))]
          exact hRel.caps_fit j
        · intro i
          by_cases hi : i = outLen
          · subst hi; simp [nextL, nextR]
          · have hneF : fR (r_A := r_A) i ≠ fR outLen := fun h => hi (fR_injective h)
            simp only [nextL, nextR, Function.update_of_ne hneF, Function.update_of_ne hi]
            exact (hRegCb (fR i) ((sysReg_ne_fR 16 (by decide) i).symm)
              ((sysReg_ne_fR 17 (by decide) i).symm)
              ((sysReg_ne_fR 18 (by decide) i).symm)).trans (hRel.regs_eq i)
        · intro addr haddr
          dsimp [nextL, nextR]
          rw [hMemCb, hT2Cb]
          exact hMemBank addr haddr
      · dsimp [nextL, nextR, c_b]; rw [hNextOff]; rfl
      · dsimp [nextL, nextR]; rw [hLenCb]
        change c_b.time + 1 + nw + _ ≤ c_L.time + 2 * (c_R.time + 1 + nw + _ - c_R.time) + 16
        clear * - ht_cb; omega
      · intro x hx
        dsimp [nextL, c_b, c_lg] at hx
        rw [htc_pre, hT1Cb, hLenCb, hT2Cb] at hx
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (hx1 | hx2) | hx3
        · exact Or.inl hx1
        · exact Or.inr (hFitsIn_L.2 hx2)
        · exact Or.inr (hSubOut hx3)
      · intro addr hOut
        dsimp [nextL]
        rw [hMemCb, hT2Cb]
        exact hMemOut addr hOut
      · intro rg hP
        simp only [nextL, Function.update_of_ne (hP.2.2.2.2.2.2.1 outLen)]
        exact hRegCb rg hP.1 hP.2.1 hP.2.2.1
    · -- Capped mode (`mode ≠ .uncapped`): dispatch through `queryDispatch_tree_exec` to `clsL`!
      obtain ⟨clsL, hClsL, hPredL, hUniqL⟩ := hMode.complete_tag q hModeU
      have hMemT1Fit : c_b.data.mem (c_b.data.regs regTmp1) < 2 ^ w := by
        rw [hMemCb, hT1Cb]
        by_cases hl0 : c_R.data.regs len = 0
        · simp only [a_L, hl0, ↓reduceIte]
          rw [show bankBase = bankBase + 0 by omega, hRel.mem_eq 0 (by omega)]
          exact hFits_R.2 0
        · have hpLt := hPtrLt (by clear * - hl0; omega)
          simp only [a_L, hl0, ↓reduceIte]
          rw [show c_R.data.regs ptr + bankBase = bankBase + c_R.data.regs ptr by clear * -; omega,
              hRel.mem_eq _ hpLt]
          exact hFits_R.2 _
      have hTagL : leafBitTag mode clsL (c_b.data.mem (c_b.data.regs regTmp1)) := by
        rw [hMemCb, hT1Cb]
        exact hMode.decode_tag hClsL hDec_L hPredL
      obtain ⟨c_lf, hs_lf, hpc_lf, hP_lf, hmem_lf, hq_lf, htc_lf, ht_lf, hFr_lf⟩ :=
        queryDispatch_tree_exec (spec := spec) (w := w) (maxTime := maxTime_L)
          hw hModeU hClsL hP_disp c_b rfl (by clear * - ht_cb hSlack21; omega)
          ((hRegCb regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))
            (sysReg_ne (by decide))).trans hRel.zero_ok)
          ((hRegCb regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))
            (sysReg_ne (by decide))).trans hRel.one_ok)
          hMemT1Fit hTagL
      have ht_lf14 : c_lf.time ≤ c_L.time + 14 := by clear * - ht_lf ht_cb; omega
      have hRegLf : ∀ rg : Fin (linkRegs r_R r_A),
          rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → rg ≠ regCur →
          c_lf.data.regs rg = c_L.data.regs rg :=
        fun rg h1 h2 h3 h4 => (hFr_lf rg h4 h3).trans (hRegCb rg h1 h2 h3)
      have hT1Lf : c_lf.data.regs regTmp1 = a_L :=
        (hFr_lf regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hT1Cb
      have hT2Lf : c_lf.data.regs regTmp2 = o_L :=
        (hFr_lf regTmp2 (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hT2Cb
      have hCapLf : ∀ j : Fin 4, c_lf.data.regs (capReg j) = c_L.data.regs (capReg j) :=
        fun j => hRegLf (capReg j)
          (capReg_ne_other_sys j 16 (by decide) (by decide))
          (capReg_ne_other_sys j 17 (by decide) (by decide))
          (capReg_ne_other_sys j 18 (by decide) (by decide))
          (capReg_ne_other_sys j 19 (by decide) (by decide))
      have hZeroLf : c_lf.data.regs regZero = 0 :=
        (hRegLf regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))
          (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.zero_ok
      have hOneLf : c_lf.data.regs regOne = 1 :=
        (hRegLf regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))
          (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.one_ok
      have hT1InBank : c_b.data.regs regTmp1 ∈ Finset.Ico bankBase (bankBase + bankSize) := by
        rw [hT1Cb]; dsimp [a_L]
        split_ifs with hl0
        · exact Finset.mem_Ico.2 ⟨le_rfl, by clear * - hBankPos; omega⟩
        · have hpLt := hPtrLt (by clear * - hl0; omega)
          exact Finset.mem_Ico.2 ⟨by clear * -; omega, by clear * - hpLt; omega⟩
      have hTcLf : c_lf.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) := by
        intro x hx
        have hx' := htc_lf hx
        dsimp [c_b, c_lg] at hx'
        rw [htc_pre] at hx'
        rcases Finset.mem_insert.1 hx' with rfl | hxL
        · exact Finset.mem_union_right _ hT1InBank
        · exact Finset.mem_union_left _ hxL
      let lPC := dPC + leafOff mode clsL
      have hlf0 : p_L[lPC]? = some (.branch (.eq (capReg clsL) regZero) abortPC) := by
        have h := hP_lf 0 (by simp); rw [Nat.add_zero] at h; simpa [capLeafCode] using h
      have hlf1 : p_L[lPC + 1]? = some (.bin .sub (capReg clsL) (capReg clsL) regOne) := by
        simpa [capLeafCode] using hP_lf 1 (by simp)
      have hlf2 : p_L[lPC + 2]? = some (.query regTmp1 (fR len) regTmp2 (fR outLen)) := by
        simpa [capLeafCode] using hP_lf 2 (by simp)
      have hlf3 : p_L[lPC + 3]? = some (.jump (dPC + queryDispatchLen mode)) := by
        simpa [capLeafCode] using hP_lf 3 (by simp)
      by_cases hCap0 : c_L.data.regs (capReg clsL) = 0
      · -- Cap counter is `0`: jump to `abortPC`!
        let c_ab := RAMCfg.mk abortPC c_lf.data (c_lf.time + 1) c_lf.queries c_lf.touched
        have hs_ab : ramExec (spec := spec) w p_L maxTime_L c_lf =
            ramExec (spec := spec) w p_L maxTime_L c_ab :=
          exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime_L) c_lf
            (by rw [hpc_lf]; exact hlf0)
            (by rw [hCapLf clsL, hCap0, hZeroLf])
            (by clear * - ht_lf14 hSlack21; omega)
        exact .abortExit ptr len outR outLen q rem nextR c_ab hp_R hRangeIn hDec_R hSimR
          (fun ⟨_, hPosCap⟩ => by have hp := hPosCap clsL hClsL hPredL; clear * - hp hCap0; omega)
          (hs_pre.trans (hs_lg.trans (hs_b.trans (hs_lf.trans hs_ab)))) rfl
          hZeroLf
          ⟨by dsimp [c_ab]; clear * - ht_lf14; omega,
           by dsimp [c_ab]; clear * - ht_lf14 hSlack21; omega⟩
          (hq_lf.trans hq_pre) hTcLf
          (fun addr _ => by dsimp [c_ab]; rw [hmem_lf, hMemCb])
          (fun rg hP => by dsimp [c_ab]; exact hRegLf rg hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1)
          (fun j _ => by dsimp [c_ab]; exact hCapLf j)
      · -- `0 < capReg clsL`: decrement `capReg clsL`, execute `.query`, and `.jump` to `donePC`!
        let c_d1 := RAMCfg.mk (lPC + 1) c_lf.data (c_lf.time + 1) c_lf.queries c_lf.touched
        have hs_d1 : ramExec (spec := spec) w p_L maxTime_L c_lf =
            ramExec (spec := spec) w p_L maxTime_L c_d1 := by
          have h := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime_L) c_lf
            (by rw [hpc_lf]; exact hlf0)
            (by rw [hCapLf clsL, hZeroLf]; exact hCap0)
            (by clear * - ht_lf14 hSlack21; omega)
          rw [hpc_lf] at h; exact h
        have hFitSub : Fits w (c_L.data.regs (capReg clsL) - 1) := by
          unfold Fits; have hc := hRel.caps_fit clsL; clear * - hc; omega
        let c_q := RAMCfg.mk (lPC + 2)
          (c_d1.data.set (capReg clsL) (c_L.data.regs (capReg clsL) - 1))
          (c_d1.time + 1) c_d1.queries c_d1.touched
        have hs_q : ramExec (spec := spec) w p_L maxTime_L c_d1 =
            ramExec (spec := spec) w p_L maxTime_L c_q :=
          exec_bin c_d1 hlf1
            (by simp [c_d1, RAMBinOp.eval, hCapLf clsL, hOneLf])
            hFitSub (by dsimp [c_d1]; clear * - ht_lf14 hSlack21; omega)
        have ht_cq16 : c_q.time ≤ c_L.time + 16 := by dsimp [c_q, c_d1]; clear * - ht_lf14; omega
        have hT1Cq : c_q.data.regs regTmp1 = a_L := by
          simp [c_q, c_d1, RAMData.set,
            Function.update_of_ne ((capReg_ne_other_sys clsL 16 (by decide) (by decide)).symm),
            hT1Lf]
        have hT2Cq : c_q.data.regs regTmp2 = o_L := by
          simp [c_q, c_d1, RAMData.set,
            Function.update_of_ne ((capReg_ne_other_sys clsL 17 (by decide) (by decide)).symm),
            hT2Lf]
        have hLenCq : c_q.data.regs (fR len) = c_R.data.regs len := by
          simp only [c_q, c_d1, RAMData.set, Function.update_of_ne ((capReg_ne_fR clsL len).symm)]
          exact (hRegLf (fR len) ((sysReg_ne_fR 16 (by decide) len).symm)
            ((sysReg_ne_fR 17 (by decide) len).symm) ((sysReg_ne_fR 18 (by decide) len).symm)
            ((sysReg_ne_fR 19 (by decide) len).symm)).trans (hRel.regs_eq len)
        have hMemCq : c_q.data.mem = c_L.data.mem := hmem_lf.trans hMemCb
        let nextQ : { a : spec.Range q // ShortAnsAt spec ansBudget q a } →
            RAMCfg (linkRegs r_R r_A) := fun ans =>
          let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
          let ws := packBits w bits
          { pc := lPC + 3
            data := ⟨Function.update c_q.data.regs (fR outLen) bits.length,
              writeWords c_q.data.mem (c_q.data.regs regTmp2) ws⟩
            time := c_q.time + 1 + wordsFor w (c_q.data.regs (fR len)) + ws.length
            queries := c_q.queries + 1
            touched := c_q.touched ∪
              Finset.Ico (c_q.data.regs regTmp1)
                (c_q.data.regs regTmp1 + wordsFor w (c_q.data.regs (fR len))) ∪
              Finset.Ico (c_q.data.regs regTmp2) (c_q.data.regs regTmp2 + ws.length) }
        let nextL : { a : spec.Range q // ShortAnsAt spec ansBudget q a } →
            RAMCfg (linkRegs r_R r_A) := fun ans =>
          { nextQ ans with pc := dPC + queryDispatchLen mode, time := (nextQ ans).time + 1 }
        have hSimCq := simulateQ_ramExec_query (ansBudget := ansBudget) w maxTime_L c_q hlf2
          (by rw [hLenCq]; change c_q.time + (1 + nw) ≤ maxTime_L; clear * - ht_cq16 hSlack21; omega)
          (by rw [hT1Cq, hLenCq]; exact hFitsIn_L.1)
          (by rw [hMemCq, hT1Cq, hLenCq]; exact hDec_L)
          (fun ans => by
            obtain ⟨hF1, _, hTR, _⟩ := hAnsR ans
            obtain ⟨hF2, _⟩ := hOutBounds_L ans
            rw [hT2Cq, hLenCq]
            refine ⟨hF1, hF2, ?_⟩
            change c_q.time + 1 + nw + _ ≤ maxTime_L
            clear * - ht_cq16 hTR hTime_L; omega)
        have hSimL : simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_L maxTime_L c_L) =
            (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
              OracleComp (unifSpec + specAnsAt spec ansBudget)
                { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
              simulateQ (restrictAnsAt (spec := spec) ansBudget)
                (ramExec (spec := spec) w p_L maxTime_L (nextL ans)) := by
          rw [hs_pre, hs_lg, hs_b, hs_lf, hs_d1, hs_q, hSimCq]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => ?_
          have hTR := (hAnsR ans).2.2.1
          have hJmp : ramExec (spec := spec) w p_L maxTime_L (nextQ ans) =
              ramExec (spec := spec) w p_L maxTime_L (nextL ans) :=
            exec_jump (nextQ ans) hlf3 (by
              dsimp [nextQ]; rw [hLenCq]
              change c_q.time + 1 + nw + _ + 1 ≤ maxTime_L
              clear * - ht_cq16 hTR hTime_L; omega)
          exact congrArg (simulateQ (restrictAnsAt (spec := spec) ansBudget)) hJmp
        refine .queryStep q nextR nextL hSimR hSimL
          (fun _ => ⟨clsL, hClsL, hPredL, Nat.pos_of_ne_zero hCap0, hUniqL⟩) fun ans => ?_
        obtain ⟨_, _, hTR, hH', hFits', hROut⟩ := hAnsR ans
        obtain ⟨_, hSubOut⟩ := hOutBounds_L ans
        obtain ⟨hMemBank, hMemOut⟩ := writeWords_bank_eq hRel.mem_eq hROut
        refine ⟨hH', hFits', ?_, ?_, ?_, ⟨by dsimp [nextR]; clear * -; omega, hTR⟩,
          ⟨rfl, by dsimp [nextL, nextQ, c_q, c_d1]; rw [hq_lf, hq_pre]⟩, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nextL, nextQ, Function.update_of_ne (sysReg_ne_fR 0 (by decide) outLen),
              c_q, c_d1, RAMData.set,
              Function.update_of_ne ((capReg_ne_other_sys clsL 0 (by decide) (by decide)).symm)]
            exact hZeroLf
          · simp only [nextL, nextQ, Function.update_of_ne (sysReg_ne_fR 1 (by decide) outLen),
              c_q, c_d1, RAMData.set,
              Function.update_of_ne ((capReg_ne_other_sys clsL 1 (by decide) (by decide)).symm)]
            exact hOneLf
          · simp only [nextL, nextQ, Function.update_of_ne (sysReg_ne_fR 3 (by decide) outLen),
              c_q, c_d1, RAMData.set,
              Function.update_of_ne ((capReg_ne_other_sys clsL 3 (by decide) (by decide)).symm)]
            exact (hRegLf regBank (sysReg_ne (by decide)) (sysReg_ne (by decide))
              (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.bank_ok
          · simp only [nextL, nextQ, Function.update_of_ne (sysReg_ne_fR 4 (by decide) outLen),
              c_q, c_d1, RAMData.set,
              Function.update_of_ne ((capReg_ne_other_sys clsL 4 (by decide) (by decide)).symm)]
            exact (hRegLf regBankSz (sysReg_ne (by decide)) (sysReg_ne (by decide))
              (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.banksz_ok
          · intro j
            simp only [nextL, nextQ, Function.update_of_ne (capReg_ne_fR j outLen)]
            by_cases hj : j = clsL
            · subst hj; simp only [c_q, RAMData.set, Function.update_self]
              have hc := hRel.caps_fit j; clear * - hc; omega
            · have hneC : capReg (r_R := r_R) (r_A := r_A) j ≠ capReg clsL :=
                fun h => hj (capReg_injective h)
              simp only [c_q, c_d1, RAMData.set, Function.update_of_ne hneC]
              rw [hCapLf j]; exact hRel.caps_fit j
          · intro i
            by_cases hi : i = outLen
            · subst hi; simp [nextL, nextQ, nextR]
            · have hneF : fR (r_A := r_A) i ≠ fR outLen := fun h => hi (fR_injective h)
              simp only [nextL, nextQ, nextR, Function.update_of_ne hneF,
                Function.update_of_ne hi, c_q, c_d1, RAMData.set,
                Function.update_of_ne ((capReg_ne_fR clsL i).symm)]
              exact (hRegLf (fR i) ((sysReg_ne_fR 16 (by decide) i).symm)
                ((sysReg_ne_fR 17 (by decide) i).symm) ((sysReg_ne_fR 18 (by decide) i).symm)
                ((sysReg_ne_fR 19 (by decide) i).symm)).trans (hRel.regs_eq i)
          · intro addr haddr
            dsimp [nextL, nextQ]; rw [hMemCq, hT2Cq]
            exact hMemBank addr haddr
        · dsimp [nextL, nextR]; exact hNextOff.symm
        · dsimp [nextL, nextQ]; rw [hLenCq]
          change c_q.time + 1 + nw + _ + 1 ≤ c_L.time + 2 * (c_R.time + 1 + nw + _ - c_R.time) + 16
          clear * - ht_cq16; omega
        · intro x hx
          dsimp [nextL, nextQ, c_q, c_d1] at hx
          rw [hT1Cq, hLenCq, hT2Cq] at hx
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with (hx1 | hx2) | hx3
          · exact Finset.mem_union.1 (hTcLf hx1)
          · exact Or.inr (hFitsIn_L.2 hx2)
          · exact Or.inr (hSubOut hx3)
        · intro addr hOut
          dsimp [nextL, nextQ]; rw [hMemCq, hT2Cq]
          exact hMemOut addr hOut
        · intro rg hP
          simp only [nextL, nextQ, Function.update_of_ne (hP.2.2.2.2.2.2.1 outLen),
            c_q, c_d1, RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.2 clsL hClsL)]
          exact hRegLf rg hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1
        · intro j hj
          simp only [nextL, nextQ, Function.update_of_ne (capReg_ne_fR j outLen)]
          by_cases heq : j = clsL
          · subst heq
            simp [c_q, RAMData.set, hPredL]
          · have hPredFalse : clsPred j q = false := by
              rw [hUniqL j hj]; exact decide_eq_false heq
            have hneC : capReg (r_R := r_R) (r_A := r_A) j ≠ capReg clsL :=
              fun h => heq (capReg_injective h)
            simp [c_q, c_d1, RAMData.set, Function.update_of_ne hneC,
              hCapLf j, hPredFalse]

/-- Core one-instruction lockstep classification for `relocProg` simulating `p_R`. -/
private theorem relocProg_step_core {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)}
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hHalts : ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
      (fun s => ∀ a ∈ s, a < bankSize) post_R (fuel + 1) c_R)
    (hFits_R : RAMDataFits w c_R.data)
    (hRel : PhaseRel w bankBase bankSize c_R c_L)
    (hpc_L : c_L.pc = basePC + relocOff mode p_R c_R.pc)
    (hTime_L : c_L.time + 2 * (maxTime_R - c_R.time) + 3 ≤ maxTime_L)
    (hTimeQ : ∀ ptr len outR outLen, p_R[c_R.pc]? = some (.query ptr len outR outLen) →
      c_L.time + 2 * (maxTime_R - c_R.time) + 19 ≤ maxTime_L) :
    RelocStepOutcome spec w n_q mode clsPred p_R basePC exitPC abortPC p_L
      maxTime_R Q_R S_R maxTime_L bankBase bankSize ansBudget post_R fuel c_R c_L := by
  have hpc_lt := pc_lt_of_ramRunHaltsAt hHalts
  have hp_R : p_R[c_R.pc]? = some p_R[c_R.pc] := List.getElem?_eq_getElem hpc_lt
  have hSegL := relocProg_progAt w n_q mode p_R basePC exitPC abortPC hProg hpc_lt
  have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := hHalts.2.2.2.2.2 .fault
  have mkSetReg : ∀ (d : Fin r_R) (v : ℕ),
      relocInstrLen mode p_R[c_R.pc] = 1 →
      c_R.time + 1 ≤ maxTime_R →
      let c_R' := RAMCfg.mk (c_R.pc + 1) (c_R.data.set d v) (c_R.time + 1) c_R.queries c_R.touched
      let c_L' := RAMCfg.mk (c_L.pc + 1) (c_L.data.set (fR d) v) (c_L.time + 1) c_L.queries c_L.touched
      RAMStep.next c_R' ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) →
      ramExec (spec := spec) w p_R maxTime_R c_R = ramExec (spec := spec) w p_R maxTime_R c_R' →
      ramExec (spec := spec) w p_L maxTime_L c_L = ramExec (spec := spec) w p_L maxTime_L c_L' →
      RelocStepOutcome spec w n_q mode clsPred p_R basePC exitPC abortPC p_L
        maxTime_R Q_R S_R maxTime_L bankBase bankSize ansBudget post_R fuel c_R c_L :=
    fun d v hLen1 htR hMemR hsR hsL =>
      .detNext _ _ (hHalts.2.2.2.2.2 (.next _) hMemR)
        ((ramDataFits_ramStepWithin hFits_R (supportAnsAt_subset_support ansBudget _ hMemR)).1 _ rfl)
        hsR hsL (hRel.set_fR _ _ d v rfl rfl)
        (by dsimp; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hLen1]; omega)
        (by dsimp; omega) ⟨by dsimp; omega, htR⟩ ⟨rfl, rfl⟩ Finset.subset_union_left (fun _ _ => rfl)
        (fun rg hP => by simp [RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.1 d)])
        (fun j _ => by simp [RAMData.set, Function.update_of_ne (capReg_ne_fR j d)])
  have mkJump : ∀ (t : ℕ), c_R.time + 1 ≤ maxTime_R →
      let c_R' := RAMCfg.mk t c_R.data (c_R.time + 1) c_R.queries c_R.touched
      let c_L' := RAMCfg.mk (relocTarget mode p_R basePC abortPC t) c_L.data (c_L.time + 1) c_L.queries c_L.touched
      RAMStep.next c_R' ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) →
      ramExec (spec := spec) w p_R maxTime_R c_R = ramExec (spec := spec) w p_R maxTime_R c_R' →
      ramExec (spec := spec) w p_L maxTime_L c_L = ramExec (spec := spec) w p_L maxTime_L c_L' →
      RelocStepOutcome spec w n_q mode clsPred p_R basePC exitPC abortPC p_L
        maxTime_R Q_R S_R maxTime_L bankBase bankSize ansBudget post_R fuel c_R c_L :=
    fun t htR hMemR hsR hsL =>
      let hHalts' := hHalts.2.2.2.2.2 (.next _) hMemR
      .detNext _ _ hHalts' hFits_R hsR hsL (hRel.of_data _ _ rfl rfl)
        (by dsimp [relocTarget]; simp [pc_lt_of_ramRunHaltsAt hHalts'])
        (by dsimp; omega) ⟨by dsimp; omega, htR⟩ ⟨rfl, rfl⟩ Finset.subset_union_left (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have mkFall : relocInstrLen mode p_R[c_R.pc] = 1 → c_R.time + 1 ≤ maxTime_R →
      let c_R' := RAMCfg.mk (c_R.pc + 1) c_R.data (c_R.time + 1) c_R.queries c_R.touched
      let c_L' := RAMCfg.mk (c_L.pc + 1) c_L.data (c_L.time + 1) c_L.queries c_L.touched
      RAMStep.next c_R' ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) →
      ramExec (spec := spec) w p_R maxTime_R c_R = ramExec (spec := spec) w p_R maxTime_R c_R' →
      ramExec (spec := spec) w p_L maxTime_L c_L = ramExec (spec := spec) w p_L maxTime_L c_L' →
      RelocStepOutcome spec w n_q mode clsPred p_R basePC exitPC abortPC p_L
        maxTime_R Q_R S_R maxTime_L bankBase bankSize ansBudget post_R fuel c_R c_L :=
    fun hLen1 htR hMemR hsR hsL =>
      .detNext _ _ (hHalts.2.2.2.2.2 (.next _) hMemR) hFits_R hsR hsL (hRel.of_data _ _ rfl rfl)
        (by dsimp; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hLen1]; omega)
        (by dsimp; omega) ⟨by dsimp; omega, htR⟩ ⟨rfl, rfl⟩ Finset.subset_union_left (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  cases hI : p_R[c_R.pc] with
  | query ptr len outR outLen =>
      have hp_R' : p_R[c_R.pc]? = some (.query ptr len outR outLen) := hI ▸ hp_R
      exact relocProg_step_query hw hBankPos hBankFit hMode hProg hHalts hFits_R hRel hpc_L (hTimeQ ptr len outR outLen hp_R') hp_R'
  | «macro» m p1 p2 p3 p4 =>
      exfalso; rw [hI] at hp_R; apply hNoFault; unfold ramStepWithin ramStep; simp only [hp_R, RAMMacros.none]; split_ifs <;> simp [supportAnsAt]
  | const d v =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt])
      have hFv : Fits w v := by by_contra hnf; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hnf, supportAnsAt])
      have hpL0 : p_L[c_L.pc]? = some (.const (fR d) v) := by have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [relocInstr] using h0
      exact mkSetReg d v (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hFv, supportAnsAt]) (exec_const c_R hp_R hFv htR) (exec_const c_L hpL0 hFv (by omega))
  | copy d s =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt])
      have hpL0 : p_L[c_L.pc]? = some (.copy (fR d) (fR s)) := by have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [relocInstr] using h0
      exact mkSetReg d (c_R.data.regs s) (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, supportAnsAt]) (exec_copy c_R hp_R rfl htR) (exec_copy c_L hpL0 (hRel.regs_eq s) (by omega))
  | bin op d i1 i2 =>
      rw [hI] at hp_R hSegL
      let v := op.eval (c_R.data.regs i1) (c_R.data.regs i2)
      have htR : c_R.time + 1 ≤ maxTime_R := by by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt])
      have hFv : Fits w v := by by_contra hnf; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hnf, supportAnsAt, v])
      have hpL0 : p_L[c_L.pc]? = some (.bin op (fR d) (fR i1) (fR i2)) := by have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [relocInstr] using h0
      exact mkSetReg d v (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hFv, supportAnsAt, v]) (exec_bin c_R hp_R rfl hFv htR) (exec_bin c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2]) hFv (by omega))
  | load d a =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt])
      let addr := c_R.data.regs a; let val := c_R.data.mem addr
      let c_R' := RAMCfg.mk (c_R.pc + 1) (c_R.data.set d val) (c_R.time + 1) c_R.queries (insert addr c_R.touched)
      have hMemR : RAMStep.next c_R' ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := by
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, supportAnsAt, c_R', addr, val]
      have hHalts' := hHalts.2.2.2.2.2 (.next c_R') hMemR
      have haLt : addr < bankSize := by cases fuel with | zero => exact False.elim hHalts' | succ _ => exact hHalts'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hpL0 : p_L[c_L.pc]? = some (.bin .add regTmp1 (fR a) regBank) := by have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [relocInstr] using h0
      have hpL1 : p_L[c_L.pc + 1]? = some (.load (fR d) regTmp1) := by rw [hpc_L]; simpa [relocInstr] using hSegL 1 (by simp [relocInstrLen])
      let c_L1 := RAMCfg.mk (c_L.pc + 1) (c_L.data.set regTmp1 (addr + bankBase)) (c_L.time + 1) c_L.queries c_L.touched
      let c_L' := RAMCfg.mk (c_L.pc + 2) (c_L1.data.set (fR d) val) (c_L1.time + 1) c_L1.queries (insert (addr + bankBase) c_L1.touched)
      have hsL0 := exec_bin (spec := spec) (w := w) (maxTime := maxTime_L) (v := addr + bankBase) c_L hpL0 (by simp [RAMBinOp.eval, hRel.regs_eq a, hRel.bank_ok]; rfl) (by unfold Fits; omega) (by omega)
      have hsL1 := exec_load (spec := spec) (w := w) (maxTime := maxTime_L) (addr := addr + bankBase) (v := val) c_L1 hpL1 (by simp [c_L1, RAMData.set])
        (by dsimp [c_L1, val]; rw [show addr + bankBase = bankBase + addr by omega]; exact hRel.mem_eq addr haLt) (by dsimp [c_L1]; omega)
      have hRel1 : PhaseRel w bankBase bankSize c_R c_L1 :=
        ⟨by simp [c_L1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hRel.zero_ok],
         by simp [c_L1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hRel.one_ok],
         by simp [c_L1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regBank ≠ regTmp1), hRel.bank_ok],
         by simp [c_L1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regBankSz ≠ regTmp1), hRel.banksz_ok],
         fun j => by simp [c_L1, RAMData.set, Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide)), hRel.caps_fit j],
         fun i => by simp [c_L1, RAMData.set, Function.update_of_ne ((sysReg_ne_fR 16 (by decide) i).symm), hRel.regs_eq i],
         hRel.mem_eq⟩
      exact .detNext c_R' c_L' hHalts' ((ramDataFits_ramStepWithin hFits_R (supportAnsAt_subset_support ansBudget _ hMemR)).1 c_R' rfl)
        (exec_load c_R hp_R rfl rfl htR) (hsL0.trans hsL1) (hRel1.set_fR c_R' c_L' d val rfl rfl)
        (by dsimp [c_L', c_R']; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        (by dsimp [c_L', c_L1, c_R']; omega) ⟨by dsimp [c_R']; omega, htR⟩ ⟨rfl, rfl⟩
        (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | hx' <;> [exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩); exact Finset.mem_union_left _ hx'])
        (fun _ _ => rfl)
        (fun rg hP => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.1 d), Function.update_of_ne hP.1])
        (fun j _ => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (capReg_ne_fR j d), Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide))])
  | store a s =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt])
      let addr := c_R.data.regs a; let val := c_R.data.regs s
      let c_R' := RAMCfg.mk (c_R.pc + 1) ⟨c_R.data.regs, Function.update c_R.data.mem addr val⟩ (c_R.time + 1) c_R.queries (insert addr c_R.touched)
      have hMemR : RAMStep.next c_R' ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := by
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, supportAnsAt, c_R', addr, val]
      have hHalts' := hHalts.2.2.2.2.2 (.next c_R') hMemR
      have haLt : addr < bankSize := by cases fuel with | zero => exact False.elim hHalts' | succ _ => exact hHalts'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hpL0 : p_L[c_L.pc]? = some (.bin .add regTmp1 (fR a) regBank) := by have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [relocInstr] using h0
      have hpL1 : p_L[c_L.pc + 1]? = some (.store regTmp1 (fR s)) := by rw [hpc_L]; simpa [relocInstr] using hSegL 1 (by simp [relocInstrLen])
      let c_L1 := RAMCfg.mk (c_L.pc + 1) (c_L.data.set regTmp1 (addr + bankBase)) (c_L.time + 1) c_L.queries c_L.touched
      let c_L' := RAMCfg.mk (c_L.pc + 2) ⟨c_L1.data.regs, Function.update c_L1.data.mem (addr + bankBase) val⟩ (c_L1.time + 1) c_L1.queries (insert (addr + bankBase) c_L1.touched)
      have hsL0 := exec_bin (spec := spec) (w := w) (maxTime := maxTime_L) (v := addr + bankBase) c_L hpL0 (by simp [RAMBinOp.eval, hRel.regs_eq a, hRel.bank_ok]; rfl) (by unfold Fits; omega) (by omega)
      have hsL1 := exec_store (spec := spec) (w := w) (maxTime := maxTime_L) (addr := addr + bankBase) (v := val) c_L1 hpL1 (by simp [c_L1, RAMData.set])
        (by simp [c_L1, RAMData.set, Function.update_of_ne ((sysReg_ne_fR 16 (by decide) s).symm), hRel.regs_eq s]; rfl) (by dsimp [c_L1]; omega)
      exact .detNext c_R' c_L' hHalts' ((ramDataFits_ramStepWithin hFits_R (supportAnsAt_subset_support ansBudget _ hMemR)).1 c_R' rfl)
        (exec_store c_R hp_R rfl rfl htR) (hsL0.trans hsL1)
        ⟨by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hRel.zero_ok],
         by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hRel.one_ok],
         by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regBank ≠ regTmp1), hRel.bank_ok],
         by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regBankSz ≠ regTmp1), hRel.banksz_ok],
         fun j => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide)), hRel.caps_fit j],
         fun i => by simp [c_L', c_L1, c_R', RAMData.set, Function.update_of_ne ((sysReg_ne_fR 16 (by decide) i).symm), hRel.regs_eq i],
         fun u hu => by
           dsimp [c_L', c_L1, c_R']
           by_cases hEq : u = addr
           · subst hEq; rw [show bankBase + addr = addr + bankBase by omega]; simp
           · rw [Function.update_of_ne (by omega), Function.update_of_ne hEq]; exact hRel.mem_eq u hu⟩
        (by dsimp [c_L', c_R']; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        (by dsimp [c_L', c_L1, c_R']; omega) ⟨by dsimp [c_R']; omega, htR⟩ ⟨rfl, rfl⟩
        (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | hx' <;> [exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩); exact Finset.mem_union_left _ hx'])
        (fun u hOut => by dsimp [c_L', c_L1, RAMData.set]; rw [Function.update_of_ne (by dsimp [addr] at haLt ⊢; rcases hOut with hOut | hOut <;> omega)])
        (fun rg hP => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne hP.1])
        (fun j _ => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide))])
  | jump t =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt])
      have hpL0 : p_L[c_L.pc]? = some (.jump (relocTarget mode p_R basePC abortPC t)) := by have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [relocInstr] using h0
      exact mkJump t htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, supportAnsAt]) (exec_jump c_R hp_R htR) (exec_jump c_L hpL0 (by omega))
  | branch cnd t =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt])
      cases cnd with
      | eq i1 i2 =>
          have hpL0 : p_L[c_L.pc]? = some (.branch (.eq (fR i1) (fR i2)) (relocTarget mode p_R basePC abortPC t)) := by
            have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [relocInstr] using h0
          by_cases hEq : c_R.data.regs i1 = c_R.data.regs i2
          · exact mkJump t htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hEq, supportAnsAt])
              (exec_branch_eq_true c_R hp_R hEq htR) (exec_branch_eq_true c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2, hEq]) (by omega))
          · exact mkFall (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hEq, supportAnsAt])
              (exec_branch_eq_false c_R hp_R hEq htR) (exec_branch_eq_false c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2]; exact hEq) (by omega))
      | lt i1 i2 =>
          have hpL0 : p_L[c_L.pc]? = some (.branch (.lt (fR i1) (fR i2)) (relocTarget mode p_R basePC abortPC t)) := by
            have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [relocInstr] using h0
          by_cases hLt : c_R.data.regs i1 < c_R.data.regs i2
          · exact mkJump t htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hLt, supportAnsAt])
              (exec_branch_lt_true c_R hp_R hLt htR) (exec_branch_lt_true c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2]; exact hLt) (by omega))
          · exact mkFall (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hLt, supportAnsAt])
              (exec_branch_lt_false c_R hp_R hLt htR) (exec_branch_lt_false c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2]; exact hLt) (by omega))
  | rand d s =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt])
      have hpL0 : p_L[c_L.pc]? = some (.rand (fR d) (fR s)) := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpc_L]
        simpa [relocInstr] using h0
      let nextR : unifSpec.Range (c_R.data.regs s) → RAMCfg r_R := fun v =>
        RAMCfg.mk (c_R.pc + 1) (c_R.data.set d v.val) (c_R.time + 1) c_R.queries c_R.touched
      let nextL : unifSpec.Range (c_R.data.regs s) → RAMCfg (linkRegs r_R r_A) := fun v =>
        RAMCfg.mk (c_L.pc + 1) (c_L.data.set (fR d) v.val) (c_L.time + 1) c_L.queries c_L.touched
      have hSimR := simulateQ_ramExec_rand (ansBudget := ansBudget) w maxTime_R c_R hp_R rfl htR
        (hFits_R.1 s)
      have hSimL := simulateQ_ramExec_rand (ansBudget := ansBudget) w maxTime_L c_L hpL0
        (hRel.regs_eq s) (by omega) (hFits_R.1 s)
      refine .randNext s nextR nextL hSimR hSimL fun v => ?_
      have hFv : Fits w v.val := by unfold Fits; have := v.isLt; have := hFits_R.1 s; omega
      have hMemV : RAMStep.next (nextR v) ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := by
        unfold ramStepWithin ramStep
        simp only [hp_R, ramInstrPreCost, htR, ↓reduceIte, bind_assoc]
        exact mem_supportAnsAt_query_inl_bind _ v _ (by simp [hFv, htR, supportAnsAt, nextR])
      exact ⟨hHalts.2.2.2.2.2 (.next (nextR v)) hMemV,
        (ramDataFits_ramStepWithin hFits_R (supportAnsAt_subset_support ansBudget _ hMemV)).1
          (nextR v) rfl,
        hRel.set_fR (nextR v) (nextL v) d v.val rfl rfl,
        by dsimp [nextL, nextR]; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl,
        by dsimp [nextL, nextR]; omega, ⟨by dsimp [nextR]; omega, htR⟩, ⟨rfl, rfl⟩,
        Finset.subset_union_left, fun _ _ => rfl,
        fun rg hP => by simp [nextL, RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.1 d)],
        fun j _ => by simp [nextL, RAMData.set, Function.update_of_ne (capReg_ne_fR j d)]⟩
  | halt ptr len =>
      rw [hI] at hp_R hSegL
      let nw := wordsFor w (c_R.data.regs len)
      have htR : c_R.time + (1 + nw) ≤ maxTime_R := by
        by_contra hnt
        exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt, nw])
      have hFitsH : Fits w (c_R.data.regs ptr + nw) := by
        by_contra hnf
        exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hnf, supportAnsAt, nw])
      let out_R := unpackWords w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)
      let c_R_end : RAMCfg r_R :=
        { c_R with
          time := c_R.time + 1 + nw
          touched := c_R.touched ∪ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw) }
      have hMemH : RAMStep.halt out_R c_R_end ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := by
        have htR' : c_R.time + 1 + nw ≤ maxTime_R := by omega
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, htR', hFitsH,
          supportAnsAt, out_R, c_R_end, nw]
      have hEndR := hHalts.2.2.2.2.2 (.halt out_R c_R_end) hMemH
      have hRangeH : ∀ x ∈ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw),
          x < bankSize :=
        fun x hx => hEndR.2.2.2.1 x (Finset.mem_union_right _ hx)
      have hPtrLt : 0 < c_R.data.regs len → c_R.data.regs ptr < bankSize := by
        intro hpos
        have hposNw : 1 ≤ nw := by
          dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
          exact Nat.div_pos (by omega) (by omega)
        exact hRangeH (c_R.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      obtain ⟨c_exit, hsEx, hpcEx, hmemEx, hqEx, htcEx, htEx, hOPEx, hOLEx, hFrEx⟩ :=
        relocHaltCode_exec (spec := spec) (w := w) (maxTime := maxTime_L)
          (bankBase := bankBase) (bankSize := bankSize)
          hSegL c_L hpc_L (by omega) hRel.zero_ok hRel.bank_ok (by omega)
          (by rw [hRel.regs_eq len, hRel.regs_eq ptr]; exact hPtrLt)
      rw [hRel.regs_eq len, hRel.regs_eq ptr] at hOPEx
      rw [hRel.regs_eq len] at hOLEx
      have hOutBounds : bankBase ≤ c_exit.data.regs regOutPtr ∧
          c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤
            bankBase + bankSize := by
        rw [hOPEx, hOLEx]
        by_cases hl0 : c_R.data.regs len = 0
        · have hnw0 : wordsFor w 0 = 0 := by
            simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_eq_of_lt (by omega)
          simp [hl0, hnw0]
        · have hposNw : 1 ≤ nw := by
            dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
            exact Nat.div_pos (by omega) (by omega)
          have hEndLt := hRangeH (c_R.data.regs ptr + nw - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          simp only [hl0, ↓reduceIte]; dsimp [nw] at hEndLt; omega
      refine .haltExit out_R c_R_end c_exit
        (ramExec_det_halt hp_R htR
          (by unfold ramStep; simp [hp_R, hFitsH, out_R, c_R_end, nw])
          (by dsimp [c_R_end]; omega))
        hsEx hEndR hFits_R
        ⟨(hFrEx regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.zero_ok,
         (hFrEx regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.one_ok,
         (hFrEx regBank (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.bank_ok,
         (hFrEx regBankSz (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.banksz_ok,
         fun j => by
           rw [hFrEx (capReg j) (capReg_ne_other_sys j 14 (by decide) (by decide))
             (capReg_ne_other_sys j 15 (by decide) (by decide))]
           exact hRel.caps_fit j,
         fun i => (hFrEx (fR i) ((sysReg_ne_fR 14 (by decide) i).symm)
           ((sysReg_ne_fR 15 (by decide) i).symm)).trans (hRel.regs_eq i),
         by rw [hmemEx]; exact hRel.mem_eq⟩
        hpcEx
        (by rw [hmemEx, hOPEx, hOLEx]; exact unpackWords_bank_eq hRel.mem_eq hRangeH)
        hOutBounds
        ⟨by rw [hOLEx]; dsimp [c_R_end, nw]; omega, by dsimp [c_R_end]; omega⟩
        ⟨rfl, hqEx⟩
        (by rw [htcEx]; exact Finset.subset_union_left)
        (fun _ _ => by rw [hmemEx])
        (fun rg hP => hFrEx rg hP.2.2.2.2.1 hP.2.2.2.2.2.1)
        (fun j _ => hFrEx (capReg j) (capReg_ne_other_sys j 14 (by decide) (by decide))
          (capReg_ne_other_sys j 15 (by decide) (by decide)))

/-- Complete one-instruction lockstep classification for `relocProg` simulating `p_R`. -/
theorem relocProg_step_classify {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)}
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hHalts : ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
      (fun s => ∀ a ∈ s, a < bankSize) post_R (fuel + 1) c_R)
    (hFits_R : RAMDataFits w c_R.data)
    (hRel : PhaseRel w bankBase bankSize c_R c_L)
    (hpc_L : c_L.pc = basePC + relocOff mode p_R c_R.pc)
    (hTime_L : c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L) :
    RelocStepOutcome spec w n_q mode clsPred p_R basePC exitPC abortPC p_L
      maxTime_R Q_R S_R maxTime_L bankBase bankSize ansBudget post_R fuel c_R c_L :=
  relocProg_step_core hw hBankPos hBankFit hMode hProg hHalts hFits_R hRel hpc_L (by omega)
    fun _ _ _ _ hp_R' => by
      have hPre := hHalts.2.2.2.2.1
      unfold ramQueryPreOK at hPre
      rw [hp_R'] at hPre
      have := hPre.1
      omega

/-- Sum of active in-RAM cap registers (`regCap0..regCap3`) for `mode : CapMode`. -/
@[expose] def activeCapSum {r_R r_A : ℕ} (mode : CapMode)
    (c : RAMCfg (linkRegs r_R r_A)) : ℕ :=
  match mode with
  | .uncapped => 0
  | .one => c.data.regs regCap0
  | .twoSum => c.data.regs regCap0 + c.data.regs regCap1
  | .threeRightSum => c.data.regs regCap0 + c.data.regs regCap1 + c.data.regs regCap2
  | .fourSum2 =>
      c.data.regs regCap0 + c.data.regs regCap1 + c.data.regs regCap2 + c.data.regs regCap3

/-- Sum of static cap budgets `caps : Fin 4 → ℕ` over the active classes of `mode`. -/
@[expose] def modeCapTotal (mode : CapMode) (caps : Fin 4 → ℕ) : ℕ :=
  match mode with
  | .uncapped => 0
  | .one => caps 0
  | .twoSum => caps 0 + caps 1
  | .threeRightSum => caps 0 + caps 1 + caps 2
  | .fourSum2 => caps 0 + caps 1 + caps 2 + caps 3

theorem activeCapSum_congr {r_R r_A : ℕ} {mode : CapMode}
    {c₁ c₂ : RAMCfg (linkRegs r_R r_A)}
    (h : ∀ j : Fin 4, j.val < modeNumClasses mode →
      c₁.data.regs (capReg j) = c₂.data.regs (capReg j)) :
    activeCapSum mode c₁ = activeCapSum mode c₂ := by
  have h0 : 0 < modeNumClasses mode → c₁.data.regs regCap0 = c₂.data.regs regCap0 :=
    fun hj => by simpa [capReg] using h ⟨0, by decide⟩ hj
  have h1 : 1 < modeNumClasses mode → c₁.data.regs regCap1 = c₂.data.regs regCap1 :=
    fun hj => by simpa [capReg] using h ⟨1, by decide⟩ hj
  have h2 : 2 < modeNumClasses mode → c₁.data.regs regCap2 = c₂.data.regs regCap2 :=
    fun hj => by simpa [capReg] using h ⟨2, by decide⟩ hj
  have h3 : 3 < modeNumClasses mode → c₁.data.regs regCap3 = c₂.data.regs regCap3 :=
    fun hj => by simpa [capReg] using h ⟨3, by decide⟩ hj
  cases mode <;> simp [activeCapSum, modeNumClasses] at h0 h1 h2 h3 ⊢ <;> omega

theorem activeCapSum_dec {r_R r_A : ℕ} {mode : CapMode}
    {c c' : RAMCfg (linkRegs r_R r_A)} {clsL : Fin 4}
    (hCls : clsL.val < modeNumClasses mode)
    (hPos : 0 < c.data.regs (capReg clsL))
    (hUpd : ∀ j : Fin 4, j.val < modeNumClasses mode →
      c'.data.regs (capReg j) =
        if j = clsL then c.data.regs (capReg j) - 1 else c.data.regs (capReg j)) :
    activeCapSum mode c' + 1 = activeCapSum mode c := by
  have h0 := hUpd ⟨0, by decide⟩; have h1 := hUpd ⟨1, by decide⟩
  have h2 := hUpd ⟨2, by decide⟩; have h3 := hUpd ⟨3, by decide⟩
  rcases clsL with ⟨_ | _ | _ | _ | _, hjL⟩ <;> cases mode <;>
    simp [activeCapSum, modeNumClasses, capReg, Fin.ext_iff] at hCls hPos h0 h1 h2 h3 ⊢ <;> omega

private theorem touched_union_trans {α : Type} [DecidableEq α] {s₁ s₂ s₃ b : Finset α}
    (h₁ : s₂ ⊆ s₁ ∪ b) (h₂ : s₃ ⊆ s₂ ∪ b) : s₃ ⊆ s₁ ∪ b := fun _ hx =>
  (Finset.mem_union.1 (h₂ hx)).elim (fun hx₂ => h₁ hx₂) (Finset.mem_union_right _)

/-- Unified `Q_R`-bounded halting simulation combining tight `.halt` step savings, full abort-state
preservation, and hardware `activeCapSum` conservation when `mode ≠ .uncapped`. -/
private abbrev RelocUnifiedRes {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w : ℕ) (mode : CapMode) (exitPC abortPC : ℕ)
    (p_L : RAMProgram (linkRegs r_R r_A))
    (maxTime_R Q_R maxTime_L bankBase bankSize : ℕ)
    (ansBudget : spec.Domain → ℕ) (post_R : List Bool → RAMSnapshot r_R → Prop)
    (c_R : RAMCfg r_R) (c_L : RAMCfg (linkRegs r_R r_A))
    (o : Option (List Bool × RAMCfg (linkRegs r_R r_A))) : Prop :=
  (∃ out_R c_R_end c_exit,
    o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p_L maxTime_L c_exit) ∧
    c_exit.pc = exitPC ∧
    c_R.time ≤ c_R_end.time ∧ c_R.queries ≤ c_R_end.queries ∧
    c_R_end.time ≤ maxTime_R ∧ c_R_end.queries ≤ Q_R ∧
    post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ ∧
    RAMDataFits w c_R_end.data ∧ PhaseRel w bankBase bankSize c_R_end c_exit ∧
    unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R ∧
    bankBase ≤ c_exit.data.regs regOutPtr ∧
    c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤ bankBase + bankSize ∧
    c_exit.time + 2 * wordsFor w (c_exit.data.regs regOutLen) ≤
      c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3 ∧
    c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) ∧
    (mode ≠ .uncapped → c_exit.queries + activeCapSum mode c_exit = c_L.queries + activeCapSum mode c_L) ∧
    c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
    (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_exit.data.mem addr = c_L.data.mem addr) ∧
    (∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg)) ∨
  (∃ c_ab,
    o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p_L maxTime_L c_ab) ∧
    c_ab.pc = abortPC ∧ c_ab.data.regs regZero = 0 ∧
    c_ab.time + 2 ≤ maxTime_L ∧
    c_ab.queries ≤ c_L.queries + (Q_R - c_R.queries) ∧
    (mode ≠ .uncapped → c_ab.queries + activeCapSum mode c_ab = c_L.queries + activeCapSum mode c_L) ∧
    c_ab.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
    (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_ab.data.mem addr = c_L.data.mem addr) ∧
    (∀ rg, IsRelocPreservedReg mode rg → c_ab.data.regs rg = c_L.data.regs rg))

private theorem relocProg_halts_sim_unified {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data →
      PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      ∀ o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p_L maxTime_L c_L),
        RelocUnifiedRes spec w mode exitPC abortPC p_L maxTime_R Q_R maxTime_L bankBase bankSize ansBudget post_R c_R c_L o
  | 0, _, _, hH, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_R, c_L, hH, hFits, hRel, hpc, hTime, o, ho => by
      have hqR_le : c_R.queries ≤ Q_R := hH.2.1
      have stepLift : ∀ {c_R' : RAMCfg r_R} {c_L' : RAMCfg (linkRegs r_R r_A)},
          ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
            (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R' →
          RAMDataFits w c_R'.data → PhaseRel w bankBase bankSize c_R' c_L' →
          c_L'.pc = basePC + relocOff mode p_R c_R'.pc →
          c_L'.time ≤ c_L.time + 2 * (c_R'.time - c_R.time) + 16 * (c_R'.queries - c_R.queries) →
          c_R.time ≤ c_R'.time → c_R'.time ≤ maxTime_R →
          c_R.queries ≤ c_R'.queries → c_R'.queries ≤ Q_R →
          c_L'.queries = c_L.queries + (c_R'.queries - c_R.queries) →
          (mode ≠ .uncapped → c_L'.queries + activeCapSum mode c_L' = c_L.queries + activeCapSum mode c_L) →
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr) →
          (∀ rg, IsRelocPreservedReg mode rg → c_L'.data.regs rg = c_L.data.regs rg) →
          o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p_L maxTime_L c_L') →
          RelocUnifiedRes spec w mode exitPC abortPC p_L maxTime_R Q_R maxTime_L bankBase bankSize ansBudget post_R c_R c_L o :=
        fun hH' hF' hR' hpc' hTS ht1 ht2 hq1 hq2 hqL' hCS hTc hMOut hPr ho' => by
          rcases relocProg_halts_sim_unified hw hBankPos hBankFit hMode hProg hH' hF' hR' hpc' (by omega) o ho' with
            ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, htM, hqM, htEnd, hqEnd, hPost, hFE, hRE, hOEq,
              hOB1, hOB2, hTEx, hQEx, hCSEx, hTcEx, hMEx, hPEx⟩ |
            ⟨c_ab, hoAb, hpcAb, hzAb, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
          · exact Or.inl ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, by omega, by omega, htEnd, hqEnd,
              hPost, hFE, hRE, hOEq, hOB1, hOB2, by omega, by omega,
              fun hNU => (hCSEx hNU).trans (hCS hNU),
              touched_union_trans hTc hTcEx,
              fun a ha => (hMEx a ha).trans (hMOut a ha), fun rg hP => (hPEx rg hP).trans (hPr rg hP)⟩
          · exact Or.inr ⟨c_ab, hoAb, hpcAb, hzAb, htAb, by omega,
              fun hNU => (hCSAb hNU).trans (hCS hNU),
              touched_union_trans hTc hTcAb,
              fun a ha => (hMAb a ha).trans (hMOut a ha), fun rg hP => (hPAb rg hP).trans (hPr rg hP)⟩
      rcases relocProg_step_classify hw hBankPos hBankFit hMode hProg hH hFits hRel hpc hTime with
        ⟨c_R', c_L', hH', hFits', _, hExecL, hRel', hpc', hTStep, ⟨htLt, htLe⟩,
          ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapEq⟩ |
        ⟨s, nextR, nextL, _, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, _, hExecL, ⟨htEnd, hqEnd, _, _, hPost⟩,
          hFitsEnd, hRelEnd, hpcEx, hOutEq, ⟨hOB1, hOB2⟩, ⟨hTEx, htLtEx⟩, ⟨hqREx, hqLEx⟩,
          hTcEx, hMOutEx, hPrEx, hCapEx⟩ |
        ⟨_, _, _, _, _, _, _, c_ab, _, _, _, _, _, hExecAb, hpcAb, hzAb, ⟨_, htAb2⟩,
          hqAb, hTcAb, hMAb, hPAb, hCapAb⟩ |
        ⟨q, nextR, nextL, _, hSimL, hPosCap, hBr⟩
      · have hCS := activeCapSum_congr hCapEq
        rw [hExecL] at ho
        exact stepLift hH' hFits' hRel' hpc' (by omega) (by omega) htLe (by omega) (by omega)
          (by omega) (fun _ => by omega) hTc hMOut hPr ho
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨v, _, hoV⟩ := ho
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapEq⟩ := hBr v
        have hCS := activeCapSum_congr hCapEq
        exact stepLift hH' hFits' hRel' hpc' (by omega) (by omega) htLe (by omega) (by omega)
          (by omega) (fun _ => by omega) hTc hMOut hPr hoV
      · have hCS := activeCapSum_congr hCapEx
        rw [hExecL] at ho
        exact Or.inl ⟨out_R, c_R_end, c_exit, ho, hpcEx, by omega, by omega, htEnd, hqEnd, hPost,
          hFitsEnd, hRelEnd, hOutEq, hOB1, hOB2, by omega, by omega, fun _ => by omega,
          hTcEx, hMOutEx, hPrEx⟩
      · have hCS := activeCapSum_congr hCapAb
        rw [hExecAb] at ho
        exact Or.inr ⟨c_ab, ho, hpcAb, hzAb, htAb2, by omega, fun _ => by omega, hTcAb, hMAb, hPAb⟩
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨ans, _, hoA⟩ := ho
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapUpd⟩ := hBr ans
        have hqLe' : (nextR ans).queries ≤ Q_R := by
          cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.1
        have hCS : mode ≠ .uncapped →
            (nextL ans).queries + activeCapSum mode (nextL ans) = c_L.queries + activeCapSum mode c_L := by
          intro hNU
          obtain ⟨clsL, hClsL, _, hPosL, hUniqL⟩ := hPosCap hNU
          have hDec : activeCapSum mode (nextL ans) + 1 = activeCapSum mode c_L :=
            activeCapSum_dec hClsL hPosL fun j hj => by
              simp only [hCapUpd j hj, hUniqL j hj, decide_eq_true_eq]
          omega
        exact stepLift hH' hFits' hRel' hpc' (by omega) (by omega) htLe (by omega) hqLe'
          (by omega) hCS hTc hMOut hPr hoA

/-- **Halting simulation theorem for `relocProg`:** every `supportAnsAt` path of `ramExec w p_L maxTime_L c_L`
factors cleanly through either an `exitPC` state `c_exit` matching a valid halting run of `p_R`, or an
`abortPC` state `c_ab` with `c_ab.data.regs regZero = 0` and `c_ab.time + 2 ≤ maxTime_L`. -/
theorem relocProg_halts_sim {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data →
      PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      ∀ o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p_L maxTime_L c_L),
        (∃ out_R c_R_end c_exit,
          o ∈ supportAnsAt (spec := spec) ansBudget
            (ramExec (spec := spec) w p_L maxTime_L c_exit) ∧
          c_exit.pc = exitPC ∧
          c_R.time ≤ c_R_end.time ∧ c_R.queries ≤ c_R_end.queries ∧
          c_R_end.time ≤ maxTime_R ∧ c_R_end.queries ≤ Q_R ∧
          post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ ∧
          RAMDataFits w c_R_end.data ∧
          PhaseRel w bankBase bankSize c_R_end c_exit ∧
          unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr)
            (c_exit.data.regs regOutLen) = out_R ∧
          bankBase ≤ c_exit.data.regs regOutPtr ∧
          c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤
            bankBase + bankSize ∧
          c_exit.time ≤
            c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3 ∧
          c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) ∧
          c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_exit.data.mem addr = c_L.data.mem addr) ∧
          (∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg)) ∨
        (∃ c_ab,
          o ∈ supportAnsAt (spec := spec) ansBudget
            (ramExec (spec := spec) w p_L maxTime_L c_ab) ∧
          c_ab.pc = abortPC ∧
          c_ab.data.regs regZero = 0 ∧
          c_ab.time + 2 ≤ maxTime_L ∧
          c_ab.queries ≤ c_L.queries + (Q_R - c_R.queries) ∧
          c_ab.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_ab.data.mem addr = c_L.data.mem addr) ∧
          (∀ rg, IsRelocPreservedReg mode rg → c_ab.data.regs rg = c_L.data.regs rg)) :=
  fun hH hFits hRel hpc hTime o ho =>
    (relocProg_halts_sim_unified hw hBankPos hBankFit hMode hProg hH hFits hRel hpc hTime o ho).elim
      (fun ⟨out_R, c_R_end, c_exit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h15, h16, h17⟩ =>
        Or.inl ⟨out_R, c_R_end, c_exit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by omega, h14, h15, h16, h17⟩)
      (fun ⟨c_ab, h1, h2, h3, h4, h5, _, h6, h7, h8⟩ =>
        Or.inr ⟨c_ab, h1, h2, h3, h4, h5, h6, h7, h8⟩)

/-- Remaining cap-witness computation starting at `c_R` and continuing into `W_exit` upon halt. -/
@[expose] def phaseRemComp {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R : ℕ} (w : ℕ) (p_R : RAMProgram r_R) (maxTime_R : ℕ)
    (ansBudget : spec.Domain → ℕ) {γ : Type}
    (W_exit : List Bool → RAMCfg r_R → OracleComp (unifSpec + specAnsAt spec ansBudget) γ)
    (c_R : RAMCfg r_R) :
    OracleComp (unifSpec + specAnsAt spec ansBudget) (Option γ) :=
  simulateQ (restrictAnsAt (spec := spec) ansBudget)
    (ramExec (spec := spec) w p_R maxTime_R c_R) >>= fun o =>
      match o with
      | some (out_R, c_R_end) => some <$> W_exit out_R c_R_end
      | none => pure none

/-- **Tight-`.halt` continuation-coupled observational simulation (`relocProg_exec_coup_tight`)**:
identical to `relocProg_exec_coup`, giving `hExit` the strengthened
`c_exit.time + 2 * wordsFor w (c_exit.data.regs regOutLen) ≤ ...` bound. -/
theorem relocProg_exec_coup_tight {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {β γ : Type} {Rel : Option (List Bool × RAMCfg (linkRegs r_R r_A)) → β → Prop}
    {F_R : Option (List Bool × RAMCfg r_R) → OracleComp (unifSpec + specAnsAt spec ansBudget) β}
    {W_exit : List Bool → RAMCfg r_R → OracleComp (unifSpec + specAnsAt spec ansBudget) γ}
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hQLen : ∀ {c_R' : RAMCfg r_R} {ptr len o ol : Fin r_R},
      RAMDataFits w c_R'.data →
      p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr)
        (c_R'.data.regs ptr + wordsFor w (c_R'.data.regs len)), x < bankSize) →
      (∃ q rem, BitCodec.decode (α := spec.Domain)
        (unpackWords w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min n_q (2 ^ w - 1)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data →
      PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      (∀ j : Fin 4, j.val < modeNumClasses mode →
        IsQueryBoundP (phaseRemComp w p_R maxTime_R ansBudget W_exit c_R)
          (fun t => liftPred (clsPred j) t = true) (c_L.data.regs (capReg j))) →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_exit : RAMCfg (linkRegs r_R r_A)),
        c_exit.pc = exitPC →
        c_R.time ≤ c_R_end.time →
        c_R.queries ≤ c_R_end.queries →
        c_R_end.time ≤ maxTime_R →
        c_R_end.queries ≤ Q_R →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits w c_R_end.data →
        PhaseRel w bankBase bankSize c_R_end c_exit →
        unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr)
          (c_exit.data.regs regOutLen) = out_R →
        bankBase ≤ c_exit.data.regs regOutPtr →
        c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤
          bankBase + bankSize →
        c_exit.time + 2 * wordsFor w (c_exit.data.regs regOutLen) ≤
          c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3 →
        c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) →
        c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
          c_exit.data.mem addr = c_L.data.mem addr) →
        (∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg) →
        (∀ j : Fin 4, j.val < modeNumClasses mode →
          IsQueryBoundP (W_exit out_R c_R_end)
            (fun t => liftPred (clsPred j) t = true) (c_exit.data.regs (capReg j))) →
        CoupPure Rel
          (simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_L maxTime_L c_exit))
          (F_R (some (out_R, c_R_end)))) →
      CoupPure Rel
        (simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_L maxTime_L c_L))
        (simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_R maxTime_R c_R) >>= F_R)
  | 0, _, _, hH, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_R, c_L, hH, hFits, hRel, hpc, hTime, hCap, hExit => by
      have hqR_le : c_R.queries ≤ Q_R := hH.2.1
      have stepCoup : ∀ {c_R' : RAMCfg r_R} {c_L' : RAMCfg (linkRegs r_R r_A)},
          ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
            (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R' →
          RAMDataFits w c_R'.data → PhaseRel w bankBase bankSize c_R' c_L' →
          c_L'.pc = basePC + relocOff mode p_R c_R'.pc →
          c_L'.time ≤ c_L.time + 2 * (c_R'.time - c_R.time) + 16 * (c_R'.queries - c_R.queries) →
          c_R.time ≤ c_R'.time → c_R'.time ≤ maxTime_R →
          c_R.queries ≤ c_R'.queries → c_R'.queries ≤ Q_R →
          c_L'.queries = c_L.queries + (c_R'.queries - c_R.queries) →
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr) →
          (∀ rg, IsRelocPreservedReg mode rg → c_L'.data.regs rg = c_L.data.regs rg) →
          (∀ j : Fin 4, j.val < modeNumClasses mode →
            IsQueryBoundP (phaseRemComp w p_R maxTime_R ansBudget W_exit c_R')
              (fun t => liftPred (clsPred j) t = true) (c_L'.data.regs (capReg j))) →
          CoupPure Rel
            (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_L maxTime_L c_L'))
            (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_R maxTime_R c_R') >>= F_R) :=
        fun hH' hF' hR' hpc' hTS ht1 ht2 hq1 hq2 hqL' hTc hMOut hPr hCap' =>
          relocProg_exec_coup_tight hw hBankPos hBankFit hMode hProg hQLen hH' hF' hR' hpc' (by omega) hCap'
            fun out_R c_R_end c_ex h1 htM hqM h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
              hExit out_R c_R_end c_ex h1 (by omega) (by omega) h2 h3 h4 h5 h6 h7 h8 h9 (by omega) (by omega)
                (touched_union_trans hTc h12) (fun a ha => (h13 a ha).trans (hMOut a ha))
                (fun rg hP => (h14 rg hP).trans (hPr rg hP)) h15
      rcases relocProg_step_classify hw hBankPos hBankFit hMode hProg hH hFits hRel hpc hTime with
        ⟨c_R', c_L', hH', hFits', hExecR, hExecL, hRel', hpc', hTStep, ⟨htLt, htLe⟩,
          ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapEq⟩ |
        ⟨s, nextR, nextL, hSimR, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, hExecR, hExecL, ⟨htEnd, hqEnd, _, _, hPost⟩,
          hFitsEnd, hRelEnd, hpcEx, hOutEq, ⟨hOB1, hOB2⟩, ⟨hTEx, htLtEx⟩, ⟨hqREx, hqLEx⟩,
          hTcEx, hMOutEx, hPrEx, hCapEx⟩ |
        ⟨ptr, len, outR, outLen, q, rem, nextR, c_ab, hpR, hRangeIn, hDec, hSimR, hViol,
          _, _, _, _, _, _, _, _, _⟩ |
        ⟨q, nextR, nextL, hSimR, hSimL, _, hBr⟩
      · rw [hExecL, hExecR]
        refine stepCoup hH' hFits' hRel' hpc' (by omega) (by omega) htLe (by omega) (by omega)
          (by omega) hTc hMOut hPr fun j hj => ?_
        rw [hCapEq j hj]; unfold phaseRemComp; rw [← hExecR]; exact hCap j hj
      · rw [hSimL, hSimR, bind_assoc]
        refine CoupPure.bind_query
          (Sum.inl (c_R.data.regs s) : (unifSpec + specAnsAt spec ansBudget).Domain) fun v => ?_
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapEq⟩ := hBr v
        refine stepCoup hH' hFits' hRel' hpc' (by omega) (by omega) htLe (by omega) (by omega)
          (by omega) hTc hMOut hPr fun j hj => ?_
        have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
        have hSubV := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 v
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hSubV
        rw [hCapEq j hj]; exact hSubV
      · rw [hExecL, hExecR, simulateQ_pure, pure_bind]
        refine hExit out_R c_R_end c_exit hpcEx (by omega) (by omega) htEnd hqEnd hPost hFitsEnd
          hRelEnd hOutEq hOB1 hOB2 (by omega) (by omega) hTcEx hMOutEx hPrEx fun j hj => ?_
        have hCj := hCap j hj; unfold phaseRemComp at hCj
        rw [hExecR, simulateQ_pure, pure_bind] at hCj; rw [hCapEx j hj]
        exact (isQueryBoundP_map_iff _ _ _ _).1 hCj
      · exfalso
        refine hViol ⟨hQLen hFits hpR hRangeIn ⟨q, rem, hDec⟩, fun j hj hPj => ?_⟩
        have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
        rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).1 with hNot | hGt
        · exact absurd hPj (by simpa [liftPred] using hNot)
        · exact hGt
      · rw [hSimL, hSimR, bind_assoc]
        refine CoupPure.bind_query
          (Sum.inr q : (unifSpec + specAnsAt spec ansBudget).Domain) fun ans => ?_
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapUpd⟩ := hBr ans
        have hqLe' : (nextR ans).queries ≤ Q_R := by
          cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.1
        refine stepCoup hH' hFits' hRel' hpc' (by omega) (by omega) htLe (by omega) hqLe'
          (by omega) hTc hMOut hPr fun j hj => ?_
        have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
        have hSubA := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 ans
        have hIfEq : (if liftPred (clsPred j) (.inr q) = true then c_L.data.regs (capReg j) - 1
            else c_L.data.regs (capReg j)) = (nextL ans).data.regs (capReg j) := by
          rw [hCapUpd j hj]; rfl
        rw [hIfEq] at hSubA; exact hSubA

/-- **Continuation-coupled observational simulation for `relocProg` (`CoupPure`):**
couples `simulateQ (restrictAnsAt ansBudget) (ramExec w p_L maxTime_L c_L)` with
`simulateQ (restrictAnsAt ansBudget) (ramExec w p_R maxTime_R c_R) >>= F_R`, automatically ruling out
both the length guard (via `hQLen`) and every cap guard (via `IsQueryBoundP` on `phaseRemComp`), and
handing the residual per-class `IsQueryBoundP` certificates on `W_exit out_R c_R_end` to `hExit`! -/
theorem relocProg_exec_coup {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {β γ : Type} {Rel : Option (List Bool × RAMCfg (linkRegs r_R r_A)) → β → Prop}
    {F_R : Option (List Bool × RAMCfg r_R) → OracleComp (unifSpec + specAnsAt spec ansBudget) β}
    {W_exit : List Bool → RAMCfg r_R → OracleComp (unifSpec + specAnsAt spec ansBudget) γ}
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hQLen : ∀ {c_R' : RAMCfg r_R} {ptr len o ol : Fin r_R},
      RAMDataFits w c_R'.data →
      p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr)
        (c_R'.data.regs ptr + wordsFor w (c_R'.data.regs len)), x < bankSize) →
      (∃ q rem, BitCodec.decode (α := spec.Domain)
        (unpackWords w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min n_q (2 ^ w - 1)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data →
      PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      (∀ j : Fin 4, j.val < modeNumClasses mode →
        IsQueryBoundP (phaseRemComp w p_R maxTime_R ansBudget W_exit c_R)
          (fun t => liftPred (clsPred j) t = true) (c_L.data.regs (capReg j))) →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_exit : RAMCfg (linkRegs r_R r_A)),
        c_exit.pc = exitPC →
        c_R.time ≤ c_R_end.time →
        c_R.queries ≤ c_R_end.queries →
        c_R_end.time ≤ maxTime_R →
        c_R_end.queries ≤ Q_R →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits w c_R_end.data →
        PhaseRel w bankBase bankSize c_R_end c_exit →
        unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr)
          (c_exit.data.regs regOutLen) = out_R →
        bankBase ≤ c_exit.data.regs regOutPtr →
        c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤
          bankBase + bankSize →
        c_exit.time ≤
          c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3 →
        c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) →
        c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
          c_exit.data.mem addr = c_L.data.mem addr) →
        (∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg) →
        (∀ j : Fin 4, j.val < modeNumClasses mode →
          IsQueryBoundP (W_exit out_R c_R_end)
            (fun t => liftPred (clsPred j) t = true) (c_exit.data.regs (capReg j))) →
        CoupPure Rel
          (simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_L maxTime_L c_exit))
          (F_R (some (out_R, c_R_end)))) →
      CoupPure Rel
        (simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_L maxTime_L c_L))
        (simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_R maxTime_R c_R) >>= F_R) :=
  fun hH hFits hRel hpc hTime hCap hExit =>
    relocProg_exec_coup_tight hw hBankPos hBankFit hMode hProg hQLen hH hFits hRel hpc hTime hCap
      fun out_R c_R_end c_ex h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
        hExit out_R c_R_end c_ex h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (by omega) h13 h14 h15 h16 h17

/-- **Combined per-phase `Q_R` time + hardware-cap `activeCapSum` halting simulation**
(`relocProg_halts_sim_capQ`) for `mode ≠ .uncapped`: bounds phase relocation step overhead by
`2 * maxTime_R + 16 * Q_R + 3` (never multiplying potentially huge `regCap_j` budgets by `16`),
while simultaneously tracking BOTH `c.queries ≤ c_L.queries + Q_R` AND exact hardware conservation
`c.queries + activeCapSum mode c = c_L.queries + activeCapSum mode c_L`! -/
theorem relocProg_halts_sim_capQ {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    (hw : 2 ≤ w) (hNotU : mode ≠ .uncapped)
    (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data →
      PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      ∀ o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p_L maxTime_L c_L),
        (∃ out_R c_R_end c_exit,
          o ∈ supportAnsAt (spec := spec) ansBudget
            (ramExec (spec := spec) w p_L maxTime_L c_exit) ∧
          c_exit.pc = exitPC ∧
          c_R.time ≤ c_R_end.time ∧ c_R.queries ≤ c_R_end.queries ∧
          c_R_end.time ≤ maxTime_R ∧ c_R_end.queries ≤ Q_R ∧
          post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ ∧
          RAMDataFits w c_R_end.data ∧
          PhaseRel w bankBase bankSize c_R_end c_exit ∧
          unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr)
            (c_exit.data.regs regOutLen) = out_R ∧
          bankBase ≤ c_exit.data.regs regOutPtr ∧
          c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤
            bankBase + bankSize ∧
          c_exit.time ≤
            c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3 ∧
          c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) ∧
          c_exit.queries + activeCapSum mode c_exit = c_L.queries + activeCapSum mode c_L ∧
          c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_exit.data.mem addr = c_L.data.mem addr) ∧
          (∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg)) ∨
        (∃ c_ab,
          o ∈ supportAnsAt (spec := spec) ansBudget
            (ramExec (spec := spec) w p_L maxTime_L c_ab) ∧
          c_ab.pc = abortPC ∧
          c_ab.data.regs regZero = 0 ∧
          c_ab.time + 2 ≤ maxTime_L ∧
          c_ab.queries ≤ c_L.queries + (Q_R - c_R.queries) ∧
          c_ab.queries + activeCapSum mode c_ab = c_L.queries + activeCapSum mode c_L ∧
          c_ab.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_ab.data.mem addr = c_L.data.mem addr) ∧
          (∀ rg, IsRelocPreservedReg mode rg → c_ab.data.regs rg = c_L.data.regs rg)) :=
  fun hH hFits hRel hpc hTime o ho =>
    (relocProg_halts_sim_unified hw hBankPos hBankFit hMode hProg hH hFits hRel hpc hTime o ho).elim
      (fun ⟨out_R, c_R_end, c_exit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ =>
        Or.inl ⟨out_R, c_R_end, c_exit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by omega, h14, h15 hNotU, h16, h17, h18⟩)
      (fun ⟨c_ab, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
        Or.inr ⟨c_ab, h1, h2, h3, h4, h5, h6 hNotU, h7, h8, h9⟩)

/-- **Tight-`.halt` halting simulation theorem for `relocProg`:** identical to `relocProg_halts_sim`,
additionally recording the `2 * wordsFor w (c_exit.data.regs regOutLen)` step savings at `.halt`
(since `relocHaltCode` executes in `≤ 3` steps while `p_R`'s `.halt` charges `1 + nw` steps). -/
theorem relocProg_halts_sim_tight {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data →
      PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      ∀ o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p_L maxTime_L c_L),
        (∃ out_R c_R_end c_exit,
          o ∈ supportAnsAt (spec := spec) ansBudget
            (ramExec (spec := spec) w p_L maxTime_L c_exit) ∧
          c_exit.pc = exitPC ∧
          c_R.time ≤ c_R_end.time ∧ c_R.queries ≤ c_R_end.queries ∧
          c_R_end.time ≤ maxTime_R ∧ c_R_end.queries ≤ Q_R ∧
          post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ ∧
          RAMDataFits w c_R_end.data ∧
          PhaseRel w bankBase bankSize c_R_end c_exit ∧
          unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr)
            (c_exit.data.regs regOutLen) = out_R ∧
          bankBase ≤ c_exit.data.regs regOutPtr ∧
          c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤
            bankBase + bankSize ∧
          c_exit.time + 2 * wordsFor w (c_exit.data.regs regOutLen) ≤
            c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3 ∧
          c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) ∧
          c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_exit.data.mem addr = c_L.data.mem addr) ∧
          (∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg)) ∨
        (∃ c_ab,
          o ∈ supportAnsAt (spec := spec) ansBudget
            (ramExec (spec := spec) w p_L maxTime_L c_ab) ∧
          c_ab.pc = abortPC ∧
          c_ab.data.regs regZero = 0 ∧
          c_ab.time + 2 ≤ maxTime_L ∧
          c_ab.queries ≤ c_L.queries + (Q_R - c_R.queries) ∧
          c_ab.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize)) :=
  fun hH hFits hRel hpc hTime o ho =>
    (relocProg_halts_sim_unified hw hBankPos hBankFit hMode hProg hH hFits hRel hpc hTime o ho).elim
      (fun ⟨out_R, c_R_end, c_exit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h15, h16, h17⟩ =>
        Or.inl ⟨out_R, c_R_end, c_exit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩)
      (fun ⟨c_ab, h1, h2, h3, h4, h5, _, h6, _, _⟩ =>
        Or.inr ⟨c_ab, h1, h2, h3, h4, h5, h6⟩)

end Computational.Proofs.WordRAM.Link.NativePhaseReloc
