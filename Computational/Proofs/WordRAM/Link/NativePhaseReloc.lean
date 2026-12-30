/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import LawfulBitCodec/bitsToNat helpers
public import Computational.Proofs.WordRAM.Link.NativeRelocCap  -- proof-setup: allow-public-import CfgQueryBudget, ramExec, ProgAt, ShortAns
import Computational.Proofs.WordRAM.Compile.PmOmega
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
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ramQueryPreOK liftPred CfgQueryBudget
  isQueryBoundP_mono_nat isQueryBoundP_ramRunWithin_of_cfgBudget
  isQueryBoundP_evalRAMPhase_of_cfgBudget isQueryBoundP_evalOracleRAM_of_cfgBudget
  ramRunWithin_mono ramRunWithin_eq_ramExec ramExec ramExec_step
  ramExec_det_next ramExec_det_halt ProgAt natToBits_length_le natFieldBits_le_of_lt_pow
  natFieldBits_mono binTreeAux)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_ex ramExec_straight_jump ramExec_straight_jump_ex ramExec_straight_branch_true
  ramExec_straight_noMem straightData straightData_mem_of_no_store straightData_regs_of_not_mem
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
  simp [sysReg, fR, Fin.ext_iff]; pm_omega

theorem sysReg_ne_fA {r_R r_A : ℕ} (k : ℕ) (hk : k < 22) (j : Fin r_A) :
    sysReg (r_R := r_R) (r_A := r_A) k hk ≠ fA j := by
  simp [sysReg, fA, Fin.ext_iff]; pm_omega

theorem fR_ne_fA {r_R r_A : ℕ} (i : Fin r_R) (j : Fin r_A) :
    fR (r_A := r_A) i ≠ fA j := by
  simp [fR, fA, Fin.ext_iff]; pm_omega

theorem fR_injective {r_R r_A : ℕ} : Function.Injective (fR (r_R := r_R) (r_A := r_A)) :=
  fun _ _ h => Fin.ext (by simpa [fR, Fin.ext_iff] using h)

theorem fA_injective {r_R r_A : ℕ} : Function.Injective (fA (r_R := r_R) (r_A := r_A)) :=
  fun _ _ h => Fin.ext (by simpa [fA, Fin.ext_iff] using h)

theorem sysReg_ne {r_R r_A : ℕ} {a b : ℕ} {ha : a < 22} {hb : b < 22} (h : a ≠ b) :
    sysReg (r_R := r_R) (r_A := r_A) a ha ≠ sysReg b hb := by
  simp [sysReg, Fin.ext_iff, h]

private theorem upd_sys_apply {r_R r_A : ℕ} (f : Fin (linkRegs r_R r_A) → ℕ)
    (i j : ℕ) (hi : i < 22) (hj : j < 22) (v : ℕ) :
    Function.update f (sysReg i hi) v (sysReg j hj) = if j = i then v else f (sysReg j hj) := by
  by_cases h : j = i
  · subst h; simp
  · simp [h, Function.update_of_ne (sysReg_ne h)]

private theorem upd_sys_fR {r_R r_A : ℕ} (f : Fin (linkRegs r_R r_A) → ℕ)
    (k : ℕ) (hk : k < 22) (v : ℕ) (i : Fin r_R) :
    Function.update f (sysReg k hk) v (fR i) = f (fR i) :=
  Function.update_of_ne (sysReg_ne_fR (r_A := r_A) k hk i).symm v f

private theorem fin_ne_of_beq {n : ℕ} {a b : Fin n} (h : (a.val == b.val) = false) : a ≠ b :=
  fun heq => by subst heq; simp at h

/-- Local helper tactic discharging disequalities between `sysReg`, `fR`, and `fA` registers. -/
local macro "npr_ne" : tactic =>
  `(tactic| (
    first
    | exact fin_ne_of_beq rfl
    | exact sysReg_ne_fR _ (by decide) _
    | exact (sysReg_ne_fR _ (by decide) _).symm
    | exact sysReg_ne_fA _ (by decide) _
    | exact (sysReg_ne_fA _ (by decide) _).symm
    | exact fR_ne_fA _ _
    | exact (fR_ne_fA _ _).symm
    | (intro _hEq
       have _hv := congrArg Fin.val _hEq
       dsimp only [Fin.val_mk, sysReg, fR, fA, linkRegs,
         regZero, regOne, regW, regBank, regBankSz, regStage,
         regCap0, regCap1, regCap2, regCap3, regAPtr, regALen, regAOut,
         regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
         regCur, regSrcB, regPaused] at _hv
       first | (clear * - _hv; revert _hv; decide) | (clear * - _hv; pm_omega) | pm_omega)))

section StepRules

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}

theorem exec_const (c : RAMCfg r) {d : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.const d v)) (hF : Fits w v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) (c.data.set d v) (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, hF]) ht

theorem exec_copy (c : RAMCfg r) {d s : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.copy d s)) (hs : c.data.regs s = v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) (c.data.set d v) (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, hs]) ht

theorem exec_bin (c : RAMCfg r) {f : RAMBinOp} {d i j : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.bin f d i j))
    (hv : f.eval (c.data.regs i) (c.data.regs j) = v)
    (hF : Fits w v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) (c.data.set d v) (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, hv, hF]) ht

theorem exec_load (c : RAMCfg r) {d a : Fin r} {addr v : ℕ}
    (hp : p[c.pc]? = some (.load d a))
    (ha : c.data.regs a = addr) (hv : c.data.mem addr = v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) (c.data.set d v) (c.time + 1) c.queries (insert addr c.touched)) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, ha, hv]) ht

theorem exec_store (c : RAMCfg r) {a s : Fin r} {addr v : ℕ}
    (hp : p[c.pc]? = some (.store a s))
    (ha : c.data.regs a = addr) (hs : c.data.regs s = v) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) ⟨c.data.regs, Function.update c.data.mem addr v⟩ (c.time + 1)
          c.queries (insert addr c.touched)) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, ha, hs]) ht

theorem exec_jump (c : RAMCfg r) {t : ℕ}
    (hp : p[c.pc]? = some (.jump t)) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime (RAMCfg.mk t c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht (by simp [ramStep, hp]) ht

theorem exec_branch_eq_true (c : RAMCfg r) {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq i j) t))
    (heq : c.data.regs i = c.data.regs j) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime (RAMCfg.mk t c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, heq]) ht

theorem exec_branch_eq_false (c : RAMCfg r) {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq i j) t))
    (hne : c.data.regs i ≠ c.data.regs j) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, hne]) ht

theorem exec_branch_lt_true (c : RAMCfg r) {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.lt i j) t))
    (hlt : c.data.regs i < c.data.regs j) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime (RAMCfg.mk t c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, hlt]) ht

theorem exec_branch_lt_false (c : RAMCfg r) {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.lt i j) t))
    (hnlt : ¬ (c.data.regs i < c.data.regs j)) (ht : c.time + 1 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        (RAMCfg.mk (c.pc + 1) c.data (c.time + 1) c.queries c.touched) :=
  ramExec_det_next hp ht (by simp [ramStep, hp, hnlt]) ht

end StepRules

/-! ## 2. Pure `OracleWordRAM` word-packing, bit-extraction, and `writeWords` algebra -/

theorem wordsFor_zero (w : ℕ) : wordsFor w 0 = 0 := by
  by_cases hw : w = 0
  · simp [wordsFor, hw]
  · simp only [wordsFor, hw, ite_false]; exact Nat.div_eq_of_lt (by pm_omega)

theorem wordsFor_mono (w : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : wordsFor w n₁ ≤ wordsFor w n₂ := by
  by_cases hw : w = 0
  · simp [wordsFor, hw]
  · simp only [wordsFor, hw, ite_false]; exact Nat.div_le_div_right (by pm_omega)

theorem wordsFor_ge {w : ℕ} (hw : 0 < w) (n : ℕ) : n / w ≤ wordsFor w n := by
  simp only [wordsFor, show ¬ w = 0 by pm_omega, ite_false]; exact Nat.div_le_div_right (by pm_omega)

theorem wordsFor_le {w : ℕ} (hw : 0 < w) (n : ℕ) : wordsFor w n ≤ n / w + 1 := by
  simp only [wordsFor, show ¬ w = 0 by pm_omega, ite_false]
  exact (Nat.div_le_div_right (by pm_omega : n + w - 1 ≤ n + w)).trans_eq (Nat.add_div_right n hw)

theorem wordsFor_le_self (w n : ℕ) : wordsFor w n ≤ n := by
  by_cases hw : w = 0
  · simp [wordsFor, hw]
  · by_cases hn : n = 0
    · subst hn; simp [wordsFor_zero]
    · simp only [wordsFor, hw, ite_false]
      exact Nat.div_le_of_le_mul (by
        have h1 : 1 * (n - 1) ≤ w * (n - 1) := Nat.mul_le_mul_right _ (by pm_omega)
        have h2 : w * (n - 1) + w = w * n := by
          rw [← Nat.mul_succ, show (n - 1).succ = n by pm_omega]
        pm_omega)

theorem wordsFor_succ {w : ℕ} (hw : 0 < w) (n : ℕ) : wordsFor w (n + 1) = n / w + 1 := by
  simp only [wordsFor, show ¬ w = 0 by pm_omega, ite_false, show n + 1 + w - 1 = n + w by pm_omega]
  exact Nat.add_div_right n hw

theorem wordsFor_gt_div_of_lt {w : ℕ} (hw : 0 < w) {i n : ℕ} (hi : i < n) :
    i / w < wordsFor w n := by
  have := wordsFor_succ hw i; have := wordsFor_mono w (show i + 1 ≤ n by pm_omega); pm_omega

theorem wordsFor_of_mod_ne {w : ℕ} (hw : 0 < w) (n : ℕ) (h : n % w ≠ 0) :
    n / w < wordsFor w n := by
  have h1 := Nat.div_add_mod n w
  have h2 := wordsFor_gt_div_of_lt hw (i := n / w * w) (n := n) (by rw [Nat.mul_comm]; pm_omega)
  rwa [Nat.mul_div_cancel _ hw] at h2

private theorem le_wordsFor_mul {w : ℕ} (hw : 0 < w) (n : ℕ) : n ≤ wordsFor w n * w := by
  rcases n with _ | n
  · simp
  · rw [wordsFor_succ hw, Nat.succ_mul]
    have h1 := Nat.div_add_mod n w; have h2 := Nat.mod_lt n hw; rw [Nat.mul_comm] at h1; pm_omega

theorem packBitsAux_length {w : ℕ} (hw : 0 < w) :
    ∀ (fuel : ℕ) (bs : List Bool),
      wordsFor w bs.length ≤ fuel →
      (packBitsAux w fuel bs).length = wordsFor w bs.length
  | fuel, [], _ => by cases fuel <;> simp [packBitsAux, wordsFor_zero]
  | 0, b :: bs, h => by simp [wordsFor_succ hw] at h
  | fuel + 1, b :: bs, h => by
      have hdrop : wordsFor w ((b :: bs).drop w).length + 1 = wordsFor w (b :: bs).length := by
        simp only [List.length_drop, List.length_cons, wordsFor_succ hw]
        by_cases hle : bs.length + 1 ≤ w
        · rw [show bs.length + 1 - w = 0 by pm_omega, wordsFor_zero, Nat.div_eq_of_lt (by pm_omega)]
        · rw [show bs.length + 1 - w = (bs.length - w) + 1 by pm_omega, wordsFor_succ hw]
          have hdiv := Nat.add_div_right (bs.length - w) hw
          rw [show bs.length - w + w = bs.length by pm_omega] at hdiv; pm_omega
      change (bitsToNat ((b :: bs).take w) :: packBitsAux w fuel ((b :: bs).drop w)).length = _
      rw [List.length_cons, packBitsAux_length hw fuel ((b :: bs).drop w) (by pm_omega), hdrop]

theorem packBits_length {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packBits w bs).length = wordsFor w bs.length :=
  packBitsAux_length hw _ bs le_rfl

theorem packBits_nil (w : ℕ) : packBits w [] = [] := by
  unfold packBits; cases wordsFor w ([] : List Bool).length <;> rfl

theorem packBitsAux_getElem {w : ℕ} :
    ∀ (fuel : ℕ) (bs : List Bool) (j : ℕ) (h : j < (packBitsAux w fuel bs).length),
      (packBitsAux w fuel bs)[j] = bitsToNat ((bs.drop (j * w)).take w)
  | 0, _, _, h => by simp [packBitsAux] at h
  | _ + 1, [], _, h => by simp [packBitsAux] at h
  | fuel + 1, b :: bs, 0, _ => by simp [packBitsAux]
  | fuel + 1, b :: bs, j + 1, h => by
      have hp : packBitsAux w (fuel + 1) (b :: bs) =
          bitsToNat ((b :: bs).take w) :: packBitsAux w fuel ((b :: bs).drop w) := rfl
      simp only [hp, List.getElem_cons_succ]
      rw [packBitsAux_getElem fuel _ j (by rw [hp] at h; simpa using h),
        List.drop_drop, Nat.succ_mul, Nat.add_comm w]

theorem packBits_getElem {w : ℕ} (bs : List Bool) (j : ℕ) (h : j < (packBits w bs).length) :
    (packBits w bs)[j] = bitsToNat ((bs.drop (j * w)).take w) :=
  packBitsAux_getElem _ bs j h

theorem writeWords_nil (m : ℕ → ℕ) (a : ℕ) : writeWords m a [] = m := by
  funext x; simp [writeWords]

theorem writeWords_in (m : ℕ → ℕ) (a : ℕ) (ws : List ℕ) (j : ℕ) (hj : j < ws.length) :
    writeWords m a ws (a + j) = ws[j] := by
  simp [writeWords, show a ≤ a + j by pm_omega, show a + j < a + ws.length by pm_omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem writeWords_out (m : ℕ → ℕ) (a : ℕ) (ws : List ℕ) (x : ℕ)
    (hx : x < a ∨ a + ws.length ≤ x) :
    writeWords m a ws x = m x := by
  simp [writeWords, show ¬ (a ≤ x ∧ x < a + ws.length) by pm_omega]

theorem writeWords_cons (m : ℕ → ℕ) (a v : ℕ) (ws : List ℕ) :
    writeWords m a (v :: ws) = writeWords (Function.update m a v) (a + 1) ws := by
  funext x
  rcases eq_or_ne a x with rfl | h0
  · simp [writeWords]
  · by_cases hin : a + 1 ≤ x ∧ x < a + 1 + ws.length
    · obtain ⟨j, rfl⟩ : ∃ j, x = a + 1 + j := ⟨x - (a + 1), by omega⟩
      rw [writeWords_in _ (a + 1) ws j (by omega), show a + 1 + j = a + (j + 1) by omega,
        writeWords_in m a (v :: ws) (j + 1) (by simp; omega)]
      rfl
    · rw [writeWords_out _ (a + 1) ws x (by pm_omega), Function.update_of_ne h0.symm,
        writeWords_out m a (v :: ws) x (by simp; pm_omega)]

theorem bitsToNat_append_single (xs : List Bool) (b : Bool) :
    bitsToNat (xs ++ [b]) = bitsToNat xs ||| ((if b then 1 else 0) <<< xs.length) := by
  have h : bitsToNat (xs ++ [b]) = (if b then 1 else 0) * 2 ^ xs.length + bitsToNat xs := by
    induction xs with
    | nil => cases b <;> simp [bitsToNat]
    | cons _ _ ih =>
        simp only [List.cons_append, bitsToNat, ih, List.length_cons, Nat.pow_succ]
        cases b <;> simp; pm_omega
  rw [h, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (bitsToNat_lt_two_pow xs), Nat.or_comm]

@[expose] def tailBits (w : ℕ) (acc : List Bool) : List Bool :=
  acc.drop (acc.length / w * w)

theorem tailBits_length (w : ℕ) (acc : List Bool) :
    (tailBits w acc).length = acc.length % w := by
  simp only [tailBits, List.length_drop]
  have := Nat.div_add_mod acc.length w; rw [Nat.mul_comm] at this; pm_omega

theorem tailBits_nil {w : ℕ} {acc : List Bool} (hr : acc.length % w = 0) :
    tailBits w acc = [] := by
  rw [← List.length_eq_zero_iff, tailBits_length w, hr]

theorem tail_word_lt {w : ℕ} (hw : 0 < w) (acc : List Bool) (b : Bool) :
    bitsToNat (tailBits w acc ++ [b]) < 2 ^ w := by
  have := bitsToNat_lt_two_pow (tailBits w acc ++ [b])
  simp only [List.length_append, List.length_singleton, tailBits_length w] at this
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by pm_omega) (Nat.mod_lt _ hw))

theorem tail_word_writeWords {w : ℕ} (hw : 0 < w) (m0 : ℕ → ℕ) (a : ℕ) (acc : List Bool)
    (hr : acc.length % w ≠ 0) :
    writeWords m0 a (packBits w acc) (a + acc.length / w) = bitsToNat (tailBits w acc) := by
  have hlt : acc.length / w < (packBits w acc).length := by
    rw [packBits_length hw]; exact wordsFor_of_mod_ne hw acc.length hr
  rw [writeWords_in m0 a (packBits w acc) (acc.length / w) hlt,
    packBits_getElem acc (acc.length / w) hlt, tailBits, List.take_of_length_le]
  have := tailBits_length w acc; have := Nat.mod_lt acc.length hw
  unfold tailBits at *; pm_omega

theorem writeWords_packBits_snoc {w : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (a : ℕ)
    (acc : List Bool) (b : Bool) :
    writeWords m a (packBits w (acc ++ [b])) =
      Function.update (writeWords m a (packBits w acc)) (a + acc.length / w)
        (bitsToNat (tailBits w acc ++ [b])) := by
  have hl1 := packBits_length hw acc
  have hl2 : (packBits w (acc ++ [b])).length = acc.length / w + 1 := by
    rw [packBits_length hw, List.length_append, List.length_singleton, wordsFor_succ hw]
  have hge := wordsFor_ge hw acc.length; have hle := wordsFor_le hw acc.length
  have htl := tailBits_length w acc; have hmod := Nat.mod_lt acc.length hw
  funext x
  by_cases hx : x = a + acc.length / w
  · subst hx
    rw [Function.update_self, writeWords_in m a _ (acc.length / w) (by pm_omega),
      packBits_getElem, List.drop_append_of_le_length (Nat.div_mul_le_self _ _),
      List.take_of_length_le]
    · rfl
    · unfold tailBits at htl; simp only [List.length_append, List.length_singleton]; pm_omega
  · rw [Function.update_of_ne hx]
    by_cases hin : a ≤ x ∧ x < a + acc.length / w
    · obtain ⟨j, rfl⟩ : ∃ j, x = a + j := ⟨x - a, by pm_omega⟩
      have hjw : j * w + w ≤ acc.length := by
        have h1 := Nat.mul_le_mul_right w (show j + 1 ≤ acc.length / w by pm_omega)
        have h2 := Nat.div_mul_le_self acc.length w; rw [Nat.succ_mul] at h1; pm_omega
      rw [writeWords_in m a _ j (by pm_omega), writeWords_in m a _ j (by pm_omega),
        packBits_getElem, packBits_getElem, List.drop_append_of_le_length (by pm_omega),
        List.take_append_of_le_length (by simp; pm_omega)]
    · rw [writeWords_out m a _ x (by pm_omega), writeWords_out m a _ x (by pm_omega)]

private theorem wordBits_length (w v : ℕ) : (wordBits w v).length = w := by simp [wordBits]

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
      have hlenL := flatMap_range_wordBits_length w K f
      have hsplit : (List.range (K + 1)).flatMap (fun i => wordBits w (f i)) =
          (List.range K).flatMap (fun i => wordBits w (f i)) ++ wordBits w (f K) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      simp only [hsplit]
      by_cases hlt : idx < K * w
      · rw [List.getElem_append_left (by rw [hlenL]; exact hlt)]; exact ih hlt
      · rw [List.getElem_append_right (by rw [hlenL]; pm_omega)]
        have hrem : idx - K * w < w := by rw [Nat.succ_mul] at hidx; pm_omega
        have hidx_eq : idx = (idx - K * w) + K * w := by pm_omega
        have hdiv : idx / w = K := by
          rw [hidx_eq, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hrem, Nat.zero_add]
        have hmod : idx % w = idx - K * w := by
          conv_lhs => rw [hidx_eq]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
        simp [wordBits, hdiv, hmod]

theorem unpackWords_length {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (a n : ℕ) :
    (unpackWords w mem a n).length = n := by
  unfold unpackWords
  rw [List.length_take, flatMap_range_wordBits_length, Nat.min_eq_left (le_wordsFor_mul hw n)]

theorem unpackWords_zero (w : ℕ) (mem : ℕ → ℕ) (a : ℕ) : unpackWords w mem a 0 = [] := by
  simp [unpackWords]

theorem unpackWords_getElem {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (a n i : ℕ) (hi : i < n) :
    (unpackWords w mem a n)[i]'(by rw [unpackWords_length hw]; exact hi) =
      (mem (a + i / w)).testBit (i % w) := by
  have hget : (unpackWords w mem a n)[i]'(by rw [unpackWords_length hw]; exact hi) =
      (((List.range (wordsFor w n)).flatMap fun j => wordBits w (mem (a + j))).take n)[i]'(by
        have := le_wordsFor_mul hw n; rw [List.length_take, flatMap_range_wordBits_length]; pm_omega) := rfl
  rw [hget, List.getElem_take]
  exact flatMap_range_wordBits_getElem hw (fun j => mem (a + j)) i (lt_of_lt_of_le hi (le_wordsFor_mul hw n))

theorem unpackWords_congr (w : ℕ) {mem₁ mem₂ : ℕ → ℕ} (a n : ℕ)
    (h : ∀ j < wordsFor w n, mem₁ (a + j) = mem₂ (a + j)) :
    unpackWords w mem₁ a n = unpackWords w mem₂ a n := by
  unfold unpackWords; congr 1
  exact List.flatMap_congr fun j hj => by rw [h j (List.mem_range.1 hj)]

private theorem and_two_pow_eq_ite (x k : ℕ) :
    x &&& 2 ^ k = if x.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hik : k = i
  · subst hik; cases x.testBit k <;> simp
  · split <;> simp [hik]

theorem and_two_pow_div (x k : ℕ) : (x &&& 2 ^ k) / 2 ^ k = if x.testBit k then 1 else 0 := by
  rw [and_two_pow_eq_ite]; split
  · exact Nat.div_self (Nat.two_pow_pos k)
  · simp

theorem and_one_eq_zero_iff (x : ℕ) : (x &&& 1 = 0) ↔ x.testBit 0 = false := by
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, and_two_pow_eq_ite]; cases x.testBit 0 <;> simp

theorem and_two_eq_zero_iff (x : ℕ) : (x &&& 2 = 0) ↔ x.testBit 1 = false := by
  rw [show (2 : ℕ) = 2 ^ 1 from rfl, and_two_pow_eq_ite]; cases x.testBit 1 <;> simp

/-! ## 3. Gadget A: Cap-clamping (`clampCapCode`) and word-block copy (`copyWordsCode`) -/

/-- Clamp register `rCap` to `min (regs rCap) capVal` in 3 instructions (`≤ 3` steps). -/
@[expose] def clampCapCode {r : ℕ} (rCap rTmp : Fin r) (capVal basePC : ℕ) : RAMProgram r :=
  [.const rTmp capVal, .branch (.lt rCap rTmp) (basePC + 3), .copy rCap rTmp]

@[simp] theorem clampCapCode_length {r : ℕ} (rCap rTmp : Fin r) (capVal basePC : ℕ) :
    (clampCapCode rCap rTmp capVal basePC).length = 3 := rfl

theorem clampCapCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (rCap rTmp : Fin r) (capVal basePC : ℕ)
    (hNe : rCap ≠ rTmp) (hFits : Fits w capVal)
    (hProg : ProgAt p basePC (clampCapCode rCap rTmp capVal basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC) (htime : c.time + 3 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 3 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 3 ∧
      c'.data.regs rCap = min (c.data.regs rCap) capVal ∧
      ∀ rg : Fin r, rg ≠ rCap → rg ≠ rTmp → c'.data.regs rg = c.data.regs rg := by
  by_cases hlt : c.data.regs rCap < capVal
  · have hP2 : ProgAt p basePC ([.const rTmp capVal] ++ [.branch (.lt rCap rTmp) (basePC + 3)]) := by
      simpa only [Nat.add_zero] using AutoLinkNativeRamExec.ProgAt.slice (off := 0) (len := 2)
        hProg _ rfl (by simp) fun i hi => by rcases i with _ | _ | _ <;> first | rfl | pm_omega
    refine ⟨_, ramExec_straight_branch_true (is := [.const rTmp capVal]) hP2 hpc ⟨hFits, trivial⟩
      (by simp [AutoLinkNativeRamExec.ramCondProp, straightData, RAMData.set, Function.update_of_ne hNe, hlt])
      (by simp; pm_omega), rfl, rfl, rfl, rfl, by dsimp; pm_omega,
      by simp [straightData, RAMData.set, Function.update_of_ne hNe, Nat.min_eq_left hlt.le],
      fun rg _ hT => by simp [straightData, RAMData.set, Function.update_of_ne hT]⟩
  · refine ⟨_, ramExec_straight hProg hpc
      ⟨hFits, by simp [AutoLinkNativeRamExec.ramCondProp, RAMData.set, Function.update_of_ne hNe, hlt], trivial⟩
      (by simp; pm_omega), rfl, rfl, rfl, rfl, by dsimp [clampCapCode]; pm_omega,
      by simp [clampCapCode, straightData, RAMData.set, Nat.min_eq_right (Nat.le_of_not_lt hlt)],
      fun rg hC hT => by simp [clampCapCode, straightData, RAMData.set, Function.update_of_ne hC, Function.update_of_ne hT]⟩

/-- Pointwise memory result of copying `cnt` words from `src` to `dst`. -/
@[expose] def copyWordsMem (m : ℕ → ℕ) (src dst cnt : ℕ) : ℕ → ℕ :=
  fun x => if dst ≤ x ∧ x < dst + cnt then m (src + (x - dst)) else m x

theorem copyWordsMem_succ (m : ℕ → ℕ) (src dst k : ℕ) :
    Function.update (copyWordsMem m src dst k) (dst + k) (m (src + k)) =
      copyWordsMem m src dst (k + 1) := by
  funext x
  by_cases hx : x = dst + k
  · subst hx; simp [copyWordsMem]
  · rw [Function.update_of_ne hx]; unfold copyWordsMem
    simp only [show (dst ≤ x ∧ x < dst + (k + 1)) ↔ (dst ≤ x ∧ x < dst + k) by pm_omega]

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
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rSrc rDst rCnt rOne rIdx rAddr rVal : Fin r} {basePC : ℕ}
    (hR : CopyWordsRegs rSrc rDst rCnt rOne rIdx rAddr rVal)
    (hProg : ProgAt p basePC (copyWordsCode rSrc rDst rCnt rOne rIdx rAddr rVal basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hOne : r0 rOne = 1)
    (hDisj : r0 rSrc + r0 rCnt ≤ r0 rDst ∨ r0 rDst + r0 rCnt ≤ r0 rSrc)
    (hFitS : Fits w (r0 rSrc + r0 rCnt)) (hFitD : Fits w (r0 rDst + r0 rCnt)) :
    ∀ (rem k : ℕ) (c : RAMCfg r),
      k + rem = r0 rCnt → c.pc = basePC + 1 → c.data.regs rIdx = k →
      c.data.mem = copyWordsMem m0 (r0 rSrc) (r0 rDst) k →
      (∀ rg : Fin r, rg ≠ rIdx → rg ≠ rAddr → rg ≠ rVal → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico (r0 rSrc) (r0 rSrc + r0 rCnt) ∪
        Finset.Ico (r0 rDst) (r0 rDst + r0 rCnt) →
      c.time + (7 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 8 ∧ c'.data.mem = copyWordsMem m0 (r0 rSrc) (r0 rDst) (r0 rCnt) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico (r0 rSrc) (r0 rSrc + r0 rCnt) ∪
          Finset.Ico (r0 rDst) (r0 rDst + r0 rCnt) ∧
        c'.time ≤ c.time + (7 * rem + 1) ∧
        ∀ rg : Fin r, rg ≠ rIdx → rg ≠ rAddr → rg ≠ rVal → c'.data.regs rg = r0 rg
  | 0, k, c, hkrem, hpc, hIdx, hMem, hFrame, hTc, hTime => by
      obtain rfl : k = r0 rCnt := by pm_omega
      exact ⟨_, exec_branch_eq_true c (hpc ▸ hProg 1 (by simp))
        (by rw [hIdx, hFrame rCnt hR.idx_cnt.symm hR.addr_cnt.symm hR.val_cnt.symm]) (by pm_omega),
        rfl, hMem, rfl, hTc, by dsimp; pm_omega, hFrame⟩
  | rem + 1, k, c, hkrem, hpc, hIdx, hMem, hFrame, hTc, hTime => by
      have hSrc := hFrame rSrc hR.idx_src.symm hR.addr_src.symm hR.val_src.symm
      have hDst := hFrame rDst hR.idx_dst.symm hR.addr_dst.symm hR.val_dst.symm
      have hCnt := hFrame rCnt hR.idx_cnt.symm hR.addr_cnt.symm hR.val_cnt.symm
      have hOneC := (hFrame rOne hR.idx_one.symm hR.addr_one.symm hR.val_one.symm).trans hOne
      have hReadSrc : c.data.mem (r0 rSrc + k) = m0 (r0 rSrc + k) := by
        rw [hMem]; unfold copyWordsMem; exact ite_eq_right_iff.2 fun _ => by pm_omega
      let body : RAMProgram r :=
        [ .branch (.eq rIdx rCnt) (basePC + 8), .bin .add rAddr rSrc rIdx, .load rVal rAddr,
          .bin .add rAddr rDst rIdx, .store rAddr rVal, .bin .add rIdx rIdx rOne ]
      have hPB : ProgAt p (basePC + 1) (body ++ [.jump (basePC + 1)]) :=
        AutoLinkNativeRamExec.ProgAt.slice (off := 1) (len := 7) hProg _ rfl (by simp) fun i hi => by
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | pm_omega
      obtain ⟨c₇, hs, hpc₇, hd₇, ht₇, hq₇, htc₇⟩ :=
        ramExec_straight_jump_ex (spec := spec) (w := w) (maxTime := maxTime) (is := body) hPB hpc
          (by
            simp only [body, AutoLinkNativeRamExec.straightOk, AutoLinkNativeRamExec.ramCondProp,
              RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne hR.addr_dst.symm,
              Function.update_of_ne hR.val_dst.symm, Function.update_of_ne hR.idx_addr,
              Function.update_of_ne hR.idx_val, Function.update_of_ne hR.addr_one.symm,
              Function.update_of_ne hR.val_one.symm, hSrc, hDst, hCnt, hIdx, hOneC]
            exact ⟨by pm_omega, by unfold Fits at hFitS ⊢; pm_omega, by unfold Fits at hFitD ⊢; pm_omega,
              by unfold Fits at hFitS ⊢; pm_omega, trivial⟩)
          (by dsimp [body]; pm_omega)
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        copyWordsCode_loop (spec := spec) (w := w) (maxTime := maxTime)
          hR hProg m0 r0 t0 hOne hDisj hFitS hFitD rem (k + 1) c₇ (by pm_omega) hpc₇
          (by rw [hd₇]; simp [body, straightData, RAMData.set, RAMBinOp.eval,
            Function.update_of_ne hR.idx_addr, Function.update_of_ne hR.idx_val,
            Function.update_of_ne hR.addr_one.symm, Function.update_of_ne hR.val_one.symm, hIdx, hOneC])
          (by rw [hd₇]; simp only [body, straightData, RAMData.set, RAMBinOp.eval, Function.update_self,
            Function.update_of_ne hR.addr_dst.symm, Function.update_of_ne hR.val_dst.symm,
            Function.update_of_ne hR.idx_addr, Function.update_of_ne hR.idx_val,
            Function.update_of_ne hR.addr_val.symm, hSrc, hDst, hIdx]
              rw [hReadSrc, hMem, copyWordsMem_succ])
          (fun rg h1 h2 h3 => (hd₇ ▸ straightData_regs_of_not_mem body c.data rg
            (by simp [body, straightWrittenRegs, h1, h2, h3])).trans (hFrame rg h1 h2 h3))
          (fun x hx => by
            rw [htc₇] at hx
            simp only [body, straightTouched, RAMData.set, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne hR.addr_dst.symm, Function.update_of_ne hR.val_dst.symm,
              Function.update_of_ne hR.idx_addr, Function.update_of_ne hR.idx_val,
              hSrc, hDst, hIdx, Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx
            · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩))
            · exact hTc hx)
          (by dsimp [body] at ht₇; pm_omega)
      exact ⟨c', hs.trans hc', hpc', hmem', hq'.trans hq₇, htc', by dsimp [body] at ht₇; pm_omega, hrg'⟩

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
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set rIdx 0) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (hpc ▸ hProg 0 (by simp)) (Nat.two_pow_pos w) (by pm_omega)
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
    copyWordsCode_loop (spec := spec) (w := w) (maxTime := maxTime)
      hR hProg c.data.mem c.data.regs c.touched hOne hDisj hFitS hFitD
      (c.data.regs rCnt) 0 c₁ (Nat.zero_add _) rfl (by simp [c₁, RAMData.set])
      (by funext x; simp [c₁, RAMData.set, copyWordsMem])
      (fun rg h1 _ _ => by simp [c₁, RAMData.set, Function.update_of_ne h1])
      (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [c₁]; pm_omega)
  exact ⟨c', hs0.trans hc', hpc', hmem', hq', htc', by dsimp [c₁] at ht'; pm_omega, hrg'⟩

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
    {x y : Fin r} (hx : x ∈ [rSrcBase, rSrcLen, rDstBase, rZero, rOne, rW])
    (hy : y ∈ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3]) : x ≠ y :=
  fun heq => h.ro_disjoint x hx (heq ▸ hy)

/-- Canonical `21`-instruction bit-slice copy loop starting at `loopPC` (exit at `loopPC + 21`),
shared by `streamAppendCode`, `bitSliceAppendCode`, and `dropPrefixPackCode`. -/
@[expose] def bitCopyLoopCode {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (loopPC : ℕ) : RAMProgram r :=
  let o := loopPC + 1
  [ .branch (.eq rIdx rSrcLen) (loopPC + 21),
    .bin .mod rTmp1 rIdx rW, .bin .shiftLeft rTmp1 rOne rTmp1,
    .bin .div rTmp2 rIdx rW, .bin .add rTmp2 rSrcBase rTmp2, .load rTmp2 rTmp2,
    .bin .and rTmp2 rTmp2 rTmp1, .bin .div rTmp1 rTmp2 rTmp1, .bin .add rIdx rIdx rOne,
    .bin .div rTmp3 rDstLen rW, .bin .add rTmp3 rDstBase rTmp3, .bin .mod rTmp2 rDstLen rW,
    .branch (.eq rTmp2 rZero) (o + 13), .jump (o + 14), .store rTmp3 rZero,
    .bin .shiftLeft rTmp1 rTmp1 rTmp2, .load rTmp2 rTmp3, .bin .or rTmp2 rTmp2 rTmp1,
    .store rTmp3 rTmp2, .bin .add rDstLen rDstLen rOne, .jump loopPC ]

@[simp] theorem bitCopyLoopCode_length {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (loopPC : ℕ) :
    (bitCopyLoopCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3
      loopPC).length = 21 := rfl

/-- Universal execution specification for `bitCopyLoopCode` (`21` instructions, `≤ 21 * rem + 1`
steps): copies bits `startIdx .. r0 rSrcLen - 1` from `(rSrcBase, rSrcLen)` onto packed bit stream
`acc` at `(rDstBase, rDstLen)`. -/
theorem bitCopyLoop_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime loopPC : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r}
    (hw : 0 < w)
    (hR : StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3)
    (hProg : ProgAt p loopPC (bitCopyLoopCode rSrcBase rSrcLen rDstBase rDstLen
      rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 loopPC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ) (startIdx : ℕ) (acc : List Bool)
    (hStartLe : startIdx ≤ r0 rSrcLen)
    (hZero : r0 rZero = 0) (hOne : r0 rOne = 1) (hW : r0 rW = w)
    (hDisj : r0 rSrcBase + wordsFor w (r0 rSrcLen) ≤ r0 rDstBase ∨
      r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx)) ≤ r0 rSrcBase)
    (hFitSLen : Fits w (r0 rSrcLen))
    (hFitSAddr : Fits w (r0 rSrcBase + wordsFor w (r0 rSrcLen)))
    (hFitDLen : Fits w (acc.length + (r0 rSrcLen - startIdx)))
    (hFitDAddr : Fits w (r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx)))) :
    let bs := unpackWords w m0 (r0 rSrcBase) (r0 rSrcLen)
    ∀ (rem idx : ℕ) (c : RAMCfg r),
      startIdx ≤ idx → idx + rem = r0 rSrcLen → c.pc = loopPC →
      c.data.regs rIdx = idx → c.data.regs rDstLen = acc.length + (idx - startIdx) →
      c.data.mem = writeWords m0 (r0 rDstBase)
        (packBits w (acc ++ (bs.drop startIdx).take (idx - startIdx))) →
      (∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) ∪
        Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx))) →
      c.time + (21 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = loopPC + 21 ∧ c'.data.regs rDstLen = acc.length + (r0 rSrcLen - startIdx) ∧
        c'.data.mem = writeWords m0 (r0 rDstBase) (packBits w (acc ++ bs.drop startIdx)) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) ∪
          Finset.Ico (r0 rDstBase)
            (r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx))) ∧
        c'.time ≤ c.time + (21 * rem + 1) ∧
        ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c'.data.regs rg = r0 rg := by
  intro bs
  have hbs_len : bs.length = r0 rSrcLen := unpackWords_length hw m0 (r0 rSrcBase) (r0 rSrcLen)
  have hnd := hR.mut_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hDL_I, hDL_1, hDL_2, hDL_3⟩, ⟨hI_1, hI_2, hI_3⟩, ⟨h1_2, h1_3⟩, h2_3, -⟩ := hnd
  have hDL_I : rDstLen ≠ rIdx := hDL_I; have hI_1 : rIdx ≠ rTmp1 := hI_1
  have h1_3 : rTmp1 ≠ rTmp3 := h1_3; have h2_3 : rTmp2 ≠ rTmp3 := h2_3
  let o := loopPC + 1
  let bH1 : RAMProgram r :=
    [ .branch (.eq rIdx rSrcLen) (loopPC + 21),
      .bin .mod rTmp1 rIdx rW, .bin .shiftLeft rTmp1 rOne rTmp1,
      .bin .div rTmp2 rIdx rW, .bin .add rTmp2 rSrcBase rTmp2, .load rTmp2 rTmp2 ]
  let bH2 : RAMProgram r :=
    [ .bin .and rTmp2 rTmp2 rTmp1, .bin .div rTmp1 rTmp2 rTmp1, .bin .add rIdx rIdx rOne,
      .bin .div rTmp3 rDstLen rW, .bin .add rTmp3 rDstBase rTmp3, .bin .mod rTmp2 rDstLen rW ]
  let bTail : RAMProgram r :=
    [ .bin .shiftLeft rTmp1 rTmp1 rTmp2, .load rTmp2 rTmp3,
      .bin .or rTmp2 rTmp2 rTmp1, .store rTmp3 rTmp2, .bin .add rDstLen rDstLen rOne ]
  have hPH1 : ProgAt p loopPC bH1 := by
    simpa only [Nat.add_zero] using AutoLinkNativeRamExec.ProgAt.slice (off := 0) (len := 6) hProg bH1 rfl (by simp)
      fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | pm_omega
  have hPH2 : ProgAt p (o + 5) bH2 :=
    AutoLinkNativeRamExec.ProgAt.slice (off := 6) (len := 6) hProg bH2 rfl (by simp)
      fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | pm_omega
  have hPTail : ProgAt p (o + 14) (bTail ++ [.jump loopPC]) :=
    AutoLinkNativeRamExec.ProgAt.slice (off := 15) (len := 6) hProg _ rfl (by simp)
      fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | pm_omega
  have h1_lt_pow : 1 < 2 ^ w := Nat.one_lt_two_pow (by pm_omega)
  have hRO_ne := fun {x y} hx hy => hR.ne_of_ro (x := x) (y := y) hx hy
  have n1_O : rOne ≠ rTmp1 := hRO_ne (by simp) (by simp)
  have nO_2 : rOne ≠ rTmp2 := hRO_ne (by simp) (by simp)
  have nW_1 : rW ≠ rTmp1 := hRO_ne (by simp) (by simp)
  have nW_2 : rW ≠ rTmp2 := hRO_ne (by simp) (by simp)
  have nW_3 : rW ≠ rTmp3 := hRO_ne (by simp) (by simp)
  have nW_I : rW ≠ rIdx := hRO_ne (by simp) (by simp)
  have nSB_1 : rSrcBase ≠ rTmp1 := hRO_ne (by simp) (by simp)
  have nSB_2 : rSrcBase ≠ rTmp2 := hRO_ne (by simp) (by simp)
  have nDB_1 : rDstBase ≠ rTmp1 := hRO_ne (by simp) (by simp)
  have nDB_2 : rDstBase ≠ rTmp2 := hRO_ne (by simp) (by simp)
  have nDB_3 : rDstBase ≠ rTmp3 := hRO_ne (by simp) (by simp)
  have nDB_I : rDstBase ≠ rIdx := hRO_ne (by simp) (by simp)
  intro rem; induction rem with
  | zero =>
      intro idx c _ hsum hpc hIdx hDL hMem hFrame hTc hTime
      obtain rfl : idx = r0 rSrcLen := by pm_omega
      rw [List.take_of_length_le (by simp [hbs_len])] at hMem
      exact ⟨_, exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c
        (by rw [hpc]; simpa [bitCopyLoopCode] using hProg 0 (by simp))
        (by rw [hIdx, hFrame rSrcLen (hR.ro_disjoint rSrcLen (by simp))]) (by pm_omega),
        rfl, hDL, hMem, rfl, hTc, by dsimp; pm_omega, hFrame⟩
  | succ rem ih =>
      intro idx c hStIdx hsum hpc hIdx hDL hMem hFrame hTc hTime
      have hidx_lt : idx < r0 rSrcLen := by pm_omega
      have hRO : ∀ x ∈ [rSrcBase, rSrcLen, rDstBase, rZero, rOne, rW], c.data.regs x = r0 x :=
        fun x hx => hFrame x (hR.ro_disjoint x hx)
      have hRO_SB := hRO rSrcBase (by simp); have hRO_SL := hRO rSrcLen (by simp)
      have hRO_DB := hRO rDstBase (by simp); have hRO_Z := (hRO rZero (by simp)).trans hZero
      have hRO_1 := (hRO rOne (by simp)).trans hOne; have hRO_W := (hRO rW (by simp)).trans hW
      have hIdxMod_lt := Nat.mod_lt idx hw
      have hPowMod_lt : 2 ^ (idx % w) < 2 ^ w := Nat.pow_lt_pow_right (by pm_omega) hIdxMod_lt
      have hIdxDiv_lt := wordsFor_gt_div_of_lt hw hidx_lt
      let srcWord := m0 (r0 rSrcBase + idx / w)
      let b : Bool := bs[idx]'(by rw [hbs_len]; exact hidx_lt)
      have hb_eq : srcWord.testBit (idx % w) = b :=
        (unpackWords_getElem hw m0 (r0 rSrcBase) (r0 rSrcLen) idx hidx_lt).symm
      let dLen := acc.length + (idx - startIdx)
      let curAcc := acc ++ (bs.drop startIdx).take (idx - startIdx)
      have hcur_len : curAcc.length = dLen := by
        dsimp [curAcc, dLen]; rw [List.length_append, List.length_take, List.length_drop, hbs_len]; pm_omega
      have hNextAcc : acc ++ (bs.drop startIdx).take (idx + 1 - startIdx) = curAcc ++ [b] := by
        dsimp [curAcc, b]; rw [List.append_assoc]; congr 1
        rw [show idx + 1 - startIdx = (idx - startIdx) + 1 by pm_omega,
          List.take_succ_eq_append_getElem (by rw [List.length_drop, hbs_len]; pm_omega)]
        simp only [List.getElem_drop, show startIdx + (idx - startIdx) = idx by pm_omega]
      have hReadSrc : c.data.mem (r0 rSrcBase + idx / w) = srcWord := by
        rw [hMem]; refine writeWords_out _ _ _ _ ?_
        rw [packBits_length hw]
        have hwf := wordsFor_mono w (show curAcc.length ≤ acc.length + (r0 rSrcLen - startIdx) by pm_omega)
        change r0 rSrcBase + idx / w < r0 rDstBase ∨ r0 rDstBase + wordsFor w curAcc.length ≤ r0 rSrcBase + idx / w
        rcases hDisj with hd | hd
        · left; clear * - hd hIdxDiv_lt; pm_omega
        · right; have := Nat.zero_le (idx / w); clear * - hd hwf this; pm_omega
      have hBitVal : (srcWord &&& (1 <<< (idx % w))) / (1 <<< (idx % w)) = if b then 1 else 0 := by
        rw [Nat.one_shiftLeft, and_two_pow_div, hb_eq]
      have hdDiv_lt : dLen / w < wordsFor w (acc.length + (r0 rSrcLen - startIdx)) :=
        wordsFor_gt_div_of_lt hw (by dsimp [dLen]; pm_omega)
      have hdMod_lt := Nat.mod_lt dLen hw
      let bitN := if b then 1 else 0; let shVal := bitN <<< (dLen % w)
      have hFitShVal : Fits w shVal := by
        unfold Fits; dsimp [shVal, bitN]; cases b
        · simp [Nat.two_pow_pos w]
        · simpa [Nat.one_shiftLeft] using Nat.pow_lt_pow_right (by pm_omega) hdMod_lt
      obtain ⟨c5, hStep1a, hpc5, hd5, ht5, hq5, htc5⟩ :=
        ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bH1) (pc' := o + 5)
          hPH1 hpc rfl
          (by
            simp only [bH1, AutoLinkNativeRamExec.straightOk, AutoLinkNativeRamExec.ramCondProp,
              RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne n1_O,
              Function.update_of_ne hI_1, Function.update_of_ne nW_1, Function.update_of_ne nSB_1,
              Function.update_of_ne nSB_2, hIdx, hRO_SL, hRO_W, hRO_1, hRO_SB]
            exact ⟨by pm_omega, lt_of_lt_of_le hIdxMod_lt Nat.lt_two_pow_self.le,
              by unfold Fits; simpa [Nat.one_shiftLeft] using hPowMod_lt,
              by unfold Fits at hFitSLen ⊢; have := Nat.div_le_self idx w; pm_omega,
              by unfold Fits at hFitSAddr ⊢; pm_omega, trivial⟩)
          (by dsimp [bH1]; pm_omega)
      have h5_fr : ∀ rg, rg ≠ rTmp1 → rg ≠ rTmp2 → c5.data.regs rg = c.data.regs rg := fun rg h1 h2 =>
        hd5 ▸ straightData_regs_of_not_mem bH1 c.data rg (by simp [bH1, straightWrittenRegs, h1, h2])
      have h5_T1 : c5.data.regs rTmp1 = 1 <<< (idx % w) := by
        rw [hd5]; simp [bH1, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne h1_2,
          Function.update_of_ne n1_O, hIdx, hRO_W, hRO_1]
      have h5_T2 : c5.data.regs rTmp2 = srcWord := by
        rw [hd5]; simp [bH1, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hI_1,
          Function.update_of_ne nW_1, Function.update_of_ne nSB_1, Function.update_of_ne nSB_2,
          hIdx, hRO_W, hRO_SB, hReadSrc]
      have h5_I := (h5_fr rIdx hI_1 hI_2).trans hIdx; have h5_O := (h5_fr rOne n1_O nO_2).trans hRO_1
      have h5_W := (h5_fr rW nW_1 nW_2).trans hRO_W; have h5_DL := (h5_fr rDstLen hDL_1 hDL_2).trans hDL
      have h5_DB := (h5_fr rDstBase nDB_1 nDB_2).trans hRO_DB
      obtain ⟨c11, hStep1b, hpc11, hd11, ht11, hq11, htc11⟩ :=
        ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bH2) (pc' := o + 11)
          hPH2 hpc5 rfl
          (by
            simp only [bH2, AutoLinkNativeRamExec.straightOk, RAMData.set, RAMBinOp.eval,
              Function.update_self, Function.update_of_ne h1_2, Function.update_of_ne hI_1,
              Function.update_of_ne hI_2, Function.update_of_ne n1_O, Function.update_of_ne nO_2,
              Function.update_of_ne hDL_I, Function.update_of_ne hDL_1, Function.update_of_ne hDL_2,
              Function.update_of_ne hDL_3, Function.update_of_ne nW_I, Function.update_of_ne nW_1,
              Function.update_of_ne nW_2, Function.update_of_ne nW_3, Function.update_of_ne nDB_I,
              Function.update_of_ne nDB_1, Function.update_of_ne nDB_2, Function.update_of_ne nDB_3,
              h5_T1, h5_T2, h5_I, h5_O, h5_W, h5_DL, h5_DB, hBitVal]
            exact ⟨by unfold Fits; rw [Nat.one_shiftLeft]; exact lt_of_le_of_lt Nat.and_le_right hPowMod_lt,
              by unfold Fits; cases b <;> simp [h1_lt_pow, Nat.two_pow_pos w],
              by unfold Fits at hFitSLen ⊢; clear * - hFitSLen hsum; pm_omega,
              by unfold Fits at hFitDLen ⊢; have hdv := Nat.div_le_self dLen w; dsimp [dLen] at hdv ⊢; clear * - hFitDLen hdv hStIdx hsum; pm_omega,
              by unfold Fits at hFitDAddr ⊢; dsimp [dLen] at hdDiv_lt ⊢; clear * - hFitDAddr hdDiv_lt; pm_omega,
              lt_of_lt_of_le hdMod_lt Nat.lt_two_pow_self.le, trivial⟩)
          (by dsimp [bH2] at *; dsimp [bH1] at ht5; clear * - ht5 hTime; pm_omega)
      have h11_mem : c11.data.mem = c.data.mem := by
        rw [hd11, straightData_mem_of_no_store bH2 c5.data rfl, hd5, straightData_mem_of_no_store bH1 c.data rfl]
      have h11_tc : c11.touched = insert (r0 rSrcBase + idx / w) c.touched := by
        rw [htc11, show straightTouched bH2 c5.data c5.touched = c5.touched from rfl, htc5]
        simp only [bH1, straightTouched, RAMData.set, RAMBinOp.eval, Function.update_self,
          Function.update_of_ne hI_1, Function.update_of_ne nW_1, Function.update_of_ne nSB_1,
          Function.update_of_ne nSB_2, hIdx, hRO_W, hRO_SB]
      have h11_T1 : c11.data.regs rTmp1 = bitN := by
        rw [hd11]; simp [bH2, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne h1_2,
          Function.update_of_ne h1_3, Function.update_of_ne hI_1.symm, h5_T1, h5_T2, hBitVal, bitN]
      have h11_T2 : c11.data.regs rTmp2 = dLen % w := by
        rw [hd11]; simp [bH2, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hDL_I,
          Function.update_of_ne hDL_1, Function.update_of_ne hDL_2, Function.update_of_ne hDL_3,
          Function.update_of_ne nW_I, Function.update_of_ne nW_1, Function.update_of_ne nW_2,
          Function.update_of_ne nW_3, h5_W, h5_DL, dLen]
      have h11_T3 : c11.data.regs rTmp3 = r0 rDstBase + dLen / w := by
        rw [hd11]; simp [bH2, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne h2_3.symm,
          Function.update_of_ne hDL_I, Function.update_of_ne hDL_1, Function.update_of_ne hDL_2,
          Function.update_of_ne nW_I, Function.update_of_ne nW_1, Function.update_of_ne nW_2,
          Function.update_of_ne nDB_I, Function.update_of_ne nDB_1, Function.update_of_ne nDB_2,
          Function.update_of_ne nDB_3, h5_DB, h5_W, h5_DL, dLen]
      have h11_Idx : c11.data.regs rIdx = idx + 1 := by
        rw [hd11]; simp [bH2, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hI_2,
          Function.update_of_ne hI_3, Function.update_of_ne hI_1, Function.update_of_ne n1_O,
          Function.update_of_ne nO_2, h5_I, h5_O]
      have h11_fr : ∀ rg, rg ∉ [rIdx, rTmp1, rTmp2, rTmp3] → c11.data.regs rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hd11 ▸ straightData_regs_of_not_mem bH2 c5.data rg
          (by simp [bH2, straightWrittenRegs, hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2])).trans (h5_fr rg hrg.2.1 hrg.2.2.1)
      have h11_Z := (h11_fr rZero (fun hm => hR.ro_disjoint rZero (by simp) (List.mem_cons_of_mem _ hm))).trans hRO_Z
      have h11_O := (h11_fr rOne (fun hm => hR.ro_disjoint rOne (by simp) (List.mem_cons_of_mem _ hm))).trans hRO_1
      have h11_DL := (h11_fr rDstLen (by simp [hDL_I, hDL_1, hDL_2, hDL_3])).trans hDL
      have ht11' : c11.time = c.time + 12 := by
        have h5 : c5.time = c.time + 6 := by dsimp [bH1] at ht5; exact ht5
        have h11 : c11.time = c5.time + 6 := by dsimp [bH2] at ht11; exact ht11
        clear * - h5 h11; pm_omega
      let newW := bitsToNat (tailBits w curAcc ++ [b])
      have hBranch14 : ∃ c14 : RAMCfg r,
          ramExec (spec := spec) w p maxTime c11 = ramExec (spec := spec) w p maxTime c14 ∧
          c14.pc = o + 14 ∧ c14.data.regs = c11.data.regs ∧ c14.queries = c.queries ∧
          c14.time = c.time + 14 ∧ c14.touched ⊆ insert (r0 rDstBase + dLen / w) c11.touched ∧
          c14.data.mem (r0 rDstBase + dLen / w) ||| shVal = newW ∧
          Function.update c14.data.mem (r0 rDstBase + dLen / w) newW =
            writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) := by
        by_cases hmod0 : dLen % w = 0
        · let c13 := RAMCfg.mk (o + 13) c11.data (c11.time + 1) c11.queries c11.touched
          have hb1 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c11
            (by rw [hpc11]; simpa [bitCopyLoopCode, o, Nat.add_assoc] using hProg 12 (by simp))
            (by rw [h11_T2, h11_Z, hmod0]) (by pm_omega)
          have hb2 := exec_store (spec := spec) (w := w) (maxTime := maxTime) c13
            (by simpa [c13, bitCopyLoopCode, o, Nat.add_assoc] using hProg 14 (by simp)) h11_T3 h11_Z (by dsimp [c13]; clear * - ht11' hTime; pm_omega)
          refine ⟨_, hb1.trans hb2, rfl, rfl, hq11.trans hq5, by dsimp [c13]; rw [ht11'], le_rfl, ?_, ?_⟩
          · dsimp [c13, shVal, bitN, newW]; rw [Function.update_self, tailBits_nil (hcur_len.symm ▸ hmod0), hmod0]
            cases b <;> simp [bitsToNat]
          · dsimp [c13, newW]; rw [Function.update_idem, h11_mem, hMem, ← hcur_len, writeWords_packBits_snoc hw]
        · let c12 := RAMCfg.mk (o + 12) c11.data (c11.time + 1) c11.queries c11.touched
          have hb1 : ramExec (spec := spec) w p maxTime c11 = ramExec (spec := spec) w p maxTime c12 := by
            simpa [c12, hpc11, o, Nat.add_assoc] using exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c11
              (by rw [hpc11]; simpa [bitCopyLoopCode, o, Nat.add_assoc] using hProg 12 (by simp))
              (by rw [h11_T2, h11_Z]; exact hmod0) (by pm_omega)
          have hb2 := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c12
            (by simpa [c12, bitCopyLoopCode, o, Nat.add_assoc] using hProg 13 (by simp)) (by dsimp [c12]; clear * - ht11' hTime; pm_omega)
          refine ⟨_, hb1.trans hb2, rfl, rfl, hq11.trans hq5, by dsimp [c12]; rw [ht11'], Finset.subset_insert _ _, ?_, ?_⟩
          · dsimp [c12, shVal, bitN, newW]
            rw [h11_mem, hMem, ← hcur_len, tail_word_writeWords hw m0 (r0 rDstBase) curAcc (hcur_len.symm ▸ hmod0),
              bitsToNat_append_single, tailBits_length]
          · dsimp [c12, newW]; rw [h11_mem, hMem, ← hcur_len, writeWords_packBits_snoc hw]
      obtain ⟨c14, hs14, hpc14, hregs14, hq14, ht14, htc14, hOrWord, hUpdMem⟩ := hBranch14
      obtain ⟨c20, hStep4, hpc20, hd20, ht20, hq20, htc20⟩ :=
        ramExec_straight_jump_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bTail) hPTail hpc14
          (by
            simp only [bTail, AutoLinkNativeRamExec.straightOk, RAMData.set, RAMBinOp.eval,
              Function.update_self, Function.update_of_ne h1_3.symm, Function.update_of_ne h1_2,
              Function.update_of_ne hDL_2, Function.update_of_ne hDL_1, Function.update_of_ne nO_2,
              Function.update_of_ne n1_O, hregs14, h11_T1, h11_T2, h11_T3, h11_DL, h11_O]
            exact ⟨hFitShVal, by rw [show _ ||| shVal = newW from hOrWord]; exact tail_word_lt hw curAcc b,
              by unfold Fits at hFitDLen ⊢; clear * - hFitDLen hStIdx hsum; pm_omega, trivial⟩)
          (by dsimp [bTail]; clear * - ht14 hTime; pm_omega)
      obtain ⟨c_end, hsEnd, hpcE, hDLE, hMemE, hqE, hTcE, htE, hFrE⟩ :=
        ih (idx + 1) c20 (by pm_omega) (by pm_omega) hpc20
          (by rw [hd20, straightData_regs_of_not_mem bTail c14.data rIdx
                (by simp [bTail, straightWrittenRegs, hDL_I.symm, hI_1, hI_2]), hregs14, h11_Idx])
          (by rw [hd20]; simp only [bTail, straightData, RAMData.set, RAMBinOp.eval, Function.update_self,
                Function.update_of_ne hDL_2, Function.update_of_ne hDL_1, Function.update_of_ne nO_2,
                Function.update_of_ne n1_O, hregs14, h11_DL, h11_O]; pm_omega)
          (by rw [hNextAcc, hd20]; simp only [bTail, straightData, RAMData.set, RAMBinOp.eval, Function.update_self,
                Function.update_of_ne h1_3.symm, Function.update_of_ne h1_2, Function.update_of_ne h2_3.symm,
                hregs14, h11_T1, h11_T2, h11_T3]
              rw [show c14.data.mem (r0 rDstBase + dLen / w) ||| shVal = newW from hOrWord, hUpdMem])
          (fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            rw [hd20, straightData_regs_of_not_mem bTail c14.data rg
              (by simp [bTail, straightWrittenRegs, hrg.1, hrg.2.2.1, hrg.2.2.2.1]), hregs14,
              h11_fr rg (by simp [hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2])]
            exact hFrame rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2]))
          (fun x hx => by
            rw [htc20] at hx
            simp only [bTail, straightTouched, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne h1_3.symm, Function.update_of_ne h2_3.symm, hregs14, h11_T3,
              Finset.insert_idem, Finset.mem_insert] at hx
            have hDstMem := Finset.mem_Ico.2 ⟨Nat.le_add_right (r0 rDstBase) (dLen / w), Nat.add_lt_add_left hdDiv_lt _⟩
            rcases hx with rfl | hx14
            · exact Finset.mem_union_right _ hDstMem
            · rcases Finset.mem_insert.1 (htc14 hx14) with rfl | hx11
              · exact Finset.mem_union_right _ hDstMem
              · rcases Finset.mem_insert.1 (h11_tc ▸ hx11) with rfl | hxc
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hIdxDiv_lt _⟩))
                · exact hTc hxc)
          (by dsimp [bTail] at ht20; pm_omega)
      exact ⟨c_end, hStep1a.trans (hStep1b.trans (hs14.trans (hStep4.trans hsEnd))),
        hpcE, hDLE, hMemE, hqE.trans (hq20.trans hq14), hTcE, by dsimp [bTail] at ht20; pm_omega, hFrE⟩

theorem streamAppendCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r}
    {basePC : ℕ}
    (hw : 0 < w)
    (hR : StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3)
    (hProg : ProgAt p basePC (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen
      rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 basePC))
    (m0 : ℕ → ℕ) (acc : List Bool) (c : RAMCfg r) (hpc : c.pc = basePC)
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
      c'.pc = basePC + 22 ∧ c'.data.regs rDstLen = acc.length + c.data.regs rSrcLen ∧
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
    rw [hMem]; refine unpackWords_congr w _ _ fun j hj => writeWords_out _ _ _ _ ?_
    rw [packBits_length hw]; have := wordsFor_mono w (Nat.le_add_right acc.length (c.data.regs rSrcLen)); pm_omega
  dsimp only; rw [hbs_eq]
  have hDL_I : rDstLen ≠ rIdx := by
    have hnd := hR.mut_distinct; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
  obtain ⟨hp0, hPLoop⟩ := AutoLinkNativeRamExec.ProgAt.cons_split (show ProgAt p basePC
    (.const rIdx 0 :: bitCopyLoopCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW
      rIdx rTmp1 rTmp2 rTmp3 (basePC + 1)) from hProg)
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set rIdx 0) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (hpc ▸ hp0) (Nat.two_pow_pos w) (by pm_omega)
  obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
    bitCopyLoop_exec (spec := spec) (w := w) (maxTime := maxTime) hw hR hPLoop
      m0 c.data.regs c.touched 0 acc (Nat.zero_le _) hZero hOne hW
      (by simpa using hDisj) hFitSLen hFitSAddr (by simpa using hFitDLen) (by simpa using hFitDAddr)
      (c.data.regs rSrcLen) 0 c₁ le_rfl (Nat.zero_add _) rfl (by simp [c₁, RAMData.set])
      (by simp [c₁, RAMData.set, Function.update_of_ne hDL_I, hDstLen])
      (by simpa [c₁, RAMData.set] using hMem)
      (fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; simp [c₁, RAMData.set, Function.update_of_ne hrg.2.1])
      (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [c₁]; pm_omega)
  exact ⟨c', hs0.trans hc', by pm_omega, by simpa using hdl', by simpa using hmem', hq',
    by simpa using htc', by dsimp [c₁] at ht'; pm_omega, hrg'⟩

private theorem streamAppendRegs_sys {r_R r_A : ℕ}
    {rSrcBase rSrcLen rDstBase rDstLen : Fin (linkRegs r_R r_A)}
    (hDL : rDstLen ∉ ([regCur, regTmp1, regTmp2, regTmp3, regZero, regOne, regW] : List _))
    (hRO : ∀ x ∈ ([rSrcBase, rSrcLen, rDstBase] : List _),
      x ∉ ([rDstLen, regCur, regTmp1, regTmp2, regTmp3] : List _)) :
    StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hDL
  refine ⟨by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
             exact ⟨⟨hDL.1, hDL.2.1, hDL.2.2.1, hDL.2.2.2.1⟩, by simp [sysReg, Fin.ext_iff]⟩, fun x hx hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hm
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hRO x (by simp) (by simpa using hm)
  · exact hRO x (by simp) (by simpa using hm)
  · exact hRO x (by simp) (by simpa using hm)
  · rcases hm with h | h | h | h | h
    · exact hDL.2.2.2.2.1 h.symm
    all_goals exact sysReg_ne (by decide) h
  · rcases hm with h | h | h | h | h
    · exact hDL.2.2.2.2.2.1 h.symm
    all_goals exact sysReg_ne (by decide) h
  · rcases hm with h | h | h | h | h
    · exact hDL.2.2.2.2.2.2 h.symm
    all_goals exact sysReg_ne (by decide) h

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
  let pre3 : RAMProgram (linkRegs r_R r_A) :=
    [.store regBank rSrcLen, .bin .add regSrcB regBank regOne, .const regOutLen 0]
  let m1 := Function.update c.data.mem (c.data.regs regBank) (c.data.regs rSrcLen)
  obtain ⟨c₃, hs0, hpc3, hd3, ht3, hq3, htc3⟩ :=
    ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) (is := pre3) (pc' := basePC + 3)
      hPre hpc rfl
      ⟨by dsimp [RAMBinOp.eval]; rw [hOne]; unfold Fits at hFitBank ⊢; pm_omega, Nat.two_pow_pos w, trivial⟩
      (by dsimp [pre3]; pm_omega)
  have hSAR : StreamAppendRegs rSrcBase rSrcLen regSrcB regOutLen regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 :=
    streamAppendRegs_sys (by simp [sysReg, Fin.ext_iff]) fun x hx hm => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hSrcNotMut _ (List.mem_cons_of_mem _ hm)).1 rfl
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact (hSrcNotMut _ (List.mem_cons_of_mem _ hm)).2 rfl
        · rw [List.mem_singleton.1 hx] at hm; simp [sysReg, Fin.ext_iff] at hm
  have hc3_fr : ∀ rg, rg ≠ regSrcB → rg ≠ regOutLen → c₃.data.regs rg = c.data.regs rg := fun rg h1 h2 =>
    hd3 ▸ straightData_regs_of_not_mem pre3 c.data rg (by simp [pre3, straightWrittenRegs, h1, h2])
  have hSB3 := hc3_fr _ (hSrcNotMut regSrcB (by simp)).1 (hSrcNotMut regOutLen (by simp)).1
  have hSL3 := hc3_fr _ (hSrcNotMut regSrcB (by simp)).2 (hSrcNotMut regOutLen (by simp)).2
  have hDstB3 : c₃.data.regs regSrcB = c.data.regs regBank + 1 := by
    rw [hd3]; simp [pre3, straightData, RAMData.set, RAMBinOp.eval, upd_sys_apply, hOne]
  have hbs3 : unpackWords w c₃.data.mem (c₃.data.regs rSrcBase) (c₃.data.regs rSrcLen) =
      unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen) := by
    rw [hSB3, hSL3]; refine unpackWords_congr w _ _ fun j hj => ?_
    rw [hd3]; exact Function.update_of_ne (by rcases hDisj with hd | hd <;> pm_omega) _ _
  obtain ⟨c', hc', hpc', _, hmem', hq', htc', ht', hrg'⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      hw hSAR (by simpa using hApp) m1 [] c₃ hpc3
      ((hc3_fr _ (by npr_ne) (by npr_ne)).trans hZero) ((hc3_fr _ (by npr_ne) (by npr_ne)).trans hOne)
      ((hc3_fr _ (by npr_ne) (by npr_ne)).trans hW) (by rw [hd3]; simp [pre3, straightData, RAMData.set])
      (by rw [hd3]; simp [pre3, m1, straightData, RAMData.set, packBits_nil, writeWords_nil])
      (by rw [hSB3, hSL3, hDstB3]; simp only [List.length_nil, Nat.zero_add]; rcases hDisj with hd | hd <;> [left; right] <;> pm_omega)
      (hSL3.symm ▸ hFitSLen) (by rw [hSB3, hSL3]; exact hFitSAddr)
      (by rw [hSL3]; simpa using hFitSLen) (by rw [hDstB3, hSL3]; simpa using hFitBank)
      (by rw [hSL3]; dsimp [pre3] at ht3; pm_omega)
  dsimp only
  have hbs_len := unpackWords_length hw c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen)
  refine ⟨c', hs0.trans hc', by pm_omega, ?_, hq'.trans hq3, ?_, by rw [hSL3] at ht'; dsimp [pre3] at ht3; pm_omega, fun rg hrg => ?_⟩
  · rw [hmem', hbs3, List.nil_append, hDstB3]; dsimp only [m1]; rw [← writeWords_cons]; congr 2; exact hbs_len.symm
  · rw [hSB3, hSL3, hDstB3, htc3] at htc'; simpa [pre3, straightTouched] using htc'
  · rw [hrg' rg (fun hm => hrg (List.mem_cons_of_mem _ hm))]
    simp only [List.mem_cons, not_or] at hrg; exact hc3_fr rg hrg.1 hrg.2.1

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
    simpa [c₀, hpc] using exec_const (spec := spec) c (hpc ▸ hP0 0 (by simp)) (Nat.two_pow_pos w) (by pm_omega)
  have hc0_eq : ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regSrcB → c₀.data.regs rg = c.data.regs rg :=
    fun rg h => by simp [c₀, RAMData.set, Function.update_of_ne h]
  have hSAR1 : StreamAppendRegs (r := linkRegs r_R r_A)
      regStage regALen regAOut regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
    streamAppendRegs_sys (by simp [sysReg, Fin.ext_iff]) (by simp [sysReg, Fin.ext_iff]; pm_omega)
  have hSAR2 : StreamAppendRegs (r := linkRegs r_R r_A)
      regOutPtr regOutLen regAOut regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
    streamAppendRegs_sys (by simp [sysReg, Fin.ext_iff]) (by simp [sysReg, Fin.ext_iff]; pm_omega)
  have hSt0 := hc0_eq regStage (by npr_ne); have hAL0 := hc0_eq regALen (by npr_ne); have hAO0 := hc0_eq regAOut (by npr_ne)
  obtain ⟨c₁, hs1, hpc1, hdl1, hmem1, hq1, htc1, ht1, hrg1⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      hw hSAR1 (by simpa using hP1) c.data.mem [] c₀ rfl
      ((hc0_eq _ (by npr_ne)).trans hZero) ((hc0_eq _ (by npr_ne)).trans hOne) ((hc0_eq _ (by npr_ne)).trans hW)
      (by simp [c₀, RAMData.set]) (by simp [c₀, RAMData.set, packBits_nil, writeWords_nil])
      (by rw [hSt0, hAL0, hAO0]; simpa using hDisjQ) (hAL0.symm ▸ hFitQLen)
      (by rw [hSt0, hAL0]; exact hFitQAddr) (by rw [hAL0]; simpa using hFitQLen)
      (by rw [hAO0, hAL0]; simp only [List.length_nil, Nat.zero_add]; unfold Fits at hFitTotAddr ⊢
          have := wordsFor_mono w (Nat.le_add_right (c.data.regs regALen) (c.data.regs regOutLen)); pm_omega)
      (by rw [hAL0]; dsimp [c₀]; pm_omega)
  let qBits := unpackWords w c.data.mem (c.data.regs regStage) (c.data.regs regALen)
  have hqBits_len := unpackWords_length hw c.data.mem (c.data.regs regStage) (c.data.regs regALen)
  have hReg1 : ∀ rg : Fin (linkRegs r_R r_A),
      rg ∉ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) → c₁.data.regs rg = c.data.regs rg :=
    fun rg hrg => (hrg1 rg hrg).trans (hc0_eq rg (by simp only [List.mem_cons, not_or] at hrg; exact hrg.1))
  have hAOut1 := hReg1 regAOut (by simp [sysReg, Fin.ext_iff])
  have hOPtr1 := hReg1 regOutPtr (by simp [sysReg, Fin.ext_iff])
  have hOLen1 := hReg1 regOutLen (by simp [sysReg, Fin.ext_iff])
  have hMem1 : c₁.data.mem = writeWords c.data.mem (c₁.data.regs regAOut) (packBits w qBits) := by
    rw [hAOut1]; rw [hSt0, hAL0, hAO0, List.nil_append] at hmem1; exact hmem1
  have hOutEq : unpackWords w c₁.data.mem (c₁.data.regs regOutPtr) (c₁.data.regs regOutLen) =
      unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) := by
    rw [hOPtr1, hOLen1, hMem1, hAOut1]
    refine unpackWords_congr w _ _ fun j hj => writeWords_out _ _ _ _ ?_
    rw [packBits_length hw, hqBits_len]
    have := wordsFor_mono w (Nat.le_add_right (c.data.regs regALen) (c.data.regs regOutLen))
    rcases hDisjO with hd | hd <;> [left; right] <;> pm_omega
  obtain ⟨c₂, hs2, hpc2, hdl2, hmem2, hq2, htc2, ht2, hrg2⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      hw hSAR2 (by simpa using hP2) c.data.mem qBits c₁ hpc1
      ((hReg1 regZero (by simp [sysReg, Fin.ext_iff])).trans hZero)
      ((hReg1 regOne (by simp [sysReg, Fin.ext_iff])).trans hOne)
      ((hReg1 regW (by simp [sysReg, Fin.ext_iff])).trans hW)
      (by rw [hqBits_len]; simpa [hAL0] using hdl1) hMem1
      (by rw [hOPtr1, hOLen1, hAOut1, hqBits_len]; exact hDisjO) (hOLen1.symm ▸ hFitOLen)
      (by rw [hOPtr1, hOLen1]; exact hFitOAddr) (by rw [hqBits_len, hOLen1]; exact hFitTotLen)
      (by rw [hAOut1, hqBits_len, hOLen1]; exact hFitTotAddr)
      (by rw [hAL0] at ht1; dsimp [c₀] at ht1; rw [hOLen1]; pm_omega)
  dsimp only
  have hout_len := unpackWords_length hw c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
  refine ⟨c₂, hs0.trans (hs1.trans hs2), by dsimp [c₀] at hpc2; exact hpc2, by rw [hdl2, hOLen1, List.length_append, hout_len],
    by rw [hmem2, hAOut1, hOutEq], hq2.trans hq1, fun x hx => ?_,
    by rw [hAL0] at ht1; dsimp [c₀] at ht1; rw [hOLen1] at ht2; pm_omega,
    fun rg hrg => (hrg2 rg hrg).trans (hReg1 rg hrg)⟩
  have hx' := htc2 hx; rw [hOPtr1, hOLen1, hAOut1, hqBits_len] at hx'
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
  unfold Fits; have := Nat.two_pow_pos w; pm_omega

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
      rw [natToBits]; simp only [List.length_cons, Nat.pow_succ]
      have := lt_two_pow_natToBits_length ((n + 1) / 2); pm_omega

theorem natFieldBits_add_le (a b : ℕ) :
    natFieldBits (a + b) ≤ natFieldBits a + natFieldBits b := by
  have ha := lt_two_pow_natToBits_length a; have hb := lt_two_pow_natToBits_length b
  have h1 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_right (natToBits a).length (natToBits b).length)
  have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left (natToBits b).length (natToBits a).length)
  have hle := natFieldBits_le_of_lt_pow (n := a + b) (k := (natToBits a).length + (natToBits b).length + 1)
    (by rw [Nat.pow_succ]; pm_omega)
  unfold natFieldBits at hle ⊢; pm_omega

theorem natFieldBits_sysReg_le {r_R r_A k : ℕ} (hk : k < 22) :
    natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 12 :=
  natFieldBits_le_of_lt_pow (k := 5) (by change k < 2 ^ 5; pm_omega)

theorem natFieldBits_fR_le {r_R r_A : ℕ} (i : Fin r_R) :
    natFieldBits (fR (r_A := r_A) i).val ≤ 12 + natFieldBits i.val := by
  have h22 : natFieldBits 22 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have := natFieldBits_add_le 22 i.val; change natFieldBits (22 + i.val) ≤ _; pm_omega

theorem natFieldBits_fA_le {r_R r_A : ℕ} (j : Fin r_A) :
    natFieldBits (fA (r_R := r_R) j).val ≤ 12 + natFieldBits r_R + natFieldBits j.val := by
  have h22 : natFieldBits 22 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have := natFieldBits_add_le (22 + r_R) j.val; have := natFieldBits_add_le 22 r_R
  change natFieldBits (22 + r_R + j.val) ≤ _; pm_omega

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
    simp [capReg, regCap0, regCap1, regCap2, regCap3, sysReg, Fin.ext_iff] at h ⊢ <;> pm_omega

theorem capReg_ne_fR {r_R r_A : ℕ} (j : Fin 4) (i : Fin r_R) :
    capReg (r_A := r_A) j ≠ fR i := by
  rcases j with ⟨_ | _ | _ | _, _⟩ <;> exact sysReg_ne_fR _ (by decide) i

theorem capReg_ne_fA {r_R r_A : ℕ} (j : Fin 4) (k : Fin r_A) :
    capReg (r_R := r_R) j ≠ fA k := by
  rcases j with ⟨_ | _ | _ | _, _⟩ <;> exact sysReg_ne_fA _ (by decide) k

private theorem capReg_ne_sys_of {r_R r_A : ℕ} (j : Fin 4) {k : ℕ} {hk : k < 22}
    (h : k < 6 ∨ 10 ≤ k) :
    capReg (r_R := r_R) (r_A := r_A) j ≠ sysReg k hk := by
  fin_cases j <;> exact sysReg_ne (ha := by decide) (by pm_omega)

theorem capReg_ne_sys {r_R r_A : ℕ} (j : Fin 4) {k : ℕ} {hk : k < 22}
    (h6 : k ≠ 6) (h7 : k ≠ 7) (h8 : k ≠ 8) (h9 : k ≠ 9) :
    capReg (r_R := r_R) (r_A := r_A) j ≠ sysReg k hk :=
  capReg_ne_sys_of j (by pm_omega)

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

private theorem not_succ_lt_one {n : ℕ} (h : n + 1 < 1) : False :=
  Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h)
private theorem not_succ2_lt_two {n : ℕ} (h : n + 1 + 1 < 2) : False :=
  not_succ_lt_one (Nat.lt_of_succ_lt_succ h)
private theorem not_succ3_lt_three {n : ℕ} (h : n + 1 + 1 + 1 < 3) : False :=
  not_succ2_lt_two (Nat.lt_of_succ_lt_succ h)
private theorem not_succ4_lt_four {n : ℕ} (h : n + 1 + 1 + 1 + 1 < 4) : False :=
  not_succ3_lt_three (Nat.lt_of_succ_lt_succ h)

private def leafBitOwner (mode : CapMode) (b0 b1 : Bool) : Option ℕ :=
  match mode, b0, b1 with
  | .one, _, _ => some 0
  | .twoSum, false, _ => some 0
  | .twoSum, true, _ => some 1
  | .threeRightSum, false, _ => some 0
  | .threeRightSum, true, false => some 1
  | .threeRightSum, true, true => some 2
  | .fourSum2, false, false => some 0
  | .fourSum2, false, true => some 1
  | .fourSum2, true, false => some 2
  | .fourSum2, true, true => some 3
  | .uncapped, _, _ => none

private theorem leafBitTag_owner {mode : CapMode} {j : Fin 4} {w0 : ℕ}
    (h : leafBitTag mode j w0) :
    leafBitOwner mode (w0.testBit 0) (w0.testBit 1) = some j.val := by
  cases mode with
  | uncapped => exact False.elim h
  | one =>
      rcases j with ⟨_ | _, hj⟩
      · rfl
      · exact False.elim h
  | twoSum =>
      rcases j with ⟨_ | _ | _, hj⟩
      · dsimp only [leafBitTag] at h; rw [h]; rfl
      · dsimp only [leafBitTag] at h; rw [h]; rfl
      · exact False.elim h
  | threeRightSum =>
      rcases j with ⟨_ | _ | _ | _, hj⟩
      · dsimp only [leafBitTag] at h; rw [h]; rfl
      · dsimp only [leafBitTag] at h; rw [h.1, h.2]; rfl
      · dsimp only [leafBitTag] at h; rw [h.1, h.2]; rfl
      · exact False.elim h
  | fourSum2 =>
      rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · dsimp only [leafBitTag] at h; rw [h.1, h.2]; rfl
      · dsimp only [leafBitTag] at h; rw [h.1, h.2]; rfl
      · dsimp only [leafBitTag] at h; rw [h.1, h.2]; rfl
      · dsimp only [leafBitTag] at h; rw [h.1, h.2]; rfl
      · exact False.elim (not_succ4_lt_four hj)

theorem leafBitTag_disjoint {mode : CapMode} {j₁ j₂ : Fin 4} {w0 : ℕ}
    (hne : j₁ ≠ j₂) (h1 : leafBitTag mode j₁ w0) (h2 : leafBitTag mode j₂ w0) : False :=
  hne (Fin.ext (Option.some.inj ((leafBitTag_owner h1).symm.trans (leafBitTag_owner h2))))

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
  · cases b0 <;> (
      simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨v, _⟩, hv, hEq⟩ := h; injection hEq with h1 h2; subst h1; subst h2; exact ⟨rest, rfl, hv⟩)

private theorem unpackWords_bit0_of_cons {w : ℕ} (hw : 1 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ}
    {b0 : Bool} {rest : List Bool} (h : unpackWords w mem addr len = b0 :: rest) :
    (mem addr).testBit 0 = b0 := by
  have hlen : 1 ≤ len := by have := congrArg List.length h; rw [unpackWords_length hw] at this; simp at this; pm_omega
  have hget := unpackWords_getElem hw mem addr len 0 hlen
  have h0 : (unpackWords w mem addr len)[0]'(by rw [unpackWords_length hw]; exact hlen) = b0 := by simp [h]
  simpa [h0] using hget.symm

private theorem unpackWords_bit1_of_cons2 {w : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ}
    {b0 b1 : Bool} {rest : List Bool} (h : unpackWords w mem addr len = b0 :: b1 :: rest) :
    (mem addr).testBit 0 = b0 ∧ (mem addr).testBit 1 = b1 := by
  have hlen : 2 ≤ len := by
    have := congrArg List.length h; rw [unpackWords_length (by pm_omega : 0 < w)] at this; simp at this; pm_omega
  have hget := unpackWords_getElem (by pm_omega : 0 < w) mem addr len 1 (by pm_omega)
  have h1 : (unpackWords w mem addr len)[1]'(by rw [unpackWords_length (by pm_omega : 0 < w)]; pm_omega) = b1 := by simp [h]
  rw [h1, Nat.div_eq_of_lt (by pm_omega : 1 < w), Nat.mod_eq_of_lt (by pm_omega : 1 < w), Nat.add_zero] at hget
  exact ⟨unpackWords_bit0_of_cons (by pm_omega) h, hget.symm⟩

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
  decode_tag {mem addr len q rem j} hj _ _ := by fin_cases j <;> simp_all [modeNumClasses, leafBitTag]
  complete_tag _ _ := ⟨0, by decide, rfl, fun j' hj' => by fin_cases j' <;> simp_all [modeNumClasses, clsPredOne]⟩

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
    obtain ⟨_, hbs, _⟩ := decode_sum_head hDec
    have := unpackWords_bit0_of_cons hw hbs
    fin_cases j <;> rcases q with _ | _ <;> simp_all [modeNumClasses, clsPredTwoSum, leafBitTag]
  complete_tag q _ := by
    rcases q with _ | _
    · exact ⟨0, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩
    · exact ⟨1, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩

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
    obtain ⟨_, hbs, hSub⟩ := decode_sum_head hDec
    rcases q with _ | q12
    · have := unpackWords_bit0_of_cons (by pm_omega) hbs
      fin_cases j <;> simp_all [modeNumClasses, clsPredThreeRightSum, leafBitTag]
    · obtain ⟨_, hrest, _⟩ := decode_sum_head hSub
      have := unpackWords_bit1_of_cons2 hw (hrest ▸ hbs)
      rcases q12 with _ | _ <;> fin_cases j <;> simp_all [modeNumClasses, clsPredThreeRightSum, leafBitTag]
  complete_tag q _ := by
    rcases q with _ | (_ | _)
    · exact ⟨0, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩
    · exact ⟨1, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩
    · exact ⟨2, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩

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
  decode_tag {mem addr len q rem j} _ hDec hP := by
    obtain ⟨_, hbs, hSub⟩ := decode_sum_head hDec
    rcases q with q01 | q23 <;>
    · obtain ⟨_, hrest, _⟩ := decode_sum_head hSub
      have hb01 := unpackWords_bit1_of_cons2 hw (hrest ▸ hbs)
      first
        | (rcases q01 with _ | _ <;> fin_cases j <;> simp_all [clsPredFourSum2, leafBitTag])
        | (rcases q23 with _ | _ <;> fin_cases j <;> simp_all [clsPredFourSum2, leafBitTag])
  complete_tag q _ := by
    rcases q with (_ | _) | (_ | _)
    · exact ⟨0, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩
    · exact ⟨1, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩
    · exact ⟨2, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩
    · exact ⟨3, by decide, rfl, fun j' _ => by fin_cases j' <;> rfl⟩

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

private theorem leafOff_add_four_le (mode : CapMode) (clsL : Fin 4)
    (hNotU : mode ≠ .uncapped) (hCls : clsL.val < modeNumClasses mode) :
    leafOff mode clsL + 4 ≤ queryDispatchLen mode := by
  cases mode
  · exact absurd rfl hNotU
  all_goals fin_cases clsL <;> simp_all [modeNumClasses, leafOff, queryDispatchLen]

private theorem queryDispatchCode_leafAt {r_R r_A : ℕ} {w n_q abortPC dPC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {rLen rOutLen : Fin (linkRegs r_R r_A)} {clsL : Fin 4}
    (hNotU : mode ≠ .uncapped) (hCls : clsL.val < modeNumClasses mode)
    (hProg : ProgAt p dPC (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC)) :
    ProgAt p (dPC + leafOff mode clsL)
      (capLeafCode rLen rOutLen clsL abortPC (dPC + queryDispatchLen mode)) := by
  intro i hi; rw [Nat.add_assoc]
  cases mode
  · exact absurd rfl hNotU
  all_goals
    fin_cases clsL <;> try (simp [modeNumClasses] at hCls; done)
    all_goals rcases i with _ | _ | _ | _ | _ <;>
      first | exact hProg _ (by simp [queryDispatchCode_length, queryDispatchLen, leafOff]) | (simp at hi; pm_omega)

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
  cases instr <;> simp [relocInstrLen, relocQueryLen]
  pm_omega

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
      have hpc' : pc < rest.length := by simp at hpc; pm_omega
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
      c'.pc = 6 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time = c.time + 6 ∧
      c'.data.regs regZero = 0 ∧ c'.data.regs regOne = 1 ∧
      c'.data.regs regCap0 = min cap0 (2 ^ w - 1) ∧
      c'.data.regs regCap1 = min cap1 (2 ^ w - 1) ∧
      c'.data.regs regCap2 = min cap2 (2 ^ w - 1) ∧
      c'.data.regs regCap3 = min cap3 (2 ^ w - 1) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regZero, regOne, regCap0, regCap1, regCap2, regCap3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  refine ⟨_, ramExec_straight_noMem (spec := spec) (w := w) (maxTime := maxTime)
      (is := constBootHeader w cap0 cap1 cap2 cap3) hProg hpc rfl
      ⟨Nat.two_pow_pos w, hFit1, fits_min_two_pow_sub_one w cap0, fits_min_two_pow_sub_one w cap1,
       fits_min_two_pow_sub_one w cap2, fits_min_two_pow_sub_one w cap3, trivial⟩
      (by simp [constBootHeader]; pm_omega),
    rfl, rfl, rfl, rfl, rfl,
    by simp [constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [constBootHeader, straightData, RAMData.set, sysReg, Fin.ext_iff],
    by simp [constBootHeader, straightData, RAMData.set],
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
      c'.pc = 14 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 14 ∧
      c'.data.regs regZero = 0 ∧ c'.data.regs regOne = 1 ∧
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
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨c₂, hs01, hpc2, hd2, ht2, hq2, htc2⟩ :=
    ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime)
      (is := [.const regZero 0, .const regOne 1]) (pc' := 2) hP0 hpc rfl
      ⟨Nat.two_pow_pos w, hFit1, trivial⟩ (by simp; pm_omega)
  obtain ⟨c₃, hs2, hpc3, hmem3, hq3, htc3, ht3, hcap0, hrg3⟩ :=
    clampCapCode_exec (spec := spec) (w := w) (maxTime := maxTime) regCap0 regTmp1 (min cap0 (2 ^ w - 1)) 2
      (by npr_ne) (fits_min_two_pow_sub_one w cap0) (by simpa using hP1) c₂ hpc2 (by dsimp at ht2; pm_omega)
  obtain ⟨c₄, hs3, hpc4, hmem4, hq4, htc4, ht4, hcap1, hrg4⟩ :=
    clampCapCode_exec (spec := spec) (w := w) (maxTime := maxTime) regCap1 regTmp1 (min cap1 (2 ^ w - 1)) 5
      (by npr_ne) (fits_min_two_pow_sub_one w cap1) (by simpa using hP2) c₃ hpc3 (by dsimp at ht2; pm_omega)
  obtain ⟨c₅, hs4, hpc5, hmem5, hq5, htc5, ht5, hcap2, hrg5⟩ :=
    clampCapCode_exec (spec := spec) (w := w) (maxTime := maxTime) regCap2 regTmp1 (min cap2 (2 ^ w - 1)) 8
      (by npr_ne) (fits_min_two_pow_sub_one w cap2) (by simpa using hP3) c₄ hpc4 (by dsimp at ht2; pm_omega)
  obtain ⟨c₆, hs5, hpc6, hmem6, hq6, htc6, ht6, hcap3, hrg6⟩ :=
    clampCapCode_exec (spec := spec) (w := w) (maxTime := maxTime) regCap3 regTmp1 (min cap3 (2 ^ w - 1)) 11
      (by npr_ne) (fits_min_two_pow_sub_one w cap3) (by simpa using hP4) c₅ hpc5 (by dsimp at ht2; pm_omega)
  have h2r : ∀ rg, rg ≠ regZero → rg ≠ regOne → c₂.data.regs rg = c.data.regs rg := fun rg h0 h1 =>
    hd2 ▸ straightData_regs_of_not_mem _ _ rg (by simp [straightWrittenRegs, h0, h1])
  have h20 : c₂.data.regs regZero = 0 := by rw [hd2]; simp [straightData, RAMData.set, sysReg, Fin.ext_iff]
  have h21 : c₂.data.regs regOne = 1 := by rw [hd2]; simp [straightData, RAMData.set]
  refine ⟨c₆, hs01.trans (hs2.trans (hs3.trans (hs4.trans hs5))), hpc6,
    by rw [hmem6, hmem5, hmem4, hmem3, hd2]; exact straightData_mem_of_no_store _ _ rfl,
    by rw [hq6, hq5, hq4, hq3, hq2], by rw [htc6, htc5, htc4, htc3, htc2]; rfl, by dsimp at ht2; pm_omega,
    by rw [hrg6 _ (by npr_ne) (by npr_ne), hrg5 _ (by npr_ne) (by npr_ne), hrg4 _ (by npr_ne) (by npr_ne), hrg3 _ (by npr_ne) (by npr_ne), h20],
    by rw [hrg6 _ (by npr_ne) (by npr_ne), hrg5 _ (by npr_ne) (by npr_ne), hrg4 _ (by npr_ne) (by npr_ne), hrg3 _ (by npr_ne) (by npr_ne), h21],
    by rw [hrg6 _ (by npr_ne) (by npr_ne), hrg5 _ (by npr_ne) (by npr_ne), hrg4 _ (by npr_ne) (by npr_ne), hcap0, h2r _ (by npr_ne) (by npr_ne)],
    by rw [hrg6 _ (by npr_ne) (by npr_ne), hrg5 _ (by npr_ne) (by npr_ne), hcap1, hrg3 _ (by npr_ne) (by npr_ne), h2r _ (by npr_ne) (by npr_ne)],
    by rw [hrg6 _ (by npr_ne) (by npr_ne), hcap2, hrg4 _ (by npr_ne) (by npr_ne), hrg3 _ (by npr_ne) (by npr_ne), h2r _ (by npr_ne) (by npr_ne)],
    by rw [hcap3, hrg5 _ (by npr_ne) (by npr_ne), hrg4 _ (by npr_ne) (by npr_ne), hrg3 _ (by npr_ne) (by npr_ne), h2r _ (by npr_ne) (by npr_ne)],
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨h0, h1, h2, h3, h4, h5, h6⟩
      rw [hrg6 rg h5 h6, hrg5 rg h4 h6, hrg4 rg h3 h6, hrg3 rg h2 h6, h2r rg h0 h1]⟩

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
  split_ifs at hst with hpre; swap; · simp at hst
  rw [mem_support_bind_iff] at hst; obtain ⟨s, hs0, hs1⟩ := hst
  unfold ramStep at hs0; rw [hp] at hs0
  have hNextEq : ∀ x : RAMCfg r, s = RAMStep.next x → c' = x := fun x hx => by
    subst hx; dsimp at hs1; split_ifs at hs1 <;> simp at hs1; cases hs1; rfl
  have hNotFail : s ≠ RAMStep.fault := fun h => by subst h; simp at hs1
  have hNotHalt : ∀ bs c'', s ≠ RAMStep.halt bs c'' := fun bs c'' h => by
    subst h; dsimp at hs1; split_ifs at hs1 <;> simp at hs1
  cases instr with
  | const _ _ | bin _ _ _ _ =>
      dsimp at hs0 ⊢; split_ifs at hs0 with hF
      · cases hNextEq _ (by simpa using hs0); exact ⟨hF, rfl, rfl⟩
      · exact absurd (by simpa using hs0) hNotFail
  | copy _ _ | load _ _ | jump _ => cases hNextEq _ (by simpa using hs0); exact ⟨rfl, rfl⟩
  | store _ _ => cases hNextEq _ (by simpa using hs0); exact ⟨rfl, rfl, rfl⟩
  | branch cnd _ =>
      cases cnd <;> (dsimp [evalCond] at hs0 ⊢; split_ifs at hs0 with hcnd <;>
        (cases hNextEq _ (by simpa using hs0); exact ⟨by simp [hcnd], rfl⟩))
  | rand _ _ =>
      dsimp at hs0 ⊢; rw [mem_support_bind_iff] at hs0; obtain ⟨v, -, hv⟩ := hs0
      split_ifs at hv with hF
      · cases hNextEq _ (by simpa using hv); exact ⟨v.val, hF, rfl, rfl⟩
      · exact absurd (by simpa using hv) hNotFail
  | query ptr len _ _ =>
      dsimp at hs0 ⊢; split_ifs at hs0
      · cases hDec : BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
        | none => rw [hDec] at hs0; exact absurd (by simpa using hs0) hNotFail
        | some qr =>
            rw [hDec, mem_support_bind_iff] at hs0; obtain ⟨_, -, hans⟩ := hs0
            split_ifs at hans
            · cases hNextEq _ (by simpa using hans); exact ⟨qr.1, qr.2, _, _, by simp, rfl, rfl⟩
            · exact absurd (by simpa using hans) hNotFail
      · exact absurd (by simpa using hs0) hNotFail
  | «macro» _ _ _ _ _ => dsimp at hs0; split_ifs at hs0 <;> exact absurd (by simpa [RAMMacros.none] using hs0) hNotFail
  | halt _ _ => dsimp at hs0; split_ifs at hs0 <;> [exact absurd (by simpa using hs0) (hNotHalt _ _); exact absurd (by simpa using hs0) hNotFail]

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
  init_inv c hpc := ⟨by pm_omega, by pm_omega, by pm_omega⟩
  no_query pc hpc _ _ _ _ hp := by
    have hAt := hProg pc (by simp; exact hpc); rw [Nat.zero_add] at hAt
    rcases pc with _ | _ | _ | _ | _ | _ | _ <;> first | pm_omega | (simp [constBootHeader] at hAt; rw [hp] at hAt; cases hAt)
  step_boot {c c'} hpc hInv hst := by
    have hAt := hProg c.pc (by simp; exact hpc); rw [Nat.zero_add] at hAt
    by_cases hc0 : c.pc = 0
    · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by simpa [hc0, constBootHeader] using hAt)
      exact Or.inl ⟨by pm_omega, fun _ => by simp [hd', RAMData.set], by pm_omega, by pm_omega⟩
    · by_cases hc1 : c.pc = 1
      · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by simpa [hc1, constBootHeader] using hAt)
        exact Or.inl ⟨by pm_omega, fun _ => by simp [hd', RAMData.set, upd_sys_apply, hInv.1 (by pm_omega)],
          fun _ => by simp [hd', RAMData.set], by pm_omega⟩
      · let j : Fin 4 := ⟨c.pc - 2, by pm_omega⟩
        have hp : p[c.pc]? = some (.const (capReg j) (min (caps j) (2 ^ w - 1))) := by
          rcases hpc_eq : c.pc with _ | _ | _ | _ | _ | _ | _ <;> try pm_omega
          · simpa [hpc_eq, constBootHeader, capReg, j] using hProg 2 (by simp)
          · simpa [hpc_eq, constBootHeader, capReg, j] using hProg 3 (by simp)
          · simpa [hpc_eq, constBootHeader, capReg, j] using hProg 4 (by simp)
          · simpa [hpc_eq, constBootHeader, capReg, j] using hProg 5 (by simp)
        obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
        have hz' : c'.data.regs regZero = 0 := by
          simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys_of j (k := 0) (by decide)).symm, hInv.1 (by pm_omega)]
        have ho' : c'.data.regs regOne = 1 := by
          simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys_of j (k := 1) (by decide)).symm, hInv.2.1 (by pm_omega)]
        have hc' : 3 + cls.val ≤ c'.pc → c'.data.regs (capReg cls) ≤ caps cls := fun hle => by
          by_cases hj : cls = j
          · subst hj; simp [hd', RAMData.set]
          · simp only [hd', RAMData.set, Function.update_of_ne (fun h => hj (capReg_injective h))]
            exact hInv.2.2 (by have : cls.val ≠ j.val := fun h => hj (Fin.ext h); dsimp [j] at *; pm_omega)
        by_cases h5 : c.pc = 5
        · exact Or.inr ⟨by pm_omega, hz', ho', hc' (by have := cls.isLt; pm_omega)⟩
        · exact Or.inl ⟨by pm_omega, fun _ => hz', fun _ => ho', hc'⟩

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
    c'.data.regs regZero = 0 ∧ c'.data.regs regOne = 1 ∧
    ((c'.pc = 2 + 3 * cls.val + 1 ∨ c'.pc = 2 + 3 * cls.val + 2) → c'.data.regs regTmp1 ≤ capVal) ∧
    (2 + 3 * (cls.val + 1) ≤ c'.pc → c'.data.regs (capReg cls) ≤ capVal) := by
  have hz := hInv.1 (by pm_omega); have ho := hInv.2.1 (by pm_omega)
  obtain ⟨u, hu, hpc_u⟩ : ∃ u < 3, c.pc = 2 + 3 * j.val + u := ⟨c.pc - (2 + 3 * j.val), by pm_omega, by pm_omega⟩
  rcases u with _ | _ | _ | _ <;> try pm_omega
  · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_u]; simpa [clampCapCode] using hSub 0 (by simp))
    refine ⟨Or.inl (by pm_omega),
      by simp [hd', RAMData.set, upd_sys_apply, hz],
      by simp [hd', RAMData.set, upd_sys_apply, ho],
      fun hpc_cls => by have hcap := heq (Fin.ext (by pm_omega)); simp [hd', RAMData.set, hcap],
      fun hle => by simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys_of cls (k := 16) (by decide))]; exact hInv.2.2.2 (by pm_omega)⟩
  · obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_u]; simpa [clampCapCode] using hSub 1 (by simp))
    simp only [evalCond, decide_eq_true_eq] at hpc'
    split_ifs at hpc' with hlt
    · refine ⟨Or.inr (Or.inr (by pm_omega)), by simp [hd', hz], by simp [hd', ho], fun _ => by pm_omega, fun hle => ?_⟩
      rw [hd']
      by_cases hj : j = cls
      · subst hj; have := hInv.2.2.1 (Or.inl hpc_u); pm_omega
      · have : j.val ≠ cls.val := fun h => hj (Fin.ext h); exact hInv.2.2.2 (by pm_omega)
    · exact ⟨Or.inr (Or.inl (by pm_omega)), by simp [hd', hz], by simp [hd', ho],
        fun h => by rw [hd']; exact hInv.2.2.1 (Or.inl (by pm_omega)),
        fun hle => by rw [hd']; exact hInv.2.2.2 (by pm_omega)⟩
  · obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_u]; simpa [clampCapCode] using hSub 2 (by simp))
    refine ⟨Or.inr (Or.inr (by pm_omega)),
      by simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys_of j (k := 0) (by decide)).symm, hz],
      by simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys_of j (k := 1) (by decide)).symm, ho],
      fun _ => by pm_omega, fun hle => ?_⟩
    by_cases hj : j = cls
    · subst hj; simp [hd', RAMData.set, hInv.2.2.1 (Or.inr hpc_u)]
    · have : j.val ≠ cls.val := fun h => hj (Fin.ext h)
      simp [hd', RAMData.set, Function.update_of_ne (fun h => hj (capReg_injective h.symm))]
      exact hInv.2.2.2 (by pm_omega)

theorem bootPrefixOK_clamp {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w maxTime : ℕ) (p : RAMProgram (linkRegs r_R r_A))
    (caps : Fin 4 → ℕ) (cls : Fin 4)
    (hProg : ProgAt p 0 (clampBootHeader w (caps 0) (caps 1) (caps 2) (caps 3))) :
    BootPrefixOK spec w maxTime p cls (caps cls) 14 (ClampBootInv cls (caps cls)) where
  bootDone_pos := by decide
  init_inv c hpc := ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩
  no_query pc hpc _ _ _ _ hp := by
    have hAt := hProg pc (by simp; exact hpc); rw [Nat.zero_add] at hAt
    rcases pc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | pm_omega | (simp [clampBootHeader, clampCapCode] at hAt; rw [hp] at hAt; cases hAt)
  step_boot {c c'} hpc hInv hst := by
    obtain ⟨hP0123, hP4⟩ := ProgAt.split_append hProg
    obtain ⟨hP012, hP3⟩ := ProgAt.split_append hP0123
    obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP012
    obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
    by_cases hc0 : c.pc = 0
    · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hc0]; simpa using hP0 0 (by simp))
      exact Or.inl ⟨by pm_omega, fun _ => by simp [hd', RAMData.set], by pm_omega, by pm_omega, by pm_omega⟩
    · by_cases hc1 : c.pc = 1
      · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hc1]; simpa using hP0 1 (by simp))
        exact Or.inl ⟨by pm_omega, fun _ => by simp [hd', RAMData.set, upd_sys_apply, hInv.1 (by pm_omega)],
          fun _ => by simp [hd', RAMData.set], by pm_omega, by pm_omega⟩
      · let j : Fin 4 := ⟨(c.pc - 2) / 3, by pm_omega⟩
        have hSub : ∀ k : Fin 4, ProgAt p (2 + 3 * k.val)
            (clampCapCode (capReg k) regTmp1 (min (caps k) (2 ^ w - 1)) (2 + 3 * k.val)) := by
          intro k; fin_cases k
          · simpa [capReg] using hP1
          · simpa [capReg] using hP2
          · simpa [capReg] using hP3
          · simpa [capReg] using hP4
        obtain ⟨hpc', hz', ho', ht', hc'⟩ :=
          clampBoot_group_step (j := j) (cls := cls) (capJ := caps j) (capVal := caps cls)
            (hSub j) (fun h => by rw [h]) ⟨by dsimp [j]; pm_omega, by dsimp [j]; pm_omega⟩ hInv hst
        by_cases h14 : c'.pc = 14
        · exact Or.inr ⟨h14, hz', ho', hc' (by have := cls.isLt; pm_omega)⟩
        · exact Or.inl ⟨by have := j.isLt; rcases hpc' with h | h | h <;> pm_omega, fun _ => hz', fun _ => ho', ht', hc'⟩

/-- Protected registers for `WellFormedCapProg` (`regZero`, `regOne`, `regCap0..3`). -/
@[expose] def isProtectedCapReg {r_R r_A : ℕ} (rg : Fin (linkRegs r_R r_A)) : Bool :=
  decide (rg = regZero ∨ rg = regOne ∨ rg = regCap0 ∨ rg = regCap1 ∨ rg = regCap2 ∨ rg = regCap3)

theorem not_isProtectedCapReg_fR {r_R r_A : ℕ} (i : Fin r_R) :
    isProtectedCapReg (fR (r_A := r_A) i) = false := by
  simp [isProtectedCapReg, sysReg, fR, Fin.ext_iff]; pm_omega

theorem not_isProtectedCapReg_fA {r_R r_A : ℕ} (j : Fin r_A) :
    isProtectedCapReg (fA (r_R := r_R) j) = false := by
  simp [isProtectedCapReg, sysReg, fA, Fin.ext_iff]; pm_omega

theorem not_isProtectedCapReg_sys {r_R r_A k : ℕ} {hk : k < 22}
    (h0 : k ≠ 0) (h1 : k ≠ 1) (h6 : k ≠ 6) (h7 : k ≠ 7) (h8 : k ≠ 8) (h9 : k ≠ 9) :
    isProtectedCapReg (sysReg (r_R := r_R) (r_A := r_A) k hk) = false := by
  simp [isProtectedCapReg, sysReg, Fin.ext_iff]; pm_omega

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

private theorem decodeFramedBits_len :
    ∀ {bs rem bits : List Bool},
      MainSecurity.instBitCodecNat.decodeFramedBits bs = some (bits, rem) →
      2 * bits.length + 2 + rem.length = bs.length
  | [], _, _, h | [_], _, _, h | false :: true :: _, _, _, h => by
      simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
  | false :: false :: _, _, _, h => by
      simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h; rcases h with ⟨rfl, rfl⟩; simp; pm_omega
  | true :: _ :: _, _, _, h => by
      simp only [MainSecurity.instBitCodecNat.decodeFramedBits, Option.map_eq_some_iff] at h
      obtain ⟨⟨_, _⟩, hsub, ⟨rfl, rfl⟩⟩ := h
      have := decodeFramedBits_len hsub; simp at this ⊢; pm_omega

private theorem flatMap_two_bits_length (l : List Bool) :
    (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]; pm_omega

theorem decodeEncodeLenLe_nat : DecodeEncodeLenLe ℕ := by
  intro bs rem x h
  simp only [BitCodec.decode, Option.map_eq_some_iff] at h
  obtain ⟨⟨bits, tail⟩, hfr, ⟨rfl, rfl⟩⟩ := h
  have := decodeFramedBits_len hfr
  have := natToBits_length_le bits.length (bitsToNat bits) (bitsToNat_lt_two_pow bits)
  change ((natToBits (bitsToNat bits)).flatMap (fun b => [true, b]) ++ [false, false]).length +
      tail.length ≤ bs.length
  rw [List.length_append, flatMap_two_bits_length]; simp at *; pm_omega

theorem decodeEncodeLenLe_fin (n : ℕ) : DecodeEncodeLenLe (Fin n) := by
  intro bs rem x h
  change (match BitCodec.decode (α := ℕ) bs with
    | some (v, rest) => if h : v < n then some (⟨v, h⟩, rest) else none | none => none) = some (x, rem) at h
  rcases hd : BitCodec.decode (α := ℕ) bs with _ | ⟨v, tail⟩
  · simp [hd] at h
  · simp only [hd] at h; split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact decodeEncodeLenLe_nat hd

theorem decodeEncodeLenLe_bitVec (w : ℕ) : DecodeEncodeLenLe (BitVec w) := by
  intro bs rem x h; simp only [BitCodec.decode] at h; split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  simp [BitCodec.encode, List.length_drop]; pm_omega

theorem decodeEncodeLenLe_uint8 : DecodeEncodeLenLe UInt8 := by
  intro bs rem x h
  change (Option.map (fun (v, rest) => (UInt8.ofBitVec v, rest)) (BitCodec.decode (α := BitVec 8) bs)) = some (x, rem) at h
  obtain ⟨⟨_, _⟩, hbv, ⟨rfl, rfl⟩⟩ := Option.map_eq_some_iff.1 h
  simpa [BitCodec.encode] using decodeEncodeLenLe_bitVec 8 hbv

theorem decodeEncodeLenLe_option {α : Type} [BitCodec α] (hα : DecodeEncodeLenLe α) :
    DecodeEncodeLenLe (Option α) := by
  intro bs rem x h
  rcases bs with _ | ⟨b, rest⟩
  · simp [BitCodec.decode] at h
  · cases b
    · simp [BitCodec.decode] at h; rcases h with ⟨rfl, rfl⟩; simp [BitCodec.encode]; pm_omega
    · change (Option.map (fun (v, tail) => (some v, tail)) (BitCodec.decode (α := α) rest)) = some (x, rem) at h
      obtain ⟨⟨_, _⟩, hv, ⟨rfl, rfl⟩⟩ := Option.map_eq_some_iff.1 h
      have := hα hv; simp [BitCodec.encode]; pm_omega

theorem decodeEncodeLenLe_prod {α β : Type} [BitCodec α] [BitCodec β]
    (hα : DecodeEncodeLenLe α) (hβ : DecodeEncodeLenLe β) :
    DecodeEncodeLenLe (α × β) := by
  intro bs rem x h
  change (Option.bind (BitCodec.decode (α := α) bs) fun (a, r1) =>
    Option.bind (BitCodec.decode (α := β) r1) fun (b, r2) => some ((a, b), r2)) = some (x, rem) at h
  rcases ha : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩
  · simp [ha] at h
  · rcases hb : BitCodec.decode (α := β) r1 with _ | ⟨b, r2⟩
    · simp [ha, hb] at h
    · simp [ha, hb] at h; rcases h with ⟨rfl, rfl⟩
      have := hα ha; have := hβ hb; simp [BitCodec.encode]; pm_omega

private theorem decodeList_lenLe {α : Type} [BitCodec α] (hα : DecodeEncodeLenLe α) :
    ∀ (fuel : ℕ) {bs rem : List Bool} {xs : List α},
      MainSecurity.instBitCodecList.decodeList fuel bs = some (xs, rem) →
      (MainSecurity.instBitCodecList.encodeList xs).length + rem.length ≤ bs.length
  | 0, _, _, _, h | _ + 1, [], _, _, h => by simp [MainSecurity.instBitCodecList.decodeList] at h
  | _ + 1, false :: _, _, _, h => by
      simp [MainSecurity.instBitCodecList.decodeList] at h; rcases h with ⟨rfl, rfl⟩
      simp [MainSecurity.instBitCodecList.encodeList]; pm_omega
  | fuel + 1, true :: rest, _, _, h => by
      rw [MainSecurity.instBitCodecList.decodeList] at h
      rcases hx : BitCodec.decode (α := α) rest with _ | ⟨x, r1⟩
      · simp [hx] at h
      · rcases hxs : MainSecurity.instBitCodecList.decodeList (α := α) fuel r1 with _ | ⟨tl, r2⟩
        · simp [hx, hxs] at h
        · simp [hx, hxs] at h; rcases h with ⟨rfl, rfl⟩
          have := hα hx; have := decodeList_lenLe hα fuel hxs
          simp [MainSecurity.instBitCodecList.encodeList]; pm_omega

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
  obtain ⟨⟨a, _⟩, ha, ⟨rfl, rfl⟩⟩ := Option.map_eq_some_iff.1 h
  change (BitCodec.encode (f (g a))).length + rem.length ≤ bs.length
  rw [hgf a]; exact hα ha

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
          pm_omega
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
  pm_omega

private theorem validCapTarget_fallthrough {r_R r_A : ℕ} {bootDonePC dLen pc : ℕ}
    {dBlocks : List (DEntry r_R r_A)}
    (hge : bootDonePC ≤ pc) (hnone : findDBlock dLen pc dBlocks = none) :
    ValidCapTarget bootDonePC dLen (dBlocks.map Prod.fst) (pc + 1) := by
  rw [findDBlock_eq_none_iff] at hnone
  refine ⟨by pm_omega, fun dPC hd ⟨h1, h2⟩ => hnone dPC hd ⟨by pm_omega, by pm_omega⟩⟩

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
  refine ⟨by pm_omega, fun dPC hd ⟨h1, h2⟩ => ?_⟩
  obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hd
  by_cases heq : b' = blk
  · subst heq; pm_omega
  · have hrel := pairwise_fst_disj_of_mem hDisj hb' hmem heq
    pm_omega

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

private theorem not_protected_ne_capReg {r_R r_A : ℕ} {rg : Fin (linkRegs r_R r_A)}
    (h : isProtectedCapReg rg = false) (j : Fin 4) : rg ≠ capReg j := by
  fin_cases j <;> (intro heq; subst heq; simp [isProtectedCapReg, capReg] at h)

private theorem not_protected_ne_zero_one {r_R r_A : ℕ} {rg : Fin (linkRegs r_R r_A)}
    (h : isProtectedCapReg rg = false) : rg ≠ regZero ∧ rg ≠ regOne :=
  ⟨fun heq => by subst heq; simp [isProtectedCapReg] at h,
   fun heq => by subst heq; simp [isProtectedCapReg] at h⟩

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

private theorem dispatchTagInv_lt3 {r_R r_A : ℕ} (mode : CapMode) {k : ℕ} (hk : k < 3)
    (c : RAMCfg (linkRegs r_R r_A)) : DispatchTagInv mode k c := by
  rcases k with _ | _ | _ | _ <;> first | pm_omega | (cases mode <;> simp [DispatchTagInv])

private theorem isPostDecOffset_lt3 (mode : CapMode) (cls : Fin 4) {k : ℕ} (hk : k < 3) :
    isPostDecOffset mode cls k = false := by
  rcases k with _ | _ | _ | _ <;> first | pm_omega | (cases mode <;> simp [isPostDecOffset])

private theorem capCfg_of_validTarget {r_R r_A : ℕ} {mode : CapMode} {bootDonePC : ℕ}
    {dBlocks : List (DEntry r_R r_A)} {cls : Fin 4} {capVal : ℕ}
    {BootInv : RAMCfg (linkRegs r_R r_A) → Prop}
    {c' : RAMCfg (linkRegs r_R r_A)}
    (hv : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) c'.pc)
    (hz : c'.data.regs regZero = 0) (ho : c'.data.regs regOne = 1) :
    CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
    CapCfgB mode bootDonePC dBlocks cls capVal c' = c'.data.regs (capReg cls) := by
  have hnot_lt : ¬ c'.pc < bootDonePC := by have := hv.1; pm_omega
  unfold CapCfgInv CapCfgB; simp only [hnot_lt, ↓reduceIte, hz, ho, true_and]
  rcases hf : findDBlock (queryDispatchLen mode) c'.pc dBlocks with _ | ⟨dPC, _, _, _⟩
  · simp
  · have hpc := (validCapTarget_findDBlock hv).2 _ hf; dsimp at hpc ⊢
    rw [hpc, Nat.sub_self, isPostDecOffset_lt3 mode cls (by decide)]
    exact ⟨dispatchTagInv_lt3 mode (by decide) c', by simp⟩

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

section CapStepHelpers
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r_R r_A w n_q maxTime bootDonePC : ℕ} {mode : CapMode}
  {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
  {clsPred : Fin 4 → spec.Domain → Bool} {cls : Fin 4} {capVal : ℕ}
  {BootInv : RAMCfg (linkRegs r_R r_A) → Prop} {c : RAMCfg (linkRegs r_R r_A)}

private theorem capStep_outside
    (hWF : WellFormedDispatchProg w n_q mode p bootDonePC dBlocks)
    (hboot : ¬ c.pc < bootDonePC) (hz : c.data.regs regZero = 0) (ho : c.data.regs regOne = 1)
    (hf : findDBlock (queryDispatchLen mode) c.pc dBlocks = none) :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
  have hBC : CapCfgB mode bootDonePC dBlocks cls capVal c = c.data.regs (capReg cls) := by simp [CapCfgB, hboot, hf]
  by_cases hp_lt : c.pc < p.length
  · have hInert := hWF.inert_outside c.pc hp_lt (by pm_omega) (findDBlock_eq_none_iff.1 hf)
    have hp_eq : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hp_lt
    have hFall := validCapTarget_fallthrough (by pm_omega : bootDonePC ≤ c.pc) hf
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
        CapCfgB mode bootDonePC dBlocks cls capVal c' ≤ CapCfgB mode bootDonePC dBlocks cls capVal c := fun hv' hr' => by
      obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) hv' (hr' ▸ hz) (hr' ▸ ho)
      exact ⟨hI', by rw [hB', hBC, hr']⟩
    refine ⟨fun {c'} hst => ?_, fun hq _ _ => by rw [hp_eq] at hq; injection hq with hq'; rw [hq'] at hInert; exact False.elim hInert⟩
    cases hI : p[c.pc] with
    | const d v => rw [hI] at hInert; obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | copy d s | load d s => rw [hI] at hInert; obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | bin _ d _ _ => rw [hI] at hInert; obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | rand d _ => rw [hI] at hInert; obtain ⟨_, _, hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSet hInert hpc' hd'
    | store _ _ => obtain ⟨hpc', hr', _⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSame (hpc' ▸ hFall) hr'
    | jump _ => rw [hI] at hInert; obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)); exact stepSame (hpc' ▸ hInert) (congrArg RAMData.regs hd')
    | branch _ _ =>
        rw [hI] at hInert; obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI))
        exact stepSame (by split_ifs at hpc' <;> [exact hpc' ▸ hInert; exact hpc' ▸ hFall]) (congrArg RAMData.regs hd')
    | query _ _ _ _ => rw [hI] at hInert; exact False.elim hInert
    | «macro» _ _ _ _ _ | halt _ _ => exact False.elim (next_of_ramStepWithin hst (hp_eq.trans (congrArg some hI)))
  · have hp_none : p[c.pc]? = none := List.getElem?_eq_none (by pm_omega)
    exact ⟨fun hst => by unfold ramStepWithin at hst; simp [hp_none] at hst, fun hq _ _ => by rw [hp_none] at hq; cases hq⟩

private theorem imp_of_beq_false {P : Prop} {a b : ℕ} (h : (a == b) = false) : a = b → P :=
  fun heq => by subst heq; simp at h

private theorem imp3_of_beq_false {P : Prop} {k a b c : ℕ}
    (h : ((k == a) || (k == b) || (k == c)) = false) : (k = a ∨ k = b ∨ k = c) → P := by
  intro hOr; rcases hOr with rfl | rfl | rfl <;> simp at h

private theorem leaf_tri_get {P : Prop} {k s : ℕ} {u : ℕ} (hk : k = s + u) (hu : u < 3)
    (h : (k = s ∨ k = s + 1 ∨ k = s + 2) → P) : P := by
  subst hk
  rcases u with _ | _ | _ | _
  · exact h (Or.inl rfl)
  · exact h (Or.inr (Or.inl rfl))
  · exact h (Or.inr (Or.inr rfl))
  · exact False.elim (not_succ3_lt_three hu)

private theorem dispatchTagInv_leaf_get {clsL : Fin 4} {u : ℕ}
    (hNotU : mode ≠ .uncapped) (hCls : clsL.val < modeNumClasses mode) (hu : u < 3)
    (hTag : DispatchTagInv mode (leafOff mode clsL + u) c) :
    leafBitTag mode clsL (c.data.mem (c.data.regs regTmp1)) ∧
    (u = 1 → 1 ≤ c.data.regs (capReg clsL)) := by
  cases mode with
  | uncapped => exact absurd rfl hNotU
  | one =>
      rcases clsL with ⟨_ | _, hj⟩
      · exact ⟨trivial, fun hu1 => by subst hu1; exact hTag rfl⟩
      · exact False.elim (not_succ_lt_one hCls)
  | twoSum =>
      rcases clsL with ⟨_ | _ | _, hj⟩
      · have h := leaf_tri_get (s := 9) rfl hu hTag.2.2.2
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · have h := leaf_tri_get (s := 5) rfl hu hTag.2.2.1
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · exact False.elim (not_succ2_lt_two hCls)
  | threeRightSum =>
      rcases clsL with ⟨_ | _ | _ | _, hj⟩
      · have h := leaf_tri_get (s := 16) rfl hu hTag.2.2.2.2.2.2.2
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · have h := leaf_tri_get (s := 12) rfl hu hTag.2.2.2.2.2.2.1
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · have h := leaf_tri_get (s := 8) rfl hu hTag.2.2.2.2.2.1
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · exact False.elim (not_succ3_lt_three hCls)
  | fourSum2 =>
      rcases clsL with ⟨_ | _ | _ | _ | _, hj⟩
      · have h := leaf_tri_get (s := 23) rfl hu hTag.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · have h := leaf_tri_get (s := 19) rfl hu hTag.2.2.2.2.2.2.2.2.2.2.1
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · have h := leaf_tri_get (s := 12) rfl hu hTag.2.2.2.2.2.2.1
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · have h := leaf_tri_get (s := 8) rfl hu hTag.2.2.2.2.2.1
        exact ⟨h.1, fun hu1 => by subst hu1; exact h.2 rfl⟩
      · exact False.elim (not_succ4_lt_four hj)

private theorem dispatchTagInv_leaf_imp_eq {P : Prop} {s u : ℕ}
    (h : u = 1 → P) : s + u = s + 1 → P :=
  fun heq => h (Nat.add_left_cancel heq)

private theorem imp_of_add_lt3 {P : Prop} {s u a : ℕ} (hu : u < 3)
    (h : ((s == a) || (s + 1 == a) || (s + 2 == a)) = false) : s + u = a → P := by
  intro heq
  rcases u with _ | _ | _ | _
  · subst heq; simp at h
  · subst heq; simp at h
  · subst heq; simp at h
  · exact False.elim (not_succ3_lt_three hu)

private theorem imp3_of_add_lt3 {P : Prop} {s u a b c : ℕ} (hu : u < 3)
    (h : (a + 2 < s || s + 2 < a) = true) (hb : b = a + 1) (hc : c = a + 2) :
    (s + u = a ∨ s + u = b ∨ s + u = c) → P := by
  subst hb hc; intro hOr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  pm_omega

private theorem dispatchTagInv_leaf_mk {clsL : Fin 4} {u : ℕ}
    (hNotU : mode ≠ .uncapped) (hCls : clsL.val < modeNumClasses mode) (hu : u < 3)
    (htg : leafBitTag mode clsL (c.data.mem (c.data.regs regTmp1)))
    (hpos : u = 1 → 1 ≤ c.data.regs (capReg clsL)) :
    DispatchTagInv mode (leafOff mode clsL + u) c := by
  cases mode with
  | uncapped => exact absurd rfl hNotU
  | one =>
      rcases clsL with ⟨_ | _, hj⟩
      · exact dispatchTagInv_leaf_imp_eq (s := 2) hpos
      · exact False.elim (not_succ_lt_one hCls)
  | twoSum =>
      rcases clsL with ⟨_ | _ | _, hj⟩
      · exact ⟨imp_of_add_lt3 (s := 9) hu rfl, imp_of_add_lt3 (s := 9) hu rfl,
          imp3_of_add_lt3 (s := 9) (a := 5) hu rfl rfl rfl,
          fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 9) hpos⟩⟩
      · exact ⟨imp_of_add_lt3 (s := 5) hu rfl, imp_of_add_lt3 (s := 5) hu rfl,
          fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 5) hpos⟩,
          imp3_of_add_lt3 (s := 5) (a := 9) hu rfl rfl rfl⟩
      · exact False.elim (not_succ2_lt_two hCls)
  | threeRightSum =>
      rcases clsL with ⟨_ | _ | _ | _, hj⟩
      · exact ⟨imp_of_add_lt3 (s := 16) hu rfl, imp_of_add_lt3 (s := 16) hu rfl,
          imp_of_add_lt3 (s := 16) hu rfl, imp_of_add_lt3 (s := 16) hu rfl,
          imp_of_add_lt3 (s := 16) hu rfl, imp3_of_add_lt3 (s := 16) (a := 8) hu rfl rfl rfl,
          imp3_of_add_lt3 (s := 16) (a := 12) hu rfl rfl rfl,
          fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 16) hpos⟩⟩
      · exact ⟨imp_of_add_lt3 (s := 12) hu rfl, imp_of_add_lt3 (s := 12) hu rfl,
          imp_of_add_lt3 (s := 12) hu rfl, imp_of_add_lt3 (s := 12) hu rfl,
          imp_of_add_lt3 (s := 12) hu rfl, imp3_of_add_lt3 (s := 12) (a := 8) hu rfl rfl rfl,
          fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 12) hpos⟩,
          imp3_of_add_lt3 (s := 12) (a := 16) hu rfl rfl rfl⟩
      · exact ⟨imp_of_add_lt3 (s := 8) hu rfl, imp_of_add_lt3 (s := 8) hu rfl,
          imp_of_add_lt3 (s := 8) hu rfl, imp_of_add_lt3 (s := 8) hu rfl,
          imp_of_add_lt3 (s := 8) hu rfl, fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 8) hpos⟩,
          imp3_of_add_lt3 (s := 8) (a := 12) hu rfl rfl rfl,
          imp3_of_add_lt3 (s := 8) (a := 16) hu rfl rfl rfl⟩
      · exact False.elim (not_succ3_lt_three hCls)
  | fourSum2 =>
      rcases clsL with ⟨_ | _ | _ | _ | _, hj⟩
      · exact ⟨imp_of_add_lt3 (s := 23) hu rfl, imp_of_add_lt3 (s := 23) hu rfl,
          imp_of_add_lt3 (s := 23) hu rfl, imp_of_add_lt3 (s := 23) hu rfl,
          imp_of_add_lt3 (s := 23) hu rfl, imp3_of_add_lt3 (s := 23) (a := 8) hu rfl rfl rfl,
          imp3_of_add_lt3 (s := 23) (a := 12) hu rfl rfl rfl,
          imp_of_add_lt3 (s := 23) hu rfl, imp_of_add_lt3 (s := 23) hu rfl,
          imp_of_add_lt3 (s := 23) hu rfl, imp3_of_add_lt3 (s := 23) (a := 19) hu rfl rfl rfl,
          fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 23) hpos⟩⟩
      · exact ⟨imp_of_add_lt3 (s := 19) hu rfl, imp_of_add_lt3 (s := 19) hu rfl,
          imp_of_add_lt3 (s := 19) hu rfl, imp_of_add_lt3 (s := 19) hu rfl,
          imp_of_add_lt3 (s := 19) hu rfl, imp3_of_add_lt3 (s := 19) (a := 8) hu rfl rfl rfl,
          imp3_of_add_lt3 (s := 19) (a := 12) hu rfl rfl rfl,
          imp_of_add_lt3 (s := 19) hu rfl, imp_of_add_lt3 (s := 19) hu rfl,
          imp_of_add_lt3 (s := 19) hu rfl,
          fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 19) hpos⟩,
          imp3_of_add_lt3 (s := 19) (a := 23) hu rfl rfl rfl⟩
      · exact ⟨imp_of_add_lt3 (s := 12) hu rfl, imp_of_add_lt3 (s := 12) hu rfl,
          imp_of_add_lt3 (s := 12) hu rfl, imp_of_add_lt3 (s := 12) hu rfl,
          imp_of_add_lt3 (s := 12) hu rfl, imp3_of_add_lt3 (s := 12) (a := 8) hu rfl rfl rfl,
          fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 12) hpos⟩,
          imp_of_add_lt3 (s := 12) hu rfl, imp_of_add_lt3 (s := 12) hu rfl,
          imp_of_add_lt3 (s := 12) hu rfl, imp3_of_add_lt3 (s := 12) (a := 19) hu rfl rfl rfl,
          imp3_of_add_lt3 (s := 12) (a := 23) hu rfl rfl rfl⟩
      · exact ⟨imp_of_add_lt3 (s := 8) hu rfl, imp_of_add_lt3 (s := 8) hu rfl,
          imp_of_add_lt3 (s := 8) hu rfl, imp_of_add_lt3 (s := 8) hu rfl,
          imp_of_add_lt3 (s := 8) hu rfl, fun _ => ⟨htg, dispatchTagInv_leaf_imp_eq (s := 8) hpos⟩,
          imp3_of_add_lt3 (s := 8) (a := 12) hu rfl rfl rfl,
          imp_of_add_lt3 (s := 8) hu rfl, imp_of_add_lt3 (s := 8) hu rfl,
          imp_of_add_lt3 (s := 8) hu rfl, imp3_of_add_lt3 (s := 8) (a := 19) hu rfl rfl rfl,
          imp3_of_add_lt3 (s := 8) (a := 23) hu rfl rfl rfl⟩
      · exact False.elim (not_succ4_lt_four hj)

private theorem dispatchTagInv_leaf3 {clsL : Fin 4}
    (hNotU : mode ≠ .uncapped) (hCls : clsL.val < modeNumClasses mode) :
    DispatchTagInv mode (leafOff mode clsL + 3) c := by
  cases mode with
  | uncapped => exact absurd rfl hNotU
  | one =>
      rcases clsL with ⟨_ | _, hj⟩
      · exact imp_of_beq_false rfl
      · exact False.elim (not_succ_lt_one hCls)
  | twoSum =>
      rcases clsL with ⟨_ | _ | _, hj⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact False.elim (not_succ2_lt_two hCls)
  | threeRightSum =>
      rcases clsL with ⟨_ | _ | _ | _, hj⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact False.elim (not_succ3_lt_three hCls)
  | fourSum2 =>
      rcases clsL with ⟨_ | _ | _ | _ | _, hj⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact ⟨imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl, imp_of_beq_false rfl,
          imp_of_beq_false rfl, imp_of_beq_false rfl, imp3_of_beq_false rfl, imp3_of_beq_false rfl⟩
      · exact False.elim (not_succ4_lt_four hj)

private theorem isPostDecOffset_leaf_fin (mode : CapMode) (cls clsL u : Fin 4)
    (hNotU : mode ≠ .uncapped) (hCls : clsL.val < modeNumClasses mode) :
    isPostDecOffset mode cls (leafOff mode clsL + u.val) = decide (cls.val = clsL.val ∧ u.val = 2) := by
  cases mode with
  | uncapped => exact absurd rfl hNotU
  | one => revert cls clsL u hCls; decide
  | twoSum => revert cls clsL u hCls; decide
  | threeRightSum => revert cls clsL u hCls; decide
  | fourSum2 => revert cls clsL u hCls; decide

private theorem isPostDecOffset_leaf (mode : CapMode) (cls clsL : Fin 4)
    (hNotU : mode ≠ .uncapped) (hCls : clsL.val < modeNumClasses mode)
    (u : ℕ) (hu : u < 4) :
    isPostDecOffset mode cls (leafOff mode clsL + u) = decide (cls.val = clsL.val ∧ u = 2) :=
  isPostDecOffset_leaf_fin mode cls clsL ⟨u, hu⟩ hNotU hCls

private structure CapIntCtx (r_R r_A : ℕ) (mode : CapMode) (bootDonePC : ℕ)
    (dBlocks : List (DEntry r_R r_A)) (cls : Fin 4) (capVal dPC k : ℕ)
    (BootInv : RAMCfg (linkRegs r_R r_A) → Prop) (c : RAMCfg (linkRegs r_R r_A)) : Prop where
  hpc_k : c.pc = dPC + k
  hz : c.data.regs regZero = 0
  ho : c.data.regs regOne = 1
  hBC : CapCfgB mode bootDonePC dBlocks cls capVal c =
    c.data.regs (capReg cls) + if isPostDecOffset mode cls k then 1 else 0
  mkInt : ∀ (c' : RAMCfg (linkRegs r_R r_A)) (k' : ℕ),
    k' < queryDispatchLen mode → c'.pc = dPC + k' →
    c'.data.regs regZero = 0 → c'.data.regs regOne = 1 → DispatchTagInv mode k' c' →
    CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
    CapCfgB mode bootDonePC dBlocks cls capVal c' =
      c'.data.regs (capReg cls) + if isPostDecOffset mode cls k' then 1 else 0

private theorem capStep_leaf {dPC k : ℕ} {rLen rOutLen : Fin (linkRegs r_R r_A)} {abortPC : ℕ}
    (ctx : CapIntCtx r_R r_A mode bootDonePC dBlocks cls capVal dPC k BootInv c)
    (hNotU : mode ≠ .uncapped)
    (hProg : ProgAt p dPC (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC))
    (hMode : ModeSpec mode spec w clsPred) (hCls : cls.val < modeNumClasses mode)
    (hProtOut : isProtectedCapReg rOutLen = false)
    (hAbValid : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) abortPC)
    (hDoneValid : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) (dPC + queryDispatchLen mode))
    (hTag : DispatchTagInv mode k c)
    (clsL : Fin 4) (hClsL : clsL.val < modeNumClasses mode)
    (hsk : leafOff mode clsL ≤ k) (hks : k < leafOff mode clsL + 4) :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
  set s := leafOff mode clsL
  have hLeaf := queryDispatchCode_leafAt hNotU hClsL hProg
  have hs4 := leafOff_add_four_le mode clsL hNotU hClsL
  obtain ⟨u, hu, hk_eq⟩ : ∃ u < 4, k = s + u := ⟨k - s, by pm_omega, by pm_omega⟩
  have hpc_su : c.pc = dPC + s + u := by have := ctx.hpc_k; pm_omega
  have hPDO := isPostDecOffset_leaf mode cls clsL hNotU hClsL
  rcases u with _ | _ | _ | _ | _ <;> try pm_omega
  · have hp : p[c.pc]? = some (.branch (.eq (capReg clsL) regZero) abortPC) := by rw [hpc_su]; simpa [capLeafCode] using hLeaf 0 (by simp)
    have hPDO0 : isPostDecOffset mode cls k = false := by rw [hk_eq, hPDO 0 (by decide)]; simp
    refine ⟨fun {c'} hst => ?_, fun hq _ _ => by rw [hp] at hq; cases hq⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp; simp only [evalCond, decide_eq_true_eq] at hpc'
    split_ifs at hpc' with heq0
    · obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) (hpc' ▸ hAbValid) (hd' ▸ ctx.hz) (hd' ▸ ctx.ho)
      exact ⟨hI', by rw [hB', ctx.hBC, hPDO0, hd']; simp⟩
    · have htg := (dispatchTagInv_leaf_get hNotU hClsL (by decide) (hk_eq ▸ hTag)).1
      obtain ⟨hI', hB'⟩ := ctx.mkInt c' (s + 1) (by pm_omega) (by pm_omega) (hd' ▸ ctx.hz) (hd' ▸ ctx.ho)
        (dispatchTagInv_leaf_mk hNotU hClsL (by decide) (hd' ▸ htg) (fun _ => by have := ctx.hz; rw [hd']; pm_omega))
      have hPDO1 : isPostDecOffset mode cls (s + 1) = false := by rw [hPDO 1 (by decide)]; simp
      exact ⟨hI', by rw [hB', ctx.hBC, hPDO0, hPDO1, hd']⟩
  · have hp : p[c.pc]? = some (.bin .sub (capReg clsL) (capReg clsL) regOne) := by rw [hpc_su]; simpa [capLeafCode] using hLeaf 1 (by simp)
    have hPDO1 : isPostDecOffset mode cls k = false := by rw [hk_eq, hPDO 1 (by decide)]; simp
    obtain ⟨htg, hpos_fn⟩ := dispatchTagInv_leaf_get hNotU hClsL (by decide) (hk_eq ▸ hTag)
    have hpos := hpos_fn rfl
    refine ⟨fun {c'} hst => ?_, fun hq _ _ => by rw [hp] at hq; cases hq⟩
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    have htg' : leafBitTag mode clsL (c'.data.mem (c'.data.regs regTmp1)) := by
      simpa [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys_of clsL (k := 16) (by decide)).symm] using htg
    obtain ⟨hI', hB'⟩ := ctx.mkInt c' (s + 2) (by pm_omega) (by pm_omega)
      (by simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys_of clsL (k := 0) (by decide)).symm, ctx.hz])
      (by simp [hd', RAMData.set, Function.update_of_ne (capReg_ne_sys_of clsL (k := 1) (by decide)).symm, ctx.ho])
      (dispatchTagInv_leaf_mk hNotU hClsL (by decide) htg' (by pm_omega))
    refine ⟨hI', ?_⟩; rw [hB', ctx.hBC, hPDO1, hPDO 2 (by decide)]
    by_cases hcls_eq : clsL = cls
    · subst hcls_eq; simp [hd', RAMData.set, RAMBinOp.eval, ctx.ho]; pm_omega
    · have : cls.val ≠ clsL.val := fun h => hcls_eq (Fin.ext h.symm)
      simp [this, hd', RAMData.set, Function.update_of_ne (fun h => hcls_eq (capReg_injective h.symm))]
  · have hp : p[c.pc]? = some (.query regTmp1 rLen regTmp2 rOutLen) := by rw [hpc_su]; simpa [capLeafCode] using hLeaf 2 (by simp)
    have htg := (dispatchTagInv_leaf_get hNotU hClsL (by decide) (hk_eq ▸ hTag)).1
    obtain ⟨hOutZ, hOutO⟩ := not_protected_ne_zero_one hProtOut
    have hOutC := not_protected_ne_capReg hProtOut cls
    have hPDO2 : isPostDecOffset mode cls k = decide (cls.val = clsL.val) := by rw [hk_eq, hPDO 2 (by decide)]; simp
    have hPDO3 : isPostDecOffset mode cls (s + 3) = false := by rw [hPDO 3 (by decide)]; simp
    have stepQ : ∀ {c' : RAMCfg (linkRegs r_R r_A)},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
        CapCfgInv mode bootDonePC dBlocks BootInv c' ∧
        CapCfgB mode bootDonePC dBlocks cls capVal c' = c.data.regs (capReg cls) := fun {c'} hst => by
      obtain ⟨_, _, _, _, _, hpc', hd'⟩ := next_of_ramStepWithin hst hp
      obtain ⟨hI', hB'⟩ := ctx.mkInt c' (s + 3) (by pm_omega) (by pm_omega)
        (by simp [hd', Function.update_of_ne hOutZ.symm, ctx.hz])
        (by simp [hd', Function.update_of_ne hOutO.symm, ctx.ho]) (dispatchTagInv_leaf3 hNotU hClsL)
      exact ⟨hI', by rw [hB', hPDO3]; simp [hd', Function.update_of_ne hOutC.symm]⟩
    refine ⟨fun hst => let ⟨hI', hB'⟩ := stepQ hst; ⟨hI', by rw [hB', ctx.hBC]; pm_omega⟩, fun hq hDec hPq => ?_⟩
    rw [hp] at hq; injection hq with hq'; injection hq' with hptr hlen _ _; subst hptr; subst hlen
    by_cases hcls_eq : clsL = cls
    · subst hcls_eq; simp at hPDO2
      exact ⟨by rw [ctx.hBC, hPDO2]; simp, fun hst => by rw [(stepQ hst).2, ctx.hBC, hPDO2]; simp⟩
    · exact False.elim (leafBitTag_disjoint hcls_eq htg (hMode.decode_tag hCls hDec hPq))
  · have hp : p[c.pc]? = some (.jump (dPC + queryDispatchLen mode)) := by rw [hpc_su]; simpa [capLeafCode] using hLeaf 3 (by simp)
    have hPDO3 : isPostDecOffset mode cls k = false := by rw [hk_eq, hPDO 3 (by decide)]; simp
    refine ⟨fun {c'} hst => ?_, fun hq _ _ => by rw [hp] at hq; cases hq⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) (hpc' ▸ hDoneValid) (hd' ▸ ctx.hz) (hd' ▸ ctx.ho)
    exact ⟨hI', by rw [hB', ctx.hBC, hPDO3, hd']; simp⟩

private theorem capStep_set {dPC k k' : ℕ}
    (ctx : CapIntCtx r_R r_A mode bootDonePC dBlocks cls capVal dPC k BootInv c)
    (hk' : k' < queryDispatchLen mode)
    (hPD0 : isPostDecOffset mode cls k = false) (hPD1 : isPostDecOffset mode cls k' = false)
    (d : Fin (linkRegs r_R r_A)) (hdZ : regZero ≠ d) (hdO : regOne ≠ d) (hdC : capReg cls ≠ d)
    {ins : RAMInstr (linkRegs r_R r_A)} (hp : p[c.pc]? = some ins)
    (hne : ∀ ptr len o ol, ins ≠ .query ptr len o ol)
    (hStep : ∀ {c'}, RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      c'.pc = dPC + k' ∧ (∃ v, c'.data = c.data.set d v) ∧ DispatchTagInv mode k' c') :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c :=
  ⟨fun {c'} hst => by
    obtain ⟨hpc', ⟨_, hd'⟩, hT'⟩ := hStep hst
    obtain ⟨hI', hB'⟩ := ctx.mkInt c' k' hk' hpc'
      (by simp [hd', RAMData.set, Function.update_of_ne hdZ, ctx.hz])
      (by simp [hd', RAMData.set, Function.update_of_ne hdO, ctx.ho]) hT'
    exact ⟨hI', by rw [hB', ctx.hBC, hPD0, hPD1]; simp [hd', RAMData.set, Function.update_of_ne hdC]⟩,
   fun hq _ _ => by rw [hp] at hq; injection hq with hq'; exact absurd hq' (hne _ _ _ _)⟩

private theorem capStep_br {dPC k t f : ℕ}
    (ctx : CapIntCtx r_R r_A mode bootDonePC dBlocks cls capVal dPC k BootInv c)
    (ht : t < queryDispatchLen mode) (hf_lt : f < queryDispatchLen mode) (hf1 : k + 1 = f)
    (hPD0 : isPostDecOffset mode cls k = false) (hPDt : isPostDecOffset mode cls t = false)
    (hPDf : isPostDecOffset mode cls f = false)
    (hp : p[c.pc]? = some (.branch (.eq regTmp3 regZero) (dPC + t)))
    (hTrue : ∀ {c'}, c'.data = c.data → c.data.regs regTmp3 = 0 → DispatchTagInv mode t c')
    (hFalse : ∀ {c'}, c'.data = c.data → c.data.regs regTmp3 ≠ 0 → DispatchTagInv mode f c') :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c :=
  ⟨fun {c'} hst => by
    have := ctx.hpc_k
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp; simp only [evalCond, decide_eq_true_eq] at hpc'
    split_ifs at hpc' with hb
    · obtain ⟨hI', hB'⟩ := ctx.mkInt c' t ht (by pm_omega) (hd' ▸ ctx.hz) (hd' ▸ ctx.ho) (hTrue hd' (hb.trans ctx.hz))
      exact ⟨hI', by rw [hB', ctx.hBC, hPD0, hPDt, hd']⟩
    · obtain ⟨hI', hB'⟩ := ctx.mkInt c' f hf_lt (by pm_omega) (hd' ▸ ctx.hz) (hd' ▸ ctx.ho) (hFalse hd' (by rw [← ctx.hz]; exact hb))
      exact ⟨hI', by rw [hB', ctx.hBC, hPD0, hPDf, hd']⟩,
   fun hq _ _ => by rw [hp] at hq; cases hq⟩

private theorem capStep_bit0 {dPC k t0 : ℕ}
    (ctx : CapIntCtx r_R r_A mode bootDonePC dBlocks cls capVal dPC k BootInv c)
    (ht0 : t0 < queryDispatchLen mode) (h5 : 5 < queryDispatchLen mode) (hk2 : 2 ≤ k) (hk5 : k < 5)
    (hPD : ∀ j ∈ [2, 3, 4, 5, t0], isPostDecOffset mode cls j = false)
    (hp2 : p[dPC + 2]? = some (.load regCur regTmp1))
    (hp3 : p[dPC + 3]? = some (.bin .and regTmp3 regCur regOne))
    (hp4 : p[dPC + 4]? = some (.branch (.eq regTmp3 regZero) (dPC + t0)))
    (hG3 : k = 3 → c.data.regs regCur = c.data.mem (c.data.regs regTmp1))
    (hG4 : k = 4 → c.data.regs regTmp3 = (c.data.mem (c.data.regs regTmp1)) &&& 1)
    (hM3 : ∀ {c' : RAMCfg (linkRegs r_R r_A)}, c'.data.regs regCur = c'.data.mem (c'.data.regs regTmp1) → DispatchTagInv mode 3 c')
    (hM4 : ∀ {c' : RAMCfg (linkRegs r_R r_A)}, c'.data.regs regCur = c'.data.mem (c'.data.regs regTmp1) →
      c'.data.regs regTmp3 = (c'.data.mem (c'.data.regs regTmp1)) &&& 1 → DispatchTagInv mode 4 c')
    (hMt : ∀ {c' : RAMCfg (linkRegs r_R r_A)}, k = 4 → c'.data = c.data → (c.data.mem (c.data.regs regTmp1)).testBit 0 = false → DispatchTagInv mode t0 c')
    (hMf : ∀ {c' : RAMCfg (linkRegs r_R r_A)}, k = 4 → c'.data = c.data → (c.data.mem (c.data.regs regTmp1)).testBit 0 = true → DispatchTagInv mode 5 c') :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
  have := ctx.hpc_k
  obtain ⟨u, hu, hk_eq⟩ : ∃ u < 3, k = 2 + u := ⟨k - 2, by pm_omega, by pm_omega⟩
  have hpc_u : c.pc = dPC + (2 + u) := by pm_omega
  rcases u with _ | _ | _ | _ <;> try pm_omega
  · refine capStep_set ctx (by pm_omega) (hk_eq ▸ hPD 2 (by simp)) (hPD 3 (by simp))
      regCur (by npr_ne) (by npr_ne) (capReg_ne_sys_of cls (by decide)) (hpc_u ▸ hp2) (by simp) fun hst => ?_
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst (hpc_u ▸ hp2)
    exact ⟨by pm_omega, ⟨_, hd'⟩, hM3 (by simp [hd', RAMData.set, upd_sys_apply])⟩
  · refine capStep_set ctx (by pm_omega) (hk_eq ▸ hPD 3 (by simp)) (hPD 4 (by simp))
      regTmp3 (by npr_ne) (by npr_ne) (capReg_ne_sys_of cls (by decide)) (hpc_u ▸ hp3) (by simp) fun hst => ?_
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (hpc_u ▸ hp3)
    exact ⟨by pm_omega, ⟨_, hd'⟩, hM4
      (by simp [hd', RAMData.set, upd_sys_apply, hG3 hk_eq])
      (by simp [hd', RAMData.set, RAMBinOp.eval, upd_sys_apply, hG3 hk_eq, ctx.ho])⟩
  · have hE := hG4 hk_eq
    exact capStep_br ctx ht0 h5 (by pm_omega) (hk_eq ▸ hPD 4 (by simp)) (hPD t0 (by simp)) (hPD 5 (by simp)) (hpc_u ▸ hp4)
      (fun hd' h0 => hMt hk_eq hd' ((and_one_eq_zero_iff _).1 (hE ▸ h0)))
      (fun hd' hne => hMf hk_eq hd' (by cases hb : (c.data.mem (c.data.regs regTmp1)).testBit 0 with | false => exact absurd ((and_one_eq_zero_iff _).2 hb) (hE ▸ hne) | true => rfl))

private theorem capStep_bit1 {dPC k s t1 : ℕ} {b0 : Bool}
    (ctx : CapIntCtx r_R r_A mode bootDonePC dBlocks cls capVal dPC k BootInv c)
    (ht1 : t1 < queryDispatchLen mode) (hs3 : s + 3 < queryDispatchLen mode) (hsk : s ≤ k) (hks : k < s + 3)
    (hPD : ∀ j ∈ [s, s + 1, s + 2, s + 3, t1], isPostDecOffset mode cls j = false)
    (hp0 : p[dPC + s]? = some (.const regTmp3 2))
    (hp1 : p[dPC + (s + 1)]? = some (.bin .and regTmp3 regCur regTmp3))
    (hp2 : p[dPC + (s + 2)]? = some (.branch (.eq regTmp3 regZero) (dPC + t1)))
    (hG0 : k = s → (c.data.mem (c.data.regs regTmp1)).testBit 0 = b0 ∧ c.data.regs regCur = c.data.mem (c.data.regs regTmp1))
    (hG1 : k = s + 1 → (c.data.mem (c.data.regs regTmp1)).testBit 0 = b0 ∧ c.data.regs regCur = c.data.mem (c.data.regs regTmp1) ∧ c.data.regs regTmp3 = 2)
    (hG2 : k = s + 2 → (c.data.mem (c.data.regs regTmp1)).testBit 0 = b0 ∧ c.data.regs regTmp3 = (c.data.mem (c.data.regs regTmp1)) &&& 2)
    (hM1 : ∀ {c' : RAMCfg (linkRegs r_R r_A)}, (c'.data.mem (c'.data.regs regTmp1)).testBit 0 = b0 → c'.data.regs regCur = c'.data.mem (c'.data.regs regTmp1) → c'.data.regs regTmp3 = 2 → DispatchTagInv mode (s + 1) c')
    (hM2 : ∀ {c' : RAMCfg (linkRegs r_R r_A)}, (c'.data.mem (c'.data.regs regTmp1)).testBit 0 = b0 → c'.data.regs regTmp3 = (c'.data.mem (c'.data.regs regTmp1)) &&& 2 → DispatchTagInv mode (s + 2) c')
    (hMt : ∀ {c' : RAMCfg (linkRegs r_R r_A)}, (c'.data.mem (c'.data.regs regTmp1)).testBit 0 = b0 → (c'.data.mem (c'.data.regs regTmp1)).testBit 1 = false → DispatchTagInv mode t1 c')
    (hMf : ∀ {c' : RAMCfg (linkRegs r_R r_A)}, (c'.data.mem (c'.data.regs regTmp1)).testBit 0 = b0 → (c'.data.mem (c'.data.regs regTmp1)).testBit 1 = true → DispatchTagInv mode (s + 3) c') :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
  have := ctx.hpc_k
  obtain ⟨u, hu, hk_eq⟩ : ∃ u < 3, k = s + u := ⟨k - s, by pm_omega, by pm_omega⟩
  have hpc_u : c.pc = dPC + (s + u) := by pm_omega
  rcases u with _ | _ | _ | _ <;> try pm_omega
  · obtain ⟨htb0, hCurEq⟩ := hG0 hk_eq
    refine capStep_set ctx (by pm_omega) (hk_eq ▸ hPD s (by simp)) (hPD (s + 1) (by simp))
      regTmp3 (by npr_ne) (by npr_ne) (capReg_ne_sys_of cls (by decide)) (by rw [hpc_u]; simpa using hp0) (by simp) fun hst => ?_
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (by rw [hpc_u]; simpa using hp0)
    exact ⟨by pm_omega, ⟨_, hd'⟩, hM1 (by simpa [hd', RAMData.set, upd_sys_apply] using htb0)
      (by simp [hd', RAMData.set, upd_sys_apply, hCurEq])
      (by simp [hd', RAMData.set])⟩
  · obtain ⟨htb0, hCurEq, hT3Eq⟩ := hG1 hk_eq
    refine capStep_set ctx (by pm_omega) (hk_eq ▸ hPD (s + 1) (by simp)) (hPD (s + 2) (by simp))
      regTmp3 (by npr_ne) (by npr_ne) (capReg_ne_sys_of cls (by decide)) (hpc_u ▸ hp1) (by simp) fun hst => ?_
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (hpc_u ▸ hp1)
    exact ⟨by pm_omega, ⟨_, hd'⟩, hM2 (by simpa [hd', RAMData.set, upd_sys_apply] using htb0)
      (by simp [hd', RAMData.set, RAMBinOp.eval, upd_sys_apply, hCurEq, hT3Eq])⟩
  · obtain ⟨htb0, hAnd2⟩ := hG2 hk_eq
    exact capStep_br ctx ht1 hs3 (by pm_omega) (hk_eq ▸ hPD (s + 2) (by simp)) (hPD t1 (by simp)) (hPD (s + 3) (by simp)) (hpc_u ▸ hp2)
      (fun hd' h0 => hMt (hd' ▸ htb0) (hd' ▸ (and_two_eq_zero_iff _).1 (hAnd2 ▸ h0)))
      (fun hd' hne => hMf (hd' ▸ htb0) (hd' ▸ by cases hb : (c.data.mem (c.data.regs regTmp1)).testBit 1 with | false => exact absurd ((and_two_eq_zero_iff _).2 hb) (hAnd2 ▸ hne) | true => rfl))

private theorem isPostDecOffset_mem_false_all {mode : CapMode} {ks : List ℕ}
    (h : (List.finRange 4).all (fun cls => ks.all (fun k => !isPostDecOffset mode cls k)) = true)
    (cls : Fin 4) : ∀ k ∈ ks, isPostDecOffset mode cls k = false := fun k hk => by
  have h1 := List.all_eq_true.mp h cls (List.mem_finRange cls)
  have h2 := List.all_eq_true.mp h1 k hk
  simpa using h2

local macro "pd_false5" : tactic =>
  `(tactic| exact isPostDecOffset_mem_false_all (by decide) _)

local macro "mk_dtag" : tactic =>
  `(tactic| (
    dsimp only [DispatchTagInv]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | exact imp_of_beq_false rfl
      | exact imp3_of_beq_false rfl
      | (intro _; first
          | assumption
          | refine ⟨by assumption, imp_of_beq_false rfl⟩
          | refine ⟨by assumption, by assumption⟩
          | refine ⟨⟨by assumption, by assumption⟩, imp_of_beq_false rfl⟩
          | refine ⟨by assumption, by assumption, by assumption⟩)))

private theorem queryDispatchLen_ge3 (mode : CapMode) : 3 ≤ queryDispatchLen mode := by
  cases mode <;> decide

private theorem queryDispatchCode_zero {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (rLen rOutLen : Fin (linkRegs r_R r_A)) (abortPC dPC : ℕ)
    (h0 : 0 < (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC).length) :
    (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC)[0]'h0 =
      .const regTmp3 (min n_q (2 ^ w - 1)) := by
  cases mode <;> rfl

private theorem queryDispatchCode_one {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (rLen rOutLen : Fin (linkRegs r_R r_A)) (abortPC dPC : ℕ)
    (h1 : 1 < (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC).length) :
    (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC)[1]'h1 =
      .branch (.lt regTmp3 rLen) abortPC := by
  cases mode <;> rfl

private theorem capStep_inside {blk : DEntry r_R r_A}
    (hWF : WellFormedDispatchProg w n_q mode p bootDonePC dBlocks)
    (hMode : ModeSpec mode spec w clsPred) (hCls : cls.val < modeNumClasses mode)
    (hboot : ¬ c.pc < bootDonePC) (hz : c.data.regs regZero = 0) (ho : c.data.regs regOne = 1)
    (hf : findDBlock (queryDispatchLen mode) c.pc dBlocks = some blk)
    (hTag : DispatchTagInv mode (c.pc - blk.1) c) :
    CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := by
  obtain ⟨hmem, hge_d, hlt_d⟩ := findDBlock_some_mem hf
  rcases blk with ⟨dPC, rLen, rOutLen, abortPC⟩; dsimp at hge_d hlt_d hTag
  rcases hWF.blocks_ok (dPC, rLen, rOutLen, abortPC) hmem with ⟨hProg, hProtOut, _, _, _, hAbValid⟩
  have hDoneValid := validCapTarget_donePC hWF.blocks_ge hWF.blocks_disj hmem; dsimp at hDoneValid
  obtain ⟨k, hpc_k⟩ : ∃ k, c.pc = dPC + k := ⟨c.pc - dPC, by pm_omega⟩
  have hk_sub : c.pc - dPC = k := by pm_omega
  rw [hk_sub] at hTag
  have hk_lt : k < queryDispatchLen mode := by pm_omega
  have ctx : CapIntCtx r_R r_A mode bootDonePC dBlocks cls capVal dPC k BootInv c :=
    ⟨hpc_k, hz, ho, by simp [CapCfgB, hboot, hf, hk_sub], fun c' k' hk' hpc' hz' ho' hT' => by
      have hnot_b' : ¬ c'.pc < bootDonePC := by have := hWF.blocks_ge _ hmem; pm_omega
      have hf' := findDBlock_eq_some_of_mem hWF.blocks_disj hmem (pc := c'.pc) ⟨by pm_omega, by pm_omega⟩
      have hsub' : c'.pc - dPC = k' := by pm_omega
      exact ⟨by simp [CapCfgInv, hnot_b', hz', ho', hf', hsub', hT'], by simp [CapCfgB, hnot_b', hf', hsub']⟩⟩
  have hAtJ : ∀ j (hj : j < queryDispatchLen mode),
      p[dPC + j]? = some ((queryDispatchCode w n_q mode rLen rOutLen abortPC dPC)[j]'(by rw [queryDispatchCode_length]; exact hj)) :=
    fun j hj => hProg j (by rw [queryDispatchCode_length]; exact hj)
  have hLge3 := queryDispatchLen_ge3 mode
  by_cases hk0 : k = 0
  · have hp : p[c.pc]? = some (.const regTmp3 (min n_q (2 ^ w - 1))) := by
      rw [hpc_k, hk0, hAtJ 0 (by pm_omega), queryDispatchCode_zero]
    exact capStep_set ctx (k' := 1) (by pm_omega) (hk0 ▸ isPostDecOffset_lt3 mode cls (by decide))
      (isPostDecOffset_lt3 mode cls (by decide)) regTmp3 (by npr_ne) (by npr_ne) (capReg_ne_sys_of cls (by decide))
      hp (by simp) fun hst => by
        obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
        exact ⟨by pm_omega, ⟨_, hd'⟩, dispatchTagInv_lt3 mode (by decide) _⟩
  · by_cases hk1 : k = 1
    · have hp : p[c.pc]? = some (.branch (.lt regTmp3 rLen) abortPC) := by
        rw [hpc_k, hk1, hAtJ 1 (by pm_omega), queryDispatchCode_one]
      refine ⟨fun {c'} hst => ?_, fun hq _ _ => by rw [hp] at hq; cases hq⟩
      obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
      split_ifs at hpc'
      · obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) (hpc' ▸ hAbValid) (hd' ▸ hz) (hd' ▸ ho)
        exact ⟨hI', by rw [hB', ctx.hBC, hk1, isPostDecOffset_lt3 mode cls (by decide), hd']; simp⟩
      · obtain ⟨hI', hB'⟩ := ctx.mkInt c' 2 (by pm_omega) (by pm_omega) (hd' ▸ hz) (hd' ▸ ho) (dispatchTagInv_lt3 mode (by decide) c')
        exact ⟨hI', by rw [hB', ctx.hBC, hk1, isPostDecOffset_lt3 mode cls (by decide), isPostDecOffset_lt3 mode cls (by decide), hd']⟩
    · have hNotU : mode ≠ .uncapped := by intro hm; subst hm; simp [modeNumClasses] at hCls
      have lc : ∀ (clsL : Fin 4) (s : ℕ), leafOff mode clsL = s → clsL.val < modeNumClasses mode → s ≤ k → k < s + 4 →
          CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c :=
        fun clsL _ hs hClsL h1 h2 =>
          capStep_leaf (rLen := rLen) ctx hNotU hProg hMode hCls hProtOut hAbValid hDoneValid hTag clsL hClsL (hs ▸ h1) (hs ▸ h2)
      cases mode with
      | uncapped => exact absurd rfl hNotU
      | one => exact lc 0 2 rfl (by decide) (by pm_omega) (by dsimp [queryDispatchLen] at hk_lt; pm_omega)
      | twoSum =>
          by_cases hk5 : k < 5
          · exact capStep_bit0 ctx (t0 := 9) (by decide) (by decide) (by pm_omega) hk5 (by pd_false5)
              (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (by rw [show dPC + 9 = dPC + 2 + 7 by pm_omega]; exact hAtJ 4 (by decide))
              hTag.1 hTag.2.1 (fun h => by mk_dtag) (fun _ h => by mk_dtag)
              (fun _ hd' h0 => by rw [← hd'] at h0; mk_dtag)
              (fun _ hd' h1 => by rw [← hd'] at h1; mk_dtag)
          · by_cases hk9 : k < 9
            · exact lc 1 5 rfl (by decide) (by pm_omega) hk9
            · exact lc 0 9 rfl (by decide) (by pm_omega) (by dsimp [queryDispatchLen] at hk_lt; pm_omega)
      | threeRightSum =>
          by_cases hk5 : k < 5
          · exact capStep_bit0 ctx (t0 := 16) (by decide) (by decide) (by pm_omega) hk5 (by pd_false5)
              (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (by rw [show dPC + 16 = dPC + 2 + 14 by pm_omega]; exact hAtJ 4 (by decide))
              hTag.1 (fun h4 => (hTag.2.1 h4).2) (fun h => by mk_dtag) (fun h1 h2 => by mk_dtag)
              (fun _ hd' h0 => by rw [← hd'] at h0; mk_dtag)
              (fun h4 hd' h1 => by have hC := (hTag.2.1 h4).1; rw [← hd'] at h1 hC; mk_dtag)
          · by_cases hk8 : k < 8
            · exact capStep_bit1 ctx (s := 5) (t1 := 12) (b0 := true) (by decide) (by decide) (by pm_omega) hk8 (by pd_false5)
                (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (by rw [show dPC + 12 = dPC + 2 + 10 by pm_omega]; exact hAtJ 7 (by decide))
                hTag.2.2.1 hTag.2.2.2.1 hTag.2.2.2.2.1
                (fun h1 h2 h3 => by mk_dtag) (fun h1 h2 => by mk_dtag)
                (fun h1 h2 => by mk_dtag) (fun h1 h2 => by mk_dtag)
            · by_cases hk12 : k < 12
              · exact lc 2 8 rfl (by decide) (by pm_omega) hk12
              · by_cases hk16 : k < 16
                · exact lc 1 12 rfl (by decide) (by pm_omega) hk16
                · exact lc 0 16 rfl (by decide) (by pm_omega) (by dsimp [queryDispatchLen] at hk_lt; pm_omega)
      | fourSum2 =>
          by_cases hk5 : k < 5
          · exact capStep_bit0 ctx (t0 := 16) (by decide) (by decide) (by pm_omega) hk5 (by pd_false5)
              (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (by rw [show dPC + 16 = dPC + 2 + 14 by pm_omega]; exact hAtJ 4 (by decide))
              hTag.1 (fun h4 => (hTag.2.1 h4).2) (fun h => by mk_dtag) (fun h1 h2 => by mk_dtag)
              (fun h4 hd' h0 => by have hC := (hTag.2.1 h4).1; rw [← hd'] at h0 hC; mk_dtag)
              (fun h4 hd' h1 => by have hC := (hTag.2.1 h4).1; rw [← hd'] at h1 hC; mk_dtag)
          · by_cases hk8 : k < 8
            · exact capStep_bit1 ctx (s := 5) (t1 := 12) (b0 := true) (by decide) (by decide) (by pm_omega) hk8 (by pd_false5)
                (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (by rw [show dPC + 12 = dPC + 2 + 10 by pm_omega]; exact hAtJ 7 (by decide))
                hTag.2.2.1 hTag.2.2.2.1 hTag.2.2.2.2.1
                (fun h1 h2 h3 => by mk_dtag) (fun h1 h2 => by mk_dtag)
                (fun h1 h2 => by mk_dtag) (fun h1 h2 => by mk_dtag)
            · by_cases hk12 : k < 12
              · exact lc 3 8 rfl (by decide) (by pm_omega) hk12
              · by_cases hk16 : k < 16
                · exact lc 2 12 rfl (by decide) (by pm_omega) hk16
                · by_cases hk19 : k < 19
                  · exact capStep_bit1 ctx (s := 16) (t1 := 23) (b0 := false) (by decide) (by decide) (by pm_omega) hk19 (by pd_false5)
                      (hAtJ 16 (by decide)) (hAtJ 17 (by decide)) (by rw [show dPC + 23 = dPC + 2 + 21 by pm_omega]; exact hAtJ 18 (by decide))
                      hTag.2.2.2.2.2.2.2.1 hTag.2.2.2.2.2.2.2.2.1 hTag.2.2.2.2.2.2.2.2.2.1
                      (fun h1 h2 h3 => by mk_dtag) (fun h1 h2 => by mk_dtag)
                      (fun h1 h2 => by mk_dtag) (fun h1 h2 => by mk_dtag)
                  · by_cases hk23 : k < 23
                    · exact lc 1 19 rfl (by decide) (by pm_omega) hk23
                    · exact lc 0 23 rfl (by decide) (by pm_omega) (by dsimp [queryDispatchLen] at hk_lt; pm_omega)

end CapStepHelpers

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
  have hWF := hCap.wf_dispatch; have hBoot := hCap.boot_ok
  have hStepAll : ∀ {c : RAMCfg (linkRegs r_R r_A)}, CapCfgInv mode bootDonePC dBlocks BootInv c →
      CapStepPost spec w maxTime bootDonePC mode p dBlocks clsPred cls capVal BootInv c := fun {c} hInv => by
    by_cases hboot : c.pc < bootDonePC
    · have hBInv : BootInv c := by simpa [CapCfgInv, hboot] using hInv
      have hBC : CapCfgB mode bootDonePC dBlocks cls capVal c = capVal := by simp [CapCfgB, hboot]
      refine ⟨fun {c'} hst => ?_, fun {ptr len o ol _ _} hp _ _ => absurd hp (hBoot.no_query c.pc hboot ptr len o ol)⟩
      rcases hBoot.step_boot hboot hBInv hst with ⟨hlt', hBI'⟩ | ⟨heq', hz', ho', hcap'⟩
      · exact ⟨by simp [CapCfgInv, hlt', hBI'], by simp [CapCfgB, hlt', hboot]⟩
      · have hv' : ValidCapTarget bootDonePC (queryDispatchLen mode) (dBlocks.map Prod.fst) c'.pc :=
          ⟨by pm_omega, fun _ hd ⟨h1, _⟩ => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd; have := hWF.blocks_ge b hb; pm_omega⟩
        obtain ⟨hI', hB'⟩ := capCfg_of_validTarget (cls := cls) (capVal := capVal) (BootInv := BootInv) hv' hz' ho'
        exact ⟨hI', by rw [hB', hBC]; exact hcap'⟩
    · have hPost : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 ∧
          match findDBlock (queryDispatchLen mode) c.pc dBlocks with
          | none => True | some (dPC, _, _, _) => DispatchTagInv mode (c.pc - dPC) c := by simpa [CapCfgInv, hboot] using hInv
      rcases hPost with ⟨hz, ho, hTag⟩
      rcases hf : findDBlock (queryDispatchLen mode) c.pc dBlocks with _ | blk
      · exact capStep_outside hWF hboot hz ho hf
      · rw [hf] at hTag; exact capStep_inside hWF hCap.mode_ok hCap.cls_lt hboot hz ho hf hTag
  exact ⟨⟨fun hI hst => (hStepAll hI).1 hst |>.1, fun hI hst => (hStepAll hI).1 hst |>.2,
          fun hI hp _ _ hDec hPq => (hStepAll hI).2 hp hDec hPq⟩,
         fun c₀ hpc0 => by have hlt0 := hpc0 ▸ hBoot.bootDone_pos; exact ⟨by simp [CapCfgInv, hlt0, hBoot.init_inv c₀ hpc0], by simp [CapCfgB, hlt0]⟩⟩

theorem isQueryBoundP_evalRAMPhase_of_wellFormed {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q T bootDonePC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {dBlocks : List (DEntry r_R r_A)}
    {clsPred : Fin 4 → spec.Domain → Bool} {cls : Fin 4} {capVal : ℕ}
    {BootInv : RAMCfg (linkRegs r_R r_A) → Prop}
    (hCap : WellFormedCapProg spec w n_q T mode p bootDonePC dBlocks clsPred cls capVal BootInv)
    (snap : RAMSnapshot (linkRegs r_R r_A)) (bs : List Bool) :
    IsQueryBoundP (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)
      (fun t => liftPred (clsPred cls) t = true) capVal :=
  let ⟨hB, hInit⟩ := wellFormedCapProg_cfgQueryBudget hCap
  isQueryBoundP_evalRAMPhase_of_cfgBudget hB fun c₀ hL =>
    hInit c₀ (by unfold ramLoad at hL; dsimp at hL; split_ifs at hL; cases hL; rfl)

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
      (fun t => liftPred (clsPred cls) t = true) capVal :=
  let ⟨hB, hInit⟩ := wellFormedCapProg_cfgQueryBudget hCap
  isQueryBoundP_evalOracleRAM_of_cfgBudget hB fun c₀ hL =>
    hInit c₀ (by unfold ramLoad at hL; dsimp at hL; split_ifs at hL; cases hL; rfl)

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
  · have hlt : a - base < ws.length := by pm_omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact hWs ws[a - base] (List.getElem_mem hlt)
  · exact hMem a

theorem ramDataFits_empty (w r : ℕ) :
    RAMDataFits w (RAMSnapshot.empty r).data :=
  ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩

theorem ramDataFits_ramLoad {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hSnap : RAMDataFits w snap.data) (hLoad : ramLoad w snap bs = some c₀) :
    RAMDataFits w c₀.data := by
  unfold ramLoad at hLoad; dsimp at hLoad; split_ifs at hLoad with hFits; cases hLoad
  exact ⟨hSnap.1, writeWords_lt_of_mem_lt hSnap.2 fun _ hu =>
    (List.mem_cons.1 hu).elim (· ▸ hFits.1) (packBits_mem_lt bs)⟩

theorem ramDataFits_ramStep {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hFits : RAMDataFits w c.data)
    (hst : st ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    (∀ c', st = .next c' → RAMDataFits w c'.data) ∧
    (∀ out c', st = .halt out c' → RAMDataFits w c'.data) := by
  have setFits : ∀ (d : Fin r) (v : ℕ), Fits w v → RAMDataFits w (c.data.set d v) := fun d v hF =>
    ⟨fun i => by by_cases hi : i = d <;> simp [RAMData.set, hi, show v < 2 ^ w from hF, hFits.1 i], hFits.2⟩
  unfold ramStep at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst; subst hst; simp
  · rw [hp] at hst
    cases instr with
    | const d v | bin _ d _ _ =>
        dsimp at hst; split_ifs at hst with hF <;> simp at hst <;> subst hst
        · exact ⟨fun _ h => by cases h; exact setFits d _ hF, by simp⟩
        · simp
    | copy d s => simp at hst; subst hst; exact ⟨fun _ h => by cases h; exact setFits d _ (hFits.1 s), by simp⟩
    | load d _ => simp at hst; subst hst; exact ⟨fun _ h => by cases h; exact setFits d _ (hFits.2 _), by simp⟩
    | store a s =>
        simp at hst; subst hst
        exact ⟨fun _ h => by cases h; exact ⟨hFits.1, fun x => by by_cases hx : x = c.data.regs a <;> simp [hx, hFits.1 s, hFits.2 x]⟩, by simp⟩
    | jump _ | branch _ _ => simp at hst; subst hst; exact ⟨fun _ h => by cases h; exact hFits, by simp⟩
    | rand d _ =>
        dsimp at hst; rw [mem_support_bind_iff] at hst; obtain ⟨v, -, hv⟩ := hst
        split_ifs at hv with hF <;> simp only [support_pure, Set.mem_singleton_iff] at hv <;> subst hv
        · exact ⟨fun _ h => by cases h; exact setFits d v.val hF, by simp⟩
        · simp
    | query _ _ _ outLen =>
        dsimp at hst; split_ifs at hst
        · split at hst
          · simp at hst; subst hst; simp
          · rw [mem_support_bind_iff] at hst; obtain ⟨_, -, hans⟩ := hst
            split_ifs at hans with hFO <;> simp only [support_pure, Set.mem_singleton_iff] at hans <;> subst hans
            · exact ⟨fun _ h => by cases h; exact ⟨(setFits outLen _ hFO.1).1, writeWords_lt_of_mem_lt hFits.2 (fun _ => packBits_mem_lt _)⟩, by simp⟩
            · simp
        · simp at hst; subst hst; simp
    | «macro» _ _ _ _ _ => dsimp at hst; split_ifs at hst <;> simp [RAMMacros.none] at hst <;> subst hst <;> simp
    | halt _ _ =>
        dsimp at hst; split_ifs at hst <;> simp only [support_pure, Set.mem_singleton_iff] at hst <;> subst hst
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
  rcases hp : p[c.pc]? with _ | _
  · simp [hp] at hst; subst hst; simp
  · simp only [hp] at hst; split_ifs at hst
    · rw [mem_support_bind_iff] at hst; obtain ⟨s, hs0, hs1⟩ := hst
      have hd := ramDataFits_ramStep hFits hs0
      cases s with
      | next c₁ =>
          dsimp at hs1; split_ifs at hs1 <;> simp only [support_pure, Set.mem_singleton_iff] at hs1 <;> subst hs1
          · exact ⟨fun _ h => by cases h; exact hd.1 c₁ rfl, by simp⟩
          · simp
      | halt out c₁ =>
          dsimp at hs1; split_ifs at hs1 <;> simp only [support_pure, Set.mem_singleton_iff] at hs1 <;> subst hs1
          · exact ⟨by simp, fun _ _ h => by cases h; exact hd.2 out c₁ rfl⟩
          · simp
      | fault => simp at hs1; subst hs1; simp
    · simp at hst; subst hst; simp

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
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specAnsAt spec ansBudget)) :=
  QueryImpl.mk fun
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
  by_contra hContra; apply hNoFault; unfold ramStepWithin ramStep; simp only [hp]
  split_ifs with hpre hFitsA
  · cases hDec : BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
    | none => simp [supportAnsAt]
    | some qr =>
        obtain ⟨a₀, ha₀⟩ := hNE qr.1; rw [bind_assoc]
        refine mem_supportAnsAt_query_inr_bind qr.1 a₀ ha₀ _ ?_
        split_ifs with hFitsOut
        · simp only [pure_bind]; split_ifs with hTimeOut
          · exfalso; apply hContra
            let bits := BitCodec.encode (⟨qr.1, a₀⟩ : Σ q : spec.Domain, spec.Range q)
            refine ⟨RAMCfg.mk (c.pc + 1)
              ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) (packBits w bits)⟩
              (c.time + 1 + wordsFor w (c.data.regs len) + (packBits w bits).length) (c.queries + 1)
              (c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                Finset.Ico (c.data.regs outR) (c.data.regs outR + (packBits w bits).length)), ?_, rfl, Finset.subset_union_left⟩
            unfold ramStepWithin ramStep
            simp only [hp, hpre, ite_true, hFitsA, hDec, bind_assoc]
            exact mem_supportAnsAt_query_inr_bind qr.1 a₀ ha₀ _ (by simp [bits, hFitsOut, hTimeOut, supportAnsAt])
          · simp [supportAnsAt]
        · simp [supportAnsAt]
  all_goals simp [supportAnsAt]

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
  | 0, _, h => by obtain ⟨_, _, hEq, -⟩ := h none (by simp [ramRunWithin, supportAnsAt]); cases hEq
  | fuel + 1, c, h => by
      obtain ⟨o₀, ho₀⟩ := supportAnsAt_nonempty hNE
        (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c)
      obtain ⟨_, _, rfl, ht₀, hq₀, hs₀, -, hm₀⟩ := h o₀ ho₀
      obtain ⟨hct, hcq, hcs⟩ := ramRunWithin_mono (supportAnsAt_subset_support ansBudget _ ho₀)
      have hLift : ∀ {st o}, st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
          o ∈ supportAnsAt (spec := spec) ansBudget ((fun s => match s with
            | .next c' => ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c'
            | .halt out c' => pure (some (out, c')) | .fault => pure none) st) →
          o ∈ supportAnsAt (spec := spec) ansBudget
            (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c) :=
        fun {st o} hst ho => by simp only [ramRunWithin, supportAnsAt_bind, Set.mem_iUnion]; exact ⟨st, hst, ho⟩
      have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := fun hf => by
        obtain ⟨_, _, hEq, -⟩ := h none (hLift hf (by simp [supportAnsAt])); cases hEq
      have hPreOK : ramQueryPreOK w p Q S memOK c := by
        unfold ramQueryPreOK; rcases hp : p[c.pc]? with _ | instr
        · trivial
        · cases instr with
          | query ptr len outR outLen =>
              obtain ⟨c₁, hc₁, hq₁, hSub₁⟩ := query_step_has_short_next_at hNE hp hNoFault
              obtain ⟨o₁, ho₁⟩ := supportAnsAt_nonempty hNE (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c₁)
              obtain ⟨_, _, rfl, -, hq_end, hs_end, -, hm_end⟩ := h o₁ (hLift hc₁ ho₁)
              obtain ⟨_, hcq₁, hcs₁⟩ := ramRunWithin_mono (supportAnsAt_subset_support ansBudget _ ho₁)
              have hSubEnd := hSub₁.trans hcs₁
              exact ⟨by pm_omega, (Finset.card_le_card hSubEnd).trans hs_end, hMemDown hSubEnd hm_end⟩
          | _ => trivial
      refine ⟨hct.trans ht₀, hcq.trans hq₀, (Finset.card_le_card hcs).trans hs₀,
        hMemDown hcs hm₀, hPreOK, fun st hst => ?_⟩
      cases st with
      | fault => exact hNoFault hst
      | next c' => exact ramRunHaltsAt_of_supportAnsAt spec hNE hMemDown fun o ho => h o (hLift hst ho)
      | halt out c' =>
          obtain ⟨_, _, hEq, ht', hq', hs', hp', hm'⟩ := h (some (out, c')) (hLift hst (by simp [supportAnsAt]))
          injection hEq with hEq'; rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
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

private theorem relocDBlocksAux_ge {r_R r_A : ℕ} (mode : CapMode) (abortPC : ℕ) :
    ∀ (c : ℕ) (rm : RAMProgram r_R) (b : DEntry r_R r_A),
      b ∈ relocDBlocksAux (r_A := r_A) mode abortPC c rm → c + 7 ≤ b.1
  | _, [], _, hb => by simp [relocDBlocksAux] at hb
  | c, ins :: tl, b, hb => by
      have hp := relocInstrLen_pos mode ins
      cases ins with
      | query _ _ _ _ =>
          rcases List.mem_cons.1 hb with rfl | hb'
          · exact le_rfl
          · have := relocDBlocksAux_ge mode abortPC (c + relocQueryLen mode) tl b hb'
            simp [relocQueryLen] at this; pm_omega
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
      | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          dsimp [relocDBlocksAux] at hb
          have := relocDBlocksAux_ge mode abortPC _ tl b hb; pm_omega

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
      obtain ⟨hSeg, hRest⟩ := ProgAt.split_append hProg; rw [relocInstr_length] at hRest
      obtain ⟨hB_rest, hP_rest⟩ := relocDBlocksAux_bounds w n_q mode p_R basePC exitPC abortPC
        (curPC + relocInstrLen mode instr) rest hRest
      have hPos := relocInstrLen_pos mode instr
      cases instr with
      | query ptr len outR outLen =>
          simp only [relocDBlocksAux, List.map_cons, List.pairwise_cons]
          obtain ⟨_, hDisp⟩ := ProgAt.split_append hSeg; simp only [queryAddrPre_length] at hDisp
          refine ⟨fun blk hmem => ?_, ⟨fun _ hd₂ => ?_, hP_rest⟩⟩
          · rcases List.mem_cons.1 hmem with rfl | hm'
            · exact ⟨le_rfl, by simp [relocInstrLen, relocQueryLen]; pm_omega, hDisp,
                not_isProtectedCapReg_fR outLen, by npr_ne, by npr_ne, not_isProtectedCapReg_fR len, rfl⟩
            · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hB_rest blk hm'
              exact ⟨by simp [relocInstrLen] at h1; pm_omega, by simp [List.sum_cons, relocInstrLen] at h2 ⊢; pm_omega, h3, h4, h5, h6, h7, h8⟩
          · obtain ⟨b₂, hb₂, rfl⟩ := List.mem_map.1 hd₂
            have h1 := (hB_rest b₂ hb₂).1; simp [relocInstrLen, relocQueryLen] at h1; left; pm_omega
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
      | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          dsimp [relocDBlocksAux]
          exact ⟨fun blk hm => let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hB_rest blk hm
            ⟨by pm_omega, by simp [List.sum_cons]; pm_omega, h3, h4, h5, h6, h7, h8⟩, hP_rest⟩

private theorem relocOff_le_sum {r_R : ℕ} (mode : CapMode) :
    ∀ (p_R : RAMProgram r_R) (t : ℕ),
      relocOff mode p_R t ≤ (p_R.map (relocInstrLen mode)).sum
  | [], _ | _ :: _, 0 => by simp [relocOff]
  | _ :: tl, t + 1 => by
      simp only [relocOff, List.take_succ_cons, List.map_cons, List.sum_cons]
      have := relocOff_le_sum mode tl t; unfold relocOff at this; pm_omega

private theorem relocOff_not_inside_aux {r_R r_A : ℕ} (mode : CapMode) (abortPC : ℕ) :
    ∀ (curPC : ℕ) (rem : RAMProgram r_R) (t : ℕ),
      t < rem.length →
      ∀ dPC ∈ (relocDBlocksAux (r_R := r_R) (r_A := r_A) mode abortPC curPC rem).map Prod.fst,
        ¬ (dPC < curPC + ((rem.take t).map (relocInstrLen mode)).sum ∧
          curPC + ((rem.take t).map (relocInstrLen mode)).sum < dPC + queryDispatchLen mode)
  | _, [], _, ht, _, _ => by simp at ht
  | curPC, instr :: rest, 0, _, _, hdPC => by
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hdPC
      have := relocDBlocksAux_ge mode abortPC curPC (instr :: rest) blk hblk; pm_omega
  | curPC, instr :: rest, t + 1, ht, dPC, hdPC => by
      have ht' : t < rest.length := by simp at ht; pm_omega
      rw [show curPC + (((instr :: rest).take (t + 1)).map (relocInstrLen mode)).sum =
        (curPC + relocInstrLen mode instr) + ((rest.take t).map (relocInstrLen mode)).sum by
        simp [List.take_succ_cons, Nat.add_assoc]]
      cases instr with
      | query _ _ _ _ =>
          simp only [relocDBlocksAux, List.map_cons, List.mem_cons] at hdPC
          rcases hdPC with rfl | hdRest
          · simp [relocInstrLen, relocQueryLen]; pm_omega
          · exact relocOff_not_inside_aux mode abortPC (curPC + relocQueryLen mode) rest t ht' dPC hdRest
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
      | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          dsimp [relocDBlocksAux] at hdPC
          exact relocOff_not_inside_aux mode abortPC (curPC + relocInstrLen mode _) rest t ht' dPC hdPC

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
  obtain ⟨hBounds, hDisj⟩ := relocDBlocksAux_bounds w n_q mode p_R basePC exitPC abortPC basePC p_R hProg
  have hRelTargetValid : ∀ t, ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs
      (relocTarget mode p_R basePC abortPC t) := fun t => by
    unfold relocTarget; split_ifs with ht
    · refine ⟨by pm_omega, fun dPC hd ⟨h1, h2⟩ => ?_⟩
      by_cases hIn : dPC ∈ (relocDBlocks (r_A := r_A) mode p_R basePC abortPC).map Prod.fst
      · exact relocOff_not_inside_aux mode abortPC basePC p_R t ht dPC hIn ⟨h1, h2⟩
      · have hSep := hSepDPCs dPC hd hIn; have hOffLe := relocOff_le_sum mode p_R t
        rw [relocProg_length] at hSep; pm_omega
    · exact hAbValid
  refine ⟨fun blk hm => let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hBounds blk hm
      by rw [relocProg_length]; exact ⟨by pm_omega, h2, h3, h4, h5, h6, h7, h8 ▸ hAbValid⟩,
    hDisj, fun pc hpc hge hlt hOut => ?_⟩
  have hInertAux : ∀ (curPC : ℕ) (rem : RAMProgram r_R),
      basePC ≤ curPC →
      curPC + (rem.map (relocInstrLen mode)).sum ≤ basePC + (p_R.map (relocInstrLen mode)).sum →
      ProgAt p_L curPC (relocProgAux w n_q mode p_R basePC exitPC abortPC curPC rem) →
      (∀ b ∈ relocDBlocksAux (r_A := r_A) mode abortPC curPC rem, b.1 ∈ allDPCs) →
      (∀ dPC ∈ allDPCs, dPC ∉ (relocDBlocksAux (r_A := r_A) mode abortPC curPC rem).map Prod.fst →
        dPC + queryDispatchLen mode ≤ curPC ∨ curPC + (rem.map (relocInstrLen mode)).sum ≤ dPC) →
      ∀ pc (hpc : pc < p_L.length), curPC ≤ pc → pc < curPC + (rem.map (relocInstrLen mode)).sum →
        (∀ dPC ∈ allDPCs, ¬ (dPC ≤ pc ∧ pc < dPC + queryDispatchLen mode)) →
        CapInertInstr bootDonePC (queryDispatchLen mode) allDPCs p_L[pc] := by
    intro curPC rem; induction rem generalizing curPC with
    | nil => intros _ _ _ _ _ _ _ _ h2; simp at h2; pm_omega
    | cons instr rest ih =>
        intro hCurGe hCurEnd hP hSubR hSepR pc hpc hge hlt hOut
        obtain ⟨hSeg, hRest⟩ := ProgAt.split_append hP; rw [relocInstr_length] at hRest
        obtain ⟨hBRest, _⟩ := relocDBlocksAux_bounds w n_q mode p_R basePC exitPC abortPC (curPC + relocInstrLen mode instr) rest hRest
        by_cases hInSeg : pc < curPC + relocInstrLen mode instr
        · obtain ⟨j, hj, hpc_j⟩ : ∃ j < relocInstrLen mode instr, pc = curPC + j := ⟨pc - curPC, by pm_omega, by pm_omega⟩
          rw [Option.some.inj ((List.getElem?_eq_getElem hpc).symm.trans (hpc_j ▸ hSeg j (by rw [relocInstr_length]; exact hj)))]
          cases instr with
          | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
              have hj0 : j = 0 := by simp [relocInstrLen] at hj; pm_omega
              subst hj0; simpa [CapInertInstr, relocInstr] using not_isProtectedCapReg_fR (r_A := r_A) d
          | load d _ =>
              rcases j with _ | _ | _
              · simp [CapInertInstr, relocInstr, isProtectedCapReg, regTmp1, sysReg, Fin.ext_iff]
              · simpa [CapInertInstr, relocInstr] using not_isProtectedCapReg_fR (r_A := r_A) d
              · simp [relocInstrLen] at hj
          | store _ _ =>
              rcases j with _ | _ | _
              · simp [CapInertInstr, relocInstr, isProtectedCapReg, regTmp1, sysReg, Fin.ext_iff]
              · simp [CapInertInstr, relocInstr]
              · simp [relocInstrLen] at hj
          | jump t =>
              have hj0 : j = 0 := by simp [relocInstrLen] at hj; pm_omega
              subst hj0; simpa [CapInertInstr, relocInstr] using hRelTargetValid t
          | branch cnd t =>
              have hj0 : j = 0 := by simp [relocInstrLen] at hj; pm_omega
              subst hj0; cases cnd <;> simpa [CapInertInstr, relocInstr] using hRelTargetValid t
          | «macro» _ _ _ _ _ =>
              have hj0 : j = 0 := by simp [relocInstrLen] at hj; pm_omega
              subst hj0; simp [CapInertInstr, relocInstr]
          | halt _ _ =>
              have hValid3 : ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs (curPC + 3) :=
                ⟨by pm_omega, fun dPC hd ⟨h1, h2⟩ => by
                  by_cases hm' : dPC ∈ (relocDBlocksAux (r_A := r_A) mode abortPC (curPC + 5) rest).map Prod.fst
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm'; have := (hBRest b hb).1; simp [relocInstrLen] at this; pm_omega
                  · have hS := hSepR dPC hd hm'; simp [List.sum_cons, relocInstrLen] at hS; pm_omega⟩
              rcases j with _ | _ | _ | _ | _ | _
              · simp [CapInertInstr, relocInstr, relocHaltCode, isProtectedCapReg, regOutPtr, sysReg, Fin.ext_iff]
              · simpa [CapInertInstr, relocInstr, relocHaltCode] using hValid3
              · simp [CapInertInstr, relocInstr, relocHaltCode, isProtectedCapReg, regOutPtr, sysReg, Fin.ext_iff]
              · simp [CapInertInstr, relocInstr, relocHaltCode, isProtectedCapReg, regOutLen, sysReg, Fin.ext_iff]
              · simpa [CapInertInstr, relocInstr, relocHaltCode] using hExitValid
              · simp [relocInstrLen] at hj; pm_omega
          | query ptr len outR outLen =>
              have hdIn : curPC + 7 ∈ allDPCs := hSubR (curPC + 7, fR len, fR outLen, abortPC) (by simp [relocDBlocksAux])
              have hj7 : j < 7 := by by_contra hge7; exact hOut (curPC + 7) hdIn ⟨by pm_omega, by simp [relocInstrLen, relocQueryLen] at hj; pm_omega⟩
              have hValidPre : ∀ u ≤ 7, ValidCapTarget bootDonePC (queryDispatchLen mode) allDPCs (curPC + u) := fun u hu =>
                ⟨by pm_omega, fun dPC hd ⟨h1, h2⟩ => by
                  by_cases heqD : dPC = curPC + 7
                  · pm_omega
                  · by_cases hm' : dPC ∈ (relocDBlocksAux (r_A := r_A) mode abortPC (curPC + relocQueryLen mode) rest).map Prod.fst
                    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm'; have := (hBRest b hb).1; simp [relocInstrLen, relocQueryLen] at this; pm_omega
                    · have hS := hSepR dPC hd (by simp [relocDBlocksAux, heqD, hm'])
                      have hPosD : 3 ≤ queryDispatchLen mode := by cases mode <;> decide
                      simp [List.sum_cons, relocInstrLen, relocQueryLen] at hS; pm_omega⟩
              rcases j with _ | _ | _ | _ | _ | _ | _ | _
              · simp [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre, isProtectedCapReg, regTmp1, sysReg, Fin.ext_iff]
              · simpa [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre] using hValidPre 3 (by decide)
              · simp [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre, isProtectedCapReg, regTmp1, sysReg, Fin.ext_iff]
              · simp [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre, isProtectedCapReg, regTmp2, sysReg, Fin.ext_iff]
              · simpa [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre] using hValidPre 6 (by decide)
              · simpa [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre] using hValidPre 7 (by decide)
              · simp [CapInertInstr, relocInstr, relocQueryCode, queryAddrPre, isProtectedCapReg, regTmp2, sysReg, Fin.ext_iff]
              · pm_omega
        · refine ih (curPC + relocInstrLen mode instr) (by pm_omega) (by simp [List.sum_cons] at hCurEnd; pm_omega) hRest
            (fun b hb => hSubR b (by cases instr <;> first | exact List.mem_cons_of_mem _ hb | exact hb))
            (fun dPC hd hnot => by
              have hPosI := relocInstrLen_pos mode instr
              cases instr with
              | query _ _ _ _ =>
                  by_cases heqD : dPC = curPC + 7
                  · left; subst heqD; simp [relocInstrLen, relocQueryLen]; pm_omega
                  · rcases hSepR dPC hd (by
                      simp only [relocDBlocksAux, List.map_cons, List.mem_cons, not_or]
                      exact ⟨heqD, by simpa [relocInstrLen] using hnot⟩) with hL | hR
                    · left; pm_omega
                    · right; simp [List.sum_cons] at hR; pm_omega
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
              | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
                  dsimp [relocDBlocksAux] at hSepR
                  rcases hSepR dPC hd hnot with hL | hR
                  · left; pm_omega
                  · right; simp [List.sum_cons] at hR; pm_omega)
            pc hpc (by pm_omega) (by simp [List.sum_cons] at hlt; pm_omega) hOut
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
  have hp := hProg c.pc (by simp; exact hpc); rw [Nat.zero_add] at hp
  rcases hpc_eq : c.pc with _ | _ | _ | _ | _ | _ | _ <;> try pm_omega
  all_goals
    simp [hpc_eq, constBootHeader] at hp
    obtain ⟨_, hpc', _⟩ := next_of_ramStepWithin hst (by simpa [hpc_eq] using hp); pm_omega

theorem boot_step_pc_clamp {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {cap0 cap1 cap2 cap3 : ℕ}
    (hProg : ProgAt p 0 (clampBootHeader w cap0 cap1 cap2 cap3))
    {c c' : RAMCfg (linkRegs r_R r_A)}
    (hpc : c.pc < 14)
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc < 14 ∨ c'.pc = 14 := by
  have hp := hProg c.pc (by simp; exact hpc); rw [Nat.zero_add] at hp
  rcases hpc_eq : c.pc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try pm_omega
  all_goals
    simp [hpc_eq, clampBootHeader, clampCapCode] at hp
    first
      | (obtain ⟨_, hpc', _⟩ := next_of_ramStepWithin hst (by simpa [hpc_eq] using hp); pm_omega)
      | (obtain ⟨hpc', _⟩ := next_of_ramStepWithin hst (by simpa [hpc_eq] using hp); (try split_ifs at hpc'); all_goals pm_omega)

/-! ## 6c. Relocation block execution helpers (`queryAddrPre`, `queryDispatchCode`, `relocHaltCode`) -/

theorem unpackWords_bank_eq {w bankBase bankSize : ℕ} {mem_R mem_L : ℕ → ℕ}
    {ptr len : ℕ} (hMem : ∀ addr < bankSize, mem_L (bankBase + addr) = mem_R addr)
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < bankSize) :
    unpackWords w mem_L (if len = 0 then bankBase else ptr + bankBase) len =
      unpackWords w mem_R ptr len := by
  by_cases hlen : len = 0
  · subst hlen; simp [unpackWords, wordsFor_zero]
  · rw [ite_eq_right_iff.2 fun h => absurd h hlen]; unfold unpackWords; congr 1
    refine List.flatMap_congr fun i hi => ?_
    have hlt := hRange (ptr + i) (Finset.mem_Ico.2 ⟨by pm_omega, by have := List.mem_range.1 hi; pm_omega⟩)
    rw [show ptr + bankBase + i = bankBase + (ptr + i) by pm_omega, hMem (ptr + i) hlt]

theorem writeWords_bank_eq {bankBase bankSize outR : ℕ} {mem_R mem_L : ℕ → ℕ} {ws : List ℕ}
    (hMem : ∀ addr < bankSize, mem_L (bankBase + addr) = mem_R addr)
    (hRange : ∀ x ∈ Finset.Ico outR (outR + ws.length), x < bankSize) :
    let outL := if outR < bankSize then outR + bankBase else bankBase
    (∀ addr < bankSize, writeWords mem_L outL ws (bankBase + addr) = writeWords mem_R outR ws addr) ∧
    (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
      writeWords mem_L outL ws addr = mem_L addr) := by
  dsimp only; by_cases hout : outR < bankSize
  · simp only [hout, ↓reduceIte]
    refine ⟨fun addr haddr => ?_, fun addr hOut => writeWords_out _ _ _ _ ?_⟩
    · unfold writeWords; by_cases hr : outR ≤ addr ∧ addr < outR + ws.length
      · have hrL : outR + bankBase ≤ bankBase + addr ∧ bankBase + addr < outR + bankBase + ws.length := ⟨by pm_omega, by pm_omega⟩
        simp only [hrL, hr, and_self, ↓reduceIte]; congr 1; pm_omega
      · simp [show ¬ (outR + bankBase ≤ bankBase + addr ∧ bankBase + addr < outR + bankBase + ws.length) by pm_omega, hr, hMem addr haddr]
    · by_contra hNot
      have := hRange (addr - bankBase) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩); pm_omega
  · simp only [hout, ↓reduceIte]
    have hws0 : ws = [] := by cases ws with | nil => rfl | cons _ _ => exact absurd (hRange outR (Finset.mem_Ico.2 ⟨le_rfl, by simp⟩)) hout
    subst hws0; exact ⟨fun addr haddr => by simp [writeWords, hMem addr haddr], fun _ _ => by simp [writeWords]⟩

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
    simpa [c₁, hpc] using exec_copy (spec := spec) c (hpc ▸ hp0) hb (by pm_omega)
  by_cases hlen0 : c.data.regs (fR len) = 0
  · exact ⟨_, hs0.trans (exec_branch_eq_true c₁ hp1
      (by simp [c₁, RAMData.set, Function.update_of_ne hNeL, Function.update_of_ne hNeZ, hlen0, hz]) (by dsimp [c₁]; pm_omega)),
      rfl, rfl, rfl, rfl, by dsimp [c₁]; pm_omega, by simp [c₁, RAMData.set, hlen0],
      fun rg hne => by simp [c₁, RAMData.set, Function.update_of_ne hne]⟩
  · let c₂ := RAMCfg.mk (basePC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
    have hs1 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₁ hp1
      (by simp [c₁, RAMData.set, Function.update_of_ne hNeL, Function.update_of_ne hNeZ, hlen0, hz]) (by dsimp [c₁]; pm_omega)
    have hPtrLt := hPtr (by pm_omega)
    have hs2 := exec_bin (spec := spec) (w := w) (maxTime := maxTime) (v := c.data.regs (fR ptr) + bankBase) c₂ hp2
      (by simp [c₂, c₁, RAMData.set, RAMBinOp.eval, Function.update_of_ne hNeP, Function.update_of_ne hNeB, hb])
      (by unfold Fits; pm_omega) (by dsimp [c₂, c₁]; pm_omega)
    exact ⟨_, hs0.trans (hs1.trans hs2), rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; pm_omega,
      by simp [RAMData.set, hlen0], fun rg hne => by simp [c₂, c₁, RAMData.set, Function.update_of_ne hne]⟩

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
      c'.pc = basePC + 7 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 6 ∧
      c'.data.regs regTmp1 =
        (if c.data.regs (fR len) = 0 then bankBase else c.data.regs (fR ptr) + bankBase) ∧
      c'.data.regs regTmp2 =
        (if c.data.regs (fR outR) < bankSize then c.data.regs (fR outR) + bankBase else bankBase) ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regTmp1 → rg ≠ regTmp2 →
        c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ j (hj : j < 7), p[basePC + j]? = some ((queryAddrPre (fR ptr) (fR len) (fR outR) basePC)[j]'(by simp [queryAddrPre]; pm_omega)) :=
    fun j hj => hProg j (by simp [queryAddrPre]; pm_omega)
  obtain ⟨c_mid, hsMid, hpcM, hmemM, hqM, htcM, htM, hT1M, hFrM⟩ :=
    bankAddrLenZero_exec (spec := spec) (w := w) (maxTime := maxTime) (dst := regTmp1)
      (by simpa [queryAddrPre] using hp 0 (by decide)) (by simpa [queryAddrPre] using hp 1 (by decide))
      (by simpa [queryAddrPre] using hp 2 (by decide))
      (by npr_ne) (by npr_ne) (by npr_ne) (by npr_ne) c hpc (by pm_omega) hz hb hFit hPtr
  let c₄ := RAMCfg.mk (basePC + 4) (c_mid.data.set regTmp2 bankBase) (c_mid.time + 1) c_mid.queries c_mid.touched
  have hs3 : ramExec (spec := spec) w p maxTime c_mid = ramExec (spec := spec) w p maxTime c₄ := by
    simpa [c₄, hpcM, show basePC + 3 + 1 = basePC + 4 by pm_omega] using
      exec_copy (spec := spec) (v := bankBase) c_mid (by rw [hpcM]; simpa [queryAddrPre] using hp 3 (by decide))
        ((hFrM regBank (by npr_ne)).trans hb) (by pm_omega)
  by_cases houtLt : c.data.regs (fR outR) < bankSize
  · let c₅ := RAMCfg.mk (basePC + 6) c₄.data (c₄.time + 1) c₄.queries c₄.touched
    have hs4 := exec_branch_lt_true (spec := spec) (w := w) (maxTime := maxTime) c₄
      (by simpa [c₄, queryAddrPre] using hp 4 (by decide))
      (by simp [c₄, RAMData.set, upd_sys_fR, upd_sys_apply,
            hFrM (fR outR) (by npr_ne), hFrM regBankSz (by npr_ne), hbs, houtLt]) (by dsimp [c₄]; pm_omega)
    have hs6 := exec_bin (spec := spec) (w := w) (maxTime := maxTime) (v := c.data.regs (fR outR) + bankBase) c₅
      (by simpa [c₅, queryAddrPre] using hp 6 (by decide))
      (by simp [c₅, c₄, RAMData.set, RAMBinOp.eval, upd_sys_fR, upd_sys_apply,
            hFrM (fR outR) (by npr_ne), hFrM regBank (by npr_ne), hb])
      (by unfold Fits; pm_omega) (by dsimp [c₅, c₄]; pm_omega)
    exact ⟨_, hsMid.trans (hs3.trans (hs4.trans hs6)), rfl, hmemM, hqM, htcM, by dsimp [c₅, c₄]; pm_omega,
      by simp [c₅, c₄, RAMData.set, upd_sys_apply, hT1M],
      by simp [RAMData.set, houtLt], fun rg h1 h2 => by simp [c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩
  · let c₅ := RAMCfg.mk (basePC + 5) c₄.data (c₄.time + 1) c₄.queries c₄.touched
    have hs4 := exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime) c₄
      (by simpa [c₄, queryAddrPre] using hp 4 (by decide))
      (by simp [c₄, RAMData.set, upd_sys_fR, upd_sys_apply,
            hFrM (fR outR) (by npr_ne), hFrM regBankSz (by npr_ne), hbs, houtLt]) (by dsimp [c₄]; pm_omega)
    have hs5 := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c₅
      (by simpa [c₅, queryAddrPre] using hp 5 (by decide)) (by dsimp [c₅, c₄]; pm_omega)
    exact ⟨_, hsMid.trans (hs3.trans (hs4.trans hs5)), rfl, hmemM, hqM, htcM, by dsimp [c₅, c₄]; pm_omega,
      by simp [c₅, c₄, RAMData.set, upd_sys_apply, hT1M],
      by simp [c₅, c₄, RAMData.set, houtLt], fun rg h1 h2 => by simp [c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩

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
      c'.pc = exitPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 5 ∧
      c'.data.regs regOutPtr =
        (if c.data.regs (fR len) = 0 then bankBase else c.data.regs (fR ptr) + bankBase) ∧
      c'.data.regs regOutLen = c.data.regs (fR len) ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regOutPtr → rg ≠ regOutLen →
        c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ j (hj : j < 5), p[basePC + j]? = some ((relocHaltCode ptr len exitPC basePC)[j]'(by simp [relocHaltCode]; pm_omega)) :=
    fun j hj => hProg j (by simp [relocHaltCode]; pm_omega)
  obtain ⟨c_mid, hsMid, hpcM, hmemM, hqM, htcM, htM, hOPM, hFrM⟩ :=
    bankAddrLenZero_exec (spec := spec) (w := w) (maxTime := maxTime) (dst := regOutPtr)
      (by simpa [relocHaltCode] using hp 0 (by decide)) (by simpa [relocHaltCode] using hp 1 (by decide))
      (by simpa [relocHaltCode] using hp 2 (by decide))
      (by npr_ne) (by npr_ne) (by npr_ne) (by npr_ne) c hpc (by pm_omega) hz hb hFit hPtr
  let c₄ := RAMCfg.mk (basePC + 4) (c_mid.data.set regOutLen (c.data.regs (fR len))) (c_mid.time + 1) c_mid.queries c_mid.touched
  have hs3 : ramExec (spec := spec) w p maxTime c_mid = ramExec (spec := spec) w p maxTime c₄ := by
    simpa [c₄, hpcM] using exec_copy (spec := spec) c_mid (by rw [hpcM]; simpa [relocHaltCode] using hp 3 (by decide))
      (hFrM (fR len) (by npr_ne)) (by pm_omega)
  have hs4 := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c₄
    (by simpa [c₄, relocHaltCode] using hp 4 (by decide)) (by dsimp [c₄]; pm_omega)
  exact ⟨_, hsMid.trans (hs3.trans hs4), rfl, hmemM, hqM, htcM, by dsimp [c₄]; pm_omega,
    by simp [c₄, RAMData.set, upd_sys_apply, hOPM],
    by simp [c₄, RAMData.set], fun rg h1 h2 => by simp [c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩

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
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regTmp1) c.touched ∧ c'.time ≤ c.time + 6 ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regCur → rg ≠ regTmp3 →
        c'.data.regs rg = c.data.regs rg := by
  have hLeaf := queryDispatchCode_leafAt hNotU hCls hProg
  have hAtJ : ∀ j (hj : j < queryDispatchLen mode),
      p[dPC + j]? = some ((queryDispatchCode w n_q mode rLen rOutLen abortPC dPC)[j]'(by rw [queryDispatchCode_length]; exact hj)) :=
    fun j hj => hProg j (by rw [queryDispatchCode_length]; exact hj)
  have hFit2 : Fits w 2 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  let w0 := c.data.mem (c.data.regs regTmp1)
  have hFitAnd1 : Fits w (w0 &&& 1) := lt_of_le_of_lt Nat.and_le_right (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw))
  have hFitAnd2 : Fits w (w0 &&& 2) := lt_of_le_of_lt Nat.and_le_right hFit2
  let d1 := c.data.set regCur w0; let d2 := d1.set regTmp3 (w0 &&& 1)
  let tc1 := insert (c.data.regs regTmp1) c.touched
  have execBit0 : ∀ tgt0 b0, p[dPC + 2]? = some (.load regCur regTmp1) →
      p[dPC + 3]? = some (.bin .and regTmp3 regCur regOne) →
      p[dPC + 4]? = some (.branch (.eq regTmp3 regZero) tgt0) → w0.testBit 0 = b0 →
      ramExec (spec := spec) w p maxTime c =
        ramExec (spec := spec) w p maxTime (RAMCfg.mk (if b0 then dPC + 5 else tgt0) d2 (c.time + 3) c.queries tc1) := by
    intro tgt0 b0 hp2 hp3 hp4 htb0
    let c₁ := RAMCfg.mk (dPC + 3) d1 (c.time + 1) c.queries tc1
    have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
      simpa [c₁, hpc] using exec_load (spec := spec) c (hpc ▸ hp2) rfl rfl (by pm_omega)
    let c₂ := RAMCfg.mk (dPC + 4) d2 (c₁.time + 1) c₁.queries c₁.touched
    have hs1 := exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₁ hp3
      (by simp [c₁, d1, RAMData.set, RAMBinOp.eval, upd_sys_apply, ho]) hFitAnd1 (by dsimp [c₁]; pm_omega)
    cases b0
    · exact hs0.trans (hs1.trans (exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c₂ hp4
        (by simp [c₂, d2, d1, RAMData.set, upd_sys_apply, (and_one_eq_zero_iff w0).2 htb0, hz]) (by dsimp [c₂, c₁]; pm_omega)))
    · have hb0 : w0 &&& 1 ≠ 0 := fun h => by rw [(and_one_eq_zero_iff w0).1 h] at htb0; cases htb0
      exact hs0.trans (hs1.trans (exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₂ hp4
        (by simpa [c₂, c₁, d2, d1, RAMData.set, upd_sys_apply, hz] using hb0) (by dsimp [c₂, c₁]; pm_omega)))
  have execBit1 : ∀ off tgt1 b1, p[dPC + off]? = some (.const regTmp3 2) →
      p[dPC + (off + 1)]? = some (.bin .and regTmp3 regCur regTmp3) →
      p[dPC + (off + 2)]? = some (.branch (.eq regTmp3 regZero) tgt1) → w0.testBit 1 = b1 →
      ramExec (spec := spec) w p maxTime (RAMCfg.mk (dPC + off) d2 (c.time + 3) c.queries tc1) =
        ramExec (spec := spec) w p maxTime
          (RAMCfg.mk (if b1 then dPC + (off + 3) else tgt1) ((d2.set regTmp3 2).set regTmp3 (w0 &&& 2)) (c.time + 6) c.queries tc1) := by
    intro off tgt1 b1 hpA hpB hpC htb1
    let c₃ := RAMCfg.mk (dPC + off) d2 (c.time + 3) c.queries tc1
    let c₄ := RAMCfg.mk (dPC + (off + 1)) (d2.set regTmp3 2) (c₃.time + 1) c₃.queries c₃.touched
    have hs3 : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₄ := by
      simpa [c₃, c₄, Nat.add_assoc] using exec_const (spec := spec) (w := w) (maxTime := maxTime) c₃ hpA hFit2 (by dsimp [c₃]; pm_omega)
    let c₅ := RAMCfg.mk (dPC + (off + 2)) (c₄.data.set regTmp3 (w0 &&& 2)) (c₄.time + 1) c₄.queries c₄.touched
    have hs4 : ramExec (spec := spec) w p maxTime c₄ = ramExec (spec := spec) w p maxTime c₅ := by
      simpa [c₄, c₅, Nat.add_assoc] using exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₄ hpB
        (by simp [c₄, d2, d1, RAMData.set, RAMBinOp.eval, upd_sys_apply]) hFitAnd2 (by dsimp [c₄, c₃]; pm_omega)
    cases b1
    · exact hs3.trans (hs4.trans (exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c₅ hpC
        (by simpa [c₅, c₄, c₃, d2, d1, RAMData.set, upd_sys_apply, hz] using (and_two_eq_zero_iff w0).2 htb1) (by dsimp [c₅, c₄, c₃]; pm_omega)))
    · have hb1 : w0 &&& 2 ≠ 0 := fun h => by rw [(and_two_eq_zero_iff w0).1 h] at htb1; cases htb1
      exact hs3.trans (hs4.trans (by
        simpa [c₅, c₄, c₃, Nat.add_assoc] using exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₅ hpC
          (by simpa [c₅, c₄, c₃, d2, d1, RAMData.set, upd_sys_apply, hz] using hb1) (by dsimp [c₅, c₄, c₃]; pm_omega)))
  let Goal : Prop := ∃ c' : RAMCfg (linkRegs r_R r_A),
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
    c'.pc = dPC + leafOff mode clsL ∧
    ProgAt p (dPC + leafOff mode clsL) (capLeafCode rLen rOutLen clsL abortPC (dPC + queryDispatchLen mode)) ∧
    c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
    c'.touched ⊆ insert (c.data.regs regTmp1) c.touched ∧ c'.time ≤ c.time + 6 ∧
    ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regCur → rg ≠ regTmp3 → c'.data.regs rg = c.data.regs rg
  have mk1 : ∀ tgt0 b0, w0.testBit 0 = b0 →
      p[dPC + 2]? = some (.load regCur regTmp1) → p[dPC + 3]? = some (.bin .and regTmp3 regCur regOne) →
      p[dPC + 4]? = some (.branch (.eq regTmp3 regZero) tgt0) → (if b0 then dPC + 5 else tgt0) = dPC + leafOff mode clsL → Goal :=
    fun tgt0 b0 h0 hp2 hp3 hp4 hpcL =>
      ⟨_, execBit0 tgt0 b0 hp2 hp3 hp4 h0, hpcL, hLeaf, rfl, rfl, le_rfl, by dsimp; pm_omega,
        fun rg h1 h2 => by simp [d2, d1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]⟩
  have mk2 : ∀ tgt0 off tgt1 b0 b1, w0.testBit 0 = b0 → w0.testBit 1 = b1 →
      p[dPC + 2]? = some (.load regCur regTmp1) → p[dPC + 3]? = some (.bin .and regTmp3 regCur regOne) →
      p[dPC + 4]? = some (.branch (.eq regTmp3 regZero) tgt0) → (if b0 then dPC + 5 else tgt0) = dPC + off →
      p[dPC + off]? = some (.const regTmp3 2) → p[dPC + (off + 1)]? = some (.bin .and regTmp3 regCur regTmp3) →
      p[dPC + (off + 2)]? = some (.branch (.eq regTmp3 regZero) tgt1) → (if b1 then dPC + (off + 3) else tgt1) = dPC + leafOff mode clsL → Goal :=
    fun tgt0 off tgt1 b0 b1 h0 h1 hp2 hp3 hp4 hMid hpA hpB hpC hpcL =>
      ⟨RAMCfg.mk (if b1 then dPC + (off + 3) else tgt1) ((d2.set regTmp3 2).set regTmp3 (w0 &&& 2)) (c.time + 6) c.queries tc1,
        (by rw [execBit0 tgt0 b0 hp2 hp3 hp4 h0, hMid]; exact execBit1 off tgt1 b1 hpA hpB hpC h1),
        hpcL, hLeaf, rfl, rfl, le_rfl, le_rfl,
        fun rg h1 h2 => by simp [d2, d1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]⟩
  cases mode with
  | uncapped => exact absurd rfl hNotU
  | one =>
      have h0 : clsL = 0 := Fin.ext (by simp [modeNumClasses] at hCls; pm_omega)
      subst h0; exact ⟨c, rfl, hpc, hLeaf, rfl, rfl, Finset.subset_insert _ _, by pm_omega, fun _ _ _ => rfl⟩
  | twoSum =>
      fin_cases clsL <;> try (simp [modeNumClasses] at hCls; done)
      · exact mk1 (dPC + 9) false (by simpa [leafBitTag] using hTag) (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl
      · exact mk1 (dPC + 9) true (by simpa [leafBitTag] using hTag) (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl
  | threeRightSum =>
      fin_cases clsL <;> try (simp [modeNumClasses] at hCls; done)
      · exact mk1 (dPC + 16) false (by simpa [leafBitTag] using hTag) (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = true ∧ w0.testBit 1 = false := by simpa [leafBitTag] using hTag
        exact mk2 (dPC + 16) 5 (dPC + 12) true false hb0 hb1 (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (hAtJ 7 (by decide)) rfl
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = true ∧ w0.testBit 1 = true := by simpa [leafBitTag] using hTag
        exact mk2 (dPC + 16) 5 (dPC + 12) true true hb0 hb1 (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (hAtJ 7 (by decide)) rfl
  | fourSum2 =>
      fin_cases clsL
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = false ∧ w0.testBit 1 = false := by simpa [leafBitTag] using hTag
        exact mk2 (dPC + 16) 16 (dPC + 23) false false hb0 hb1 (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl (hAtJ 16 (by decide)) (hAtJ 17 (by decide)) (hAtJ 18 (by decide)) rfl
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = false ∧ w0.testBit 1 = true := by simpa [leafBitTag] using hTag
        exact mk2 (dPC + 16) 16 (dPC + 23) false true hb0 hb1 (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl (hAtJ 16 (by decide)) (hAtJ 17 (by decide)) (hAtJ 18 (by decide)) rfl
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = true ∧ w0.testBit 1 = false := by simpa [leafBitTag] using hTag
        exact mk2 (dPC + 16) 5 (dPC + 12) true false hb0 hb1 (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (hAtJ 7 (by decide)) rfl
      · obtain ⟨hb0, hb1⟩ : w0.testBit 0 = true ∧ w0.testBit 1 = true := by simpa [leafBitTag] using hTag
        exact mk2 (dPC + 16) 5 (dPC + 12) true true hb0 hb1 (hAtJ 2 (by decide)) (hAtJ 3 (by decide)) (hAtJ 4 (by decide)) rfl (hAtJ 5 (by decide)) (hAtJ 6 (by decide)) (hAtJ 7 (by decide)) rfl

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
      pm_omega

theorem natFieldBits_pos_two (n : ℕ) : 2 ≤ natFieldBits n := by
  unfold natFieldBits; pm_omega

theorem ramInstrBits_ge_six {r : ℕ} (instr : RAMInstr r) : 6 ≤ ramInstrBits instr := by
  cases instr with
  | branch cnd _ => cases cnd <;> simp [ramInstrBits, natFieldBits] <;> pm_omega
  | _ => simp [ramInstrBits, natFieldBits]; pm_omega

private theorem sum_map_append_le {α : Type} {f : α → ℕ} {a b : List α} {ba bb : ℕ}
    (ha : (a.map f).sum ≤ ba) (hb : (b.map f).sum ≤ bb) :
    ((a ++ b).map f).sum ≤ ba + bb := by
  rw [List.map_append, List.sum_append]; exact Nat.add_le_add ha hb

private theorem reloc_bits_finish {s w B_pc b : ℕ}
    (h1 : s ≤ 1060 + 2 * w + 15 * B_pc + 10 * b)
    (h2 : w ≤ 192 → B_pc ≤ 96 → s ≤ 250 * b) :
    s ≤ 1060 + 2 * w + 15 * B_pc + 10 * b ∧ (w ≤ 192 → B_pc ≤ 96 → s ≤ 250 * b) :=
  ⟨h1, h2⟩

private theorem reloc_bits_small {s w B_pc b : ℕ} (hb : 4 ≤ b)
    (h : s ≤ 200 + B_pc + 2 * b) :
    s ≤ 1060 + 2 * w + 15 * B_pc + 10 * b ∧ (w ≤ 192 → B_pc ≤ 96 → s ≤ 250 * b) :=
  ⟨by clear * - h; pm_omega, fun _ hB => by clear * - h hb hB; pm_omega⟩

private theorem reloc_bits_query_pre {r_R r_A : ℕ} {B_pc curPC : ℕ}
    (ptr len outR : Fin r_R)
    (hCurB : ∀ u ≤ 34, natFieldBits (curPC + u) ≤ B_pc) :
    ((queryAddrPre (r_A := r_A) (fR ptr) (fR len) (fR outR) curPC).map ramInstrBits).sum ≤
      206 + natFieldBits ptr.val + natFieldBits len.val + 2 * natFieldBits outR.val + 3 * B_pc := by
  have hRZ : natFieldBits (regZero (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRB : natFieldBits (regBank (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRBS : natFieldBits (regBankSz (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRT2 : natFieldBits (regTmp2 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hp := natFieldBits_fR_le (r_A := r_A) ptr
  have hl := natFieldBits_fR_le (r_A := r_A) len
  have ho := natFieldBits_fR_le (r_A := r_A) outR
  have hc3 := hCurB 3 (by decide); have hc6 := hCurB 6 (by decide); have hc7 := hCurB 7 (by decide)
  change ramInstrBits (.copy (r := linkRegs r_R r_A) regTmp1 regBank) +
    (ramInstrBits (.branch (.eq (fR len) regZero) (curPC + 3)) +
    (ramInstrBits (.bin .add regTmp1 (fR ptr) regBank) +
    (ramInstrBits (.copy regTmp2 regBank) +
    (ramInstrBits (.branch (.lt (fR outR) regBankSz) (curPC + 6)) +
    (ramInstrBits (.jump (curPC + 7)) +
    (ramInstrBits (.bin .add regTmp2 (fR outR) regBank) + 0)))))) ≤ _
  dsimp only [ramInstrBits]
  clear * - hRZ hRB hRBS hRT1 hRT2 hp hl ho hc3 hc6 hc7
  pm_omega

private theorem reloc_bits_leaf {r_R r_A : ℕ} {B_pc abortPC curPC : ℕ}
    (len outLen : Fin r_R) (cls : Fin 4) (u : ℕ) (hu : u ≤ 34)
    (hAbB : natFieldBits abortPC ≤ B_pc)
    (hCurB : ∀ v ≤ 34, natFieldBits (curPC + v) ≤ B_pc) :
    ((capLeafCode (r_A := r_A) (fR len) (fR outLen) cls abortPC (curPC + u)).map ramInstrBits).sum ≤
      123 + natFieldBits len.val + natFieldBits outLen.val + 2 * B_pc := by
  have hRZ : natFieldBits (regZero (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRO : natFieldBits (regOne (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRT2 : natFieldBits (regTmp2 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hCap10 : natFieldBits (capReg (r_R := r_R) (r_A := r_A) cls).val ≤ 10 := by
    fin_cases cls <;> exact natFieldBits_le_of_lt_pow (k := 4) (by simp [capReg, sysReg])
  have hl := natFieldBits_fR_le (r_A := r_A) len
  have hol := natFieldBits_fR_le (r_A := r_A) outLen
  have hcu := hCurB u hu
  change ramInstrBits (.branch (.eq (capReg (r_R := r_R) (r_A := r_A) cls) regZero) abortPC) +
    (ramInstrBits (.bin .sub (capReg cls) (capReg cls) regOne) +
    (ramInstrBits (.query regTmp1 (fR len) regTmp2 (fR outLen)) +
    (ramInstrBits (.jump (curPC + u)) + 0))) ≤ _
  dsimp only [ramInstrBits]
  clear * - hRZ hRO hRT1 hRT2 hCap10 hl hol hcu hAbB
  pm_omega

private theorem reloc_bits_hdr {r_R r_A : ℕ} {w n_q B_pc abortPC : ℕ} (len : Fin r_R)
    (hAbB : natFieldBits abortPC ≤ B_pc) :
    (([.const (r := linkRegs r_R r_A) regTmp3 (min n_q (2 ^ w - 1)),
       .branch (.lt regTmp3 (fR len)) abortPC]).map ramInstrBits).sum ≤
      52 + 2 * w + natFieldBits len.val + B_pc := by
  have hRT3 : natFieldBits (regTmp3 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hl := natFieldBits_fR_le (r_A := r_A) len
  have hMinB := natFieldBits_min_two_pow_sub_one_le w n_q
  change ramInstrBits (.const (r := linkRegs r_R r_A) regTmp3 (min n_q (2 ^ w - 1))) +
    (ramInstrBits (.branch (.lt regTmp3 (fR len)) abortPC) + 0) ≤ _
  dsimp only [ramInstrBits]
  pm_omega

private theorem reloc_bits_bit0 {r_R r_A : ℕ} {B_pc t0 : ℕ} (ht0 : natFieldBits t0 ≤ B_pc) :
    (([.load (r := linkRegs r_R r_A) regCur regTmp1,
       .bin .and regTmp3 regCur regOne,
       .branch (.eq regTmp3 regZero) t0]).map ramInstrBits).sum ≤ 86 + B_pc := by
  have hRZ : natFieldBits (regZero (r_R := r_R) (r_A := r_A)).val ≤ 4 :=
    natFieldBits_le_of_lt_pow (k := 1) (by simp [regZero, sysReg])
  have hRO : natFieldBits (regOne (r_R := r_R) (r_A := r_A)).val ≤ 4 :=
    natFieldBits_le_of_lt_pow (k := 1) (by simp [regOne, sysReg])
  have hRT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRT3 : natFieldBits (regTmp3 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRC : natFieldBits (regCur (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  change ramInstrBits (.load (r := linkRegs r_R r_A) regCur regTmp1) +
    (ramInstrBits (.bin .and regTmp3 regCur regOne) +
    (ramInstrBits (.branch (.eq regTmp3 regZero) t0) + 0)) ≤ _
  dsimp only [ramInstrBits]
  pm_omega

private theorem reloc_bits_bit1 {r_R r_A : ℕ} {B_pc t1 : ℕ} (ht1 : natFieldBits t1 ≤ B_pc) :
    (([.const (r := linkRegs r_R r_A) regTmp3 2,
       .bin .and regTmp3 regCur regTmp3,
       .branch (.eq regTmp3 regZero) t1]).map ramInstrBits).sum ≤ 90 + B_pc := by
  have hRZ : natFieldBits (regZero (r_R := r_R) (r_A := r_A)).val ≤ 4 :=
    natFieldBits_le_of_lt_pow (k := 1) (by simp [regZero, sysReg])
  have hRT3 : natFieldBits (regTmp3 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hRC : natFieldBits (regCur (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hN2 : natFieldBits 2 ≤ 6 := natFieldBits_le_of_lt_pow (k := 2) (by decide)
  change ramInstrBits (.const (r := linkRegs r_R r_A) regTmp3 2) +
    (ramInstrBits (.bin .and regTmp3 regCur regTmp3) +
    (ramInstrBits (.branch (.eq regTmp3 regZero) t1) + 0)) ≤ _
  dsimp only [ramInstrBits]
  pm_omega

private theorem reloc_bits_dispatch {r_R r_A : ℕ} (w n_q B_pc : ℕ) (mode : CapMode)
    (len outLen : Fin r_R) (abortPC curPC : ℕ)
    (hAbB : natFieldBits abortPC ≤ B_pc)
    (hCurB : ∀ u ≤ 34, natFieldBits (curPC + u) ≤ B_pc) :
    ((queryDispatchCode (r_A := r_A) w n_q mode (fR len) (fR outLen) abortPC (curPC + 7)).map ramInstrBits).sum ≤
      830 + 2 * w + 5 * natFieldBits len.val + 4 * natFieldBits outLen.val + 12 * B_pc := by
  have hHdr := reloc_bits_hdr (r_A := r_A) (w := w) (n_q := n_q) len hAbB
  have hLeaf : ∀ (cls : Fin 4) (u : ℕ) (hu : u ≤ 34),
      ((capLeafCode (r_A := r_A) (fR len) (fR outLen) cls abortPC (curPC + u)).map ramInstrBits).sum ≤
        123 + natFieldBits len.val + natFieldBits outLen.val + 2 * B_pc :=
    fun cls u hu => reloc_bits_leaf len outLen cls u hu hAbB hCurB
  have hCurA2 : ∀ (a b c : ℕ), a + b + c ≤ 34 → natFieldBits (curPC + a + b + c) ≤ B_pc := fun a b c h => by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hCurB (a + (b + c)) (by rw [← Nat.add_assoc]; exact h)
  cases mode with
  | uncapped =>
      have hRT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      have hRT2 : natFieldBits (regTmp2 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      have hl := natFieldBits_fR_le (r_A := r_A) len
      have hol := natFieldBits_fR_le (r_A := r_A) outLen
      have hQ : (([.query (r := linkRegs r_R r_A) regTmp1 (fR len) regTmp2 (fR outLen)]).map ramInstrBits).sum ≤
          52 + natFieldBits len.val + natFieldBits outLen.val := by
        change ramInstrBits (.query (r := linkRegs r_R r_A) regTmp1 (fR len) regTmp2 (fR outLen)) + 0 ≤ _
        dsimp only [ramInstrBits]; clear * - hRT1 hRT2 hl hol; pm_omega
      exact le_trans (sum_map_append_le hHdr hQ) (by clear * -; pm_omega)
  | one =>
      have hL0 := hLeaf 0 13 (by decide)
      rw [show curPC + 13 = curPC + 7 + 6 by rw [Nat.add_assoc]] at hL0
      exact le_trans (sum_map_append_le hHdr hL0) (by clear * -; pm_omega)
  | twoSum =>
      have hB0 := reloc_bits_bit0 (r_R := r_R) (r_A := r_A) (hCurA2 7 2 7 (by decide))
      have hL1 := hLeaf 1 20 (by decide); rw [show curPC + 20 = curPC + 7 + 13 by rw [Nat.add_assoc]] at hL1
      have hL0 := hLeaf 0 20 (by decide); rw [show curPC + 20 = curPC + 7 + 13 by rw [Nat.add_assoc]] at hL0
      exact le_trans (sum_map_append_le hHdr (sum_map_append_le (sum_map_append_le hB0 hL1) hL0)) (by clear * -; pm_omega)
  | threeRightSum =>
      have hB0 := reloc_bits_bit0 (r_R := r_R) (r_A := r_A) (hCurA2 7 2 14 (by decide))
      have hB1 := reloc_bits_bit1 (r_R := r_R) (r_A := r_A) (hCurA2 7 2 10 (by decide))
      have hB01 := sum_map_append_le hB0 hB1
      have hL2 := hLeaf 2 27 (by decide); rw [show curPC + 27 = curPC + 7 + 20 by rw [Nat.add_assoc]] at hL2
      have hL1 := hLeaf 1 27 (by decide); rw [show curPC + 27 = curPC + 7 + 20 by rw [Nat.add_assoc]] at hL1
      have hL0 := hLeaf 0 27 (by decide); rw [show curPC + 27 = curPC + 7 + 20 by rw [Nat.add_assoc]] at hL0
      exact le_trans (sum_map_append_le hHdr (sum_map_append_le (sum_map_append_le (sum_map_append_le hB01 hL2) hL1) hL0))
        (by clear * -; pm_omega)
  | fourSum2 =>
      have hB0 := reloc_bits_bit0 (r_R := r_R) (r_A := r_A) (hCurA2 7 2 14 (by decide))
      have hB1 := reloc_bits_bit1 (r_R := r_R) (r_A := r_A) (hCurA2 7 2 10 (by decide))
      have hB01 := sum_map_append_le hB0 hB1
      have hB1' := reloc_bits_bit1 (r_R := r_R) (r_A := r_A) (hCurA2 7 2 21 (by decide))
      have hL3 := hLeaf 3 34 (by decide); rw [show curPC + 34 = curPC + 7 + 27 by rw [Nat.add_assoc]] at hL3
      have hL2 := hLeaf 2 34 (by decide); rw [show curPC + 34 = curPC + 7 + 27 by rw [Nat.add_assoc]] at hL2
      have hL1 := hLeaf 1 34 (by decide); rw [show curPC + 34 = curPC + 7 + 27 by rw [Nat.add_assoc]] at hL1
      have hL0 := hLeaf 0 34 (by decide); rw [show curPC + 34 = curPC + 7 + 27 by rw [Nat.add_assoc]] at hL0
      exact le_trans (sum_map_append_le hHdr (sum_map_append_le (sum_map_append_le
        (sum_map_append_le (sum_map_append_le (sum_map_append_le hB01 hL3) hL2) hB1') hL1) hL0))
        (by clear * -; pm_omega)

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
  have hTargB : ∀ t, natFieldBits (relocTarget mode p_R basePC abortPC t) ≤ B_pc := fun t => by
    unfold relocTarget; split_ifs with ht <;> [exact hOffB t ht; exact hAbB]
  cases instr with
  | const d v =>
      have hd := natFieldBits_fR_le (r_A := r_A) d
      exact reloc_bits_small (by dsimp only [ramInstrBits]; clear * -; pm_omega)
        (by simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; clear * - hd; pm_omega)
  | copy d s | rand d s =>
      have hd := natFieldBits_fR_le (r_A := r_A) d; have hs := natFieldBits_fR_le (r_A := r_A) s
      exact reloc_bits_small (by dsimp only [ramInstrBits]; clear * -; pm_omega)
        (by simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; clear * - hd hs; pm_omega)
  | load d s | store d s =>
      have hd := natFieldBits_fR_le (r_A := r_A) d; have hs := natFieldBits_fR_le (r_A := r_A) s
      have hRB : natFieldBits (regBank (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      have hRT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      exact reloc_bits_small (by dsimp only [ramInstrBits]; clear * -; pm_omega)
        (by simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; clear * - hd hs hRB hRT1; pm_omega)
  | bin _ d i1 i2 =>
      have hd := natFieldBits_fR_le (r_A := r_A) d; have h1 := natFieldBits_fR_le (r_A := r_A) i1
      have h2 := natFieldBits_fR_le (r_A := r_A) i2
      exact reloc_bits_small (by dsimp only [ramInstrBits]; clear * -; pm_omega)
        (by simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; clear * - hd h1 h2; pm_omega)
  | jump t =>
      have ht := hTargB t
      exact reloc_bits_small (by dsimp only [ramInstrBits]; clear * -; pm_omega)
        (by simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; clear * - ht; pm_omega)
  | branch cnd t =>
      have ht := hTargB t
      cases cnd with
      | eq i1 i2 | lt i1 i2 =>
          have h1 := natFieldBits_fR_le (r_A := r_A) i1; have h2 := natFieldBits_fR_le (r_A := r_A) i2
          exact reloc_bits_small (by dsimp only [ramInstrBits]; clear * -; pm_omega)
            (by simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; clear * - ht h1 h2; pm_omega)
  | «macro» _ p1 p2 p3 p4 =>
      have h1 := natFieldBits_fR_le (r_A := r_A) p1; have h2 := natFieldBits_fR_le (r_A := r_A) p2
      have h3 := natFieldBits_fR_le (r_A := r_A) p3; have h4 := natFieldBits_fR_le (r_A := r_A) p4
      exact reloc_bits_small (by dsimp only [ramInstrBits]; clear * -; pm_omega)
        (by simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; clear * - h1 h2 h3 h4; pm_omega)
  | halt ptr len =>
      have hp := natFieldBits_fR_le (r_A := r_A) ptr; have hl := natFieldBits_fR_le (r_A := r_A) len
      have hRZ : natFieldBits (regZero (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      have hRB : natFieldBits (regBank (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      have hROP : natFieldBits (regOutPtr (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      have hROL : natFieldBits (regOutLen (r_R := r_R) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      have hc3 := hCurB 3 (by decide)
      have hp2 := natFieldBits_pos_two ptr.val; have hl2 := natFieldBits_pos_two len.val
      simp only [relocInstr, relocHaltCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
      exact ⟨by clear * - hp hl hRZ hRB hROP hROL hc3 hExitB; pm_omega,
        fun _ hB => by clear * - hp hl hRZ hRB hROP hROL hc3 hExitB hp2 hl2 hB; pm_omega⟩
  | query ptr len outR outLen =>
      have hp2 := natFieldBits_pos_two ptr.val; have hl2 := natFieldBits_pos_two len.val
      have ho2 := natFieldBits_pos_two outR.val; have hol2 := natFieldBits_pos_two outLen.val
      have hPreSum := reloc_bits_query_pre (r_A := r_A) ptr len outR hCurB
      have hDispSum := reloc_bits_dispatch (r_A := r_A) w n_q B_pc mode len outLen abortPC curPC hAbB hCurB
      have hTot := sum_map_append_le hPreSum hDispSum
      dsimp only [relocInstr, relocQueryCode, ramInstrBits]
      exact ⟨by clear * - hTot; pm_omega, fun hw hB => by clear * - hTot hp2 hl2 ho2 hol2 hw hB; pm_omega⟩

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
    pm_omega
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
          (fun u hu => hMaxB (curPC + u) (by pm_omega)) hOffB
        obtain ⟨hTl1, hTl2⟩ := ih (curPC + (relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC
          abortPC curPC hd).length) (by rw [relocInstr_length]; pm_omega)
        simp only [relocProgAux, List.map_append, List.sum_append, List.length_cons,
          List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
        exact ⟨by pm_omega, fun hw hB => by have := hHd2 hw hB; have := hTl2 hw hB; pm_omega⟩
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
    PhaseRel w bankBase bankSize c_R' c_L' :=
  ⟨hL ▸ h.zero_ok, hL ▸ h.one_ok, hL ▸ h.bank_ok, hL ▸ h.banksz_ok,
   fun j => hL ▸ h.caps_fit j, fun i => by rw [hL, hR]; exact h.regs_eq i,
   fun a ha => by rw [hL, hR]; exact h.mem_eq a ha⟩

private theorem PhaseRel.of_preserved {r_R r_A w bankBase bankSize : ℕ}
    {c_R c_R' : RAMCfg r_R} {c_L c_L' : RAMCfg (linkRegs r_R r_A)}
    (h : PhaseRel w bankBase bankSize c_R c_L)
    (hSys : ∀ k (hk : k < 22), k ∈ [0, 1, 3, 4] → c_L'.data.regs (sysReg k hk) = c_L.data.regs (sysReg k hk))
    (hCap : ∀ j : Fin 4, c_L'.data.regs (capReg j) < 2 ^ w)
    (hReg : ∀ i : Fin r_R, c_L'.data.regs (fR i) = c_R'.data.regs i)
    (hMem : ∀ a < bankSize, c_L'.data.mem (bankBase + a) = c_R'.data.mem a) :
    PhaseRel w bankBase bankSize c_R' c_L' :=
  ⟨(hSys 0 (by decide) (by simp)).trans h.zero_ok, (hSys 1 (by decide) (by simp)).trans h.one_ok,
   (hSys 3 (by decide) (by simp)).trans h.bank_ok, (hSys 4 (by decide) (by simp)).trans h.banksz_ok,
   hCap, hReg, hMem⟩

theorem PhaseRel.set_fR {r_R r_A w bankBase bankSize : ℕ}
    {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)}
    (c_R' : RAMCfg r_R) (c_L' : RAMCfg (linkRegs r_R r_A))
    (d : Fin r_R) (v : ℕ)
    (hR : c_R'.data = c_R.data.set d v) (hL : c_L'.data = c_L.data.set (fR d) v)
    (h : PhaseRel w bankBase bankSize c_R c_L) :
    PhaseRel w bankBase bankSize c_R' c_L' :=
  h.of_preserved
    (fun k hk _ => by simp [hL, RAMData.set, Function.update_of_ne (sysReg_ne_fR k hk d)])
    (fun j => by simp [hL, RAMData.set, Function.update_of_ne (capReg_ne_fR j d), h.caps_fit j])
    (fun i => by
      rw [hL, hR]; by_cases hi : i = d
      · subst hi; simp [RAMData.set]
      · simp [RAMData.set, Function.update_of_ne (fun heq => hi (fR_injective heq)), Function.update_of_ne hi, h.regs_eq i])
    (fun a ha => by rw [hL, hR]; exact h.mem_eq a ha)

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
    capReg (r_R := r_R) (r_A := r_A) j ≠ sysReg k hk :=
  capReg_ne_sys_of j (by pm_omega)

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
  rw [ramExec_step w p maxTime c (by pm_omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, ht, ↓reduceIte, bind_assoc, simulateQ_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
  have hFv : Fits w v.val := by
    unfold Fits; have := v.isLt; pm_omega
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
  rw [ramExec_step w p maxTime c (by pm_omega)]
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

/-- Execute a capped `queryDispatchCode w n_q mode rLen rOutLen abortPC dPC` when both the length
guard (`regs rLen ≤ min n_q (2 ^ w - 1)`) and the class cap (`0 < regs (capReg clsL)`) hold.
Shared by `relocProg_step_query` and `TransducerCompose.queryDispatch_exec_short`. -/
theorem queryDispatch_exec_capped {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q maxTime abortPC dPC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {rLen rOutLen : Fin (linkRegs r_R r_A)} {clsL : Fin 4}
    {q : spec.Domain} {rem : List Bool} {ansBudget : spec.Domain → ℕ}
    (hw : 2 ≤ w) (hNotU : mode ≠ .uncapped) (hCls : clsL.val < modeNumClasses mode)
    (hLenNeT3 : rLen ≠ regTmp3) (hLenNeCur : rLen ≠ regCur) (hLenNeCap : rLen ≠ capReg clsL)
    (hCapNeOL : capReg clsL ≠ rOutLen)
    (hProg : ProgAt p dPC (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = dPC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hLenLe : c.data.regs rLen ≤ min n_q (2 ^ w - 1))
    (hCapPos : 0 < c.data.regs (capReg clsL)) (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hInFit : Fits w (c.data.regs regTmp1 + wordsFor w (c.data.regs rLen)))
    (hMemW0 : c.data.mem (c.data.regs regTmp1) < 2 ^ w)
    (hTag : leafBitTag mode clsL (c.data.mem (c.data.regs regTmp1)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs regTmp1) (c.data.regs rLen)) = some (q, rem))
    (hAnsFit : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      Fits w bits.length ∧ Fits w (c.data.regs regTmp2 + (packBits w bits).length) ∧
      c.time + 12 + wordsFor w (c.data.regs rLen) + (packBits w bits).length ≤ maxTime)
    (hPreTime : c.time + 12 + wordsFor w (c.data.regs rLen) ≤ maxTime) :
    ∃ nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
        (nextC ans).pc = dPC + queryDispatchLen mode ∧
        (nextC ans).data.regs rOutLen = bits.length ∧
        (nextC ans).data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          rg ∉ ([rOutLen, capReg clsL, regCur, regTmp3] : List _) →
          (nextC ans).data.regs rg = c.data.regs rg) ∧
        (nextC ans).data.mem = writeWords c.data.mem (c.data.regs regTmp2) (packBits w bits) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).touched ⊆ insert (c.data.regs regTmp1) c.touched ∪
          Finset.Ico (c.data.regs regTmp1) (c.data.regs regTmp1 + wordsFor w (c.data.regs rLen)) ∪
          Finset.Ico (c.data.regs regTmp2) (c.data.regs regTmp2 + (packBits w bits).length) ∧
        (nextC ans).time ≤ c.time + 12 + wordsFor w (c.data.regs rLen) + (packBits w bits).length := by
  have hd0 : p[dPC]? = some (.const regTmp3 (min n_q (2 ^ w - 1))) := by
    have h := hProg 0 (by rw [queryDispatchCode_length]; cases mode <;> decide)
    rw [Nat.add_zero] at h; cases mode <;> simpa [queryDispatchCode] using h
  have hd1 : p[dPC + 1]? = some (.branch (.lt regTmp3 rLen) abortPC) := by
    have h := hProg 1 (by rw [queryDispatchCode_length]; cases mode <;> decide)
    cases mode <;> simpa [queryDispatchCode] using h
  let c₁ := RAMCfg.mk (dPC + 1) (c.data.set regTmp3 (min n_q (2 ^ w - 1))) (c.time + 1) c.queries c.touched
  let c₂ := RAMCfg.mk (dPC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) (w := w) (maxTime := maxTime) c (hpc ▸ hd0) (fits_min_two_pow_sub_one w n_q) (by pm_omega)
  have hs01 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ :=
    hs0.trans (by
      simpa [c₂, show dPC + 1 + 1 = dPC + 2 by pm_omega] using
        (exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime) c₁ hd1
          (by simp [c₁, RAMData.set, Function.update_of_ne hLenNeT3]; pm_omega) (by dsimp [c₁]; pm_omega)))
  obtain ⟨c₃, hs2, hpc3, hLeafP, hmem3, hq3, htc3, ht3, hrg3⟩ :=
    queryDispatch_tree_exec (spec := spec) (w := w) (n_q := n_q) (maxTime := maxTime)
      hw hNotU hCls hProg c₂ rfl (by dsimp [c₂, c₁]; pm_omega)
      (by simp [c₂, c₁, RAMData.set, upd_sys_apply, hZero])
      (by simp [c₂, c₁, RAMData.set, upd_sys_apply, hOne])
      (by simp [c₂, c₁, RAMData.set, upd_sys_apply, hMemW0])
      (by simpa [c₂, c₁, RAMData.set, upd_sys_apply] using hTag)
  have hKeep3 : ∀ rg, rg ≠ regCur → rg ≠ regTmp3 → c₃.data.regs rg = c.data.regs rg := fun rg h1 h2 => by
    rw [hrg3 rg h1 h2]; simp [c₂, c₁, RAMData.set, Function.update_of_ne h2]
  have hCap3 := hKeep3 (capReg clsL) (capReg_ne_sys_of clsL (by decide)) (capReg_ne_sys_of clsL (by decide))
  let lPC := dPC + leafOff mode clsL
  let c₄ := RAMCfg.mk (lPC + 1) c₃.data (c₃.time + 1) c₃.queries c₃.touched
  let c₅ := RAMCfg.mk (lPC + 2) (c₄.data.set (capReg clsL) (c.data.regs (capReg clsL) - 1)) (c₄.time + 1) c₄.queries c₄.touched
  have hs3 : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₄ := by
    simpa [c₄, hpc3, lPC] using (exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₃
      (by rw [hpc3]; simpa [lPC, capLeafCode] using hLeafP 0 (by simp))
      (by rw [hCap3, (hKeep3 regZero (by npr_ne) (by npr_ne)).trans hZero]; pm_omega) (by dsimp [c₂, c₁] at ht3; pm_omega))
  have hs34 : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₅ :=
    hs3.trans (exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₄ (hLeafP 1 (by simp))
      (by simp [c₄, RAMBinOp.eval, hCap3, (hKeep3 regOne (by npr_ne) (by npr_ne)).trans hOne])
      (by unfold Fits at hCapFit ⊢; pm_omega) (by dsimp [c₄, c₂, c₁] at ht3 ⊢; pm_omega))
  have hKeep5 : ∀ rg, rg ≠ capReg clsL → rg ≠ regCur → rg ≠ regTmp3 → c₅.data.regs rg = c.data.regs rg :=
    fun rg hC h1 h2 => by simp [c₅, c₄, RAMData.set, Function.update_of_ne hC, hKeep3 rg h1 h2]
  have hT1_5 := hKeep5 regTmp1 (capReg_ne_sys_of clsL (by decide)).symm (by npr_ne) (by npr_ne)
  have hT2_5 := hKeep5 regTmp2 (capReg_ne_sys_of clsL (by decide)).symm (by npr_ne) (by npr_ne)
  have hLen5 := hKeep5 rLen hLenNeCap hLenNeCur hLenNeT3
  have hT5 : c₅.time ≤ c.time + 10 := by dsimp [c₅, c₄, c₂, c₁] at ht3 ⊢; pm_omega
  have hMem5 : c₅.data.mem = c.data.mem := by dsimp [c₅, c₄, RAMData.set]; rw [hmem3]; rfl
  have hSimQ := simulateQ_ramExec_query (ansBudget := ansBudget) w maxTime c₅ (hLeafP 2 (by simp))
    (by rw [hLen5]; pm_omega) (by rw [hT1_5, hLen5]; exact hInFit) (by rw [hMem5, hT1_5, hLen5]; exact hDec)
    (fun ans => by obtain ⟨h1, h2, h3⟩ := hAnsFit ans; rw [hT2_5, hLen5]; exact ⟨h1, h2, by pm_omega⟩)
  let nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg (linkRegs r_R r_A) := fun ans =>
    let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
    let ws := packBits w bits
    { pc := dPC + queryDispatchLen mode
      data := ⟨Function.update c₅.data.regs rOutLen bits.length, writeWords c.data.mem (c.data.regs regTmp2) ws⟩
      time := c₅.time + 1 + wordsFor w (c.data.regs rLen) + ws.length + 1
      queries := c₅.queries + 1
      touched := c₅.touched ∪ Finset.Ico (c.data.regs regTmp1) (c.data.regs regTmp1 + wordsFor w (c.data.regs rLen)) ∪
        Finset.Ico (c.data.regs regTmp2) (c.data.regs regTmp2 + ws.length) }
  refine ⟨nextC, ?_, fun ans => ?_⟩
  · rw [hs01, hs2, hs34, hSimQ]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => ?_
    obtain ⟨_, _, hTAns⟩ := hAnsFit ans
    exact congrArg (simulateQ (restrictAnsAt (spec := spec) ansBudget)) (by
      simpa [nextC, hT1_5, hT2_5, hLen5, hMem5] using
        exec_jump (spec := spec) (w := w) (maxTime := maxTime) _ (hLeafP 3 (by simp)) (by dsimp; pm_omega))
  · refine ⟨rfl, by simp [nextC], by simp [nextC, c₅, RAMData.set, Function.update_of_ne hCapNeOL],
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [nextC, Function.update_of_ne hrg.1, hKeep5 rg hrg.2.1 hrg.2.2.1 hrg.2.2.2],
      rfl, by simp [nextC, c₅, c₄, hq3, c₂, c₁], fun x hx => ?_, by dsimp [nextC]; pm_omega⟩
    rcases Finset.mem_union.1 hx with hx1 | hx2
    · rcases Finset.mem_union.1 hx1 with hx0 | hxI
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (by simpa [c₂, c₁, RAMData.set, upd_sys_apply] using htc3 hx0))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxI)
    · exact Finset.mem_union_right _ hx2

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

section RelocSimPrivate
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
  {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
  {p_L : RAMProgram (linkRegs r_R r_A)}
  {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
  {ansBudget : spec.Domain → ℕ}
  {post_R : List Bool → RAMSnapshot r_R → Prop}

private theorem relocProg_step_query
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
  have hRangeIn : ∀ x ∈ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + wordsFor w (c_R.data.regs len)),
      x < bankSize := by
    unfold ramQueryPreOK at hPreOK; rw [hp_R] at hPreOK
    exact fun x hx => hPreOK.2.2 x (Finset.mem_union_right _ hx)
  have hpre_R : c_R.time + (1 + wordsFor w (c_R.data.regs len)) ≤ maxTime_R := by
    by_contra hlt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hlt, supportAnsAt])
  have hFitsIn_R : Fits w (c_R.data.regs ptr + wordsFor w (c_R.data.regs len)) := by
    by_contra hnf; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hnf, supportAnsAt])
  obtain ⟨⟨q, rem⟩, hDec_R⟩ : ∃ qr, BitCodec.decode (α := spec.Domain)
      (unpackWords w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)) = some qr := by
    cases hD : BitCodec.decode (α := spec.Domain)
        (unpackWords w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)) with
    | none => exact False.elim (hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hD, supportAnsAt]))
    | some qr => exact ⟨qr, rfl⟩
  let nw := wordsFor w (c_R.data.regs len)
  let nextR : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg r_R := fun ans =>
    let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
    let ws := packBits w bits
    { pc := c_R.pc + 1
      data := ⟨Function.update c_R.data.regs outLen bits.length, writeWords c_R.data.mem (c_R.data.regs outR) ws⟩
      time := c_R.time + 1 + nw + ws.length, queries := c_R.queries + 1
      touched := c_R.touched ∪ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw) ∪
        Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length) }
  have hAnsR : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c_R.data.regs outR + ws.length) ∧
      c_R.time + 1 + nw + ws.length ≤ maxTime_R ∧
      ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget (fun s => ∀ a ∈ s, a < bankSize) post_R fuel (nextR ans) ∧
      RAMDataFits w (nextR ans).data ∧
      (∀ x ∈ Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length), x < bankSize) := fun ans => by
    dsimp only; let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q'); let ws := packBits w bits
    have hFO : Fits w bits.length ∧ Fits w (c_R.data.regs outR + ws.length) := by
      by_contra hnf; apply hNoFault; unfold ramStepWithin ramStep
      simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc]
      refine mem_supportAnsAt_query_inr_bind q ans.1 ans.2 _ ?_
      change RAMStep.fault ∈ supportAnsAt (spec := spec) ansBudget
        ((if Fits w bits.length ∧ Fits w (c_R.data.regs outR + ws.length) then _ else pure RAMStep.fault) >>= _)
      simp [hnf, supportAnsAt]
    have hTR : c_R.time + 1 + nw + ws.length ≤ maxTime_R := by
      by_contra hnt; apply hNoFault; unfold ramStepWithin ramStep
      simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc]
      exact mem_supportAnsAt_query_inr_bind q ans.1 ans.2 _ (by simp [hFO.1, hFO.2, hnt, nw, ws, bits, supportAnsAt])
    have hMemNext : RAMStep.next (nextR ans) ∈ supportAnsAt (spec := spec) ansBudget
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := by
      unfold ramStepWithin ramStep
      simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc]
      exact mem_supportAnsAt_query_inr_bind q ans.1 ans.2 _ (by simp [hFO.1, hFO.2, hTR, nextR, nw, ws, bits, supportAnsAt])
    have hH' := hStep_R (.next (nextR ans)) hMemNext
    have hFits' := (ramDataFits_ramStepWithin hFits_R (supportAnsAt_subset_support ansBudget _ hMemNext)).1 (nextR ans) rfl
    have hROut : ∀ x ∈ Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length), x < bankSize := by
      cases fuel with | zero => exact False.elim hH' | succ _ => exact fun x hx => hH'.2.2.2.1 x (Finset.mem_union_right _ hx)
    exact ⟨hFO.1, hFO.2, hTR, hH', hFits', hROut⟩
  have hSimR := simulateQ_ramExec_query (ansBudget := ansBudget) w maxTime_R c_R hp_R hpre_R hFitsIn_R hDec_R
    (fun ans => ⟨(hAnsR ans).1, (hAnsR ans).2.1, (hAnsR ans).2.2.1⟩)
  obtain ⟨hpc_lt, hp_R_get⟩ := List.getElem?_eq_some_iff.1 hp_R
  have hSegL := relocProg_progAt w n_q mode p_R basePC exitPC abortPC hProg hpc_lt
  rw [hp_R_get] at hSegL
  let curPC := basePC + relocOff mode p_R c_R.pc; let dPC := curPC + 7
  obtain ⟨hP_pre, hP_disp⟩ := ProgAt.split_append hSegL
  simp only [queryAddrPre_length] at hP_disp
  have hPtrLt : 0 < c_R.data.regs len → c_R.data.regs ptr < bankSize := fun hpos =>
    hRangeIn (c_R.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by
      have : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by pm_omega, ↓reduceIte]; exact Nat.div_pos (by pm_omega) (by pm_omega)
      pm_omega⟩)
  obtain ⟨c_pre, hs_pre, hpc_pre, hmem_pre, hq_pre, htc_pre, ht_pre, hT1_pre, hT2_pre, hFr_pre⟩ :=
    queryAddrPre_exec (spec := spec) (w := w) (maxTime := maxTime_L) (bankBase := bankBase) (bankSize := bankSize)
      hP_pre c_L hpc_L (by pm_omega) hRel.zero_ok hRel.bank_ok hRel.banksz_ok (by pm_omega)
      (by rw [hRel.regs_eq len, hRel.regs_eq ptr]; exact hPtrLt)
  rw [hRel.regs_eq len, hRel.regs_eq ptr] at hT1_pre; rw [hRel.regs_eq outR] at hT2_pre
  let a_L := if c_R.data.regs len = 0 then bankBase else c_R.data.regs ptr + bankBase
  let o_L := if c_R.data.regs outR < bankSize then c_R.data.regs outR + bankBase else bankBase
  have hLenPre : c_pre.data.regs (fR len) = c_R.data.regs len :=
    (hFr_pre _ (by npr_ne) (by npr_ne)).trans (hRel.regs_eq len)
  have hZPre : c_pre.data.regs regZero = 0 := (hFr_pre _ (by npr_ne) (by npr_ne)).trans hRel.zero_ok
  have hOPre : c_pre.data.regs regOne = 1 := (hFr_pre _ (by npr_ne) (by npr_ne)).trans hRel.one_ok
  have hNextOff : basePC + relocOff mode p_R (c_R.pc + 1) = dPC + queryDispatchLen mode := by
    rw [relocOff_succ_of_lt mode p_R hpc_lt, hp_R_get]; dsimp [dPC, curPC, relocInstrLen, relocQueryLen]; pm_omega
  have hFitsIn_L : Fits w (a_L + nw) ∧ Finset.Ico a_L (a_L + nw) ⊆ Finset.Ico bankBase (bankBase + bankSize) := by
    by_cases hl0 : c_R.data.regs len = 0
    · have hnw0 : nw = 0 := by dsimp [nw]; rw [hl0]; exact wordsFor_zero w
      simp only [a_L, hl0, ↓reduceIte, hnw0, Nat.add_zero, Finset.Ico_self]
      exact ⟨by unfold Fits; pm_omega, Finset.empty_subset _⟩
    · have hposNw : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by pm_omega, ↓reduceIte]; exact Nat.div_pos (by pm_omega) (by pm_omega)
      have hEndLt := hRangeIn (c_R.data.regs ptr + nw - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
      simp only [a_L, hl0, ↓reduceIte]; exact ⟨by unfold Fits; pm_omega, fun x hx => by rw [Finset.mem_Ico] at hx ⊢; pm_omega⟩
  have hDec_L : BitCodec.decode (α := spec.Domain) (unpackWords w c_L.data.mem a_L (c_R.data.regs len)) = some (q, rem) := by
    rw [unpackWords_bank_eq hRel.mem_eq hRangeIn]; exact hDec_R
  have hOutBounds_L : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let ws := packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q'))
      Fits w (o_L + ws.length) ∧ Finset.Ico o_L (o_L + ws.length) ⊆ Finset.Ico bankBase (bankBase + bankSize) := fun ans => by
    have hROut := (hAnsR ans).2.2.2.2.2; dsimp only at hROut ⊢
    set ws := packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q'))
    by_cases hw0 : ws.length = 0
    · simp only [hw0, Nat.add_zero, Finset.Ico_self]; exact ⟨by dsimp [o_L]; unfold Fits; split_ifs <;> pm_omega, Finset.empty_subset _⟩
    · have houtLt := hROut (c_R.data.regs outR) (Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩)
      have hEndLt := hROut (c_R.data.regs outR + ws.length - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
      simp only [o_L, houtLt, ↓reduceIte]; exact ⟨by unfold Fits; pm_omega, fun x hx => by rw [Finset.mem_Ico] at hx ⊢; pm_omega⟩
  have hd0 : p_L[dPC]? = some (.const regTmp3 (min n_q (2 ^ w - 1))) := by
    have h := hP_disp 0 (by rw [queryDispatchCode_length]; cases mode <;> decide)
    rw [Nat.add_zero] at h; cases mode <;> simpa [queryDispatchCode] using h
  have hd1 : p_L[dPC + 1]? = some (.branch (.lt regTmp3 (fR len)) abortPC) := by
    have h := hP_disp 1 (by rw [queryDispatchCode_length]; cases mode <;> decide)
    cases mode <;> simpa [queryDispatchCode] using h
  let c_lg := RAMCfg.mk (dPC + 1) (c_pre.data.set regTmp3 (min n_q (2 ^ w - 1))) (c_pre.time + 1) c_pre.queries c_pre.touched
  have hs_lg : ramExec (spec := spec) w p_L maxTime_L c_pre = ramExec (spec := spec) w p_L maxTime_L c_lg := by
    simpa [c_lg, hpc_pre] using exec_const (spec := spec) c_pre (hpc_pre ▸ hd0) (fits_min_two_pow_sub_one w n_q) (by pm_omega)
  by_cases hLenGt : min n_q (2 ^ w - 1) < c_R.data.regs len
  · let c_ab := RAMCfg.mk abortPC c_lg.data (c_lg.time + 1) c_lg.queries c_lg.touched
    have hs_ab := exec_branch_lt_true (spec := spec) (w := w) (maxTime := maxTime_L) c_lg hd1
      (by simp [c_lg, RAMData.set, upd_sys_fR, hLenPre, hLenGt]) (by dsimp [c_lg]; pm_omega)
    exact .abortExit ptr len outR outLen q rem nextR c_ab hp_R hRangeIn hDec_R hSimR (fun ⟨hle, _⟩ => by pm_omega)
      (hs_pre.trans (hs_lg.trans hs_ab)) rfl
      (by simp [c_ab, c_lg, RAMData.set, upd_sys_apply, hZPre])
      ⟨by dsimp [c_ab, c_lg]; pm_omega, by dsimp [c_ab, c_lg]; pm_omega⟩ hq_pre (by rw [htc_pre]; exact Finset.subset_union_left)
      (fun _ _ => by simp [c_ab, c_lg, RAMData.set, hmem_pre])
      (fun rg hP => by simp [c_ab, c_lg, RAMData.set, Function.update_of_ne hP.2.2.1, hFr_pre rg hP.1 hP.2.1])
      (fun j _ => by simp [c_ab, c_lg, RAMData.set, Function.update_of_ne (capReg_ne_sys_of j (k := 18) (by decide)),
        hFr_pre (capReg j) (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide))])
  · let c_b := RAMCfg.mk (dPC + 2) c_lg.data (c_lg.time + 1) c_lg.queries c_lg.touched
    have hs_b : ramExec (spec := spec) w p_L maxTime_L c_lg = ramExec (spec := spec) w p_L maxTime_L c_b := by
      simpa [c_b, show dPC + 1 + 1 = dPC + 2 by pm_omega] using exec_branch_lt_false (spec := spec) c_lg hd1
        (by simp [c_lg, RAMData.set, upd_sys_fR, hLenPre, hLenGt]) (by dsimp [c_lg]; pm_omega)
    by_cases hModeU : mode = .uncapped
    · subst hModeU
      have hqAt : p_L[c_b.pc]? = some (.query regTmp1 (fR len) regTmp2 (fR outLen)) := by
        simpa [c_b, queryDispatchCode] using hP_disp 2 (by rw [queryDispatchCode_length]; decide)
      have hRegCb : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c_b.data.regs rg = c_L.data.regs rg :=
        fun rg h1 h2 h3 => by simp [c_b, c_lg, RAMData.set, Function.update_of_ne h3, hFr_pre rg h1 h2]
      have hT1Cb : c_b.data.regs regTmp1 = a_L := by simp [c_b, c_lg, RAMData.set, upd_sys_apply, hT1_pre, a_L]
      have hT2Cb : c_b.data.regs regTmp2 = o_L := by simp [c_b, c_lg, RAMData.set, upd_sys_apply, hT2_pre, o_L]
      have hLenCb : c_b.data.regs (fR len) = c_R.data.regs len := (hRegCb _ (by npr_ne) (by npr_ne) (by npr_ne)).trans (hRel.regs_eq len)
      have ht_cb : c_b.time ≤ c_L.time + 8 := by dsimp [c_b, c_lg]; pm_omega
      have hMemCb : c_b.data.mem = c_L.data.mem := by dsimp [c_b, c_lg, RAMData.set]; exact hmem_pre
      have hSimCb := simulateQ_ramExec_query (ansBudget := ansBudget) w maxTime_L c_b hqAt
        (by rw [hLenCb]; clear * - ht_cb hpre_R hTime_L; pm_omega) (by rw [hT1Cb, hLenCb]; exact hFitsIn_L.1)
        (by rw [hMemCb, hT1Cb, hLenCb]; exact hDec_L)
        (fun ans => by obtain ⟨hF1, _, hTR, _⟩ := hAnsR ans; obtain ⟨hF2, _⟩ := hOutBounds_L ans; rw [hT2Cb, hLenCb]; exact ⟨hF1, hF2, by clear * - ht_cb hTR hTime_L; pm_omega⟩)
      refine .queryStep q nextR _ hSimR (by rw [hs_pre, hs_lg, hs_b]; exact hSimCb) (fun h => absurd rfl h) fun ans => ?_
      obtain ⟨_, _, hTR, hH', hFits', hROut⟩ := hAnsR ans; obtain ⟨_, hSubOut⟩ := hOutBounds_L ans
      obtain ⟨hMemBank, hMemOut⟩ := writeWords_bank_eq hRel.mem_eq hROut
      refine ⟨hH', hFits',
        hRel.of_preserved
          (fun k hk hmem => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                               simp [Function.update_of_ne (sysReg_ne_fR k hk outLen),
                                 hRegCb (sysReg k hk) (sysReg_ne (by pm_omega)) (sysReg_ne (by pm_omega)) (sysReg_ne (by pm_omega))])
          (fun j => by simp [Function.update_of_ne (capReg_ne_fR j outLen),
                         hRegCb (capReg j) (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide)),
                         hRel.caps_fit j])
          (fun i => by by_cases hi : i = outLen
                       · subst hi; simp [nextR]
                       · simp [nextR, Function.update_of_ne hi, Function.update_of_ne (fun h => hi (fR_injective h)),
                           hRegCb (fR i) (by npr_ne) (by npr_ne) (by npr_ne), hRel.regs_eq i])
          (fun a ha => by dsimp [nextR]; rw [hMemCb, hT2Cb]; exact hMemBank a ha),
        by dsimp [c_b, nextR]; rw [hNextOff]; rfl,
        by dsimp [nextR]; rw [hLenCb]; clear * - ht_cb; pm_omega, ⟨by dsimp [nextR]; pm_omega, hTR⟩, ⟨rfl, by dsimp [c_b, c_lg]; rw [hq_pre]⟩,
        fun x hx => by
          dsimp [c_b, c_lg] at hx; rw [hT1Cb, hLenCb, hT2Cb, htc_pre] at hx
          rcases Finset.mem_union.1 hx with hx12 | hx3
          · rcases Finset.mem_union.1 hx12 with hx1 | hx2
            · exact Finset.mem_union_left _ hx1
            · exact Finset.mem_union_right _ (hFitsIn_L.2 hx2)
          · exact Finset.mem_union_right _ (hSubOut hx3),
        fun a ha => by rw [hMemCb, hT2Cb]; exact hMemOut a ha,
        fun rg hP => by simp [Function.update_of_ne (hP.2.2.2.2.2.2.1 outLen), hRegCb rg hP.1 hP.2.1 hP.2.2.1],
        fun _ hj => by simp [modeNumClasses] at hj⟩
    · obtain ⟨clsL, hClsL, hPredL, hUniqL⟩ := hMode.complete_tag q hModeU
      have hMemT1Fit : c_pre.data.mem (c_pre.data.regs regTmp1) < 2 ^ w := by
        rw [hmem_pre, hT1_pre]; by_cases hl0 : c_R.data.regs len = 0
        · simp only [hl0, ↓reduceIte]; rw [show bankBase = bankBase + 0 by pm_omega, hRel.mem_eq 0 (by pm_omega)]; exact hFits_R.2 0
        · have hpLt := hPtrLt (by pm_omega); simp only [hl0, ↓reduceIte]
          rw [show c_R.data.regs ptr + bankBase = bankBase + c_R.data.regs ptr by pm_omega, hRel.mem_eq _ hpLt]; exact hFits_R.2 _
      have hTagL : leafBitTag mode clsL (c_pre.data.mem (c_pre.data.regs regTmp1)) := by rw [hmem_pre, hT1_pre]; exact hMode.decode_tag hClsL hDec_L hPredL
      have hT1InBank : a_L ∈ Finset.Ico bankBase (bankBase + bankSize) := by
        dsimp [a_L]; split_ifs with hl0
        · exact Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩
        · have := hPtrLt (by pm_omega); exact Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩
      by_cases hCap0 : c_L.data.regs (capReg clsL) = 0
      · obtain ⟨c_lf, hs_lf, hpc_lf, hP_lf, hmem_lf, hq_lf, htc_lf, ht_lf, hFr_lf⟩ :=
          queryDispatch_tree_exec (spec := spec) (w := w) (maxTime := maxTime_L)
            hw hModeU hClsL hP_disp c_b rfl (by dsimp [c_b, c_lg]; pm_omega)
            (by simp [c_b, c_lg, RAMData.set, upd_sys_apply, hZPre])
            (by simp [c_b, c_lg, RAMData.set, upd_sys_apply, hOPre])
            (by simpa [c_b, c_lg, RAMData.set, upd_sys_apply] using hMemT1Fit)
            (by simpa [c_b, c_lg, RAMData.set, upd_sys_apply] using hTagL)
        have hRegLf : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → rg ≠ regCur → c_lf.data.regs rg = c_L.data.regs rg :=
          fun rg h1 h2 h3 h4 => by rw [hFr_lf rg h4 h3]; simp [c_b, c_lg, RAMData.set, Function.update_of_ne h3, hFr_pre rg h1 h2]
        have hCapLf : ∀ j : Fin 4, c_lf.data.regs (capReg j) = c_L.data.regs (capReg j) := fun j =>
          hRegLf _ (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide))
        have hZeroLf := (hRegLf regZero (by npr_ne) (by npr_ne) (by npr_ne) (by npr_ne)).trans hRel.zero_ok
        let c_ab := RAMCfg.mk abortPC c_lf.data (c_lf.time + 1) c_lf.queries c_lf.touched
        have hs_ab := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime_L) c_lf
          (by rw [hpc_lf]; simpa [capLeafCode] using hP_lf 0 (by simp)) (by rw [hCapLf clsL, hCap0, hZeroLf]) (by dsimp [c_b, c_lg] at ht_lf; pm_omega)
        exact .abortExit ptr len outR outLen q rem nextR c_ab hp_R hRangeIn hDec_R hSimR
          (fun ⟨_, hPosCap⟩ => by have := hPosCap clsL hClsL hPredL; pm_omega)
          (hs_pre.trans (hs_lg.trans (hs_b.trans (hs_lf.trans hs_ab)))) rfl hZeroLf
          ⟨by dsimp [c_ab, c_b, c_lg] at ht_lf ⊢; pm_omega, by dsimp [c_ab, c_b, c_lg] at ht_lf ⊢; pm_omega⟩ (hq_lf.trans hq_pre)
          (fun x hx => by
            rcases Finset.mem_insert.1 (htc_lf hx) with rfl | hxL
            · have hT1b : c_b.data.regs regTmp1 = a_L := by simp [c_b, c_lg, RAMData.set, upd_sys_apply, hT1_pre, a_L]
              rw [hT1b]; exact Finset.mem_union_right _ hT1InBank
            · exact Finset.mem_union_left _ (by simpa [c_b, c_lg, htc_pre] using hxL))
          (fun _ _ => by dsimp [c_ab]; rw [hmem_lf]; dsimp [c_b, c_lg, RAMData.set]; rw [hmem_pre])
          (fun rg hP => hRegLf rg hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1) (fun j _ => hCapLf j)
      · have hCapPre := hFr_pre (capReg clsL) (capReg_ne_sys_of clsL (by decide)) (capReg_ne_sys_of clsL (by decide))
        obtain ⟨nextL, hSimDisp, hPostL⟩ :=
          queryDispatch_exec_capped (spec := spec) (w := w) (n_q := n_q) (maxTime := maxTime_L)
            (rLen := fR len) (rOutLen := fR outLen) (clsL := clsL) (ansBudget := ansBudget)
            hw hModeU hClsL (by npr_ne) (by npr_ne) (capReg_ne_fR clsL len).symm (capReg_ne_fR clsL outLen)
            hP_disp c_pre hpc_pre hZPre hOPre (by rw [hLenPre]; pm_omega) (by rw [hCapPre]; pm_omega)
            (hCapPre.symm ▸ hRel.caps_fit clsL) (by rw [hT1_pre, hLenPre]; exact hFitsIn_L.1)
            hMemT1Fit hTagL (by rw [hmem_pre, hT1_pre, hLenPre]; exact hDec_L)
            (fun ans => by obtain ⟨hF1, _, hTR, _⟩ := hAnsR ans; obtain ⟨hF2, _⟩ := hOutBounds_L ans; rw [hT2_pre, hLenPre]; exact ⟨hF1, hF2, by clear * - ht_pre hTR hTime_L; pm_omega⟩)
            (by rw [hLenPre]; clear * - ht_pre hpre_R hTime_L; pm_omega)
        refine .queryStep q nextR nextL hSimR (by rw [hs_pre, hSimDisp])
          (fun _ => ⟨clsL, hClsL, hPredL, Nat.pos_of_ne_zero hCap0, hUniqL⟩) fun ans => ?_
        obtain ⟨_, _, hTR, hH', hFits', hROut⟩ := hAnsR ans; obtain ⟨_, hSubOut⟩ := hOutBounds_L ans
        obtain ⟨hMemBank, hMemOut⟩ := writeWords_bank_eq hRel.mem_eq hROut
        obtain ⟨hpcN, hOLN, hCapN, hFrN, hMemN, hQN, hTcN, hTN⟩ := hPostL ans
        rw [hCapPre] at hCapN; rw [hmem_pre, hT2_pre] at hMemN; rw [hLenPre] at hTN
        have hKeepN : ∀ rg, rg ≠ fR outLen → rg ≠ capReg clsL → rg ≠ regCur → rg ≠ regTmp3 →
            rg ≠ regTmp1 → rg ≠ regTmp2 → (nextL ans).data.regs rg = c_L.data.regs rg :=
          fun rg h1 h2 h3 h4 h5 h6 => (hFrN rg (by simp [h1, h2, h3, h4])).trans (hFr_pre rg h5 h6)
        have hKeepCap : ∀ j : Fin 4, j ≠ clsL → (nextL ans).data.regs (capReg j) = c_L.data.regs (capReg j) :=
          fun j hj => hKeepN _ (capReg_ne_fR j outLen) (fun h => hj (capReg_injective h))
            (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide))
            (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide))
        refine ⟨hH', hFits',
          hRel.of_preserved
            (fun k hk hmem => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                                 exact hKeepN _ (sysReg_ne_fR k hk outLen) (capReg_ne_sys_of clsL (by pm_omega)).symm
                                   (sysReg_ne (by pm_omega)) (sysReg_ne (by pm_omega)) (sysReg_ne (by pm_omega)) (sysReg_ne (by pm_omega)))
            (fun j => by by_cases hj : j = clsL
                         · subst hj; rw [hCapN]; have := hRel.caps_fit j; pm_omega
                         · rw [hKeepCap j hj]; exact hRel.caps_fit j)
            (fun i => by by_cases hi : i = outLen
                         · subst hi; simp [nextR, hOLN]
                         · rw [hKeepN (fR i) (fun h => hi (fR_injective h)) (capReg_ne_fR clsL i).symm (by npr_ne) (by npr_ne) (by npr_ne) (by npr_ne), hRel.regs_eq i]
                           simp [nextR, Function.update_of_ne hi])
            (fun a ha => by dsimp [nextR]; rw [hMemN]; exact hMemBank a ha),
          by dsimp [nextR]; rw [hpcN, hNextOff],
          by dsimp [nextR]; clear * - hTN ht_pre; pm_omega, ⟨by dsimp [nextR]; pm_omega, hTR⟩, ⟨rfl, by rw [hQN, hq_pre]⟩,
          fun x hx => by
            have hx' := hTcN hx; rw [hT1_pre, hT2_pre, hLenPre, htc_pre] at hx'
            simp only [Finset.mem_union, Finset.mem_insert] at hx'
            rcases hx' with ((rfl | hxL) | hx2) | hx3
            · exact Finset.mem_union_right _ hT1InBank
            · exact Finset.mem_union_left _ hxL
            · exact Finset.mem_union_right _ (hFitsIn_L.2 hx2)
            · exact Finset.mem_union_right _ (hSubOut hx3),
          fun a ha => by rw [hMemN]; exact hMemOut a ha,
          fun rg hP => hKeepN rg (hP.2.2.2.2.2.2.1 outLen) (hP.2.2.2.2.2.2.2 clsL hClsL) hP.2.2.2.1 hP.2.2.1 hP.1 hP.2.1,
          fun j hj => by by_cases heq : j = clsL
                         · subst heq; simp [hCapN, hPredL]
                         · rw [hKeepCap j heq, hUniqL j hj, decide_eq_false heq]; simp⟩

/-- Core one-instruction lockstep classification for `relocProg` simulating `p_R`. -/
private theorem relocProg_step_core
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
  have hPre1 : ∀ {ins : RAMInstr r_R}, p_R[c_R.pc]? = some ins →
      ramInstrPreCost w RAMMacros.none ins c_R.data.regs = 1 → c_R.time + 1 ≤ maxTime_R := fun hp h1 => by
    by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp, h1, hnt, supportAnsAt])
  have hSeg0 : ∀ {ins : RAMInstr (linkRegs r_R r_A)} {rest : RAMProgram (linkRegs r_R r_A)},
      relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC (basePC + relocOff mode p_R c_R.pc) p_R[c_R.pc] = ins :: rest →
      p_L[c_L.pc]? = some ins := fun heq => by
    have h0 := hSegL 0 (by rw [heq]; simp); rw [Nat.add_zero] at h0; rw [hpc_L]; simpa [heq] using h0
  have mkSetTmp1 : ∀ (v : ℕ) (c_L1 : RAMCfg (linkRegs r_R r_A)),
      c_L1.data = c_L.data.set regTmp1 v → PhaseRel w bankBase bankSize c_R c_L1 := fun v c_L1 hL1 =>
    hRel.of_preserved
      (fun k hk hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; simp [hL1, RAMData.set, Function.update_of_ne (sysReg_ne (by pm_omega) : sysReg k hk ≠ regTmp1)])
      (fun j => by simp [hL1, RAMData.set, Function.update_of_ne (capReg_ne_sys_of j (k := 16) (by decide)), hRel.caps_fit j])
      (fun i => by simp [hL1, RAMData.set, upd_sys_fR, hRel.regs_eq i])
      (by rw [hL1]; exact hRel.mem_eq)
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
        (by dsimp; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hLen1]; pm_omega)
        (by dsimp; pm_omega) ⟨by dsimp; pm_omega, htR⟩ ⟨rfl, rfl⟩ Finset.subset_union_left (fun _ _ => rfl)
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
        (by dsimp; pm_omega) ⟨by dsimp; pm_omega, htR⟩ ⟨rfl, rfl⟩ Finset.subset_union_left (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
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
        (by dsimp; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hLen1]; pm_omega)
        (by dsimp; pm_omega) ⟨by dsimp; pm_omega, htR⟩ ⟨rfl, rfl⟩ Finset.subset_union_left (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  cases hI : p_R[c_R.pc] with
  | query ptr len outR outLen =>
      have hp_R' : p_R[c_R.pc]? = some (.query ptr len outR outLen) := hI ▸ hp_R
      exact relocProg_step_query hw hBankPos hBankFit hMode hProg hHalts hFits_R hRel hpc_L (hTimeQ ptr len outR outLen hp_R') hp_R'
  | «macro» m p1 p2 p3 p4 =>
      exfalso; rw [hI] at hp_R; apply hNoFault; unfold ramStepWithin ramStep; simp only [hp_R, RAMMacros.none]; split_ifs <;> simp [supportAnsAt]
  | const d v =>
      rw [hI] at hp_R hSegL
      have htR := hPre1 hp_R rfl
      have hFv : Fits w v := by by_contra hnf; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hnf, supportAnsAt])
      exact mkSetReg d v (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hFv, supportAnsAt])
        (exec_const c_R hp_R hFv htR) (exec_const c_L (hSeg0 (by rw [hI]; rfl)) hFv (by pm_omega))
  | copy d s =>
      rw [hI] at hp_R hSegL; have htR := hPre1 hp_R rfl
      exact mkSetReg d (c_R.data.regs s) (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, supportAnsAt])
        (exec_copy c_R hp_R rfl htR) (exec_copy c_L (hSeg0 (by rw [hI]; rfl)) (hRel.regs_eq s) (by pm_omega))
  | bin op d i1 i2 =>
      rw [hI] at hp_R hSegL; let v := op.eval (c_R.data.regs i1) (c_R.data.regs i2); have htR := hPre1 hp_R rfl
      have hFv : Fits w v := by by_contra hnf; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hnf, supportAnsAt, v])
      exact mkSetReg d v (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hFv, supportAnsAt, v])
        (exec_bin c_R hp_R rfl hFv htR) (exec_bin c_L (hSeg0 (by rw [hI]; rfl)) (by rw [hRel.regs_eq i1, hRel.regs_eq i2]) hFv (by pm_omega))
  | load d a =>
      rw [hI] at hp_R hSegL; have htR := hPre1 hp_R rfl
      let addr := c_R.data.regs a; let val := c_R.data.mem addr
      let c_R' := RAMCfg.mk (c_R.pc + 1) (c_R.data.set d val) (c_R.time + 1) c_R.queries (insert addr c_R.touched)
      have hMemR : RAMStep.next c_R' ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := by
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, supportAnsAt, c_R', addr, val]
      have hHalts' := hHalts.2.2.2.2.2 (.next c_R') hMemR
      have haLt : addr < bankSize := by cases fuel with | zero => exact False.elim hHalts' | succ _ => exact hHalts'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hpL1 : p_L[c_L.pc + 1]? = some (.load (fR d) regTmp1) := by rw [hpc_L]; simpa [relocInstr] using hSegL 1 (by simp [relocInstrLen])
      let c_L1 := RAMCfg.mk (c_L.pc + 1) (c_L.data.set regTmp1 (addr + bankBase)) (c_L.time + 1) c_L.queries c_L.touched
      let c_L' := RAMCfg.mk (c_L.pc + 2) (c_L1.data.set (fR d) val) (c_L1.time + 1) c_L1.queries (insert (addr + bankBase) c_L1.touched)
      have hsL0 := exec_bin (spec := spec) (w := w) (maxTime := maxTime_L) (v := addr + bankBase) c_L (hSeg0 (by rw [hI]; rfl)) (by simp [RAMBinOp.eval, hRel.regs_eq a, hRel.bank_ok]; rfl) (by unfold Fits; pm_omega) (by pm_omega)
      have hsL1 := exec_load (spec := spec) (w := w) (maxTime := maxTime_L) (addr := addr + bankBase) (v := val) c_L1 hpL1 (by simp [c_L1, RAMData.set])
        (by dsimp [c_L1, val]; rw [show addr + bankBase = bankBase + addr by pm_omega]; exact hRel.mem_eq addr haLt) (by dsimp [c_L1]; pm_omega)
      exact .detNext c_R' c_L' hHalts' ((ramDataFits_ramStepWithin hFits_R (supportAnsAt_subset_support ansBudget _ hMemR)).1 c_R' rfl)
        (exec_load c_R hp_R rfl rfl htR) (hsL0.trans hsL1) ((mkSetTmp1 _ c_L1 rfl).set_fR c_R' c_L' d val rfl rfl)
        (by dsimp [c_L', c_R']; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        (by dsimp [c_L', c_L1, c_R']; pm_omega) ⟨by dsimp [c_R']; pm_omega, htR⟩ ⟨rfl, rfl⟩
        (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | hx' <;> [exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩); exact Finset.mem_union_left _ hx'])
        (fun _ _ => rfl)
        (fun rg hP => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.1 d), Function.update_of_ne hP.1])
        (fun j _ => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (capReg_ne_fR j d), Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide))])
  | store a s =>
      rw [hI] at hp_R hSegL; have htR := hPre1 hp_R rfl
      let addr := c_R.data.regs a; let val := c_R.data.regs s
      let c_R' := RAMCfg.mk (c_R.pc + 1) ⟨c_R.data.regs, Function.update c_R.data.mem addr val⟩ (c_R.time + 1) c_R.queries (insert addr c_R.touched)
      have hMemR : RAMStep.next c_R' ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime_R p_R c_R) := by
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, supportAnsAt, c_R', addr, val]
      have hHalts' := hHalts.2.2.2.2.2 (.next c_R') hMemR
      have haLt : addr < bankSize := by cases fuel with | zero => exact False.elim hHalts' | succ _ => exact hHalts'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hpL1 : p_L[c_L.pc + 1]? = some (.store regTmp1 (fR s)) := by rw [hpc_L]; simpa [relocInstr] using hSegL 1 (by simp [relocInstrLen])
      let c_L1 := RAMCfg.mk (c_L.pc + 1) (c_L.data.set regTmp1 (addr + bankBase)) (c_L.time + 1) c_L.queries c_L.touched
      let c_L' := RAMCfg.mk (c_L.pc + 2) ⟨c_L1.data.regs, Function.update c_L1.data.mem (addr + bankBase) val⟩ (c_L1.time + 1) c_L1.queries (insert (addr + bankBase) c_L1.touched)
      have hsL0 := exec_bin (spec := spec) (w := w) (maxTime := maxTime_L) (v := addr + bankBase) c_L (hSeg0 (by rw [hI]; rfl)) (by simp [RAMBinOp.eval, hRel.regs_eq a, hRel.bank_ok]; rfl) (by unfold Fits; pm_omega) (by pm_omega)
      have hsL1 := exec_store (spec := spec) (w := w) (maxTime := maxTime_L) (addr := addr + bankBase) (v := val) c_L1 hpL1 (by simp [c_L1, RAMData.set])
        (by simp [c_L1, RAMData.set, Function.update_of_ne ((sysReg_ne_fR 16 (by decide) s).symm), hRel.regs_eq s]; rfl) (by dsimp [c_L1]; pm_omega)
      have hRel1 := mkSetTmp1 (addr + bankBase) c_L1 rfl
      exact .detNext c_R' c_L' hHalts' ((ramDataFits_ramStepWithin hFits_R (supportAnsAt_subset_support ansBudget _ hMemR)).1 c_R' rfl)
        (exec_store c_R hp_R rfl rfl htR) (hsL0.trans hsL1)
        ⟨hRel1.zero_ok, hRel1.one_ok, hRel1.bank_ok, hRel1.banksz_ok, hRel1.caps_fit, hRel1.regs_eq,
         fun u hu => by
           dsimp [c_L', c_L1, c_R']
           by_cases hEq : u = addr
           · subst hEq; rw [show bankBase + addr = addr + bankBase by pm_omega]; simp
           · rw [Function.update_of_ne (by pm_omega), Function.update_of_ne hEq]; exact hRel.mem_eq u hu⟩
        (by dsimp [c_L', c_R']; rw [hpc_L, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        (by dsimp [c_L', c_L1, c_R']; pm_omega) ⟨by dsimp [c_R']; pm_omega, htR⟩ ⟨rfl, rfl⟩
        (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | hx' <;> [exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩); exact Finset.mem_union_left _ hx'])
        (fun u hOut => by dsimp [c_L', c_L1, RAMData.set]; rw [Function.update_of_ne (by dsimp [addr] at haLt ⊢; rcases hOut with hOut | hOut <;> pm_omega)])
        (fun rg hP => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne hP.1])
        (fun j _ => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide))])
  | jump t =>
      rw [hI] at hp_R hSegL; have htR := hPre1 hp_R rfl
      exact mkJump t htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, supportAnsAt])
        (exec_jump c_R hp_R htR) (exec_jump c_L (hSeg0 (by rw [hI]; rfl)) (by pm_omega))
  | branch cnd t =>
      rw [hI] at hp_R hSegL; have htR := hPre1 hp_R rfl
      cases cnd with
      | eq i1 i2 =>
          have hpL0 : p_L[c_L.pc]? = some (.branch (.eq (fR i1) (fR i2)) (relocTarget mode p_R basePC abortPC t)) := hSeg0 (by rw [hI]; rfl)
          by_cases hEq : c_R.data.regs i1 = c_R.data.regs i2
          · exact mkJump t htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hEq, supportAnsAt])
              (exec_branch_eq_true c_R hp_R hEq htR) (exec_branch_eq_true c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2, hEq]) (by pm_omega))
          · exact mkFall (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hEq, supportAnsAt])
              (exec_branch_eq_false c_R hp_R hEq htR) (exec_branch_eq_false c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2]; exact hEq) (by pm_omega))
      | lt i1 i2 =>
          have hpL0 : p_L[c_L.pc]? = some (.branch (.lt (fR i1) (fR i2)) (relocTarget mode p_R basePC abortPC t)) := hSeg0 (by rw [hI]; rfl)
          by_cases hLt : c_R.data.regs i1 < c_R.data.regs i2
          · exact mkJump t htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hLt, supportAnsAt])
              (exec_branch_lt_true c_R hp_R hLt htR) (exec_branch_lt_true c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2]; exact hLt) (by pm_omega))
          · exact mkFall (by rw [hI]; rfl) htR (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hLt, supportAnsAt])
              (exec_branch_lt_false c_R hp_R hLt htR) (exec_branch_lt_false c_L hpL0 (by rw [hRel.regs_eq i1, hRel.regs_eq i2]; exact hLt) (by pm_omega))
  | rand d s =>
      rw [hI] at hp_R hSegL; have htR := hPre1 hp_R rfl
      let nextR : unifSpec.Range (c_R.data.regs s) → RAMCfg r_R := fun v =>
        RAMCfg.mk (c_R.pc + 1) (c_R.data.set d v.val) (c_R.time + 1) c_R.queries c_R.touched
      let nextL : unifSpec.Range (c_R.data.regs s) → RAMCfg (linkRegs r_R r_A) := fun v =>
        RAMCfg.mk (c_L.pc + 1) (c_L.data.set (fR d) v.val) (c_L.time + 1) c_L.queries c_L.touched
      have hSimR := simulateQ_ramExec_rand (ansBudget := ansBudget) w maxTime_R c_R hp_R rfl htR (hFits_R.1 s)
      have hSimL := simulateQ_ramExec_rand (ansBudget := ansBudget) w maxTime_L c_L (hSeg0 (by rw [hI]; rfl)) (hRel.regs_eq s) (by pm_omega) (hFits_R.1 s)
      refine .randNext s nextR nextL hSimR hSimL fun v => ?_
      have hFv : Fits w v.val := by unfold Fits; have := v.isLt; have := hFits_R.1 s; pm_omega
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
        by dsimp [nextL, nextR]; pm_omega, ⟨by dsimp [nextR]; pm_omega, htR⟩, ⟨rfl, rfl⟩,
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
        have htR' : c_R.time + 1 + nw ≤ maxTime_R := by pm_omega
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, htR', hFitsH,
          supportAnsAt, out_R, c_R_end, nw]
      have hEndR := hHalts.2.2.2.2.2 (.halt out_R c_R_end) hMemH
      have hRangeH : ∀ x ∈ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw),
          x < bankSize :=
        fun x hx => hEndR.2.2.2.1 x (Finset.mem_union_right _ hx)
      have hPtrLt : 0 < c_R.data.regs len → c_R.data.regs ptr < bankSize := by
        intro hpos
        have hposNw : 1 ≤ nw := by
          dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by pm_omega, ↓reduceIte]
          exact Nat.div_pos (by pm_omega) (by pm_omega)
        exact hRangeH (c_R.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩)
      obtain ⟨c_exit, hsEx, hpcEx, hmemEx, hqEx, htcEx, htEx, hOPEx, hOLEx, hFrEx⟩ :=
        relocHaltCode_exec (spec := spec) (w := w) (maxTime := maxTime_L)
          (bankBase := bankBase) (bankSize := bankSize)
          hSegL c_L hpc_L (by pm_omega) hRel.zero_ok hRel.bank_ok (by pm_omega)
          (by rw [hRel.regs_eq len, hRel.regs_eq ptr]; exact hPtrLt)
      rw [hRel.regs_eq len, hRel.regs_eq ptr] at hOPEx
      rw [hRel.regs_eq len] at hOLEx
      have hOutBounds : bankBase ≤ c_exit.data.regs regOutPtr ∧
          c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤ bankBase + bankSize := by
        rw [hOPEx, hOLEx]; by_cases hl0 : c_R.data.regs len = 0
        · simp [hl0, wordsFor_zero]
        · have hposNw : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by pm_omega, ↓reduceIte]; exact Nat.div_pos (by pm_omega) (by pm_omega)
          have hEndLt := hRangeH (c_R.data.regs ptr + nw - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
          simp only [hl0, ↓reduceIte]; dsimp [nw] at hEndLt; pm_omega
      refine .haltExit out_R c_R_end c_exit
        (ramExec_det_halt hp_R htR (by unfold ramStep; simp [hp_R, hFitsH, out_R, c_R_end, nw]) (by dsimp [c_R_end]; pm_omega))
        hsEx hEndR hFits_R
        (hRel.of_preserved
          (fun k hk hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; exact hFrEx _ (sysReg_ne (by pm_omega)) (sysReg_ne (by pm_omega)))
          (fun j => by rw [hFrEx _ (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide))]; exact hRel.caps_fit j)
          (fun i => (hFrEx (fR i) (by npr_ne) (by npr_ne)).trans (hRel.regs_eq i))
          (by rw [hmemEx]; exact hRel.mem_eq))
        hpcEx (by rw [hmemEx, hOPEx, hOLEx]; exact unpackWords_bank_eq hRel.mem_eq hRangeH) hOutBounds
        ⟨by rw [hOLEx]; dsimp [c_R_end, nw]; pm_omega, by dsimp [c_R_end]; pm_omega⟩ ⟨rfl, hqEx⟩
        (by rw [htcEx]; exact Finset.subset_union_left) (fun _ _ => by rw [hmemEx])
        (fun rg hP => hFrEx rg hP.2.2.2.2.1 hP.2.2.2.2.2.1)
        (fun j _ => hFrEx (capReg j) (capReg_ne_sys_of j (by decide)) (capReg_ne_sys_of j (by decide)))

end RelocSimPrivate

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
  relocProg_step_core hw hBankPos hBankFit hMode hProg hHalts hFits_R hRel hpc_L (by pm_omega)
    fun _ _ _ _ hp_R' => by
      have hPre := hHalts.2.2.2.2.1
      unfold ramQueryPreOK at hPre
      rw [hp_R'] at hPre
      have := hPre.1
      pm_omega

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
  cases mode <;> simp [activeCapSum, modeNumClasses] at h0 h1 h2 h3 ⊢ <;> pm_omega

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
    simp [activeCapSum, modeNumClasses, capReg, Fin.ext_iff] at hCls hPos h0 h1 h2 h3 ⊢ <;> pm_omega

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
          rcases relocProg_halts_sim_unified hw hBankPos hBankFit hMode hProg hH' hF' hR' hpc' (by pm_omega) o ho' with
            ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, htM, hqM, htEnd, hqEnd, hPost, hFE, hRE, hOEq,
              hOB1, hOB2, hTEx, hQEx, hCSEx, hTcEx, hMEx, hPEx⟩ |
            ⟨c_ab, hoAb, hpcAb, hzAb, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
          · exact Or.inl ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, by pm_omega, by pm_omega, htEnd, hqEnd,
              hPost, hFE, hRE, hOEq, hOB1, hOB2, by pm_omega, by pm_omega,
              fun hNU => (hCSEx hNU).trans (hCS hNU),
              touched_union_trans hTc hTcEx,
              fun a ha => (hMEx a ha).trans (hMOut a ha), fun rg hP => (hPEx rg hP).trans (hPr rg hP)⟩
          · exact Or.inr ⟨c_ab, hoAb, hpcAb, hzAb, htAb, by pm_omega,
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
        exact stepLift hH' hFits' hRel' hpc' (by pm_omega) (by pm_omega) htLe (by pm_omega) (by pm_omega)
          (by pm_omega) (fun _ => by pm_omega) hTc hMOut hPr ho
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨v, _, hoV⟩ := ho
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapEq⟩ := hBr v
        have hCS := activeCapSum_congr hCapEq
        exact stepLift hH' hFits' hRel' hpc' (by pm_omega) (by pm_omega) htLe (by pm_omega) (by pm_omega)
          (by pm_omega) (fun _ => by pm_omega) hTc hMOut hPr hoV
      · have hCS := activeCapSum_congr hCapEx
        rw [hExecL] at ho
        exact Or.inl ⟨out_R, c_R_end, c_exit, ho, hpcEx, by pm_omega, by pm_omega, htEnd, hqEnd, hPost,
          hFitsEnd, hRelEnd, hOutEq, hOB1, hOB2, by pm_omega, by pm_omega, fun _ => by pm_omega,
          hTcEx, hMOutEx, hPrEx⟩
      · have hCS := activeCapSum_congr hCapAb
        rw [hExecAb] at ho
        exact Or.inr ⟨c_ab, ho, hpcAb, hzAb, htAb2, by pm_omega, fun _ => by pm_omega, hTcAb, hMAb, hPAb⟩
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
          pm_omega
        exact stepLift hH' hFits' hRel' hpc' (by pm_omega) (by pm_omega) htLe (by pm_omega) hqLe'
          (by pm_omega) hCS hTc hMOut hPr hoA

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
        Or.inl ⟨out_R, c_R_end, c_exit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by pm_omega, h14, h15 hNotU, h16, h17, h18⟩)
      (fun ⟨c_ab, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
        Or.inr ⟨c_ab, h1, h2, h3, h4, h5, h6 hNotU, h7, h8, h9⟩)

end Computational.Proofs.WordRAM.Link.NativePhaseReloc
