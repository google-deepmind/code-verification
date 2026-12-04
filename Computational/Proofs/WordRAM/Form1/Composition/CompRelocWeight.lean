/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
-- proof-setup: allow-public-import (relocProg / CapMode appear in public linear-reloc theorem signatures)
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap

/-!
# Linear-Overhead Relocated Description-Bit Weights (`CompRelocWeight`)

Untrusted, proofs only (`Computational/Proofs/`, `0` `ReductionDsl` imports, `0` edits to
`Specifications/`, `Theorems/`, or `Link/`).

Replaces the coarse `250 * descBits` relocation multiplier with exact linear per-instruction
relocation weights parameterized by `p.length`, `wideSumAt (2 ^ 25) p`, and special-instruction
counts (`progQueryCount`, `progHaltCount`, `progMacroCount`):

* **`kindPhaseRelocWeight25` / `kindTransducerRelocWeight25` / `KindRelocLinearOK`** (`#66 kindRed`,
  PC `< 2 ^ 25` → `B_pc ≤ 52`, `96` bits/plain-instr + `2500`/query + `300`/halt + `140`/macro).
* **`prefPhaseRelocWeight25` / `prefTransducerRelocWeight25` / `PrefRelocLinearOK`** (`#67 prefixRedG`,
  PC `< 2 ^ 23` → `B_pc ≤ 48`, `92` bits/plain-instr + `1500`/query + `300`/halt + `140`/macro).
* **`relocProg_twoSum_length_le_linear`** & **`relocProg_twoSum_ramInstrBits_le_linear`**:
  sharp linear length and instruction-bit bounds for `NativePhaseReloc.relocProg .twoSum`,
  proved strictly inside `Form1/Composition/` with zero edits to `Link/`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight

open _root_.MainSecurity (OracleRAMTransducer RAMInstr RAMProgram TwoStageRAMTransducer
  natFieldBits ramInstrBits)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow natFieldBits_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode capLeafCode capReg fR
  queryAddrPre queryDispatchCode queryDispatchLen relocHaltCode relocInstr relocInstrLen
  relocInstr_length relocOff relocProg relocProgAux relocProg_length relocQueryCode relocQueryLen
  relocTarget regBank regBankSz regCur regOne regOutLen regOutPtr regTmp1 regTmp2 regTmp3
  regZero sysReg)

/-! ## §1. Wide-Field Bits & Special-Instruction Counts (Zero `ReductionDsl` Imports) -/

/-- Largest numeric field of a `RAMInstr` (mirrors `Compile.CodeSize.fmax`). -/
@[expose] def fmaxInstr {r : ℕ} : RAMInstr r → ℕ
  | .const d v => max d.val v
  | .copy d s => max d.val s.val
  | .bin _ d i j => max d.val (max i.val j.val)
  | .load d a => max d.val a.val
  | .store a s => max a.val s.val
  | .jump t => t
  | .branch (.eq i j) t => max i.val (max j.val t)
  | .branch (.lt i j) t => max i.val (max j.val t)
  | .rand d s => max d.val s.val
  | .query p l o n => max p.val (max l.val (max o.val n.val))
  | .macro m p l o n => max m (max p.val (max l.val (max o.val n.val)))
  | .halt p l => max p.val l.val

/-- Wide-field bit charge of a single instruction above threshold `N` (mirrors `CodeSize.wideBits`). -/
@[expose] def wideBitsAt {r : ℕ} (N : ℕ) (i : RAMInstr r) : ℕ :=
  if fmaxInstr i ≤ N then 0 else natFieldBits (fmaxInstr i)

/-- Total wide-field bits of a program above threshold `N` (mirrors `CodeSize.wideSum`). -/
@[expose] def wideSumAt {r : ℕ} (N : ℕ) (p : RAMProgram r) : ℕ :=
  (p.map (wideBitsAt N)).sum

@[simp] theorem wideSumAt_nil {r : ℕ} (N : ℕ) : wideSumAt (r := r) N [] = 0 := rfl

@[simp] theorem wideSumAt_cons {r : ℕ} (N : ℕ) (i : RAMInstr r) (p : RAMProgram r) :
    wideSumAt N (i :: p) = wideBitsAt N i + wideSumAt N p := rfl

@[simp] theorem wideSumAt_append {r : ℕ} (N : ℕ) (p q : RAMProgram r) :
    wideSumAt N (p ++ q) = wideSumAt N p + wideSumAt N q := by
  simp [wideSumAt, List.map_append, List.sum_append]

/-- Predicate matching `.query` instructions. -/
@[expose] def isQueryInstr {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ => true
  | _ => false

/-- Predicate matching `.halt` instructions. -/
@[expose] def isHaltInstr {r : ℕ} : RAMInstr r → Bool
  | .halt _ _ => true
  | _ => false

/-- Predicate matching `.macro` instructions. -/
@[expose] def isMacroInstr {r : ℕ} : RAMInstr r → Bool
  | .macro _ _ _ _ _ => true
  | _ => false

/-- Predicate matching plain instructions (neither `.query`, `.halt`, nor `.macro`). -/
@[expose] def isPlainInstr {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ | .halt _ _ | .macro _ _ _ _ _ => false
  | _ => true

/-- Number of `.query` instructions in `p`. -/
@[expose] def progQueryCount {r : ℕ} (p : RAMProgram r) : ℕ := p.countP isQueryInstr

/-- Number of `.halt` instructions in `p`. -/
@[expose] def progHaltCount {r : ℕ} (p : RAMProgram r) : ℕ := p.countP isHaltInstr

/-- Number of `.macro` instructions in `p`. -/
@[expose] def progMacroCount {r : ℕ} (p : RAMProgram r) : ℕ := p.countP isMacroInstr

/-- Every instruction in `p` is plain (zero `.query`, `.halt`, or `.macro` instructions). -/
@[expose] def PlainProg {r : ℕ} (p : RAMProgram r) : Prop := p.all isPlainInstr = true

@[simp] theorem progQueryCount_nil {r : ℕ} : progQueryCount (r := r) [] = 0 := rfl
@[simp] theorem progHaltCount_nil {r : ℕ} : progHaltCount (r := r) [] = 0 := rfl
@[simp] theorem progMacroCount_nil {r : ℕ} : progMacroCount (r := r) [] = 0 := rfl

@[simp] theorem progQueryCount_append {r : ℕ} (p q : RAMProgram r) :
    progQueryCount (p ++ q) = progQueryCount p + progQueryCount q := List.countP_append ..

@[simp] theorem progHaltCount_append {r : ℕ} (p q : RAMProgram r) :
    progHaltCount (p ++ q) = progHaltCount p + progHaltCount q := List.countP_append ..

@[simp] theorem progMacroCount_append {r : ℕ} (p q : RAMProgram r) :
    progMacroCount (p ++ q) = progMacroCount p + progMacroCount q := List.countP_append ..

theorem progQueryCount_le_length {r : ℕ} (p : RAMProgram r) : progQueryCount p ≤ p.length :=
  List.countP_le_length

theorem progHaltCount_le_length {r : ℕ} (p : RAMProgram r) : progHaltCount p ≤ p.length :=
  List.countP_le_length

theorem progMacroCount_le_length {r : ℕ} (p : RAMProgram r) : progMacroCount p ≤ p.length :=
  List.countP_le_length

@[simp] theorem plainProg_nil {r : ℕ} : PlainProg (r := r) [] := rfl

theorem plainProg_cons {r : ℕ} {i : RAMInstr r} {p : RAMProgram r} :
    PlainProg (i :: p) ↔ isPlainInstr i = true ∧ PlainProg p := by
  simp [PlainProg]

theorem plainProg_append {r : ℕ} {p q : RAMProgram r} :
    PlainProg (p ++ q) ↔ PlainProg p ∧ PlainProg q := by
  simp [PlainProg]

theorem plainProg_counts_zero {r : ℕ} {p : RAMProgram r} (hp : PlainProg p) :
    progQueryCount p = 0 ∧ progHaltCount p = 0 ∧ progMacroCount p = 0 := by
  induction p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i tl ih =>
      rw [plainProg_cons] at hp
      obtain ⟨hq, hh, hm⟩ := ih hp.2
      have hq0 : isQueryInstr i = false := by cases i <;> simp [isPlainInstr, isQueryInstr] at hp ⊢
      have hh0 : isHaltInstr i = false := by cases i <;> simp [isPlainInstr, isHaltInstr] at hp ⊢
      have hm0 : isMacroInstr i = false := by cases i <;> simp [isPlainInstr, isMacroInstr] at hp ⊢
      simp only [progQueryCount, progHaltCount, progMacroCount, List.countP_cons, hq0, hh0, hm0,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨hq, hh, hm⟩

/-! ## §2. Linear Relocated Weights & Contracts (`#66 kindRed` & `#67 prefixRedG`) -/

/-- Linear relocated instruction-bit weight for one phase of `R_kind` (`#66`, PC `< 2 ^ 25`,
`B_pc ≤ 52`). -/
@[expose] def kindPhaseRelocWeight25 {r : ℕ} (p : RAMProgram r) : ℕ :=
  97 * p.length + wideSumAt (2 ^ 25) p +
    2500 * progQueryCount p + 300 * progHaltCount p + 140 * progMacroCount p

/-- Total linear relocated instruction-bit weight across all 3 phases of an `OracleRAMTransducer`. -/
@[expose] def kindTransducerRelocWeight25 (R : OracleRAMTransducer) : ℕ :=
  kindPhaseRelocWeight25 R.initP + kindPhaseRelocWeight25 R.handleP +
    kindPhaseRelocWeight25 R.finishP

/-- Total raw instruction count across all 3 phases of an `OracleRAMTransducer`. -/
@[expose] def kindPhaseLenSum (R : OracleRAMTransducer) : ℕ :=
  R.initP.length + R.handleP.length + R.finishP.length

/-- Linear relocation budget contract for `#66` (`kindRed`) at advice budget `D_comp`
(`46 * 700000 + 200 < 2 ^ 25`). -/
@[expose] def KindRelocLinearOK (R : OracleRAMTransducer) (D_comp : ℕ) : Prop :=
  R.r ≤ 256 ∧ R.descBits ≤ 2 ^ 50 ∧ kindPhaseLenSum R ≤ 700000 ∧
    kindTransducerRelocWeight25 R + 2 ^ 18 ≤ D_comp

theorem KindRelocLinearOK.mono {R : OracleRAMTransducer} {D₁ D₂ : ℕ}
    (h : KindRelocLinearOK R D₁) (hLe : D₁ ≤ D₂) : KindRelocLinearOK R D₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hLe⟩

/-- Linear relocated instruction-bit weight for one phase of `prefixRedG` (`#67`, PC `< 2 ^ 23`,
`B_pc ≤ 48`). -/
@[expose] def prefPhaseRelocWeight25 {r : ℕ} (p : RAMProgram r) : ℕ :=
  93 * p.length + wideSumAt (2 ^ 25) p +
    1500 * progQueryCount p + 300 * progHaltCount p + 140 * progMacroCount p

/-- Total linear relocated instruction-bit weight across all 6 phases of a
`TwoStageRAMTransducer`. -/
@[expose] def prefTransducerRelocWeight25 (R : TwoStageRAMTransducer) : ℕ :=
  prefPhaseRelocWeight25 R.initP + prefPhaseRelocWeight25 R.handlePreP +
    prefPhaseRelocWeight25 R.chDoneP + prefPhaseRelocWeight25 R.resumeP +
    prefPhaseRelocWeight25 R.handlePostP + prefPhaseRelocWeight25 R.finishP

/-- Total raw instruction count across all 6 phases of a `TwoStageRAMTransducer`. -/
@[expose] def prefPhaseLenSum (R : TwoStageRAMTransducer) : ℕ :=
  R.initP.length + R.handlePreP.length + R.chDoneP.length +
    R.resumeP.length + R.handlePostP.length + R.finishP.length

/-- Total `.query` count across all 6 phases of a `TwoStageRAMTransducer`. -/
@[expose] def prefPhaseQuerySum (R : TwoStageRAMTransducer) : ℕ :=
  progQueryCount R.initP + progQueryCount R.handlePreP + progQueryCount R.chDoneP +
    progQueryCount R.resumeP + progQueryCount R.handlePostP + progQueryCount R.finishP

/-- Total `.halt` count across all 6 phases of a `TwoStageRAMTransducer`. -/
@[expose] def prefPhaseHaltSum (R : TwoStageRAMTransducer) : ℕ :=
  progHaltCount R.initP + progHaltCount R.handlePreP + progHaltCount R.chDoneP +
    progHaltCount R.resumeP + progHaltCount R.handlePostP + progHaltCount R.finishP

/-- Linear relocation budget contract for `#67` (`prefixRedG`) at advice budget `D_comp`
(`2 * 2500000 + 18 * 2000 + 3 * 2000 + 1000 < 2 ^ 23`). -/
@[expose] def PrefRelocLinearOK (R : TwoStageRAMTransducer) (D_comp : ℕ) : Prop :=
  R.r ≤ 256 ∧ R.descBits ≤ 2 ^ 50 ∧
    prefPhaseLenSum R ≤ 2500000 ∧ prefPhaseQuerySum R ≤ 2000 ∧ prefPhaseHaltSum R ≤ 2000 ∧
    prefTransducerRelocWeight25 R + 2 ^ 21 ≤ D_comp

theorem PrefRelocLinearOK.mono {R : TwoStageRAMTransducer} {D₁ D₂ : ℕ}
    (h : PrefRelocLinearOK R D₁) (hLe : D₁ ≤ D₂) : PrefRelocLinearOK R D₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.trans hLe⟩

/-! ## §3. Wide-Field Bit Helpers (`const` & `macro` at `N₀ = 2 ^ 25`) -/

theorem natFieldBits_const_wideBitsAt_25 {r : ℕ} (d : Fin r) (v : ℕ) :
    natFieldBits v ≤ 54 + wideBitsAt (2 ^ 25) (.const d v) := by
  by_cases h : max d.val v ≤ 2 ^ 25
  · simp only [wideBitsAt, fmaxInstr, h, ↓reduceIte, Nat.add_zero]
    have hv : v < 2 ^ 26 := lt_of_le_of_lt (le_trans (le_max_right d.val v) h) (by norm_num)
    exact (natFieldBits_le_of_lt_pow (k := 26) hv).trans (by decide)
  · simp only [wideBitsAt, fmaxInstr, h, ↓reduceIte]
    have hmono : natFieldBits v ≤ natFieldBits (max d.val v) :=
      natFieldBits_mono (le_max_right d.val v)
    omega

theorem natFieldBits_macro_wideBitsAt_25 {r : ℕ} (id : ℕ) (p l o n : Fin r) :
    natFieldBits id ≤ 54 + wideBitsAt (2 ^ 25) (.macro id p l o n) := by
  by_cases h : max id (max p.val (max l.val (max o.val n.val))) ≤ 2 ^ 25
  · simp only [wideBitsAt, fmaxInstr, h, ↓reduceIte, Nat.add_zero]
    have hid : id < 2 ^ 26 := lt_of_le_of_lt (le_trans (le_max_left id _) h) (by norm_num)
    exact (natFieldBits_le_of_lt_pow (k := 26) hid).trans (by decide)
  · simp only [wideBitsAt, fmaxInstr, h, ↓reduceIte]
    have hmono : natFieldBits id ≤
        natFieldBits (max id (max p.val (max l.val (max o.val n.val)))) :=
      natFieldBits_mono (le_max_left _ _)
    omega

/-! ## §4. Linear Length & Bit Bounds for `NativePhaseReloc.relocProg .twoSum` -/

/-- Exact linear length bound for `relocProg .twoSum`:
`≤ 2 * p_R.length + 18 * progQueryCount p_R + 3 * progHaltCount p_R`. -/
theorem relocProg_twoSum_length_le_linear {r_R r_A : ℕ} (w n_q : ℕ)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ) :
    (relocProg (r_A := r_A) w n_q .twoSum p_R basePC exitPC abortPC).length ≤
      2 * p_R.length + 18 * progQueryCount p_R + 3 * progHaltCount p_R := by
  rw [relocProg_length]
  induction p_R with
  | nil => simp
  | cons hd tl ih =>
      have hhd : relocInstrLen .twoSum hd ≤
          2 + 18 * (if isQueryInstr hd then 1 else 0) +
            3 * (if isHaltInstr hd then 1 else 0) := by
        cases hd <;> simp [relocInstrLen, relocQueryLen, queryDispatchLen,
          isQueryInstr, isHaltInstr]
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        progQueryCount, progHaltCount, List.countP_cons] at ih ⊢
      split_ifs at hhd ⊢ <;> omega

private theorem relocOff_twoSum_le_sum {r_R : ℕ} (xs : RAMProgram r_R) (k : ℕ) :
    relocOff .twoSum xs k ≤ (xs.map (relocInstrLen .twoSum)).sum := by
  induction xs generalizing k with
  | nil => simp [relocOff]
  | cons hd tl ih =>
      cases k with
      | zero => simp [relocOff]
      | succ k' =>
          rw [relocOff, List.take_succ_cons, List.map_cons, List.sum_cons]
          change relocInstrLen .twoSum hd + relocOff .twoSum tl k' ≤ _
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add_left (ih k') _

private theorem natFieldBits_fR_le_20_local {r_R r_A : ℕ} (hr : r_R ≤ 256) (d : Fin r_R) :
    natFieldBits (fR (r_A := r_A) d).val ≤ 20 := by
  have hlt : (fR (r_A := r_A) d).val < 2 ^ 9 := by dsimp [fR]; omega
  exact natFieldBits_le_of_lt_pow (k := 9) hlt

private theorem natFieldBits_sysReg_le_12_local {r_R r_A : ℕ} {k : ℕ} (hk : k < 22) :
    natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 12 := by
  have hlt : (sysReg (r_R := r_R) (r_A := r_A) k hk).val < 2 ^ 5 := by dsimp [sysReg]; omega
  exact natFieldBits_le_of_lt_pow (k := 5) hlt

private theorem natFieldBits_capReg_le_10_local {r_R r_A : ℕ} (j : Fin 4) :
    natFieldBits (capReg (r_R := r_R) (r_A := r_A) j).val ≤ 10 := by
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩
  · change natFieldBits 6 ≤ 10; exact natFieldBits_le_of_lt_pow (k := 4) (by decide)
  · change natFieldBits 7 ≤ 10; exact natFieldBits_le_of_lt_pow (k := 4) (by decide)
  · change natFieldBits 8 ≤ 10; exact natFieldBits_le_of_lt_pow (k := 4) (by decide)
  · change natFieldBits 9 ≤ 10; exact natFieldBits_le_of_lt_pow (k := 4) (by decide)
  · omega

private theorem relocInstr_twoSum_ramInstrBits_le_linear {r_R r_A : ℕ} (w n_q : ℕ)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC curPC : ℕ) (instr : RAMInstr r_R)
    (hr : r_R ≤ 256) (hw192 : w ≤ 192)
    (hExit : natFieldBits exitPC ≤ 48)
    (hAb : natFieldBits abortPC ≤ 48)
    (hOff : ∀ t < p_R.length, natFieldBits (basePC + relocOff .twoSum p_R t) ≤ 48)
    (hCur : ∀ u ≤ 20, natFieldBits (curPC + u) ≤ 48) :
    ((relocInstr (r_A := r_A) w n_q .twoSum p_R basePC exitPC abortPC curPC instr).map
        ramInstrBits).sum ≤
      93 + wideBitsAt (2 ^ 25) instr +
        (if isQueryInstr instr then 1500 else 0) +
        (if isHaltInstr instr then 300 else 0) +
        (if isMacroInstr instr then 140 else 0) := by
  have hZ : natFieldBits (regZero (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 0) (by decide)
  have hO : natFieldBits (regOne (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 1) (by decide)
  have hB : natFieldBits (regBank (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 3) (by decide)
  have hBS : natFieldBits (regBankSz (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 4) (by decide)
  have hOP : natFieldBits (regOutPtr (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 14) (by decide)
  have hOL : natFieldBits (regOutLen (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 15) (by decide)
  have hT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 16) (by decide)
  have hT2 : natFieldBits (regTmp2 (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 17) (by decide)
  have hT3 : natFieldBits (regTmp3 (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 18) (by decide)
  have hCurR : natFieldBits (regCur (r_R := r_R) (r_A := r_A)).val ≤ 12 :=
    natFieldBits_sysReg_le_12_local (k := 19) (by decide)
  have hTargB : ∀ t, natFieldBits (relocTarget .twoSum p_R basePC abortPC t) ≤ 48 := by
    intro t; unfold relocTarget; split_ifs with ht
    · exact hOff t ht
    · exact hAb
  cases instr with
  | const d v =>
      have hd := natFieldBits_fR_le_20_local (r_A := r_A) hr d
      have hv := natFieldBits_const_wideBitsAt_25 d v
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega
  | copy d s =>
      have hd := natFieldBits_fR_le_20_local (r_A := r_A) hr d
      have hs := natFieldBits_fR_le_20_local (r_A := r_A) hr s
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega
  | bin op d i1 i2 =>
      have hd := natFieldBits_fR_le_20_local (r_A := r_A) hr d
      have h1 := natFieldBits_fR_le_20_local (r_A := r_A) hr i1
      have h2 := natFieldBits_fR_le_20_local (r_A := r_A) hr i2
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega
  | load d a =>
      have hd := natFieldBits_fR_le_20_local (r_A := r_A) hr d
      have ha := natFieldBits_fR_le_20_local (r_A := r_A) hr a
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega
  | store a s =>
      have ha := natFieldBits_fR_le_20_local (r_A := r_A) hr a
      have hs := natFieldBits_fR_le_20_local (r_A := r_A) hr s
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega
  | jump t =>
      have ht := hTargB t
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega
  | branch cnd t =>
      have ht := hTargB t
      cases cnd with
      | eq i1 i2 =>
          have h1 := natFieldBits_fR_le_20_local (r_A := r_A) hr i1
          have h2 := natFieldBits_fR_le_20_local (r_A := r_A) hr i2
          simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
          omega
      | lt i1 i2 =>
          have h1 := natFieldBits_fR_le_20_local (r_A := r_A) hr i1
          have h2 := natFieldBits_fR_le_20_local (r_A := r_A) hr i2
          simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
          omega
  | rand d s =>
      have hd := natFieldBits_fR_le_20_local (r_A := r_A) hr d
      have hs := natFieldBits_fR_le_20_local (r_A := r_A) hr s
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega
  | «macro» m p1 p2 p3 p4 =>
      have hm := natFieldBits_macro_wideBitsAt_25 m p1 p2 p3 p4
      have h1 := natFieldBits_fR_le_20_local (r_A := r_A) hr p1
      have h2 := natFieldBits_fR_le_20_local (r_A := r_A) hr p2
      have h3 := natFieldBits_fR_le_20_local (r_A := r_A) hr p3
      have h4 := natFieldBits_fR_le_20_local (r_A := r_A) hr p4
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega
  | halt ptr len =>
      have hp := natFieldBits_fR_le_20_local (r_A := r_A) hr ptr
      have hl := natFieldBits_fR_le_20_local (r_A := r_A) hr len
      have hc3 := hCur 3 (by decide)
      simp only [relocInstr, relocHaltCode, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ramInstrBits, isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true,
        ↓reduceIte]
      omega
  | query ptr len outR outLen =>
      have hp := natFieldBits_fR_le_20_local (r_A := r_A) hr ptr
      have hl := natFieldBits_fR_le_20_local (r_A := r_A) hr len
      have ho := natFieldBits_fR_le_20_local (r_A := r_A) hr outR
      have hol := natFieldBits_fR_le_20_local (r_A := r_A) hr outLen
      have hMinB : natFieldBits (min n_q (2 ^ w - 1)) ≤ 386 := by
        have hlt : min n_q (2 ^ w - 1) < 2 ^ 192 := by
          have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
          have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
          have hle := Nat.min_le_right n_q (2 ^ w - 1)
          omega
        exact natFieldBits_le_of_lt_pow (k := 192) hlt
      have hPreSum : ((queryAddrPre (r_A := r_A) (fR ptr) (fR len) (fR outR) curPC).map
          ramInstrBits).sum ≤ 390 := by
        have hc3 := hCur 3 (by decide)
        have hc6 := hCur 6 (by decide)
        have hc7 := hCur 7 (by decide)
        simp only [queryAddrPre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ramInstrBits]
        omega
      have hLeafSum : ∀ (cls : Fin 4),
          ((capLeafCode (r_A := r_A) (fR len) (fR outLen) cls abortPC (curPC + 20)).map
            ramInstrBits).sum ≤ 245 := by
        intro cls
        have hC := natFieldBits_capReg_le_10_local (r_R := r_R) (r_A := r_A) cls
        have hc20 := hCur 20 (by decide)
        simp only [capLeafCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ramInstrBits]
        omega
      have hDispSum : ((queryDispatchCode (r_A := r_A) w n_q .twoSum (fR len) (fR outLen) abortPC
            (curPC + 7)).map ramInstrBits).sum ≤ 1140 := by
        have hL1 := hLeafSum 1
        have hL0 := hLeafSum 0
        have hc16 := hCur 16 (by decide)
        simp only [queryDispatchCode, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
        rw [show curPC + 7 + 2 + 7 = curPC + 16 by omega,
            show curPC + 7 + 13 = curPC + 20 by omega]
        omega
      simp only [relocInstr, relocQueryCode, List.map_append, List.sum_append,
        isQueryInstr, isHaltInstr, isMacroInstr, Bool.false_eq_true, ↓reduceIte]
      omega

/-- **Linear relocated instruction-bit bound for `NativePhaseReloc.relocProg .twoSum`**
(`r_R ≤ 256`, `w ≤ 192`, all PCs `< 2 ^ 23` → `B_pc ≤ 48`):
`((relocProg ... .twoSum p_R ...).map ramInstrBits).sum ≤ prefPhaseRelocWeight25 p_R`
(`92 * L + wideSumAt (2^25) + 1500 * Q + 300 * H + 140 * M`). -/
theorem relocProg_twoSum_ramInstrBits_le_linear {r_R r_A : ℕ} (w n_q : ℕ)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ)
    (hr : r_R ≤ 256) (hw192 : w ≤ 192)
    (hExit : exitPC < 2 ^ 23)
    (hAb : abortPC < 2 ^ 23)
    (hEnd : basePC + (relocProg (r_A := r_A) w n_q .twoSum p_R basePC exitPC abortPC).length + 20 <
      2 ^ 23) :
    ((relocProg (r_A := r_A) w n_q .twoSum p_R basePC exitPC abortPC).map ramInstrBits).sum ≤
      prefPhaseRelocWeight25 p_R := by
  have hFB48 : ∀ x < 2 ^ 23, natFieldBits x ≤ 48 := fun _ hx =>
    natFieldBits_le_of_lt_pow (k := 23) hx
  have hOff : ∀ t < p_R.length, natFieldBits (basePC + relocOff .twoSum p_R t) ≤ 48 := by
    intro t _
    apply hFB48
    have h1 := relocOff_twoSum_le_sum p_R t
    rw [relocProg_length] at hEnd
    omega
  have hAux : ∀ (curPC : ℕ) (rem : RAMProgram r_R),
      curPC + (rem.map (relocInstrLen .twoSum)).sum + 20 < 2 ^ 23 →
      ((relocProgAux (r_A := r_A) w n_q .twoSum p_R basePC exitPC abortPC curPC rem).map
          ramInstrBits).sum ≤
        prefPhaseRelocWeight25 rem := by
    intro curPC rem
    induction rem generalizing curPC with
    | nil => intro _; simp [relocProgAux, prefPhaseRelocWeight25]
    | cons hd tl ih =>
        intro hBnd
        simp only [List.map_cons, List.sum_cons] at hBnd
        have hHd := relocInstr_twoSum_ramInstrBits_le_linear (r_A := r_A) w n_q p_R basePC exitPC
          abortPC curPC hd hr hw192 (hFB48 exitPC hExit) (hFB48 abortPC hAb) hOff
          (fun u hu => hFB48 (curPC + u) (by
            have hle : relocInstrLen .twoSum hd ≤ 20 := by
              cases hd <;> simp [relocInstrLen, relocQueryLen, queryDispatchLen]
            omega))
        have hTl := ih (curPC + (relocInstr (r_A := r_A) w n_q .twoSum p_R basePC exitPC
          abortPC curPC hd).length) (by rw [relocInstr_length]; omega)
        simp only [relocProgAux, List.map_append, List.sum_append]
        unfold prefPhaseRelocWeight25 at hTl ⊢
        simp only [List.length_cons, wideSumAt_cons, progQueryCount, progHaltCount, progMacroCount,
          List.countP_cons] at hTl ⊢
        split_ifs at hHd ⊢ <;> omega
  exact hAux basePC p_R (by rwa [relocProg_length] at hEnd)

end Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
