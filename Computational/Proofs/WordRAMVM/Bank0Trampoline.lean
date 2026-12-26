/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Instr

/-!
# Universal Bank-0 Native Adversary Trampoline (`WordRAMVM`)

Compiles any Bank-0 `OracleWordRAM` adversary `pA : RAMProgram rA` into a query-free, halt-free
(and macro-free whenever `pA` is macro-free) trampoline
`compileAdvTrampoline vmBase vmHandlerPC advBase pA : RAMProgram (16 + rA)`:

- Registers `0..15` belong to the VM (`0, 1` scratch used by stubs/dispatch; `2..15` preserved).
- Registers `16 .. 16 + rA - 1` hold `pA`'s shifted registers (`shiftReg`).
- Non-query/non-halt instructions translate 1-to-1 with **zero step overhead**.
- `.query` sites expand to a 12-instruction stub writing control slots `vmBase + 4..8` and jumping
  to `vmHandlerPC`; `.halt` sites expand to an 8-instruction stub writing `vmBase + 4..6`.
- A balanced binary-search dispatcher `binTreeDispatch` routes `mem[vmBase + 4]` back into `advBody`
  (restoring `outLen` on resume) in `≤ 3 * (Nat.log 2 (numQueries pA + 1) + 2)` steps.
-/

namespace Computational.Proofs.WordRAMVM.Bank0Trampoline

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram RAMData RAMCfg
  RAMStep RAMMacros RAMSnapshot natToBits natFieldBits ramInstrBits ramProgramBits
  ramLiftCoins ramStep ramStepWithin ramRunWithin ramInstrPreCost
  supportAnsAt restrictAnsAt ramRunHaltsAt ramLinkFactor)
open _root_.MainSecurity.RAMBound (RAMWordWindow)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some runIn InR runIn_out
  runIn_step runIn_sub)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv goto condHolds
  ramStep_const ramStep_copy ramStep_bin ramStep_load ramStep_store ramStep_jump ramStep_branch
  ramStep_rand)

public section

/-! ## 1. Register Partition and VM Control Slots -/

/-- Number of fixed VM registers (`0..15`). -/
@[expose] def rVM : Nat := 16
/-- Total registers in the compiled host program (`16 + rA`). -/
abbrev rTot (rA : Nat) : Nat := 16 + rA
/-- VM scratch register `0` (address / site-ID scratch). -/
@[expose] def regTmp0 {rA : Nat} : Fin (16 + rA) := ⟨0, by omega⟩
/-- VM scratch register `1` (value / midpoint scratch). -/
@[expose] def regTmp1 {rA : Nat} : Fin (16 + rA) := ⟨1, by omega⟩
/-- VM register `k < 16`. -/
@[expose] def vmReg {rA : Nat} (k : Nat) (hk : k < 16) : Fin (16 + rA) := ⟨k, by omega⟩
/-- Adversary register `i : Fin rA` shifted by `+ 16` into `Fin (16 + rA)`. -/
@[expose] def shiftReg {rA : Nat} (i : Fin rA) : Fin (16 + rA) := ⟨16 + i.val, by omega⟩

/-- Control slots at `vmBase + 4..8`. -/
@[expose] def slotAdvSite (vmBase : Nat) : Nat := vmBase + 4
@[expose] def slotQPtr (vmBase : Nat) : Nat := vmBase + 5
@[expose] def slotQLen (vmBase : Nat) : Nat := vmBase + 6
@[expose] def slotOutPtr (vmBase : Nat) : Nat := vmBase + 7
@[expose] def slotOutLen (vmBase : Nat) : Nat := vmBase + 8

/-- The 5 VM control slots written by query stubs: `[vmBase + 4, vmBase + 9)`. -/
@[expose] def controlSlots (vmBase : Nat) : Finset Nat := Finset.Ico (vmBase + 4) (vmBase + 9)
/-- The 3 VM control slots written by halt stubs: `[vmBase + 4, vmBase + 7)`. -/
@[expose] def haltSlots (vmBase : Nat) : Finset Nat := Finset.Ico (vmBase + 4) (vmBase + 7)

theorem shiftReg_injective {rA : Nat} : Function.Injective (shiftReg (rA := rA)) := by
  intro a b h; exact Fin.ext (by have := congrArg Fin.val h; simp [shiftReg] at this; omega)

theorem regTmp0_ne_regTmp1 {rA : Nat} : (regTmp0 (rA := rA)) ≠ regTmp1 := by
  intro h; have := congrArg Fin.val h; simp [regTmp0, regTmp1] at this

theorem shiftReg_ne_vmReg {rA : Nat} (i : Fin rA) (k : Nat) (hk : k < 16) :
    shiftReg i ≠ vmReg k hk := by
  intro h; have := congrArg Fin.val h; simp [shiftReg, vmReg] at this; omega

theorem shiftReg_ne_regTmp0 {rA : Nat} (i : Fin rA) : shiftReg i ≠ regTmp0 :=
  shiftReg_ne_vmReg i 0 (by omega)

theorem shiftReg_ne_regTmp1 {rA : Nat} (i : Fin rA) : shiftReg i ≠ regTmp1 :=
  shiftReg_ne_vmReg i 1 (by omega)

theorem fits_vmBase_slots {w vmBase : Nat} (hw : RAMWordWindow w)
    (hvm : vmBase = 4 * 2 ^ (w - 4)) : Fits w (vmBase + 8) := by
  rcases hw with ⟨hw64, _⟩
  simp only [Fits, hvm]
  have hpow : 2 ^ w = 16 * 2 ^ (w - 4) := by
    have : w = (w - 4) + 4 := by omega
    conv_lhs => rw [this, pow_add]
    omega
  have : 1 ≤ 2 ^ (w - 4) := Nat.one_le_two_pow
  omega

theorem fits_of_le {w a b : Nat} (h : a ≤ b) (hb : Fits w b) : Fits w a :=
  Nat.lt_of_le_of_lt h hb

/-! ## 2. Query Sites, PC Map, and Trampoline Compiler -/

/-- Metadata for a single `.query` instruction in `pA`. -/
structure QuerySite (rA : Nat) where
  origPc : Nat
  outLenReg : Fin rA
  deriving DecidableEq

/-- Number of host instructions emitted in `advBody` for one adversary instruction. -/
@[expose] def instrSpan {rA : Nat} : RAMInstr rA → Nat
  | .query _ _ _ _ => 12
  | .halt _ _ => 8
  | _ => 1

/-- Offset of adversary PC `pc` inside `advBody`. -/
@[expose] def pcOff {rA : Nat} (pA : RAMProgram rA) (pc : Nat) : Nat :=
  ((pA.take pc).map instrSpan).sum

/-- Absolute host PC corresponding to adversary PC `pc`. -/
@[expose] def pcMap {rA : Nat} (pA : RAMProgram rA) (advBase pc : Nat) : Nat :=
  advBase + pcOff pA pc

/-- Predicate selecting `.query` instructions. -/
@[expose] def isQueryInstr {rA : Nat} : RAMInstr rA → Bool
  | .query _ _ _ _ => true
  | _ => false

/-- Number of `.query` instructions in `pA` strictly before index `pc`. -/
@[expose] def queriesBefore {rA : Nat} (pA : RAMProgram rA) (pc : Nat) : Nat :=
  ((pA.take pc).filter isQueryInstr).length

/-- Total number of `.query` instructions in `pA`. -/
@[expose] def numQueries {rA : Nat} (pA : RAMProgram rA) : Nat :=
  queriesBefore pA pA.length

/-- Ordered list of `.query` sites in `pA`. -/
@[expose] def querySites {rA : Nat} (pA : RAMProgram rA) : List (QuerySite rA) :=
  (List.range pA.length).filterMap fun i =>
    match (pA[i]? : Option (RAMInstr rA)) with
    | some (.query _ _ _ outLen) => some ⟨i, outLen⟩
    | _ => none

/-- 12-instruction stub emitted for a `.query` site with 1-based `siteId`. -/
@[expose] def queryStub {rA : Nat} (vmBase vmHandlerPC : Nat) (siteId : Nat)
    (ptr len out outLen : Fin rA) : RAMProgram (16 + rA) :=
  [ .const regTmp0 (slotAdvSite vmBase), .const regTmp1 siteId, .store regTmp0 regTmp1,
    .const regTmp0 (slotQPtr vmBase), .store regTmp0 (shiftReg ptr),
    .const regTmp0 (slotQLen vmBase), .store regTmp0 (shiftReg len),
    .const regTmp0 (slotOutPtr vmBase), .store regTmp0 (shiftReg out),
    .const regTmp0 (slotOutLen vmBase), .store regTmp0 (shiftReg outLen),
    .jump vmHandlerPC ]

/-- 8-instruction stub emitted for a `.halt` site (writes `slotAdvSite := 0`). -/
@[expose] def haltStub {rA : Nat} (vmBase vmHandlerPC : Nat)
    (ptr len : Fin rA) : RAMProgram (16 + rA) :=
  [ .const regTmp0 (slotAdvSite vmBase), .const regTmp1 0, .store regTmp0 regTmp1,
    .const regTmp0 (slotQPtr vmBase), .store regTmp0 (shiftReg ptr),
    .const regTmp0 (slotQLen vmBase), .store regTmp0 (shiftReg len),
    .jump vmHandlerPC ]

/-- Translate a single adversary instruction at index `pc`. -/
@[expose] def translateInstr {rA : Nat} (vmBase vmHandlerPC advBase : Nat) (pA : RAMProgram rA)
    (pc : Nat) (ins : RAMInstr rA) : RAMProgram (16 + rA) :=
  match ins with
  | .const d v => [.const (shiftReg d) v]
  | .copy d s => [.copy (shiftReg d) (shiftReg s)]
  | .bin f d i j => [.bin f (shiftReg d) (shiftReg i) (shiftReg j)]
  | .load d a => [.load (shiftReg d) (shiftReg a)]
  | .store a s => [.store (shiftReg a) (shiftReg s)]
  | .jump t => [.jump (pcMap pA advBase t)]
  | .branch (.eq i j) t => [.branch (.eq (shiftReg i) (shiftReg j)) (pcMap pA advBase t)]
  | .branch (.lt i j) t => [.branch (.lt (shiftReg i) (shiftReg j)) (pcMap pA advBase t)]
  | .rand d s => [.rand (shiftReg d) (shiftReg s)]
  | .query ptr len out outLen =>
      queryStub vmBase vmHandlerPC (queriesBefore pA pc + 1) ptr len out outLen
  | .macro id ptr len out outLen =>
      [.macro id (shiftReg ptr) (shiftReg len) (shiftReg out) (shiftReg outLen)]
  | .halt ptr len => haltStub vmBase vmHandlerPC ptr len

/-- Relocated adversary code body placed at `advBase`. -/
@[expose] def advBody {rA : Nat} (vmBase vmHandlerPC advBase : Nat) (pA : RAMProgram rA) :
    RAMProgram (16 + rA) :=
  (List.range pA.length).flatMap fun i =>
    match (pA[i]? : Option (RAMInstr rA)) with
    | some ins => translateInstr vmBase vmHandlerPC advBase pA i ins
    | none => []

/-- Leaf of the binary-search return dispatcher for site ID `s`. -/
@[expose] def dispatchLeaf {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) (s : Nat) : RAMProgram (16 + rA) :=
  match s with
  | 0 => [.jump (pcMap pA advBase 0)]
  | k + 1 =>
      match sites[k]? with
      | some site =>
          [ .const regTmp0 (slotOutLen vmBase),
            .load (shiftReg site.outLenReg) regTmp0,
            .jump (pcMap pA advBase (site.origPc + 1)) ]
      | none => [.jump (pcMap pA advBase 0)]

/-- Balanced binary-search dispatch tree over site IDs `[lo, hi)`, placed at `base`. -/
@[expose] def binTree {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) (base lo hi : Nat) : RAMProgram (16 + rA) :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    let rightCode := binTree vmBase advBase pA sites (base + 2) mid hi
    let leftCode := binTree vmBase advBase pA sites (base + 2 + rightCode.length) lo mid
    [ .const regTmp1 mid,
      .branch (.lt regTmp0 regTmp1) (base + 2 + rightCode.length) ] ++ rightCode ++ leftCode
  else
    dispatchLeaf vmBase advBase pA sites lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Return dispatcher placed at `resumeBase`: loads `mem[slotAdvSite]` and binary-searches. -/
@[expose] def binTreeDispatch {rA : Nat} (vmBase advBase resumeBase : Nat) (pA : RAMProgram rA) :
    RAMProgram (16 + rA) :=
  let sites := querySites pA
  [.const regTmp0 (slotAdvSite vmBase), .load regTmp0 regTmp0] ++
    binTree vmBase advBase pA sites (resumeBase + 2) 0 (sites.length + 1)

/-- Host PC of the adversary resume dispatcher (`advBase + advBody.length`). -/
@[expose] def advResumePC {rA : Nat} (advBase : Nat) (pA : RAMProgram rA) : Nat :=
  advBase + pcOff pA pA.length

/-- Complete compiled Bank-0 adversary trampoline: `advBody ++ binTreeDispatch`. -/
@[expose] def compileAdvTrampoline {rA : Nat} (vmBase vmHandlerPC advBase : Nat)
    (pA : RAMProgram rA) : RAMProgram (16 + rA) :=
  advBody vmBase vmHandlerPC advBase pA ++
    binTreeDispatch vmBase advBase (advResumePC advBase pA) pA

/-- Program contains no `.macro` instructions. -/
@[expose] def MacroFree {r : Nat} (p : RAMProgram r) : Prop :=
  ∀ ins ∈ p, ∀ id ptr len out outLen, ins ≠ .macro id ptr len out outLen

/-- Program contains no `.query` instructions. -/
@[expose] def NoQuery {r : Nat} (p : RAMProgram r) : Prop :=
  ∀ ins ∈ p, ∀ ptr len out outLen, ins ≠ .query ptr len out outLen

/-- Program contains no `.halt` instructions. -/
@[expose] def NoHalt {r : Nat} (p : RAMProgram r) : Prop :=
  ∀ ins ∈ p, ∀ ptr len, ins ≠ .halt ptr len

/-! ## 3. Structural, Length, BlockAt, and Hygiene Lemmas -/

theorem instrSpan_pos {rA : Nat} (ins : RAMInstr rA) : 1 ≤ instrSpan ins := by
  cases ins <;> simp [instrSpan]

theorem instrSpan_le {rA : Nat} (ins : RAMInstr rA) : instrSpan ins ≤ 12 := by
  cases ins <;> simp [instrSpan]

theorem translateInstr_length {rA : Nat} (vmBase vmHandlerPC advBase : Nat) (pA : RAMProgram rA)
    (pc : Nat) (ins : RAMInstr rA) :
    (translateInstr vmBase vmHandlerPC advBase pA pc ins).length = instrSpan ins := by
  cases ins with | branch cnd _ => cases cnd <;> rfl | _ => rfl

@[simp] theorem pcOff_zero {rA : Nat} (pA : RAMProgram rA) : pcOff pA 0 = 0 := rfl

theorem pcOff_succ {rA : Nat} (pA : RAMProgram rA) {i : Nat} (hi : i < pA.length) :
    pcOff pA (i + 1) = pcOff pA i + instrSpan pA[i] := by
  unfold pcOff
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp

theorem pcOff_eq_total_of_ge {rA : Nat} (pA : RAMProgram rA) {pc : Nat} (h : pA.length ≤ pc) :
    pcOff pA pc = pcOff pA pA.length := by
  unfold pcOff; rw [List.take_of_length_le h, List.take_length]

theorem pcOff_mono {rA : Nat} (pA : RAMProgram rA) {i j : Nat} (h : i ≤ j) :
    pcOff pA i ≤ pcOff pA j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      change pcOff pA i ≤ pcOff pA (m + 1)
      by_cases hm : m < pA.length
      · rw [pcOff_succ pA hm]; omega
      · have h1 := pcOff_eq_total_of_ge pA (show pA.length ≤ m + 1 by omega)
        have h2 := pcOff_eq_total_of_ge pA (show pA.length ≤ m by omega)
        rw [h1]; rw [h2] at ih; exact ih

theorem pcOff_le_total {rA : Nat} (pA : RAMProgram rA) (pc : Nat) :
    pcOff pA pc ≤ pcOff pA pA.length := by
  by_cases h : pc ≤ pA.length
  · exact pcOff_mono pA h
  · rw [pcOff_eq_total_of_ge pA (by omega)]

theorem pcOff_add_span_le {rA : Nat} (pA : RAMProgram rA) {pc : Nat} (hpc : pc < pA.length) :
    pcOff pA pc + instrSpan pA[pc] ≤ pcOff pA pA.length := by
  rw [← pcOff_succ pA hpc]; exact pcOff_mono pA (by omega)

theorem pcOff_lt_total {rA : Nat} (pA : RAMProgram rA) {pc : Nat} (hpc : pc < pA.length) :
    pcOff pA pc < pcOff pA pA.length := by
  have := pcOff_add_span_le pA hpc; have := instrSpan_pos pA[pc]; omega

theorem pcOff_total_le {rA : Nat} (pA : RAMProgram rA) : pcOff pA pA.length ≤ 12 * pA.length := by
  have haux : ∀ n, n ≤ pA.length → pcOff pA n ≤ 12 * n := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pcOff_succ pA (by omega)]; have := ih (by omega); have := instrSpan_le pA[k]; omega
  exact haux pA.length (Nat.le_refl _)

theorem pcMap_zero {rA : Nat} (pA : RAMProgram rA) (advBase : Nat) :
    pcMap pA advBase 0 = advBase := by simp [pcMap]

theorem pcMap_lt_resume {rA : Nat} (pA : RAMProgram rA) (advBase : Nat) {pc : Nat}
    (hpc : pc < pA.length) : pcMap pA advBase pc < advResumePC advBase pA := by
  have := pcOff_lt_total pA hpc; simp only [pcMap, advResumePC]; omega

private def advBodyPrefix {rA : Nat} (vmBase vmHandlerPC advBase : Nat) (pA : RAMProgram rA)
    (n : Nat) : RAMProgram (16 + rA) :=
  (List.range n).flatMap fun i =>
    match (pA[i]? : Option (RAMInstr rA)) with
    | some ins => translateInstr vmBase vmHandlerPC advBase pA i ins
    | none => []

private theorem advBodyPrefix_length {rA : Nat} (vmBase vmHandlerPC advBase : Nat)
    (pA : RAMProgram rA) : ∀ n, n ≤ pA.length →
      (advBodyPrefix vmBase vmHandlerPC advBase pA n).length = pcOff pA n := by
  intro n hn
  induction n with
  | zero => simp [advBodyPrefix]
  | succ k ih =>
      have hk : k < pA.length := by omega
      simp only [advBodyPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, List.getElem?_eq_getElem hk]
      rw [← advBodyPrefix, ih (by omega), translateInstr_length, pcOff_succ pA hk]

theorem advBody_length {rA : Nat} (vmBase vmHandlerPC advBase : Nat) (pA : RAMProgram rA) :
    (advBody vmBase vmHandlerPC advBase pA).length = pcOff pA pA.length :=
  advBodyPrefix_length vmBase vmHandlerPC advBase pA pA.length (Nat.le_refl _)

theorem blockAt_advBody {rA : Nat} {vmBase vmHandlerPC advBase : Nat} {pA : RAMProgram rA}
    {pH : RAMProgram (16 + rA)} (hB : BlockAt pH advBase (advBody vmBase vmHandlerPC advBase pA))
    {pc : Nat} {ins : RAMInstr rA} (hpc : pA[pc]? = some ins) :
    BlockAt pH (pcMap pA advBase pc) (translateInstr vmBase vmHandlerPC advBase pA pc ins) := by
  have hlt : pc < pA.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hpc; cases hpc
  have hsplit : List.range pA.length =
      List.range pc ++ [pc] ++ List.range' (pc + 1) (pA.length - (pc + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_range]
      by_cases h1 : j < pc
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · by_cases h2 : j = pc
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp; omega
  have hbody : advBody vmBase vmHandlerPC advBase pA =
      advBodyPrefix vmBase vmHandlerPC advBase pA pc ++
      (translateInstr vmBase vmHandlerPC advBase pA pc ins ++
       ((List.range' (pc + 1) (pA.length - (pc + 1))).flatMap fun i =>
          match (pA[i]? : Option (RAMInstr rA)) with
          | some ins' => translateInstr vmBase vmHandlerPC advBase pA i ins'
          | none => [])) := by
    unfold advBody advBodyPrefix; rw [hsplit]
    simp [hpc, List.flatMap_append, List.append_assoc]
  rw [hbody] at hB
  have hR := hB.right
  rw [advBodyPrefix_length vmBase vmHandlerPC advBase pA pc (by omega)] at hR
  exact hR.left

theorem queriesBefore_succ {rA : Nat} (pA : RAMProgram rA) {i : Nat} (hi : i < pA.length) :
    queriesBefore pA (i + 1) =
      queriesBefore pA i + if isQueryInstr pA[i] then 1 else 0 := by
  unfold queriesBefore
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases h : isQueryInstr pA[i] <;> simp [h]

theorem queriesBefore_mono {rA : Nat} (pA : RAMProgram rA) {i j : Nat} (h : i ≤ j) :
    queriesBefore pA i ≤ queriesBefore pA j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      change queriesBefore pA i ≤ queriesBefore pA (m + 1)
      by_cases hm : m < pA.length
      · rw [queriesBefore_succ pA hm]; omega
      · have h1 : queriesBefore pA (m + 1) = queriesBefore pA pA.length := by
          unfold queriesBefore; rw [List.take_of_length_le (by omega), List.take_length]
        have h2 : queriesBefore pA m = queriesBefore pA pA.length := by
          unfold queriesBefore; rw [List.take_of_length_le (by omega), List.take_length]
        rw [h1]; rw [h2] at ih; exact ih

theorem queriesBefore_lt_numQueries {rA : Nat} (pA : RAMProgram rA) {pc : Nat}
    {ptr len out outLen : Fin rA} (hpc : pA[pc]? = some (.query ptr len out outLen)) :
    queriesBefore pA pc < numQueries pA := by
  have hlt : pc < pA.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hpc; cases hpc
  have h1 : queriesBefore pA (pc + 1) ≤ numQueries pA := queriesBefore_mono pA (by omega)
  rw [queriesBefore_succ pA hlt] at h1
  have hq : pA[pc] = .query ptr len out outLen := by
    rw [List.getElem?_eq_getElem hlt] at hpc; exact Option.some.inj hpc
  rw [hq] at h1; simp [isQueryInstr] at h1; omega

theorem numQueries_le_length {rA : Nat} (pA : RAMProgram rA) : numQueries pA ≤ pA.length := by
  simp only [numQueries, queriesBefore, List.take_length]; exact List.length_filter_le _ _

private def querySitesTake {rA : Nat} (pA : RAMProgram rA) (n : Nat) : List (QuerySite rA) :=
  (List.range n).filterMap fun i =>
    match (pA[i]? : Option (RAMInstr rA)) with
    | some (.query _ _ _ outLen) => some ⟨i, outLen⟩
    | _ => none

private theorem querySitesTake_length {rA : Nat} (pA : RAMProgram rA) :
    ∀ n, n ≤ pA.length → (querySitesTake pA n).length = queriesBefore pA n := by
  intro n hn
  induction n with
  | zero => simp [querySitesTake, queriesBefore]
  | succ k ih =>
      have hk : k < pA.length := by omega
      simp only [querySitesTake, List.range_succ, List.filterMap_append, List.length_append,
        List.filterMap_cons, List.filterMap_nil, List.getElem?_eq_getElem hk]
      rw [← querySitesTake, ih (by omega), queriesBefore_succ pA hk]
      cases pA[k] <;> simp [isQueryInstr]

theorem querySites_length {rA : Nat} (pA : RAMProgram rA) :
    (querySites pA).length = numQueries pA :=
  querySitesTake_length pA pA.length (Nat.le_refl _)

private theorem querySitesTake_getElem? {rA : Nat} (pA : RAMProgram rA) :
    ∀ n, n ≤ pA.length → ∀ pc ptr len out outLen, pc < n →
      pA[pc]? = some (.query ptr len out outLen) →
      (querySitesTake pA n)[queriesBefore pA pc]? = some ⟨pc, outLen⟩ := by
  intro n hn
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
      intro pc ptr len out outLen hpc hget
      have hstep : querySitesTake pA (k + 1) = querySitesTake pA k ++
          (match (pA[k]? : Option (RAMInstr rA)) with
           | some (.query _ _ _ o) => [⟨k, o⟩]
           | _ => []) := by
        simp only [querySitesTake, List.range_succ, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil]
        cases (pA[k]? : Option (RAMInstr rA)) with | none => rfl | some ins => cases ins <;> rfl
      rw [hstep]
      by_cases hlt : pc < k
      · have hqb : queriesBefore pA pc < (querySitesTake pA k).length := by
          rw [querySitesTake_length pA k (by omega)]
          have h1 : queriesBefore pA (pc + 1) ≤ queriesBefore pA k := queriesBefore_mono pA (by omega)
          rw [queriesBefore_succ pA (by omega)] at h1
          have hq : pA[pc] = .query ptr len out outLen := by
            rw [List.getElem?_eq_getElem (by omega)] at hget; exact Option.some.inj hget
          rw [hq] at h1; simp [isQueryInstr] at h1; omega
        rw [List.getElem?_append_left hqb]; exact ih (by omega) pc ptr len out outLen hlt hget
      · have heq : pc = k := by omega
        subst heq
        have hlen := querySitesTake_length pA pc (by omega)
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, hget]; rfl

theorem querySites_getElem?_of_query {rA : Nat} (pA : RAMProgram rA) {pc : Nat}
    {ptr len out outLen : Fin rA} (hpc : pA[pc]? = some (.query ptr len out outLen)) :
    (querySites pA)[queriesBefore pA pc]? = some ⟨pc, outLen⟩ := by
  have hlt : pc < pA.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hpc; cases hpc
  exact querySitesTake_getElem? pA pA.length (Nat.le_refl _) pc ptr len out outLen hlt hpc

theorem binTree_length {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) :
    ∀ (d base lo hi : Nat), hi - lo ≤ d → lo < hi → hi ≤ sites.length + 1 →
      (binTree vmBase advBase pA sites base lo hi).length =
        if lo = 0 then 5 * (hi - 1) + 1 else 5 * (hi - lo) - 2 := by
  intro d
  induction d with
  | zero => intro _ _ _ hd hlt; omega
  | succ d ih =>
      intro base lo hi hd hlt hhi
      unfold binTree
      by_cases hbr : lo + 1 < hi
      · simp only [hbr, ↓reduceDIte, List.length_append, List.length_cons, List.length_nil]
        set mid := (lo + hi) / 2
        have hL := ih (base + 2 + (binTree vmBase advBase pA sites (base + 2) mid hi).length)
          lo mid (by omega) (by omega) (by omega)
        have hR := ih (base + 2) mid hi (by omega) (by omega) hhi
        rw [hL, hR]
        have hmid_ne : mid ≠ 0 := by omega
        simp only [hmid_ne, ↓reduceIte]
        by_cases hlo : lo = 0 <;> simp only [hlo, ↓reduceIte] <;> omega
      · simp only [hbr, ↓reduceDIte]
        have hhi_eq : hi = lo + 1 := by omega
        by_cases hlo : lo = 0
        · subst hlo; simp [dispatchLeaf, hhi_eq]
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hlo
          have hk : k < sites.length := by omega
          simp [dispatchLeaf, List.getElem?_eq_getElem hk, hhi_eq]

theorem binTreeDispatch_length {rA : Nat} (vmBase advBase resumeBase : Nat) (pA : RAMProgram rA) :
    (binTreeDispatch vmBase advBase resumeBase pA).length = 5 * numQueries pA + 3 := by
  unfold binTreeDispatch
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [binTree_length vmBase advBase pA (querySites pA) ((querySites pA).length + 1)
    (resumeBase + 2) 0 ((querySites pA).length + 1) (by omega) (by omega) (by omega)]
  simp [querySites_length]; omega

theorem compileAdvTrampoline_length {rA : Nat} (vmBase vmHandlerPC advBase : Nat)
    (pA : RAMProgram rA) :
    (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length =
      pcOff pA pA.length + 5 * numQueries pA + 3 := by
  unfold compileAdvTrampoline
  rw [List.length_append, advBody_length, binTreeDispatch_length]; omega

theorem compileAdvTrampoline_length_le {rA : Nat} (vmBase vmHandlerPC advBase : Nat)
    (pA : RAMProgram rA) :
    (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length ≤ 17 * pA.length + 3 := by
  rw [compileAdvTrampoline_length]
  have := pcOff_total_le pA; have := numQueries_le_length pA; omega

private def IsDispatchOp {r : Nat} : RAMInstr r → Prop
  | .const _ _ | .load _ _ | .jump _ | .branch _ _ => True
  | _ => False

private theorem dispatchLeaf_isDispatchOp {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) (s : Nat) {ins : RAMInstr (16 + rA)}
    (hins : ins ∈ dispatchLeaf vmBase advBase pA sites s) : IsDispatchOp ins := by
  cases s with
  | zero => simp [dispatchLeaf] at hins; subst hins; trivial
  | succ k =>
      simp only [dispatchLeaf] at hins
      cases hs : sites[k]? with
      | none => rw [hs] at hins; simp at hins; subst hins; trivial
      | some site =>
          rw [hs] at hins; simp at hins
          rcases hins with rfl | rfl | rfl <;> trivial

private theorem binTree_isDispatchOp {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) :
    ∀ (d base lo hi : Nat), hi - lo ≤ d →
      ∀ ins ∈ binTree vmBase advBase pA sites base lo hi, IsDispatchOp ins := by
  intro d
  induction d with
  | zero =>
      intro base lo hi hd ins hins
      unfold binTree at hins
      have hnb : ¬ (lo + 1 < hi) := by omega
      simp only [hnb, ↓reduceDIte] at hins
      exact dispatchLeaf_isDispatchOp vmBase advBase pA sites lo hins
  | succ d ih =>
      intro base lo hi hd ins hins
      unfold binTree at hins
      by_cases hbr : lo + 1 < hi
      · simp only [hbr, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hins
        rcases hins with ((rfl | rfl) | hR) | hL
        · trivial
        · trivial
        · exact ih (base + 2) ((lo + hi) / 2) hi (by omega) ins hR
        · exact ih _ lo ((lo + hi) / 2) (by omega) ins hL
      · simp only [hbr, ↓reduceDIte] at hins
        exact dispatchLeaf_isDispatchOp vmBase advBase pA sites lo hins

private theorem binTreeDispatch_isDispatchOp {rA : Nat} (vmBase advBase resumeBase : Nat)
    (pA : RAMProgram rA) {ins : RAMInstr (16 + rA)}
    (hins : ins ∈ binTreeDispatch vmBase advBase resumeBase pA) : IsDispatchOp ins := by
  simp only [binTreeDispatch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with (rfl | rfl) | hT
  · trivial
  · trivial
  · exact binTree_isDispatchOp vmBase advBase pA (querySites pA) _ _ _ _ (Nat.le_refl _) ins hT

theorem macroFree_binTreeDispatch {rA : Nat} (vmBase advBase resumeBase : Nat)
    (pA : RAMProgram rA) : MacroFree (binTreeDispatch vmBase advBase resumeBase pA) := by
  intro ins hins id ptr len out outLen heq
  have := binTreeDispatch_isDispatchOp vmBase advBase resumeBase pA hins
  rw [heq] at this; exact this

private theorem mem_advBody_cases {rA : Nat} {vmBase vmHandlerPC advBase : Nat}
    {pA : RAMProgram rA} {ins : RAMInstr (16 + rA)}
    (hins : ins ∈ advBody vmBase vmHandlerPC advBase pA) :
    (∀ ptr len out outLen, ins ≠ .query ptr len out outLen) ∧
    (∀ ptr len, ins ≠ .halt ptr len) ∧
    (MacroFree pA → ∀ id ptr len out outLen, ins ≠ .macro id ptr len out outLen) := by
  simp only [advBody, List.mem_flatMap] at hins
  rcases hins with ⟨i, _, hi⟩
  cases hget : (pA[i]? : Option (RAMInstr rA)) with
  | none => simp [hget] at hi
  | some ins0 =>
      rw [hget] at hi
      have hmem : ins0 ∈ pA := List.mem_of_getElem? hget
      cases ins0 with
      | branch cnd _ =>
          cases cnd <;> simp [translateInstr] at hi <;> subst hi <;>
            exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h),
              (fun _ _ _ _ _ _ h => by cases h)⟩
      | query _ _ _ _ =>
          simp [translateInstr, queryStub] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h),
              (fun _ _ _ _ _ _ h => by cases h)⟩
      | halt _ _ =>
          simp [translateInstr, haltStub] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h),
              (fun _ _ _ _ _ _ h => by cases h)⟩
      | «macro» id ptr len out outLen =>
          simp [translateInstr] at hi; subst hi
          exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h),
            (fun hMF => absurd rfl (hMF _ hmem id ptr len out outLen))⟩
      | _ =>
          simp [translateInstr] at hi; subst hi
          exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h),
            (fun _ _ _ _ _ _ h => by cases h)⟩

theorem noQuery_compileAdvTrampoline {rA : Nat} (vmBase vmHandlerPC advBase : Nat)
    (pA : RAMProgram rA) : NoQuery (compileAdvTrampoline vmBase vmHandlerPC advBase pA) := by
  intro ins hins
  simp only [compileAdvTrampoline, List.mem_append] at hins
  rcases hins with hB | hD
  · exact (mem_advBody_cases hB).1
  · intro _ _ _ _ heq
    have := binTreeDispatch_isDispatchOp vmBase advBase _ pA hD
    rw [heq] at this; exact this

theorem noHalt_compileAdvTrampoline {rA : Nat} (vmBase vmHandlerPC advBase : Nat)
    (pA : RAMProgram rA) : NoHalt (compileAdvTrampoline vmBase vmHandlerPC advBase pA) := by
  intro ins hins
  simp only [compileAdvTrampoline, List.mem_append] at hins
  rcases hins with hB | hD
  · exact (mem_advBody_cases hB).2.1
  · intro _ _ heq
    have := binTreeDispatch_isDispatchOp vmBase advBase _ pA hD
    rw [heq] at this; exact this

theorem macroFree_compileAdvTrampoline {rA : Nat} (vmBase vmHandlerPC advBase : Nat)
    {pA : RAMProgram rA} (hMF : MacroFree pA) :
    MacroFree (compileAdvTrampoline vmBase vmHandlerPC advBase pA) := by
  intro ins hins
  simp only [compileAdvTrampoline, List.mem_append] at hins
  rcases hins with hB | hD
  · exact (mem_advBody_cases hB).2.2 hMF
  · exact macroFree_binTreeDispatch vmBase advBase _ pA ins hD

/-! ## 4. Description-Bit Bounds -/

private theorem natToBits_length_le_of_lt_pow :
    ∀ (k n : Nat), n < 2 ^ k → (natToBits n).length ≤ k := by
  intro k
  induction k with
  | zero =>
      intro n hn
      have : n = 0 := by omega
      subst this; simp [natToBits]
  | succ k ih =>
      intro n hn
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          simp only [natToBits, List.length_cons]
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
          have := ih ((m + 1) / 2) (by omega)
          omega

private theorem natToBits_length_mono :
    ∀ (a b : Nat), a ≤ b → (natToBits a).length ≤ (natToBits b).length := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b hab
      cases a with
      | zero => simp [natToBits]
      | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
              simp only [natToBits, List.length_cons]
              have := ih ((a' + 1) / 2) (by omega) ((b' + 1) / 2) (by omega)
              omega

private theorem natToBits_length_mul_pow :
    ∀ (k n : Nat), (natToBits (2 ^ k * n)).length ≤ (natToBits n).length + k := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
      intro n
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          have hpow1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
          have hpos : 2 ^ (k + 1) * (m + 1) = (2 ^ (k + 1) * (m + 1) - 1) + 1 := by
            have : 1 ≤ 2 ^ (k + 1) * (m + 1) := Nat.mul_pos hpow1 (Nat.succ_pos m)
            omega
          conv_lhs => rw [hpos, natToBits]
          simp only [List.length_cons]
          have hdiv : (2 ^ (k + 1) * (m + 1) - 1 + 1) / 2 = 2 ^ k * (m + 1) := by
            rw [← hpos, pow_succ]
            have hmul : 2 ^ k * 2 * (m + 1) = 2 * (2 ^ k * (m + 1)) := by
              rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
            rw [hmul, Nat.mul_div_right _ (by omega)]
          rw [hdiv]
          have := ih (m + 1); omega

private theorem natFieldBits_le_of_fits {w n : Nat} (h : Fits w n) :
    natFieldBits n ≤ 2 * w + 2 := by
  simp only [natFieldBits]; have := natToBits_length_le_of_lt_pow w n h; omega

private theorem natFieldBits_16_add (n : Nat) : natFieldBits (16 + n) ≤ natFieldBits n + 10 := by
  simp only [natFieldBits]
  by_cases h : n < 16
  · have := natToBits_length_le_of_lt_pow 5 (16 + n) (by omega); omega
  · have := natToBits_length_mono (16 + n) (2 ^ 1 * n) (by simp; omega)
    have := natToBits_length_mul_pow 1 n; omega

private theorem natFieldBits_17_add_3 (n : Nat) :
    natFieldBits (17 * n + 3) ≤ natFieldBits n + 12 := by
  simp only [natFieldBits]
  by_cases h : n = 0
  · subst h
    have := natToBits_length_le_of_lt_pow 2 3 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add]; omega
  · have := natToBits_length_mono (17 * n + 3) (2 ^ 5 * n) (by norm_num; omega)
    have := natToBits_length_mul_pow 5 n; omega

private theorem natFieldBits_ge_two (n : Nat) : 2 ≤ natFieldBits n := by simp [natFieldBits]

private theorem ramInstrBits_ge_six {r : Nat} (ins : RAMInstr r) : 6 ≤ ramInstrBits ins := by
  cases ins with
  | branch cnd _ =>
      cases cnd with
      | eq i j => simp only [ramInstrBits]; have := natFieldBits_ge_two i.val; omega
      | lt i j => simp only [ramInstrBits]; have := natFieldBits_ge_two i.val; omega
  | const d _ => simp only [ramInstrBits]; have := natFieldBits_ge_two d.val; omega
  | copy d _ => simp only [ramInstrBits]; have := natFieldBits_ge_two d.val; omega
  | bin _ _ _ _ => simp only [ramInstrBits]; omega
  | load d _ => simp only [ramInstrBits]; have := natFieldBits_ge_two d.val; omega
  | store a _ => simp only [ramInstrBits]; have := natFieldBits_ge_two a.val; omega
  | jump t => simp only [ramInstrBits]; have := natFieldBits_ge_two t; omega
  | rand d _ => simp only [ramInstrBits]; have := natFieldBits_ge_two d.val; omega
  | query p _ _ _ => simp only [ramInstrBits]; have := natFieldBits_ge_two p.val; omega
  | «macro» m _ _ _ _ => simp only [ramInstrBits]; have := natFieldBits_ge_two m; omega
  | halt p _ => simp only [ramInstrBits]; have := natFieldBits_ge_two p.val; omega

private theorem translateInstr_bits_le {rA : Nat} {vmBase vmHandlerPC advBase : Nat}
    {pA : RAMProgram rA} {pc : Nat} {ins : RAMInstr rA}
    (hVm : Fits 192 (vmBase + 8)) (hH : Fits 192 vmHandlerPC)
    (hEnd : advBase + (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length < 2 ^ 198)
    (hpc : pc < pA.length) :
    ((translateInstr vmBase vmHandlerPC advBase pA pc ins).map ramInstrBits).sum ≤
      (match ins with
       | .query _ _ _ _ => 2838 + ramInstrBits ins
       | .halt _ _ => 1620 + ramInstrBits ins
       | _ => 68 * ramInstrBits ins) := by
  have hfb : ∀ x, x ≤ vmBase + 8 → natFieldBits x ≤ 386 := fun x hx =>
    natFieldBits_le_of_fits (fits_of_le hx hVm)
  have hfbH : natFieldBits vmHandlerPC ≤ 386 := natFieldBits_le_of_fits hH
  have hfbEnd : ∀ x, x ≤ advBase + (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length →
      natFieldBits x ≤ 398 := fun x hx =>
    natFieldBits_le_of_fits (show Fits 198 x by unfold Fits; omega)
  have hpcMap : ∀ t, natFieldBits (pcMap pA advBase t) ≤ 398 := fun t => by
    apply hfbEnd; have := pcOff_le_total pA t
    rw [compileAdvTrampoline_length]; simp only [pcMap]; omega
  have hsite : natFieldBits (queriesBefore pA pc + 1) ≤ 398 := by
    apply hfbEnd; have : queriesBefore pA pc ≤ numQueries pA := queriesBefore_mono pA (by omega)
    rw [compileAdvTrampoline_length]; omega
  have h0 : natFieldBits 0 = 2 := by simp [natFieldBits, natToBits]
  have h1 : natFieldBits 1 = 4 := by simp [natFieldBits, natToBits]
  have hadd := natFieldBits_16_add
  have hge := natFieldBits_ge_two
  cases ins with
  | const d v =>
      simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ramInstrBits, shiftReg]
      have := hadd d.val; have := hge d.val; have := hge v; omega
  | copy d s =>
      simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ramInstrBits, shiftReg]
      have := hadd d.val; have := hadd s.val; have := hge d.val; have := hge s.val; omega
  | bin f d i j =>
      simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ramInstrBits, shiftReg]
      have := hadd d.val; have := hadd i.val; have := hadd j.val
      have := hge d.val; have := hge i.val; have := hge j.val; omega
  | load d a =>
      simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ramInstrBits, shiftReg]
      have := hadd d.val; have := hadd a.val; have := hge d.val; have := hge a.val; omega
  | store a s =>
      simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ramInstrBits, shiftReg]
      have := hadd a.val; have := hadd s.val; have := hge a.val; have := hge s.val; omega
  | jump t =>
      simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ramInstrBits]
      have := hpcMap t; have := hge t; omega
  | branch cnd t =>
      cases cnd with
      | eq i j =>
          simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, ramInstrBits, shiftReg]
          have := hpcMap t; have := hge t; have := hadd i.val; have := hadd j.val
          have := hge i.val; have := hge j.val; omega
      | lt i j =>
          simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, ramInstrBits, shiftReg]
          have := hpcMap t; have := hge t; have := hadd i.val; have := hadd j.val
          have := hge i.val; have := hge j.val; omega
  | rand d s =>
      simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ramInstrBits, shiftReg]
      have := hadd d.val; have := hadd s.val; have := hge d.val; have := hge s.val; omega
  | «macro» id ptr len out outLen =>
      simp only [translateInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ramInstrBits, shiftReg]
      have := hadd ptr.val; have := hadd len.val; have := hadd out.val; have := hadd outLen.val
      have := hge id; have := hge ptr.val; have := hge len.val
      have := hge out.val; have := hge outLen.val; omega
  | query ptr len out outLen =>
      simp only [translateInstr, queryStub, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, ramInstrBits, regTmp0, regTmp1, shiftReg,
        slotAdvSite, slotQPtr, slotQLen, slotOutPtr, slotOutLen, h0, h1]
      have := hfb (vmBase + 4) (by omega); have := hfb (vmBase + 5) (by omega)
      have := hfb (vmBase + 6) (by omega); have := hfb (vmBase + 7) (by omega)
      have := hfb (vmBase + 8) (by omega)
      have := hadd ptr.val; have := hadd len.val; have := hadd out.val; have := hadd outLen.val
      omega
  | halt ptr len =>
      simp only [translateInstr, haltStub, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, ramInstrBits, regTmp0, regTmp1, shiftReg,
        slotAdvSite, slotQPtr, slotQLen, h0, h1]
      have := hfb (vmBase + 4) (by omega); have := hfb (vmBase + 5) (by omega)
      have := hfb (vmBase + 6) (by omega)
      have := hadd ptr.val; have := hadd len.val; omega

private def siteOutLenBits {rA : Nat} (sites : List (QuerySite rA)) (lo hi : Nat) : Nat :=
  ((List.range' lo (hi - lo)).map fun s =>
    match s with
    | 0 => 0
    | k + 1 => match sites[k]? with | some site => natFieldBits site.outLenReg.val | none => 0).sum

private theorem siteOutLenBits_split {rA : Nat} (sites : List (QuerySite rA))
    {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    siteOutLenBits sites lo hi = siteOutLenBits sites lo mid + siteOutLenBits sites mid hi := by
  unfold siteOutLenBits
  have hr : List.range' lo (hi - lo) = List.range' lo (mid - lo) ++ List.range' mid (hi - mid) := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      by_cases hlt : j < mid - lo
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hr, List.map_append, List.sum_append]

private theorem binTree_bits_le {rA : Nat} {vmBase advBase : Nat} {pA : RAMProgram rA}
    {sites : List (QuerySite rA)} (hVm : Fits 192 (vmBase + 8))
    (hPC : ∀ t, natFieldBits (pcMap pA advBase t) ≤ 398)
    (hSites : sites.length < 2 ^ 198) :
    ∀ (d base lo hi : Nat), hi - lo ≤ d → lo < hi → hi ≤ sites.length + 1 →
      base + (binTree vmBase advBase pA sites base lo hi).length < 2 ^ 198 →
      ((binTree vmBase advBase pA sites base lo hi).map ramInstrBits).sum ≤
        (if lo = 0 then 402 + 1625 * (hi - 1) else 1625 * (hi - lo) - 815) +
        siteOutLenBits sites lo hi := by
  intro d
  have h0 : natFieldBits 0 = 2 := by simp [natFieldBits, natToBits]
  have h1 : natFieldBits 1 = 4 := by simp [natFieldBits, natToBits]
  have hVm8 : natFieldBits (vmBase + 8) ≤ 386 := natFieldBits_le_of_fits hVm
  induction d with
  | zero => intro _ _ _ hd hlt; omega
  | succ d ih =>
      intro base lo hi hd hlt hhi hbase
      by_cases hbr : lo + 1 < hi
      · set mid := (lo + hi) / 2
        set rightCode := binTree vmBase advBase pA sites (base + 2) mid hi
        set leftCode := binTree vmBase advBase pA sites (base + 2 + rightCode.length) lo mid
        have hbt : binTree vmBase advBase pA sites base lo hi =
            [.const regTmp1 mid,
             .branch (.lt regTmp0 regTmp1) (base + 2 + rightCode.length)] ++
            rightCode ++ leftCode := by
          unfold binTree; simp [hbr, mid, rightCode, leftCode]
        have hlen_bt : (binTree vmBase advBase pA sites base lo hi).length =
            2 + rightCode.length + leftCode.length := by
          rw [hbt]; simp only [List.length_append, List.length_cons, List.length_nil]
        rw [hlen_bt] at hbase
        have hmid_fb : natFieldBits mid ≤ 398 :=
          natFieldBits_le_of_fits (show Fits 198 mid by simp only [Fits]; omega)
        have hleftPC_fb : natFieldBits (base + 2 + rightCode.length) ≤ 398 :=
          natFieldBits_le_of_fits (show Fits 198 (base + 2 + rightCode.length) by simp only [Fits]; omega)
        have hR : (rightCode.map ramInstrBits).sum ≤
            (if mid = 0 then 402 + 1625 * (hi - 1) else 1625 * (hi - mid) - 815) +
            siteOutLenBits sites mid hi :=
          ih (base + 2) mid hi (by omega) (by omega) hhi (by show base + 2 + rightCode.length < 2 ^ 198; omega)
        have hL : (leftCode.map ramInstrBits).sum ≤
            (if lo = 0 then 402 + 1625 * (mid - 1) else 1625 * (mid - lo) - 815) +
            siteOutLenBits sites lo mid :=
          ih (base + 2 + rightCode.length) lo mid (by omega) (by omega) (by omega)
            (by show base + 2 + rightCode.length + leftCode.length < 2 ^ 198; omega)
        rw [hbt]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, ramInstrBits, regTmp0, regTmp1, h0, h1]
        rw [siteOutLenBits_split sites (show lo ≤ mid by omega) (show mid ≤ hi by omega)]
        have hmid_ne : mid ≠ 0 := by omega
        simp only [hmid_ne, ↓reduceIte] at hR
        by_cases hlo : lo = 0 <;> simp only [hlo, ↓reduceIte] at hL ⊢ <;> omega
      · unfold binTree; simp only [hbr, ↓reduceDIte]
        have hhi_eq : hi = lo + 1 := by omega
        by_cases hlo : lo = 0
        · subst hlo
          simp only [↓reduceIte, dispatchLeaf, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero, ramInstrBits, siteOutLenBits, hhi_eq,
            Nat.sub_zero, List.range'_succ, List.range'_zero]
          have := hPC 0; omega
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hlo
          have hk : k < sites.length := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, dispatchLeaf, List.getElem?_eq_getElem hk,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            ramInstrBits, regTmp0, shiftReg, slotOutLen, h0, siteOutLenBits, hhi_eq,
            Nat.add_sub_cancel_left, List.range'_succ, List.range'_zero]
          have := natFieldBits_16_add sites[k].outLenReg.val
          have := hPC (sites[k].origPc + 1)
          omega

private theorem range'_succ_start (s n : Nat) :
    List.range' (s + 1) n = (List.range' s n).map (· + 1) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => simp [List.range'_succ, ih (s + 1)]

private theorem advBody_and_sites_bits_le {rA : Nat} {vmBase vmHandlerPC advBase : Nat}
    {pA : RAMProgram rA}
    (hVm : Fits 192 (vmBase + 8)) (hH : Fits 192 vmHandlerPC)
    (hEnd : advBase + (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length < 2 ^ 198) :
    ((advBody vmBase vmHandlerPC advBase pA).map ramInstrBits).sum +
      1625 * numQueries pA + siteOutLenBits (querySites pA) 0 (numQueries pA + 1) ≤
      400 * (pA.map ramInstrBits).sum := by
  have haux : ∀ n, n ≤ pA.length →
      ((advBodyPrefix vmBase vmHandlerPC advBase pA n).map ramInstrBits).sum +
        1625 * queriesBefore pA n +
        ((querySitesTake pA n).map fun s => natFieldBits s.outLenReg.val).sum ≤
        400 * ((pA.take n).map ramInstrBits).sum := by
    intro n hn
    induction n with
    | zero => simp [advBodyPrefix, queriesBefore, querySitesTake]
    | succ k ih =>
        have hk : k < pA.length := by omega
        have hih := ih (by omega)
        have hpref : advBodyPrefix vmBase vmHandlerPC advBase pA (k + 1) =
            advBodyPrefix vmBase vmHandlerPC advBase pA k ++
            translateInstr vmBase vmHandlerPC advBase pA k pA[k] := by
          simp [advBodyPrefix, List.range_succ, List.flatMap_append, List.getElem?_eq_getElem hk]
        have hst : querySitesTake pA (k + 1) = querySitesTake pA k ++
            (match pA[k] with | .query _ _ _ o => [⟨k, o⟩] | _ => []) := by
          simp only [querySitesTake, List.range_succ, List.filterMap_append, List.filterMap_cons,
            List.filterMap_nil, List.getElem?_eq_getElem hk]
          cases pA[k] <;> rfl
        rw [hpref, hst, List.map_append, List.sum_append, List.map_append, List.sum_append,
          queriesBefore_succ pA hk, List.take_succ_eq_append_getElem hk, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
        have htr := translateInstr_bits_le (ins := pA[k]) hVm hH hEnd hk
        cases hins : pA[k] with
        | query ptr len out outLen =>
            rw [hins] at htr
            simp only [isQueryInstr, ↓reduceIte, List.map_singleton, List.sum_singleton,
              ramInstrBits] at htr ⊢
            have := natFieldBits_ge_two ptr.val; have := natFieldBits_ge_two len.val
            have := natFieldBits_ge_two out.val; have := natFieldBits_ge_two outLen.val; omega
        | halt ptr len =>
            rw [hins] at htr
            simp only [isQueryInstr, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
              ramInstrBits] at htr ⊢
            have := natFieldBits_ge_two ptr.val; have := natFieldBits_ge_two len.val; omega
        | _ =>
            rw [hins] at htr
            have hge := ramInstrBits_ge_six pA[k]; rw [hins] at hge
            simp only [isQueryInstr, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil] at htr ⊢
            omega
  have hsite_eq : siteOutLenBits (querySites pA) 0 (numQueries pA + 1) =
      ((querySites pA).map fun s => natFieldBits s.outLenReg.val).sum := by
    unfold siteOutLenBits
    rw [Nat.sub_zero, List.range'_succ]
    simp only [List.map_cons, List.sum_cons, Nat.zero_add]
    have hmap : ∀ (l : List (QuerySite rA)),
        ((List.range' 1 l.length).map fun s =>
          match s with
          | 0 => 0
          | k + 1 => match l[k]? with | some site => natFieldBits site.outLenReg.val | none => 0) =
        l.map fun s => natFieldBits s.outLenReg.val := by
      intro l
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range']
        have h1j : 1 + 1 * j = j + 1 := by omega
        rw [h1j]
        simp [List.getElem?_eq_getElem (show j < l.length by simpa using hj2)]
    rw [← querySites_length pA, hmap (querySites pA)]
  have hfull := haux pA.length (Nat.le_refl _)
  rw [List.take_length] at hfull
  rw [hsite_eq]; exact hfull

/-- Tight description-bit bound: `≤ 400 * ramProgramBits pA + 812`. -/
theorem ramProgramBits_compileAdvTrampoline_tight {rA : Nat} {vmBase vmHandlerPC advBase : Nat}
    (pA : RAMProgram rA)
    (hVm : Fits 192 (vmBase + 8)) (hH : Fits 192 vmHandlerPC)
    (hEnd : advBase + (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length < 2 ^ 198) :
    ramProgramBits (compileAdvTrampoline vmBase vmHandlerPC advBase pA) ≤
      400 * ramProgramBits pA + 812 := by
  have h0 : natFieldBits 0 = 2 := by simp [natFieldBits, natToBits]
  have hVm4 : natFieldBits (vmBase + 4) ≤ 386 :=
    natFieldBits_le_of_fits (fits_of_le (by omega) hVm)
  have hPC : ∀ t, natFieldBits (pcMap pA advBase t) ≤ 398 := fun t => by
    have := pcOff_le_total pA t
    have := compileAdvTrampoline_length vmBase vmHandlerPC advBase pA
    exact natFieldBits_le_of_fits (show Fits 198 (pcMap pA advBase t) by
      simp only [Fits, pcMap]; omega)
  have hSites : (querySites pA).length < 2 ^ 198 := by
    rw [querySites_length]
    have := compileAdvTrampoline_length vmBase vmHandlerPC advBase pA
    omega
  have hTreeBase :
      advResumePC advBase pA + 2 +
        (binTree vmBase advBase pA (querySites pA) (advResumePC advBase pA + 2)
          0 ((querySites pA).length + 1)).length < 2 ^ 198 := by
    have hbl := binTree_length vmBase advBase pA (querySites pA) ((querySites pA).length + 1)
      (advResumePC advBase pA + 2) 0 ((querySites pA).length + 1) (by omega) (by omega) (by omega)
    have hlen_c := compileAdvTrampoline_length vmBase vmHandlerPC advBase pA
    rw [querySites_length] at hbl ⊢
    simp only [↓reduceIte, Nat.add_sub_cancel] at hbl
    rw [hbl]
    simp only [advResumePC]; omega
  have hTree := binTree_bits_le (sites := querySites pA) hVm hPC hSites
    ((querySites pA).length + 1) (advResumePC advBase pA + 2) 0 ((querySites pA).length + 1)
    (by omega) (by omega) (by omega) hTreeBase
  rw [querySites_length] at hTree
  simp only [↓reduceIte, Nat.add_sub_cancel] at hTree
  have hBody := advBody_and_sites_bits_le hVm hH hEnd
  have hLen := compileAdvTrampoline_length_le vmBase vmHandlerPC advBase pA
  have hLenBits : natFieldBits (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length ≤
      natFieldBits pA.length + 12 := by
    have hm : natFieldBits (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length ≤
        natFieldBits (17 * pA.length + 3) := by
      simp only [natFieldBits]; have := natToBits_length_mono _ _ hLen; omega
    have := natFieldBits_17_add_3 pA.length; omega
  have hRegBits : natFieldBits (16 + rA) ≤ natFieldBits rA + 10 := natFieldBits_16_add rA
  unfold ramProgramBits
  conv_lhs =>
    rw [compileAdvTrampoline, List.map_append, List.sum_append]
    unfold binTreeDispatch
    rw [List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ramInstrBits, regTmp0, slotAdvSite, h0]
  have hTree' : ((binTree vmBase advBase pA (querySites pA) (advResumePC advBase pA + 2) 0
      ((querySites pA).length + 1)).map ramInstrBits).sum ≤
      402 + 1625 * numQueries pA + siteOutLenBits (querySites pA) 0 (numQueries pA + 1) := by
    rw [querySites_length]; exact hTree
  have hgeR := natFieldBits_ge_two rA
  have hgeL := natFieldBits_ge_two pA.length
  have : natFieldBits (16 + rA) + natFieldBits (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length +
      (((advBody vmBase vmHandlerPC advBase pA).map ramInstrBits).sum +
        (4 + 2 + natFieldBits (vmBase + 4) + (4 + 2 + 2) +
          ((binTree vmBase advBase pA (querySites pA) (advResumePC advBase pA + 2) 0
            ((querySites pA).length + 1)).map ramInstrBits).sum)) ≤
      400 * (natFieldBits rA + natFieldBits pA.length + (pA.map ramInstrBits).sum) + 812 := by
    omega
  exact this

/-- Description-bit bound inside `ramLinkFactor = 2 ^ 10` for `RAMWordWindow w`. -/
theorem ramProgramBits_compileAdvTrampoline {rA w : Nat} {vmBase vmHandlerPC advBase : Nat}
    (pA : RAMProgram rA) (hw : RAMWordWindow w)
    (hVm : Fits w (vmBase + 8)) (hH : Fits w vmHandlerPC)
    (hEnd : Fits w (advBase + (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length)) :
    ramProgramBits (compileAdvTrampoline vmBase vmHandlerPC advBase pA) ≤
      ramLinkFactor * ramProgramBits pA + 812 := by
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by omega) hw.2
  have hpow198 : 2 ^ w ≤ 2 ^ 198 := Nat.pow_le_pow_right (by omega) (by have := hw.2; omega)
  have htight := ramProgramBits_compileAdvTrampoline_tight pA
    (Nat.lt_of_lt_of_le hVm hpow) (Nat.lt_of_lt_of_le hH hpow) (Nat.lt_of_lt_of_le hEnd hpow198)
  have hfac : 400 ≤ ramLinkFactor := by decide
  have := Nat.mul_le_mul_right (ramProgramBits pA) hfac
  omega

/-! ## 5. Binary-Tree Return Dispatcher Correctness -/

/-- Target PC jumped to by `dispatchLeaf` for site ID `s`. -/
@[expose] def dispatchTargetPC {rA : Nat} (advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) : Nat → Nat
  | 0 => pcMap pA advBase 0
  | k + 1 => match sites[k]? with | some site => pcMap pA advBase (site.origPc + 1) | none => pcMap pA advBase 0

/-- Deterministic post-configuration computed by `binTree` for site ID `s`. -/
@[expose] def binTreePost {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) (lo hi s : Nat) (c : RAMCfg (16 + rA)) : RAMCfg (16 + rA) :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    let c2 : RAMCfg (16 + rA) := ⟨c.pc, c.data.set regTmp1 mid, c.time + 2, c.queries, c.touched⟩
    if s < mid then binTreePost vmBase advBase pA sites lo mid s c2
    else binTreePost vmBase advBase pA sites mid hi s c2
  else
    match s with
    | 0 => ⟨pcMap pA advBase 0, c.data, c.time + 1, c.queries, c.touched⟩
    | k + 1 =>
        match sites[k]? with
        | some site =>
            ⟨pcMap pA advBase (site.origPc + 1),
             (c.data.set regTmp0 (slotOutLen vmBase)).set
               (shiftReg site.outLenReg) (c.data.mem (slotOutLen vmBase)),
             c.time + 3, c.queries, insert (slotOutLen vmBase) c.touched⟩
        | none => ⟨pcMap pA advBase 0, c.data, c.time + 1, c.queries, c.touched⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Deterministic post-configuration of `binTreeDispatch` starting from `c` with site ID `s`. -/
@[expose] def dispatchPost {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (s : Nat) (c : RAMCfg (16 + rA)) : RAMCfg (16 + rA) :=
  let sites := querySites pA
  let c2 : RAMCfg (16 + rA) :=
    ⟨c.pc, c.data.set regTmp0 s, c.time + 2, c.queries, insert (slotAdvSite vmBase) c.touched⟩
  binTreePost vmBase advBase pA sites 0 (sites.length + 1) s c2

section DispatchProof

variable {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

private theorem runIn_one_step {r w : Nat} {p : RAMProgram r} {lo hi T : Nat} {c c' : RAMCfg r}
    (hin : InR lo hi c.pc) (hT : c.time < T)
    (hstep : ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c'))
    (hinc : c.time < c'.time) :
    runIn (spec := W) w RAMMacros.none p lo hi T c =
      runIn (spec := W) w RAMMacros.none p lo hi T c' := by
  rw [runIn_step w RAMMacros.none p lo hi T c hin hT, hstep]
  simp [Computational.Proofs.WordRAM.RamLib.Run.runInK, hinc]

private theorem ramStepWithin_det {r w T : Nat} {p : RAMProgram r} {c c' : RAMCfg r}
    {ins : RAMInstr r} (hp : p[c.pc]? = some ins)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T)
    (hstep : ramStep (spec := W) w RAMMacros.none p c = pure (.next c'))
    (hpost : c'.time ≤ T) :
    ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') := by
  simp [ramStepWithin, hp, hpre, hstep, hpost]

private theorem binTreePost_pc_irrel {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) :
    ∀ (d lo hi s : Nat) (c : RAMCfg (16 + rA)) (pc' : Nat), hi - lo ≤ d →
      binTreePost vmBase advBase pA sites lo hi s ⟨pc', c.data, c.time, c.queries, c.touched⟩ =
        binTreePost vmBase advBase pA sites lo hi s c := by
  intro d
  induction d with
  | zero =>
      intro lo hi s c pc' hd
      unfold binTreePost
      have hnb : ¬ (lo + 1 < hi) := by omega
      simp only [hnb, ↓reduceDIte]
  | succ d ih =>
      intro lo hi s c pc' hd
      unfold binTreePost
      by_cases hbr : lo + 1 < hi
      · simp only [hbr, ↓reduceDIte]
        by_cases hsm : s < (lo + hi) / 2
        · simp only [hsm, ↓reduceIte]
          exact ih lo ((lo + hi) / 2) s ⟨c.pc, c.data.set regTmp1 ((lo + hi) / 2), c.time + 2,
            c.queries, c.touched⟩ pc' (by omega)
        · simp only [hsm, ↓reduceIte]
          exact ih ((lo + hi) / 2) hi s ⟨c.pc, c.data.set regTmp1 ((lo + hi) / 2), c.time + 2,
            c.queries, c.touched⟩ pc' (by omega)
      · simp only [hbr, ↓reduceDIte]

private def BinTreePostOK {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) (d s : Nat) (c c' : RAMCfg (16 + rA)) : Prop :=
  c'.pc = dispatchTargetPC advBase pA sites s ∧
  c'.time ≤ c.time + (2 * d + if s = 0 then 1 else 3) ∧
  c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
  (∀ k (hk : 2 ≤ k ∧ k < 16), c'.data.regs ⟨k, by omega⟩ = c.data.regs ⟨k, by omega⟩) ∧
  match s with
  | 0 =>
      (∀ i : Fin rA, c'.data.regs (shiftReg i) = c.data.regs (shiftReg i)) ∧
      c'.touched = c.touched
  | k + 1 =>
      match sites[k]? with
      | some site =>
          c'.data.regs (shiftReg site.outLenReg) = c.data.mem (slotOutLen vmBase) ∧
          (∀ i : Fin rA, i ≠ site.outLenReg → c'.data.regs (shiftReg i) = c.data.regs (shiftReg i)) ∧
          c'.touched = insert (slotOutLen vmBase) c.touched
      | none => False

private theorem binTreePost_ok {rA : Nat} (vmBase advBase : Nat) (pA : RAMProgram rA)
    (sites : List (QuerySite rA)) :
    ∀ (d lo hi s : Nat) (c : RAMCfg (16 + rA)),
      lo ≤ s → s < hi → hi ≤ sites.length + 1 → hi - lo ≤ 2 ^ d →
      BinTreePostOK vmBase advBase pA sites d s c (binTreePost vmBase advBase pA sites lo hi s c) := by
  intro d
  induction d with
  | zero =>
      intro lo hi s c hlo hhi hsites hd
      have hnb : ¬ (lo + 1 < hi) := by omega
      unfold BinTreePostOK binTreePost; simp only [hnb, ↓reduceDIte]
      cases s with
      | zero =>
          simp only [dispatchTargetPC, ↓reduceIte]
          exact ⟨trivial, by omega, trivial, trivial, fun _ _ => trivial, fun _ => trivial, trivial⟩
      | succ k =>
          have hk : k < sites.length := by omega
          dsimp only
          simp only [dispatchTargetPC, List.getElem?_eq_getElem hk, Nat.succ_ne_zero, ↓reduceIte]
          refine ⟨trivial, by omega, rfl, trivial, ?_, ?_, ?_, trivial⟩
          · intro j hj
            have hne1 : (⟨j, by omega⟩ : Fin (16 + rA)) ≠ shiftReg sites[k].outLenReg :=
              (shiftReg_ne_vmReg sites[k].outLenReg j hj.2).symm
            have hne0 : (⟨j, by omega⟩ : Fin (16 + rA)) ≠ regTmp0 := by
              intro h; have := congrArg Fin.val h; simp [regTmp0] at this; omega
            simp [RAMData.set, hne1, hne0]
          · simp [RAMData.set]
          · intro i hi
            have hne1 : shiftReg i ≠ shiftReg sites[k].outLenReg := fun h => hi (shiftReg_injective h)
            simp [RAMData.set, hne1, shiftReg_ne_regTmp0 i]
  | succ d ih =>
      intro lo hi s c hlo hhi hsites hd
      by_cases hbr : lo + 1 < hi
      · set mid := (lo + hi) / 2
        set c2 : RAMCfg (16 + rA) := ⟨c.pc, c.data.set regTmp1 mid, c.time + 2, c.queries, c.touched⟩
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
        have hc2vm : ∀ k (hk : 2 ≤ k ∧ k < 16), c2.data.regs ⟨k, by omega⟩ = c.data.regs ⟨k, by omega⟩ := by
          intro k hk
          have hne : (⟨k, by omega⟩ : Fin (16 + rA)) ≠ regTmp1 := by
            intro h; have := congrArg Fin.val h; simp [regTmp1] at this; omega
          simp [c2, RAMData.set, hne]
        have hc2adv : ∀ i : Fin rA, c2.data.regs (shiftReg i) = c.data.regs (shiftReg i) :=
          fun i => by simp [c2, RAMData.set, shiftReg_ne_regTmp1 i]
        have lift : ∀ lo' hi', lo' ≤ s → s < hi' → hi' ≤ sites.length + 1 → hi' - lo' ≤ 2 ^ d →
            BinTreePostOK vmBase advBase pA sites (d + 1) s c
              (binTreePost vmBase advBase pA sites lo' hi' s c2) := by
          intro lo' hi' h1 h2 h3 h4
          obtain ⟨hpc, ht, hmem, hq, hvm, hs⟩ := ih lo' hi' s c2 h1 h2 h3 h4
          refine ⟨hpc, ?_, hmem, hq, fun k hk => (hvm k hk).trans (hc2vm k hk), ?_⟩
          · change _ ≤ (c.time + 2) + (2 * d + if s = 0 then 1 else 3) at ht
            omega
          · cases s with
            | zero => exact ⟨fun i => (hs.1 i).trans (hc2adv i), hs.2⟩
            | succ k =>
                dsimp only at hs ⊢
                cases hsk : sites[k]? with
                | none => rw [hsk] at hs; exact hs
                | some site =>
                    rw [hsk] at hs
                    exact ⟨hs.1, fun i hi => (hs.2.1 i hi).trans (hc2adv i), hs.2.2⟩
        unfold binTreePost; simp only [hbr, ↓reduceDIte]
        by_cases hsm : s < mid
        · simp only [show (s < (lo + hi) / 2) ↔ (s < mid) from Iff.rfl, hsm, ↓reduceIte]
          exact lift lo mid hlo hsm (by omega) (by omega)
        · simp only [show (s < (lo + hi) / 2) ↔ (s < mid) from Iff.rfl, hsm, ↓reduceIte]
          exact lift mid hi (by omega) hhi hsites (by omega)
      · have hd0 : hi - lo ≤ 2 ^ d := by have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
        obtain ⟨hpc, ht, hmem, hq, hvm, hs⟩ := ih lo hi s c hlo hhi hsites hd0
        exact ⟨hpc, by omega, hmem, hq, hvm, hs⟩

private theorem binTree_runIn {rA w : Nat} {vmBase advBase : Nat} {pA : RAMProgram rA}
    {sites : List (QuerySite rA)} {pH : RAMProgram (16 + rA)}
    (hVm : Fits w (vmBase + 8)) (hSitesFit : Fits w sites.length) :
    ∀ (d base lo hi s : Nat) (c : RAMCfg (16 + rA)) (T : Nat),
      lo ≤ s → s < hi → hi ≤ sites.length + 1 → hi - lo ≤ 2 ^ d →
      BlockAt pH base (binTree vmBase advBase pA sites base lo hi) →
      c.pc = base → c.data.regs regTmp0 = s →
      dispatchTargetPC advBase pA sites s < base →
      c.time + (2 * d + if s = 0 then 1 else 3) ≤ T →
      runIn (spec := W) w RAMMacros.none pH base
        (base + (binTree vmBase advBase pA sites base lo hi).length) T c =
        pure (some (binTreePost vmBase advBase pA sites lo hi s c)) := by
  intro d
  induction d with
  | zero =>
      intro base lo hi s c T hlo hhi hsites hd hB hpc hreg hlt hT
      have hs : s = lo := by omega
      subst hs
      have hnb : ¬ (s + 1 < hi) := by omega
      have hbt : binTree vmBase advBase pA sites base s hi =
          dispatchLeaf vmBase advBase pA sites s := by unfold binTree; simp [hnb]
      rw [hbt] at hB ⊢
      unfold binTreePost; simp only [hnb, ↓reduceDIte]
      cases s with
      | zero =>
          simp only [dispatchLeaf, List.length_singleton, ↓reduceIte, dispatchTargetPC] at hB hT hlt ⊢
          have hp0 : pH[c.pc]? = some (.jump (pcMap pA advBase 0)) := by rw [hpc]; exact hB.singleton
          have hstep := ramStepWithin_det (W := W) (T := T) hp0 (by simp [ramInstrPreCost]; omega)
            (ramStep_jump w RAMMacros.none pH c _ hp0) (by simp; omega)
          rw [runIn_one_step (by simp [InR, hpc]) (by omega) hstep (by simp)]
          exact runIn_out _ _ _ _ _ _ _ (by simp [InR, goto]; omega)
      | succ k =>
          have hk : k < sites.length := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, dispatchLeaf, List.getElem?_eq_getElem hk,
            dispatchTargetPC] at hB hT hlt ⊢
          set site := sites[k]
          have hp0 : pH[c.pc]? = some (.const regTmp0 (slotOutLen vmBase)) := by
            rw [hpc]; simpa using hB.get (i := 0) (by simp)
          have hp1 : pH[base + 1]? = some (.load (shiftReg site.outLenReg) regTmp0) := by
            simpa using hB.get (i := 1) (by simp)
          have hp2 : pH[base + 2]? = some (.jump (pcMap pA advBase (site.origPc + 1))) := by
            simpa using hB.get (i := 2) (by simp)
          set c1 := adv c (c.data.set regTmp0 (slotOutLen vmBase)) c.touched
          set c2 := adv c1 (c1.data.set (shiftReg site.outLenReg) (c1.data.mem (slotOutLen vmBase)))
            (insert (slotOutLen vmBase) c1.touched)
          set c3 := goto c2 (pcMap pA advBase (site.origPc + 1))
          have hc1pc : c1.pc = base + 1 := by simp [c1, hpc]
          have hc2pc : c2.pc = base + 2 := by simp [c2, c1, hpc]
          have hstep0 := ramStepWithin_det (W := W) (T := T) hp0 (by simp [ramInstrPreCost]; omega)
            (ramStep_const w RAMMacros.none pH c regTmp0 (slotOutLen vmBase) hp0 hVm) (by simp []; omega)
          have hstep1 : ramStepWithin (spec := W) w RAMMacros.none T pH c1 = pure (.next c2) := by
            have hp1' : pH[c1.pc]? = some (.load (shiftReg site.outLenReg) regTmp0) := by
              rw [hc1pc]; exact hp1
            apply ramStepWithin_det hp1' (by simp [ramInstrPreCost, c1]; omega)
            · have hst := ramStep_load (spec := W) w RAMMacros.none pH c1
                (shiftReg site.outLenReg) regTmp0 hp1'
              have hr0 : c1.data.regs regTmp0 = slotOutLen vmBase := by simp [c1, RAMData.set]
              rw [hr0] at hst; exact hst
            · simp [c2, c1]; omega
          have hstep2 := ramStepWithin_det (W := W) (T := T) (by rw [hc2pc]; exact hp2)
            (by simp [ramInstrPreCost, c2, c1]; omega)
            (ramStep_jump w RAMMacros.none pH c2 _ (by rw [hc2pc]; exact hp2)) (by simp [c2, c1]; omega)
          have hlen3 : ([RAMInstr.const regTmp0 (slotOutLen vmBase),
            RAMInstr.load (shiftReg site.outLenReg) regTmp0,
            RAMInstr.jump (pcMap pA advBase (site.origPc + 1))]).length = 3 := rfl
          rw [hlen3,
            runIn_one_step (by simp [InR, hpc]) (by omega) hstep0 (by simp []),
            runIn_one_step (by simp [InR, hc1pc]) (by simp [c1]; omega) hstep1 (by simp [c2]),
            runIn_one_step (by simp [InR, hc2pc]) (by simp [c2, c1]; omega) hstep2 (by simp []),
            runIn_out _ _ _ _ _ _ _ (by simp [InR, goto]; omega)]
          have hc3eq : c3 =
              ⟨pcMap pA advBase (site.origPc + 1),
               (c.data.set regTmp0 (slotOutLen vmBase)).set
                 (shiftReg site.outLenReg) (c.data.mem (slotOutLen vmBase)),
               c.time + 3, c.queries, insert (slotOutLen vmBase) c.touched⟩ := by
            simp [c3, c2, c1, adv, goto, RAMData.set, Nat.add_assoc]
          exact congrArg (fun x => pure (some x)) hc3eq
  | succ d ih =>
      intro base lo hi s c T hlo hhi hsites hd hB hpc hreg hlt hT
      by_cases hbr : lo + 1 < hi
      · set mid := (lo + hi) / 2
        set rightCode := binTree vmBase advBase pA sites (base + 2) mid hi
        set leftCode := binTree vmBase advBase pA sites (base + 2 + rightCode.length) lo mid
        have hbt : binTree vmBase advBase pA sites base lo hi =
            ([.const regTmp1 mid,
              .branch (.lt regTmp0 regTmp1) (base + 2 + rightCode.length)] ++ rightCode) ++
            leftCode := by unfold binTree; simp [hbr, mid, rightCode, leftCode]
        rw [hbt] at hB
        have hBR : BlockAt pH (base + 2) rightCode := by simpa using hB.left.right
        have hBL : BlockAt pH (base + 2 + rightCode.length) leftCode := by
          have h := hB.right
          simp only [List.length_append, List.length_cons, List.length_nil] at h
          convert h using 1; omega
        have hp0 : pH[c.pc]? = some (.const regTmp1 mid) := by
          rw [hpc]; simpa using hB.left.left.get (i := 0) (by simp)
        have hp1 : pH[base + 1]? =
            some (.branch (.lt regTmp0 regTmp1) (base + 2 + rightCode.length)) := by
          simpa using hB.left.left.get (i := 1) (by simp)
        have htotLen : (binTree vmBase advBase pA sites base lo hi).length =
            2 + rightCode.length + leftCode.length := by
          rw [hbt]; simp only [List.length_append, List.length_cons, List.length_nil]
        set c1 := adv c (c.data.set regTmp1 mid) c.touched
        set nextPC := if s < mid then base + 2 + rightCode.length else base + 2
        set c2 := goto c1 nextPC
        have hc1pc : c1.pc = base + 1 := by simp [c1, hpc]
        have hstep0 := ramStepWithin_det (W := W) (T := T) hp0 (by simp [ramInstrPreCost]; omega)
          (ramStep_const w RAMMacros.none pH c regTmp1 mid hp0 (fits_of_le (by omega) hSitesFit))
          (by simp []; omega)
        have hstep1 : ramStepWithin (spec := W) w RAMMacros.none T pH c1 = pure (.next c2) := by
          have hp1' : pH[c1.pc]? =
              some (.branch (.lt regTmp0 regTmp1) (base + 2 + rightCode.length)) := by
            rw [hc1pc]; exact hp1
          apply ramStepWithin_det hp1' (by simp [ramInstrPreCost, c1]; omega)
          · have hst := ramStep_branch (spec := W) w RAMMacros.none pH c1
              (.lt regTmp0 regTmp1) (base + 2 + rightCode.length) hp1'
            have hr0 : c1.data.regs regTmp0 = s := by
              simp [c1, RAMData.set, regTmp0_ne_regTmp1, hreg]
            have hr1 : c1.data.regs regTmp1 = mid := by simp [c1, RAMData.set]
            have hcond : condHolds c1 (.lt regTmp0 regTmp1) = decide (s < mid) := by
              simp [condHolds, hr0, hr1]
            rw [hcond] at hst
            by_cases hsm : s < mid <;> simp [hsm, nextPC, c2, hc1pc] at hst ⊢ <;> exact hst
          · simp [c2, c1]; omega
        have hrun2 : runIn (spec := W) w RAMMacros.none pH base
            (base + (binTree vmBase advBase pA sites base lo hi).length) T c =
            runIn (spec := W) w RAMMacros.none pH base
              (base + (binTree vmBase advBase pA sites base lo hi).length) T c2 := by
          rw [runIn_one_step (by simp only [InR, hpc, htotLen]; omega) (by omega) hstep0 (by simp),
            runIn_one_step (by simp only [InR, hc1pc, htotLen]; omega) (by simp [c1]; omega)
              hstep1 (by simp [c2])]
        have hc2r0 : c2.data.regs regTmp0 = s := by
          simp [c2, c1, RAMData.set, regTmp0_ne_regTmp1, hreg]
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
        have hc2eq : c2 = ⟨nextPC, c.data.set regTmp1 mid, c.time + 2, c.queries, c.touched⟩ := by
          simp [c2, c1, adv, goto, Nat.add_assoc]
        unfold binTreePost; simp only [hbr, ↓reduceDIte]
        by_cases hsm : s < mid
        · simp only [show (s < (lo + hi) / 2) ↔ (s < mid) from Iff.rfl, hsm, ↓reduceIte]
          have hih := ih (base + 2 + rightCode.length) lo mid s c2 T hlo hsm (by omega) (by omega)
            hBL (by simp [c2, nextPC, hsm]) hc2r0 (by omega) (by simp [c2, c1]; omega)
          have hpost_pc := (binTreePost_ok vmBase advBase pA sites d lo mid s c2
            hlo hsm (by omega) (by omega)).1
          rw [hrun2, runIn_sub w RAMMacros.none pH T
            (a := base + 2 + rightCode.length) (b := base + 2 + rightCode.length + leftCode.length)
            (by rw [htotLen]; omega) c2,
            hih, obind_pure_some,
            runIn_out _ _ _ _ _ _ _ (by simp [InR, hpost_pc]; omega),
            hc2eq]
          exact congrArg (fun x => pure (some x))
            (binTreePost_pc_irrel vmBase advBase pA sites (mid - lo) lo mid s
              ⟨c.pc, c.data.set regTmp1 mid, c.time + 2, c.queries, c.touched⟩ nextPC (Nat.le_refl _))
        · simp only [show (s < (lo + hi) / 2) ↔ (s < mid) from Iff.rfl, hsm, ↓reduceIte]
          have hih := ih (base + 2) mid hi s c2 T (by omega) hhi hsites (by omega)
            hBR (by simp [c2, nextPC, hsm]) hc2r0 (by omega) (by simp [c2, c1]; omega)
          have hpost_pc := (binTreePost_ok vmBase advBase pA sites d mid hi s c2
            (by omega) hhi hsites (by omega)).1
          rw [hrun2, runIn_sub w RAMMacros.none pH T
            (a := base + 2) (b := base + 2 + rightCode.length) (by rw [htotLen]; omega) c2,
            hih, obind_pure_some,
            runIn_out _ _ _ _ _ _ _ (by simp [InR, hpost_pc]; omega),
            hc2eq]
          exact congrArg (fun x => pure (some x))
            (binTreePost_pc_irrel vmBase advBase pA sites (hi - mid) mid hi s
              ⟨c.pc, c.data.set regTmp1 mid, c.time + 2, c.queries, c.touched⟩ nextPC (Nat.le_refl _))
      · have hd0 : hi - lo ≤ 2 ^ d := by have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
        exact ih base lo hi s c T hlo hhi hsites hd0 hB hpc hreg hlt (by omega)

private theorem dispatch_steps_le (Q s : Nat) (hs : Q = 0 → s = 0) :
    2 + (2 * (if Q = 0 then 0 else Nat.log 2 (Q + 1) + 1) + if s = 0 then 1 else 3) ≤
      3 * (Nat.log 2 (Q + 1) + 2) := by
  by_cases hQ : Q = 0
  · have := hs hQ; subst hQ this; simp
  · simp only [hQ, ↓reduceIte]
    have hlog : 1 ≤ Nat.log 2 (Q + 1) :=
      Nat.le_log_of_pow_le (by omega) (by simpa using (show 2 ≤ Q + 1 by omega))
    split_ifs <;> omega

private theorem binTreeDispatch_runIn {rA w : Nat} {vmBase advBase resumeBase : Nat}
    {pA : RAMProgram rA} {pH : RAMProgram (16 + rA)}
    (hB : BlockAt pH resumeBase (binTreeDispatch vmBase advBase resumeBase pA))
    (hVm : Fits w (vmBase + 8)) (hQFit : Fits w (numQueries pA))
    {s : Nat} (hs : s ≤ numQueries pA)
    (hlt : dispatchTargetPC advBase pA (querySites pA) s < resumeBase)
    {c : RAMCfg (16 + rA)} (hpc : c.pc = resumeBase)
    (hslot : c.data.mem (slotAdvSite vmBase) = s)
    {T : Nat} (hT : c.time + 3 * (Nat.log 2 (numQueries pA + 1) + 2) ≤ T) :
    runIn (spec := W) w RAMMacros.none pH resumeBase
      (resumeBase + (binTreeDispatch vmBase advBase resumeBase pA).length) T c =
      pure (some (dispatchPost vmBase advBase pA s c)) := by
  unfold binTreeDispatch at hB
  have hBHead := hB.left; have hBTree := hB.right
  simp only [List.length_cons, List.length_nil] at hBTree
  have hp0 : pH[c.pc]? = some (.const regTmp0 (slotAdvSite vmBase)) := by
    rw [hpc]; have := hBHead.get (i := 0) (by simp); simpa using this
  have hp1 : pH[resumeBase + 1]? = some (.load regTmp0 regTmp0) := by
    have := hBHead.get (i := 1) (by simp); simpa using this
  have hlen : (binTreeDispatch vmBase advBase resumeBase pA).length =
      2 + (binTree vmBase advBase pA (querySites pA) (resumeBase + 2)
            0 ((querySites pA).length + 1)).length := by unfold binTreeDispatch; simp; omega
  set c1 := adv c (c.data.set regTmp0 (slotAdvSite vmBase)) c.touched
  set c2 := adv c1 (c1.data.set regTmp0 s) (insert (slotAdvSite vmBase) c1.touched)
  have hc1pc : c1.pc = resumeBase + 1 := by simp [c1, hpc]
  have hstep0 := ramStepWithin_det (W := W) (T := T) hp0 (by simp [ramInstrPreCost]; omega)
    (ramStep_const w RAMMacros.none pH c regTmp0 (slotAdvSite vmBase) hp0
      (fits_of_le (show slotAdvSite vmBase ≤ vmBase + 8 by unfold slotAdvSite; omega) hVm))
    (by simp []; omega)
  have hstep1 : ramStepWithin (spec := W) w RAMMacros.none T pH c1 = pure (.next c2) := by
    have hp1' : pH[c1.pc]? = some (.load regTmp0 regTmp0) := by rw [hc1pc]; exact hp1
    apply ramStepWithin_det hp1' (by simp [ramInstrPreCost, c1]; omega)
    · have hst := ramStep_load (spec := W) w RAMMacros.none pH c1 regTmp0 regTmp0 hp1'
      have hr0 : c1.data.regs regTmp0 = slotAdvSite vmBase := by simp [c1, RAMData.set]
      have hm0 : c1.data.mem (slotAdvSite vmBase) = s := hslot
      rw [hr0, hm0] at hst; exact hst
    · simp [c2, c1]; omega
  set d := if numQueries pA = 0 then 0 else Nat.log 2 (numQueries pA + 1) + 1
  have hpow : numQueries pA + 1 ≤ 2 ^ d := by
    by_cases hQ : numQueries pA = 0
    · simp [d, hQ]
    · simp only [d, hQ, ↓reduceIte]
      exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) (numQueries pA + 1))
  have hsteps := dispatch_steps_le (numQueries pA) s (by omega)
  have hSitesFit : Fits w (querySites pA).length := by rwa [querySites_length]
  have hrun := binTree_runIn (W := W) (pH := pH) hVm hSitesFit d (resumeBase + 2) 0
    ((querySites pA).length + 1) s c2 T (Nat.zero_le _) (by rw [querySites_length]; omega)
    (Nat.le_refl _) (by rw [querySites_length]; simpa using hpow) hBTree
    (by simp [c2, hc1pc]) (by simp [c2, RAMData.set]) (by omega)
    (by simp [c2, c1, adv]; omega)
  have hpost_pc := (binTreePost_ok vmBase advBase pA (querySites pA) d 0
    ((querySites pA).length + 1) s c2 (Nat.zero_le _) (by rw [querySites_length]; omega)
    (Nat.le_refl _) (by rw [querySites_length]; simpa using hpow)).1
  have hc2eq : c2 =
      ⟨resumeBase + 2, c.data.set regTmp0 s, c.time + 2, c.queries,
        insert (slotAdvSite vmBase) c.touched⟩ := by
    have hset : (c.data.set regTmp0 (slotAdvSite vmBase)).set regTmp0 s = c.data.set regTmp0 s := by
      simp [RAMData.set]
    simp [c2, c1, adv, hset, hpc, Nat.add_assoc]
  rw [runIn_one_step (by simp only [InR, hpc, hlen]; omega) (by omega) hstep0 (by simp),
    runIn_one_step (by simp only [InR, hc1pc, hlen]; omega) (by simp [c1]; omega) hstep1 (by simp [c2]),
    runIn_sub w RAMMacros.none pH T (a := resumeBase + 2)
      (b := resumeBase + 2 + (binTree vmBase advBase pA (querySites pA) (resumeBase + 2)
        0 ((querySites pA).length + 1)).length) (by rw [hlen]; omega) c2,
    hrun, obind_pure_some,
    runIn_out _ _ _ _ _ _ _ (by simp [InR, hpost_pc]; omega),
    hc2eq]
  unfold dispatchPost
  exact congrArg (fun x => pure (some x))
    (binTreePost_pc_irrel vmBase advBase pA (querySites pA) _ 0 _ s
      ⟨c.pc, c.data.set regTmp0 s, c.time + 2, c.queries, insert (slotAdvSite vmBase) c.touched⟩
      (resumeBase + 2) (Nat.le_refl _))

/-- Initial-entry dispatcher (`mem[slotAdvSite] = 0`): jumps deterministically to
`pcMap pA advBase 0 = advBase` in `≤ 3 * (Nat.log 2 (numQueries pA + 1) + 2)` steps without
modifying memory, adversary registers, or VM registers `2..15`. -/
theorem binTreeDispatch_spec_init {rA w : Nat} {vmBase advBase : Nat}
    {pA : RAMProgram rA} {pH : RAMProgram (16 + rA)}
    (hB : BlockAt pH (advResumePC advBase pA)
      (binTreeDispatch vmBase advBase (advResumePC advBase pA) pA))
    (hVm : Fits w (vmBase + 8)) (hQFit : Fits w (numQueries pA)) (hpos : 0 < pA.length) :
    CodeSpec (spec := W) w RAMMacros.none pH (advResumePC advBase pA)
      (advResumePC advBase pA + (binTreeDispatch vmBase advBase (advResumePC advBase pA) pA).length)
      (fun c => c.pc = advResumePC advBase pA ∧ c.data.mem (slotAdvSite vmBase) = 0)
      (fun c c' =>
        c'.pc = pcMap pA advBase 0 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
        c'.touched = insert (slotAdvSite vmBase) c.touched ∧
        (∀ i : Fin rA, c'.data.regs (shiftReg i) = c.data.regs (shiftReg i)) ∧
        (∀ k (hk : 2 ≤ k ∧ k < 16), c'.data.regs ⟨k, by omega⟩ = c.data.regs ⟨k, by omega⟩))
      (3 * (Nat.log 2 (numQueries pA + 1) + 2))
      (fun c => pure (some (dispatchPost vmBase advBase pA 0 c))) := by
  have hlt : dispatchTargetPC advBase pA (querySites pA) 0 < advResumePC advBase pA :=
    pcMap_lt_resume pA advBase hpos
  refine ⟨fun c ⟨hpc, hslot⟩ T hT =>
      binTreeDispatch_runIn (W := W) hB hVm hQFit (Nat.zero_le _) hlt hpc hslot hT, ?_⟩
  intro c _ c' hc'
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'; subst hc'
  set d := if numQueries pA = 0 then 0 else Nat.log 2 (numQueries pA + 1) + 1
  have hpow : numQueries pA + 1 ≤ 2 ^ d := by
    by_cases hQ : numQueries pA = 0
    · simp [d, hQ]
    · simp only [d, hQ, ↓reduceIte]
      exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) (numQueries pA + 1))
  have hsteps := dispatch_steps_le (numQueries pA) 0 (fun _ => rfl)
  obtain ⟨hpc', ht', hmem', hq', hvm', hadv', htch'⟩ :=
    binTreePost_ok vmBase advBase pA (querySites pA) d 0 ((querySites pA).length + 1) 0
      ⟨c.pc, c.data.set regTmp0 0, c.time + 2, c.queries, insert (slotAdvSite vmBase) c.touched⟩
      (Nat.zero_le _) (by omega) (Nat.le_refl _) (by rw [querySites_length]; simpa using hpow)
  unfold dispatchPost
  refine ⟨⟨hpc', hmem', hq', htch', ?_, ?_⟩, ?_⟩
  · intro i; rw [hadv' i]; simp [RAMData.set, shiftReg_ne_regTmp0 i]
  · intro k hk
    have hne0 : (⟨k, by omega⟩ : Fin (16 + rA)) ≠ regTmp0 := by
      intro h; have := congrArg Fin.val h; simp [regTmp0] at this; omega
    rw [hvm' k hk]; simp [RAMData.set, hne0]
  · simp only [↓reduceIte] at ht' hsteps
    exact Nat.le_trans ht' (by omega)

/-- Resume dispatcher for query site `origPc` (`mem[slotAdvSite] = queriesBefore pA origPc + 1`):
restores `regs (shiftReg outLen) := mem[slotOutLen]` and jumps to `pcMap pA advBase (origPc + 1)`
in `≤ 3 * (Nat.log 2 (numQueries pA + 1) + 2)` steps without modifying memory, other adversary
registers, or VM registers `2..15`. -/
theorem binTreeDispatch_spec_resume {rA w : Nat} {vmBase advBase : Nat}
    {pA : RAMProgram rA} {pH : RAMProgram (16 + rA)}
    (hB : BlockAt pH (advResumePC advBase pA)
      (binTreeDispatch vmBase advBase (advResumePC advBase pA) pA))
    (hVm : Fits w (vmBase + 8)) (hQFit : Fits w (numQueries pA))
    {origPc : Nat} {ptr len out outLen : Fin rA}
    (hq : pA[origPc]? = some (.query ptr len out outLen)) (hnext : origPc + 1 < pA.length) :
    CodeSpec (spec := W) w RAMMacros.none pH (advResumePC advBase pA)
      (advResumePC advBase pA + (binTreeDispatch vmBase advBase (advResumePC advBase pA) pA).length)
      (fun c => c.pc = advResumePC advBase pA ∧
        c.data.mem (slotAdvSite vmBase) = queriesBefore pA origPc + 1)
      (fun c c' =>
        c'.pc = pcMap pA advBase (origPc + 1) ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
        c'.touched = insert (slotOutLen vmBase) (insert (slotAdvSite vmBase) c.touched) ∧
        c'.data.regs (shiftReg outLen) = c.data.mem (slotOutLen vmBase) ∧
        (∀ i : Fin rA, i ≠ outLen → c'.data.regs (shiftReg i) = c.data.regs (shiftReg i)) ∧
        (∀ k (hk : 2 ≤ k ∧ k < 16), c'.data.regs ⟨k, by omega⟩ = c.data.regs ⟨k, by omega⟩))
      (3 * (Nat.log 2 (numQueries pA + 1) + 2))
      (fun c => pure (some (dispatchPost vmBase advBase pA (queriesBefore pA origPc + 1) c))) := by
  have hsite := querySites_getElem?_of_query pA hq
  have hqlt := queriesBefore_lt_numQueries pA hq
  have hlt : dispatchTargetPC advBase pA (querySites pA) (queriesBefore pA origPc + 1) <
      advResumePC advBase pA := by simp only [dispatchTargetPC, hsite]; exact pcMap_lt_resume pA advBase hnext
  refine ⟨fun c ⟨hpc, hslot⟩ T hT =>
      binTreeDispatch_runIn (W := W) hB hVm hQFit (by omega) hlt hpc hslot hT, ?_⟩
  intro c _ c' hc'
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'; subst hc'
  set s := queriesBefore pA origPc + 1
  set d := if numQueries pA = 0 then 0 else Nat.log 2 (numQueries pA + 1) + 1
  have hpow : numQueries pA + 1 ≤ 2 ^ d := by
    by_cases hQ : numQueries pA = 0
    · simp [d, hQ]
    · simp only [d, hQ, ↓reduceIte]
      exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) (numQueries pA + 1))
  have hsteps := dispatch_steps_le (numQueries pA) s (by omega)
  obtain ⟨hpc', ht', hmem', hq', hvm', hs'⟩ :=
    binTreePost_ok vmBase advBase pA (querySites pA) d 0 ((querySites pA).length + 1) s
      ⟨c.pc, c.data.set regTmp0 s, c.time + 2, c.queries, insert (slotAdvSite vmBase) c.touched⟩
      (Nat.zero_le _) (by rw [querySites_length]; omega) (Nat.le_refl _)
      (by rw [querySites_length]; simpa using hpow)
  simp only [s, dispatchTargetPC, hsite] at hpc' hs'
  rcases hs' with ⟨hout', hother', htch'⟩
  unfold dispatchPost
  refine ⟨⟨hpc', hmem', hq', htch', hout', ?_, ?_⟩, ?_⟩
  · intro i hi; rw [hother' i hi]; simp [RAMData.set, shiftReg_ne_regTmp0 i]
  · intro k hk
    have hne0 : (⟨k, by omega⟩ : Fin (16 + rA)) ≠ regTmp0 := by
      intro h; have := congrArg Fin.val h; simp [regTmp0] at this; omega
    rw [hvm' k hk]; simp [RAMData.set, hne0]
  · simp only [s, Nat.succ_ne_zero, ↓reduceIte] at ht' hsteps
    exact Nat.le_trans ht' (by omega)

end DispatchProof

/-! ## 6. Burst Model and Exact Step Simulation Until Yield -/

/-- Outcome of running `pA` from `cA` across local (non-query/non-halt) steps. -/
inductive AdvYield (rA : Nat) where
  | query (siteIdx : Nat) (ptr len out outLen : Fin rA) (cA : RAMCfg rA) (bt : Finset Nat)
  | halt (ptr len : Fin rA) (cA : RAMCfg rA) (bt : Finset Nat)
  | fault

/-- Prepend a set of previously touched Bank-0 cells onto an `AdvYield`. -/
@[expose] def AdvYield.addTouched {rA : Nat} (s : Finset Nat) : AdvYield rA → AdvYield rA
  | .query idx ptr len out outLen cA bt => .query idx ptr len out outLen cA (s ∪ bt)
  | .halt ptr len cA bt => .halt ptr len cA (s ∪ bt)
  | .fault => .fault

/-- Boolean test for `RAMCond` on `RAMCfg`. -/
@[expose] def condEval {r : Nat} (c : RAMCfg r) : RAMCond r → Bool
  | .eq i j => decide (c.data.regs i = c.data.regs j)
  | .lt i j => decide (c.data.regs i < c.data.regs j)

/-- Deterministic single local step for non-query/non-halt/non-macro/non-rand instructions,
returning the next configuration and the (empty or singleton) set of touched cells. -/
@[expose] def advDetStep {rA : Nat} (w : Nat) (ins : RAMInstr rA) (c : RAMCfg rA) :
    Option (RAMCfg rA × Finset Nat) :=
  match ins with
  | .const d v =>
      if Fits w v then some (⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩, ∅)
      else none
  | .copy d s =>
      some (⟨c.pc + 1, c.data.set d (c.data.regs s), c.time + 1, c.queries, c.touched⟩, ∅)
  | .bin f d i j =>
      let v := f.eval (c.data.regs i) (c.data.regs j)
      if Fits w v then some (⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩, ∅)
      else none
  | .load d a =>
      let addr := c.data.regs a
      some (⟨c.pc + 1, c.data.set d (c.data.mem addr), c.time + 1, c.queries,
             insert addr c.touched⟩, {addr})
  | .store a s =>
      let addr := c.data.regs a
      some (⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem addr (c.data.regs s)⟩,
             c.time + 1, c.queries, insert addr c.touched⟩, {addr})
  | .jump t => some (⟨t, c.data, c.time + 1, c.queries, c.touched⟩, ∅)
  | .branch cnd t =>
      some (⟨if condEval c cnd then t else c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩, ∅)
  | _ => none

/-- Pure `unifSpec` local-step runner for `pA` up to the next `.query` or `.halt` instruction
(or fault / time-budget / fuel exhaustion), collecting newly touched Bank-0 cells `bt`. -/
@[expose] def advRunUntilYield {rA : Nat} (w : Nat) (pA : RAMProgram rA) (maxTime : Nat) :
    Nat → RAMCfg rA → Finset Nat → OracleComp unifSpec (AdvYield rA)
  | 0, _, _ => pure .fault
  | fuel + 1, c, bt =>
      match (pA[c.pc]? : Option (RAMInstr rA)) with
      | none => pure .fault
      | some (.query ptr len out outLen) =>
          pure (.query (queriesBefore pA c.pc) ptr len out outLen c bt)
      | some (.halt ptr len) => pure (.halt ptr len c bt)
      | some (.macro _ _ _ _ _) => pure .fault
      | some (.rand d s) =>
          if c.time + 1 ≤ maxTime then do
            let v ← (query (spec := unifSpec) (c.data.regs s) :
              OracleComp unifSpec (Fin (c.data.regs s + 1)))
            if Fits w v.val then
              advRunUntilYield w pA maxTime fuel
                ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ bt
            else pure .fault
          else pure .fault
      | some ins =>
          if c.time + 1 ≤ maxTime then
            match advDetStep w ins c with
            | some (c', sT) => advRunUntilYield w pA maxTime fuel c' (bt ∪ sT)
            | none => pure .fault
          else pure .fault

/-- Step-inductive safety for a single burst of `pA`: no fault, every `.load`/`.store` targets
Bank 0 (`< addrBound`), and reaches `.query` or `.halt` within `fuel` steps and `maxTime`. -/
@[expose] def AdvBurstSafe {rA : Nat} (addrBound w : Nat) (pA : RAMProgram rA) (maxTime : Nat) :
    Nat → RAMCfg rA → Prop
  | 0, _ => False
  | fuel + 1, c =>
      c.time ≤ maxTime ∧
      match (pA[c.pc]? : Option (RAMInstr rA)) with
      | none => False
      | some (.query _ _ _ _) => True
      | some (.halt _ _) => True
      | some (.macro _ _ _ _ _) => False
      | some (.rand d s) =>
          c.time + 1 ≤ maxTime ∧
          ∀ v : Fin (c.data.regs s + 1), Fits w v.val ∧
            AdvBurstSafe addrBound w pA maxTime fuel
              ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩
      | some ins =>
          c.time + 1 ≤ maxTime ∧
          match advDetStep w ins c with
          | some (c', sT) =>
              (∀ a ∈ sT, a < addrBound) ∧ AdvBurstSafe addrBound w pA maxTime fuel c'
          | none => False

/-- State embedding invariant between Bank-0 adversary `cA` and host `cH`. -/
structure AdvStateRel {rA : Nat} (addrBound : Nat)
    (cA : RAMCfg rA) (cH : RAMCfg (16 + rA)) : Prop where
  regs_eq : ∀ i : Fin rA, cH.data.regs (shiftReg i) = cA.data.regs i
  mem_eq : ∀ a, a < addrBound → cH.data.mem a = cA.data.mem a

/-- Merge VM registers (`< 16`) from `regsH` with adversary registers (`≥ 16`) from `regsA`. -/
@[expose] def mergeRegs {rA : Nat} (regsH : Fin (16 + rA) → Nat) (regsA : Fin rA → Nat) :
    Fin (16 + rA) → Nat :=
  fun j => if h : j.val < 16 then regsH j else regsA ⟨j.val - 16, by omega⟩

/-- Merge Bank-0 memory (`< addrBound`) from `memA` with VM memory (`≥ addrBound`) from `memH`. -/
@[expose] def mergeMem (addrBound : Nat) (memH memA : Nat → Nat) : Nat → Nat :=
  fun a => if a < addrBound then memA a else memH a

/-- Memory update performed by `queryStub`. -/
@[expose] def writeQuerySlots (vmBase siteId qPtr qLen outPtr outLenVal : Nat)
    (mem : Nat → Nat) : Nat → Nat :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update mem (slotAdvSite vmBase) siteId)
    (slotQPtr vmBase) qPtr) (slotQLen vmBase) qLen) (slotOutPtr vmBase) outPtr)
    (slotOutLen vmBase) outLenVal

/-- Memory update performed by `haltStub`. -/
@[expose] def writeHaltSlots (vmBase qPtr qLen : Nat) (mem : Nat → Nat) : Nat → Nat :=
  Function.update (Function.update (Function.update mem (slotAdvSite vmBase) 0)
    (slotQPtr vmBase) qPtr) (slotQLen vmBase) qLen

/-- Deterministic host configuration produced when `advBody` yields `y : AdvYield rA`
from starting pair `(cA0, cH0)`. -/
@[expose] def embedYieldCfg {rA : Nat} (vmBase vmHandlerPC addrBound : Nat)
    (cA0 : RAMCfg rA) (cH0 : RAMCfg (16 + rA)) : AdvYield rA → Option (RAMCfg (16 + rA))
  | .query siteIdx ptr len out outLen cA' bt =>
      let regsPre := mergeRegs cH0.data.regs cA'.data.regs
      let memPre := mergeMem addrBound cH0.data.mem cA'.data.mem
      some ⟨vmHandlerPC,
        ⟨Function.update (Function.update regsPre regTmp0 (slotOutLen vmBase)) regTmp1 (siteIdx + 1),
         writeQuerySlots vmBase (siteIdx + 1) (cA'.data.regs ptr) (cA'.data.regs len)
           (cA'.data.regs out) (cA'.data.regs outLen) memPre⟩,
        cH0.time + (cA'.time - cA0.time) + 12, cH0.queries,
        cH0.touched ∪ bt ∪ controlSlots vmBase⟩
  | .halt ptr len cA' bt =>
      let regsPre := mergeRegs cH0.data.regs cA'.data.regs
      let memPre := mergeMem addrBound cH0.data.mem cA'.data.mem
      some ⟨vmHandlerPC,
        ⟨Function.update (Function.update regsPre regTmp0 (slotQLen vmBase)) regTmp1 0,
         writeHaltSlots vmBase (cA'.data.regs ptr) (cA'.data.regs len) memPre⟩,
        cH0.time + (cA'.time - cA0.time) + 8, cH0.queries,
        cH0.touched ∪ bt ∪ haltSlots vmBase⟩
  | .fault => none

private theorem advDetStep_props {rA w : Nat} {ins : RAMInstr rA} {c c' : RAMCfg rA}
    {sT : Finset Nat} (h : advDetStep w ins c = some (c', sT)) :
    c'.time = c.time + 1 ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∪ sT := by
  cases ins with
  | const d v =>
      simp only [advDetStep] at h; split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | copy d s =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | bin f d i j =>
      simp only [advDetStep] at h; split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | load d a =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [Finset.union_singleton]
  | store a s =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [Finset.union_singleton]
  | jump t =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | branch cnd t =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | _ => simp [advDetStep] at h

private theorem advDetStep_eq_ramStep {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {rA w maxTime : Nat} {pA : RAMProgram rA} {c : RAMCfg rA} {ins : RAMInstr rA}
    (hp : pA[c.pc]? = some ins)
    (hnd : (∀ p l o n, ins ≠ .query p l o n) ∧ (∀ p l, ins ≠ .halt p l) ∧
           (∀ m p l o n, ins ≠ .macro m p l o n) ∧ (∀ d s, ins ≠ .rand d s)) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime pA c =
      if c.time + 1 ≤ maxTime then
        match advDetStep w ins c with
        | some (c', _) => pure (.next c')
        | none => pure .fault
      else pure .fault := by
  cases ins with
  | query p l o n => exact absurd rfl (hnd.1 p l o n)
  | halt p l => exact absurd rfl (hnd.2.1 p l)
  | «macro» m p l o n => exact absurd rfl (hnd.2.2.1 m p l o n)
  | rand d s => exact absurd rfl (hnd.2.2.2 d s)
  | const d v =>
      simp only [ramStepWithin, hp, ramInstrPreCost, ramStep, advDetStep]
      by_cases h1 : c.time + 1 ≤ maxTime <;> by_cases h2 : Fits w v <;> simp [h1, h2]
  | copy d s =>
      simp only [ramStepWithin, hp, ramInstrPreCost, ramStep, advDetStep]
      by_cases h1 : c.time + 1 ≤ maxTime <;> simp [h1]
  | bin f d i j =>
      simp only [ramStepWithin, hp, ramInstrPreCost, ramStep, advDetStep]
      by_cases h1 : c.time + 1 ≤ maxTime <;>
        by_cases h2 : Fits w (f.eval (c.data.regs i) (c.data.regs j)) <;> simp [h1, h2]
  | load d a =>
      simp only [ramStepWithin, hp, ramInstrPreCost, ramStep, advDetStep]
      by_cases h1 : c.time + 1 ≤ maxTime <;> simp [h1]
  | store a s =>
      simp only [ramStepWithin, hp, ramInstrPreCost, ramStep, advDetStep]
      by_cases h1 : c.time + 1 ≤ maxTime <;> simp [h1]
  | jump t =>
      simp only [ramStepWithin, hp, ramInstrPreCost, ramStep, advDetStep]
      by_cases h1 : c.time + 1 ≤ maxTime <;> simp [h1]
  | branch cnd t =>
      simp only [ramStepWithin, hp, ramInstrPreCost, ramStep, advDetStep]
      by_cases h1 : c.time + 1 ≤ maxTime
      · simp only [h1, ↓reduceIte, pure_bind]
        cases cnd <;> simp [condEval]
      · simp [h1]

private theorem advRunUntilYield_bt {rA : Nat} (w : Nat) (pA : RAMProgram rA) (maxTime : Nat) :
    ∀ (fuel : Nat) (c : RAMCfg rA) (bt : Finset Nat),
      advRunUntilYield w pA maxTime fuel c bt =
        (AdvYield.addTouched bt) <$> advRunUntilYield w pA maxTime fuel c ∅ := by
  intro fuel
  induction fuel with
  | zero => intro c bt; simp [advRunUntilYield, AdvYield.addTouched]
  | succ fuel ih =>
      intro c bt
      simp only [advRunUntilYield]
      cases hget : (pA[c.pc]? : Option (RAMInstr rA)) with
      | none => simp [AdvYield.addTouched]
      | some ins =>
          cases ins with
          | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [AdvYield.addTouched]
          | rand d s =>
              by_cases h : c.time + 1 ≤ maxTime
              · simp only [h, ↓reduceIte, map_bind]
                congr 1; funext v
                by_cases hv : Fits w v.val
                · simp only [hv, ↓reduceIte]; exact ih _ bt
                · simp [hv, AdvYield.addTouched]
              · simp [h, AdvYield.addTouched]
          | _ =>
              by_cases h : c.time + 1 ≤ maxTime
              · simp only [h, ↓reduceIte]
                cases hdet : advDetStep w _ c with
                | none => simp [AdvYield.addTouched]
                | some p =>
                    rcases p with ⟨c', sT⟩
                    dsimp only
                    rw [ih c' (bt ∪ sT), ih c' (∅ ∪ sT)]
                    simp only [map_eq_bind_pure_comp, bind_assoc]
                    congr 1; funext y
                    cases y <;> simp [AdvYield.addTouched, Finset.union_assoc]
              · simp [h, AdvYield.addTouched]

private theorem support_simulateQ_ramLiftCoins {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp unifSpec α) {y : α} (hy : y ∈ support (simulateQ (ramLiftCoins spec) oa)) :
    y ∈ support oa := by
  induction oa with
  | pure a => simpa using hy
  | queryBind u f ih =>
      have h1 : simulateQ (ramLiftCoins spec) (.queryBind u f) =
          (query (spec := unifSpec + spec) (.inl u)) >>= fun v =>
            simulateQ (ramLiftCoins spec) (f v) := rfl
      rw [h1, mem_support_bind_iff] at hy
      rcases hy with ⟨v, _, hv⟩
      have h2 : (.queryBind u f : OracleComp unifSpec α) = (query u) >>= f := rfl
      rw [h2, mem_support_bind_iff]
      exact ⟨v, by simp [], ih v hv⟩

/-- Every yielded configuration from `advRunUntilYield` under `AdvBurstSafe` is non-faulting,
has monotone time/queries, and touches only Bank-0 cells `< addrBound` inside `cA'.touched`. -/
theorem advRunUntilYield_post {rA : Nat} {addrBound w : Nat} {pA : RAMProgram rA} {maxTime : Nat} :
    ∀ {fuel : Nat} {cA : RAMCfg rA} {bt : Finset Nat},
      AdvBurstSafe addrBound w pA maxTime fuel cA →
      (∀ a ∈ bt, a < addrBound) → bt ⊆ cA.touched →
      ∀ y ∈ support (advRunUntilYield w pA maxTime fuel cA bt),
        match y with
        | .fault => False
        | .query siteIdx ptr len out outLen cA' bt' =>
            pA[cA'.pc]? = some (.query ptr len out outLen) ∧
            siteIdx = queriesBefore pA cA'.pc ∧
            cA.time ≤ cA'.time ∧ cA'.time ≤ maxTime ∧ cA'.queries = cA.queries ∧
            (∀ a ∈ bt', a < addrBound) ∧ bt' ⊆ cA'.touched
        | .halt ptr len cA' bt' =>
            pA[cA'.pc]? = some (.halt ptr len) ∧
            cA.time ≤ cA'.time ∧ cA'.time ≤ maxTime ∧ cA'.queries = cA.queries ∧
            (∀ a ∈ bt', a < addrBound) ∧ bt' ⊆ cA'.touched := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact False.elim h
  | succ fuel ih =>
      intro cA bt ⟨htle, hbody⟩ hbt hsub y hy
      simp only [advRunUntilYield] at hy
      cases hget : (pA[cA.pc]? : Option (RAMInstr rA)) with
      | none => rw [hget] at hbody; exact False.elim hbody
      | some ins =>
          rw [hget] at hbody hy
          cases ins with
          | query ptr len out outLen =>
              simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
              exact ⟨hget, rfl, Nat.le_refl _, htle, rfl, hbt, hsub⟩
          | halt ptr len =>
              simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
              exact ⟨hget, Nat.le_refl _, htle, rfl, hbt, hsub⟩
          | «macro» _ _ _ _ _ => exact False.elim hbody
          | rand d s =>
              rcases hbody with ⟨ht1, hnext⟩
              simp only [ht1, ↓reduceIte, mem_support_bind_iff] at hy
              rcases hy with ⟨v, _, hy'⟩
              have ⟨hfv, hn⟩ := hnext v
              simp only [hfv, ↓reduceIte] at hy'
              have hres := ih hn hbt hsub y hy'
              cases y <;> [exact ⟨hres.1, hres.2.1, by simp at hres; omega, hres.2.2.2.1,
                hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩;
                exact ⟨hres.1, by simp at hres; omega, hres.2.2.1, hres.2.2.2.1,
                  hres.2.2.2.2.1, hres.2.2.2.2.2⟩; exact hres]
          | _ =>
              rcases hbody with ⟨ht1, hdet_ok⟩
              simp only [ht1, ↓reduceIte] at hy
              cases hdet : advDetStep w _ cA with
              | none => rw [hdet] at hdet_ok; exact False.elim hdet_ok
              | some p =>
                  rcases p with ⟨c', sT⟩
                  rw [hdet] at hdet_ok hy
                  rcases hdet_ok with ⟨hsT, hn⟩
                  obtain ⟨ht', hq', htch'⟩ := advDetStep_props hdet
                  have hbt' : ∀ a ∈ bt ∪ sT, a < addrBound := by
                    intro a ha; rcases Finset.mem_union.mp ha with ha' | ha'
                    exacts [hbt a ha', hsT a ha']
                  have hsub' : bt ∪ sT ⊆ c'.touched := by
                    rw [htch']; exact Finset.union_subset_union_left hsub
                  have hres := ih hn hbt' hsub' y hy
                  cases y <;> [exact ⟨hres.1, hres.2.1, by omega, hres.2.2.2.1,
                    by rw [hres.2.2.2.2.1, hq'], hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩;
                    exact ⟨hres.1, by omega, hres.2.2.1, by rw [hres.2.2.2.1, hq'],
                      hres.2.2.2.2.1, hres.2.2.2.2.2⟩; exact hres]

private theorem advRunUntilYield_time_mono {rA : Nat} (w : Nat) (pA : RAMProgram rA) (maxTime : Nat) :
    ∀ (f : Nat) (c : RAMCfg rA) (b : Finset Nat) (y : AdvYield rA),
      y ∈ support (advRunUntilYield w pA maxTime f c b) →
      match y with | .query _ _ _ _ _ c' _ => c.time ≤ c'.time
                   | .halt _ _ c' _ => c.time ≤ c'.time | .fault => True := by
  intro f
  induction f with
  | zero => intro _ _ y hy; simp [advRunUntilYield] at hy; subst hy; trivial
  | succ f ihf =>
      intro c b y hy
      simp only [advRunUntilYield] at hy
      cases hget : (pA[c.pc]? : Option (RAMInstr rA)) with
      | none => simp [hget] at hy; subst hy; trivial
      | some ins =>
          rw [hget] at hy
          cases ins with
          | query _ _ _ _ | halt _ _ => simp at hy; subst hy; exact Nat.le_refl _
          | «macro» _ _ _ _ _ => simp at hy; subst hy; trivial
          | rand d s =>
              by_cases h : c.time + 1 ≤ maxTime
              · simp only [h, ↓reduceIte, mem_support_bind_iff] at hy
                rcases hy with ⟨v, _, hy'⟩
                by_cases hv : Fits w v.val
                · simp only [hv, ↓reduceIte] at hy'
                  have := ihf _ _ y hy'; cases y <;> simp at this ⊢ <;> omega
                · simp [hv] at hy'; subst hy'; trivial
              · simp [h] at hy; subst hy; trivial
          | _ =>
              by_cases h : c.time + 1 ≤ maxTime
              · simp only [h, ↓reduceIte] at hy
                cases hdet : advDetStep w _ c with
                | none => rw [hdet] at hy; simp at hy; subst hy; trivial
                | some p =>
                    rcases p with ⟨c', sT⟩
                    rw [hdet] at hy
                    have ⟨ht', _, _⟩ := advDetStep_props hdet
                    have := ihf c' (b ∪ sT) y hy
                    cases y <;> simp at this ⊢ <;> omega
              · simp [h] at hy; subst hy; trivial

/-- Exact adversary-side decomposition: running `pA` via `ramRunWithin` for any oracle `G`
equals running the pure-`unifSpec` burst `advRunUntilYield` (lifted by `ramLiftCoins G`) and
continuing `ramRunWithin` at the yielded `.query` or `.halt` configuration. -/
theorem ramRunWithin_eq_advRunUntilYield {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} (w : Nat) (pA : RAMProgram rA) (maxTime : Nat) :
    ∀ (fuel : Nat) (cA : RAMCfg rA) (bt : Finset Nat),
      ramRunWithin (spec := G) w RAMMacros.none pA maxTime fuel cA =
        (simulateQ (ramLiftCoins G) (advRunUntilYield w pA maxTime fuel cA bt)) >>= fun y =>
          match y with
          | .query _ _ _ _ _ cA' _ =>
              ramRunWithin (spec := G) w RAMMacros.none pA maxTime (fuel - (cA'.time - cA.time)) cA'
          | .halt _ _ cA' _ =>
              ramRunWithin (spec := G) w RAMMacros.none pA maxTime (fuel - (cA'.time - cA.time)) cA'
          | .fault => pure none := by
  intro fuel
  induction fuel with
  | zero => intro cA bt; simp [ramRunWithin, advRunUntilYield]
  | succ fuel ih =>
      intro cA bt
      have hstep_congr : ∀ (c1 : RAMCfg rA) (bt1 : Finset Nat), c1.time = cA.time + 1 →
          ramRunWithin (spec := G) w RAMMacros.none pA maxTime fuel c1 =
            (simulateQ (ramLiftCoins G) (advRunUntilYield w pA maxTime fuel c1 bt1)) >>= fun y =>
              match y with
              | .query _ _ _ _ _ cA' _ =>
                  ramRunWithin (spec := G) w RAMMacros.none pA maxTime
                    (fuel + 1 - (cA'.time - cA.time)) cA'
              | .halt _ _ cA' _ =>
                  ramRunWithin (spec := G) w RAMMacros.none pA maxTime
                    (fuel + 1 - (cA'.time - cA.time)) cA'
              | .fault => pure none := by
        intro c1 bt1 ht1
        rw [ih c1 bt1]
        refine bind_congr_of_forall_mem_support _ fun y hy => ?_
        have hle := advRunUntilYield_time_mono w pA maxTime fuel c1 bt1 y
          (support_simulateQ_ramLiftCoins _ hy)
        cases y with
        | fault => rfl
        | query _ _ _ _ _ cA' _ =>
            dsimp only
            have : fuel - (cA'.time - c1.time) = fuel + 1 - (cA'.time - cA.time) := by omega
            rw [this]
        | halt _ _ cA' _ =>
            dsimp only
            have : fuel - (cA'.time - c1.time) = fuel + 1 - (cA'.time - cA.time) := by omega
            rw [this]
      simp only [ramRunWithin, advRunUntilYield]
      cases hget : (pA[cA.pc]? : Option (RAMInstr rA)) with
      | none => simp [ramStepWithin, hget]
      | some ins =>
          cases ins with
          | query _ _ _ _ | halt _ _ =>
              simp only [simulateQ_pure, pure_bind, Nat.sub_self, Nat.sub_zero]
              simp [ramRunWithin]
          | «macro» _ _ _ _ _ =>
              simp only [simulateQ_pure, pure_bind, ramStepWithin, hget, ramStep, RAMMacros.none]
              split_ifs <;> simp
          | rand d s =>
              simp only [ramStepWithin, hget, ramInstrPreCost, ramStep]
              by_cases h1 : cA.time + 1 ≤ maxTime
              · simp only [h1, ↓reduceIte, simulateQ_bind, bind_assoc]
                congr 1; funext v
                by_cases h2 : Fits w v.val
                · simp only [h2, h1, ↓reduceIte, pure_bind]; exact hstep_congr _ bt rfl
                · simp [h2]
              · simp [h1]
          | _ =>
              have hdet := advDetStep_eq_ramStep (spec := G) (w := w) (maxTime := maxTime) hget
                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h),
                 (fun _ _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              rw [hdet]
              by_cases h1 : cA.time + 1 ≤ maxTime
              · simp only [h1, ↓reduceIte]
                cases hd : advDetStep w _ cA with
                | none => simp
                | some p =>
                    rcases p with ⟨c1, sT⟩
                    simp only [pure_bind]
                    exact hstep_congr c1 (bt ∪ sT) (advDetStep_props hd).1
              · simp [h1]

/-- Any `ramRunHaltsAt` certificate on Bank 0 (`< addrBound`) implies `AdvBurstSafe` AND
preserves `ramRunHaltsAt` at every yielded `.query`/`.halt` configuration. -/
theorem ramRunHaltsAt_advBurstSafe {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} {addrBound w maxTime Q S : Nat} {pA : RAMProgram rA}
    {ansBudget : G.Domain → Nat} {post : List Bool → RAMSnapshot rA → Prop} :
    ∀ {fuel : Nat} {cA : RAMCfg rA} {bt : Finset Nat},
      ramRunHaltsAt G w pA maxTime Q S ansBudget (fun s => ∀ a ∈ s, a < addrBound) post fuel cA →
      AdvBurstSafe addrBound w pA maxTime fuel cA ∧
      ∀ y ∈ support (advRunUntilYield w pA maxTime fuel cA bt),
        match y with
        | .fault => False
        | .query _ _ _ _ _ cA' _ =>
            ramRunHaltsAt G w pA maxTime Q S ansBudget (fun s => ∀ a ∈ s, a < addrBound) post
              (fuel - (cA'.time - cA.time)) cA'
        | .halt _ _ cA' _ =>
            ramRunHaltsAt G w pA maxTime Q S ansBudget (fun s => ∀ a ∈ s, a < addrBound) post
              (fuel - (cA'.time - cA.time)) cA' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact False.elim h
  | succ fuel ih =>
      intro cA bt ⟨htle, hqle, hcard, hmemOK, hpreOK, hstep⟩
      have hpure_in : ∀ (st : RAMStep rA),
          ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA = pure st →
          st ∈ supportAnsAt (spec := G) ansBudget
            (ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA) := by
        intro st hst; rw [hst]; simp [supportAnsAt]
      have hstep_lift : ∀ (c1 : RAMCfg rA) (bt1 : Finset Nat), c1.time = cA.time + 1 →
          ramRunHaltsAt G w pA maxTime Q S ansBudget (fun s => ∀ a ∈ s, a < addrBound) post fuel c1 →
          AdvBurstSafe addrBound w pA maxTime fuel c1 ∧
          ∀ y ∈ support (advRunUntilYield w pA maxTime fuel c1 bt1),
            match y with
            | .fault => False
            | .query _ _ _ _ _ cA' _ =>
                ramRunHaltsAt G w pA maxTime Q S ansBudget (fun s => ∀ a ∈ s, a < addrBound) post
                  (fuel + 1 - (cA'.time - cA.time)) cA'
            | .halt _ _ cA' _ =>
                ramRunHaltsAt G w pA maxTime Q S ansBudget (fun s => ∀ a ∈ s, a < addrBound) post
                  (fuel + 1 - (cA'.time - cA.time)) cA' := by
        intro c1 bt1 ht1 hH1
        obtain ⟨hs1, hy1⟩ := ih (bt := bt1) hH1
        refine ⟨hs1, fun y hy => ?_⟩
        have hle := advRunUntilYield_time_mono w pA maxTime fuel c1 bt1 y hy
        have hr1 := hy1 y hy
        cases y with
        | fault => exact hr1
        | query _ _ _ _ _ cA' _ =>
            have hfeq : fuel - (cA'.time - c1.time) = fuel + 1 - (cA'.time - cA.time) := by omega
            simpa only [← hfeq] using hr1
        | halt _ _ cA' _ =>
            have hfeq : fuel - (cA'.time - c1.time) = fuel + 1 - (cA'.time - cA.time) := by omega
            simpa only [← hfeq] using hr1
      cases hget : (pA[cA.pc]? : Option (RAMInstr rA)) with
      | none => exact False.elim (hstep .fault (hpure_in .fault (by simp [ramStepWithin, hget])))
      | some ins =>
          cases ins with
          | query _ _ _ _ | halt _ _ =>
              refine ⟨⟨htle, by simp [hget]⟩, fun y hy => ?_⟩
              simp [advRunUntilYield, hget] at hy; subst hy
              simp only [Nat.sub_self, Nat.sub_zero]
              exact ⟨htle, hqle, hcard, hmemOK, hpreOK, hstep⟩
          | «macro» _ _ _ _ _ =>
              have hflt : ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA = pure .fault := by
                simp only [ramStepWithin, hget, ramStep, RAMMacros.none]; split_ifs <;> simp
              exact False.elim (hstep .fault (hpure_in .fault hflt))
          | rand d s =>
              have ht1 : cA.time + 1 ≤ maxTime := by
                by_contra h
                exact hstep .fault (hpure_in .fault (by simp [ramStepWithin, hget, ramInstrPreCost, h]))
              have hv_all : ∀ v : Fin (cA.data.regs s + 1), Fits w v.val ∧
                  ramRunHaltsAt G w pA maxTime Q S ansBudget (fun s => ∀ a ∈ s, a < addrBound) post
                    fuel ⟨cA.pc + 1, cA.data.set d v.val, cA.time + 1, cA.queries, cA.touched⟩ := by
                intro v
                have hmem_st : (if Fits w v.val then
                      RAMStep.next ⟨cA.pc + 1, cA.data.set d v.val, cA.time + 1, cA.queries, cA.touched⟩
                    else .fault) ∈ supportAnsAt (spec := G) ansBudget
                      (ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA) := by
                  simp only [supportAnsAt, ramStepWithin, hget, ramInstrPreCost, ht1, ↓reduceIte,
                    ramStep, bind_assoc, simulateQ_bind, 
                    mem_support_bind_iff]
                  refine ⟨v, by simp [simulateQ_query, restrictAnsAt], ?_⟩
                  by_cases hv : Fits w v.val <;> simp [hv, ht1]
                have hs_v := hstep _ hmem_st
                by_cases hv : Fits w v.val
                · simp only [hv, ↓reduceIte] at hs_v; exact ⟨hv, hs_v⟩
                · simp only [hv, ↓reduceIte] at hs_v
              refine ⟨⟨htle, ?_⟩, ?_⟩
              · simp only [hget, ht1, true_and]
                intro v; exact ⟨(hv_all v).1, (hstep_lift _ bt rfl (hv_all v).2).1⟩
              · intro y hy
                simp only [advRunUntilYield, hget, ht1, ↓reduceIte, mem_support_bind_iff] at hy
                rcases hy with ⟨v, _, hy'⟩
                simp only [(hv_all v).1, ↓reduceIte] at hy'
                exact (hstep_lift _ bt rfl (hv_all v).2).2 y hy'
          | _ =>
              have hdet := advDetStep_eq_ramStep (spec := G) (w := w) (maxTime := maxTime) hget
                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h),
                 (fun _ _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              have ht1 : cA.time + 1 ≤ maxTime := by
                by_contra h; exact hstep .fault (hpure_in .fault (by rw [hdet]; simp [h]))
              cases hd : advDetStep w _ cA with
              | none =>
                  have hflt : ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA = pure .fault := by
                    rw [hdet]; simp only [ht1, ↓reduceIte]; rw [hd]
                  exact False.elim (hstep .fault (hpure_in .fault hflt))
              | some p =>
                  rcases p with ⟨c1, sT⟩
                  have hnxt : ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA = pure (.next c1) := by
                    rw [hdet]; simp only [ht1, ↓reduceIte]; rw [hd]
                  have hH1 := hstep (.next c1) (hpure_in (.next c1) hnxt)
                  have ⟨ht', _, htch'⟩ := advDetStep_props hd
                  have hsT : ∀ a ∈ sT, a < addrBound := by
                    intro a ha
                    cases fuel with
                    | zero => exact False.elim hH1
                    | succ _ => exact hH1.2.2.2.1 a (by rw [htch']; exact Finset.mem_union_right _ ha)
                  obtain ⟨hs1, hy1⟩ := hstep_lift c1 (bt ∪ sT) ht' hH1
                  refine ⟨⟨htle, ?_⟩, ?_⟩
                  · simp only [hget, ht1, true_and]; rw [hd]; exact ⟨hsT, hs1⟩
                  · intro y hy
                    simp only [advRunUntilYield, hget, ht1, ↓reduceIte] at hy
                    rw [hd] at hy
                    exact hy1 y hy

section HostSimProof

variable {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

private theorem advDetStep_host_sim {rA w : Nat} {vmBase vmHandlerPC advBase addrBound T_H : Nat}
    {pA : RAMProgram rA} {pH : RAMProgram (16 + rA)} {cA cA1 : RAMCfg rA} {cH : RAMCfg (16 + rA)}
    {ins : RAMInstr rA} {sT : Finset Nat}
    (hget : pA[cA.pc]? = some ins)
    (hB_ins : BlockAt pH (pcMap pA advBase cA.pc) (translateInstr vmBase vmHandlerPC advBase pA cA.pc ins))
    (hRel : AdvStateRel addrBound cA cH) (hpc : cH.pc = pcMap pA advBase cA.pc)
    (hT : cH.time + 1 ≤ T_H)
    (hdet : advDetStep w ins cA = some (cA1, sT)) (hsT : ∀ a ∈ sT, a < addrBound) :
    ∃ cH1 : RAMCfg (16 + rA),
      ramStepWithin (spec := W) w RAMMacros.none T_H pH cH = pure (.next cH1) ∧
      AdvStateRel addrBound cA1 cH1 ∧
      cH1.pc = pcMap pA advBase cA1.pc ∧
      cH1.time = cH.time + 1 ∧
      (∀ j : Fin (16 + rA), j.val < 16 → cH1.data.regs j = cH.data.regs j) ∧
      (∀ a, addrBound ≤ a → cH1.data.mem a = cH.data.mem a) ∧
      cH1.queries = cH.queries ∧ cH1.touched = cH.touched ∪ sT := by
  have hlt : cA.pc < pA.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  have hpc_succ : ∀ (hspan : instrSpan ins = 1), cH.pc + 1 = pcMap pA advBase (cA.pc + 1) := by
    intro hspan
    have hget' : pA[cA.pc] = ins := by
      rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
    simp only [hpc, pcMap, pcOff_succ pA hlt, hget', hspan]; omega
  cases ins with
  | const d v =>
      simp only [advDetStep] at hdet; split_ifs at hdet with hfv
      simp only [Option.some.injEq, Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, rfl⟩
      have hpH : pH[cH.pc]? = some (.const (shiftReg d) v) := by
        have h := hB_ins.singleton; rwa [← hpc] at h
      refine ⟨adv cH (cH.data.set (shiftReg d) v) cH.touched,
        ramStepWithin_det hpH (by simp [ramInstrPreCost]; omega)
          (ramStep_const w RAMMacros.none pH cH (shiftReg d) v hpH hfv) (by simp; omega),
        ⟨fun i => by
          by_cases hi : i = d
          · subst hi; simp [adv, RAMData.set]
          · simp [adv, RAMData.set, Function.update_of_ne (fun h => hi (shiftReg_injective h)),
              Function.update_of_ne hi, hRel.regs_eq], hRel.mem_eq⟩,
        hpc_succ rfl, rfl,
        fun j hj => by
          have hne : j ≠ shiftReg d := fun h => by
            have := congrArg Fin.val h; simp [shiftReg] at this; omega
          simp [adv, RAMData.set, hne],
        fun _ _ => rfl, rfl, by simp⟩
  | copy d s =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, rfl⟩
      have hpH : pH[cH.pc]? = some (.copy (shiftReg d) (shiftReg s)) := by
        have h := hB_ins.singleton; rwa [← hpc] at h
      refine ⟨adv cH (cH.data.set (shiftReg d) (cH.data.regs (shiftReg s))) cH.touched,
        ramStepWithin_det hpH (by simp [ramInstrPreCost]; omega)
          (ramStep_copy w RAMMacros.none pH cH (shiftReg d) (shiftReg s) hpH) (by simp; omega),
        ⟨fun i => by
          by_cases hi : i = d
          · subst hi; simp [adv, RAMData.set, hRel.regs_eq]
          · simp [adv, RAMData.set, Function.update_of_ne (fun h => hi (shiftReg_injective h)),
              Function.update_of_ne hi, hRel.regs_eq], hRel.mem_eq⟩,
        hpc_succ rfl, rfl,
        fun j hj => by
          have hne : j ≠ shiftReg d := fun h => by
            have := congrArg Fin.val h; simp [shiftReg] at this; omega
          simp [adv, RAMData.set, hne],
        fun _ _ => rfl, rfl, by simp⟩
  | bin f d i j =>
      simp only [advDetStep] at hdet; split_ifs at hdet with hfv
      simp only [Option.some.injEq, Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, rfl⟩
      have hpH : pH[cH.pc]? = some (.bin f (shiftReg d) (shiftReg i) (shiftReg j)) := by
        have h := hB_ins.singleton; rwa [← hpc] at h
      have hfvH : Fits w (f.eval (cH.data.regs (shiftReg i)) (cH.data.regs (shiftReg j))) := by
        rw [hRel.regs_eq i, hRel.regs_eq j]; exact hfv
      refine ⟨adv cH (cH.data.set (shiftReg d)
          (f.eval (cH.data.regs (shiftReg i)) (cH.data.regs (shiftReg j)))) cH.touched,
        ramStepWithin_det hpH (by simp [ramInstrPreCost]; omega)
          (ramStep_bin w RAMMacros.none pH cH f (shiftReg d) (shiftReg i) (shiftReg j) hpH hfvH)
          (by simp; omega),
        ⟨fun k => by
          by_cases hk : k = d
          · subst hk; simp [adv, RAMData.set, hRel.regs_eq]
          · simp [adv, RAMData.set, Function.update_of_ne (fun h => hk (shiftReg_injective h)),
              Function.update_of_ne hk, hRel.regs_eq], hRel.mem_eq⟩,
        hpc_succ rfl, rfl,
        fun k hk => by
          have hne : k ≠ shiftReg d := fun h => by
            have := congrArg Fin.val h; simp [shiftReg] at this; omega
          simp [adv, RAMData.set, hne],
        fun _ _ => rfl, rfl, by simp⟩
  | load d a =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, rfl⟩
      have haddr : cA.data.regs a < addrBound := hsT _ (Finset.mem_singleton_self _)
      have hpH : pH[cH.pc]? = some (.load (shiftReg d) (shiftReg a)) := by
        have h := hB_ins.singleton; rwa [← hpc] at h
      refine ⟨adv cH (cH.data.set (shiftReg d) (cH.data.mem (cH.data.regs (shiftReg a))))
          (insert (cH.data.regs (shiftReg a)) cH.touched),
        ramStepWithin_det hpH (by simp [ramInstrPreCost]; omega)
          (ramStep_load w RAMMacros.none pH cH (shiftReg d) (shiftReg a) hpH) (by simp; omega),
        ⟨fun k => by
          by_cases hk : k = d
          · subst hk; simp [adv, RAMData.set, hRel.regs_eq a, hRel.mem_eq _ haddr]
          · simp [adv, RAMData.set, Function.update_of_ne (fun h => hk (shiftReg_injective h)),
              Function.update_of_ne hk, hRel.regs_eq], hRel.mem_eq⟩,
        hpc_succ rfl, rfl,
        fun k hk => by
          have hne : k ≠ shiftReg d := fun h => by
            have := congrArg Fin.val h; simp [shiftReg] at this; omega
          simp [adv, RAMData.set, hne],
        fun _ _ => rfl, rfl, by simp [adv, hRel.regs_eq a, Finset.union_singleton]⟩
  | store a s =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, rfl⟩
      have haddr : cA.data.regs a < addrBound := hsT _ (Finset.mem_singleton_self _)
      have hpH : pH[cH.pc]? = some (.store (shiftReg a) (shiftReg s)) := by
        have h := hB_ins.singleton; rwa [← hpc] at h
      refine ⟨adv cH ⟨cH.data.regs, Function.update cH.data.mem
          (cH.data.regs (shiftReg a)) (cH.data.regs (shiftReg s))⟩
          (insert (cH.data.regs (shiftReg a)) cH.touched),
        ramStepWithin_det hpH (by simp [ramInstrPreCost]; omega)
          (ramStep_store w RAMMacros.none pH cH (shiftReg a) (shiftReg s) hpH) (by simp; omega),
        ⟨hRel.regs_eq, fun x hx => by
          simp only [adv, hRel.regs_eq a, hRel.regs_eq s]
          by_cases hxa : x = cA.data.regs a <;> simp [hxa, hRel.mem_eq x hx]⟩,
        hpc_succ rfl, rfl, fun _ _ => rfl,
        fun x hx => by simp only [adv, hRel.regs_eq a]; exact Function.update_of_ne (by omega) _ _,
        rfl, by simp [adv, hRel.regs_eq a, Finset.union_singleton]⟩
  | jump t =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, rfl⟩
      have hpH : pH[cH.pc]? = some (.jump (pcMap pA advBase t)) := by
        have h := hB_ins.singleton; rwa [← hpc] at h
      refine ⟨goto cH (pcMap pA advBase t),
        ramStepWithin_det hpH (by simp [ramInstrPreCost]; omega)
          (ramStep_jump w RAMMacros.none pH cH _ hpH) (by simp; omega),
        ⟨hRel.regs_eq, hRel.mem_eq⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, by simp⟩
  | branch cnd t =>
      simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, rfl⟩
      let cndH : RAMCond (16 + rA) := match cnd with
        | .eq i j => .eq (shiftReg i) (shiftReg j)
        | .lt i j => .lt (shiftReg i) (shiftReg j)
      have hpH : pH[cH.pc]? = some (.branch cndH (pcMap pA advBase t)) := by
        cases cnd with
        | eq i j => have h := hB_ins.singleton; rwa [← hpc] at h
        | lt i j => have h := hB_ins.singleton; rwa [← hpc] at h
      have hcond : condHolds cH cndH = condEval cA cnd := by
        cases cnd with
        | eq i j => simp [cndH, condHolds, condEval, hRel.regs_eq i, hRel.regs_eq j]
        | lt i j => simp [cndH, condHolds, condEval, hRel.regs_eq i, hRel.regs_eq j]
      refine ⟨goto cH (if condHolds cH cndH then pcMap pA advBase t else cH.pc + 1),
        ramStepWithin_det hpH (by simp [ramInstrPreCost]; omega)
          (ramStep_branch w RAMMacros.none pH cH cndH _ hpH) (by simp; omega),
        ⟨hRel.regs_eq, hRel.mem_eq⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, by simp⟩
      simp only [goto, hcond]
      split_ifs
      · rfl
      · exact hpc_succ rfl
  | _ => simp [advDetStep] at hdet

private theorem queryStub_runIn {rA w : Nat} {vmBase vmHandlerPC o siteId : Nat}
    {ptr len out outLen : Fin rA} {pH : RAMProgram (16 + rA)}
    (hB : BlockAt pH o (queryStub vmBase vmHandlerPC siteId ptr len out outLen))
    (hHandler : ¬ InR o (o + 12) vmHandlerPC)
    (hVm : Fits w (vmBase + 8)) (hSite : Fits w siteId)
    {c : RAMCfg (16 + rA)} (hpc : c.pc = o) {T : Nat} (hT : c.time + 12 ≤ T) :
    runIn (spec := W) w RAMMacros.none pH o (o + 12) T c =
      pure (some ⟨vmHandlerPC,
        ⟨Function.update (Function.update c.data.regs regTmp0 (slotOutLen vmBase)) regTmp1 siteId,
         writeQuerySlots vmBase siteId
           (c.data.regs (shiftReg ptr)) (c.data.regs (shiftReg len))
           (c.data.regs (shiftReg out)) (c.data.regs (shiftReg outLen)) c.data.mem⟩,
        c.time + 12, c.queries, c.touched ∪ controlSlots vmBase⟩) := by
  have hget : ∀ i (hi : i < 12),
      pH[o + i]? = some (queryStub vmBase vmHandlerPC siteId ptr len out outLen)[i] :=
    fun i hi => hB.get hi
  have step_c : ∀ (k v : Nat) (c0 : RAMCfg (16 + rA)) (d : Fin (16 + rA)),
      k < 12 → c0.pc = o + k → c0.time + 1 ≤ T → Fits w v →
      pH[o + k]? = some (.const d v) →
      runIn (spec := W) w RAMMacros.none pH o (o + 12) T c0 =
        runIn (spec := W) w RAMMacros.none pH o (o + 12) T (adv c0 (c0.data.set d v) c0.touched) := by
    intro k v c0 d hk hpc0 ht0 hfv hp
    have hp' : pH[c0.pc]? = some (.const d v) := by rwa [hpc0]
    exact runIn_one_step (by simp [InR, hpc0]; omega) (by omega)
      (ramStepWithin_det (T := T) hp' (by simp [ramInstrPreCost]; omega)
        (ramStep_const w RAMMacros.none pH c0 d v hp' hfv) (by simp; omega)) (by simp)
  have step_s : ∀ (k : Nat) (c0 : RAMCfg (16 + rA)) (a s : Fin (16 + rA)),
      k < 12 → c0.pc = o + k → c0.time + 1 ≤ T →
      pH[o + k]? = some (.store a s) →
      runIn (spec := W) w RAMMacros.none pH o (o + 12) T c0 =
        runIn (spec := W) w RAMMacros.none pH o (o + 12) T
          (adv c0 ⟨c0.data.regs, Function.update c0.data.mem (c0.data.regs a) (c0.data.regs s)⟩
            (insert (c0.data.regs a) c0.touched)) := by
    intro k c0 a s hk hpc0 ht0 hp
    have hp' : pH[c0.pc]? = some (.store a s) := by rwa [hpc0]
    exact runIn_one_step (by simp [InR, hpc0]; omega) (by omega)
      (ramStepWithin_det (T := T) hp' (by simp [ramInstrPreCost]; omega)
        (ramStep_store w RAMMacros.none pH c0 a s hp') (by simp; omega)) (by simp)
  have hp11 : pH[o + 11]? = some (.jump vmHandlerPC) := by simpa [queryStub] using hget 11 (by omega)
  rw [step_c 0 (slotAdvSite vmBase) c regTmp0 (by omega) (by simpa using hpc) (by omega)
      (fits_of_le (show slotAdvSite vmBase ≤ vmBase + 8 by unfold slotAdvSite; omega) hVm) (hget 0 (by omega)),
    step_c 1 siteId _ regTmp1 (by omega) (by simp [hpc]) (by simp; omega) hSite (hget 1 (by omega)),
    step_s 2 _ regTmp0 regTmp1 (by omega) (by simp [hpc]) (by simp; omega) (hget 2 (by omega)),
    step_c 3 (slotQPtr vmBase) _ regTmp0 (by omega) (by simp [hpc]) (by simp; omega)
      (fits_of_le (show slotQPtr vmBase ≤ vmBase + 8 by unfold slotQPtr; omega) hVm) (hget 3 (by omega)),
    step_s 4 _ regTmp0 (shiftReg ptr) (by omega) (by simp [hpc]) (by simp; omega) (hget 4 (by omega)),
    step_c 5 (slotQLen vmBase) _ regTmp0 (by omega) (by simp [hpc]) (by simp; omega)
      (fits_of_le (show slotQLen vmBase ≤ vmBase + 8 by unfold slotQLen; omega) hVm) (hget 5 (by omega)),
    step_s 6 _ regTmp0 (shiftReg len) (by omega) (by simp [hpc]) (by simp; omega) (hget 6 (by omega)),
    step_c 7 (slotOutPtr vmBase) _ regTmp0 (by omega) (by simp [hpc]) (by simp; omega)
      (fits_of_le (show slotOutPtr vmBase ≤ vmBase + 8 by unfold slotOutPtr; omega) hVm) (hget 7 (by omega)),
    step_s 8 _ regTmp0 (shiftReg out) (by omega) (by simp [hpc]) (by simp; omega) (hget 8 (by omega)),
    step_c 9 (slotOutLen vmBase) _ regTmp0 (by omega) (by simp [hpc]) (by simp; omega)
      hVm (hget 9 (by omega)),
    step_s 10 _ regTmp0 (shiftReg outLen) (by omega) (by simp [hpc]) (by simp; omega) (hget 10 (by omega)),
    runIn_one_step (by simp [InR, hpc]; omega) (by simp; omega)
      (ramStepWithin_det (T := T) (by simp [hpc, Nat.add_assoc]; exact hp11)
        (by simp [ramInstrPreCost]; omega)
        (ramStep_jump w RAMMacros.none pH _ vmHandlerPC
          (by simp [hpc, Nat.add_assoc]; exact hp11))
        (by simp; omega)) (by simp),
    runIn_out _ _ _ _ _ _ _ (by simpa [goto] using hHandler)]
  have hregs :
      Function.update (Function.update (Function.update c.data.regs regTmp0 (slotAdvSite vmBase))
        regTmp1 siteId) regTmp0 (slotOutLen vmBase) =
      Function.update (Function.update c.data.regs regTmp0 (slotOutLen vmBase)) regTmp1 siteId := by
    funext j
    by_cases h1 : j = regTmp1
    · subst h1; simp [regTmp0_ne_regTmp1.symm]
    · by_cases h0 : j = regTmp0
      · subst h0; simp [regTmp0_ne_regTmp1]
      · simp [h1, h0]
  have htch :
      insert (slotOutLen vmBase) (insert (slotOutPtr vmBase) (insert (slotQLen vmBase)
        (insert (slotQPtr vmBase) (insert (slotAdvSite vmBase) c.touched)))) =
      c.touched ∪ controlSlots vmBase := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, controlSlots, Finset.mem_Ico,
      slotAdvSite, slotQPtr, slotQLen, slotOutPtr, slotOutLen]
    by_cases hx : x ∈ c.touched <;> simp [hx]; omega
  have htime : c.time + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = c.time + 12 := by omega
  simp only [adv, goto, RAMData.set, Function.update_self, Function.update_idem,
    Function.update_of_ne regTmp0_ne_regTmp1,
    Function.update_of_ne (shiftReg_ne_regTmp0 _),
    Function.update_of_ne (shiftReg_ne_regTmp1 _),
    hregs, htch, htime, writeQuerySlots]

private theorem haltStub_runIn {rA w : Nat} {vmBase vmHandlerPC o : Nat}
    {ptr len : Fin rA} {pH : RAMProgram (16 + rA)}
    (hB : BlockAt pH o (haltStub vmBase vmHandlerPC ptr len))
    (hHandler : ¬ InR o (o + 8) vmHandlerPC) (hVm : Fits w (vmBase + 8))
    {c : RAMCfg (16 + rA)} (hpc : c.pc = o) {T : Nat} (hT : c.time + 8 ≤ T) :
    runIn (spec := W) w RAMMacros.none pH o (o + 8) T c =
      pure (some ⟨vmHandlerPC,
        ⟨Function.update (Function.update c.data.regs regTmp0 (slotQLen vmBase)) regTmp1 0,
         writeHaltSlots vmBase (c.data.regs (shiftReg ptr)) (c.data.regs (shiftReg len)) c.data.mem⟩,
        c.time + 8, c.queries, c.touched ∪ haltSlots vmBase⟩) := by
  have hget : ∀ i (hi : i < 8), pH[o + i]? = some (haltStub vmBase vmHandlerPC ptr len)[i] :=
    fun i hi => hB.get hi
  have step_c : ∀ (k v : Nat) (c0 : RAMCfg (16 + rA)) (d : Fin (16 + rA)),
      k < 8 → c0.pc = o + k → c0.time + 1 ≤ T → Fits w v →
      pH[o + k]? = some (.const d v) →
      runIn (spec := W) w RAMMacros.none pH o (o + 8) T c0 =
        runIn (spec := W) w RAMMacros.none pH o (o + 8) T (adv c0 (c0.data.set d v) c0.touched) := by
    intro k v c0 d hk hpc0 ht0 hfv hp
    have hp' : pH[c0.pc]? = some (.const d v) := by rwa [hpc0]
    exact runIn_one_step (by simp [InR, hpc0]; omega) (by omega)
      (ramStepWithin_det (T := T) hp' (by simp [ramInstrPreCost]; omega)
        (ramStep_const w RAMMacros.none pH c0 d v hp' hfv) (by simp; omega)) (by simp)
  have step_s : ∀ (k : Nat) (c0 : RAMCfg (16 + rA)) (a s : Fin (16 + rA)),
      k < 8 → c0.pc = o + k → c0.time + 1 ≤ T →
      pH[o + k]? = some (.store a s) →
      runIn (spec := W) w RAMMacros.none pH o (o + 8) T c0 =
        runIn (spec := W) w RAMMacros.none pH o (o + 8) T
          (adv c0 ⟨c0.data.regs, Function.update c0.data.mem (c0.data.regs a) (c0.data.regs s)⟩
            (insert (c0.data.regs a) c0.touched)) := by
    intro k c0 a s hk hpc0 ht0 hp
    have hp' : pH[c0.pc]? = some (.store a s) := by rwa [hpc0]
    exact runIn_one_step (by simp [InR, hpc0]; omega) (by omega)
      (ramStepWithin_det (T := T) hp' (by simp [ramInstrPreCost]; omega)
        (ramStep_store w RAMMacros.none pH c0 a s hp') (by simp; omega)) (by simp)
  have hp7 : pH[o + 7]? = some (.jump vmHandlerPC) := by simpa [haltStub] using hget 7 (by omega)
  rw [step_c 0 (slotAdvSite vmBase) c regTmp0 (by omega) (by simpa using hpc) (by omega)
      (fits_of_le (show slotAdvSite vmBase ≤ vmBase + 8 by unfold slotAdvSite; omega) hVm) (hget 0 (by omega)),
    step_c 1 0 _ regTmp1 (by omega) (by simp [hpc]) (by simp; omega)
      (fits_of_le (by omega) hVm) (hget 1 (by omega)),
    step_s 2 _ regTmp0 regTmp1 (by omega) (by simp [hpc]) (by simp; omega) (hget 2 (by omega)),
    step_c 3 (slotQPtr vmBase) _ regTmp0 (by omega) (by simp [hpc]) (by simp; omega)
      (fits_of_le (show slotQPtr vmBase ≤ vmBase + 8 by unfold slotQPtr; omega) hVm) (hget 3 (by omega)),
    step_s 4 _ regTmp0 (shiftReg ptr) (by omega) (by simp [hpc]) (by simp; omega) (hget 4 (by omega)),
    step_c 5 (slotQLen vmBase) _ regTmp0 (by omega) (by simp [hpc]) (by simp; omega)
      (fits_of_le (show slotQLen vmBase ≤ vmBase + 8 by unfold slotQLen; omega) hVm) (hget 5 (by omega)),
    step_s 6 _ regTmp0 (shiftReg len) (by omega) (by simp [hpc]) (by simp; omega) (hget 6 (by omega)),
    runIn_one_step (by simp [InR, hpc]; omega) (by simp; omega)
      (ramStepWithin_det (T := T) (by simp [hpc, Nat.add_assoc]; exact hp7)
        (by simp [ramInstrPreCost]; omega)
        (ramStep_jump w RAMMacros.none pH _ vmHandlerPC
          (by simp [hpc, Nat.add_assoc]; exact hp7))
        (by simp; omega)) (by simp),
    runIn_out _ _ _ _ _ _ _ (by simpa [goto] using hHandler)]
  have hregs :
      Function.update (Function.update (Function.update c.data.regs regTmp0 (slotAdvSite vmBase))
        regTmp1 0) regTmp0 (slotQLen vmBase) =
      Function.update (Function.update c.data.regs regTmp0 (slotQLen vmBase)) regTmp1 0 := by
    funext j
    by_cases h1 : j = regTmp1
    · subst h1; simp [regTmp0_ne_regTmp1.symm]
    · by_cases h0 : j = regTmp0
      · subst h0; simp [regTmp0_ne_regTmp1]
      · simp [h1, h0]
  have htch :
      insert (slotQLen vmBase) (insert (slotQPtr vmBase) (insert (slotAdvSite vmBase) c.touched)) =
      c.touched ∪ haltSlots vmBase := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, haltSlots, Finset.mem_Ico,
      slotAdvSite, slotQPtr, slotQLen]
    by_cases hx : x ∈ c.touched <;> simp [hx]; omega
  have htime : c.time + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = c.time + 8 := by omega
  simp only [adv, goto, RAMData.set, Function.update_self, Function.update_idem,
    Function.update_of_ne regTmp0_ne_regTmp1,
    Function.update_of_ne (shiftReg_ne_regTmp0 _),
    Function.update_of_ne (shiftReg_ne_regTmp1 _),
    hregs, htch, htime, writeHaltSlots]

private theorem mergeRegs_self {rA : Nat} {addrBound : Nat} {cA : RAMCfg rA} {cH : RAMCfg (16 + rA)}
    (hRel : AdvStateRel addrBound cA cH) : mergeRegs cH.data.regs cA.data.regs = cH.data.regs := by
  funext j; unfold mergeRegs; split_ifs with hj
  · rfl
  · have h := hRel.regs_eq ⟨j.val - 16, by omega⟩
    have hj_eq : shiftReg ⟨j.val - 16, by omega⟩ = j := Fin.ext (by simp [shiftReg]; omega)
    rw [hj_eq] at h; exact h.symm

private theorem mergeMem_self {rA : Nat} {addrBound : Nat} {cA : RAMCfg rA} {cH : RAMCfg (16 + rA)}
    (hRel : AdvStateRel addrBound cA cH) : mergeMem addrBound cH.data.mem cA.data.mem = cH.data.mem := by
  funext a; unfold mergeMem; split_ifs with ha
  · exact (hRel.mem_eq a ha).symm
  · rfl

private theorem embedYieldCfg_step_congr {rA : Nat} {vmBase vmHandlerPC addrBound : Nat}
    {cA0 cA1 : RAMCfg rA} {cH0 cH1 : RAMCfg (16 + rA)} {sT : Finset Nat} {y : AdvYield rA}
    (htA : cA1.time = cA0.time + 1) (htH : cH1.time = cH0.time + 1)
    (hregs : ∀ j : Fin (16 + rA), j.val < 16 → cH1.data.regs j = cH0.data.regs j)
    (hmem : ∀ a, addrBound ≤ a → cH1.data.mem a = cH0.data.mem a)
    (hq : cH1.queries = cH0.queries) (htch : cH1.touched = cH0.touched ∪ sT)
    (hy_time : match y with
      | .query _ _ _ _ _ cA' _ => cA1.time ≤ cA'.time
      | .halt _ _ cA' _ => cA1.time ≤ cA'.time
      | .fault => True) :
    embedYieldCfg vmBase vmHandlerPC addrBound cA1 cH1 y =
      embedYieldCfg vmBase vmHandlerPC addrBound cA0 cH0 (y.addTouched sT) := by
  cases y with
  | fault => rfl
  | query idx ptr len out outLen cA' bt =>
      simp only [embedYieldCfg, AdvYield.addTouched]
      have hmr : mergeRegs cH1.data.regs cA'.data.regs = mergeRegs cH0.data.regs cA'.data.regs := by
        funext j; unfold mergeRegs; by_cases hj : j.val < 16
        · simp [hj, hregs j hj]
        · simp [hj]
      have hmm : mergeMem addrBound cH1.data.mem cA'.data.mem =
          mergeMem addrBound cH0.data.mem cA'.data.mem := by
        funext a; unfold mergeMem; by_cases ha : a < addrBound
        · simp [ha]
        · simp [ha, hmem a (by omega)]
      dsimp only at hy_time
      have htime : cH1.time + (cA'.time - cA1.time) + 12 = cH0.time + (cA'.time - cA0.time) + 12 := by omega
      have ht : cH1.touched ∪ bt ∪ controlSlots vmBase = cH0.touched ∪ (sT ∪ bt) ∪ controlSlots vmBase := by
        rw [htch]; simp only [Finset.union_assoc]
      rw [hmr, hmm, htime, hq, ht]
  | halt ptr len cA' bt =>
      simp only [embedYieldCfg, AdvYield.addTouched]
      have hmr : mergeRegs cH1.data.regs cA'.data.regs = mergeRegs cH0.data.regs cA'.data.regs := by
        funext j; unfold mergeRegs; by_cases hj : j.val < 16
        · simp [hj, hregs j hj]
        · simp [hj]
      have hmm : mergeMem addrBound cH1.data.mem cA'.data.mem =
          mergeMem addrBound cH0.data.mem cA'.data.mem := by
        funext a; unfold mergeMem; by_cases ha : a < addrBound
        · simp [ha]
        · simp [ha, hmem a (by omega)]
      dsimp only at hy_time
      have htime : cH1.time + (cA'.time - cA1.time) + 8 = cH0.time + (cA'.time - cA0.time) + 8 := by omega
      have ht : cH1.touched ∪ bt ∪ haltSlots vmBase = cH0.touched ∪ (sT ∪ bt) ∪ haltSlots vmBase := by
        rw [htch]; simp only [Finset.union_assoc]
      rw [hmr, hmm, htime, hq, ht]

/-- **Exact step simulation until yield (`advTrampoline_sim_until_yield`)**:
Starting from any matching `(cA, cH)` with `cH.pc = pcMap pA advBase cA.pc` and `AdvBurstSafe`,
running `advBody` until leaving `[advBase, advBase + advBody.length)` produces the **exact**
`OracleComp (unifSpec + W)` distribution obtained by running `advRunUntilYield` on `unifSpec`
(preserving all coin draws identically) and embedding the yielded `.query`/`.halt` host state
at `vmHandlerPC` with **zero step overhead on every non-query/non-halt instruction**. -/
theorem advTrampoline_sim_until_yield {rA w : Nat} {vmBase vmHandlerPC advBase addrBound : Nat}
    {pA : RAMProgram rA} {pH : RAMProgram (16 + rA)} {maxTime T_H : Nat}
    (hB : BlockAt pH advBase (advBody vmBase vmHandlerPC advBase pA))
    (hHandler : ¬ InR advBase (advBase + (advBody vmBase vmHandlerPC advBase pA).length) vmHandlerPC)
    (hVm : Fits w (vmBase + 8)) (hQFit : Fits w (numQueries pA)) :
    ∀ {fuel : Nat} {cA : RAMCfg rA} {cH : RAMCfg (16 + rA)},
      AdvBurstSafe addrBound w pA maxTime fuel cA →
      AdvStateRel addrBound cA cH →
      cH.pc = pcMap pA advBase cA.pc →
      cH.time + (maxTime - cA.time) + 12 ≤ T_H →
      runIn (spec := W) w RAMMacros.none pH advBase
        (advBase + (advBody vmBase vmHandlerPC advBase pA).length) T_H cH =
        (simulateQ (ramLiftCoins W) (advRunUntilYield w pA maxTime fuel cA ∅)) >>=
          fun y => pure (embedYieldCfg vmBase vmHandlerPC addrBound cA cH y) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact False.elim h
  | succ fuel ih =>
      intro cA cH ⟨htle, hbody⟩ hRel hpc hT
      have hlen := advBody_length vmBase vmHandlerPC advBase pA
      cases hget : (pA[cA.pc]? : Option (RAMInstr rA)) with
      | none => rw [hget] at hbody; exact False.elim hbody
      | some ins =>
          rw [hget] at hbody
          have hlt : cA.pc < pA.length := by
            by_contra h; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          have hB_ins := blockAt_advBody hB hget
          have hInR_cur : InR advBase (advBase + (advBody vmBase vmHandlerPC advBase pA).length) cH.pc := by
            rw [hpc, hlen]; simp only [InR, pcMap]
            exact ⟨Nat.le_add_right _ _, by have := pcOff_lt_total pA hlt; omega⟩
          have hcont_det : ∀ (cA1 : RAMCfg rA) (cH1 : RAMCfg (16 + rA)) (sT : Finset Nat),
              AdvBurstSafe addrBound w pA maxTime fuel cA1 → AdvStateRel addrBound cA1 cH1 →
              cH1.pc = pcMap pA advBase cA1.pc →
              cA1.time = cA.time + 1 → cH1.time = cH.time + 1 →
              (∀ j : Fin (16 + rA), j.val < 16 → cH1.data.regs j = cH.data.regs j) →
              (∀ a, addrBound ≤ a → cH1.data.mem a = cH.data.mem a) →
              cH1.queries = cH.queries → cH1.touched = cH.touched ∪ sT →
              runIn (spec := W) w RAMMacros.none pH advBase
                (advBase + (advBody vmBase vmHandlerPC advBase pA).length) T_H cH1 =
                (simulateQ (ramLiftCoins W) (advRunUntilYield w pA maxTime fuel cA1 sT)) >>=
                  fun y => pure (embedYieldCfg vmBase vmHandlerPC addrBound cA cH y) := by
            intro cA1 cH1 sT hs1 hRel1 hpc1 htA1 htH1 hregs1 hmem1 hq1 htch1
            have hA1le : cA1.time ≤ maxTime := by
              cases fuel with | zero => exact False.elim hs1 | succ _ => exact hs1.1
            rw [ih hs1 hRel1 hpc1 (by omega)]
            conv_rhs =>
              rw [advRunUntilYield_bt, simulateQ_map, map_eq_bind_pure_comp, bind_assoc]
            refine bind_congr_of_forall_mem_support _ fun y hy => ?_
            rw [Function.comp_apply, pure_bind]
            have hy_time := advRunUntilYield_time_mono w pA maxTime fuel cA1 ∅ y
              (support_simulateQ_ramLiftCoins _ hy)
            exact congrArg pure (embedYieldCfg_step_congr htA1 htH1 hregs1 hmem1 hq1 htch1 hy_time)
          cases ins with
          | query ptr len out outLen =>
              have hqlt := queriesBefore_lt_numQueries pA hget
              have hspan_le : pcOff pA cA.pc + 12 ≤ pcOff pA pA.length := by
                have h1 := pcOff_add_span_le pA hlt
                have h2 : pA[cA.pc] = .query ptr len out outLen := by
                  rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
                rw [h2] at h1; exact h1
              have hsub : advBase ≤ pcMap pA advBase cA.pc ∧
                  pcMap pA advBase cA.pc + 12 ≤ advBase + (advBody vmBase vmHandlerPC advBase pA).length := by
                rw [hlen]; simp only [pcMap]; omega
              have hH' : ¬ InR (pcMap pA advBase cA.pc) (pcMap pA advBase cA.pc + 12) vmHandlerPC := by
                intro h; simp only [InR] at h; exact hHandler ⟨by omega, by omega⟩
              rw [runIn_sub w RAMMacros.none pH T_H (a := pcMap pA advBase cA.pc)
                  (b := pcMap pA advBase cA.pc + 12) hsub cH,
                queryStub_runIn (W := W) hB_ins hH' hVm (fits_of_le (by omega) hQFit) hpc (by omega),
                obind_pure_some, runIn_out _ _ _ _ _ _ _ (by simpa using hHandler)]
              simp only [advRunUntilYield, hget, simulateQ_pure, pure_bind, embedYieldCfg,
                mergeRegs_self hRel, mergeMem_self hRel, hRel.regs_eq, Nat.sub_self, Nat.add_zero,
                Finset.union_empty]
          | halt ptr len =>
              have hspan_le : pcOff pA cA.pc + 8 ≤ pcOff pA pA.length := by
                have h1 := pcOff_add_span_le pA hlt
                have h2 : pA[cA.pc] = .halt ptr len := by
                  rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
                rw [h2] at h1; exact h1
              have hsub : advBase ≤ pcMap pA advBase cA.pc ∧
                  pcMap pA advBase cA.pc + 8 ≤ advBase + (advBody vmBase vmHandlerPC advBase pA).length := by
                rw [hlen]; simp only [pcMap]; omega
              have hH' : ¬ InR (pcMap pA advBase cA.pc) (pcMap pA advBase cA.pc + 8) vmHandlerPC := by
                intro h; simp only [InR] at h; exact hHandler ⟨by omega, by omega⟩
              rw [runIn_sub w RAMMacros.none pH T_H (a := pcMap pA advBase cA.pc)
                  (b := pcMap pA advBase cA.pc + 8) hsub cH,
                haltStub_runIn (W := W) hB_ins hH' hVm hpc (by omega),
                obind_pure_some, runIn_out _ _ _ _ _ _ _ (by simpa using hHandler)]
              simp only [advRunUntilYield, hget, simulateQ_pure, pure_bind, embedYieldCfg,
                mergeRegs_self hRel, mergeMem_self hRel, hRel.regs_eq, Nat.sub_self, Nat.add_zero,
                Finset.union_empty]
          | «macro» _ _ _ _ _ => exact False.elim hbody
          | rand d s =>
              rcases hbody with ⟨ht1, hnext⟩
              have hpH : pH[cH.pc]? = some (.rand (shiftReg d) (shiftReg s)) := by
                have h := hB_ins.singleton; rwa [← hpc] at h
              have hsr : cH.data.regs (shiftReg s) = cA.data.regs s := hRel.regs_eq s
              have hfs : Fits w (cH.data.regs (shiftReg s)) := by
                rw [hsr]; exact (hnext ⟨cA.data.regs s, Nat.lt_succ_self _⟩).1
              have hpc_succ : cH.pc + 1 = pcMap pA advBase (cA.pc + 1) := by
                have hget' : pA[cA.pc] = .rand d s := by
                  rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
                simp only [hpc, pcMap, pcOff_succ pA hlt, hget', instrSpan]; omega
              have hstep_r : ramStepWithin (spec := W) w RAMMacros.none T_H pH cH =
                  (fun v : Fin (cA.data.regs s + 1) =>
                    RAMStep.next (adv cH (cH.data.set (shiftReg d) v.val) cH.touched)) <$>
                  (query (spec := unifSpec + W) (.inl (cA.data.regs s)) :
                    OracleComp (unifSpec + W) (Fin (cA.data.regs s + 1))) := by
                simp only [ramStepWithin, hpH, ramInstrPreCost,
                  show cH.time + 1 ≤ T_H by omega, ↓reduceIte]
                have hr := ramStep_rand (spec := W) w RAMMacros.none pH cH (shiftReg d) (shiftReg s) hpH hfs
                rw [hsr] at hr
                rw [hr]
                simp only [map_eq_bind_pure_comp, bind_assoc]
                congr 1; funext v
                simp [adv, show cH.time + 1 ≤ T_H by omega]
              rw [runIn_step w RAMMacros.none pH _ _ T_H cH hInR_cur (by omega), hstep_r]
              simp only [advRunUntilYield, hget, ht1, ↓reduceIte, simulateQ_bind, 
                map_eq_bind_pure_comp, bind_assoc]
              congr 1; funext v
              have ⟨hfv, hn⟩ := hnext v
              simp only [Function.comp_apply, pure_bind,
                Computational.Proofs.WordRAM.RamLib.Run.runInK, adv, Nat.lt_succ_self,
                ↓reduceIte, hfv]
              have hRel1 : AdvStateRel addrBound
                  ⟨cA.pc + 1, cA.data.set d v.val, cA.time + 1, cA.queries, cA.touched⟩
                  ⟨cH.pc + 1, cH.data.set (shiftReg d) v.val, cH.time + 1, cH.queries, cH.touched⟩ :=
                ⟨fun k => by
                  by_cases hk : k = d
                  · subst hk; simp [RAMData.set]
                  · simp [RAMData.set, Function.update_of_ne (fun h => hk (shiftReg_injective h)),
                      Function.update_of_ne hk, hRel.regs_eq], hRel.mem_eq⟩
              exact hcont_det _ _ ∅ hn hRel1 hpc_succ rfl rfl
                (fun k hk => by
                  have hne : k ≠ shiftReg d := fun h => by
                    have := congrArg Fin.val h; simp [shiftReg] at this; omega
                  simp [RAMData.set, hne])
                (fun _ _ => rfl) rfl (by simp)
          | _ =>
              rcases hbody with ⟨ht1, hdet_ok⟩
              cases hd : advDetStep w _ cA with
              | none => rw [hd] at hdet_ok; exact False.elim hdet_ok
              | some p =>
                  rcases p with ⟨cA1, sT⟩
                  rw [hd] at hdet_ok
                  rcases hdet_ok with ⟨hsT, hs1⟩
                  have hdet_t := (advDetStep_props hd).1
                  obtain ⟨cH1, hst, hRel1, hpc1, htH1, hregs1, hmem1, hq1, htch1⟩ :=
                    advDetStep_host_sim (W := W) (T_H := T_H) hget hB_ins hRel hpc (by omega) hd hsT
                  rw [runIn_one_step hInR_cur (by omega) hst (by omega)]
                  simp only [advRunUntilYield, hget, ht1, ↓reduceIte]
                  rw [hd]
                  simp only [Finset.empty_union]
                  exact hcont_det cA1 cH1 sT hs1 hRel1 hpc1 hdet_t htH1
                    hregs1 hmem1 hq1 htch1

/-- Frame and control-slot summary for any host state produced by `embedYieldCfg`:
preserves `AdvStateRel`, writes exact control slots, keeps VM memory `≥ addrBound` untouched
outside `controlSlots vmBase`, keeps VM registers `2..15` untouched, preserves `queries`, and
bounds step overhead by `+ 12` (query) or `+ 8` (halt). -/
theorem embedYieldCfg_frame {rA : Nat} {vmBase vmHandlerPC addrBound : Nat}
    (hDisj : addrBound ≤ vmBase)
    {cA0 : RAMCfg rA} {cH0 : RAMCfg (16 + rA)} {y : AdvYield rA} {cH' : RAMCfg (16 + rA)}
    (heq : embedYieldCfg vmBase vmHandlerPC addrBound cA0 cH0 y = some cH') :
    cH'.pc = vmHandlerPC ∧ cH'.queries = cH0.queries ∧
    (∀ k (hk : 2 ≤ k ∧ k < 16), cH'.data.regs ⟨k, by omega⟩ = cH0.data.regs ⟨k, by omega⟩) ∧
    (∀ a, addrBound ≤ a → a ∉ controlSlots vmBase → cH'.data.mem a = cH0.data.mem a) ∧
    match y with
    | .fault => False
    | .query siteIdx ptr len out outLen cA' bt =>
        cH'.time = cH0.time + (cA'.time - cA0.time) + 12 ∧
        AdvStateRel addrBound cA' cH' ∧
        cH'.data.mem (slotAdvSite vmBase) = siteIdx + 1 ∧
        cH'.data.mem (slotQPtr vmBase) = cA'.data.regs ptr ∧
        cH'.data.mem (slotQLen vmBase) = cA'.data.regs len ∧
        cH'.data.mem (slotOutPtr vmBase) = cA'.data.regs out ∧
        cH'.data.mem (slotOutLen vmBase) = cA'.data.regs outLen ∧
        cH'.touched = cH0.touched ∪ bt ∪ controlSlots vmBase
    | .halt ptr len cA' bt =>
        cH'.time = cH0.time + (cA'.time - cA0.time) + 8 ∧
        AdvStateRel addrBound cA' cH' ∧
        cH'.data.mem (slotAdvSite vmBase) = 0 ∧
        cH'.data.mem (slotQPtr vmBase) = cA'.data.regs ptr ∧
        cH'.data.mem (slotQLen vmBase) = cA'.data.regs len ∧
        cH'.touched = cH0.touched ∪ bt ∪ haltSlots vmBase := by
  cases y with
  | fault => simp [embedYieldCfg] at heq
  | query siteIdx ptr len out outLen cA' bt =>
      simp only [embedYieldCfg, Option.some.injEq] at heq; subst heq
      refine ⟨rfl, rfl, ?_, ?_, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · intro k hk
        have h0 : (⟨k, by omega⟩ : Fin (16 + rA)) ≠ regTmp0 := by
          intro h; have := congrArg Fin.val h; simp [regTmp0] at this; omega
        have h1 : (⟨k, by omega⟩ : Fin (16 + rA)) ≠ regTmp1 := by
          intro h; have := congrArg Fin.val h; simp [regTmp1] at this; omega
        simp [h0, h1, mergeRegs, hk.2]
      · intro a ha hnot
        simp only [controlSlots, Finset.mem_Ico] at hnot
        simp only [writeQuerySlots, slotAdvSite, slotQPtr, slotQLen, slotOutPtr, slotOutLen,
          Function.update_of_ne (show a ≠ vmBase + 8 by omega),
          Function.update_of_ne (show a ≠ vmBase + 7 by omega),
          Function.update_of_ne (show a ≠ vmBase + 6 by omega),
          Function.update_of_ne (show a ≠ vmBase + 5 by omega),
          Function.update_of_ne (show a ≠ vmBase + 4 by omega),
          mergeMem, show ¬ (a < addrBound) by omega, ↓reduceIte]
      · intro i
        dsimp only
        rw [Function.update_of_ne (shiftReg_ne_regTmp1 i),
          Function.update_of_ne (shiftReg_ne_regTmp0 i)]
        dsimp only [mergeRegs, shiftReg]
        rw [dite_eq_right (by omega)]
        exact congrArg cA'.data.regs (Fin.ext (Nat.add_sub_cancel_left 16 i.val))
      · intro a ha
        simp only [writeQuerySlots, slotAdvSite, slotQPtr, slotQLen, slotOutPtr, slotOutLen,
          Function.update_of_ne (show a ≠ vmBase + 8 by omega),
          Function.update_of_ne (show a ≠ vmBase + 7 by omega),
          Function.update_of_ne (show a ≠ vmBase + 6 by omega),
          Function.update_of_ne (show a ≠ vmBase + 5 by omega),
          Function.update_of_ne (show a ≠ vmBase + 4 by omega),
          mergeMem, ha, ↓reduceIte]
      · simp [writeQuerySlots, slotAdvSite, slotQPtr, slotQLen, slotOutPtr, slotOutLen]
      · simp [writeQuerySlots, slotQPtr, slotQLen, slotOutPtr, slotOutLen]
      · simp [writeQuerySlots, slotQLen, slotOutPtr, slotOutLen]
      · simp [writeQuerySlots, slotOutPtr, slotOutLen]
      · simp [writeQuerySlots, slotOutLen]
  | halt ptr len cA' bt =>
      simp only [embedYieldCfg, Option.some.injEq] at heq; subst heq
      refine ⟨rfl, rfl, ?_, ?_, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_, rfl⟩
      · intro k hk
        have h0 : (⟨k, by omega⟩ : Fin (16 + rA)) ≠ regTmp0 := by
          intro h; have := congrArg Fin.val h; simp [regTmp0] at this; omega
        have h1 : (⟨k, by omega⟩ : Fin (16 + rA)) ≠ regTmp1 := by
          intro h; have := congrArg Fin.val h; simp [regTmp1] at this; omega
        simp [h0, h1, mergeRegs, hk.2]
      · intro a ha hnot
        simp only [controlSlots, Finset.mem_Ico] at hnot
        simp only [writeHaltSlots, slotAdvSite, slotQPtr, slotQLen,
          Function.update_of_ne (show a ≠ vmBase + 6 by omega),
          Function.update_of_ne (show a ≠ vmBase + 5 by omega),
          Function.update_of_ne (show a ≠ vmBase + 4 by omega),
          mergeMem, show ¬ (a < addrBound) by omega, ↓reduceIte]
      · intro i
        dsimp only
        rw [Function.update_of_ne (shiftReg_ne_regTmp1 i),
          Function.update_of_ne (shiftReg_ne_regTmp0 i)]
        dsimp only [mergeRegs, shiftReg]
        rw [dite_eq_right (by omega)]
        exact congrArg cA'.data.regs (Fin.ext (Nat.add_sub_cancel_left 16 i.val))
      · intro a ha
        simp only [writeHaltSlots, slotAdvSite, slotQPtr, slotQLen,
          Function.update_of_ne (show a ≠ vmBase + 6 by omega),
          Function.update_of_ne (show a ≠ vmBase + 5 by omega),
          Function.update_of_ne (show a ≠ vmBase + 4 by omega),
          mergeMem, ha, ↓reduceIte]
      · simp [writeHaltSlots, slotAdvSite, slotQPtr, slotQLen]
      · simp [writeHaltSlots, slotQPtr, slotQLen]
      · simp [writeHaltSlots, slotQLen]

end HostSimProof

end

end Computational.Proofs.WordRAMVM.Bank0Trampoline
