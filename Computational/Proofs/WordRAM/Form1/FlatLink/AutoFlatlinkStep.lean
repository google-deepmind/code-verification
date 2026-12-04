/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, ramExec appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import RAMDataFits, sysReg, fR, fA, capReg appear in public signatures

/-!
# Straight-Line `DetNonQuery` & Symbolic RAM Block Stepper (`AutoFlatlinkStep`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. Polymorphic deterministic non-`.query` chains `DetNonQuery`, `.trans`, `.ramExec_eq`,
   `.preserves_ramDataFits`, and single-step `dnq_*` lemmas (zero crypto `BitCodec` blowup).
2. Total symbolic straight-line RAM block evaluator `straightCfgRun` + validity predicate
   `straightRunOK`, proving `straightCfgRun_dnq` together with universal PC, time, query,
   memory, touched-set, and untouched-register frame theorems once for all straight-line
   blocks (including fall-through branches, trailing `.jump`, and trailing taken `.branch`).
3. Compact `ProgAt` slice extraction and register-inequality tactics (`flat_reg_ne`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram RAMStep ramInstrPreCost ramStep ramStepWithin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits capReg fA fR linkRegs
  ramDataFits_ramStepWithin regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2
  regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero sysReg)

/-! ## §1. Polymorphic `DetNonQuery` Chains & Single-Step Lemmas -/

private abbrev trivialSpec : OracleSpec PUnit := fun _ => PUnit

private instance : BitCodec PUnit where
  encode _ := []
  decode bs := some (PUnit.unit, bs)

private instance : BitCodec (Σ _ : PUnit, PUnit) where
  encode _ := []
  decode bs := some (⟨PUnit.unit, PUnit.unit⟩, bs)

/-- Reflexive-transitive deterministic non-`.query` `ramStepWithin` chain (`RAMMacros.none`). -/
inductive DetNonQuery {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) :
    RAMCfg r → RAMCfg r → Prop where
  | refl (c : RAMCfg r) : DetNonQuery w p maxTime c c
  | step {c c₁ c₂ : RAMCfg r}
      (hLtT : c.time < maxTime)
      (hNoQ : ∀ a b c' d, p[c.pc]? ≠ some (.query a b c' d))
      (hSW : ∀ {ι : Type} {spec : OracleSpec ι}
        [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
        ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.next c₁))
      (hRest : DetNonQuery w p maxTime c₁ c₂) :
      DetNonQuery w p maxTime c c₂

theorem DetNonQuery.trans {r w maxTime : ℕ} {p : RAMProgram r} {c₁ c₂ c₃ : RAMCfg r}
    (h₁ : DetNonQuery w p maxTime c₁ c₂) (h₂ : DetNonQuery w p maxTime c₂ c₃) :
    DetNonQuery w p maxTime c₁ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hLtT hNoQ hSW _ ih => exact .step hLtT hNoQ hSW (ih h₂)

theorem DetNonQuery.ramExec_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c₁ c₂ : RAMCfg r}
    (h : DetNonQuery w p maxTime c₁ c₂) :
    ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ := by
  induction h with
  | refl => rfl
  | @step c _ _ hLtT _ hSW _ ih =>
      rw [ramExec_step w p maxTime c hLtT, hSW (spec := spec), pure_bind]
      exact ih

theorem DetNonQuery.preserves_ramDataFits {r w maxTime : ℕ} {p : RAMProgram r}
    {c₁ c₂ : RAMCfg r} (h : DetNonQuery w p maxTime c₁ c₂) (hF : RAMDataFits w c₁.data) :
    RAMDataFits w c₂.data := by
  induction h with
  | refl => exact hF
  | @step c c_next _ _ _ hSW _ ih =>
      have hMem : RAMStep.next c_next ∈
          support (ramStepWithin (spec := trivialSpec) w RAMMacros.none maxTime p c) := by
        rw [hSW (spec := trivialSpec)]; simp
      exact ih ((ramDataFits_ramStepWithin hF hMem).1 c_next rfl)

theorem dnq_const {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r) {d : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.const d v)) (hF : Fits w v) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hF, hT]

theorem dnq_const_ex {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} (c : RAMCfg r)
    {d : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.const d v)) (hF : Fits w v) (hT : c.time + 1 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      DetNonQuery w p maxTime c c' ∧
      c'.pc = c.pc + 1 ∧ c'.data.mem = c.data.mem ∧ c'.time = c.time + 1 ∧
      c'.queries = c.queries ∧ c'.touched = c.touched ∧ c'.data.regs d = v ∧
      ∀ rg : Fin r, rg ≠ d → c'.data.regs rg = c.data.regs rg :=
  ⟨_, dnq_const c hp hF hT, rfl, rfl, rfl, rfl, rfl,
    by simp [RAMData.set], fun rg hne => by simp [RAMData.set, Function.update_of_ne hne]⟩

theorem dnq_copy {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r) {d s : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.copy d s)) (hv : c.data.regs s = v) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hv, hT]

theorem dnq_bin {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {op : RAMBinOp} {d i j : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.bin op d i j))
    (hv : op.eval (c.data.regs i) (c.data.regs j) = v)
    (hF : Fits w v) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hv, hF, hT]

theorem dnq_load {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {d a : Fin r} {addr v : ℕ}
    (hp : p[c.pc]? = some (.load d a)) (ha : c.data.regs a = addr) (hv : c.data.mem addr = v)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c
      ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, insert addr c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ha, hv, hT]

theorem dnq_store {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {a s : Fin r} {addr v : ℕ}
    (hp : p[c.pc]? = some (.store a s)) (ha : c.data.regs a = addr) (hv : c.data.regs s = v)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c
      ⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem addr v⟩, c.time + 1, c.queries,
        insert addr c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ha, hv, hT]

theorem dnq_jump {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r) {t : ℕ}
    (hp : p[c.pc]? = some (.jump t)) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨t, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT]

theorem dnq_branch_eq_true {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq i j) t)) (heq : c.data.regs i = c.data.regs j)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨t, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, heq, hT]

theorem dnq_branch_eq_false {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq i j) t)) (hne : c.data.regs i ≠ c.data.regs j)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hne, hT]

theorem dnq_branch_lt_true {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.lt i j) t)) (hlt : c.data.regs i < c.data.regs j)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨t, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hlt, hT]

theorem dnq_branch_lt_false {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.lt i j) t)) (hnlt : ¬ c.data.regs i < c.data.regs j)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hnlt, hT]

/-! ## §2. Total Symbolic Straight-Line RAM Block Evaluator (`straightCfgRun`) -/

/-- Total symbolic single-instruction transition for straight-line execution (`.branch` takes
the fall-through `pc + 1` branch; `.jump` is handled by `straightCfgRun_dnq_jump`). -/
@[expose] def straightCfgStep {r : ℕ} (ins : RAMInstr r) (c : RAMCfg r) : RAMCfg r :=
  match ins with
  | .const d v => ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩
  | .copy d s => ⟨c.pc + 1, c.data.set d (c.data.regs s), c.time + 1, c.queries, c.touched⟩
  | .bin op d i j =>
      ⟨c.pc + 1, c.data.set d (op.eval (c.data.regs i) (c.data.regs j)),
        c.time + 1, c.queries, c.touched⟩
  | .load d a =>
      ⟨c.pc + 1, c.data.set d (c.data.mem (c.data.regs a)), c.time + 1, c.queries,
        insert (c.data.regs a) c.touched⟩
  | .store a s =>
      ⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
        c.time + 1, c.queries, insert (c.data.regs a) c.touched⟩
  | .branch _ _ => ⟨c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩
  | _ => c

/-- Total symbolic multi-instruction transition over a straight-line instruction list. -/
@[expose] def straightCfgRun {r : ℕ} : List (RAMInstr r) → RAMCfg r → RAMCfg r
  | [], c => c
  | ins :: rest, c => straightCfgRun rest (straightCfgStep ins c)

/-- Side condition for a single straight-line step (`Fits` on `.const`/`.bin`, fall-through on `.branch`). -/
@[expose] def straightStepOK {r : ℕ} (w : ℕ) (ins : RAMInstr r) (c : RAMCfg r) : Prop :=
  match ins with
  | .const _ v => Fits w v
  | .copy _ _ => True
  | .bin op _ i j => Fits w (op.eval (c.data.regs i) (c.data.regs j))
  | .load _ _ => True
  | .store _ _ => True
  | .branch (.eq i j) _ => c.data.regs i ≠ c.data.regs j
  | .branch (.lt i j) _ => ¬ c.data.regs i < c.data.regs j
  | _ => False

/-- Side conditions for a straight-line instruction list. -/
@[expose] def straightRunOK {r : ℕ} (w : ℕ) : List (RAMInstr r) → RAMCfg r → Prop
  | [], _ => True
  | ins :: rest, c => straightStepOK w ins c ∧ straightRunOK w rest (straightCfgStep ins c)

/-- Registers potentially written by a straight-line instruction. -/
@[expose] def instrWrittenRegs {r : ℕ} : RAMInstr r → List (Fin r)
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => [d]
  | _ => []

/-- Registers potentially written by a straight-line instruction list. -/
@[expose] def writtenRegs {r : ℕ} : List (RAMInstr r) → List (Fin r)
  | [] => []
  | ins :: rest => instrWrittenRegs ins ++ writtenRegs rest

@[expose] def instrNoStore {r : ℕ} : RAMInstr r → Bool
  | .store _ _ => false
  | _ => true

@[expose] def instrNoMemOp {r : ℕ} : RAMInstr r → Bool
  | .load _ _ | .store _ _ => false
  | _ => true

@[expose] def instrStraightTag {r : ℕ} : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ | .branch _ _ => true
  | _ => false

theorem ProgAt.head {r : ℕ} {p : RAMProgram r} {pc : ℕ} {ins : RAMInstr r} {rest : RAMProgram r}
    (h : ProgAt p pc (ins :: rest)) : p[pc]? = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

theorem ProgAt.tail {r : ℕ} {p : RAMProgram r} {pc : ℕ} {ins : RAMInstr r} {rest : RAMProgram r}
    (h : ProgAt p pc (ins :: rest)) : ProgAt p (pc + 1) rest := by
  intro i hi
  have h1 := h (i + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

theorem ProgAt.slice {r : ℕ} {p : RAMProgram r} {basePC : ℕ} {code : RAMProgram r}
    (h : ProgAt p basePC code) (off : ℕ) (sub : RAMProgram r)
    (hSub : ∀ i (hi : i < sub.length), off + i < code.length ∧ code[off + i]? = some (sub[i]'hi)) :
    ProgAt p (basePC + off) sub := by
  intro i hi
  obtain ⟨hLt, hEq⟩ := hSub i hi
  have h1 := h (off + i) hLt
  rw [Nat.add_assoc, h1]
  rw [List.getElem?_eq_getElem hLt] at hEq
  exact hEq

private theorem straightStepOK_pc {r w : ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (hOK : straightStepOK w ins c) : (straightCfgStep ins c).pc = c.pc + 1 := by
  cases ins <;> simp only [straightStepOK] at hOK
  all_goals first | exact False.elim hOK | rfl

private theorem straightStepOK_time {r w : ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (hOK : straightStepOK w ins c) : (straightCfgStep ins c).time = c.time + 1 := by
  cases ins <;> simp only [straightStepOK] at hOK
  all_goals first | exact False.elim hOK | rfl

theorem straightRunOK_pc {r w : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hOK : straightRunOK w code c) : (straightCfgRun code c).pc = c.pc + code.length := by
  induction code generalizing c with
  | nil => simp [straightCfgRun]
  | cons ins rest ih =>
      rw [straightCfgRun, ih _ hOK.2, straightStepOK_pc hOK.1]; simp; omega

theorem straightRunOK_time {r w : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hOK : straightRunOK w code c) : (straightCfgRun code c).time = c.time + code.length := by
  induction code generalizing c with
  | nil => simp [straightCfgRun]
  | cons ins rest ih =>
      rw [straightCfgRun, ih _ hOK.2, straightStepOK_time hOK.1]; simp; omega

private theorem straightStep_dnq {r w maxTime : ℕ} {p : RAMProgram r}
    (ins : RAMInstr r) (c : RAMCfg r)
    (hp : p[c.pc]? = some ins) (hT : c.time + 1 ≤ maxTime) (hOK : straightStepOK w ins c) :
    DetNonQuery w p maxTime c (straightCfgStep ins c) := by
  cases ins with
  | const d v => exact dnq_const c hp hOK hT
  | copy d s => exact dnq_copy c hp rfl hT
  | bin op d i j => exact dnq_bin c hp rfl hOK hT
  | load d a => exact dnq_load c hp rfl rfl hT
  | store a s => exact dnq_store c hp rfl rfl hT
  | branch cnd t =>
      cases cnd with
      | eq i j => exact dnq_branch_eq_false c hp hOK hT
      | lt i j => exact dnq_branch_lt_false c hp hOK hT
  | jump _ | halt _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ => exact False.elim hOK

/-- **Master straight-line execution theorem:** executes any list of `.const`/`.copy`/`.bin`/
`.load`/`.store`/fall-through `.branch` instructions in one `DetNonQuery` chain. -/
theorem straightCfgRun_dnq {r w maxTime basePC : ℕ} {p : RAMProgram r}
    (code : List (RAMInstr r)) (c : RAMCfg r)
    (hProg : ProgAt p basePC code) (hpc : c.pc = basePC)
    (hTime : c.time + code.length ≤ maxTime)
    (hOK : straightRunOK w code c) :
    DetNonQuery w p maxTime c (straightCfgRun code c) := by
  induction code generalizing basePC c with
  | nil => exact .refl c
  | cons ins rest ih =>
      obtain ⟨hStepOK, hRestOK⟩ := hOK
      have hp : p[c.pc]? = some ins := by rw [hpc]; exact ProgAt.head hProg
      have hStep := straightStep_dnq (maxTime := maxTime) ins c hp (by simp at hTime; omega) hStepOK
      have hpc' : (straightCfgStep ins c).pc = basePC + 1 := by rw [straightStepOK_pc hStepOK, hpc]
      have ht' : (straightCfgStep ins c).time = c.time + 1 := straightStepOK_time hStepOK
      exact hStep.trans (ih (straightCfgStep ins c) (ProgAt.tail hProg) hpc'
        (by rw [ht']; simp at hTime; omega) hRestOK)

/-- Straight-line block followed immediately by `.jump target`. -/
theorem straightCfgRun_dnq_jump {r w maxTime basePC target : ℕ} {p : RAMProgram r}
    (code : List (RAMInstr r)) (c : RAMCfg r)
    (hProg : ProgAt p basePC (code ++ [.jump target])) (hpc : c.pc = basePC)
    (hTime : c.time + code.length + 1 ≤ maxTime)
    (hOK : straightRunOK w code c) :
    let c₁ := straightCfgRun code c
    DetNonQuery w p maxTime c ⟨target, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩ := by
  obtain ⟨hCode, hJ⟩ := ProgAt.split_append hProg
  have h1 := straightCfgRun_dnq (maxTime := maxTime) code c hCode hpc (by omega) hOK
  have hpc1 : (straightCfgRun code c).pc = basePC + code.length := by
    rw [straightRunOK_pc code c hOK, hpc]
  have ht1 : (straightCfgRun code c).time = c.time + code.length := straightRunOK_time code c hOK
  exact h1.trans (dnq_jump (straightCfgRun code c) (by rw [hpc1]; exact ProgAt.head hJ) (by omega))

/-- Straight-line block followed immediately by a taken `.branch (.eq i j) target`. -/
theorem straightCfgRun_dnq_branch_eq {r w maxTime basePC target : ℕ} {p : RAMProgram r}
    (code : List (RAMInstr r)) (i j : Fin r) (c : RAMCfg r)
    (hProg : ProgAt p basePC (code ++ [.branch (.eq i j) target])) (hpc : c.pc = basePC)
    (hTime : c.time + code.length + 1 ≤ maxTime)
    (hOK : straightRunOK w code c)
    (hEq : (straightCfgRun code c).data.regs i = (straightCfgRun code c).data.regs j) :
    let c₁ := straightCfgRun code c
    DetNonQuery w p maxTime c ⟨target, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩ := by
  obtain ⟨hCode, hB⟩ := ProgAt.split_append hProg
  have h1 := straightCfgRun_dnq (maxTime := maxTime) code c hCode hpc (by omega) hOK
  have hpc1 : (straightCfgRun code c).pc = basePC + code.length := by
    rw [straightRunOK_pc code c hOK, hpc]
  have ht1 : (straightCfgRun code c).time = c.time + code.length := straightRunOK_time code c hOK
  exact h1.trans (dnq_branch_eq_true (straightCfgRun code c)
    (by rw [hpc1]; exact ProgAt.head hB) hEq (by omega))

/-- Straight-line block followed immediately by a taken `.branch (.lt i j) target`. -/
theorem straightCfgRun_dnq_branch_lt {r w maxTime basePC target : ℕ} {p : RAMProgram r}
    (code : List (RAMInstr r)) (i j : Fin r) (c : RAMCfg r)
    (hProg : ProgAt p basePC (code ++ [.branch (.lt i j) target])) (hpc : c.pc = basePC)
    (hTime : c.time + code.length + 1 ≤ maxTime)
    (hOK : straightRunOK w code c)
    (hLt : (straightCfgRun code c).data.regs i < (straightCfgRun code c).data.regs j) :
    let c₁ := straightCfgRun code c
    DetNonQuery w p maxTime c ⟨target, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩ := by
  obtain ⟨hCode, hB⟩ := ProgAt.split_append hProg
  have h1 := straightCfgRun_dnq (maxTime := maxTime) code c hCode hpc (by omega) hOK
  have hpc1 : (straightCfgRun code c).pc = basePC + code.length := by
    rw [straightRunOK_pc code c hOK, hpc]
  have ht1 : (straightCfgRun code c).time = c.time + code.length := straightRunOK_time code c hOK
  exact h1.trans (dnq_branch_lt_true (straightCfgRun code c)
    (by rw [hpc1]; exact ProgAt.head hB) hLt (by omega))

theorem straightCfgRun_pc {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hTag : code.all instrStraightTag = true) :
    (straightCfgRun code c).pc = c.pc + code.length := by
  induction code generalizing c with
  | nil => simp [straightCfgRun]
  | cons ins rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hTag
      have hpc' : (straightCfgStep ins c).pc = c.pc + 1 := by
        cases ins <;> simp [instrStraightTag, straightCfgStep] at hTag ⊢
      rw [straightCfgRun, ih _ hTag.2, hpc']; simp; omega

theorem straightCfgRun_time {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hTag : code.all instrStraightTag = true) :
    (straightCfgRun code c).time = c.time + code.length := by
  induction code generalizing c with
  | nil => simp [straightCfgRun]
  | cons ins rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hTag
      have ht' : (straightCfgStep ins c).time = c.time + 1 := by
        cases ins <;> simp [instrStraightTag, straightCfgStep] at hTag ⊢
      rw [straightCfgRun, ih _ hTag.2, ht']; simp; omega

theorem straightCfgRun_queries {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r) :
    (straightCfgRun code c).queries = c.queries := by
  induction code generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      have hq' : (straightCfgStep ins c).queries = c.queries := by
        cases ins <;> rfl
      rw [straightCfgRun, ih, hq']

theorem straightCfgRun_mem {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hNoStore : code.all instrNoStore = true) :
    (straightCfgRun code c).data.mem = c.data.mem := by
  induction code generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hNoStore
      have hm' : (straightCfgStep ins c).data.mem = c.data.mem := by
        cases ins <;> simp [instrNoStore, straightCfgStep, RAMData.set] at hNoStore ⊢
      rw [straightCfgRun, ih _ hNoStore.2, hm']

theorem straightCfgRun_touched {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hNoMem : code.all instrNoMemOp = true) :
    (straightCfgRun code c).touched = c.touched := by
  induction code generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hNoMem
      have htc' : (straightCfgStep ins c).touched = c.touched := by
        cases ins <;> simp [instrNoMemOp, straightCfgStep] at hNoMem ⊢
      rw [straightCfgRun, ih _ hNoMem.2, htc']

/-- **Universal register frame theorem:** any register not in `writtenRegs code` is unchanged. -/
theorem straightCfgRun_reg_frame {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (rg : Fin r) (hNotW : rg ∉ writtenRegs code) :
    (straightCfgRun code c).data.regs rg = c.data.regs rg := by
  induction code generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      simp only [writtenRegs, List.mem_append, not_or] at hNotW
      have hr' : (straightCfgStep ins c).data.regs rg = c.data.regs rg := by
        cases ins with
        | const d v =>
            simp only [instrWrittenRegs, List.mem_singleton] at hNotW
            simp [straightCfgStep, RAMData.set, Function.update_of_ne hNotW.1]
        | copy d s =>
            simp only [instrWrittenRegs, List.mem_singleton] at hNotW
            simp [straightCfgStep, RAMData.set, Function.update_of_ne hNotW.1]
        | bin op d i j =>
            simp only [instrWrittenRegs, List.mem_singleton] at hNotW
            simp [straightCfgStep, RAMData.set, Function.update_of_ne hNotW.1]
        | load d a =>
            simp only [instrWrittenRegs, List.mem_singleton] at hNotW
            simp [straightCfgStep, RAMData.set, Function.update_of_ne hNotW.1]
        | store _ _ | branch _ _ | jump _ | halt _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ =>
            rfl
      rw [straightCfgRun, ih _ hNotW.2, hr']

/-- Helper to simplify `RAMData.set` register reads. -/
theorem ramData_set_regs_self {r : ℕ} (d : RAMData r) (rg : Fin r) (v : ℕ) :
    (d.set rg v).regs rg = v := by simp [RAMData.set]

theorem ramData_set_regs_ne {r : ℕ} (d : RAMData r) {rg₁ rg₂ : Fin r} (v : ℕ) (hne : rg₁ ≠ rg₂) :
    (d.set rg₂ v).regs rg₁ = d.regs rg₁ := by simp [RAMData.set, Function.update_of_ne hne]

theorem straightCfgRun_append {r : ℕ} (c₁ c₂ : List (RAMInstr r)) (c : RAMCfg r) :
    straightCfgRun (c₁ ++ c₂) c = straightCfgRun c₂ (straightCfgRun c₁ c) := by
  induction c₁ generalizing c with
  | nil => rfl
  | cons ins rest ih => exact ih (straightCfgStep ins c)

/-- Execute a contiguous list of `.const reg val` instructions in one `DetNonQuery` proof. -/
@[expose] def constInstrs {r : ℕ} (pairs : List (Fin r × ℕ)) : RAMProgram r :=
  pairs.map fun kv => .const kv.1 kv.2

@[expose] def applyConsts {r : ℕ} (regs : Fin r → ℕ) : List (Fin r × ℕ) → (Fin r → ℕ)
  | [] => regs
  | (rg, v) :: rest => applyConsts (Function.update regs rg v) rest

theorem applyConsts_eq_of_not_mem {r : ℕ} (regs : Fin r → ℕ) :
    ∀ (pairs : List (Fin r × ℕ)) (rg : Fin r),
      (∀ kv ∈ pairs, rg ≠ kv.1) → applyConsts regs pairs rg = regs rg
  | [], _, _ => rfl
  | (d, v) :: rest, rg, h => by
      rw [applyConsts, applyConsts_eq_of_not_mem _ rest rg (fun kv hkv => h kv (List.mem_cons_of_mem _ hkv)),
        Function.update_of_ne (h (d, v) List.mem_cons_self)]

theorem applyConsts_getElem_of_nodup {r : ℕ} (regs : Fin r → ℕ) :
    ∀ (pairs : List (Fin r × ℕ)) (i : ℕ) (hi : i < pairs.length),
      (pairs.map Prod.fst).Nodup →
      applyConsts regs pairs (pairs[i]'hi).1 = (pairs[i]'hi).2
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (d, v) :: rest, 0, _, hnd => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      simp only [List.getElem_cons_zero]
      rw [applyConsts, applyConsts_eq_of_not_mem _ rest d
        (fun kv hkv heq => hnd.1 ⟨kv, hkv, heq.symm⟩), Function.update_self]
  | (d, v) :: rest, i + 1, hi, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      exact applyConsts_getElem_of_nodup (Function.update regs d v) rest i (Nat.lt_of_succ_lt_succ hi) hnd.2

theorem constInstrs_dnq {r w maxTime basePC : ℕ} {p : RAMProgram r}
    (pairs : List (Fin r × ℕ)) (c : RAMCfg r)
    (hProg : ProgAt p basePC (constInstrs pairs)) (hpc : c.pc = basePC)
    (hFits : ∀ kv ∈ pairs, Fits w kv.2) (hTime : c.time + pairs.length ≤ maxTime) :
    DetNonQuery w p maxTime c
      ⟨basePC + pairs.length, ⟨applyConsts c.data.regs pairs, c.data.mem⟩,
        c.time + pairs.length, c.queries, c.touched⟩ := by
  induction pairs generalizing basePC c with
  | nil =>
      rcases c with ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩
      dsimp only at hpc
      subst hpc
      simpa [applyConsts] using DetNonQuery.refl (w := w) (p := p) (maxTime := maxTime) _
  | cons kv rest ih =>
      rcases kv with ⟨d, v⟩
      have hp : p[c.pc]? = some (.const d v) := by rw [hpc]; exact ProgAt.head hProg
      have hStep := dnq_const (maxTime := maxTime) c hp (hFits (d, v) List.mem_cons_self)
        (by simp at hTime; omega)
      have hTail : ProgAt p (basePC + 1) (constInstrs rest) := ProgAt.tail hProg
      have hRest := ih (⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩)
        hTail (by simp [hpc])
        (fun x hx => hFits x (List.mem_cons_of_mem _ hx)) (by simp at hTime ⊢; omega)
      simpa [applyConsts, RAMData.set, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hStep.trans hRest

/-- 2-instruction cap check + decrement (`[.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne]`):
branches to `abortPC` if `capR = 0`, otherwise decrements `capR` and falls through to `pc + 2`. -/
theorem capDecFall_dnq {r w maxTime pc abortPC : ℕ} {p : RAMProgram r}
    (capR regZero regOne : Fin r) (c : RAMCfg r)
    (hProg : ProgAt p pc [.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne])
    (hpc : c.pc = pc) (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hFit : Fits w (c.data.regs capR - 1)) (hTime : c.time + 2 ≤ maxTime) :
    if c.data.regs capR = 0 then
      DetNonQuery w p maxTime c ⟨abortPC, c.data, c.time + 1, c.queries, c.touched⟩
    else
      DetNonQuery w p maxTime c
        ⟨pc + 2, c.data.set capR (c.data.regs capR - 1), c.time + 2, c.queries, c.touched⟩ := by
  split_ifs with h0
  · exact dnq_branch_eq_true c (by rw [hpc]; exact ProgAt.head hProg) (by rw [h0, hZ]) (by omega)
  · have d0 : DetNonQuery w p maxTime c ⟨pc + 1, c.data, c.time + 1, c.queries, c.touched⟩ := by
      simpa [hpc] using dnq_branch_eq_false (maxTime := maxTime) c
        (by rw [hpc]; exact ProgAt.head hProg) (by rw [hZ]; exact h0) (by omega)
    have hp1 : p[pc + 1]? = some (.bin .sub capR capR regOne) := by
      have := hProg 1 (by simp); simpa using this
    have d1 : DetNonQuery w p maxTime ⟨pc + 1, c.data, c.time + 1, c.queries, c.touched⟩
        ⟨pc + 2, c.data.set capR (c.data.regs capR - 1), c.time + 2, c.queries, c.touched⟩ := by
      simpa [Nat.add_assoc] using dnq_bin (maxTime := maxTime)
        ⟨pc + 1, c.data, c.time + 1, c.queries, c.touched⟩ hp1 (by simp [RAMBinOp.eval, h1]) hFit
        (by omega)
    exact d0.trans d1

/-- 3-instruction cap check + decrement + jump
(`[.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne, .jump exitPC]`). -/
theorem capDecJump_dnq {r w maxTime pc abortPC exitPC : ℕ} {p : RAMProgram r}
    (capR regZero regOne : Fin r) (c : RAMCfg r)
    (hProg : ProgAt p pc [.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne, .jump exitPC])
    (hpc : c.pc = pc) (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hFit : Fits w (c.data.regs capR - 1)) (hTime : c.time + 3 ≤ maxTime) :
    if c.data.regs capR = 0 then
      DetNonQuery w p maxTime c ⟨abortPC, c.data, c.time + 1, c.queries, c.touched⟩
    else
      DetNonQuery w p maxTime c
        ⟨exitPC, c.data.set capR (c.data.regs capR - 1), c.time + 3, c.queries, c.touched⟩ := by
  have hF : ProgAt p pc [.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne] :=
    (ProgAt.split_append (s₁ := [.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne])
      (s₂ := [.jump exitPC]) hProg).1
  have hDec := capDecFall_dnq (maxTime := maxTime) capR regZero regOne c hF hpc hZ h1 hFit (by omega)
  split_ifs with h0
  · simpa [h0] using hDec
  · simp only [h0, ↓reduceIte] at hDec
    have hp2 : p[pc + 2]? = some (.jump exitPC) := by
      have := hProg 2 (by simp); simpa using this
    exact hDec.trans (dnq_jump _ hp2 (by omega))

/-! ## §3. Register Index `.val` Simp Lemmas & Automatic `Function.update` Reduction -/

/-- Reduces `Function.update f a v b` to `if b.val = a.val then v else f b` so concrete
register `.val` lemmas evaluate arbitrary straight-line register chains with zero manual
`Function.update_of_ne` proofs and without unfolding `sysReg`/`fR`/`fA` outside `.val`. -/
theorem reg_update_apply {n : ℕ} (f : Fin n → ℕ) (a b : Fin n) (v : ℕ) :
    Function.update f a v b = if b.val = a.val then v else f b := by
  by_cases h : b = a
  · subst h; simp
  · have hne : b.val ≠ a.val := fun hv => h (Fin.ext hv)
    simp [Function.update_of_ne h, hne]

theorem ramData_set_regs_ite {n : ℕ} (d : RAMData n) (a b : Fin n) (v : ℕ) :
    (d.set a v).regs b = if b.val = a.val then v else d.regs b :=
  reg_update_apply d.regs a b v

theorem ramData_set_regs_val_eq {n : ℕ} (d : RAMData n) (a b : Fin n) (v : ℕ)
    (h : b.val = a.val) : (d.set a v).regs b = v := by
  simp [ramData_set_regs_ite, h]

theorem ramData_set_regs_val_ne {n : ℕ} (d : RAMData n) (a b : Fin n) (v : ℕ)
    (h : b.val ≠ a.val) : (d.set a v).regs b = d.regs b := by
  simp [ramData_set_regs_ite, h]

theorem reg_ne_of_val {r : ℕ} {a b : Fin r} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

theorem reg_not_mem_of_val {r : ℕ} {a : Fin r} {l : List (Fin r)}
    (h : a.val ∉ l.map Fin.val) : a ∉ l :=
  fun hm => h (List.mem_map.2 ⟨a, hm, rfl⟩)

theorem sysReg_val {r_R r_A k : ℕ} (hk : k < 22) :
    (sysReg (r_R := r_R) (r_A := r_A) k hk).val = k := rfl

theorem capReg_val {r_R r_A : ℕ} (cls : Fin 4) :
    (capReg (r_R := r_R) (r_A := r_A) cls).val = 6 + cls.val := by
  fin_cases cls <;> rfl

theorem fR_val {r_R r_A : ℕ} (i : Fin r_R) :
    (fR (r_R := r_R) (r_A := r_A) i).val = 22 + i.val := rfl

theorem fA_val {r_R r_A : ℕ} (j : Fin r_A) :
    (fA (r_R := r_R) (r_A := r_A) j).val = 22 + r_R + j.val := rfl

/-! ## §4. Generic 4×-Unrolled Ping-Pong Loop Combinator -/

/-- Executes a 4×-unrolled ping-pong loop
`[.branch (.eq idxR endR) remPC] ++ stepA ++ stepB ++ stepA ++ stepB ++ [.jump loopPC]`
from `k` to `q4 = k + 4 * iters` in `≤ (4 * stepLen + 2) * iters + 1` steps. -/
theorem unroll4_loop_dnq {r w maxTime loopPC remPC stepLen q4 : ℕ} {p : RAMProgram r}
    (idxR endR : Fin r) (stepA stepB : RAMProgram r)
    (hLenA : stepA.length = stepLen) (hLenB : stepB.length = stepLen)
    (hProg : ProgAt p loopPC
      ([.branch (.eq idxR endR) remPC] ++ stepA ++ stepB ++ stepA ++ stepB ++ [.jump loopPC]))
    (Inv : ℕ → RAMData r → ℕ → Finset ℕ → Prop)
    (hEqEnd : ∀ k d qs tc, Inv k d qs tc → (d.regs idxR = d.regs endR ↔ k = q4))
    (hStepA : ∀ pc k (c : RAMCfg r), k < q4 → k % 2 = 0 → ProgAt p pc stepA → c.pc = pc →
      Inv k c.data c.queries c.touched → c.time + stepLen ≤ maxTime →
      ∃ c', DetNonQuery w p maxTime c c' ∧ c'.pc = pc + stepLen ∧ c'.time ≤ c.time + stepLen ∧
        Inv (k + 1) c'.data c'.queries c'.touched)
    (hStepB : ∀ pc k (c : RAMCfg r), k < q4 → k % 2 = 1 → ProgAt p pc stepB → c.pc = pc →
      Inv k c.data c.queries c.touched → c.time + stepLen ≤ maxTime →
      ∃ c', DetNonQuery w p maxTime c c' ∧ c'.pc = pc + stepLen ∧ c'.time ≤ c.time + stepLen ∧
        Inv (k + 1) c'.data c'.queries c'.touched) :
    ∀ (iters k : ℕ) (c : RAMCfg r),
      k + 4 * iters = q4 → k % 2 = 0 → c.pc = loopPC →
      Inv k c.data c.queries c.touched →
      c.time + ((4 * stepLen + 2) * iters + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        DetNonQuery w p maxTime c c' ∧
        c'.pc = remPC ∧
        c'.time ≤ c.time + ((4 * stepLen + 2) * iters + 1) ∧
        Inv q4 c'.data c'.queries c'.touched := by
  obtain ⟨h04, hJmp0⟩ := ProgAt.split_append hProg
  obtain ⟨h03, hS4_0⟩ := ProgAt.split_append h04
  obtain ⟨h02, hS3_0⟩ := ProgAt.split_append h03
  obtain ⟨h01, hS2_0⟩ := ProgAt.split_append h02
  obtain ⟨hBr, hS1_0⟩ := ProgAt.split_append h01
  have hS1 : ProgAt p (loopPC + 1) stepA := by simpa [Nat.add_assoc] using hS1_0
  have hS2 : ProgAt p (loopPC + 1 + stepLen) stepB := by
    rw [show loopPC + 1 + stepLen = loopPC + ([RAMInstr.branch (.eq idxR endR) remPC] ++ stepA).length by
      simp [hLenA]; omega]; exact hS2_0
  have hS3 : ProgAt p (loopPC + 1 + 2 * stepLen) stepA := by
    rw [show loopPC + 1 + 2 * stepLen = loopPC + ([RAMInstr.branch (.eq idxR endR) remPC] ++ stepA ++ stepB).length by
      simp [hLenA, hLenB]; omega]; exact hS3_0
  have hS4 : ProgAt p (loopPC + 1 + 3 * stepLen) stepB := by
    rw [show loopPC + 1 + 3 * stepLen = loopPC + ([RAMInstr.branch (.eq idxR endR) remPC] ++ stepA ++ stepB ++ stepA).length by
      simp [hLenA, hLenB]; omega]; exact hS4_0
  have hJmp : ProgAt p (loopPC + 1 + 4 * stepLen) [.jump loopPC] := by
    rw [show loopPC + 1 + 4 * stepLen = loopPC + ([RAMInstr.branch (.eq idxR endR) remPC] ++ stepA ++ stepB ++ stepA ++ stepB).length by
      simp [hLenA, hLenB]; omega]; exact hJmp0
  intro iters
  induction iters with
  | zero =>
      intro k c hk _ hpc hInv hTime
      have hkEq : k = q4 := by omega
      subst hkEq
      refine ⟨⟨remPC, c.data, c.time + 1, c.queries, c.touched⟩,
        dnq_branch_eq_true c (by rw [hpc]; exact ProgAt.head hBr) ((hEqEnd k _ _ _ hInv).2 rfl) (by omega),
        rfl, by dsimp only; omega, hInv⟩
  | succ it' ih =>
      intro k c hk hEven hpc hInv hTime
      have hMul : (4 * stepLen + 2) * (it' + 1) = (4 * stepLen + 2) * it' + (4 * stepLen + 2) := Nat.mul_succ _ _
      have d0 := dnq_branch_eq_false (w := w) (maxTime := maxTime) c
        (by rw [hpc]; exact ProgAt.head hBr)
        (fun h => by have := (hEqEnd k _ _ _ hInv).1 h; omega) (by omega)
      let c₀ : RAMCfg r := ⟨loopPC + 1, c.data, c.time + 1, c.queries, c.touched⟩
      have d0' : DetNonQuery w p maxTime c c₀ := by simpa [c₀, hpc] using d0
      obtain ⟨c₁, d1, hpc1, ht1, hInv1⟩ := hStepA (loopPC + 1) k c₀ (by omega) hEven hS1 rfl hInv (by dsimp [c₀]; omega)
      obtain ⟨c₂, d2, hpc2, ht2, hInv2⟩ := hStepB (loopPC + 1 + stepLen) (k + 1) c₁ (by omega) (by omega) hS2 hpc1 hInv1 (by dsimp [c₀] at ht1; omega)
      obtain ⟨c₃, d3, hpc3, ht3, hInv3⟩ := hStepA (loopPC + 1 + 2 * stepLen) (k + 2) c₂ (by omega) (by omega) hS3 (by omega) hInv2 (by dsimp [c₀] at ht1; omega)
      obtain ⟨c₄, d4, hpc4, ht4, hInv4⟩ := hStepB (loopPC + 1 + 3 * stepLen) (k + 3) c₃ (by omega) (by omega) hS4 (by omega) hInv3 (by dsimp [c₀] at ht1; omega)
      let c₅ : RAMCfg r := ⟨loopPC, c₄.data, c₄.time + 1, c₄.queries, c₄.touched⟩
      have d5 : DetNonQuery w p maxTime c₄ c₅ :=
        dnq_jump c₄ (by rw [show c₄.pc = loopPC + 1 + 4 * stepLen by omega]; exact ProgAt.head hJmp) (by dsimp [c₀] at ht1; omega)
      obtain ⟨c', dRest, hpc', ht', hInv'⟩ := ih (k + 4) c₅ (by omega) (by omega) rfl hInv4 (by dsimp [c₅, c₀] at ht1 ⊢; omega)
      exact ⟨c', d0'.trans (d1.trans (d2.trans (d3.trans (d4.trans (d5.trans dRest))))),
        hpc', by dsimp [c₅, c₀] at ht1 ht' ⊢; omega, hInv'⟩

/-- Executes the 0..3 remainder chain after a 4×-unrolled ping-pong loop:
`[.branch (.eq remR zR) tailPC] ++ stepA ++ [.branch (.eq remR oneR) oddPC] ++ stepB ++ [.branch (.lt remR r3) tailPC] ++ stepA`,
with an optional odd-remainder fixup (`oddPC → tailPC` in `≤ oddCost` steps) converting `Inv` to `InvEnd`. -/
theorem unroll4_rem_dnq {r w maxTime remPC oddPC tailPC stepLen q4 rem oddCost : ℕ} {p : RAMProgram r}
    (remR zR oneR r3 : Fin r) (stepA stepB : RAMProgram r)
    (hB0 : ProgAt p remPC [.branch (.eq remR zR) tailPC])
    (hS1 : ProgAt p (remPC + 1) stepA)
    (hB1 : ProgAt p (remPC + stepLen + 1) [.branch (.eq remR oneR) oddPC])
    (hS2 : ProgAt p (remPC + stepLen + 2) stepB)
    (hB2 : ProgAt p (remPC + 2 * stepLen + 2) [.branch (.lt remR r3) tailPC])
    (hS3 : ProgAt p (remPC + 2 * stepLen + 3) stepA)
    (Inv InvEnd : ℕ → RAMData r → ℕ → Finset ℕ → Prop)
    (hEvenEnd : ∀ k d qs tc, k % 2 = 0 → Inv k d qs tc → InvEnd k d qs tc)
    (hRegs : ∀ k d qs tc, Inv k d qs tc →
      d.regs remR = rem ∧ d.regs zR = 0 ∧ d.regs oneR = 1 ∧ d.regs r3 = 3)
    (hStepA : ∀ pc k (c : RAMCfg r), k < q4 + rem → k % 2 = 0 → ProgAt p pc stepA → c.pc = pc →
      Inv k c.data c.queries c.touched → c.time + stepLen ≤ maxTime →
      ∃ c', DetNonQuery w p maxTime c c' ∧ c'.pc = pc + stepLen ∧ c'.time ≤ c.time + stepLen ∧
        Inv (k + 1) c'.data c'.queries c'.touched)
    (hStepB : ∀ pc k (c : RAMCfg r), k < q4 + rem → k % 2 = 1 → ProgAt p pc stepB → c.pc = pc →
      Inv k c.data c.queries c.touched → c.time + stepLen ≤ maxTime →
      ∃ c', DetNonQuery w p maxTime c c' ∧ c'.pc = pc + stepLen ∧ c'.time ≤ c.time + stepLen ∧
        Inv (k + 1) c'.data c'.queries c'.touched)
    (hOddFix : ∀ k (c : RAMCfg r), k % 2 = 1 → (c.pc = oddPC ∨ c.pc = remPC + 3 * stepLen + 3) →
      Inv k c.data c.queries c.touched → c.time + oddCost ≤ maxTime →
      ∃ c', DetNonQuery w p maxTime c c' ∧ c'.pc = tailPC ∧ c'.time ≤ c.time + oddCost ∧
        InvEnd k c'.data c'.queries c'.touched)
    (hQ4Even : q4 % 2 = 0) (hRemLt : rem < 4) (c : RAMCfg r)
    (hpc : c.pc = remPC) (hInv : Inv q4 c.data c.queries c.touched)
    (hTime : c.time + (stepLen * rem + min (rem + 1) 3 + if rem % 2 = 1 then oddCost else 0) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      DetNonQuery w p maxTime c c' ∧
      c'.pc = tailPC ∧
      c'.time ≤ c.time + (stepLen * rem + min (rem + 1) 3 + if rem % 2 = 1 then oddCost else 0) ∧
      InvEnd (q4 + rem) c'.data c'.queries c'.touched := by
  have ⟨hR0, hZ0, hO0, _⟩ := hRegs q4 _ _ _ hInv
  by_cases hr0 : rem = 0
  · subst hr0
    refine ⟨⟨tailPC, c.data, c.time + 1, c.queries, c.touched⟩,
      dnq_branch_eq_true c (by rw [hpc]; exact ProgAt.head hB0) (by rw [hR0, hZ0]) (by simp at hTime; omega),
      rfl, by simp, hEvenEnd q4 _ _ _ hQ4Even hInv⟩
  · let r0 : RAMCfg r := ⟨remPC + 1, c.data, c.time + 1, c.queries, c.touched⟩
    have d0 : DetNonQuery w p maxTime c r0 := by
      simpa [r0, hpc] using dnq_branch_eq_false (w := w) (maxTime := maxTime) c
        (by rw [hpc]; exact ProgAt.head hB0) (by rw [hR0, hZ0]; exact hr0) (by omega)
    obtain ⟨r1, d1, hpc1, ht1, hInv1⟩ := hStepA (remPC + 1) q4 r0 (by omega) hQ4Even hS1 rfl hInv
      (by dsimp [r0]; have : stepLen ≤ stepLen * rem := Nat.le_mul_of_pos_right _ (by omega); omega)
    have ⟨hR1, _, hO1, _⟩ := hRegs (q4 + 1) _ _ _ hInv1
    by_cases hr1 : rem = 1
    · subst hr1
      let r1b : RAMCfg r := ⟨oddPC, r1.data, r1.time + 1, r1.queries, r1.touched⟩
      have d1b : DetNonQuery w p maxTime r1 r1b :=
        dnq_branch_eq_true r1 (by rw [show r1.pc = remPC + stepLen + 1 by omega]; exact ProgAt.head hB1)
          (by rw [hR1, hO1]) (by dsimp [r0] at ht1; simp at hTime; omega)
      obtain ⟨c', dFix, hpc', ht', hEnd⟩ := hOddFix (q4 + 1) r1b (by omega) (Or.inl rfl) hInv1
        (by dsimp [r1b, r0] at ht1 ⊢; simp at hTime; omega)
      exact ⟨c', d0.trans (d1.trans (d1b.trans dFix)), hpc', by dsimp [r1b, r0] at ht1 ht' ⊢; simp; omega, hEnd⟩
    · let r1b : RAMCfg r := ⟨remPC + stepLen + 2, r1.data, r1.time + 1, r1.queries, r1.touched⟩
      have d1b : DetNonQuery w p maxTime r1 r1b := by
        simpa [r1b, show r1.pc + 1 = remPC + stepLen + 2 by omega] using
          dnq_branch_eq_false (w := w) (maxTime := maxTime) r1
            (by rw [show r1.pc = remPC + stepLen + 1 by omega]; exact ProgAt.head hB1)
            (by rw [hR1, hO1]; exact hr1)
            (by dsimp [r0] at ht1; have : 2 * stepLen ≤ stepLen * rem := by
                  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
                omega)
      obtain ⟨r2, d2, hpc2, ht2, hInv2⟩ := hStepB (remPC + stepLen + 2) (q4 + 1) r1b (by omega) (by omega) hS2 rfl hInv1
        (by dsimp [r1b, r0] at ht1 ⊢; have : 2 * stepLen ≤ stepLen * rem := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
            omega)
      have ⟨hR2, _, _, h3_2⟩ := hRegs (q4 + 2) _ _ _ hInv2
      by_cases hr2 : rem = 2
      · subst hr2
        let c' : RAMCfg r := ⟨tailPC, r2.data, r2.time + 1, r2.queries, r2.touched⟩
        have d2b : DetNonQuery w p maxTime r2 c' :=
          dnq_branch_lt_true r2 (by rw [show r2.pc = remPC + 2 * stepLen + 2 by omega]; exact ProgAt.head hB2)
            (by rw [hR2, h3_2]; decide) (by dsimp [r1b, r0] at ht1 ht2; simp at hTime; omega)
        exact ⟨c', d0.trans (d1.trans (d1b.trans (d2.trans d2b))), rfl,
          by dsimp [c', r1b, r0] at ht1 ht2 ⊢; simp; omega, hEvenEnd (q4 + 2) _ _ _ (by omega) hInv2⟩
      · have hr3 : rem = 3 := by omega
        subst hr3
        let r2b : RAMCfg r := ⟨remPC + 2 * stepLen + 3, r2.data, r2.time + 1, r2.queries, r2.touched⟩
        have d2b : DetNonQuery w p maxTime r2 r2b := by
          simpa [r2b, show r2.pc + 1 = remPC + 2 * stepLen + 3 by omega] using
            dnq_branch_lt_false (w := w) (maxTime := maxTime) r2
              (by rw [show r2.pc = remPC + 2 * stepLen + 2 by omega]; exact ProgAt.head hB2)
              (by rw [hR2, h3_2]; omega) (by dsimp [r1b, r0] at ht1 ht2; simp at hTime; omega)
        obtain ⟨r3c, d3, hpc3, ht3, hInv3⟩ := hStepA (remPC + 2 * stepLen + 3) (q4 + 2) r2b (by omega) (by omega) hS3 rfl hInv2
          (by dsimp [r2b, r1b, r0] at ht1 ht2 ⊢; simp at hTime; omega)
        obtain ⟨c', dFix, hpc', ht', hEnd⟩ := hOddFix (q4 + 3) r3c (by omega)
          (Or.inr (by omega)) hInv3 (by dsimp [r2b, r1b, r0] at ht1 ht2 ht3 ⊢; simp at hTime; omega)
        exact ⟨c', d0.trans (d1.trans (d1b.trans (d2.trans (d2b.trans (d3.trans dFix))))), hpc',
          by dsimp [r2b, r1b, r0] at ht1 ht2 ht3 ht' ⊢; simp; omega, hEnd⟩

/-! ## §5. Lightweight Register Inequality Macro -/

/-- Discharges `r₁ ≠ r₂` for concrete `sysReg` / `fR` / `fA` / `capReg` registers (with optional
extra unfolding lemmas passed in `[...]`). -/
macro "flat_reg_ne" : tactic =>
  `(tactic| (
    intro h
    have h' := congrArg Fin.val h
    simp only [sysReg, fR, fA, capReg, regZero, regOne, regW, regBank, regBankSz,
      regCap0, regCap1, regCap2, regCap3, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regStage,
      regPaused, linkRegs, Fin.val_mk] at h'
    omega))

/-! ## §6. Universal Relocated Deterministic Step Engine (`relocDetStep_dnq`) -/

/-- Selects the 7 deterministic non-query/halt/rand/macro `RAMInstr` constructors. -/
@[expose] def isDetRAMInstr {r : ℕ} : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ | .jump _ | .branch _ _ => true
  | .rand _ _ | .query _ _ _ _ | .halt _ _ | .«macro» _ _ _ _ _ => false

/-- Canonical relocated code emitted for each of the 7 deterministic `RAMInstr` constructors,
covering both banked (`bank = some (tmpR, bkR)`) and direct (`bank = none`) memory relocation. -/
@[expose] def relocDetCode {r₀ r_L : ℕ} (regOf : Fin r₀ → Fin r_L)
    (bank : Option (Fin r_L × Fin r_L))
    (p₀Len basePC faultPC : ℕ) (off : ℕ → ℕ) : RAMInstr r₀ → RAMProgram r_L
  | .const d v => [.const (regOf d) v]
  | .copy d s => [.copy (regOf d) (regOf s)]
  | .bin op d s1 s2 => [.bin op (regOf d) (regOf s1) (regOf s2)]
  | .load d a => match bank with
    | some (tmpR, bkR) => [.bin .add tmpR (regOf a) bkR, .load (regOf d) tmpR]
    | none => [.load (regOf d) (regOf a)]
  | .store a s => match bank with
    | some (tmpR, bkR) => [.bin .add tmpR (regOf a) bkR, .store tmpR (regOf s)]
    | none => [.store (regOf a) (regOf s)]
  | .jump t => [.jump (if t < p₀Len then basePC + off t else faultPC)]
  | .branch (.eq a b) t =>
      [.branch (.eq (regOf a) (regOf b)) (if t < p₀Len then basePC + off t else faultPC)]
  | .branch (.lt a b) t =>
      [.branch (.lt (regOf a) (regOf b)) (if t < p₀Len then basePC + off t else faultPC)]
  | _ => []

theorem relocDetCode_length_le {r₀ r_L : ℕ} (regOf : Fin r₀ → Fin r_L)
    (bank : Option (Fin r_L × Fin r_L)) (p₀Len basePC faultPC : ℕ) (off : ℕ → ℕ)
    (instr : RAMInstr r₀) (hDet : isDetRAMInstr instr = true) :
    (relocDetCode regOf bank p₀Len basePC faultPC off instr).length ≤
      if bank.isSome then 2 else 1 := by
  cases instr with
  | branch cnd _ => cases cnd <;> cases bank <;> simp [relocDetCode]
  | load _ _ | store _ _ => cases bank <;> simp [relocDetCode]
  | const _ _ | copy _ _ | bin _ _ _ _ | jump _ => cases bank <;> simp [relocDetCode]
  | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [isDetRAMInstr] at hDet

theorem relocDetCode_length_none {r₀ r_L : ℕ} (regOf : Fin r₀ → Fin r_L)
    (p₀Len basePC faultPC : ℕ) (off : ℕ → ℕ)
    (instr : RAMInstr r₀) (hDet : isDetRAMInstr instr = true) :
    (relocDetCode regOf none p₀Len basePC faultPC off instr).length = 1 := by
  cases instr with
  | branch cnd _ => cases cnd <;> rfl
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rfl
  | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [isDetRAMInstr] at hDet

/-- Universal single-step simulation of all 7 deterministic `RAMInstr` constructors (`const`,
`copy`, `bin`, `load`, `store`, `jump`, `branch`) for both banked (`bank = some (tmpR, bkR)`)
and direct (`bank = none`, `bankBase = 0`) memory relocation. -/
theorem relocDetStep_dnq {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r₀ r_L w maxTime₀ maxTime_L bankBase bankSize basePC faultPC : ℕ}
    {p₀ : RAMProgram r₀} {p_L : RAMProgram r_L}
    (regOf : Fin r₀ → Fin r_L) (hInj : Function.Injective regOf)
    (bank : Option (Fin r_L × Fin r_L))
    (off : ℕ → ℕ)
    {c₀ : RAMCfg r₀} {c_L : RAMCfg r_L} {instr : RAMInstr r₀}
    (hp₀ : p₀[c₀.pc]? = some instr)
    (hDet : isDetRAMInstr instr = true)
    (hCode : ProgAt p_L c_L.pc (relocDetCode regOf bank p₀.length basePC faultPC off instr))
    (hpcL : c_L.pc = basePC + off c₀.pc)
    (hOffSucc : off (c₀.pc + 1) =
      off c₀.pc + (relocDetCode regOf bank p₀.length basePC faultPC off instr).length)
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i)
    (hMem : ∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u)
    (hBk : ∀ p, bank = some p → c_L.data.regs p.2 = bankBase)
    (hTmpNe : ∀ p i, bank = some p → regOf i ≠ p.1)
    (hDirectZero : bank = none → bankBase = 0)
    (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hTimeL : c_L.time + (relocDetCode regOf bank p₀.length basePC faultPC off instr).length ≤ maxTime_L)
    (hNoFault : ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ ≠ pure .fault)
    (hTouchedLt : ∀ c₀', ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') →
      ∀ x ∈ c₀'.touched, x < bankSize)
    (hNextPcLt : ∀ c₀', ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') →
      c₀'.pc < p₀.length) :
    ∃ (c₀' : RAMCfg r₀) (c_L' : RAMCfg r_L),
      ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') ∧
      DetNonQuery w p₀ maxTime₀ c₀ c₀' ∧
      DetNonQuery w p_L maxTime_L c_L c_L' ∧
      c_L'.pc = basePC + off c₀'.pc ∧
      c_L'.time = c_L.time + (relocDetCode regOf bank p₀.length basePC faultPC off instr).length ∧
      c₀'.time = c₀.time + 1 ∧
      c₀'.time ≤ maxTime₀ ∧
      c_L'.queries = c_L.queries ∧
      (∀ i : Fin r₀, c_L'.data.regs (regOf i) = c₀'.data.regs i) ∧
      (∀ rg : Fin r_L, (∀ i : Fin r₀, rg ≠ regOf i) → (∀ p, bank = some p → rg ≠ p.1) →
        c_L'.data.regs rg = c_L.data.regs rg) ∧
      (∀ u < bankSize, c_L'.data.mem (bankBase + u) = c₀'.data.mem u) ∧
      (∀ a : ℕ, (a < bankBase ∨ bankBase + bankSize ≤ a) → c_L'.data.mem a = c_L.data.mem a) ∧
      c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) := by
  have hPre1 : ramInstrPreCost w RAMMacros.none instr c₀.data.regs = 1 → c₀.time + 1 ≤ maxTime₀ :=
    fun hC => by
      by_contra hN
      exact hNoFault (by unfold ramStepWithin; simp [hp₀, hC, hN])
  have hSetRegs : ∀ (d : Fin r₀) (v : ℕ) (c₁ : RAMCfg r_L),
      (∀ i, c₁.data.regs (regOf i) = c₀.data.regs i) →
      ∀ i, (c₁.data.set (regOf d) v).regs (regOf i) = (c₀.data.set d v).regs i := by
    intro d v c₁ hR i
    by_cases hi : i = d
    · subst hi; simp [RAMData.set]
    · simp [RAMData.set, Function.update_of_ne hi, Function.update_of_ne (hInj.ne hi), hR i]
  cases instr with
  | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [isDetRAMInstr] at hDet
  | const d v =>
      have ht0 : c₀.time + 1 ≤ maxTime₀ := hPre1 rfl
      have hv : Fits w v := by
        by_contra hN
        exact hNoFault (by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht0, hN])
      have hpL : p_L[c_L.pc]? = some (.const (regOf d) v) := by
        simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
      let c₀' : RAMCfg r₀ := ⟨c₀.pc + 1, c₀.data.set d v, c₀.time + 1, c₀.queries, c₀.touched⟩
      let c_L' : RAMCfg r_L := ⟨c_L.pc + 1, c_L.data.set (regOf d) v, c_L.time + 1, c_L.queries, c_L.touched⟩
      exact ⟨c₀', c_L', by simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, hv, c₀'],
        dnq_const c₀ hp₀ hv ht0, dnq_const c_L hpL hv (by simpa [relocDetCode] using hTimeL),
        by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_singleton] at hOffSucc; omega,
        by simp [c_L', relocDetCode], rfl, ht0, rfl, hSetRegs d v c_L hRegs,
        fun rg hNR _ => by simp [c_L', RAMData.set, Function.update_of_ne (hNR d)],
        hMem, fun _ _ => rfl, Finset.subset_union_left⟩
  | copy d s =>
      have ht0 : c₀.time + 1 ≤ maxTime₀ := hPre1 rfl
      have hpL : p_L[c_L.pc]? = some (.copy (regOf d) (regOf s)) := by
        simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
      let c₀' : RAMCfg r₀ := ⟨c₀.pc + 1, c₀.data.set d (c₀.data.regs s), c₀.time + 1, c₀.queries, c₀.touched⟩
      let c_L' : RAMCfg r_L := ⟨c_L.pc + 1, c_L.data.set (regOf d) (c₀.data.regs s), c_L.time + 1, c_L.queries, c_L.touched⟩
      exact ⟨c₀', c_L', by simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, c₀'],
        dnq_copy c₀ hp₀ rfl ht0, dnq_copy c_L hpL (hRegs s) (by simpa [relocDetCode] using hTimeL),
        by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_singleton] at hOffSucc; omega,
        by simp [c_L', relocDetCode], rfl, ht0, rfl, hSetRegs d _ c_L hRegs,
        fun rg hNR _ => by simp [c_L', RAMData.set, Function.update_of_ne (hNR d)],
        hMem, fun _ _ => rfl, Finset.subset_union_left⟩
  | bin op d s1 s2 =>
      have ht0 : c₀.time + 1 ≤ maxTime₀ := hPre1 rfl
      let v := op.eval (c₀.data.regs s1) (c₀.data.regs s2)
      have hv : Fits w v := by
        by_contra hN
        exact hNoFault (by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht0, v, hN])
      have hpL : p_L[c_L.pc]? = some (.bin op (regOf d) (regOf s1) (regOf s2)) := by
        simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
      let c₀' : RAMCfg r₀ := ⟨c₀.pc + 1, c₀.data.set d v, c₀.time + 1, c₀.queries, c₀.touched⟩
      let c_L' : RAMCfg r_L := ⟨c_L.pc + 1, c_L.data.set (regOf d) v, c_L.time + 1, c_L.queries, c_L.touched⟩
      exact ⟨c₀', c_L', by simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, v, hv, c₀'],
        dnq_bin c₀ hp₀ rfl hv ht0,
        dnq_bin c_L hpL (by rw [hRegs s1, hRegs s2]) hv (by simpa [relocDetCode] using hTimeL),
        by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_singleton] at hOffSucc; omega,
        by simp [c_L', relocDetCode], rfl, ht0, rfl, hSetRegs d v c_L hRegs,
        fun rg hNR _ => by simp [c_L', RAMData.set, Function.update_of_ne (hNR d)],
        hMem, fun _ _ => rfl, Finset.subset_union_left⟩
  | load d a =>
      have ht0 : c₀.time + 1 ≤ maxTime₀ := hPre1 rfl
      let addr := c₀.data.regs a
      let val := c₀.data.mem addr
      let c₀' : RAMCfg r₀ := ⟨c₀.pc + 1, c₀.data.set d val, c₀.time + 1, c₀.queries, insert addr c₀.touched⟩
      have hSW : ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') := by
        simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, addr, val, c₀']
      have hALt : addr < bankSize := hTouchedLt c₀' hSW addr (Finset.mem_insert_self _ _)
      cases bank with
      | none =>
          have hB0 : bankBase = 0 := hDirectZero rfl
          subst hB0
          have hpL : p_L[c_L.pc]? = some (.load (regOf d) (regOf a)) := by
            simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
          let c_L' : RAMCfg r_L := ⟨c_L.pc + 1, c_L.data.set (regOf d) val, c_L.time + 1, c_L.queries, insert addr c_L.touched⟩
          exact ⟨c₀', c_L', hSW, dnq_load c₀ hp₀ rfl rfl ht0,
            dnq_load c_L hpL (hRegs a) (by simpa [addr, val] using hMem addr hALt) (by simpa [relocDetCode] using hTimeL),
            by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_singleton] at hOffSucc; omega,
            by simp [c_L', relocDetCode], rfl, ht0, rfl, hSetRegs d val c_L hRegs,
            fun rg hNR _ => by simp [c_L', RAMData.set, Function.update_of_ne (hNR d)],
            hMem, fun _ _ => rfl,
            fun x hx => (Finset.mem_insert.1 hx).elim
              (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩))
              (Finset.mem_union_left _)⟩
      | some p =>
          rcases p with ⟨tmpR, bkR⟩
          have hp0 : p_L[c_L.pc]? = some (.bin .add tmpR (regOf a) bkR) := by
            simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
          have hp1 : p_L[c_L.pc + 1]? = some (.load (regOf d) tmpR) := by
            simpa [relocDetCode] using hCode 1 (by simp [relocDetCode])
          have hT2 : c_L.time + 2 ≤ maxTime_L := by simpa [relocDetCode] using hTimeL
          let c_L1 : RAMCfg r_L := ⟨c_L.pc + 1, c_L.data.set tmpR (addr + bankBase), c_L.time + 1, c_L.queries, c_L.touched⟩
          let c_L' : RAMCfg r_L := ⟨c_L.pc + 2, c_L1.data.set (regOf d) val, c_L1.time + 1, c_L1.queries, insert (addr + bankBase) c_L1.touched⟩
          have d0 : DetNonQuery w p_L maxTime_L c_L c_L1 :=
            dnq_bin c_L hp0 (by simp [RAMBinOp.eval, hRegs a, hBk _ rfl, addr]) (by unfold Fits; omega) (by omega)
          have d1 : DetNonQuery w p_L maxTime_L c_L1 c_L' :=
            dnq_load c_L1 hp1 (by simp [c_L1, RAMData.set])
              (by dsimp [c_L1, val]; rw [Nat.add_comm]; exact hMem addr hALt) (by dsimp [c_L1]; omega)
          have hR1 : ∀ i, c_L1.data.regs (regOf i) = c₀.data.regs i := fun i => by
            simp [c_L1, RAMData.set, Function.update_of_ne (hTmpNe _ i rfl), hRegs i]
          exact ⟨c₀', c_L', hSW, dnq_load c₀ hp₀ rfl rfl ht0, d0.trans d1,
            by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_cons, List.length_nil] at hOffSucc; omega,
            by simp [c_L', c_L1, relocDetCode], rfl, ht0, rfl, hSetRegs d val c_L1 hR1,
            fun rg hNR hNT => by
              simp [c_L', c_L1, RAMData.set, Function.update_of_ne (hNR d), Function.update_of_ne (hNT _ rfl)],
            hMem, fun _ _ => rfl,
            fun x hx => (Finset.mem_insert.1 hx).elim
              (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
              (Finset.mem_union_left _)⟩
  | store a s =>
      have ht0 : c₀.time + 1 ≤ maxTime₀ := hPre1 rfl
      let addr := c₀.data.regs a
      let val := c₀.data.regs s
      let c₀' : RAMCfg r₀ := ⟨c₀.pc + 1, ⟨c₀.data.regs, Function.update c₀.data.mem addr val⟩,
        c₀.time + 1, c₀.queries, insert addr c₀.touched⟩
      have hSW : ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') := by
        simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, addr, val, c₀']
      have hALt : addr < bankSize := hTouchedLt c₀' hSW addr (Finset.mem_insert_self _ _)
      cases bank with
      | none =>
          have hB0 : bankBase = 0 := hDirectZero rfl
          subst hB0
          have hpL : p_L[c_L.pc]? = some (.store (regOf a) (regOf s)) := by
            simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
          let c_L' : RAMCfg r_L := ⟨c_L.pc + 1, ⟨c_L.data.regs, Function.update c_L.data.mem addr val⟩,
            c_L.time + 1, c_L.queries, insert addr c_L.touched⟩
          exact ⟨c₀', c_L', hSW, dnq_store c₀ hp₀ rfl rfl ht0,
            dnq_store c_L hpL (hRegs a) (hRegs s) (by simpa [relocDetCode] using hTimeL),
            by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_singleton] at hOffSucc; omega,
            by simp [c_L', relocDetCode], rfl, ht0, rfl, hRegs, fun _ _ _ => rfl,
            fun u hu => by
              dsimp [c_L', c₀']
              by_cases hEq : u = addr
              · subst hEq; simp
              · simpa [Function.update_of_ne hEq] using hMem u hu,
            fun x hx => by dsimp [c_L']; exact Function.update_of_ne (by omega) _ _,
            fun x hx => (Finset.mem_insert.1 hx).elim
              (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩))
              (Finset.mem_union_left _)⟩
      | some p =>
          rcases p with ⟨tmpR, bkR⟩
          have hp0 : p_L[c_L.pc]? = some (.bin .add tmpR (regOf a) bkR) := by
            simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
          have hp1 : p_L[c_L.pc + 1]? = some (.store tmpR (regOf s)) := by
            simpa [relocDetCode] using hCode 1 (by simp [relocDetCode])
          have hT2 : c_L.time + 2 ≤ maxTime_L := by simpa [relocDetCode] using hTimeL
          let c_L1 : RAMCfg r_L := ⟨c_L.pc + 1, c_L.data.set tmpR (addr + bankBase), c_L.time + 1, c_L.queries, c_L.touched⟩
          let c_L' : RAMCfg r_L := ⟨c_L.pc + 2, ⟨c_L1.data.regs, Function.update c_L1.data.mem (addr + bankBase) val⟩,
            c_L1.time + 1, c_L1.queries, insert (addr + bankBase) c_L1.touched⟩
          have d0 : DetNonQuery w p_L maxTime_L c_L c_L1 :=
            dnq_bin c_L hp0 (by simp [RAMBinOp.eval, hRegs a, hBk _ rfl, addr]) (by unfold Fits; omega) (by omega)
          have d1 : DetNonQuery w p_L maxTime_L c_L1 c_L' :=
            dnq_store c_L1 hp1 (by simp [c_L1, RAMData.set])
              (by simp [c_L1, RAMData.set, Function.update_of_ne (hTmpNe _ s rfl), hRegs s, val])
              (by dsimp [c_L1]; omega)
          exact ⟨c₀', c_L', hSW, dnq_store c₀ hp₀ rfl rfl ht0, d0.trans d1,
            by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_cons, List.length_nil] at hOffSucc; omega,
            by simp [c_L', c_L1, relocDetCode], rfl, ht0, rfl,
            fun i => by simp [c_L', c_L1, c₀', RAMData.set, Function.update_of_ne (hTmpNe _ i rfl), hRegs i],
            fun rg _ hNT => by simp [c_L', c_L1, RAMData.set, Function.update_of_ne (hNT _ rfl)],
            fun u hu => by
              dsimp [c_L', c_L1, c₀']
              by_cases hEq : u = addr
              · subst hEq; rw [Nat.add_comm, Function.update_self, Function.update_self]
              · rw [Function.update_of_ne (by omega), Function.update_of_ne hEq]; exact hMem u hu,
            fun x hx => by dsimp [c_L', c_L1]; exact Function.update_of_ne (by rcases hx with h | h <;> omega) _ _,
            fun x hx => (Finset.mem_insert.1 hx).elim
              (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
              (Finset.mem_union_left _)⟩
  | jump t =>
      have ht0 : c₀.time + 1 ≤ maxTime₀ := hPre1 rfl
      let c₀' : RAMCfg r₀ := ⟨t, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩
      have hSW : ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') := by
        simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, c₀']
      have htLt : t < p₀.length := hNextPcLt c₀' hSW
      have hpL : p_L[c_L.pc]? = some (.jump (basePC + off t)) := by
        simpa [relocDetCode, htLt] using hCode 0 (by simp [relocDetCode])
      let c_L' : RAMCfg r_L := ⟨basePC + off t, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      exact ⟨c₀', c_L', hSW, dnq_jump c₀ hp₀ ht0,
        dnq_jump c_L hpL (by simpa [relocDetCode] using hTimeL),
        rfl, by simp [c_L', relocDetCode], rfl, ht0, rfl, hRegs, fun _ _ _ => rfl, hMem,
        fun _ _ => rfl, Finset.subset_union_left⟩
  | branch cnd t =>
      have ht0 : c₀.time + 1 ≤ maxTime₀ := hPre1 rfl
      cases cnd with
      | eq r1 r2 =>
          have hpL : p_L[c_L.pc]? = some (.branch (.eq (regOf r1) (regOf r2))
              (if t < p₀.length then basePC + off t else faultPC)) := by
            simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
          by_cases hEq : c₀.data.regs r1 = c₀.data.regs r2
          · let c₀' : RAMCfg r₀ := ⟨t, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩
            have hSW : ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') := by
              simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, hEq, c₀']
            have htLt : t < p₀.length := hNextPcLt c₀' hSW
            let c_L' : RAMCfg r_L := ⟨basePC + off t, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
            exact ⟨c₀', c_L', hSW, dnq_branch_eq_true c₀ hp₀ hEq ht0,
              dnq_branch_eq_true c_L (by simpa [htLt] using hpL) (by rw [hRegs r1, hRegs r2, hEq])
                (by simpa [relocDetCode] using hTimeL),
              rfl, by simp [c_L', relocDetCode], rfl, ht0, rfl, hRegs, fun _ _ _ => rfl, hMem,
              fun _ _ => rfl, Finset.subset_union_left⟩
          · let c₀' : RAMCfg r₀ := ⟨c₀.pc + 1, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩
            have hSW : ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') := by
              simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, hEq, c₀']
            let c_L' : RAMCfg r_L := ⟨c_L.pc + 1, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
            exact ⟨c₀', c_L', hSW, dnq_branch_eq_false c₀ hp₀ hEq ht0,
              dnq_branch_eq_false c_L hpL (by rw [hRegs r1, hRegs r2]; exact hEq)
                (by simpa [relocDetCode] using hTimeL),
              by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_singleton] at hOffSucc; omega,
              by simp [c_L', relocDetCode], rfl, ht0, rfl, hRegs, fun _ _ _ => rfl, hMem,
              fun _ _ => rfl, Finset.subset_union_left⟩
      | lt r1 r2 =>
          have hpL : p_L[c_L.pc]? = some (.branch (.lt (regOf r1) (regOf r2))
              (if t < p₀.length then basePC + off t else faultPC)) := by
            simpa [relocDetCode] using hCode 0 (by simp [relocDetCode])
          by_cases hLt : c₀.data.regs r1 < c₀.data.regs r2
          · let c₀' : RAMCfg r₀ := ⟨t, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩
            have hSW : ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') := by
              simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, hLt, c₀']
            have htLt : t < p₀.length := hNextPcLt c₀' hSW
            let c_L' : RAMCfg r_L := ⟨basePC + off t, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
            exact ⟨c₀', c_L', hSW, dnq_branch_lt_true c₀ hp₀ hLt ht0,
              dnq_branch_lt_true c_L (by simpa [htLt] using hpL) (by rw [hRegs r1, hRegs r2]; exact hLt)
                (by simpa [relocDetCode] using hTimeL),
              rfl, by simp [c_L', relocDetCode], rfl, ht0, rfl, hRegs, fun _ _ _ => rfl, hMem,
              fun _ _ => rfl, Finset.subset_union_left⟩
          · let c₀' : RAMCfg r₀ := ⟨c₀.pc + 1, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩
            have hSW : ramStepWithin (spec := G) w RAMMacros.none maxTime₀ p₀ c₀ = pure (.next c₀') := by
              simp [ramStepWithin, ramStep, hp₀, ramInstrPreCost, ht0, hLt, c₀']
            let c_L' : RAMCfg r_L := ⟨c_L.pc + 1, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
            exact ⟨c₀', c_L', hSW, dnq_branch_lt_false c₀ hp₀ hLt ht0,
              dnq_branch_lt_false c_L hpL (by rw [hRegs r1, hRegs r2]; exact hLt)
                (by simpa [relocDetCode] using hTimeL),
              by dsimp [c_L', c₀']; simp only [relocDetCode, List.length_singleton] at hOffSucc; omega,
              by simp [c_L', relocDetCode], rfl, ht0, rfl, hRegs, fun _ _ _ => rfl, hMem,
              fun _ _ => rfl, Finset.subset_union_left⟩

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
