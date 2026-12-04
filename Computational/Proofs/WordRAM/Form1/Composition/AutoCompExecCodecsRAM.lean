/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.NativeRelocCap  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Shared Word-RAM Deterministic Execution, Straight-Line Symbolic Stepper, & Binary-Tree Engine (`AutoCompExecCodecsRAM`)

Untrusted, proofs only (`Computational/Proofs/`). Provides shared infrastructure across the
`Form1/Composition` Word-RAM execution and linker proofs:

1. **`DetNonQuery` & primitive step rules:** reflexive-transitive deterministic non-`.query`
   `ramStepWithin` chains, `.trans`, `.ramExec_eq`, `.preserves_ramDataFits`, and single-instruction
   `dnq_*` constructors.
2. **Proof-producing straight-line symbolic executor (`straightStep1`, `straightExec`,
   `StraightSafe`):** executes arbitrary straight-line segments (`.const`, `.copy`, `.bin`,
   `.load`, `.store`, fall-through `.branch`) in one shot (`detNonQuery_of_straightExec`,
   `ramExec_of_straightExec`), with automatic `.pc`/`.time`/`.queries`, register-frame
   (`straightExec_reg_of_not_mem`), memory-frame (`straightExec_mem_of_noStore`,
   `straightExec_mem_of_ne`), `touched` bound (`straightExec_touched_of_noMem`,
   `straightExec_touched_lt`), and `RAMDataFits` (`straightExec_ramDataFits`) preservation.
3. **Universal halt-probe lifting (`detNonQuery_of_halt_probe`), `binTreeAux_detNonQuery`, and
   `ramInstrBits_binTree_le`**, deduplicated across `PrefixSessExec`, `ModelAdvKLink`, and
   `PrefixSessLinker`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompExecCodecsRAM

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep ShortAnsAt natFieldBits ramInstrBits ramInstrPreCost ramRunHaltsAt
  ramStep ramStepWithin restrictAnsAt supportAnsAt unpackWords wordsFor)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode IsRelocPreservedReg PhaseRel
  RAMDataFits capReg capReg_ne_other_sys exec_bin exec_branch_eq_false exec_branch_eq_true
  exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump exec_load exec_store fR
  fR_injective linkRegs queryAddrPre ramDataFits_ramStepWithin regBank regBankSz regOne regOutLen regOutPtr
  regTmp1 regTmp2 regZero relocHaltCode relocInstr relocInstrLen relocOff relocOff_succ_of_lt
  relocProg relocProg_progAt relocTarget supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fR
  unpackWords_length unpackWords_zero wordsFor_zero)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux natFieldBits_le_of_lt_pow
  ramExec ramExec_det_halt ramExec_eq_none_of_le ramExec_step)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (pc_lt_length_of_ramRunHaltsAt)

/-! ## 1. `DetNonQuery` & Single-Instruction Constructors -/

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

theorem DetNonQuery.preserves_ramDataFits {r w maxTime : ℕ} {p : RAMProgram r} {c₁ c₂ : RAMCfg r}
    (h : DetNonQuery w p maxTime c₁ c₂) (hFits : RAMDataFits w c₁.data) :
    RAMDataFits w c₂.data := by
  induction h with
  | refl => exact hFits
  | @step c c' _ _ _ hSW _ ih =>
      apply ih
      have hMem : RAMStep.next c' ∈
          support (ramStepWithin (spec := unifSpec) w RAMMacros.none maxTime p c) := by
        rw [hSW (spec := unifSpec)]; simp
      exact (ramDataFits_ramStepWithin hFits hMem).1 c' rfl

theorem dnq_const {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r) {d : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.const d v)) (hF : Fits w v) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, hF, hT]

theorem dnq_copy {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r) {d s : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.copy d s)) (hv : c.data.regs s = v) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, hv, hT]

theorem dnq_bin {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {op : RAMBinOp} {d i j : Fin r} {v : ℕ}
    (hp : p[c.pc]? = some (.bin op d i j))
    (hv : op.eval (c.data.regs i) (c.data.regs j) = v)
    (hF : Fits w v) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, hv, hF, hT]

theorem dnq_load {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {d a : Fin r} {addr v : ℕ}
    (hp : p[c.pc]? = some (.load d a)) (ha : c.data.regs a = addr) (hv : c.data.mem addr = v)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c
      ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, insert addr c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, ha, hv, hT]

theorem dnq_store {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {a s : Fin r} {addr v : ℕ}
    (hp : p[c.pc]? = some (.store a s)) (ha : c.data.regs a = addr) (hv : c.data.regs s = v)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c
      ⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem addr v⟩, c.time + 1, c.queries,
        insert addr c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, ha, hv, hT]

theorem dnq_jump {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r) {t : ℕ}
    (hp : p[c.pc]? = some (.jump t)) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨t, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, hT]

theorem dnq_branch_eq_true {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq i j) t)) (heq : c.data.regs i = c.data.regs j)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨t, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, heq, hT]

theorem dnq_branch_eq_false {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq i j) t)) (hne : c.data.regs i ≠ c.data.regs j)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, hne, hT]

theorem dnq_branch_lt_true {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.lt i j) t)) (hlt : c.data.regs i < c.data.regs j)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨t, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, hlt, hT]

theorem dnq_branch_lt_false {r w maxTime : ℕ} {p : RAMProgram r} (c : RAMCfg r)
    {i j : Fin r} {t : ℕ}
    (hp : p[c.pc]? = some (.branch (.lt i j) t)) (hnlt : ¬ c.data.regs i < c.data.regs j)
    (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c ⟨c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩ := by
  refine .step (by omega) (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {ι} {spec} _ _ => ?_) (.refl _)
  unfold ramStepWithin ramStep
  simp [hp, ramInstrPreCost, hnlt, hT]

/-! ## 2. Proof-Producing Straight-Line Symbolic Executor & Automatic Frame Lemmas -/

/-- One-instruction symbolic state transition for straight-line Word-RAM instructions
(`.const`, `.copy`, `.bin`, `.load`, `.store`, and fall-through `.branch`). -/
@[expose] def straightStep1 {r : ℕ} (ins : RAMInstr r) (c : RAMCfg r) : RAMCfg r :=
  match ins with
  | .const d v => ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩
  | .copy d s => ⟨c.pc + 1, c.data.set d (c.data.regs s), c.time + 1, c.queries, c.touched⟩
  | .bin op d i j =>
      ⟨c.pc + 1, c.data.set d (op.eval (c.data.regs i) (c.data.regs j)),
        c.time + 1, c.queries, c.touched⟩
  | .load d a =>
      ⟨c.pc + 1, c.data.set d (c.data.mem (c.data.regs a)),
        c.time + 1, c.queries, insert (c.data.regs a) c.touched⟩
  | .store a s =>
      ⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
        c.time + 1, c.queries, insert (c.data.regs a) c.touched⟩
  | .branch _ _ => ⟨c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩
  | _ => c

/-- Single-instruction safety & fall-through precondition for `straightStep1`. -/
@[expose] def StraightSafe1 {r : ℕ} (w : ℕ) (ins : RAMInstr r) (c : RAMCfg r) : Prop :=
  match ins with
  | .const _ v => Fits w v
  | .copy _ _ => True
  | .bin op _ i j => Fits w (op.eval (c.data.regs i) (c.data.regs j))
  | .load _ _ => True
  | .store _ _ => True
  | .branch (.eq i j) _ => c.data.regs i ≠ c.data.regs j
  | .branch (.lt i j) _ => ¬ c.data.regs i < c.data.regs j
  | _ => False

/-- Symbolic straight-line execution of an instruction list `seg` starting at `c`. -/
@[expose] def straightExec {r : ℕ} : List (RAMInstr r) → RAMCfg r → RAMCfg r
  | [], c => c
  | ins :: rest, c => straightExec rest (straightStep1 ins c)

/-- Cumulative straight-line safety precondition across `seg`. -/
@[expose] def StraightSafe {r : ℕ} (w : ℕ) : List (RAMInstr r) → RAMCfg r → Prop
  | [], _ => True
  | ins :: rest, c => StraightSafe1 w ins c ∧ StraightSafe w rest (straightStep1 ins c)

/-- Destination register (if any) written by a straight-line instruction. -/
@[expose] def writtenReg1 {r : ℕ} : RAMInstr r → Option (Fin r)
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => some d
  | _ => none

/-- All registers written by any instruction in `seg`. -/
@[expose] def writtenRegs {r : ℕ} : List (RAMInstr r) → List (Fin r)
  | [] => []
  | ins :: rest =>
      match writtenReg1 ins with
      | some d => d :: writtenRegs rest
      | none => writtenRegs rest

/-- Decidable check that `seg` contains no `.store` instruction. -/
@[expose] def isNoStore1 {r : ℕ} : RAMInstr r → Bool
  | .store _ _ => false
  | _ => true

/-- Decidable check that `seg` contains no memory (`.load` / `.store`) instruction. -/
@[expose] def isNoMem1 {r : ℕ} : RAMInstr r → Bool
  | .load _ _ | .store _ _ => false
  | _ => true

/-- Every `.load` / `.store` address executed along `seg` is `< B`. -/
@[expose] def MemAddrsLt {r : ℕ} (B : ℕ) : List (RAMInstr r) → RAMCfg r → Prop
  | [], _ => True
  | ins :: rest, c =>
      (match ins with
       | .load _ a | .store a _ => c.data.regs a < B
       | _ => True) ∧
      MemAddrsLt B rest (straightStep1 ins c)

/-- Every `.store` address executed along `seg` differs from `a`. -/
@[expose] def StoreAddrsNe {r : ℕ} (a : ℕ) : List (RAMInstr r) → RAMCfg r → Prop
  | [], _ => True
  | ins :: rest, c =>
      (match ins with
       | .store rA _ => c.data.regs rA ≠ a
       | _ => True) ∧
      StoreAddrsNe a rest (straightStep1 ins c)

theorem straightExec_append {r : ℕ} (seg₁ seg₂ : List (RAMInstr r)) (c : RAMCfg r) :
    straightExec (seg₁ ++ seg₂) c = straightExec seg₂ (straightExec seg₁ c) := by
  induction seg₁ generalizing c with
  | nil => rfl
  | cons ins rest ih => exact ih (straightStep1 ins c)

theorem straightSafe_append {r w : ℕ} (seg₁ seg₂ : List (RAMInstr r)) (c : RAMCfg r) :
    StraightSafe w (seg₁ ++ seg₂) c ↔
      StraightSafe w seg₁ c ∧ StraightSafe w seg₂ (straightExec seg₁ c) := by
  induction seg₁ generalizing c with
  | nil => simp [StraightSafe, straightExec]
  | cons ins rest ih =>
      simp only [List.cons_append, StraightSafe, straightExec, ih, and_assoc]

theorem dnq_straightStep1 {r w maxTime : ℕ} {p : RAMProgram r} {ins : RAMInstr r} {c : RAMCfg r}
    (hp : p[c.pc]? = some ins) (hSafe : StraightSafe1 w ins c) (hT : c.time + 1 ≤ maxTime) :
    DetNonQuery w p maxTime c (straightStep1 ins c) := by
  cases ins with
  | const d v => exact dnq_const c hp hSafe hT
  | copy d s => exact dnq_copy c hp rfl hT
  | bin op d i j => exact dnq_bin c hp rfl hSafe hT
  | load d a => exact dnq_load c hp rfl rfl hT
  | store a s => exact dnq_store c hp rfl rfl hT
  | branch cnd t =>
      cases cnd with
      | eq i j => exact dnq_branch_eq_false c hp hSafe hT
      | lt i j => exact dnq_branch_lt_false c hp hSafe hT
  | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
      exact False.elim hSafe

theorem straightStep1_pc {r w : ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (hSafe : StraightSafe1 w ins c) : (straightStep1 ins c).pc = c.pc + 1 := by
  cases ins with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ => rfl
  | branch cnd _ => cases cnd <;> rfl
  | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => exact False.elim hSafe

theorem straightStep1_time {r w : ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (hSafe : StraightSafe1 w ins c) : (straightStep1 ins c).time = c.time + 1 := by
  cases ins with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ => rfl
  | branch cnd _ => cases cnd <;> rfl
  | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => exact False.elim hSafe

theorem straightStep1_queries {r w : ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (hSafe : StraightSafe1 w ins c) : (straightStep1 ins c).queries = c.queries := by
  cases ins with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ => rfl
  | branch cnd _ => cases cnd <;> rfl
  | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => exact False.elim hSafe

/-- Master 1-shot straight-line `DetNonQuery` theorem: executes an arbitrary straight-line segment
`seg` placed at `c.pc` in one call. -/
theorem detNonQuery_of_straightExec {r w maxTime : ℕ} {p : RAMProgram r}
    {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hProg : ProgAt p c.pc seg)
    (hSafe : StraightSafe w seg c)
    (hTime : c.time + seg.length ≤ maxTime) :
    DetNonQuery w p maxTime c (straightExec seg c) := by
  induction seg generalizing c with
  | nil => exact .refl c
  | cons ins rest ih =>
      have hp0 : p[c.pc]? = some ins := by
        have h0 := hProg 0 (by simp)
        simpa [Nat.add_zero] using h0
      have hStep := dnq_straightStep1 (maxTime := maxTime) hp0 hSafe.1 (by simp at hTime; omega)
      have hRestProg : ProgAt p (straightStep1 ins c).pc rest := by
        intro i hi
        rw [straightStep1_pc hSafe.1]
        have h1 := hProg (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
      have hRestTime : (straightStep1 ins c).time + rest.length ≤ maxTime := by
        rw [straightStep1_time hSafe.1]; simp at hTime; omega
      exact hStep.trans (ih hRestProg hSafe.2 hRestTime)

/-- Master 1-shot straight-line `ramExec` theorem (direct corollary of `detNonQuery_of_straightExec`). -/
theorem ramExec_of_straightExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hProg : ProgAt p c.pc seg) (hSafe : StraightSafe w seg c)
    (hTime : c.time + seg.length ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime (straightExec seg c) :=
  (detNonQuery_of_straightExec hProg hSafe hTime).ramExec_eq

theorem straightExec_pc {r w : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hSafe : StraightSafe w seg c) : (straightExec seg c).pc = c.pc + seg.length := by
  induction seg generalizing c with
  | nil => simp [straightExec]
  | cons ins rest ih =>
      simp only [straightExec, List.length_cons, ih hSafe.2, straightStep1_pc hSafe.1]
      omega

theorem straightExec_time {r w : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hSafe : StraightSafe w seg c) : (straightExec seg c).time = c.time + seg.length := by
  induction seg generalizing c with
  | nil => simp [straightExec]
  | cons ins rest ih =>
      simp only [straightExec, List.length_cons, ih hSafe.2, straightStep1_time hSafe.1]
      omega

theorem straightExec_queries {r w : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hSafe : StraightSafe w seg c) : (straightExec seg c).queries = c.queries := by
  induction seg generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      rw [straightExec, ih hSafe.2, straightStep1_queries hSafe.1]

/-- Automatic register-frame lemma: any register not in `writtenRegs seg` is unchanged. -/
theorem straightExec_reg_of_not_mem {r w : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r}
    {rg : Fin r} (hSafe : StraightSafe w seg c) (hNot : rg ∉ writtenRegs seg) :
    (straightExec seg c).data.regs rg = c.data.regs rg := by
  induction seg generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      cases ins with
      | const d v | copy d _ | bin _ d _ _ | load d _ =>
          simp only [writtenRegs, writtenReg1, List.mem_cons, not_or] at hNot
          rw [straightExec, ih hSafe.2 hNot.2]
          simp [straightStep1, RAMData.set, Function.update_of_ne hNot.1]
      | store _ _ =>
          simp only [writtenRegs, writtenReg1] at hNot
          rw [straightExec, ih hSafe.2 hNot]; rfl
      | branch cnd _ =>
          simp only [writtenRegs, writtenReg1] at hNot
          rw [straightExec, ih hSafe.2 hNot]
          cases cnd <;> rfl
      | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          exact False.elim hSafe.1

/-- Automatic memory-frame lemma when `seg` has no `.store` instruction. -/
theorem straightExec_mem_of_noStore {r w : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hSafe : StraightSafe w seg c) (hNS : seg.all isNoStore1 = true) :
    (straightExec seg c).data.mem = c.data.mem := by
  induction seg generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hNS
      rw [straightExec, ih hSafe.2 hNS.2]
      cases ins with
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ => rfl
      | branch cnd _ => cases cnd <;> rfl
      | store _ _ => simp [isNoStore1] at hNS
      | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          exact False.elim hSafe.1

/-- Automatic pointwise memory-frame lemma: memory at `a` is unchanged if no `.store` targets `a`. -/
theorem straightExec_mem_of_ne {r w : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r} {a : ℕ}
    (hSafe : StraightSafe w seg c) (hNe : StoreAddrsNe a seg c) :
    (straightExec seg c).data.mem a = c.data.mem a := by
  induction seg generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      rw [straightExec, ih hSafe.2 hNe.2]
      cases ins with
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ => rfl
      | branch cnd _ => cases cnd <;> rfl
      | store rA s =>
          have hne : a ≠ c.data.regs rA := Ne.symm hNe.1
          simp [straightStep1, Function.update_of_ne hne]
      | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          exact False.elim hSafe.1

/-- Automatic `touched`-frame lemma when `seg` has no `.load` or `.store` instruction. -/
theorem straightExec_touched_of_noMem {r w : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hSafe : StraightSafe w seg c) (hNM : seg.all isNoMem1 = true) :
    (straightExec seg c).touched = c.touched := by
  induction seg generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hNM
      rw [straightExec, ih hSafe.2 hNM.2]
      cases ins with
      | const _ _ | copy _ _ | bin _ _ _ _ => rfl
      | branch cnd _ => cases cnd <;> rfl
      | load _ _ | store _ _ => simp [isNoMem1] at hNM
      | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          exact False.elim hSafe.1

/-- Automatic `touched` bound preservation across `.load`/`.store` instructions. -/
theorem straightExec_touched_lt {r w B : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hSafe : StraightSafe w seg c)
    (hInit : ∀ a ∈ c.touched, a < B)
    (hLt : MemAddrsLt B seg c) :
    ∀ a ∈ (straightExec seg c).touched, a < B := by
  induction seg generalizing c with
  | nil => exact hInit
  | cons ins rest ih =>
      apply ih hSafe.2 _ hLt.2
      cases ins with
      | const _ _ | copy _ _ | bin _ _ _ _ => exact hInit
      | branch cnd _ => cases cnd <;> exact hInit
      | load _ rA | store rA _ =>
          intro x hx
          simp only [straightStep1, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hLt.1
          · exact hInit x hx
      | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          exact False.elim hSafe.1

/-- Automatic `RAMDataFits` preservation across `straightExec` (no `ProgAt` or `maxTime` needed). -/
theorem straightExec_ramDataFits {r w : ℕ} {seg : List (RAMInstr r)} {c : RAMCfg r}
    (hSafe : StraightSafe w seg c) (hFits : RAMDataFits w c.data) :
    RAMDataFits w (straightExec seg c).data := by
  induction seg generalizing c with
  | nil => exact hFits
  | cons ins rest ih =>
      apply ih hSafe.2
      cases ins with
      | const d v =>
          refine ⟨fun rg => ?_, hFits.2⟩
          by_cases h : rg = d
          · subst h; simp [straightStep1, RAMData.set]; exact hSafe.1
          · simp [straightStep1, RAMData.set, Function.update_of_ne h]; exact hFits.1 rg
      | copy d s =>
          refine ⟨fun rg => ?_, hFits.2⟩
          by_cases h : rg = d
          · subst h; simp [straightStep1, RAMData.set]; exact hFits.1 s
          · simp [straightStep1, RAMData.set, Function.update_of_ne h]; exact hFits.1 rg
      | bin op d i j =>
          refine ⟨fun rg => ?_, hFits.2⟩
          by_cases h : rg = d
          · subst h; simp [straightStep1, RAMData.set]; exact hSafe.1
          · simp [straightStep1, RAMData.set, Function.update_of_ne h]; exact hFits.1 rg
      | load d rA =>
          refine ⟨fun rg => ?_, hFits.2⟩
          by_cases h : rg = d
          · subst h; simp [straightStep1, RAMData.set]; exact hFits.2 _
          · simp [straightStep1, RAMData.set, Function.update_of_ne h]; exact hFits.1 rg
      | store rA s =>
          refine ⟨hFits.1, fun addr => ?_⟩
          by_cases h : addr = c.data.regs rA
          · subst h; simp [straightStep1]; exact hFits.1 s
          · simp [straightStep1, Function.update_of_ne h]; exact hFits.2 addr
      | branch cnd _ => cases cnd <;> exact hFits
      | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          exact False.elim hSafe.1

/-! ## 3. Universal Halt-Probe Conversion (`detNonQuery_of_halt_probe`) -/

/-- Deterministic non-`.query` non-`.halt` instruction staying within `[lo, hi]`. -/
@[expose] def IsBoundedDetInstr {r : ℕ} (lo hi : ℕ) : RAMInstr r → Prop
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ => True
  | .jump t | .branch _ t => lo ≤ t ∧ t ≤ hi
  | .rand _ _ | .query _ _ _ _ | .macro _ _ _ _ _ | .halt _ _ => False

@[expose] def isBoundedDetInstrB {r : ℕ} (lo hi : ℕ) : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ => true
  | .jump t | .branch _ t => decide (lo ≤ t ∧ t ≤ hi)
  | .rand _ _ | .query _ _ _ _ | .macro _ _ _ _ _ | .halt _ _ => false

theorem isBoundedDetInstr_of_all {r lo hi : ℕ} {seg : RAMProgram r}
    (hAll : seg.all (isBoundedDetInstrB lo hi) = true) :
    ∀ i (hi_lt : i < seg.length), IsBoundedDetInstr lo hi seg[i] := by
  intro i hi_lt
  have h := List.all_eq_true.1 hAll seg[i] (List.getElem_mem hi_lt)
  match hIns : seg[i] with
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ => trivial
  | .jump _ | .branch _ _ =>
      simpa [hIns, isBoundedDetInstrB, IsBoundedDetInstr, decide_eq_true_eq] using h
  | .rand _ _ | .query _ _ _ _ | .macro _ _ _ _ _ | .halt _ _ =>
      simp [hIns, isBoundedDetInstrB] at h

/-- Universal halt-probe conversion lifting any `ramExec` segment equality on
`[basePC, basePC + seg.length)` into a `DetNonQuery w p maxTime c c_ex` chain. -/
theorem detNonQuery_of_halt_probe {ι₀ : Type} (spec₀ : OracleSpec ι₀)
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    {r w maxTime basePC : ℕ} {p seg : RAMProgram r} (rZ : Fin r)
    (hw : 0 < w)
    (hProg : ProgAt p basePC seg)
    (hEndLe : basePC + seg.length ≤ p.length)
    (hDet : ∀ i (hi : i < seg.length), IsBoundedDetInstr basePC (basePC + seg.length) seg[i])
    {c c_ex : RAMCfg r}
    (hcPC : basePC ≤ c.pc ∧ c.pc ≤ basePC + seg.length)
    (hexPC : c_ex.pc = basePC + seg.length)
    (hexZ : c_ex.data.regs rZ = 0)
    (hexT : c_ex.time ≤ maxTime)
    (hProbeExec :
      let p_probe := p.take (basePC + seg.length) ++ [.halt rZ rZ]
      ramExec (spec := spec₀) w p_probe (maxTime + 1) c =
        ramExec (spec := spec₀) w p_probe (maxTime + 1) c_ex) :
    DetNonQuery w p maxTime c c_ex := by
  let L := seg.length
  let p_probe : RAMProgram r := p.take (basePC + L) ++ [.halt rZ rZ]
  let T' := maxTime + 1
  have hTakeLen : (p.take (basePC + L)).length = basePC + L := List.length_take_of_le hEndLe
  have hProbeLt : ∀ pc < basePC + L, p_probe[pc]? = p[pc]? := by
    intro pc hlt
    have hlt' : pc < (p.take (basePC + L)).length := by omega
    rw [List.getElem?_append_left hlt', List.getElem?_take_of_lt hlt]
  have hProbeHalt : p_probe[basePC + L]? = some (.halt rZ rZ) := by
    rw [List.getElem?_append_right (by omega)]
    simp [hTakeLen]
  let c_ex_h : RAMCfg r := ⟨basePC + L, c_ex.data, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
  have hExHalt : ramExec (spec := spec₀) w p_probe T' c_ex = pure (some ([], c_ex_h)) := by
    have hpH : p_probe[c_ex.pc]? = some (.halt rZ rZ) := hexPC ▸ hProbeHalt
    have hpre : c_ex.time + ramInstrPreCost w RAMMacros.none (.halt rZ rZ) c_ex.data.regs ≤ T' := by
      simp [ramInstrPreCost, hexZ, wordsFor_zero]; omega
    have hFit0 : Fits w 0 := Nat.two_pow_pos w
    have hUnp0 : unpackWords w c_ex.data.mem 0 0 = [] := by simp [unpackWords]
    refine ramExec_det_halt hpH hpre ?_ (by dsimp [c_ex_h]; omega)
    unfold ramStep
    rw [hpH]
    simp [hexZ, wordsFor_zero, hFit0, hUnp0, hexPC, c_ex_h, L]
  have hGoalEq : ramExec (spec := spec₀) w p_probe T' c = pure (some ([], c_ex_h)) :=
    hProbeExec.trans hExHalt
  have hNotNoneOfPure : ∀ {α : Type} {v : α},
      (pure none : OracleComp (unifSpec + spec₀) (Option α)) = pure (some v) → False := by
    intro α v h
    have hs := congrArg support h
    simp at hs
  have hSomeInjOfPure : ∀ {α : Type} {u v : α},
      (pure (some u) : OracleComp (unifSpec + spec₀) (Option α)) = pure (some v) → u = v := by
    intro α u v h
    have hs := congrArg support h
    simpa using hs
  have hInd : ∀ (n : ℕ) (x : RAMCfg r), T' - x.time = n →
      basePC ≤ x.pc ∧ x.pc ≤ basePC + L →
      ramExec (spec := spec₀) w p_probe T' x = pure (some ([], c_ex_h)) →
      DetNonQuery w p maxTime x c_ex ∧ x.time ≤ c_ex.time := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro x hn hxPC hxEx
        have hxLtT' : x.time < T' := by
          by_contra hGe
          have hNone := ramExec_eq_none_of_le (spec := spec₀) (w := w) (p := p_probe)
            (Nat.le_of_not_lt hGe)
          exact hNotNoneOfPure (hNone.symm.trans hxEx)
        by_cases hAtEnd : x.pc = basePC + L
        · rw [ramExec_step w p_probe T' x hxLtT'] at hxEx
          unfold ramStepWithin ramStep at hxEx
          rw [hAtEnd, hProbeHalt] at hxEx
          simp only [ramInstrPreCost] at hxEx
          by_cases h1 : x.time + (1 + wordsFor w (x.data.regs rZ)) ≤ T'
          · by_cases h2 : Fits w (x.data.regs rZ + wordsFor w (x.data.regs rZ))
            · by_cases h3 : x.time + 1 + wordsFor w (x.data.regs rZ) ≤ T'
              · simp only [h1, h2, h3, ↓reduceIte, pure_bind] at hxEx
                obtain ⟨hOut, hCfg⟩ := Prod.mk.inj (hSomeInjOfPure hxEx)
                have hLen0 : x.data.regs rZ = 0 := by
                  have hl := unpackWords_length hw x.data.mem (x.data.regs rZ) (x.data.regs rZ)
                  rw [hOut] at hl; simpa using hl.symm
                simp only [hLen0, wordsFor_zero, Nat.add_zero, Finset.Ico_self, Finset.union_empty,
                  c_ex_h] at hCfg
                cases x; cases c_ex
                dsimp only at hAtEnd hexPC hCfg ⊢
                injection hCfg with _ hd ht hq htc
                have htEq : _ = _ := Nat.add_right_cancel ht
                subst hAtEnd; subst hd; subst htEq; subst hq; subst htc
                have hex0 : basePC + L = _ := hexPC.symm
                cases hex0
                exact ⟨.refl _, le_rfl⟩
              · simp only [h1, h2, h3, ↓reduceIte, pure_bind] at hxEx
                exact False.elim (hNotNoneOfPure hxEx)
            · simp only [h1, h2, ↓reduceIte, pure_bind] at hxEx
              exact False.elim (hNotNoneOfPure hxEx)
          · simp only [h1, ↓reduceIte, pure_bind] at hxEx
            exact False.elim (hNotNoneOfPure hxEx)
        · have hxLt : x.pc < basePC + L := by omega
          have hiLt : x.pc - basePC < L := by omega
          have hpOrig : p[x.pc]? = some seg[x.pc - basePC] := by
            have h0 := hProg (x.pc - basePC) hiLt
            rwa [show basePC + (x.pc - basePC) = x.pc by omega] at h0
          have hpPr : p_probe[x.pc]? = some seg[x.pc - basePC] :=
            (hProbeLt x.pc hxLt).trans hpOrig
          have hDI := hDet (x.pc - basePC) hiLt
          have hNotFault : ramStepWithin (spec := spec₀) w RAMMacros.none T' p_probe x ≠
              pure .fault := by
            intro hFlt
            rw [ramExec_step w p_probe T' x hxLtT', hFlt, pure_bind] at hxEx
            exact hNotNoneOfPure hxEx
          cases hIns : seg[x.pc - basePC] with
          | const d v =>
              rw [hIns] at hpOrig hpPr
              have hStepPr : Fits w v ∧ x.time + 1 ≤ T' := by
                by_contra hBad; apply hNotFault
                unfold ramStepWithin ramStep; rw [hpPr]; simp only [ramInstrPreCost]
                by_cases h1 : x.time + 1 ≤ T'
                · have h2 : ¬ Fits w v := fun hf => hBad ⟨hf, h1⟩
                  simp [h1, h2]
                · simp [h1]
              let x₁ : RAMCfg r := ⟨x.pc + 1, x.data.set d v, x.time + 1, x.queries, x.touched⟩
              have hEx1 := exec_const (spec := spec₀) (w := w) x hpPr hStepPr.1 hStepPr.2
              obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                ⟨by dsimp [x₁]; omega, by dsimp [x₁]; omega⟩ (hEx1.symm.trans hxEx)
              exact ⟨(dnq_const x hpOrig hStepPr.1 (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                by dsimp [x₁] at hT1; omega⟩
          | copy d s =>
              rw [hIns] at hpOrig hpPr
              have hTPr : x.time + 1 ≤ T' := by
                by_contra h1; apply hNotFault
                unfold ramStepWithin ramStep; simp [hpPr, ramInstrPreCost, h1]
              let x₁ : RAMCfg r :=
                ⟨x.pc + 1, x.data.set d (x.data.regs s), x.time + 1, x.queries, x.touched⟩
              have hEx1 := exec_copy (spec := spec₀) (w := w) x hpPr rfl hTPr
              obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                ⟨by dsimp [x₁]; omega, by dsimp [x₁]; omega⟩ (hEx1.symm.trans hxEx)
              exact ⟨(dnq_copy x hpOrig rfl (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                by dsimp [x₁] at hT1; omega⟩
          | bin op d i j =>
              rw [hIns] at hpOrig hpPr
              let v := op.eval (x.data.regs i) (x.data.regs j)
              have hStepPr : Fits w v ∧ x.time + 1 ≤ T' := by
                by_contra hBad; apply hNotFault
                unfold ramStepWithin ramStep; rw [hpPr]; simp only [ramInstrPreCost]
                by_cases h1 : x.time + 1 ≤ T'
                · have h2 : ¬ Fits w v := fun hf => hBad ⟨hf, h1⟩
                  simp [h1, h2, v]
                · simp [h1]
              let x₁ : RAMCfg r := ⟨x.pc + 1, x.data.set d v, x.time + 1, x.queries, x.touched⟩
              have hEx1 := exec_bin (spec := spec₀) (w := w) x hpPr rfl hStepPr.1 hStepPr.2
              obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                ⟨by dsimp [x₁]; omega, by dsimp [x₁]; omega⟩ (hEx1.symm.trans hxEx)
              exact ⟨(dnq_bin x hpOrig rfl hStepPr.1 (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                by dsimp [x₁] at hT1; omega⟩
          | load d a =>
              rw [hIns] at hpOrig hpPr
              have hTPr : x.time + 1 ≤ T' := by
                by_contra h1; apply hNotFault
                unfold ramStepWithin ramStep; simp [hpPr, ramInstrPreCost, h1]
              let addr := x.data.regs a
              let x₁ : RAMCfg r := ⟨x.pc + 1, x.data.set d (x.data.mem addr), x.time + 1,
                x.queries, insert addr x.touched⟩
              have hEx1 := exec_load (spec := spec₀) (w := w) x hpPr rfl rfl hTPr
              obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                ⟨by dsimp [x₁]; omega, by dsimp [x₁]; omega⟩ (hEx1.symm.trans hxEx)
              exact ⟨(dnq_load x hpOrig rfl rfl (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                by dsimp [x₁] at hT1; omega⟩
          | store a s =>
              rw [hIns] at hpOrig hpPr
              have hTPr : x.time + 1 ≤ T' := by
                by_contra h1; apply hNotFault
                unfold ramStepWithin ramStep; simp [hpPr, ramInstrPreCost, h1]
              let addr := x.data.regs a
              let x₁ : RAMCfg r :=
                ⟨x.pc + 1, ⟨x.data.regs, Function.update x.data.mem addr (x.data.regs s)⟩,
                  x.time + 1, x.queries, insert addr x.touched⟩
              have hEx1 := exec_store (spec := spec₀) (w := w) x hpPr rfl rfl hTPr
              obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                ⟨by dsimp [x₁]; omega, by dsimp [x₁]; omega⟩ (hEx1.symm.trans hxEx)
              exact ⟨(dnq_store x hpOrig rfl rfl (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                by dsimp [x₁] at hT1; omega⟩
          | jump t =>
              rw [hIns] at hpOrig hpPr hDI
              have hTPr : x.time + 1 ≤ T' := by
                by_contra h1; apply hNotFault
                unfold ramStepWithin ramStep; simp [hpPr, ramInstrPreCost, h1]
              let x₁ : RAMCfg r := ⟨t, x.data, x.time + 1, x.queries, x.touched⟩
              have hEx1 := exec_jump (spec := spec₀) (w := w) x hpPr hTPr
              obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                hDI (hEx1.symm.trans hxEx)
              exact ⟨(dnq_jump x hpOrig (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                by dsimp [x₁] at hT1; omega⟩
          | branch cnd t =>
              rw [hIns] at hpOrig hpPr hDI
              have hTPr : x.time + 1 ≤ T' := by
                by_contra h1; apply hNotFault
                unfold ramStepWithin ramStep; simp [hpPr, ramInstrPreCost, h1]
              cases cnd with
              | eq i j =>
                  by_cases heq : x.data.regs i = x.data.regs j
                  · let x₁ : RAMCfg r := ⟨t, x.data, x.time + 1, x.queries, x.touched⟩
                    have hEx1 := exec_branch_eq_true (spec := spec₀) (w := w) x hpPr heq hTPr
                    obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                      hDI (hEx1.symm.trans hxEx)
                    exact ⟨(dnq_branch_eq_true x hpOrig heq (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                      by dsimp [x₁] at hT1; omega⟩
                  · let x₁ : RAMCfg r := ⟨x.pc + 1, x.data, x.time + 1, x.queries, x.touched⟩
                    have hEx1 := exec_branch_eq_false (spec := spec₀) (w := w) x hpPr heq hTPr
                    obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                      ⟨by dsimp [x₁]; omega, by dsimp [x₁]; omega⟩ (hEx1.symm.trans hxEx)
                    exact ⟨(dnq_branch_eq_false x hpOrig heq (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                      by dsimp [x₁] at hT1; omega⟩
              | lt i j =>
                  by_cases hlt : x.data.regs i < x.data.regs j
                  · let x₁ : RAMCfg r := ⟨t, x.data, x.time + 1, x.queries, x.touched⟩
                    have hEx1 := exec_branch_lt_true (spec := spec₀) (w := w) x hpPr hlt hTPr
                    obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                      hDI (hEx1.symm.trans hxEx)
                    exact ⟨(dnq_branch_lt_true x hpOrig hlt (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                      by dsimp [x₁] at hT1; omega⟩
                  · let x₁ : RAMCfg r := ⟨x.pc + 1, x.data, x.time + 1, x.queries, x.touched⟩
                    have hEx1 := exec_branch_lt_false (spec := spec₀) (w := w) x hpPr hlt hTPr
                    obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by dsimp [x₁]; omega) x₁ rfl
                      ⟨by dsimp [x₁]; omega, by dsimp [x₁]; omega⟩ (hEx1.symm.trans hxEx)
                    exact ⟨(dnq_branch_lt_false x hpOrig hlt (by dsimp [x₁] at hT1; omega)).trans hDNQ1,
                      by dsimp [x₁] at hT1; omega⟩
          | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
              rw [hIns] at hDI; exact False.elim hDI
  exact (hInd (T' - c.time) c rfl hcPC hGoalEq).1

/-! ## 4. Shared `binTreeAux` Execution & Description-Bits Bounds -/

/-- Direct `binTreeAux` `DetNonQuery` execution (`≤ 2 * fuel + 2` steps). -/
theorem binTreeAux_detNonQuery {r w maxTime : ℕ} {p : RAMProgram r}
    (regRet regTmp regVal : Fin r) (hNe : regRet ≠ regTmp ∧ regVal ≠ regTmp) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)) (k : ℕ) (hk : k < leaves.length),
      leaves.length ≤ 2 ^ fuel →
      Fits w (idxBase + leaves.length) →
      ProgAt p basePC (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves) →
      ∀ (c : RAMCfg r),
        c.pc = basePC →
        c.data.regs regRet = idxBase + k →
        c.time + (2 * fuel + 2) ≤ maxTime →
        ∃ c' : RAMCfg r,
          DetNonQuery w p maxTime c c' ∧
          c'.pc = (leaves[k]).2 ∧
          c'.data.mem = c.data.mem ∧
          c'.queries = c.queries ∧
          c'.touched = c.touched ∧
          c'.time ≤ c.time + (2 * fuel + 2) ∧
          c'.data.regs (leaves[k]).1 =
            (if (leaves[k]).1 = regTmp then c'.data.regs regTmp else c.data.regs regVal) ∧
          ∀ rg : Fin r, rg ≠ (leaves[k]).1 → rg ≠ regTmp → c'.data.regs rg = c.data.regs rg
  | _, _, _, [], _, hk, _, _, _, _, _, _, _ => by simp at hk
  | _, _, basePC, [(outR, retPC)], k, hk, _, _, hProg, c, hpc, _, hTime => by
      have hk0 : k = 0 := by simp at hk; exact hk
      subst hk0
      have hp0 : p[basePC]? = some (.copy outR regVal) := by
        simpa [binTreeAux] using hProg 0 (by simp [binTreeAux])
      have hp1 : p[basePC + 1]? = some (.jump retPC) := by
        simpa [binTreeAux] using hProg 1 (by simp [binTreeAux])
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set outR (c.data.regs regVal), c.time + 1,
        c.queries, c.touched⟩
      let c₂ : RAMCfg r := ⟨retPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_copy c (by rw [hpc]; exact hp0) rfl (by omega)
      have s1 : DetNonQuery w p maxTime c₁ c₂ := dnq_jump c₁ hp1 (by dsimp [c₁]; omega)
      refine ⟨c₂, s0.trans s1, rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; omega, ?_, fun rg h1 _ => ?_⟩
      · simp only [List.getElem_cons_zero, c₂, c₁, RAMData.set, Function.update_self]
        split_ifs with hEq
        · subst hEq; simp
        · rfl
      · simp only [List.getElem_cons_zero] at h1
        simp [c₂, c₁, RAMData.set, Function.update_of_ne h1]
  | 0, _, _, _ :: _ :: _, _, _, hPow, _, _, _, _, _, _ => by simp at hPow
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, k, hk, hPow, hFit, hProg, c, hpc, hRet, hTime => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by change 1 ≤ (l₁ :: l₂ :: rest).length / 2; simp; omega
      have hm_lt : m < leaves.length := by
        change (l₁ :: l₂ :: rest).length / 2 < (l₁ :: l₂ :: rest).length; simp; omega
      let rightLeaves := leaves.drop m
      let leftLeaves := leaves.take m
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) rightLeaves
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC leftLeaves
      have hSplit0 : ProgAt p basePC
          ([.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL) := hProg
      obtain ⟨hPreR, hPL0⟩ := ProgAt.split_append hSplit0
      obtain ⟨hHdr, hPR0⟩ := ProgAt.split_append hPreR
      have hPR : ProgAt p (basePC + 2) codeR := hPR0
      have hPL : ProgAt p leftPC codeL := by
        have hEqL : basePC + (([.const regTmp (idxBase + m),
            .branch (.lt regRet regTmp) leftPC] : RAMProgram r) ++ codeR).length = leftPC := by
          dsimp [leftPC]; simp [Nat.add_comm, Nat.add_assoc]; omega
        exact hEqL ▸ hPL0
      have hp0 : p[basePC]? = some (.const regTmp (idxBase + m)) := hHdr 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.lt regRet regTmp) leftPC) := hHdr 1 (by simp)
      have hFitM : Fits w (idxBase + m) := by
        unfold Fits at hFit ⊢; change idxBase + leaves.length < 2 ^ w at hFit; omega
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set regTmp (idxBase + m), c.time + 1, c.queries,
        c.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitM (by omega)
      have hRet1 : c₁.data.regs regRet = idxBase + k := by
        simp [c₁, RAMData.set, Function.update_of_ne hNe.1, hRet]
      have hTmp1 : c₁.data.regs regTmp = idxBase + m := by simp [c₁, RAMData.set]
      have hPow2 : leaves.length ≤ 2 * 2 ^ fuel := by
        change leaves.length ≤ 2 ^ (fuel + 1) at hPow
        rw [Nat.pow_succ] at hPow; omega
      by_cases hk_lt : k < m
      · let c₂ : RAMCfg r := ⟨leftPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
        have s1 : DetNonQuery w p maxTime c₁ c₂ :=
          dnq_branch_lt_true c₁ hp1 (by rw [hRet1, hTmp1]; omega) (by dsimp [c₁]; omega)
        have hLLen : leftLeaves.length = m := List.length_take_of_le (Nat.le_of_lt hm_lt)
        have hkL : k < leftLeaves.length := hLLen ▸ hk_lt
        have hPowL : leftLeaves.length ≤ 2 ^ fuel := by rw [hLLen]; dsimp [m]; omega
        have hFitL : Fits w (idxBase + leftLeaves.length) := by
          unfold Fits at hFit ⊢; rw [hLLen]
          change idxBase + leaves.length < 2 ^ w at hFit; omega
        obtain ⟨c', sRec, hpc', hmem', hq', htc', ht', hout', hrg'⟩ :=
          binTreeAux_detNonQuery (maxTime := maxTime) regRet regTmp regVal hNe fuel idxBase leftPC
            leftLeaves k hkL hPowL hFitL hPL c₂ rfl hRet1 (by dsimp [c₂, c₁]; omega)
        have hElem : leftLeaves[k] = leaves[k] := List.getElem_take
        have hVal2 : c₂.data.regs regVal = c.data.regs regVal := by
          simp [c₂, c₁, RAMData.set, Function.update_of_ne hNe.2]
        refine ⟨c', s0.trans (s1.trans sRec), hElem ▸ hpc', hmem', hq', htc',
          by dsimp [c₂, c₁] at ht'; omega, ?_, fun rg h1 h2 => ?_⟩
        · rw [← hElem, hout', hVal2]
        · rw [hrg' rg (hElem ▸ h1) h2]; simp [c₂, c₁, RAMData.set, Function.update_of_ne h2]
      · let c₂ : RAMCfg r := ⟨basePC + 2, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
        have s1 : DetNonQuery w p maxTime c₁ c₂ :=
          dnq_branch_lt_false c₁ hp1 (by rw [hRet1, hTmp1]; omega) (by dsimp [c₁]; omega)
        have hRLen : rightLeaves.length = leaves.length - m := List.length_drop
        have hk_lt_len : k < leaves.length := hk
        have hkR : k - m < rightLeaves.length := by rw [hRLen]; omega
        have hPowR : rightLeaves.length ≤ 2 ^ fuel := by rw [hRLen]; dsimp [m]; omega
        have hFitR : Fits w ((idxBase + m) + rightLeaves.length) := by
          unfold Fits at hFit ⊢; rw [hRLen]
          change idxBase + leaves.length < 2 ^ w at hFit; omega
        obtain ⟨c', sRec, hpc', hmem', hq', htc', ht', hout', hrg'⟩ :=
          binTreeAux_detNonQuery (maxTime := maxTime) regRet regTmp regVal hNe fuel (idxBase + m)
            (basePC + 2) rightLeaves (k - m) hkR hPowR hFitR hPR c₂ rfl
            (by rw [hRet1]; omega) (by dsimp [c₂, c₁]; omega)
        have hElem : rightLeaves[k - m] = leaves[k] := by
          simp only [rightLeaves, List.getElem_drop, show m + (k - m) = k by omega]
        have hVal2 : c₂.data.regs regVal = c.data.regs regVal := by
          simp [c₂, c₁, RAMData.set, Function.update_of_ne hNe.2]
        refine ⟨c', s0.trans (s1.trans sRec), hElem ▸ hpc', hmem', hq', htc',
          by dsimp [c₂, c₁] at ht'; omega, ?_, fun rg h1 h2 => ?_⟩
        · rw [← hElem, hout', hVal2]
        · rw [hrg' rg (hElem ▸ h1) h2]; simp [c₂, c₁, RAMData.set, Function.update_of_ne h2]

theorem natFieldBits_lt_32 {x : ℕ} (hx : x < 32) : natFieldBits x ≤ 12 :=
  le_trans (natFieldBits_le_of_lt_pow (k := 5) (by omega)) (by omega)

theorem natFieldBits_le_398 {K x : ℕ} (hK : K ≤ 198) (hx : x < 2 ^ K) :
    natFieldBits x ≤ 398 :=
  le_trans (natFieldBits_le_of_lt_pow hx) (by omega)

/-- Shared description-bits bound for any `binTreeAux` dispatch tree. -/
theorem ramInstrBits_binTree_le {r : ℕ}
    (regRet regTmp regVal : Fin r) (K : ℕ) (hK : K ≤ 198)
    (hSys : regRet.val < 32 ∧ regTmp.val < 32 ∧ regVal.val < 32) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      leaves ≠ [] →
      idxBase + leaves.length ≤ 2 ^ K →
      basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤ 2 ^ K →
      (∀ l ∈ leaves, l.2 < 2 ^ K) →
      ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum + 841 ≤
        leaves.length * 1265 + (leaves.map (fun l => natFieldBits l.1.val)).sum
  | _, _, _, [], hne, _, _, _ => absurd rfl hne
  | _, _, _, [(outR, retPC)], _, _, _, hLeaves => by
      have hRet : natFieldBits retPC ≤ 398 :=
        natFieldBits_le_398 hK (hLeaves (outR, retPC) (by simp))
      have hVal : natFieldBits regVal.val ≤ 12 := natFieldBits_lt_32 hSys.2.2
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits,
        List.length_singleton, Nat.one_mul]
      linarith
  | 0, _, _, l₁ :: l₂ :: rest, _, _, _, _ => by
      have hTmp : natFieldBits regTmp.val ≤ 12 := natFieldBits_lt_32 hSys.2.1
      have h0 : natFieldBits 0 ≤ 2 :=
        le_trans (natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos) (by omega)
      have hLen2 : 2 ≤ (l₁ :: l₂ :: rest).length := by simp
      simp only [binTreeAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
      omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _, hIdx, hPC, hLeaves => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by simp [m, leaves]; omega
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      have hneR : leaves.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      have hneL : leaves.take m ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at this; simp at this; omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hLenTot : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC
          (l₁ :: l₂ :: rest)).length = 2 + codeR.length + codeL.length := by
        simp [leaves, m, codeR, leftPC, codeL, binTreeAux]; omega
      rw [hLenTot] at hPC
      change idxBase + leaves.length ≤ 2 ^ K at hIdx
      have hIdxR : (idxBase + m) + (leaves.drop m).length ≤ 2 ^ K := by
        rw [List.length_drop]; omega
      have hIdxL : idxBase + (leaves.take m).length ≤ 2 ^ K := by
        rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; omega
      have hPCR : (basePC + 2) + codeR.length ≤ 2 ^ K := by omega
      have hPCL : leftPC + codeL.length ≤ 2 ^ K := by dsimp [leftPC]; omega
      have hLR : ∀ l ∈ leaves.drop m, l.2 < 2 ^ K := fun l hl => hLeaves l (List.mem_of_mem_drop hl)
      have hLL : ∀ l ∈ leaves.take m, l.2 < 2 ^ K := fun l hl => hLeaves l (List.mem_of_mem_take hl)
      have ihR := ramInstrBits_binTree_le regRet regTmp regVal K hK hSys
        fuel (idxBase + m) (basePC + 2) (leaves.drop m) hneR hIdxR hPCR hLR
      have ihL := ramInstrBits_binTree_le regRet regTmp regVal K hK hSys
        fuel idxBase leftPC (leaves.take m) hneL hIdxL hPCL hLL
      rw [List.length_drop] at ihR
      rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at ihL
      have hSumSplit : ((leaves.take m).map (fun l => natFieldBits l.1.val)).sum +
          ((leaves.drop m).map (fun l => natFieldBits l.1.val)).sum =
          (leaves.map (fun l => natFieldBits l.1.val)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have hRetB : natFieldBits regRet.val ≤ 12 := natFieldBits_lt_32 hSys.1
      have hTmpB : natFieldBits regTmp.val ≤ 12 := natFieldBits_lt_32 hSys.2.1
      have hMidB : natFieldBits (idxBase + m) ≤ 398 := natFieldBits_le_398 hK (by omega)
      have hposL : 1 ≤ codeL.length := by
        dsimp only [codeL]
        rcases htk : leaves.take m with _ | ⟨⟨outR, retPC⟩, tl⟩
        · exact False.elim (hneL htk)
        · cases tl with
          | nil => simp [binTreeAux]
          | cons _ _ => cases fuel <;> simp [binTreeAux]
      have hLeftB : natFieldBits leftPC ≤ 398 :=
        natFieldBits_le_398 hK (by dsimp [leftPC] at hPCL ⊢; omega)
      have hUnf : ((binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC
            (l₁ :: l₂ :: rest)).map ramInstrBits).sum =
          (4 + natFieldBits regTmp.val + natFieldBits (idxBase + m)) +
          (4 + 1 + natFieldBits regRet.val + natFieldBits regTmp.val + natFieldBits leftPC) +
          (codeR.map ramInstrBits).sum + (codeL.map ramInstrBits).sum := by
        simp [leaves, m, codeR, leftPC, codeL, binTreeAux, ramInstrBits]
        omega
      rw [hUnf]
      dsimp only [codeR, codeL]
      have hMulSplit : m * 1265 + (leaves.length - m) * 1265 = leaves.length * 1265 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hm_lt)]
      change _ ≤ leaves.length * 1265 + (leaves.map (fun l => natFieldBits l.1.val)).sum
      linarith

/-! ## 5. Shared Support Helpers, Bank-Shift Unpack, & Parametric `relocProg_step_nonQuery` -/

theorem mem_supportAnsAt_pure' {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ) {α : Type} (x : α) :
    x ∈ supportAnsAt (spec := W) ansB (pure x) := by
  unfold supportAnsAt; simp

theorem mem_supportAnsAt_inl' {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ) {α : Type} (n : ℕ)
    (k : unifSpec.Range n → OracleComp (unifSpec + W) α)
    (v : unifSpec.Range n) {x : α} (hx : x ∈ supportAnsAt (spec := W) ansB (k v)) :
    x ∈ supportAnsAt (spec := W) ansB
      ((OracleSpec.query (spec := unifSpec + W) (.inl n) :
          OracleComp (unifSpec + W) (unifSpec.Range n)) >>= k) := by
  unfold supportAnsAt
  rw [simulateQ_bind, simulateQ_spec_query]
  dsimp only [restrictAnsAt]
  rw [mem_support_bind_iff]
  exact ⟨v, by simp, hx⟩

theorem mem_supportAnsAt_inr' {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ) {α : Type} (q : W.Domain)
    (k : W.Range q → OracleComp (unifSpec + W) α)
    (a : W.Range q) (hSh : ShortAnsAt W ansB q a) {x : α}
    (hx : x ∈ supportAnsAt (spec := W) ansB (k a)) :
    x ∈ supportAnsAt (spec := W) ansB
      ((OracleSpec.query (spec := unifSpec + W) (.inr q) :
          OracleComp (unifSpec + W) (W.Range q)) >>= k) := by
  unfold supportAnsAt
  rw [simulateQ_bind, simulateQ_spec_query]
  dsimp only [restrictAnsAt]
  rw [bind_map_left, mem_support_bind_iff]
  exact ⟨⟨a, hSh⟩, by simp, hx⟩

theorem unpackWords_bank_shift {w bankBase bankSize ptr len : ℕ} {mem_R mem_L : ℕ → ℕ}
    (hMem : ∀ addr < bankSize, mem_L (bankBase + addr) = mem_R addr)
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < bankSize) :
    unpackWords w mem_L (bankBase + ptr) len = unpackWords w mem_R ptr len := by
  unfold unpackWords; congr 1
  refine List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  rw [Nat.add_assoc, hMem (ptr + i) (hRange (ptr + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))]

/-- `DetNonQuery` step for `queryAddrPre (fR ptr) (fR len) (fR outR) curPC` (`6` steps). -/
theorem queryAddrPre_dnq {r_R r_A : ℕ} {w maxTime bankBase bankSize curPC : ℕ}
    {ptr len outR : Fin r_R} {p : RAMProgram (linkRegs r_R r_A)}
    (hBankFit : bankBase + bankSize < 2 ^ w)
    (hProg : ProgAt p curPC (queryAddrPre (r_A := r_A) (fR ptr) (fR len) (fR outR) curPC))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = curPC)
    (hZero : c.data.regs regZero = 0)
    (hBank : c.data.regs regBank = bankBase)
    (hBankSz : c.data.regs regBankSz = bankSize)
    (hLenPos : 1 ≤ c.data.regs (fR len))
    (hPtrLt : c.data.regs (fR ptr) < bankSize)
    (hTime : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      DetNonQuery w p maxTime c c' ∧
      c'.pc = curPC + 7 ∧
      c'.time = c.time + 6 ∧
      c'.queries = c.queries ∧
      c'.data.mem = c.data.mem ∧
      c'.touched = c.touched ∧
      c'.data.regs regTmp1 = bankBase + c.data.regs (fR ptr) ∧
      c'.data.regs regTmp2 =
        (if c.data.regs (fR outR) < bankSize then bankBase + c.data.regs (fR outR) else bankBase) ∧
      (∀ rg : Fin (linkRegs r_R r_A),
        rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg) := by
  have hFRNotSys : ∀ (i : Fin r_R) (s : ℕ) (hs : s < 22), fR (r_A := r_A) i ≠ sysReg s hs :=
    fun i s hs => (sysReg_ne_fR s hs i).symm
  let x1 : RAMCfg _ := ⟨curPC + 1, c.data.set regTmp1 bankBase, c.time + 1, c.queries, c.touched⟩
  let x2 : RAMCfg _ := ⟨curPC + 2, x1.data, c.time + 2, c.queries, c.touched⟩
  let x3 : RAMCfg _ := ⟨curPC + 3, x2.data.set regTmp1 (bankBase + c.data.regs (fR ptr)),
    c.time + 3, c.queries, c.touched⟩
  let x4 : RAMCfg _ := ⟨curPC + 4, x3.data.set regTmp2 bankBase, c.time + 4, c.queries, c.touched⟩
  have s0_qa : DetNonQuery w p maxTime c x1 := by
    simpa [x1, hpc] using (dnq_copy c
      (by rw [hpc]; simpa [queryAddrPre] using hProg 0 (by simp [queryAddrPre])) hBank (by omega))
  have d04 : DetNonQuery w p maxTime c x4 :=
    s0_qa.trans
    ((dnq_branch_eq_false x1
       (by simpa [x1, queryAddrPre] using hProg 1 (by simp [queryAddrPre]))
       (by simp [x1, RAMData.set, Function.update_of_ne (hFRNotSys len 16 (by decide)),
             Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hZero]; omega)
       (by dsimp [x1]; omega)).trans
     ((dnq_bin x2
        (by simpa [x2, queryAddrPre] using hProg 2 (by simp [queryAddrPre]))
        (by simp [x2, x1, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne (hFRNotSys ptr 16 (by decide)),
              Function.update_of_ne (sysReg_ne (by decide) : regBank ≠ regTmp1), hBank, Nat.add_comm])
        (by unfold Fits; omega) (by dsimp [x2]; omega)).trans
      (dnq_copy x3
        (by simpa [x3, queryAddrPre] using hProg 3 (by simp [queryAddrPre]))
        (by simp [x3, x2, x1, RAMData.set,
              Function.update_of_ne (sysReg_ne (by decide) : regBank ≠ regTmp1), hBank])
        (by dsimp [x3]; omega))))
  have hrg4 : ∀ rg : Fin (linkRegs r_R r_A),
      rg ≠ regTmp1 → rg ≠ regTmp2 → x4.data.regs rg = c.data.regs rg := fun rg h1 h2 => by
    simp [x4, x3, x2, x1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]
  by_cases hOutLt : c.data.regs (fR outR) < bankSize
  · let x5 : RAMCfg _ := ⟨curPC + 6, x4.data, c.time + 5, c.queries, c.touched⟩
    let c' : RAMCfg _ := ⟨curPC + 7, x5.data.set regTmp2 (bankBase + c.data.regs (fR outR)),
      c.time + 6, c.queries, c.touched⟩
    have s4 : DetNonQuery w p maxTime x4 x5 :=
      dnq_branch_lt_true x4
        (by simpa [x4, queryAddrPre] using hProg 4 (by simp [queryAddrPre]))
        (by rw [hrg4 (fR outR) (hFRNotSys outR 16 (by decide)) (hFRNotSys outR 17 (by decide)),
                hrg4 regBankSz (sysReg_ne (by decide)) (sysReg_ne (by decide)), hBankSz]
            exact hOutLt)
        (by dsimp [x4]; omega)
    have s5 : DetNonQuery w p maxTime x5 c' :=
      dnq_bin x5
        (by simpa [x5, queryAddrPre] using hProg 6 (by simp [queryAddrPre]))
        (by dsimp [x5]; simp [RAMBinOp.eval,
              hrg4 (fR outR) (hFRNotSys outR 16 (by decide)) (hFRNotSys outR 17 (by decide)),
              hrg4 regBank (sysReg_ne (by decide)) (sysReg_ne (by decide)), hBank, Nat.add_comm])
        (by unfold Fits; omega) (by dsimp [x5]; omega)
    refine ⟨c', d04.trans (s4.trans s5), rfl, rfl, rfl, rfl, rfl,
      by simp [c', x5, x4, x3, RAMData.set, sysReg, Fin.ext_iff],
      by simp [c', hOutLt, RAMData.set],
      fun rg h1 h2 => by simp [c', x5, RAMData.set, Function.update_of_ne h2, hrg4 rg h1 h2]⟩
  · let x5 : RAMCfg _ := ⟨curPC + 5, x4.data, c.time + 5, c.queries, c.touched⟩
    let c' : RAMCfg _ := ⟨curPC + 7, x5.data, c.time + 6, c.queries, c.touched⟩
    have s4 : DetNonQuery w p maxTime x4 x5 :=
      dnq_branch_lt_false x4
        (by simpa [x4, queryAddrPre] using hProg 4 (by simp [queryAddrPre]))
        (by rw [hrg4 (fR outR) (hFRNotSys outR 16 (by decide)) (hFRNotSys outR 17 (by decide)),
                hrg4 regBankSz (sysReg_ne (by decide)) (sysReg_ne (by decide)), hBankSz]
            exact hOutLt)
        (by dsimp [x4]; omega)
    have s5 : DetNonQuery w p maxTime x5 c' :=
      dnq_jump x5 (by simpa [x5, queryAddrPre] using hProg 5 (by simp [queryAddrPre]))
        (by dsimp [x5]; omega)
    refine ⟨c', d04.trans (s4.trans s5), rfl, rfl, rfl, rfl, rfl,
      by simp [c', x5, x4, x3, RAMData.set, sysReg, Fin.ext_iff],
      by simp [c', x5, x4, hOutLt, RAMData.set],
      fun rg h1 h2 => hrg4 rg h1 h2⟩

/-- `DetNonQuery` step for `relocHaltCode ptr len exitPC curPC` (`≤ 5` steps). -/
theorem relocHaltCode_dnq {r_R r_A : ℕ} {w maxTime bankBase bankSize exitPC curPC : ℕ}
    {ptr len : Fin r_R} {p : RAMProgram (linkRegs r_R r_A)}
    (hBankFit : bankBase + bankSize < 2 ^ w)
    (hProg : ProgAt p curPC (relocHaltCode (r_A := r_A) ptr len exitPC curPC))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = curPC)
    (hZero : c.data.regs regZero = 0)
    (hBank : c.data.regs regBank = bankBase)
    (hPtrLt : 0 < c.data.regs (fR len) → c.data.regs (fR ptr) < bankSize)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      DetNonQuery w p maxTime c c' ∧
      c'.pc = exitPC ∧
      c'.time ≤ c.time + 5 ∧
      c'.queries = c.queries ∧
      c'.data.mem = c.data.mem ∧
      c'.touched = c.touched ∧
      c'.data.regs regOutPtr =
        (if c.data.regs (fR len) = 0 then bankBase else bankBase + c.data.regs (fR ptr)) ∧
      c'.data.regs regOutLen = c.data.regs (fR len) ∧
      (∀ rg : Fin (linkRegs r_R r_A),
        rg ≠ regOutPtr → rg ≠ regOutLen → c'.data.regs rg = c.data.regs rg) := by
  have hFRNotSys : ∀ (i : Fin r_R) (s : ℕ) (hs : s < 22), fR (r_A := r_A) i ≠ sysReg s hs :=
    fun i s hs => (sysReg_ne_fR s hs i).symm
  let x1 : RAMCfg _ := ⟨curPC + 1, c.data.set regOutPtr bankBase, c.time + 1, c.queries, c.touched⟩
  have s0 : DetNonQuery w p maxTime c x1 := by
    simpa [x1, hpc] using dnq_copy c
      (by rw [hpc]; simpa [relocHaltCode] using hProg 0 (by simp [relocHaltCode])) hBank (by omega)
  by_cases hl0 : c.data.regs (fR len) = 0
  · let x3 : RAMCfg _ := ⟨curPC + 3, x1.data, c.time + 2, c.queries, c.touched⟩
    let x4 : RAMCfg _ := ⟨curPC + 4, x3.data.set regOutLen 0, c.time + 3, c.queries, c.touched⟩
    let c' : RAMCfg _ := ⟨exitPC, x4.data, c.time + 4, c.queries, c.touched⟩
    have s1 : DetNonQuery w p maxTime x1 x3 :=
      dnq_branch_eq_true x1
        (by simpa [x1, relocHaltCode] using hProg 1 (by simp [relocHaltCode]))
        (by simp [x1, RAMData.set, Function.update_of_ne (hFRNotSys len 14 (by decide)),
              Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutPtr), hl0, hZero])
        (by dsimp [x1]; omega)
    have s3 : DetNonQuery w p maxTime x3 x4 :=
      dnq_copy x3
        (by simpa [x3, relocHaltCode] using hProg 3 (by simp [relocHaltCode]))
        (by simp [x3, x1, RAMData.set, Function.update_of_ne (hFRNotSys len 14 (by decide)), hl0])
        (by dsimp [x3]; omega)
    have s4 : DetNonQuery w p maxTime x4 c' :=
      dnq_jump x4 (by simpa [x4, relocHaltCode] using hProg 4 (by simp [relocHaltCode]))
        (by dsimp [x4]; omega)
    refine ⟨c', s0.trans (s1.trans (s3.trans s4)), rfl, by dsimp [c']; omega, rfl, rfl, rfl,
      by simp [c', x4, x3, x1, hl0, RAMData.set, sysReg, Fin.ext_iff],
      by simp [c', x4, hl0, RAMData.set],
      fun rg h1 h2 => by simp [c', x4, x3, x1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]⟩
  · have hPos : 0 < c.data.regs (fR len) := Nat.pos_of_ne_zero hl0
    have hPLt := hPtrLt hPos
    let x2 : RAMCfg _ := ⟨curPC + 2, x1.data, c.time + 2, c.queries, c.touched⟩
    let x3 : RAMCfg _ := ⟨curPC + 3, x2.data.set regOutPtr (bankBase + c.data.regs (fR ptr)),
      c.time + 3, c.queries, c.touched⟩
    let x4 : RAMCfg _ := ⟨curPC + 4, x3.data.set regOutLen (c.data.regs (fR len)),
      c.time + 4, c.queries, c.touched⟩
    let c' : RAMCfg _ := ⟨exitPC, x4.data, c.time + 5, c.queries, c.touched⟩
    have s1 : DetNonQuery w p maxTime x1 x2 :=
      dnq_branch_eq_false x1
        (by simpa [x1, relocHaltCode] using hProg 1 (by simp [relocHaltCode]))
        (by simp [x1, RAMData.set, Function.update_of_ne (hFRNotSys len 14 (by decide)),
              Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutPtr), hZero]; exact hl0)
        (by dsimp [x1]; omega)
    have s2 : DetNonQuery w p maxTime x2 x3 :=
      dnq_bin x2
        (by simpa [x2, relocHaltCode] using hProg 2 (by simp [relocHaltCode]))
        (by simp [x2, x1, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne (hFRNotSys ptr 14 (by decide)),
              Function.update_of_ne (sysReg_ne (by decide) : regBank ≠ regOutPtr), hBank, Nat.add_comm])
        (by unfold Fits; omega) (by dsimp [x2]; omega)
    have s3 : DetNonQuery w p maxTime x3 x4 :=
      dnq_copy x3
        (by simpa [x3, relocHaltCode] using hProg 3 (by simp [relocHaltCode]))
        (by simp [x3, x2, x1, RAMData.set, Function.update_of_ne (hFRNotSys len 14 (by decide))])
        (by dsimp [x3]; omega)
    have s4 : DetNonQuery w p maxTime x4 c' :=
      dnq_jump x4 (by simpa [x4, relocHaltCode] using hProg 4 (by simp [relocHaltCode]))
        (by dsimp [x4]; omega)
    refine ⟨c', s0.trans (s1.trans (s2.trans (s3.trans s4))), rfl, le_rfl, rfl, rfl, rfl,
      by simp [c', x4, x3, hl0, RAMData.set, sysReg, Fin.ext_iff],
      by simp [c', x4, RAMData.set],
      fun rg h1 h2 => by simp [c', x4, x3, x2, x1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]⟩

/-- Parametric single-step non-`.query` outcome for any `relocProg` (shared across `SafeFrom`,
`WordsStepFrom`, `honest_coup`, `relocKind_step`, and `rPhase_step_classify`). -/
inductive RelocNonQueryStep {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r_R r_A : ℕ} (w maxTime_R Q_R S_R maxTime_L bankBase bankSize basePC exitPC B_tc : ℕ)
    (mode : CapMode) (p_R : RAMProgram r_R) (p_L : RAMProgram (linkRegs r_R r_A))
    (ansB : W.Domain → ℕ) (post_R : List Bool → RAMSnapshot r_R → Prop)
    (fuel : ℕ) (c_R : RAMCfg r_R) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop where
  | det (c_R' : RAMCfg r_R) (c_L' : RAMCfg (linkRegs r_R r_A))
      (hNoQR : ∀ a b c' d, p_R[c_R.pc]? ≠ some (.query a b c' d))
      (hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.next c_R'))
      (hH' : ramRunHaltsAt W w p_R maxTime_R Q_R S_R ansB (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R')
      (hDNQ : DetNonQuery w p_L maxTime_L c_L c_L')
      (hFitsR' : RAMDataFits w c_R'.data) (hFitsL' : RAMDataFits w c_L'.data)
      (hRel' : PhaseRel w bankBase bankSize c_R' c_L')
      (hTcL' : ∀ a ∈ c_L'.touched, a < B_tc)
      (hpcL' : c_L'.pc = basePC + relocOff mode p_R c_R'.pc)
      (htR' : c_R'.time = c_R.time + 1) (htL' : c_L'.time ≤ c_L.time + 2)
      (hqR' : c_R'.queries = c_R.queries) (hqL' : c_L'.queries = c_L.queries)
      (hCaps : ∀ j : Fin 4, c_L'.data.regs (capReg j) = c_L.data.regs (capReg j))
      (hMemOut : ∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr)
      (hPres : ∀ rg, IsRelocPreservedReg mode rg → c_L'.data.regs rg = c_L.data.regs rg)
  | rand (d s : Fin r_R)
      (hpR : p_R[c_R.pc]? = some (.rand d s)) (htR : c_R.time + 1 ≤ maxTime_R)
      (hpL : p_L[c_L.pc]? = some (.rand (fR d) (fR s)))
      (hFitS : c_L.data.regs (fR s) < 2 ^ w) (hEqS : c_L.data.regs (fR s) = c_R.data.regs s)
      (hStepV : ∀ v : Fin (c_R.data.regs s + 1),
        let nextR : RAMCfg r_R := ⟨c_R.pc + 1, c_R.data.set d v.val, c_R.time + 1, c_R.queries, c_R.touched⟩
        let nextL : RAMCfg (linkRegs r_R r_A) :=
          ⟨c_L.pc + 1, c_L.data.set (fR d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
        RAMStep.next nextR ∈ supportAnsAt (spec := W) ansB
          (ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R) ∧
        ramRunHaltsAt W w p_R maxTime_R Q_R S_R ansB (fun s => ∀ a ∈ s, a < bankSize) post_R fuel nextR ∧
        RAMDataFits w nextR.data ∧ RAMDataFits w nextL.data ∧
        PhaseRel w bankBase bankSize nextR nextL ∧
        nextL.pc = basePC + relocOff mode p_R nextR.pc ∧
        (∀ j : Fin 4, nextL.data.regs (capReg j) = c_L.data.regs (capReg j)) ∧
        (∀ rg, IsRelocPreservedReg mode rg → nextL.data.regs rg = c_L.data.regs rg))
  | halt (ptr len : Fin r_R) (out_R : List Bool) (c_R_end : RAMCfg r_R)
      (c_ex : RAMCfg (linkRegs r_R r_A))
      (hpR : p_R[c_R.pc]? = some (.halt ptr len))
      (hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.halt out_R c_R_end))
      (hEnd : c_R_end.time ≤ maxTime_R ∧ c_R_end.queries ≤ Q_R ∧ c_R_end.touched.card ≤ S_R ∧
        (∀ a ∈ c_R_end.touched, a < bankSize) ∧ post_R out_R ⟨c_R_end.data, c_R_end.touched⟩)
      (hDNQ : DetNonQuery w p_L maxTime_L c_L c_ex)
      (hpcEx : c_ex.pc = exitPC)
      (htR : c_R.time ≤ c_R_end.time) (hqR : c_R_end.queries = c_R.queries)
      (htEx : c_ex.time ≤ c_L.time + 5) (hqEx : c_ex.queries = c_L.queries)
      (hFitsR' : RAMDataFits w c_R_end.data) (hFitsEx : RAMDataFits w c_ex.data)
      (hRelEx : PhaseRel w bankBase bankSize c_R_end c_ex)
      (hTcEx : ∀ a ∈ c_ex.touched, a < B_tc)
      (hOutEq : unpackWords w c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen) = out_R)
      (hOutLo : bankBase ≤ c_ex.data.regs regOutPtr)
      (hOutHi : c_ex.data.regs regOutPtr + wordsFor w (c_ex.data.regs regOutLen) ≤ bankBase + bankSize)
      (hCaps : ∀ j : Fin 4, c_ex.data.regs (capReg j) = c_L.data.regs (capReg j))
      (hMemOut : ∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_ex.data.mem addr = c_L.data.mem addr)
      (hPres : ∀ rg, IsRelocPreservedReg mode rg → c_ex.data.regs rg = c_L.data.regs rg)
  | query (ptr len outR outLen : Fin r_R)
      (hpc_lt : c_R.pc < p_R.length) (hI : p_R[c_R.pc] = .query ptr len outR outLen)

/-- **Master parametric single-step classifier for `relocProg` (all 9 non-`.query` instructions):**
covers `const`, `copy`, `bin`, `load`, `store`, `jump`, `branch`, `rand`, and `halt` for any
`CapMode` and any touched ceiling `B_tc` (`bankBase + bankSize ≤ B_tc`), returning `.query` only on
an actual `.query` instruction. -/
theorem relocProg_step_nonQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r_R r_A : ℕ} {w n_q maxTime_R Q_R S_R maxTime_L bankBase bankSize basePC exitPC abortPC B_tc : ℕ}
    {mode : CapMode} {p_R : RAMProgram r_R} {p_L : RAMProgram (linkRegs r_R r_A)}
    {ansB : W.Domain → ℕ} {post_R : List Bool → RAMSnapshot r_R → Prop}
    {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)}
    (hw2 : 2 ≤ w)
    (hBankTop : bankBase + bankSize ≤ B_tc)
    (hBankFit : bankBase + bankSize < 2 ^ w)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hH : ramRunHaltsAt W w p_R maxTime_R Q_R S_R ansB (fun s => ∀ a ∈ s, a < bankSize) post_R
      (fuel + 1) c_R)
    (hFitsR : RAMDataFits w c_R.data)
    (hFitsL : RAMDataFits w c_L.data)
    (hRel : PhaseRel w bankBase bankSize c_R c_L)
    (hTcL : ∀ a ∈ c_L.touched, a < B_tc)
    (hpcL : c_L.pc = basePC + relocOff mode p_R c_R.pc)
    (hTimeL : c_L.time + 5 ≤ maxTime_L) :
    RelocNonQueryStep W w maxTime_R Q_R S_R maxTime_L bankBase bankSize basePC exitPC B_tc
      mode p_R p_L ansB post_R fuel c_R c_L := by
  have hFRNotSys : ∀ (i : Fin r_R) (s : ℕ) (hs : s < 22), fR (r_A := r_A) i ≠ sysReg s hs :=
    fun i s hs => (sysReg_ne_fR s hs i).symm
  have hCapNeFR : ∀ (j : Fin 4) (i : Fin r_R), capReg (r_R := r_R) (r_A := r_A) j ≠ fR i := by
    intro j i
    rcases j with ⟨_ | _ | _ | _ | _, hj⟩
    · exact sysReg_ne_fR 6 (by decide) i
    · exact sysReg_ne_fR 7 (by decide) i
    · exact sysReg_ne_fR 8 (by decide) i
    · exact sysReg_ne_fR 9 (by decide) i
    · omega
  have hpc_lt : c_R.pc < p_R.length := pc_lt_length_of_ramRunHaltsAt W hH
  have hp_R : p_R[c_R.pc]? = some p_R[c_R.pc] := List.getElem?_eq_getElem hpc_lt
  have hSegL := relocProg_progAt w n_q mode p_R basePC exitPC abortPC hProg hpc_lt
  obtain ⟨_, _, _, _, _, hStepR⟩ := hH
  have hNoFault : ¬ (ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure .fault) := by
    intro hEqF; apply hStepR .fault; rw [hEqF]; exact mem_supportAnsAt_pure' ansB _
  cases hI : p_R[c_R.pc] with
  | «macro» _ _ _ _ _ =>
      exfalso; apply hNoFault; rw [hI] at hp_R
      unfold ramStepWithin ramStep; simp only [hp_R, ramInstrPreCost]
      split_ifs <;> simp [RAMMacros.none]
  | query ptr len outR outLen =>
      exact .query ptr len outR outLen hpc_lt hI
  | const d v =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, hNP]
      have hFv : Fits w v := by
        by_contra hNF; apply hNoFault; unfold ramStepWithin ramStep
        simp [hp_R, ramInstrPreCost, htR, hNF]
      let c_R' : RAMCfg r_R := ⟨c_R.pc + 1, c_R.data.set d v, c_R.time + 1, c_R.queries, c_R.touched⟩
      have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.next c_R') := by
        unfold ramStepWithin ramStep; simp [hp_R, ramInstrPreCost, htR, hFv, c_R']
      have hMemS := mem_supportAnsAt_pure' ansB (RAMStep.next c_R'); rw [← hSW] at hMemS
      have hpL0 : p_L[c_L.pc]? = some (.const (fR d) v) := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpcL]
        simpa [relocInstr] using h0
      let c_L' : RAMCfg _ := ⟨c_L.pc + 1, c_L.data.set (fR d) v, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dStep : DetNonQuery w p_L maxTime_L c_L c_L' := dnq_const c_L hpL0 hFv (by omega)
      exact .det c_R' c_L' (fun _ _ _ _ h => by rw [hp_R] at h; cases h) hSW
        (hStepR (.next c_R') hMemS) dStep
        ((ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemS)).1 c_R' rfl)
        (dStep.preserves_ramDataFits hFitsL) (hRel.set_fR c_R' c_L' d v rfl rfl) hTcL
        (by dsimp [c_L', c_R']; rw [hpcL, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        rfl (by dsimp [c_L']; omega) rfl rfl
        (fun j => by simp [c_L', RAMData.set, Function.update_of_ne (hCapNeFR j d)])
        (fun _ _ => rfl)
        (fun rg hP => by simp [c_L', RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.1 d)])
  | copy d s =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, hNP]
      let c_R' : RAMCfg r_R :=
        ⟨c_R.pc + 1, c_R.data.set d (c_R.data.regs s), c_R.time + 1, c_R.queries, c_R.touched⟩
      have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.next c_R') := by
        unfold ramStepWithin ramStep; simp [hp_R, ramInstrPreCost, htR, c_R']
      have hMemS := mem_supportAnsAt_pure' ansB (RAMStep.next c_R'); rw [← hSW] at hMemS
      have hpL0 : p_L[c_L.pc]? = some (.copy (fR d) (fR s)) := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpcL]
        simpa [relocInstr] using h0
      let c_L' : RAMCfg _ :=
        ⟨c_L.pc + 1, c_L.data.set (fR d) (c_R.data.regs s), c_L.time + 1, c_L.queries, c_L.touched⟩
      have dStep : DetNonQuery w p_L maxTime_L c_L c_L' :=
        dnq_copy c_L hpL0 (hRel.regs_eq s) (by omega)
      exact .det c_R' c_L' (fun _ _ _ _ h => by rw [hp_R] at h; cases h) hSW
        (hStepR (.next c_R') hMemS) dStep
        ((ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemS)).1 c_R' rfl)
        (dStep.preserves_ramDataFits hFitsL) (hRel.set_fR c_R' c_L' d _ rfl rfl) hTcL
        (by dsimp [c_L', c_R']; rw [hpcL, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        rfl (by dsimp [c_L']; omega) rfl rfl
        (fun j => by simp [c_L', RAMData.set, Function.update_of_ne (hCapNeFR j d)])
        (fun _ _ => rfl)
        (fun rg hP => by simp [c_L', RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.1 d)])
  | bin op d i j =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, hNP]
      let v := op.eval (c_R.data.regs i) (c_R.data.regs j)
      have hFv : Fits w v := by
        by_contra hNF; apply hNoFault; unfold ramStepWithin ramStep
        simp [hp_R, ramInstrPreCost, htR, hNF, v]
      let c_R' : RAMCfg r_R := ⟨c_R.pc + 1, c_R.data.set d v, c_R.time + 1, c_R.queries, c_R.touched⟩
      have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.next c_R') := by
        unfold ramStepWithin ramStep; simp [hp_R, ramInstrPreCost, htR, hFv, v, c_R']
      have hMemS := mem_supportAnsAt_pure' ansB (RAMStep.next c_R'); rw [← hSW] at hMemS
      have hpL0 : p_L[c_L.pc]? = some (.bin op (fR d) (fR i) (fR j)) := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpcL]
        simpa [relocInstr] using h0
      let c_L' : RAMCfg _ := ⟨c_L.pc + 1, c_L.data.set (fR d) v, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dStep : DetNonQuery w p_L maxTime_L c_L c_L' :=
        dnq_bin c_L hpL0 (by rw [hRel.regs_eq i, hRel.regs_eq j]) hFv (by omega)
      exact .det c_R' c_L' (fun _ _ _ _ h => by rw [hp_R] at h; cases h) hSW
        (hStepR (.next c_R') hMemS) dStep
        ((ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemS)).1 c_R' rfl)
        (dStep.preserves_ramDataFits hFitsL) (hRel.set_fR c_R' c_L' d v rfl rfl) hTcL
        (by dsimp [c_L', c_R']; rw [hpcL, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        rfl (by dsimp [c_L']; omega) rfl rfl
        (fun j' => by simp [c_L', RAMData.set, Function.update_of_ne (hCapNeFR j' d)])
        (fun _ _ => rfl)
        (fun rg hP => by simp [c_L', RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.1 d)])
  | load d a =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, hNP]
      let addr := c_R.data.regs a
      let c_R' : RAMCfg r_R :=
        ⟨c_R.pc + 1, c_R.data.set d (c_R.data.mem addr), c_R.time + 1, c_R.queries,
          insert addr c_R.touched⟩
      have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.next c_R') := by
        unfold ramStepWithin ramStep; simp [hp_R, ramInstrPreCost, htR, addr, c_R']
      have hMemS := mem_supportAnsAt_pure' ansB (RAMStep.next c_R'); rw [← hSW] at hMemS
      have hH' := hStepR (.next c_R') hMemS
      have hAddrLt : addr < bankSize := by
        cases fuel with
        | zero => exact False.elim hH'
        | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hpL0 : p_L[c_L.pc]? = some (.bin .add regTmp1 (fR a) regBank) := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpcL]
        simpa [relocInstr] using h0
      have hpL1 : p_L[c_L.pc + 1]? = some (.load (fR d) regTmp1) := by
        have h1 := hSegL 1 (by simp [relocInstrLen]); rw [hpcL]
        simpa [relocInstr] using h1
      let x1 : RAMCfg _ := ⟨c_L.pc + 1, c_L.data.set regTmp1 (bankBase + addr),
        c_L.time + 1, c_L.queries, c_L.touched⟩
      let c_L' : RAMCfg _ :=
        ⟨c_L.pc + 2, x1.data.set (fR d) (c_R.data.mem addr), c_L.time + 2, c_L.queries,
          insert (bankBase + addr) c_L.touched⟩
      have dStep : DetNonQuery w p_L maxTime_L c_L c_L' :=
        (dnq_bin c_L hpL0 (by simp [RAMBinOp.eval, hRel.regs_eq a, hRel.bank_ok, addr, Nat.add_comm])
          (by unfold Fits; omega) (by omega)).trans
        (dnq_load x1 hpL1 (by simp [x1, RAMData.set]) (hRel.mem_eq addr hAddrLt) (by dsimp [x1]; omega))
      have hRel' : PhaseRel w bankBase bankSize c_R' c_L' :=
        { zero_ok := by simp [c_L', x1, RAMData.set, Function.update_of_ne (sysReg_ne_fR 0 (by decide) d),
            Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hRel.zero_ok]
          one_ok := by simp [c_L', x1, RAMData.set, Function.update_of_ne (sysReg_ne_fR 1 (by decide) d),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hRel.one_ok]
          bank_ok := by simp [c_L', x1, RAMData.set, Function.update_of_ne (sysReg_ne_fR 3 (by decide) d),
            Function.update_of_ne (sysReg_ne (by decide) : regBank ≠ regTmp1), hRel.bank_ok]
          banksz_ok := by simp [c_L', x1, RAMData.set, Function.update_of_ne (sysReg_ne_fR 4 (by decide) d),
            Function.update_of_ne (sysReg_ne (by decide) : regBankSz ≠ regTmp1), hRel.banksz_ok]
          caps_fit := fun j => by
            simp [c_L', x1, RAMData.set, Function.update_of_ne (hCapNeFR j d),
              Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide)), hRel.caps_fit j]
          regs_eq := fun i => by
            by_cases hi : i = d
            · subst hi; simp [c_L', c_R', RAMData.set]
            · simp [c_L', x1, c_R', RAMData.set, Function.update_of_ne hi,
                Function.update_of_ne (fR_injective.ne hi),
                Function.update_of_ne (hFRNotSys i 16 (by decide)), hRel.regs_eq i]
          mem_eq := hRel.mem_eq }
      have hTcL' : ∀ x ∈ c_L'.touched, x < B_tc := fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · omega
        · exact hTcL x hx'
      exact .det c_R' c_L' (fun _ _ _ _ h => by rw [hp_R] at h; cases h) hSW hH' dStep
        ((ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemS)).1 c_R' rfl)
        (dStep.preserves_ramDataFits hFitsL) hRel' hTcL'
        (by dsimp [c_L', c_R']; rw [hpcL, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        rfl (by dsimp [c_L']; omega) rfl rfl
        (fun j => by simp [c_L', x1, RAMData.set, Function.update_of_ne (hCapNeFR j d),
          Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide))])
        (fun _ _ => rfl)
        (fun rg hP => by simp [c_L', x1, RAMData.set, Function.update_of_ne (hP.2.2.2.2.2.2.1 d),
          Function.update_of_ne hP.1])
  | store a s =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, hNP]
      let addr := c_R.data.regs a
      let val := c_R.data.regs s
      let c_R' : RAMCfg r_R :=
        ⟨c_R.pc + 1, ⟨c_R.data.regs, Function.update c_R.data.mem addr val⟩,
          c_R.time + 1, c_R.queries, insert addr c_R.touched⟩
      have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.next c_R') := by
        unfold ramStepWithin ramStep; simp [hp_R, ramInstrPreCost, htR, addr, val, c_R']
      have hMemS := mem_supportAnsAt_pure' ansB (RAMStep.next c_R'); rw [← hSW] at hMemS
      have hH' := hStepR (.next c_R') hMemS
      have hAddrLt : addr < bankSize := by
        cases fuel with
        | zero => exact False.elim hH'
        | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hpL0 : p_L[c_L.pc]? = some (.bin .add regTmp1 (fR a) regBank) := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpcL]
        simpa [relocInstr] using h0
      have hpL1 : p_L[c_L.pc + 1]? = some (.store regTmp1 (fR s)) := by
        have h1 := hSegL 1 (by simp [relocInstrLen]); rw [hpcL]
        simpa [relocInstr] using h1
      let x1 : RAMCfg _ := ⟨c_L.pc + 1, c_L.data.set regTmp1 (bankBase + addr),
        c_L.time + 1, c_L.queries, c_L.touched⟩
      let c_L' : RAMCfg _ :=
        ⟨c_L.pc + 2, ⟨x1.data.regs, Function.update c_L.data.mem (bankBase + addr) val⟩,
          c_L.time + 2, c_L.queries, insert (bankBase + addr) c_L.touched⟩
      have dStep : DetNonQuery w p_L maxTime_L c_L c_L' :=
        (dnq_bin c_L hpL0 (by simp [RAMBinOp.eval, hRel.regs_eq a, hRel.bank_ok, addr, Nat.add_comm])
          (by unfold Fits; omega) (by omega)).trans
        (dnq_store x1 hpL1 (by simp [x1, RAMData.set])
          (by simp [x1, RAMData.set, Function.update_of_ne (hFRNotSys s 16 (by decide)),
                hRel.regs_eq s, val])
          (by dsimp [x1]; omega))
      have hRel' : PhaseRel w bankBase bankSize c_R' c_L' :=
        { zero_ok := by simp [c_L', x1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hRel.zero_ok]
          one_ok := by simp [c_L', x1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hRel.one_ok]
          bank_ok := by simp [c_L', x1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regBank ≠ regTmp1), hRel.bank_ok]
          banksz_ok := by simp [c_L', x1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regBankSz ≠ regTmp1), hRel.banksz_ok]
          caps_fit := fun j => by
            simp [c_L', x1, RAMData.set,
              Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide)), hRel.caps_fit j]
          regs_eq := fun i => by
            simp [c_L', x1, c_R', RAMData.set, Function.update_of_ne (hFRNotSys i 16 (by decide)),
              hRel.regs_eq i]
          mem_eq := fun off hoff => by
            by_cases ho : off = addr
            · subst ho; simp [c_L', c_R']
            · simp [c_L', c_R', Function.update_of_ne ho,
                Function.update_of_ne (show bankBase + off ≠ bankBase + addr by omega),
                hRel.mem_eq off hoff] }
      have hTcL' : ∀ x ∈ c_L'.touched, x < B_tc := fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · omega
        · exact hTcL x hx'
      exact .det c_R' c_L' (fun _ _ _ _ h => by rw [hp_R] at h; cases h) hSW hH' dStep
        ((ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemS)).1 c_R' rfl)
        (dStep.preserves_ramDataFits hFitsL) hRel' hTcL'
        (by dsimp [c_L', c_R']; rw [hpcL, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl)
        rfl (by dsimp [c_L']; omega) rfl rfl
        (fun j => by simp [c_L', x1, RAMData.set,
          Function.update_of_ne (capReg_ne_other_sys j 16 (by decide) (by decide))])
        (fun u hu => Function.update_of_ne (show u ≠ bankBase + addr by dsimp [addr] at hAddrLt; omega) val c_L.data.mem)
        (fun rg hP => by simp [c_L', x1, RAMData.set, Function.update_of_ne hP.1])
  | jump t =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, hNP]
      let c_R' : RAMCfg r_R := { c_R with pc := t, time := c_R.time + 1 }
      have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.next c_R') := by
        unfold ramStepWithin ramStep; simp [hp_R, ramInstrPreCost, htR, c_R']
      have hMemS := mem_supportAnsAt_pure' ansB (RAMStep.next c_R'); rw [← hSW] at hMemS
      have hH' := hStepR (.next c_R') hMemS
      have ht_lt : t < p_R.length := pc_lt_length_of_ramRunHaltsAt W hH'
      have hpL0 : p_L[c_L.pc]? = some (.jump (basePC + relocOff mode p_R t)) := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpcL]
        simpa [relocInstr, relocTarget, ht_lt] using h0
      let c_L' : RAMCfg _ := { c_L with pc := basePC + relocOff mode p_R t, time := c_L.time + 1 }
      exact .det c_R' c_L' (fun _ _ _ _ h => by rw [hp_R] at h; cases h) hSW hH'
        (dnq_jump c_L hpL0 (by omega)) hFitsR hFitsL (hRel.of_data c_R' c_L' rfl rfl) hTcL rfl
        rfl (by dsimp [c_L']; omega) rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | branch cnd t =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, hNP]
      let bVal : Bool := match cnd with
        | .eq i j => decide (c_R.data.regs i = c_R.data.regs j)
        | .lt i j => decide (c_R.data.regs i < c_R.data.regs j)
      let nextPC := if bVal then t else c_R.pc + 1
      let c_R' : RAMCfg r_R := { c_R with pc := nextPC, time := c_R.time + 1 }
      have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R = pure (.next c_R') := by
        unfold ramStepWithin ramStep
        cases cnd <;> simp [hp_R, ramInstrPreCost, htR, bVal, nextPC, c_R']
      have hMemS := mem_supportAnsAt_pure' ansB (RAMStep.next c_R'); rw [← hSW] at hMemS
      have hH' := hStepR (.next c_R') hMemS
      have hNextLt : nextPC < p_R.length := pc_lt_length_of_ramRunHaltsAt W hH'
      let c_L' : RAMCfg _ := { c_L with pc := basePC + relocOff mode p_R nextPC, time := c_L.time + 1 }
      have dStep : DetNonQuery w p_L maxTime_L c_L c_L' := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0
        cases cnd with
        | eq i j =>
            by_cases he : c_R.data.regs i = c_R.data.regs j
            · have ht_lt : t < p_R.length := by simpa [nextPC, bVal, he] using hNextLt
              have hpL0 : p_L[c_L.pc]? =
                  some (.branch (.eq (fR i) (fR j)) (basePC + relocOff mode p_R t)) := by
                rw [hpcL]; simpa [relocInstr, relocTarget, ht_lt] using h0
              simpa [c_L', nextPC, bVal, he] using
                dnq_branch_eq_true c_L hpL0 (by rw [hRel.regs_eq i, hRel.regs_eq j, he]) (by omega)
            · have hpL0 : p_L[c_L.pc]? =
                  some (.branch (.eq (fR i) (fR j)) (relocTarget mode p_R basePC abortPC t)) := by
                rw [hpcL]; simpa [relocInstr] using h0
              have hOff1 : basePC + relocOff mode p_R (c_R.pc + 1) = c_L.pc + 1 := by
                rw [hpcL, relocOff_succ_of_lt mode p_R hpc_lt, hI]; simp [relocInstrLen]; omega
              simpa [c_L', nextPC, bVal, he, hOff1] using
                dnq_branch_eq_false c_L hpL0 (by rw [hRel.regs_eq i, hRel.regs_eq j]; exact he) (by omega)
        | lt i j =>
            by_cases hl : c_R.data.regs i < c_R.data.regs j
            · have ht_lt : t < p_R.length := by simpa [nextPC, bVal, hl] using hNextLt
              have hpL0 : p_L[c_L.pc]? =
                  some (.branch (.lt (fR i) (fR j)) (basePC + relocOff mode p_R t)) := by
                rw [hpcL]; simpa [relocInstr, relocTarget, ht_lt] using h0
              simpa [c_L', nextPC, bVal, hl] using
                dnq_branch_lt_true c_L hpL0 (by rw [hRel.regs_eq i, hRel.regs_eq j]; exact hl) (by omega)
            · have hpL0 : p_L[c_L.pc]? =
                  some (.branch (.lt (fR i) (fR j)) (relocTarget mode p_R basePC abortPC t)) := by
                rw [hpcL]; simpa [relocInstr] using h0
              have hOff1 : basePC + relocOff mode p_R (c_R.pc + 1) = c_L.pc + 1 := by
                rw [hpcL, relocOff_succ_of_lt mode p_R hpc_lt, hI]; simp [relocInstrLen]; omega
              simpa [c_L', nextPC, bVal, hl, hOff1] using
                dnq_branch_lt_false c_L hpL0 (by rw [hRel.regs_eq i, hRel.regs_eq j]; exact hl) (by omega)
      exact .det c_R' c_L' (fun _ _ _ _ h => by rw [hp_R] at h; cases h) hSW hH' dStep
        hFitsR hFitsL (hRel.of_data c_R' c_L' rfl rfl) hTcL rfl
        rfl (by dsimp [c_L']; omega) rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | rand d s =>
      rw [hI] at hp_R hSegL
      have htR : c_R.time + 1 ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, hNP]
      have hpL0 : p_L[c_L.pc]? = some (.rand (fR d) (fR s)) := by
        have h0 := hSegL 0 (by simp [relocInstrLen]); rw [Nat.add_zero] at h0; rw [hpcL]
        simpa [relocInstr] using h0
      have hFitSL : c_L.data.regs (fR s) < 2 ^ w := by rw [hRel.regs_eq s]; exact hFitsR.1 s
      refine .rand d s hp_R htR hpL0 hFitSL (hRel.regs_eq s) fun v => ?_
      have hFv : Fits w v.val := by unfold Fits; have := v.isLt; have := hFitsR.1 s; omega
      let nextR : RAMCfg r_R := ⟨c_R.pc + 1, c_R.data.set d v.val, c_R.time + 1, c_R.queries, c_R.touched⟩
      let nextL : RAMCfg _ := ⟨c_L.pc + 1, c_L.data.set (fR d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
      have hMemV : RAMStep.next nextR ∈ supportAnsAt (spec := W) ansB
          (ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R) := by
        have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R =
            ((OracleSpec.query (spec := unifSpec + W) (.inl (c_R.data.regs s)) :
                OracleComp (unifSpec + W) (Fin (c_R.data.regs s + 1))) >>=
              fun u => if Fits w u.val then
                pure (.next ⟨c_R.pc + 1, c_R.data.set d u.val, c_R.time + 1, c_R.queries, c_R.touched⟩)
              else pure .fault) := by
          unfold ramStepWithin ramStep
          simp only [hp_R, ramInstrPreCost, htR, ↓reduceIte, bind_assoc]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun u _ => ?_
          by_cases hFu : Fits w u.val <;> simp [hFu, htR]
        rw [hSW]
        refine mem_supportAnsAt_inl' ansB (c_R.data.regs s) _ v ?_
        simp only [hFv, ↓reduceIte]; exact mem_supportAnsAt_pure' ansB _
      have hFitsLv : RAMDataFits w nextL.data := by
        refine ⟨fun i => ?_, hFitsL.2⟩
        by_cases hi : i = fR d
        · subst hi; simpa [nextL, RAMData.set, Fits] using hFv
        · simp [nextL, RAMData.set, Function.update_of_ne hi, hFitsL.1 i]
      exact ⟨hMemV, hStepR (.next nextR) hMemV,
        (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemV)).1 nextR rfl,
        hFitsLv, hRel.set_fR nextR nextL d v.val rfl rfl,
        by dsimp [nextL, nextR]; rw [hpcL, relocOff_succ_of_lt mode p_R hpc_lt, hI]; rfl,
        fun j => by simp [RAMData.set, Function.update_of_ne (hCapNeFR j d)],
        fun rg hP => by dsimp [nextL, RAMData.set]; exact Function.update_of_ne (hP.2.2.2.2.2.2.1 d) _ _⟩
  | halt ptr len =>
      rw [hI] at hp_R hSegL
      let nw := wordsFor w (c_R.data.regs len)
      have htR : c_R.time + (1 + nw) ≤ maxTime_R := by
        by_contra hNP; apply hNoFault; unfold ramStepWithin; simp [hp_R, ramInstrPreCost, nw, hNP]
      have hFitsH : Fits w (c_R.data.regs ptr + nw) := by
        by_contra hNF; apply hNoFault; unfold ramStepWithin ramStep
        simp [hp_R, ramInstrPreCost, nw, htR, hNF]
      have htR' : c_R.time + 1 + nw ≤ maxTime_R := by omega
      let out_R := unpackWords w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)
      let c_R_end : RAMCfg r_R :=
        { c_R with time := c_R.time + 1 + nw
                   touched := c_R.touched ∪ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw) }
      have hSW : ramStepWithin (spec := W) w RAMMacros.none maxTime_R p_R c_R =
          pure (.halt out_R c_R_end) := by
        unfold ramStepWithin ramStep
        simp [hp_R, ramInstrPreCost, htR, htR', hFitsH, out_R, c_R_end, nw]
      have hMemH := mem_supportAnsAt_pure' ansB (RAMStep.halt out_R c_R_end); rw [← hSW] at hMemH
      have hEndR := hStepR (.halt out_R c_R_end) hMemH
      have hRangeH : ∀ x ∈ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw), x < bankSize :=
        fun x hx => hEndR.2.2.2.1 x (Finset.mem_union_right _ hx)
      have hPtrLt : 0 < c_R.data.regs len → c_R.data.regs ptr < bankSize := fun hpos => by
        have hposNw : 1 ≤ nw := by
          dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
          exact Nat.div_pos (by omega) (by omega)
        exact hRangeH (c_R.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      have hHaltProg : ProgAt p_L c_L.pc (relocHaltCode (r_A := r_A) ptr len exitPC c_L.pc) := by
        rw [hpcL]; simpa [relocInstr] using hSegL
      obtain ⟨c_ex, dEx, hpcEx, htEx, hqEx, hmemEx, htcEx, hOPEx, hOLEx, hFrEx⟩ :=
        relocHaltCode_dnq (maxTime := maxTime_L) hBankFit hHaltProg c_L rfl hRel.zero_ok hRel.bank_ok
          (by rw [hRel.regs_eq len, hRel.regs_eq ptr]; exact hPtrLt) hTimeL
      rw [hRel.regs_eq len, hRel.regs_eq ptr] at hOPEx
      rw [hRel.regs_eq len] at hOLEx
      have hOutBounds : bankBase ≤ c_ex.data.regs regOutPtr ∧
          c_ex.data.regs regOutPtr + wordsFor w (c_ex.data.regs regOutLen) ≤ bankBase + bankSize := by
        rw [hOPEx, hOLEx]
        by_cases hl0 : c_R.data.regs len = 0
        · simp [hl0, wordsFor_zero]
        · have hposNw : 1 ≤ nw := by
            dsimp [nw]; simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
            exact Nat.div_pos (by omega) (by omega)
          have hEndLt := hRangeH (c_R.data.regs ptr + nw - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          simp only [hl0, ↓reduceIte]; dsimp [nw] at hEndLt; omega
      have hRelEx : PhaseRel w bankBase bankSize c_R_end c_ex :=
        { zero_ok := (hFrEx regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.zero_ok
          one_ok := (hFrEx regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.one_ok
          bank_ok := (hFrEx regBank (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.bank_ok
          banksz_ok := (hFrEx regBankSz (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hRel.banksz_ok
          caps_fit := fun j => by
            rw [hFrEx (capReg j) (capReg_ne_other_sys j 14 (by decide) (by decide))
              (capReg_ne_other_sys j 15 (by decide) (by decide))]
            exact hRel.caps_fit j
          regs_eq := fun i => (hFrEx (fR i) (hFRNotSys i 14 (by decide))
            (hFRNotSys i 15 (by decide))).trans (hRel.regs_eq i)
          mem_eq := by rw [hmemEx]; exact hRel.mem_eq }
      refine .halt ptr len out_R c_R_end c_ex hp_R hSW hEndR dEx hpcEx
        (by dsimp [c_R_end]; omega) rfl htEx hqEx hFitsR (dEx.preserves_ramDataFits hFitsL)
        hRelEx (htcEx ▸ hTcL) ?_ hOutBounds.1 hOutBounds.2
        (fun j => hFrEx (capReg j) (capReg_ne_other_sys j 14 (by decide) (by decide))
          (capReg_ne_other_sys j 15 (by decide) (by decide)))
        (fun _ _ => by rw [hmemEx])
        (fun rg hP => hFrEx rg hP.2.2.2.2.1 hP.2.2.2.2.2.1)
      rw [hmemEx, hOPEx, hOLEx]
      by_cases hl0 : c_R.data.regs len = 0
      · simp [hl0, unpackWords_zero, out_R]
      · rw [ite_eq_right_iff.2 fun h => absurd h hl0]
        exact unpackWords_bank_shift hRel.mem_eq hRangeH

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompExecCodecsRAM
