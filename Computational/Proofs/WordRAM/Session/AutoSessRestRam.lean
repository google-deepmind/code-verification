/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.WordRAM.Link.NativeRelocCap  -- proof-setup: allow-public-import ProgAt and ramExec appear in exported straight-line block execution theorems
public meta import Lean

/-!
# Reflective Straight-Line Word-RAM Block Executor (`AutoSessRestRam`)

**Not trusted** (`0` `ReductionDsl` imports). Collapses multi-instruction straight-line Word-RAM
execution proofs (`ramRunWithin`, `ramExec`, and deterministic step chains) into single reflective
block applications with automatic register-frame and memory-frame preservation:

* `stepData` / `runStraightData`: pure symbolic execution of straight-line blocks (`.const`,
  `.copy`, `.bin`, `.load`, `.store`, and fall-through `.branch`).
* `stepTouched` / `runStraightTouched`: exact touched-cell trace over a block.
* `stepSafe` / `runStraightSafe` (and `stepSafeDet` / `runStraightSafeDet` with `< 2 ^ w` address
  side-conditions for `DetSteps`): minimal per-instruction safety obligations.
* `ramRunWithin_straight` & `ramExec_straight`: one-shot block execution theorems.
* `runStraightData_regs_of_not_written` & `runStraightData_mem_of_no_store`: decidable frame
  lemmas avoiding manual `Function.update_of_ne` chains.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMProgram
  RAMStep ramInstrPreCost ramRunWithin ramStep ramStepWithin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec ramExec_step)

namespace Computational.Proofs.WordRAM.Session.AutoSessRestRam

/-! ## §1. Pure Straight-Line Semantics & Safety Predicates -/

section StraightDefs

/-- Single-instruction data transition for straight-line instructions (and fall-through branches). -/
@[expose] def stepData {r : ℕ} : RAMInstr r → RAMData r → RAMData r
  | .const d v, x => x.set d v
  | .copy d s, x => x.set d (x.regs s)
  | .bin f d i j, x => x.set d (f.eval (x.regs i) (x.regs j))
  | .load d a, x => x.set d (x.mem (x.regs a))
  | .store a s, x => ⟨x.regs, Function.update x.mem (x.regs a) (x.regs s)⟩
  | .branch _ _, x => x
  | _, x => x

/-- Single-instruction touched-set update for straight-line instructions. -/
@[expose] def stepTouched {r : ℕ} : RAMInstr r → RAMData r → Finset ℕ → Finset ℕ
  | .load _ a, x, t => insert (x.regs a) t
  | .store a _, x, t => insert (x.regs a) t
  | _, _, t => t

/-- Minimal per-instruction safety obligation ensuring `ramStepWithin` steps cleanly to `pc + 1`. -/
@[expose] def stepSafe {r : ℕ} (w : ℕ) : RAMInstr r → RAMData r → Prop
  | .const _ v, _ => Fits w v
  | .copy _ _, _ => True
  | .bin f _ i j, x => Fits w (f.eval (x.regs i) (x.regs j))
  | .load _ _, _ => True
  | .store _ _, _ => True
  | .branch (.eq i j) _, x => x.regs i ≠ x.regs j
  | .branch (.lt i j) _, x => ¬ (x.regs i < x.regs j)
  | _, _ => False

/-- Strengthened safety obligation additionally tracking `x.regs a < 2 ^ w` on `.load`/`.store`
(for `DetSteps` touched-address invariants). -/
@[expose] def stepSafeDet {r : ℕ} (w : ℕ) : RAMInstr r → RAMData r → Prop
  | .const _ v, _ => Fits w v
  | .copy _ _, _ => True
  | .bin f _ i j, x => Fits w (f.eval (x.regs i) (x.regs j))
  | .load _ a, x => x.regs a < 2 ^ w
  | .store a _, x => x.regs a < 2 ^ w
  | .branch (.eq i j) _, x => x.regs i ≠ x.regs j
  | .branch (.lt i j) _, x => ¬ (x.regs i < x.regs j)
  | _, _ => False

theorem stepSafeDet_imp_stepSafe {r w : ℕ} {instr : RAMInstr r} {x : RAMData r}
    (h : stepSafeDet w instr x) : stepSafe w instr x := by
  cases instr with
  | branch cnd _ => cases cnd <;> exact h
  | load _ _ | store _ _ => trivial
  | _ => exact h

/-- Symbolic data state after executing straight-line block `blk` starting from `x`. -/
@[expose] def runStraightData {r : ℕ} : RAMProgram r → RAMData r → RAMData r
  | [], x => x
  | instr :: rest, x => runStraightData rest (stepData instr x)

/-- Exact touched-set after executing straight-line block `blk` starting from `(x, t)`. -/
@[expose] def runStraightTouched {r : ℕ} : RAMProgram r → RAMData r → Finset ℕ → Finset ℕ
  | [], _, t => t
  | instr :: rest, x, t => runStraightTouched rest (stepData instr x) (stepTouched instr x t)

/-- Block-level safety obligation for `runStraightData`. -/
@[expose] def runStraightSafe {r : ℕ} (w : ℕ) : RAMProgram r → RAMData r → Prop
  | [], _ => True
  | instr :: rest, x => stepSafe w instr x ∧ runStraightSafe w rest (stepData instr x)

/-- Block-level `DetSteps`-compatible safety obligation for `runStraightData`. -/
@[expose] def runStraightSafeDet {r : ℕ} (w : ℕ) : RAMProgram r → RAMData r → Prop
  | [], _ => True
  | instr :: rest, x => stepSafeDet w instr x ∧ runStraightSafeDet w rest (stepData instr x)

@[simp] theorem runStraightData_nil {r : ℕ} (x : RAMData r) : runStraightData [] x = x := rfl

@[simp] theorem runStraightData_cons {r : ℕ} (instr : RAMInstr r) (rest : RAMProgram r)
    (x : RAMData r) :
    runStraightData (instr :: rest) x = runStraightData rest (stepData instr x) := rfl

@[simp] theorem runStraightData_append {r : ℕ} (a b : RAMProgram r) (x : RAMData r) :
    runStraightData (a ++ b) x = runStraightData b (runStraightData a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons instr rest ih => exact ih (stepData instr x)

@[simp] theorem runStraightTouched_nil {r : ℕ} (x : RAMData r) (t : Finset ℕ) :
    runStraightTouched [] x t = t := rfl

@[simp] theorem runStraightTouched_cons {r : ℕ} (instr : RAMInstr r) (rest : RAMProgram r)
    (x : RAMData r) (t : Finset ℕ) :
    runStraightTouched (instr :: rest) x t =
      runStraightTouched rest (stepData instr x) (stepTouched instr x t) := rfl

@[simp] theorem runStraightTouched_append {r : ℕ} (a b : RAMProgram r)
    (x : RAMData r) (t : Finset ℕ) :
    runStraightTouched (a ++ b) x t =
      runStraightTouched b (runStraightData a x) (runStraightTouched a x t) := by
  induction a generalizing x t with
  | nil => rfl
  | cons instr rest ih => exact ih (stepData instr x) (stepTouched instr x t)

/-! ## §2. Decidable Register-Frame & Memory-Frame Lemmas -/

@[expose] def instrWritesReg {r : ℕ} (rg : Fin r) : RAMInstr r → Bool
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => decide (d = rg)
  | _ => false

@[expose] def blkWritesReg {r : ℕ} (rg : Fin r) (blk : RAMProgram r) : Bool :=
  blk.any (instrWritesReg rg)

@[expose] def instrIsStore {r : ℕ} : RAMInstr r → Bool
  | .store _ _ => true
  | _ => false

@[expose] def blkNoStore {r : ℕ} (blk : RAMProgram r) : Bool :=
  !(blk.any instrIsStore)

@[expose] def instrTouchesMem {r : ℕ} : RAMInstr r → Bool
  | .load _ _ | .store _ _ => true
  | _ => false

@[expose] def blkNoMem {r : ℕ} (blk : RAMProgram r) : Bool :=
  !(blk.any instrTouchesMem)

theorem stepData_regs_of_not_written {r : ℕ} (instr : RAMInstr r) (x : RAMData r) (rg : Fin r)
    (h : instrWritesReg rg instr = false) :
    (stepData instr x).regs rg = x.regs rg := by
  cases instr with
  | const d _ | copy d _ | bin _ d _ _ | load d _ =>
      have hne : rg ≠ d := by
        intro heq; subst heq; simp [instrWritesReg] at h
      simp [stepData, RAMData.set, Function.update_of_ne hne]
  | _ => rfl

theorem runStraightData_regs_of_not_written {r : ℕ} (blk : RAMProgram r) (x : RAMData r)
    (rg : Fin r) (h : blkWritesReg rg blk = false) :
    (runStraightData blk x).regs rg = x.regs rg := by
  induction blk generalizing x with
  | nil => rfl
  | cons instr rest ih =>
      simp only [blkWritesReg, List.any_cons, Bool.or_eq_false_iff] at h
      rw [runStraightData_cons, ih (stepData instr x) h.2,
        stepData_regs_of_not_written instr x rg h.1]

theorem stepData_mem_of_not_store {r : ℕ} (instr : RAMInstr r) (x : RAMData r)
    (h : instrIsStore instr = false) :
    (stepData instr x).mem = x.mem := by
  cases instr with
  | store _ _ => exact nomatch h
  | _ => rfl

theorem runStraightData_mem_of_no_store {r : ℕ} (blk : RAMProgram r) (x : RAMData r)
    (h : blkNoStore blk = true) :
    (runStraightData blk x).mem = x.mem := by
  induction blk generalizing x with
  | nil => rfl
  | cons instr rest ih =>
      simp only [blkNoStore, List.any_cons, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [runStraightData_cons, ih (stepData instr x) (by simp [blkNoStore, h.2]),
        stepData_mem_of_not_store instr x h.1]

theorem runStraightTouched_of_no_mem {r : ℕ} (blk : RAMProgram r) (x : RAMData r) (t : Finset ℕ)
    (h : blkNoMem blk = true) :
    runStraightTouched blk x t = t := by
  induction blk generalizing x t with
  | nil => rfl
  | cons instr rest ih =>
      simp only [blkNoMem, List.any_cons, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hst : stepTouched instr x t = t := by
        cases instr with
        | load _ _ | store _ _ => exact nomatch h.1
        | _ => rfl
      rw [runStraightTouched_cons, hst, ih (stepData instr x) t (by simp [blkNoMem, h.2])]

theorem stepTouched_subset_self {r : ℕ} (instr : RAMInstr r) (x : RAMData r) (t : Finset ℕ) :
    t ⊆ stepTouched instr x t := by
  cases instr with
  | load _ _ | store _ _ => exact Finset.subset_insert _ _
  | _ => exact Finset.Subset.refl _

theorem runStraightTouched_subset_self {r : ℕ} (blk : RAMProgram r) (x : RAMData r) (t : Finset ℕ) :
    t ⊆ runStraightTouched blk x t := by
  induction blk generalizing x t with
  | nil => exact Finset.Subset.refl _
  | cons instr rest ih =>
      exact (stepTouched_subset_self instr x t).trans (ih _ _)

end StraightDefs

/-! ## §3. `ProgAt` Slicing & One-Shot Execution Theorems -/

section BlockExecution

theorem progAt_cons {r : ℕ} {p : RAMProgram r} {off : ℕ} {instr : RAMInstr r} {rest : RAMProgram r}
    (h : ProgAt p off (instr :: rest)) :
    p[off]? = some instr ∧ ProgAt p (off + 1) rest := by
  refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), fun i hi => ?_⟩
  have h' := h (i + 1) (Nat.succ_lt_succ hi)
  simpa [Nat.add_assoc, Nat.add_comm 1 i] using h'

theorem progAt_slice {r : ℕ} {p : RAMProgram r} {base : ℕ} {seg : RAMProgram r}
    (h : ProgAt p base seg) (k m : ℕ) (hkm : k + m ≤ seg.length) :
    ProgAt p (base + k) ((seg.drop k).take m) := by
  intro i hi
  have hlen : ((seg.drop k).take m).length = m := by
    rw [List.length_take, List.length_drop]; omega
  have him : i < m := hlen ▸ hi
  have hki : k + i < seg.length := by omega
  have hAt := h (k + i) hki
  rw [show base + (k + i) = base + k + i by omega] at hAt
  rw [hAt]
  congr 1
  simp [List.getElem_take, List.getElem_drop]

theorem ramStepWithin_straight_one {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} {instr : RAMInstr r} {c : RAMCfg r}
    (hp : p[c.pc]? = some instr) (hsafe : stepSafe w instr c.data)
    (ht : c.time + 1 ≤ maxTime) :
    ramStepWithin (spec := spec) w M maxTime p c =
      pure (.next { c with
        pc := c.pc + 1
        data := stepData instr c.data
        time := c.time + 1
        touched := stepTouched instr c.data c.touched }) := by
  unfold ramStepWithin ramStep
  cases instr with
  | const d v =>
      simp only [stepSafe] at hsafe
      simp [hp, ramInstrPreCost, ht, hsafe, stepData, stepTouched]
  | copy d s =>
      simp [hp, ramInstrPreCost, ht, stepData, stepTouched]
  | bin f d i j =>
      simp only [stepSafe] at hsafe
      simp [hp, ramInstrPreCost, ht, hsafe, stepData, stepTouched]
  | load d a =>
      simp [hp, ramInstrPreCost, ht, stepData, stepTouched]
  | store a s =>
      simp [hp, ramInstrPreCost, ht, stepData, stepTouched]
  | branch cnd tgt =>
      cases cnd with
      | eq i j =>
          simp only [stepSafe] at hsafe
          simp [hp, ramInstrPreCost, ht, hsafe, stepData, stepTouched]
      | lt i j =>
          simp only [stepSafe] at hsafe
          simp [hp, ramInstrPreCost, ht, hsafe, stepData, stepTouched]
  | _ => exact False.elim hsafe

theorem stepSafeDet_not_query {r w : ℕ} {instr : RAMInstr r} {x : RAMData r}
    (h : stepSafeDet w instr x) (ptr len o ol : Fin r) :
    instr ≠ .query ptr len o ol := by
  intro heq; subst heq; exact False.elim h

theorem stepSafeDet_touched_mem {r w : ℕ} {instr : RAMInstr r} {x : RAMData r} {t : Finset ℕ}
    (h : stepSafeDet w instr x) {a : ℕ} (ha : a ∈ stepTouched instr x t) :
    a < 2 ^ w ∨ a ∈ t := by
  cases instr with
  | load _ addr | store addr _ =>
      simp only [stepTouched, Finset.mem_insert] at ha
      rcases ha with rfl | hat
      · exact Or.inl h
      · exact Or.inr hat
  | _ => exact Or.inr ha

/-- One-shot reflective block execution for `ramRunWithin` (works for any `RAMMacros`). -/
theorem ramRunWithin_straight {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} :
    ∀ (blk : RAMProgram r) (fuel : ℕ) (c : RAMCfg r),
      ProgAt p c.pc blk →
      runStraightSafe w blk c.data →
      c.time + blk.length ≤ maxTime →
      ramRunWithin (spec := spec) w M p maxTime (fuel + blk.length) c =
        ramRunWithin (spec := spec) w M p maxTime fuel
          { c with
            pc := c.pc + blk.length
            data := runStraightData blk c.data
            time := c.time + blk.length
            touched := runStraightTouched blk c.data c.touched }
  | [], _, _, _, _, _ => by simp
  | instr :: rest, fuel, c, hProg, ⟨hs1, hsRest⟩, hTime => by
      obtain ⟨hp0, hProgRest⟩ := progAt_cons hProg
      have hfuel : fuel + (instr :: rest).length = (fuel + rest.length) + 1 := by
        simp [List.length_cons]; omega
      rw [hfuel]
      conv_lhs => unfold ramRunWithin
      rw [ramStepWithin_straight_one hp0 hs1 (by simp [List.length_cons] at hTime; omega)]
      simp only [pure_bind]
      let c1 : RAMCfg r :=
        { c with
          pc := c.pc + 1
          data := stepData instr c.data
          time := c.time + 1
          touched := stepTouched instr c.data c.touched }
      have hih := ramRunWithin_straight (spec := spec) (w := w) (maxTime := maxTime) (M := M)
        (p := p) rest fuel c1 hProgRest hsRest
        (by dsimp [c1]; simp [List.length_cons] at hTime; omega)
      simpa [c1, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hih

/-- One-shot reflective block execution for `ramExec` (`RAMMacros.none`). -/
theorem ramExec_straight {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ (blk : RAMProgram r) (c : RAMCfg r),
      ProgAt p c.pc blk →
      runStraightSafe w blk c.data →
      c.time + blk.length ≤ maxTime →
      ramExec (spec := spec) w p maxTime c =
        ramExec (spec := spec) w p maxTime
          { c with
            pc := c.pc + blk.length
            data := runStraightData blk c.data
            time := c.time + blk.length
            touched := runStraightTouched blk c.data c.touched }
  | [], _, _, _, _ => by simp
  | instr :: rest, c, hProg, ⟨hs1, hsRest⟩, hTime => by
      obtain ⟨hp0, hProgRest⟩ := progAt_cons hProg
      have hlt : c.time < maxTime := by simp [List.length_cons] at hTime; omega
      rw [ramExec_step w p maxTime c hlt]
      rw [ramStepWithin_straight_one hp0 hs1 (by omega)]
      simp only [pure_bind]
      let c1 : RAMCfg r :=
        { c with
          pc := c.pc + 1
          data := stepData instr c.data
          time := c.time + 1
          touched := stepTouched instr c.data c.touched }
      have hih := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (p := p)
        rest c1 hProgRest hsRest
        (by dsimp [c1]; simp [List.length_cons] at hTime; omega)
      simpa [c1, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hih

/-- `ramExec_straight` parameterized by an explicit starting PC `off` (`c.pc = off`). -/
theorem ramExec_straight_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime off : ℕ} {p : RAMProgram r} (blk : RAMProgram r) (c : RAMCfg r)
    (hpc : c.pc = off) (hProg : ProgAt p off blk)
    (hSafe : runStraightSafe w blk c.data) (hTime : c.time + blk.length ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        { c with
          pc := off + blk.length
          data := runStraightData blk c.data
          time := c.time + blk.length
          touched := runStraightTouched blk c.data c.touched } := by
  subst hpc
  exact ramExec_straight blk c hProg hSafe hTime

end BlockExecution

/-! ## §4. Control-Flow Segment Trace Executor (`runSeg` & `ramExec_runSeg`)

Reflectively executes `n` steps inside any `ProgAt p basePC seg` — including taken `.branch`
and `.jump` instructions — with automatic register-frame, memory-frame, and touched-set
preservation derived from static checks over `seg`. -/

section SegTrace

/-- Next PC after one instruction at `pc` in `x`. -/
@[expose] def traceStepPC {r : ℕ} (pc : ℕ) : RAMInstr r → RAMData r → ℕ
  | .jump tgt, _ => tgt
  | .branch (.eq i j) tgt, x => if x.regs i = x.regs j then tgt else pc + 1
  | .branch (.lt i j) tgt, x => if x.regs i < x.regs j then tgt else pc + 1
  | _, _ => pc + 1

/-- Single-instruction safety obligation allowing `.const`, `.copy`, `.bin`, `.load`, `.store`,
`.jump`, and both taken & fall-through `.branch`. -/
@[expose] def traceStepSafe {r : ℕ} (w : ℕ) : RAMInstr r → RAMData r → Prop
  | .const _ v, _ => Fits w v
  | .copy _ _, _ => True
  | .bin f _ i j, x => Fits w (f.eval (x.regs i) (x.regs j))
  | .load _ _, _ => True
  | .store _ _, _ => True
  | .jump _, _ => True
  | .branch _ _, _ => True
  | _, _ => False

/-- `DetSteps`-compatible single-instruction safety obligation (also bounding load/store addresses
by `< 2 ^ w`). -/
@[expose] def traceStepSafeDet {r : ℕ} (w : ℕ) : RAMInstr r → RAMData r → Prop
  | .const _ v, _ => Fits w v
  | .copy _ _, _ => True
  | .bin f _ i j, x => Fits w (f.eval (x.regs i) (x.regs j))
  | .load _ a, x => x.regs a < 2 ^ w
  | .store a _, x => x.regs a < 2 ^ w
  | .jump _, _ => True
  | .branch _ _, _ => True
  | _, _ => False

theorem traceStepSafeDet_imp_traceStepSafe {r w : ℕ} {instr : RAMInstr r} {x : RAMData r}
    (h : traceStepSafeDet w instr x) : traceStepSafe w instr x := by
  cases instr with
  | load _ _ | store _ _ => trivial
  | _ => exact h

theorem traceStepSafeDet_not_query {r w : ℕ} {instr : RAMInstr r} {x : RAMData r}
    (h : traceStepSafeDet w instr x) (ptr len o ol : Fin r) :
    instr ≠ .query ptr len o ol := by
  intro heq; subst heq; exact False.elim h

theorem traceStepSafeDet_touched_mem {r w : ℕ} {instr : RAMInstr r} {x : RAMData r} {t : Finset ℕ}
    (h : traceStepSafeDet w instr x) {a : ℕ} (ha : a ∈ stepTouched instr x t) :
    a < 2 ^ w ∨ a ∈ t := by
  cases instr with
  | load _ addr | store addr _ =>
      simp only [stepTouched, Finset.mem_insert] at ha
      rcases ha with rfl | hat
      · exact Or.inl h
      · exact Or.inr hat
  | _ => exact Or.inr ha

/-- Execute `n` control-flow steps inside `seg` (placed at `basePC`), returning `(pc', data', touched')`. -/
@[expose] def runSeg {r : ℕ} (basePC : ℕ) (seg : RAMProgram r) :
    ℕ → ℕ → RAMData r → Finset ℕ → ℕ × RAMData r × Finset ℕ
  | 0, pc, x, t => (pc, x, t)
  | n + 1, pc, x, t =>
      match seg[pc - basePC]? with
      | some instr =>
          runSeg basePC seg n (traceStepPC pc instr x) (stepData instr x) (stepTouched instr x t)
      | none => (pc, x, t)

/-- Safety obligation ensuring all `n` steps of `runSeg` stay in-bounds of `seg` and satisfy
`traceStepSafe`. -/
@[expose] def runSegSafe {r : ℕ} (w basePC : ℕ) (seg : RAMProgram r) :
    ℕ → ℕ → RAMData r → Prop
  | 0, _, _ => True
  | n + 1, pc, x =>
      basePC ≤ pc ∧
      match seg[pc - basePC]? with
      | some instr =>
          traceStepSafe w instr x ∧
          runSegSafe w basePC seg n (traceStepPC pc instr x) (stepData instr x)
      | none => False

/-- `DetSteps`-compatible safety obligation for `runSeg`. -/
@[expose] def runSegSafeDet {r : ℕ} (w basePC : ℕ) (seg : RAMProgram r) :
    ℕ → ℕ → RAMData r → Prop
  | 0, _, _ => True
  | n + 1, pc, x =>
      basePC ≤ pc ∧
      match seg[pc - basePC]? with
      | some instr =>
          traceStepSafeDet w instr x ∧
          runSegSafeDet w basePC seg n (traceStepPC pc instr x) (stepData instr x)
      | none => False

theorem runSeg_regs_of_not_written {r : ℕ} (basePC : ℕ) (seg : RAMProgram r)
    (rg : Fin r) (h : blkWritesReg rg seg = false) :
    ∀ (n pc : ℕ) (x : RAMData r) (t : Finset ℕ),
      (runSeg basePC seg n pc x t).2.1.regs rg = x.regs rg
  | 0, _, _, _ => rfl
  | n + 1, pc, x, t => by
      dsimp only [runSeg]
      cases hget : seg[pc - basePC]? with
      | none => rfl
      | some instr =>
          have hmem : instr ∈ seg := List.mem_of_getElem? hget
          have hnw : instrWritesReg rg instr = false := by
            have hall := List.any_eq_false.mp h
            exact Bool.eq_false_iff.mpr (hall instr hmem)
          rw [runSeg_regs_of_not_written basePC seg rg h n _ _ _,
            stepData_regs_of_not_written instr x rg hnw]

theorem runSeg_mem_of_no_store {r : ℕ} (basePC : ℕ) (seg : RAMProgram r)
    (h : blkNoStore seg = true) :
    ∀ (n pc : ℕ) (x : RAMData r) (t : Finset ℕ),
      (runSeg basePC seg n pc x t).2.1.mem = x.mem
  | 0, _, _, _ => rfl
  | n + 1, pc, x, t => by
      dsimp only [runSeg]
      cases hget : seg[pc - basePC]? with
      | none => rfl
      | some instr =>
          have hmem : instr ∈ seg := List.mem_of_getElem? hget
          have hns : instrIsStore instr = false := by
            simp only [blkNoStore, Bool.not_eq_true'] at h
            exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h instr hmem)
          rw [runSeg_mem_of_no_store basePC seg h n _ _ _,
            stepData_mem_of_not_store instr x hns]

theorem runSeg_touched_of_no_mem {r : ℕ} (basePC : ℕ) (seg : RAMProgram r)
    (h : blkNoMem seg = true) :
    ∀ (n pc : ℕ) (x : RAMData r) (t : Finset ℕ),
      (runSeg basePC seg n pc x t).2.2 = t
  | 0, _, _, _ => rfl
  | n + 1, pc, x, t => by
      dsimp only [runSeg]
      cases hget : seg[pc - basePC]? with
      | none => rfl
      | some instr =>
          have hmem : instr ∈ seg := List.mem_of_getElem? hget
          have hnm : instrTouchesMem instr = false := by
            simp only [blkNoMem, Bool.not_eq_true'] at h
            exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h instr hmem)
          have hst : stepTouched instr x t = t := by
            cases instr with
            | load _ _ | store _ _ => exact nomatch hnm
            | _ => rfl
          dsimp only
          rw [hst, runSeg_touched_of_no_mem basePC seg h n _ _ _]

theorem ramStepWithin_trace_one {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} {instr : RAMInstr r} {c : RAMCfg r}
    (hp : p[c.pc]? = some instr) (hsafe : traceStepSafe w instr c.data)
    (ht : c.time + 1 ≤ maxTime) :
    ramStepWithin (spec := spec) w M maxTime p c =
      pure (.next { c with
        pc := traceStepPC c.pc instr c.data
        data := stepData instr c.data
        time := c.time + 1
        touched := stepTouched instr c.data c.touched }) := by
  unfold ramStepWithin ramStep
  cases instr with
  | const d v =>
      simp only [traceStepSafe] at hsafe
      simp [hp, ramInstrPreCost, ht, hsafe, traceStepPC, stepData, stepTouched]
  | copy d s =>
      simp [hp, ramInstrPreCost, ht, traceStepPC, stepData, stepTouched]
  | bin f d i j =>
      simp only [traceStepSafe] at hsafe
      simp [hp, ramInstrPreCost, ht, hsafe, traceStepPC, stepData, stepTouched]
  | load d a =>
      simp [hp, ramInstrPreCost, ht, traceStepPC, stepData, stepTouched]
  | store a s =>
      simp [hp, ramInstrPreCost, ht, traceStepPC, stepData, stepTouched]
  | jump tgt =>
      simp [hp, ramInstrPreCost, ht, traceStepPC, stepData, stepTouched]
  | branch cnd tgt =>
      cases cnd with
      | eq i j =>
          by_cases heq : c.data.regs i = c.data.regs j <;>
            simp [hp, ramInstrPreCost, ht, heq, traceStepPC, stepData, stepTouched]
      | lt i j =>
          by_cases hlt : c.data.regs i < c.data.regs j <;>
            simp [hp, ramInstrPreCost, ht, hlt, traceStepPC, stepData, stepTouched]
  | _ => exact False.elim hsafe

/-- One-shot reflective control-flow execution theorem for `ramExec`: executes `n` steps (including
taken/not-taken branches and jumps) inside any `ProgAt p basePC seg`. -/
theorem ramExec_runSeg {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime basePC : ℕ} {p seg : RAMProgram r} (hProg : ProgAt p basePC seg) :
    ∀ (n : ℕ) (c : RAMCfg r),
      runSegSafe w basePC seg n c.pc c.data →
      c.time + n ≤ maxTime →
      let res := runSeg basePC seg n c.pc c.data c.touched
      ramExec (spec := spec) w p maxTime c =
        ramExec (spec := spec) w p maxTime
          { c with
            pc := res.1
            data := res.2.1
            time := c.time + n
            touched := res.2.2 }
  | 0, c, _, _ => by simp [runSeg]
  | n + 1, c, hSafe, hTime => by
      obtain ⟨hge, hMatch⟩ := hSafe
      cases hget : seg[c.pc - basePC]? with
      | none => simp [hget] at hMatch
      | some instr =>
          simp only [hget] at hMatch
          obtain ⟨hs1, hsRest⟩ := hMatch
          have hiLt : c.pc - basePC < seg.length := by
            by_contra hnot
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hget
            cases hget
          have hAt := hProg (c.pc - basePC) hiLt
          rw [Nat.add_sub_of_le hge] at hAt
          have hElem : seg[c.pc - basePC] = instr := by
            have := List.getElem?_eq_getElem hiLt
            rw [hget] at this
            exact Option.some.inj this.symm
          have hp : p[c.pc]? = some instr := by rwa [hElem] at hAt
          have hlt : c.time < maxTime := by omega
          rw [ramExec_step w p maxTime c hlt]
          rw [ramStepWithin_trace_one hp hs1 (by omega)]
          simp only [pure_bind]
          let c1 : RAMCfg r :=
            { c with
              pc := traceStepPC c.pc instr c.data
              data := stepData instr c.data
              time := c.time + 1
              touched := stepTouched instr c.data c.touched }
          have hih := ramExec_runSeg (spec := spec) (w := w) (maxTime := maxTime) hProg n c1
            hsRest (by dsimp [c1]; omega)
          simpa [runSeg, hget, c1, Nat.add_assoc, Nat.add_comm 1 n] using hih

/-- `ramExec_runSeg` with explicit starting PC `startPC` (`c.pc = startPC`). -/
theorem ramExec_runSeg_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime basePC startPC : ℕ} {p seg : RAMProgram r} (hProg : ProgAt p basePC seg)
    (n : ℕ) (c : RAMCfg r) (hpc : c.pc = startPC)
    (hSafe : runSegSafe w basePC seg n startPC c.data)
    (hTime : c.time + n ≤ maxTime) :
    let res := runSeg basePC seg n startPC c.data c.touched
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        { c with
          pc := res.1
          data := res.2.1
          time := c.time + n
          touched := res.2.2 } := by
  subst hpc
  exact ramExec_runSeg hProg n c hSafe hTime

/-- Generic `n`-step transitive relation induction driven by `runSegSafeDet` (used to lift
`runSeg` into `DetSteps` or any custom deterministic step relation without extra imports). -/
theorem runSeg_chain {r w basePC : ℕ} {p seg : RAMProgram r}
    (hProg : ProgAt p basePC seg)
    (R : ℕ → RAMCfg r → RAMCfg r → Prop)
    (hZero : ∀ c, R 0 c c)
    (hStep : ∀ (n : ℕ) (c c2 : RAMCfg r) (instr : RAMInstr r),
      p[c.pc]? = some instr → traceStepSafeDet w instr c.data →
      R n { c with pc := traceStepPC c.pc instr c.data, data := stepData instr c.data,
                   time := c.time + 1, touched := stepTouched instr c.data c.touched } c2 →
      R (n + 1) c c2) :
    ∀ (n : ℕ) (c : RAMCfg r),
      runSegSafeDet w basePC seg n c.pc c.data →
      let res := runSeg basePC seg n c.pc c.data c.touched
      R n c { c with pc := res.1, data := res.2.1, time := c.time + n, touched := res.2.2 }
  | 0, c, _ => by simpa [runSeg] using hZero c
  | n + 1, c, hSafe => by
      obtain ⟨hge, hMatch⟩ := hSafe
      cases hget : seg[c.pc - basePC]? with
      | none => simp [hget] at hMatch
      | some instr =>
          simp only [hget] at hMatch
          obtain ⟨hs1, hsRest⟩ := hMatch
          have hiLt : c.pc - basePC < seg.length := by
            by_contra hnot
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hget
            cases hget
          have hAt := hProg (c.pc - basePC) hiLt
          rw [Nat.add_sub_of_le hge] at hAt
          have hElem : seg[c.pc - basePC] = instr := by
            have := List.getElem?_eq_getElem hiLt
            rw [hget] at this
            exact Option.some.inj this.symm
          have hp : p[c.pc]? = some instr := by rwa [hElem] at hAt
          let c1 : RAMCfg r :=
            { c with
              pc := traceStepPC c.pc instr c.data
              data := stepData instr c.data
              time := c.time + 1
              touched := stepTouched instr c.data c.touched }
          have hih := runSeg_chain hProg R hZero hStep n c1 hsRest
          have hres := hStep n c _ instr hp hs1 hih
          simpa [runSeg, hget, c1, Nat.add_assoc, Nat.add_comm 1 n] using hres

end SegTrace

/-! ## §5. `seg_simp` Tactic for Zero-Boilerplate Symbolic Segment Evaluation -/

section SegSimpTactic

open Lean Meta Elab Tactic

private meta def segSimpCoreNames : Array Name := #[
  ``stepData, ``stepTouched, ``stepSafe, ``stepSafeDet,
  ``runStraightData, ``runStraightTouched, ``runStraightSafe, ``runStraightSafeDet,
  ``traceStepPC, ``traceStepSafe, ``traceStepSafeDet,
  ``runSeg, ``runSegSafe, ``runSegSafeDet,
  ``MainSecurity.RAMData.set, ``MainSecurity.RAMBinOp.eval, ``Function.update,
  ``Nat.add_assoc, ``Nat.add_sub_cancel_left, ``Nat.add_sub_add_left,
  ``Nat.add_le_add_iff_left, ``Nat.sub_self, ``Nat.le_add_right, ``le_refl,
  ``Nat.zero_add, ``Nat.add_zero, ``Nat.sub_zero,
  ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``Fin.mk.injEq,
  ``eq_self, ``and_true, ``true_and, ``ite_true, ``ite_false, ``dite_true, ``dite_false
]

private meta def runSegSimp (extra : Array Term) : TacticM Unit := do
  let mut sths : SimpTheorems := {}
  for nm in segSimpCoreNames do
    try
      sths ← sths.addConst nm
    catch _ =>
      sths ← sths.addDeclToUnfold nm
  let simprocs ← Simp.getSimprocs
  let sp : Simp.SimprocsArray := #[simprocs]
  let g ← getMainGoal
  let sths' ← g.withContext do
    let mut s := sths
    let mut normSths : SimpTheorems := {}
    let mut hypExprs : Array Expr := #[]
    for t in extra do
      if t.raw.isIdent then
        let id := t.raw.getId
        if let some ldecl := (← getLCtx).findFromUserName? id then
          if let some val := ldecl.value? then
            let fvar := mkFVar ldecl.fvarId
            let eqTy ← mkEq fvar val
            let eqPrf ← mkExpectedTypeHint (← mkEqRefl val) eqTy
            s ← s.add (.other `segSimpLet) #[] eqPrf
            normSths ← normSths.add (.other `segSimpLet) #[] eqPrf
          else
            hypExprs := hypExprs.push (mkFVar ldecl.fvarId)
          continue
        try
          let cName ← resolveGlobalConstNoOverload t
          try
            s ← s.addConst cName
          catch _ =>
            s ← s.addDeclToUnfold cName
            normSths ← normSths.addDeclToUnfold cName
          continue
        catch _ => pure ()
      let e ← Term.elabTerm t none
      hypExprs := hypExprs.push e
    let normCtx ← Simp.mkContext (simpTheorems := #[normSths])
    for h in hypExprs do
      let ty ← inferType h
      let (r, _) ← Meta.simp ty normCtx (simprocs := sp)
      let hNorm ←
        match r.proof? with
        | some prf => mkAppM ``Eq.mp #[prf, h]
        | none => mkExpectedTypeHint h r.expr
      try
        s ← s.add (.other `segSimp) #[] hNorm
      catch _ =>
        try s ← s.add (.other `segSimp) #[] h catch _ => pure ()
    return s
  let ctx ← Simp.mkContext (simpTheorems := #[sths'])
  let (res?, _) ← simpGoal g ctx (simprocs := sp)
  match res? with
  | none => replaceMainGoal []
  | some (_, g') => replaceMainGoal [g']

syntax "seg_simp" : tactic
syntax "seg_simp" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| seg_simp) => runSegSimp #[]
  | `(tactic| seg_simp [$xs,*]) => runSegSimp xs.getElems

private theorem seg_simp_smoke {w : ℕ} (h0 : Fits w 0) (h1 : Fits w 1) :
    let c₀ : RAMCfg 2 := ⟨0, RAMData.zero 2, 0, 0, ∅⟩
    let p : RAMProgram 2 := [.const ⟨0, by decide⟩ 0, .const ⟨1, by decide⟩ 1]
    runSegSafe w 0 p 2 c₀.pc c₀.data ∧
      (runSeg 0 p 2 c₀.pc c₀.data c₀.touched).2.1.regs ⟨1, by decide⟩ = 1 := by
  intro c₀ p
  constructor
  · seg_simp [c₀, p, h0, h1]
  · seg_simp [c₀, p]

end SegSimpTactic

end Computational.Proofs.WordRAM.Session.AutoSessRestRam
