/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, ramExec, RAMCfg, RAMData appear in public signatures

/-!
# Straight-Line Word-RAM Block Executor & `ProgAt` Combinators (`AutoLinkNativeRamExec`)

Untrusted proof-compression engine (`std3` axioms only, `0` `ReductionDsl` imports).
Replaces manual instruction-by-instruction `RAMCfg.mk` / `exec_*` / `Function.update_of_ne`
boilerplate across `Link/**` with a single inductive straight-line block evaluator
(`straightOk`, `straightData`, `straightTouched`, `ramExec_straight`, `ramExec_straight_jump`),
automatic register/memory/touched frame lemmas, and `ProgAt` segment-splitting combinators.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram RAMData RAMCfg
  ramStep ramInstrPreCost)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ramExec ramExec_det_next ProgAt)

/-! ## §1. `ProgAt` Segment-Splitting & Indexing Combinators -/

section ProgAtHelpers

variable {r : ℕ} {p : RAMProgram r}

theorem ProgAt.congr_off {off₁ off₂ : ℕ} {seg : RAMProgram r}
    (h : ProgAt p off₁ seg) (heq : off₁ = off₂) : ProgAt p off₂ seg :=
  heq ▸ h

theorem ProgAt.split_append_eq {off off₂ : ℕ} {s₁ s₂ : RAMProgram r}
    (h : ProgAt p off (s₁ ++ s₂)) (hoff : off + s₁.length = off₂) :
    ProgAt p off s₁ ∧ ProgAt p off₂ s₂ := by
  obtain ⟨h1, h2⟩ := ProgAt.split_append h
  exact ⟨h1, hoff ▸ h2⟩

theorem ProgAt.cons_split {off : ℕ} {i : RAMInstr r} {rest : RAMProgram r}
    (h : ProgAt p off (i :: rest)) :
    p[off]? = some i ∧ ProgAt p (off + 1) rest := by
  refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), fun j hj => ?_⟩
  have h' := h (j + 1) (Nat.succ_lt_succ hj)
  have hidx : off + (j + 1) = off + 1 + j := by omega
  rw [hidx] at h'
  simpa using h'

theorem ProgAt.at_idx {off i k : ℕ} {seg : RAMProgram r}
    (h : ProgAt p off seg) (hi : i < seg.length) (hk : off + i = k) :
    p[k]? = some seg[i] :=
  hk ▸ h i hi

end ProgAtHelpers

/-! ## §2. Straight-Line Block Semantics & Soundness (`ramExec_straight`) -/

/-- Truth of a `RAMCond` under a register file. -/
@[expose] def ramCondProp {r : ℕ} (regs : Fin r → ℕ) : RAMCond r → Prop
  | .eq i j => regs i = regs j
  | .lt i j => regs i < regs j

/-- Side conditions for deterministic fall-through execution of a straight-line block `is`
(supporting `const`, `copy`, `bin`, `load`, `store`, and not-taken `branch`). -/
@[expose] def straightOk {r : ℕ} (w : ℕ) : List (RAMInstr r) → RAMData r → Prop
  | [], _ => True
  | .const d v :: rest, data => Fits w v ∧ straightOk w rest (data.set d v)
  | .copy d s :: rest, data => straightOk w rest (data.set d (data.regs s))
  | .bin f d i j :: rest, data =>
      let v := f.eval (data.regs i) (data.regs j)
      Fits w v ∧ straightOk w rest (data.set d v)
  | .load d a :: rest, data => straightOk w rest (data.set d (data.mem (data.regs a)))
  | .store a s :: rest, data =>
      straightOk w rest ⟨data.regs, Function.update data.mem (data.regs a) (data.regs s)⟩
  | .branch cnd _ :: rest, data => ¬ ramCondProp data.regs cnd ∧ straightOk w rest data
  | _ :: _, _ => False

/-- Final `RAMData` after fall-through execution of a straight-line block `is`. -/
@[expose] def straightData {r : ℕ} : List (RAMInstr r) → RAMData r → RAMData r
  | [], data => data
  | .const d v :: rest, data => straightData rest (data.set d v)
  | .copy d s :: rest, data => straightData rest (data.set d (data.regs s))
  | .bin f d i j :: rest, data =>
      straightData rest (data.set d (f.eval (data.regs i) (data.regs j)))
  | .load d a :: rest, data => straightData rest (data.set d (data.mem (data.regs a)))
  | .store a s :: rest, data =>
      straightData rest ⟨data.regs, Function.update data.mem (data.regs a) (data.regs s)⟩
  | .branch _ _ :: rest, data => straightData rest data
  | _ :: _, data => data

/-- Final `touched` set after fall-through execution of a straight-line block `is`. -/
@[expose] def straightTouched {r : ℕ} : List (RAMInstr r) → RAMData r → Finset ℕ → Finset ℕ
  | [], _, t => t
  | .const d v :: rest, data, t => straightTouched rest (data.set d v) t
  | .copy d s :: rest, data, t => straightTouched rest (data.set d (data.regs s)) t
  | .bin f d i j :: rest, data, t =>
      straightTouched rest (data.set d (f.eval (data.regs i) (data.regs j))) t
  | .load d a :: rest, data, t =>
      straightTouched rest (data.set d (data.mem (data.regs a))) (insert (data.regs a) t)
  | .store a s :: rest, data, t =>
      straightTouched rest ⟨data.regs, Function.update data.mem (data.regs a) (data.regs s)⟩
        (insert (data.regs a) t)
  | .branch _ _ :: rest, data, t => straightTouched rest data t
  | _ :: _, _, t => t

/-- Registers syntactically written by a straight-line block `is`. -/
@[expose] def straightWrittenRegs {r : ℕ} : List (RAMInstr r) → List (Fin r)
  | [] => []
  | .const d _ :: rest | .copy d _ :: rest | .bin _ d _ _ :: rest | .load d _ :: rest =>
      d :: straightWrittenRegs rest
  | .store _ _ :: rest | .branch _ _ :: rest => straightWrittenRegs rest
  | _ :: _ => []

/-- Whether `is` contains any `.store` instruction. -/
@[expose] def straightHasStore {r : ℕ} : List (RAMInstr r) → Bool
  | [] => false
  | .store _ _ :: _ => true
  | _ :: rest => straightHasStore rest

/-- Whether `is` contains any `.load` or `.store` instruction. -/
@[expose] def straightHasMem {r : ℕ} : List (RAMInstr r) → Bool
  | [] => false
  | .load _ _ :: _ | .store _ _ :: _ => true
  | _ :: rest => straightHasMem rest

/-- Exact set of memory addresses touched (loaded or stored) by `is` starting from `data`. -/
@[expose] def straightMemAddrs {r : ℕ} : List (RAMInstr r) → RAMData r → Finset ℕ
  | [], _ => ∅
  | .const d v :: rest, data => straightMemAddrs rest (data.set d v)
  | .copy d s :: rest, data => straightMemAddrs rest (data.set d (data.regs s))
  | .bin f d i j :: rest, data =>
      straightMemAddrs rest (data.set d (f.eval (data.regs i) (data.regs j)))
  | .load d a :: rest, data =>
      insert (data.regs a) (straightMemAddrs rest (data.set d (data.mem (data.regs a))))
  | .store a s :: rest, data =>
      insert (data.regs a)
        (straightMemAddrs rest ⟨data.regs, Function.update data.mem (data.regs a) (data.regs s)⟩)
  | .branch _ _ :: rest, data => straightMemAddrs rest data
  | _ :: _, _ => ∅

/-- Exact set of memory addresses written (stored) by `is` starting from `data`. -/
@[expose] def straightStoreAddrs {r : ℕ} : List (RAMInstr r) → RAMData r → Finset ℕ
  | [], _ => ∅
  | .const d v :: rest, data => straightStoreAddrs rest (data.set d v)
  | .copy d s :: rest, data => straightStoreAddrs rest (data.set d (data.regs s))
  | .bin f d i j :: rest, data =>
      straightStoreAddrs rest (data.set d (f.eval (data.regs i) (data.regs j)))
  | .load d a :: rest, data => straightStoreAddrs rest (data.set d (data.mem (data.regs a)))
  | .store a s :: rest, data =>
      insert (data.regs a)
        (straightStoreAddrs rest ⟨data.regs, Function.update data.mem (data.regs a) (data.regs s)⟩)
  | .branch _ _ :: rest, data => straightStoreAddrs rest data
  | _ :: _, _ => ∅

/-- Every value stored to memory by `is` fits in `w` bits. -/
@[expose] def straightStoresFit {r : ℕ} (w : ℕ) : List (RAMInstr r) → RAMData r → Prop
  | [], _ => True
  | .const d v :: rest, data => straightStoresFit w rest (data.set d v)
  | .copy d s :: rest, data => straightStoresFit w rest (data.set d (data.regs s))
  | .bin f d i j :: rest, data =>
      straightStoresFit w rest (data.set d (f.eval (data.regs i) (data.regs j)))
  | .load d a :: rest, data => straightStoresFit w rest (data.set d (data.mem (data.regs a)))
  | .store a s :: rest, data =>
      data.regs s < 2 ^ w ∧
      straightStoresFit w rest ⟨data.regs, Function.update data.mem (data.regs a) (data.regs s)⟩
  | .branch _ _ :: rest, data => straightStoresFit w rest data
  | _ :: _, _ => True

section FrameLemmas

variable {r : ℕ}

theorem straightData_regs_of_not_mem :
    ∀ (is : List (RAMInstr r)) (data : RAMData r) (rg : Fin r),
      rg ∉ straightWrittenRegs is → (straightData is data).regs rg = data.regs rg
  | [], _, _, _ => rfl
  | .const d v :: rest, data, rg, h => by
      simp only [straightWrittenRegs, List.mem_cons, not_or] at h
      rw [straightData, straightData_regs_of_not_mem rest _ rg h.2]
      simp [RAMData.set, Function.update_of_ne h.1]
  | .copy d s :: rest, data, rg, h => by
      simp only [straightWrittenRegs, List.mem_cons, not_or] at h
      rw [straightData, straightData_regs_of_not_mem rest _ rg h.2]
      simp [RAMData.set, Function.update_of_ne h.1]
  | .bin f d i j :: rest, data, rg, h => by
      simp only [straightWrittenRegs, List.mem_cons, not_or] at h
      rw [straightData, straightData_regs_of_not_mem rest _ rg h.2]
      simp [RAMData.set, Function.update_of_ne h.1]
  | .load d a :: rest, data, rg, h => by
      simp only [straightWrittenRegs, List.mem_cons, not_or] at h
      rw [straightData, straightData_regs_of_not_mem rest _ rg h.2]
      simp [RAMData.set, Function.update_of_ne h.1]
  | .store _ _ :: rest, data, rg, h => by
      simp only [straightWrittenRegs] at h
      exact straightData_regs_of_not_mem rest _ rg h
  | .branch _ _ :: rest, data, rg, h => by
      simp only [straightWrittenRegs] at h
      exact straightData_regs_of_not_mem rest _ rg h
  | .jump _ :: _, _, _, _ | .rand _ _ :: _, _, _, _ | .query _ _ _ _ :: _, _, _, _
  | .macro _ _ _ _ _ :: _, _, _, _ | .halt _ _ :: _, _, _, _ => rfl

theorem straightData_mem_of_no_store :
    ∀ (is : List (RAMInstr r)) (data : RAMData r),
      straightHasStore is = false → (straightData is data).mem = data.mem
  | [], _, _ => rfl
  | .const _ _ :: rest, data, h => straightData_mem_of_no_store rest _ h
  | .copy _ _ :: rest, data, h => straightData_mem_of_no_store rest _ h
  | .bin _ _ _ _ :: rest, data, h => straightData_mem_of_no_store rest _ h
  | .load _ _ :: rest, data, h => straightData_mem_of_no_store rest _ h
  | .store _ _ :: _, _, h => by simp [straightHasStore] at h
  | .branch _ _ :: rest, data, h => straightData_mem_of_no_store rest _ h
  | .jump _ :: _, _, _ | .rand _ _ :: _, _, _ | .query _ _ _ _ :: _, _, _
  | .macro _ _ _ _ _ :: _, _, _ | .halt _ _ :: _, _, _ => rfl

theorem straightData_mem_of_not_mem :
    ∀ (is : List (RAMInstr r)) (data : RAMData r) (a : ℕ),
      a ∉ straightStoreAddrs is data → (straightData is data).mem a = data.mem a
  | [], _, _, _ => rfl
  | .const _ _ :: rest, data, a, h => straightData_mem_of_not_mem rest _ a h
  | .copy _ _ :: rest, data, a, h => straightData_mem_of_not_mem rest _ a h
  | .bin _ _ _ _ :: rest, data, a, h => straightData_mem_of_not_mem rest _ a h
  | .load _ _ :: rest, data, a, h => straightData_mem_of_not_mem rest _ a h
  | .store ra rs :: rest, data, a, h => by
      simp only [straightStoreAddrs, Finset.mem_insert, not_or] at h
      rw [straightData, straightData_mem_of_not_mem rest _ a h.2]
      exact Function.update_of_ne h.1 _ _
  | .branch _ _ :: rest, data, a, h => straightData_mem_of_not_mem rest _ a h
  | .jump _ :: _, _, _, _ | .rand _ _ :: _, _, _, _ | .query _ _ _ _ :: _, _, _, _
  | .macro _ _ _ _ _ :: _, _, _, _ | .halt _ _ :: _, _, _, _ => rfl

theorem straightTouched_of_no_mem :
    ∀ (is : List (RAMInstr r)) (data : RAMData r) (t : Finset ℕ),
      straightHasMem is = false → straightTouched is data t = t
  | [], _, _, _ => rfl
  | .const _ _ :: rest, data, t, h => straightTouched_of_no_mem rest _ t h
  | .copy _ _ :: rest, data, t, h => straightTouched_of_no_mem rest _ t h
  | .bin _ _ _ _ :: rest, data, t, h => straightTouched_of_no_mem rest _ t h
  | .load _ _ :: _, _, _, h => by simp [straightHasMem] at h
  | .store _ _ :: _, _, _, h => by simp [straightHasMem] at h
  | .branch _ _ :: rest, data, t, h => straightTouched_of_no_mem rest _ t h
  | .jump _ :: _, _, _, _ | .rand _ _ :: _, _, _, _ | .query _ _ _ _ :: _, _, _, _
  | .macro _ _ _ _ _ :: _, _, _, _ | .halt _ _ :: _, _, _, _ => rfl

theorem straightTouched_eq_union :
    ∀ (is : List (RAMInstr r)) (data : RAMData r) (t : Finset ℕ),
      straightTouched is data t = t ∪ straightMemAddrs is data
  | [], _, t => by simp [straightTouched, straightMemAddrs]
  | .const _ _ :: rest, data, t => straightTouched_eq_union rest _ t
  | .copy _ _ :: rest, data, t => straightTouched_eq_union rest _ t
  | .bin _ _ _ _ :: rest, data, t => straightTouched_eq_union rest _ t
  | .load d a :: rest, data, t => by
      simp only [straightTouched, straightMemAddrs]
      rw [straightTouched_eq_union rest _ (insert (data.regs a) t)]
      ext x; simp [or_left_comm]
  | .store a s :: rest, data, t => by
      simp only [straightTouched, straightMemAddrs]
      rw [straightTouched_eq_union rest _ (insert (data.regs a) t)]
      ext x; simp [or_left_comm]
  | .branch _ _ :: rest, data, t => straightTouched_eq_union rest _ t
  | .jump _ :: _, _, t | .rand _ _ :: _, _, t | .query _ _ _ _ :: _, _, t
  | .macro _ _ _ _ _ :: _, _, t | .halt _ _ :: _, _, t => by
      simp [straightTouched, straightMemAddrs]

theorem straightData_mem_lt {w : ℕ} :
    ∀ (is : List (RAMInstr r)) (data : RAMData r),
      (∀ a, data.mem a < 2 ^ w) → straightStoresFit w is data →
      ∀ a, (straightData is data).mem a < 2 ^ w
  | [], _, hm, _, a => hm a
  | .const d v :: rest, data, hm, hf, a => straightData_mem_lt rest (data.set d v) hm hf a
  | .copy d s :: rest, data, hm, hf, a => straightData_mem_lt rest (data.set d (data.regs s)) hm hf a
  | .bin f d i j :: rest, data, hm, hf, a =>
      straightData_mem_lt rest (data.set d (f.eval (data.regs i) (data.regs j))) hm hf a
  | .load d a' :: rest, data, hm, hf, a =>
      straightData_mem_lt rest (data.set d (data.mem (data.regs a'))) hm hf a
  | .store ra rs :: rest, data, hm, hf, a => by
      refine straightData_mem_lt rest ⟨data.regs, Function.update data.mem (data.regs ra) (data.regs rs)⟩
        (fun x => ?_) hf.2 a
      by_cases hx : x = data.regs ra
      · subst hx; simpa using hf.1
      · simpa [Function.update_of_ne hx] using hm x
  | .branch _ _ :: rest, data, hm, hf, a => straightData_mem_lt rest data hm hf a
  | .jump _ :: _, _, hm, _, a | .rand _ _ :: _, _, hm, _, a
  | .query _ _ _ _ :: _, _, hm, _, a | .macro _ _ _ _ _ :: _, _, hm, _, a
  | .halt _ _ :: _, _, hm, _, a => hm a

end FrameLemmas

/-! ## §3. Soundness Theorems (`ramExec_straight`, `ramExec_straight_jump`, `ramExec_straight_branch_true`) -/

section ExecSoundness

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}

private theorem ramExec_straight_aux :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r),
      ProgAt p c.pc is →
      straightOk w is c.data →
      c.time + is.length ≤ maxTime →
      ramExec (spec := spec) w p maxTime c =
        ramExec (spec := spec) w p maxTime
          ⟨c.pc + is.length, straightData is c.data, c.time + is.length,
            c.queries, straightTouched is c.data c.touched⟩
  | [], c, _, _, _ => by
      cases c; simp [straightData, straightTouched]
  | i :: rest, c, hProg, hOk, ht => by
      obtain ⟨hHead, hTail⟩ := ProgAt.cons_split hProg
      have ht1 : c.time + 1 ≤ maxTime := by simp at ht; omega
      have htRest : (c.time + 1) + rest.length ≤ maxTime := by simp at ht; omega
      have hPcRest : c.pc + 1 + rest.length = c.pc + (rest.length + 1) := by omega
      have hTmRest : c.time + 1 + rest.length = c.time + (rest.length + 1) := by omega
      cases i with
      | const d v =>
          let c₁ : RAMCfg r := ⟨c.pc + 1, c.data.set d v, c.time + 1, c.queries, c.touched⟩
          have h1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
            ramExec_det_next hHead ht1
              (by unfold ramStep; rw [hHead]; dsimp only; simp only [hOk.1, ↓reduceIte]; rfl) ht1
          rw [h1, ramExec_straight_aux rest c₁ hTail hOk.2 htRest]
          simp [c₁, straightData, straightTouched, hPcRest, hTmRest]
      | copy d s =>
          let c₁ : RAMCfg r := ⟨c.pc + 1, c.data.set d (c.data.regs s), c.time + 1, c.queries, c.touched⟩
          have h1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
            ramExec_det_next hHead ht1 (by unfold ramStep; rw [hHead]) ht1
          rw [h1, ramExec_straight_aux rest c₁ hTail hOk htRest]
          simp [c₁, straightData, straightTouched, hPcRest, hTmRest]
      | bin f d a b =>
          let c₁ : RAMCfg r :=
            ⟨c.pc + 1, c.data.set d (f.eval (c.data.regs a) (c.data.regs b)),
              c.time + 1, c.queries, c.touched⟩
          have h1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
            ramExec_det_next hHead ht1
              (by unfold ramStep; rw [hHead]; dsimp only; simp only [hOk.1, ↓reduceIte]; rfl) ht1
          rw [h1, ramExec_straight_aux rest c₁ hTail hOk.2 htRest]
          simp [c₁, straightData, straightTouched, hPcRest, hTmRest]
      | load d a =>
          let c₁ : RAMCfg r :=
            ⟨c.pc + 1, c.data.set d (c.data.mem (c.data.regs a)),
              c.time + 1, c.queries, insert (c.data.regs a) c.touched⟩
          have h1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
            ramExec_det_next hHead ht1 (by unfold ramStep; rw [hHead]) ht1
          rw [h1, ramExec_straight_aux rest c₁ hTail hOk htRest]
          simp [c₁, straightData, straightTouched, hPcRest, hTmRest]
      | store a s =>
          let c₁ : RAMCfg r :=
            ⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
              c.time + 1, c.queries, insert (c.data.regs a) c.touched⟩
          have h1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
            ramExec_det_next hHead ht1 (by unfold ramStep; rw [hHead]) ht1
          rw [h1, ramExec_straight_aux rest c₁ hTail hOk htRest]
          simp [c₁, straightData, straightTouched, hPcRest, hTmRest]
      | branch cnd t =>
          let c₁ : RAMCfg r := ⟨c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩
          have h1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
            refine ramExec_det_next hHead ht1 ?_ ht1
            unfold ramStep; rw [hHead]; dsimp only
            cases cnd with
            | eq x y =>
                have hne : c.data.regs x ≠ c.data.regs y := hOk.1
                simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]; rfl
            | lt x y =>
                have hnlt : ¬ c.data.regs x < c.data.regs y := hOk.1
                simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte]; rfl
          rw [h1, ramExec_straight_aux rest c₁ hTail hOk.2 htRest]
          simp [c₁, straightData, straightTouched, hPcRest, hTmRest]
      | jump _ => simp [straightOk] at hOk
      | rand _ _ => simp [straightOk] at hOk
      | query _ _ _ _ => simp [straightOk] at hOk
      | «macro» _ _ _ _ _ => simp [straightOk] at hOk
      | halt _ _ => simp [straightOk] at hOk

/-- Execute a straight-line block `is` placed at `base`, landing at `base + is.length`. -/
theorem ramExec_straight {is : List (RAMInstr r)} {c : RAMCfg r} {base : ℕ}
    (hProg : ProgAt p base is) (hpc : c.pc = base)
    (hOk : straightOk w is c.data) (ht : c.time + is.length ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        ⟨base + is.length, straightData is c.data, c.time + is.length,
          c.queries, straightTouched is c.data c.touched⟩ := by
  subst hpc
  exact ramExec_straight_aux is c hProg hOk ht

/-- Execute a straight-line block `is` followed by `.jump target`, landing at `target`. -/
theorem ramExec_straight_jump {is : List (RAMInstr r)} {target : ℕ} {c : RAMCfg r} {base : ℕ}
    (hProg : ProgAt p base (is ++ [.jump target])) (hpc : c.pc = base)
    (hOk : straightOk w is c.data) (ht : c.time + (is.length + 1) ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        ⟨target, straightData is c.data, c.time + (is.length + 1),
          c.queries, straightTouched is c.data c.touched⟩ := by
  obtain ⟨hIs, hJ⟩ := ProgAt.split_append hProg
  have h1 := ramExec_straight (spec := spec) (maxTime := maxTime) hIs hpc hOk (by omega)
  let c₁ : RAMCfg r :=
    ⟨base + is.length, straightData is c.data, c.time + is.length,
      c.queries, straightTouched is c.data c.touched⟩
  let c₂ : RAMCfg r :=
    ⟨target, straightData is c.data, c.time + (is.length + 1),
      c.queries, straightTouched is c.data c.touched⟩
  have hJp : p[c₁.pc]? = some (.jump target) := by simpa [c₁] using hJ 0 (by simp)
  have h2 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
    ramExec_det_next (c := c₁) (c' := c₂) hJp
      (by simp only [c₁, ramInstrPreCost]; omega)
      (by unfold ramStep; rw [hJp]; rfl)
      (by simp only [c₂]; omega)
  exact h1.trans h2

/-- Execute a straight-line block `is` followed by a taken `.branch cnd target`, landing at `target`. -/
theorem ramExec_straight_branch_true {is : List (RAMInstr r)} {cnd : RAMCond r} {target : ℕ}
    {c : RAMCfg r} {base : ℕ}
    (hProg : ProgAt p base (is ++ [.branch cnd target])) (hpc : c.pc = base)
    (hOk : straightOk w is c.data)
    (hCond : ramCondProp (straightData is c.data).regs cnd)
    (ht : c.time + (is.length + 1) ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        ⟨target, straightData is c.data, c.time + (is.length + 1),
          c.queries, straightTouched is c.data c.touched⟩ := by
  obtain ⟨hIs, hB⟩ := ProgAt.split_append hProg
  have h1 := ramExec_straight (spec := spec) (maxTime := maxTime) hIs hpc hOk (by omega)
  let c₁ : RAMCfg r :=
    ⟨base + is.length, straightData is c.data, c.time + is.length,
      c.queries, straightTouched is c.data c.touched⟩
  let c₂ : RAMCfg r :=
    ⟨target, straightData is c.data, c.time + (is.length + 1),
      c.queries, straightTouched is c.data c.touched⟩
  have hBp : p[c₁.pc]? = some (.branch cnd target) := by simpa [c₁] using hB 0 (by simp)
  have h2 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ := by
    refine ramExec_det_next (c := c₁) (c' := c₂) hBp
      (by simp only [c₁, ramInstrPreCost]; omega)
      ?_ (by simp only [c₂]; omega)
    unfold ramStep; rw [hBp]; dsimp only
    cases cnd with
    | eq x y =>
        have heq : (straightData is c.data).regs x = (straightData is c.data).regs y := hCond
        simp only [c₁, decide_eq_true heq, ↓reduceIte]; rfl
    | lt x y =>
        have hlt : (straightData is c.data).regs x < (straightData is c.data).regs y := hCond
        simp only [c₁, decide_eq_true hlt, ↓reduceIte]; rfl
  exact h1.trans h2

/-- Existential chaining for `ramExec` transitions. -/
theorem ramExec_exists_trans {c₁ c₂ : RAMCfg r} {P : RAMCfg r → Prop}
    (h1 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂)
    (h2 : ∃ c', ramExec (spec := spec) w p maxTime c₂ = ramExec (spec := spec) w p maxTime c' ∧ P c') :
    ∃ c', ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c' ∧ P c' :=
  let ⟨c', h2eq, hp⟩ := h2; ⟨c', h1.trans h2eq, hp⟩

/-- Existential composition of two `ramExec` block executions. -/
theorem ramExec_exists_bind {c₀ : RAMCfg r} {P Q : RAMCfg r → Prop}
    (h1 : ∃ c₁, ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c₁ ∧ P c₁)
    (h2 : ∀ c₁, P c₁ →
      ∃ c₂, ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ ∧ Q c₂) :
    ∃ c₂, ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c₂ ∧ Q c₂ :=
  let ⟨c₁, h1eq, hp⟩ := h1
  let ⟨c₂, h2eq, hq⟩ := h2 c₁ hp
  ⟨c₂, h1eq.trans h2eq, hq⟩

/-- Extract all fields of a successful `ramLoad w snap bs = some c₀` in one call. -/
theorem ramLoad_eq_fields {r w : ℕ} {snap : MainSecurity.RAMSnapshot r} {bs : List Bool}
    {c₀ : RAMCfg r} (hLoad : MainSecurity.ramLoad w snap bs = some c₀) :
    c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      (∀ rg, c₀.data.regs rg = snap.data.regs rg) ∧
      c₀.data.mem = MainSecurity.writeWords snap.data.mem 0
        (bs.length :: MainSecurity.packBits w bs) ∧
      c₀.touched = snap.touched ∪ Finset.range ((MainSecurity.packBits w bs).length + 1) := by
  unfold MainSecurity.ramLoad at hLoad
  dsimp only at hLoad
  split_ifs at hLoad
  cases hLoad
  exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

end ExecSoundness

end Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
