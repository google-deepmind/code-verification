/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Words  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-! # Registers, path navigation and the word-copy loop (op-call templates, H7). **Not trusted.** -/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  wordsFor writeWords)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.Nav

open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_loop det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out writeWords_in)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (execs_onlyWrites)
open OracleComp OracleSpec

/-! ## 1. Registers -/

abbrev rR : Fin numRegs := ⟨2, by decide⟩
abbrev rX : Fin numRegs := ⟨3, by decide⟩
abbrev rC : Fin numRegs := ⟨4, by decide⟩
abbrev rT : Fin numRegs := ⟨5, by decide⟩
abbrev rI : Fin numRegs := ⟨6, by decide⟩
abbrev rONE : Fin numRegs := ⟨7, by decide⟩
abbrev rZ : Fin numRegs := ⟨8, by decide⟩
abbrev rWR : Fin numRegs := ⟨9, by decide⟩
abbrev rN : Fin numRegs := ⟨10, by decide⟩
abbrev rSB : Fin numRegs := ⟨11, by decide⟩
abbrev rD : Fin numRegs := ⟨12, by decide⟩

theorem fne_of {a b : Fin numRegs} (h : (a == b) = false) : a ≠ b :=
  beq_eq_false_iff_ne.mp h

theorem fits_mono {w a b : Nat} (h : Fits w b) (hab : a ≤ b) : Fits w a :=
  Nat.lt_of_le_of_lt hab h

private theorem set_self {r : Nat} (d : RAMData r) (i : Fin r) : d.set i (d.regs i) = d := by
  cases d; simp only [RAMData.set, Function.update_eq_self]

theorem set_set {r : Nat} (d : RAMData r) (i : Fin r) (a b : Nat) :
    (d.set i a).set i b = d.set i b := by
  cases d; simp only [RAMData.set, Function.update_idem]

@[simp] theorem set_regs {r : Nat} (d : RAMData r) (i : Fin r) (a : Nat) :
    (d.set i a).regs = Function.update d.regs i a := rfl

@[simp] theorem set_mem {r : Nat} (d : RAMData r) (i : Fin r) (a : Nat) :
    (d.set i a).mem = d.mem := rfl

/-! ## 2. Paths -/

/-- Follow a path from `x`: `false` reads `mem x`, `true` reads `mem (x + 1)`. -/
@[expose] def navFrom (mem : Nat → Nat) : Nat → List Bool → Nat
  | x, [] => x
  | x, b :: π => navFrom mem (mem (x + if b then 1 else 0)) π

/-- Every cell read along the path lies below `hp`. -/
@[expose] def NavIn (mem : Nat → Nat) (hp : Nat) : Nat → List Bool → Prop
  | _, [] => True
  | x, b :: π => x + (if b then 1 else 0) < hp ∧ NavIn mem hp (mem (x + if b then 1 else 0)) π

theorem navFrom_append (mem : Nat → Nat) : ∀ (x : Nat) (π : List Bool) (b : Bool),
    navFrom mem x (π ++ [b]) = mem (navFrom mem x π + if b then 1 else 0)
  | _, [], _ => rfl
  | _, _ :: π, b => navFrom_append mem _ π b

theorem navIn_append (mem : Nat → Nat) (hp : Nat) : ∀ (x : Nat) (π : List Bool) (b : Bool),
    NavIn mem hp x π → navFrom mem x π + (if b then 1 else 0) < hp → NavIn mem hp x (π ++ [b])
  | _, [], _, _, h => ⟨h, trivial⟩
  | _, _ :: π, b, h, h' => ⟨h.1, navIn_append mem hp _ π b h.2 h'⟩

/-- Navigation only reads cells below `hp`. -/
theorem nav_stable {mem mem' : Nat → Nat} {hp : Nat} (hm : ∀ a, a < hp → mem' a = mem a) :
    ∀ (x : Nat) (π : List Bool), NavIn mem hp x π →
      navFrom mem' x π = navFrom mem x π ∧ NavIn mem' hp x π
  | _, [], _ => ⟨rfl, trivial⟩
  | x, b :: π, h => by
      have e := hm _ h.1; have ih := nav_stable hm (mem (x + if b then 1 else 0)) π h.2
      simp only [navFrom, NavIn, e]; exact ⟨ih.1, h.1, ih.2⟩

/-! ## 3. Navigation code -/

@[expose] def navStep : Bool → List (RAMInstr numRegs)
  | false => [.load rX rX]
  | true => [.bin .add rX rX rONE, .load rX rX]

@[expose] def navSteps (π : List Bool) : List (RAMInstr numRegs) := π.flatMap navStep

/-- `rX := rR`, then follow `π`. -/
@[expose] def navCode (π : List Bool) : List (RAMInstr numRegs) := .copy rX rR :: navSteps π

theorem navSteps_length_le : ∀ π : List Bool, (navSteps π).length ≤ 2 * π.length
  | [] => Nat.zero_le _
  | b :: π => by
      have ih := navSteps_length_le π
      have he : (navSteps (b :: π)).length = (navStep b).length + (navSteps π).length := List.length_append
      cases b <;> simp only [navStep, List.length_cons, List.length_nil] at he ⊢ <;> omega

theorem navCode_length_le (π : List Bool) : (navCode π).length ≤ 2 * π.length + 1 := by
  have := navSteps_length_le π; simp only [navCode, List.length_cons]; omega

private theorem navStep_data (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (navStep b) c).data = c.data.set rX (c.data.mem (c.data.regs rX + if b then 1 else 0)) := by
  cases b <;> simp only [navStep, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_self, h1, set_set, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]

private theorem navSteps_data : ∀ (π : List Bool) (c : RAMCfg numRegs), c.data.regs rONE = 1 →
    (execs (navSteps π) c).data = c.data.set rX (navFrom c.data.mem (c.data.regs rX) π)
  | [], c, _ => (set_self c.data rX).symm
  | b :: π, c, h1 => by
      have hd := navStep_data b c h1
      rw [show navSteps (b :: π) = navStep b ++ navSteps π from rfl, execs_append,
        navSteps_data π _ (by rw [hd, set_regs, Function.update_of_ne (fne_of rfl), h1]),
        hd, set_mem, set_regs, Function.update_self, set_set]; rfl

private theorem navSteps_safe (w hp : Nat) (hfit : Fits w hp) :
    ∀ (π : List Bool) (c : RAMCfg numRegs), c.data.regs rONE = 1 →
      NavIn c.data.mem hp (c.data.regs rX) π → SafeAll w (navSteps π) c
  | [], _, _, _ => trivial
  | b :: π, c, h1, hn => by
      have hd := navStep_data b c h1
      rw [show navSteps (b :: π) = navStep b ++ navSteps π from rfl, safeAll_append]
      refine ⟨?_, navSteps_safe w hp hfit π _
        (by rw [hd, set_regs, Function.update_of_ne (fne_of rfl), h1])
        (by rw [hd, set_mem, set_regs, Function.update_self]; exact hn.2)⟩
      cases b with
      | false => exact ⟨trivial, trivial⟩
      | true => exact ⟨by simp only [Safe, RAMBinOp.eval, h1]; exact fits_mono hfit (by simpa only [ite_true] using hn.1.le),
          trivial, trivial⟩

theorem navCode_data (π : List Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (navCode π) c).data = c.data.set rX (navFrom c.data.mem (c.data.regs rR) π) := by
  rw [navCode, execs_cons, navSteps_data π _ (by rw [exec, set_regs, Function.update_of_ne (fne_of rfl), h1])]
  simp only [exec, set_regs, set_mem, Function.update_self, set_set]

theorem navCode_safe (w hp : Nat) (hfit : Fits w hp) (π : List Bool) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hn : NavIn c.data.mem hp (c.data.regs rR) π) :
    SafeAll w (navCode π) c :=
  ⟨trivial, navSteps_safe w hp hfit π _
    (by rw [exec, set_regs, Function.update_of_ne (fne_of rfl), h1])
    (by simpa only [exec, set_regs, set_mem, Function.update_self] using hn)⟩

/-! ## 4. Word-copy loop -/

theorem writeWords_snoc (m : Nat → Nat) (a : Nat) (L : List Nat) (v : Nat) :
    Function.update (writeWords m a L) (a + L.length) v = writeWords m a (L ++ [v]) := by
  funext i
  by_cases h1 : i = a + L.length
  · subst h1
    simp only [Function.update_self, writeWords, List.length_append, List.length_singleton,
      show a ≤ a + L.length ∧ a + L.length < a + (L.length + 1) by omega, and_self, ite_true,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · rw [Function.update_of_ne h1]; unfold writeWords
    by_cases h2 : a ≤ i ∧ i < a + L.length
    · simp only [h2, and_self, ite_true, List.length_append, List.length_singleton,
        show i < a + (L.length + 1) by omega, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show i - a < L.length by omega)]
    · simp only [h2, ite_false, List.length_append, List.length_singleton,
        show ¬ (a ≤ i ∧ i < a + (L.length + 1)) by omega]

theorem writeWords_nil (m : Nat → Nat) (a : Nat) : writeWords m a [] = m := by
  funext i; unfold writeWords; simp only [List.length_nil, Nat.add_zero, show ¬ (a ≤ i ∧ i < a) by omega, ite_false]

/-- Loop body: `mem[rC] := mem[rX]`, `rX++`, `rC++`, `rI--`. -/
@[expose] def copyBody : List (RAMInstr numRegs) :=
  [.load rT rX, .store rC rT, .bin .add rX rX rONE, .bin .add rC rC rONE, .bin .sub rI rI rONE]

/-- Counted loop `while rI ≠ 0 do copyBody` (layout of `Control.loop_spec`). -/
@[expose] def copyLoop (o : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq rI rZ) (o + copyBody.length + 2) :: copyBody ++ [.jump o]

@[simp] theorem copyLoop_length (o : Nat) : (copyLoop o).length = 7 := rfl

/-- Invariant of the copy loop with `k` iterations left. -/
@[expose] def CopyInv (x C0 K : Nat) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (k : Nat)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ K ∧ c.data.regs rI = k ∧ c.data.regs rX = x + (K - k) ∧ c.data.regs rC = C0 + (K - k) ∧
  (∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → c.data.regs i = r0 i) ∧
  c.data.mem = writeWords m0 C0 ((List.range (K - k)).map fun j => m0 (x + j))

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-- **The copy loop** moves `K` words from `x` to `C0` (`x + K ≤ C0`, `Fits w (C0 + K)`). -/
theorem copy_det (o : Nat) (hb : BlockAt p o (copyLoop o)) (x C0 K : Nat) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (h1 : r0 rONE = 1) (hz : r0 rZ = 0) (hd : x + K ≤ C0)
    (hfit : Fits w (C0 + K)) :
    ∃ g, DetB (spec := spec) w M p o 7 (CopyInv x C0 K m0 r0 K) g
      (fun _ c' => CopyInv x C0 K m0 r0 0 c') (K * 7 + 1) := by
  have hb' : BlockAt p o ([RAMInstr.branch (.eq rI rZ) (o + copyBody.length + 2)] ++ (copyBody ++ [.jump o])) := hb
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ) (CopyInv x C0 K m0 r0)
    (gB := execs copyBody) hb'.left.singleton hb'.right.right.singleton (fun _ _ _ h => h)
    (fun _ _ h => by simp only [condHolds, h.2.1, h.2.2.2.2.1 rZ (fne_of rfl) (fne_of rfl) (fne_of rfl) (fne_of rfl), hz, decide_true])
    (fun _ _ _ h => by simp only [condHolds, h.2.1, h.2.2.2.2.1 rZ (fne_of rfl) (fne_of rfl) (fne_of rfl) (fne_of rfl), hz, Nat.succ_ne_zero, decide_false])
    (fun k => (det_straight (spec := spec) (w := w) (M := M) (p := p) copyBody (o + 1) hb'.right.left).mono'
      (fun c ⟨hk, hI, hX, hC, hr, _⟩ => by
        have hone := (hr rONE (fne_of rfl) (fne_of rfl) (fne_of rfl) (fne_of rfl)).trans h1
        simp only [copyBody, SafeAll, Safe, exec, RAMBinOp.eval, set_regs, Function.update_apply,
          Fin.mk.injEq, Nat.reduceEqDiff, ite_false, ite_true, hone, hX, hC, hI, true_and, and_true]
        exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
      (fun c _ ⟨hk, hI, hX, hC, hr, hm⟩ _ => by
        have hone := (hr rONE (fne_of rfl) (fne_of rfl) (fne_of rfl) (fne_of rfl)).trans h1
        have hxr : c.data.mem (x + (K - (k + 1))) = m0 (x + (K - (k + 1))) := by
          rw [hm, writeWords_out]; left; omega
        refine ⟨by omega,
          by simp only [copyBody, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, Fin.mk.injEq, Nat.reduceEqDiff, ite_false, ite_true, hI, hone]; omega,
          by simp only [copyBody, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, Fin.mk.injEq, Nat.reduceEqDiff, ite_false, ite_true, hX, hone]; omega,
          by simp only [copyBody, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, Fin.mk.injEq, Nat.reduceEqDiff, ite_false, ite_true, hC, hone]; omega,
          fun i a b t ii => (execs_onlyWrites [rX, rC, rT, rI] copyBody c rfl i
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)).trans (hr i a b t ii), ?_⟩
        simp only [copyBody, execs_cons, execs_nil, exec, set_regs, set_mem,
          Function.update_apply, Fin.mk.injEq, Nat.reduceEqDiff, ite_false, ite_true, hX, hC]
        rw [hxr, hm, show K - k = K - (k + 1) + 1 by omega, List.range_succ,
          List.map_append, List.map_singleton, ← writeWords_snoc, List.length_map, List.length_range]) le_rfl) K⟩

end Computational.Proofs.WordRAM.Compile.MacroWord.Nav
