/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Words  -- proof-setup: allow-public-import

/-!
# Registers, path navigation and the word-copy loop (op-call templates, H7)

**Not trusted.**

* Registers of the (de)serializers: `rR` (root), `rX` (cursor into the value), `rC` (output
  cursor), `rT`, `rI` (scratch / counter), `rONE`, `rZ`, `rWR` (constants `1`, `0`, `w`), `rN`
  (node cursor), `rSB` (stack base).
* `navCode π`: `rX := rR`, then follow the path `π` (`false`: `rX := mem rX`, `true`:
  `rX := mem (rX + 1)`); `navCode_data` / `navCode_safe`, with `navFrom` / `NavIn`.
* `copyLoop`: copy `rI` words from `mem[rX ..]` to `mem[rC ..]`; `copy_det`.
-/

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
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_loop
  det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out writeWords_in)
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

theorem regHp_eq : regHp = (⟨0, by decide⟩ : Fin numRegs) := rfl
theorem regFp_eq : regFp = (⟨1, by decide⟩ : Fin numRegs) := rfl

theorem fits_mono {w a b : Nat} (h : Fits w b) (hab : a ≤ b) : Fits w a := by
  unfold Fits at *; omega

theorem set_self {r : Nat} (d : RAMData r) (i : Fin r) : d.set i (d.regs i) = d := by
  cases d; simp [RAMData.set]

theorem set_set {r : Nat} (d : RAMData r) (i : Fin r) (a b : Nat) :
    (d.set i a).set i b = d.set i b := by
  cases d; simp [RAMData.set]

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
      have e := hm _ h.1
      have ih := nav_stable hm (mem (x + if b then 1 else 0)) π h.2
      simp only [navFrom, NavIn, e]
      exact ⟨ih.1, h.1, ih.2⟩

/-! ## 3. Navigation code -/

@[expose] def navStep : Bool → List (RAMInstr numRegs)
  | false => [.load rX rX]
  | true => [.bin .add rX rX rONE, .load rX rX]

@[expose] def navSteps (π : List Bool) : List (RAMInstr numRegs) := π.flatMap navStep

/-- `rX := rR`, then follow `π`. -/
@[expose] def navCode (π : List Bool) : List (RAMInstr numRegs) := .copy rX rR :: navSteps π

theorem navSteps_length_le : ∀ π : List Bool, (navSteps π).length ≤ 2 * π.length
  | [] => by simp [navSteps]
  | b :: π => by
      have := navSteps_length_le π
      cases b <;> simp_all [navSteps, navStep] <;> omega

theorem navCode_length_le (π : List Bool) : (navCode π).length ≤ 2 * π.length + 1 := by
  have := navSteps_length_le π
  simp [navCode]; omega

theorem navSteps_data (π : List Bool) : ∀ (c : RAMCfg numRegs), c.data.regs rONE = 1 →
    (execs (navSteps π) c).data = c.data.set rX (navFrom c.data.mem (c.data.regs rX) π) := by
  induction π with
  | nil => intro c _; simp [navSteps, navFrom, set_self]
  | cons b π ih =>
      intro c h1
      have hs : navSteps (b :: π) = navStep b ++ navSteps π := rfl
      rw [hs, execs_append]
      cases b with
      | false =>
          rw [ih _ (by simp [navStep, exec, h1])]
          simp [exec, navStep, navFrom, set_set]
      | true =>
          rw [ih _ (by simp [navStep, exec, h1])]
          simp [exec, navStep, navFrom, set_set, h1, RAMBinOp.eval]

theorem navSteps_safe (w hp : Nat) (hfit : Fits w hp) (π : List Bool) :
    ∀ (c : RAMCfg numRegs), c.data.regs rONE = 1 → NavIn c.data.mem hp (c.data.regs rX) π →
      SafeAll w (navSteps π) c := by
  induction π with
  | nil => intro c _ _; simp [navSteps, SafeAll]
  | cons b π ih =>
      intro c h1 hn
      have hs : navSteps (b :: π) = navStep b ++ navSteps π := rfl
      rw [hs, safeAll_append]
      cases b with
      | false =>
          refine ⟨by simp [navStep, SafeAll, Safe], ih _ (by simp [exec, navStep, h1]) ?_⟩
          simpa [exec, navStep, NavIn] using hn.2
      | true =>
          refine ⟨?_, ih _ (by simp [exec, navStep, h1]) ?_⟩
          · simp only [navStep, SafeAll, Safe, RAMBinOp.eval, h1, and_true]
            exact fits_mono hfit (by simpa [NavIn] using hn.1.le)
          · simpa [exec, navStep, NavIn, h1, RAMBinOp.eval] using hn.2

theorem navCode_data (π : List Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (navCode π) c).data = c.data.set rX (navFrom c.data.mem (c.data.regs rR) π) := by
  rw [navCode, execs_cons, navSteps_data π _ (by simp [exec, h1])]
  simp [exec, set_set]

theorem navCode_safe (w hp : Nat) (hfit : Fits w hp) (π : List Bool) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hn : NavIn c.data.mem hp (c.data.regs rR) π) :
    SafeAll w (navCode π) c := by
  refine ⟨by simp [Safe], navSteps_safe w hp hfit π _ (by simp [exec, h1]) ?_⟩
  simpa [exec] using hn

/-! ## 4. Word-copy loop -/

theorem writeWords_snoc (m : Nat → Nat) (a : Nat) (L : List Nat) (v : Nat) :
    Function.update (writeWords m a L) (a + L.length) v = writeWords m a (L ++ [v]) := by
  funext i
  by_cases h1 : i = a + L.length
  · subst h1; simp [writeWords]
  · rw [Function.update_of_ne h1]
    unfold writeWords
    by_cases h2 : a ≤ i ∧ i < a + L.length
    · simp only [h2, and_self, ite_true, List.length_append, List.length_singleton,
        show i < a + (L.length + 1) by omega]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · simp only [h2, ite_false, List.length_append, List.length_singleton]
      rw [ite_eq_right_iff.2 (fun h => absurd ⟨h.1, by omega⟩ h2)]

theorem writeWords_nil (m : Nat → Nat) (a : Nat) : writeWords m a [] = m := by
  funext i; simp [writeWords]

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
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- **The copy loop** moves `K` words from `x` to `C0` (`x + K ≤ C0`, `Fits w (C0 + K)`). -/
theorem copy_det (o : Nat) (hb : BlockAt p o (copyLoop o)) (x C0 K : Nat) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (h1 : r0 rONE = 1) (hz : r0 rZ = 0) (hd : x + K ≤ C0)
    (hfit : Fits w (C0 + K)) :
    ∃ g, DetB (spec := spec) w M p o 7 (CopyInv x C0 K m0 r0 K) g
      (fun _ c' => CopyInv x C0 K m0 r0 0 c') (K * 7 + 1) := by
  have hbr : p[o]? = some (.branch (.eq rI rZ) (o + copyBody.length + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := copyBody ++ [.jump o])).singleton
  have hj : p[o + 1 + copyBody.length]? = some (.jump o) := by
    have := hb.get (i := 1 + copyBody.length) (by simp [copyLoop, copyBody])
    rw [← Nat.add_assoc] at this; simpa [copyLoop, copyBody] using this
  have hbody : BlockAt p (o + 1) copyBody := by
    have h' : BlockAt p o ([RAMInstr.branch (.eq rI rZ) (o + copyBody.length + 2)] ++
        (copyBody ++ [.jump o])) := by simpa [copyLoop] using hb
    exact h'.right.left
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ)
    (CopyInv x C0 K m0 r0) (gB := execs copyBody) hbr hj ?_ ?_ ?_ ?_ K⟩
  · intro k c pc' h; simpa [CopyInv, goto] using h
  · intro c _ h; simp [condHolds, h.2.1, h.2.2.2.2.1 rZ (by decide) (by decide) (by decide)
      (by decide), hz]
  · intro k c _ h; simp [condHolds, h.2.1, h.2.2.2.2.1 rZ (by decide) (by decide) (by decide)
      (by decide), hz]
  · intro k
    have hs := det_straight (spec := spec) (w := w) (M := M) (p := p) copyBody (o + 1) hbody
    refine hs.mono' (fun c h => ?_) (fun c _ h _ => ?_) le_rfl
    · obtain ⟨hk, hI, hX, hC, hr, -⟩ := h
      have hone := hr rONE (by decide) (by decide) (by decide) (by decide)
      simp only [copyBody, SafeAll, Safe, exec, RAMBinOp.eval, set_regs, Function.update_apply,
        hone, h1, hX, hC, hI, and_true, true_and]
      simp only [show (rX = rT) = False by decide, show (rC = rT) = False by decide,
        show (rC = rX) = False by decide, show (rI = rC) = False by decide,
        show (rI = rX) = False by decide, show (rI = rT) = False by decide, ite_false,
        show (rONE = rT) = False by decide, show (rONE = rX) = False by decide,
        show (rONE = rC) = False by decide]
      refine ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), ?_⟩
      simp [Fits] at hfit ⊢; omega
    · obtain ⟨hk, hI, hX, hC, hr, hm⟩ := h
      have hone := hr rONE (by decide) (by decide) (by decide) (by decide)
      have hK : K - k = K - (k + 1) + 1 := by omega
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp [copyBody, exec, hI, hone, h1, RAMBinOp.eval]
      · simp [copyBody, exec, hX, hone, h1, RAMBinOp.eval]; omega
      · simp [copyBody, exec, hC, hone, h1, RAMBinOp.eval]; omega
      · intro i a b c' d
        simp [copyBody, exec, a, b, c', d, hr i a b c' d]
      · have hlen : ((List.range (K - (k + 1))).map fun j => m0 (x + j)).length = K - (k + 1) := by
          simp
        have hxr : c.data.mem (x + (K - (k + 1))) = m0 (x + (K - (k + 1))) := by
          rw [hm, writeWords_out]; left; omega
        simp only [copyBody, execs_cons, execs_nil, exec, set_regs, set_mem,
          Function.update_apply, hX, hC]
        simp only [show (rC = rT) = False by decide, ite_true, ite_false]
        rw [hxr, hm, hK, List.range_succ, List.map_append, List.map_singleton, ← writeWords_snoc,
          hlen]

end Computational.Proofs.WordRAM.Compile.MacroWord.Nav
