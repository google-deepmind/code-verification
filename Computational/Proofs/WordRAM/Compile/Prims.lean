/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# DSL → word-RAM compiler: shared code-generation primitives (Phase R, Phase 2)

Untrusted. Small straight-line code fragments used by every template, with their semantics:

* `exec i c`: the effect of one *simple* instruction (`const`, `copy`, `bin`, `load`, `store`);
  `ramStep_simple`: under `Safe i c` (the written value fits a word) `ramStep` is exactly
  `pure (.next (exec i c))`.
* `execs is c` and **`straight_spec`**: a straight-line block of simple instructions placed at `o`
  meets `BlockSpec` with the deterministic model `pure (some (execs is c))`, time `is.length`.
* Code generators (scratch registers are explicit arguments): `loadSlot` (`d := mem[fp + k]`),
  `storeSlot` (`mem[fp + k] := s`), `loadOff` (`d := mem[a + i]`), `storeOff` (`mem[a + i] := s`),
  `constR` (`d := v`), `alloc` (`d := hp; hp := hp + n`), each with closed-form register/memory
  lemmas.
* Representation frame lemmas (contract v2, heap window `[hb, hp)`): `Repr_mono` (raising `hp`
  keeps a representation), `Repr_stable` (a representation depends only on memory in
  `[hb, hp)`, `AgreeOn`), `Repr_transfer`, and their `FrameRepr` versions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Prims

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMStep ramStep
  Fits wordsFor unpackWords wordBits)
open _root_.ReductionDsl (Sig Ty Env)
open Computational.Proofs.WordRAM.RamLib.Run (InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr FrameRepr Slots
  cellPtr trieFind triePathBelow tblWord BlobAt)
open OracleComp OracleSpec

/-! ## 1. Simple instructions -/

section Simple

variable {r : Nat}

/-- The effect of a simple instruction (`const`, `copy`, `bin`, `load`, `store`) on a
configuration; any other instruction only advances `pc` and `time` (it is never `Simple`). -/
@[expose] def exec (i : RAMInstr r) (c : RAMCfg r) : RAMCfg r :=
  match i with
  | .const d v => { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 }
  | .copy d s => { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 }
  | .bin f d a b =>
      { c with pc := c.pc + 1, data := c.data.set d (f.eval (c.data.regs a) (c.data.regs b)),
               time := c.time + 1 }
  | .load d a =>
      { c with pc := c.pc + 1, data := c.data.set d (c.data.mem (c.data.regs a)),
               time := c.time + 1, touched := insert (c.data.regs a) c.touched }
  | .store a s =>
      { c with pc := c.pc + 1,
               data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
               time := c.time + 1, touched := insert (c.data.regs a) c.touched }
  | _ => { c with pc := c.pc + 1, time := c.time + 1 }

/-- `i` is simple and does not fault at `c` (written register values fit a word). -/
@[expose] def Safe (w : Nat) (i : RAMInstr r) (c : RAMCfg r) : Prop :=
  match i with
  | .const _ v => Fits w v
  | .copy _ _ => True
  | .bin f _ a b => Fits w (f.eval (c.data.regs a) (c.data.regs b))
  | .load _ _ => True
  | .store _ _ => True
  | _ => False

@[simp] theorem exec_pc (i : RAMInstr r) (c : RAMCfg r) : (exec i c).pc = c.pc + 1 := by
  cases i <;> rfl

@[simp] theorem exec_time (i : RAMInstr r) (c : RAMCfg r) : (exec i c).time = c.time + 1 := by
  cases i <;> rfl

@[simp] theorem exec_queries (i : RAMInstr r) (c : RAMCfg r) :
    (exec i c).queries = c.queries := by
  cases i <;> rfl

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- A safe simple instruction steps deterministically to `exec i c`. -/
theorem ramStep_simple (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r)
    (i : RAMInstr r) (hp : p[c.pc]? = some i) (hs : Safe w i c) :
    ramStep (spec := spec) w M p c = pure (RAMStep.next (exec i c)) := by
  unfold ramStep
  rw [hp]
  cases i <;> simp_all [Safe, exec, RAMData.set]

end Simple

/-! ## 2. Straight-line blocks -/

section Straight

variable {r : Nat}

/-- Run a list of simple instructions. -/
@[expose] def execs : List (RAMInstr r) → RAMCfg r → RAMCfg r
  | [], c => c
  | i :: is, c => execs is (exec i c)

/-- Every instruction of the list is safe at the configuration where it runs. -/
@[expose] def SafeAll (w : Nat) : List (RAMInstr r) → RAMCfg r → Prop
  | [], _ => True
  | i :: is, c => Safe w i c ∧ SafeAll w is (exec i c)

@[simp] theorem execs_nil (c : RAMCfg r) : execs [] c = c := rfl
@[simp] theorem execs_cons (i : RAMInstr r) (is : List (RAMInstr r)) (c : RAMCfg r) :
    execs (i :: is) c = execs is (exec i c) := rfl

theorem execs_append (is js : List (RAMInstr r)) (c : RAMCfg r) :
    execs (is ++ js) c = execs js (execs is c) := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih => exact ih _

theorem safeAll_append (w : Nat) (is js : List (RAMInstr r)) (c : RAMCfg r) :
    SafeAll w (is ++ js) c ↔ SafeAll w is c ∧ SafeAll w js (execs is c) := by
  induction is generalizing c with
  | nil => simp [SafeAll]
  | cons i is ih => simp only [List.cons_append, SafeAll, ih, execs_cons, and_assoc]

@[simp] theorem execs_pc (is : List (RAMInstr r)) (c : RAMCfg r) :
    (execs is c).pc = c.pc + is.length := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih => simp [ih]; omega

@[simp] theorem execs_time (is : List (RAMInstr r)) (c : RAMCfg r) :
    (execs is c).time = c.time + is.length := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih => simp [ih]; omega

@[simp] theorem execs_queries (is : List (RAMInstr r)) (c : RAMCfg r) :
    (execs is c).queries = c.queries := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih => simp [ih]

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Straight-line block.** A list of simple instructions sitting at offset `o` of `p` runs,
from every `c` at `pc = o` where all instructions are safe, deterministically to `execs is c` in
`is.length` steps. -/
theorem straight_spec (w : Nat) (M : RAMMacros) (p : RAMProgram r) :
    ∀ (is : List (RAMInstr r)) (o : Nat),
      Computational.Proofs.WordRAM.RamLib.Spec.BlockAt p o is →
      BlockSpec (spec := spec) w M p o is.length (fun c => SafeAll w is c)
        (fun c c' => c' = execs is c) is.length (fun c => pure (some (execs is c)))
  | [], o, _ => by
      refine (CodeSpec.skip (spec := spec) (w := w) (M := M) (p := p) (lo := o) (hi := o + 0)
        (Pre := fun c => c.pc = o ∧ SafeAll w [] c) (fun c _ => by simp [InR])).mono
        (fun _ h => h) ?_ le_rfl
      rintro c c' ⟨hc, -⟩ rfl
      exact ⟨by simpa using hc, rfl⟩
  | i :: is, o, hb => by
      have hi : p[o]? = some i := by simpa using hb 0 (by simp)
      have hrest : Computational.Proofs.WordRAM.RamLib.Spec.BlockAt p (o + 1) is := by
        intro k hk
        have := hb (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      have h1 : BlockSpec (spec := spec) w M p o 1 (fun c => SafeAll w (i :: is) c)
          (fun c c' => c' = exec i c) 1 (fun c => pure (some (exec i c))) := by
        refine (CodeSpec.ofStepDet (spec := spec) (fun c => exec i c) ?_ le_rfl ?_ ?_).mono
          (fun _ h => h) ?_ le_rfl
        · rintro c ⟨hc, -⟩; simp [InR, hc]
        · rintro c ⟨hc, hs, -⟩; rw [← hc] at hi; exact ramStep_simple w M p c i hi hs
        · rintro c ⟨hc, -⟩; simp [InR, hc]
        · rintro c c' ⟨hc, -⟩ rfl; exact ⟨by simp [hc], rfl⟩
      have h2 := straight_spec w M p is (o + 1) hrest
      have := BlockSpec.seq h1 h2 (fun c c' _ hs _ hc' => by subst hc'; exact hs.2)
      rw [List.length_cons, Nat.add_comm]
      refine (this.congr_f (f' := fun c => pure (some (execs (i :: is) c)))
        (fun c _ => by simp)).mono (fun _ h => h) ?_ le_rfl
      rintro c c'' _ ⟨hpc, c', rfl, -, rfl⟩
      exact ⟨hpc, rfl⟩

end Straight

/-! ## 3. Code generators and their effects -/

section Gen

/-- `d := v`. -/
@[expose] def constR (d : Fin numRegs) (v : Nat) : List (RAMInstr numRegs) := [.const d v]

/-- `d := mem[fp + k]` (scratch `t`, may equal `d`). -/
@[expose] def loadSlot (d t : Fin numRegs) (k : Nat) : List (RAMInstr numRegs) :=
  [.const t k, .bin .add t regFp t, .load d t]

/-- `mem[fp + k] := s` (scratch `t ≠ s`). -/
@[expose] def storeSlot (s t : Fin numRegs) (k : Nat) : List (RAMInstr numRegs) :=
  [.const t k, .bin .add t regFp t, .store t s]

/-- `d := mem[a + i]` (scratch `t`, may equal `d`). -/
@[expose] def loadOff (d a t : Fin numRegs) (i : Nat) : List (RAMInstr numRegs) :=
  [.const t i, .bin .add t a t, .load d t]

/-- `mem[a + i] := s` (scratch `t ≠ s`, `t ≠ a` not needed). -/
@[expose] def storeOff (a s t : Fin numRegs) (i : Nat) : List (RAMInstr numRegs) :=
  [.const t i, .bin .add t a t, .store t s]

/-- Bump allocation: `d := hp; hp := hp + n` (scratch `t`, `d`, `t`, `regHp` distinct). -/
@[expose] def alloc (d t : Fin numRegs) (n : Nat) : List (RAMInstr numRegs) :=
  [.copy d regHp, .const t n, .bin .add regHp regHp t]

@[simp] theorem constR_length (d : Fin numRegs) (v : Nat) : (constR d v).length = 1 := rfl
@[simp] theorem loadSlot_length (d t : Fin numRegs) (k : Nat) : (loadSlot d t k).length = 3 := rfl
@[simp] theorem storeSlot_length (s t : Fin numRegs) (k : Nat) :
    (storeSlot s t k).length = 3 := rfl
@[simp] theorem loadOff_length (d a t : Fin numRegs) (i : Nat) :
    (loadOff d a t i).length = 3 := rfl
@[simp] theorem storeOff_length (a s t : Fin numRegs) (i : Nat) :
    (storeOff a s t i).length = 3 := rfl
@[simp] theorem alloc_length (d t : Fin numRegs) (n : Nat) : (alloc d t n).length = 3 := rfl

variable (w : Nat) (c : RAMCfg numRegs)

/-! Safety: only the address/size arithmetic must fit a word. -/

theorem constR_safe (d : Fin numRegs) (v : Nat) (h : Fits w v) : SafeAll w (constR d v) c := by
  simp [constR, SafeAll, Safe, h]

theorem loadSlot_safe (d t : Fin numRegs) (k : Nat) (h1 : Fits w k)
    (h2 : Fits w (c.data.regs regFp + k)) (ht : t ≠ regFp) : SafeAll w (loadSlot d t k) c := by
  simp [loadSlot, SafeAll, Safe, exec, RAMData.set, Function.update, Ne.symm ht, h1, h2, RAMBinOp.eval]

theorem storeSlot_safe (s t : Fin numRegs) (k : Nat) (h1 : Fits w k)
    (h2 : Fits w (c.data.regs regFp + k)) (ht : t ≠ regFp) : SafeAll w (storeSlot s t k) c := by
  simp [storeSlot, SafeAll, Safe, exec, RAMData.set, Function.update, Ne.symm ht, h1, h2, RAMBinOp.eval]

theorem loadOff_safe (d a t : Fin numRegs) (i : Nat) (h1 : Fits w i)
    (h2 : Fits w (c.data.regs a + i)) (ht : t ≠ a) : SafeAll w (loadOff d a t i) c := by
  simp [loadOff, SafeAll, Safe, exec, RAMData.set, Function.update, Ne.symm ht, h1, h2, RAMBinOp.eval]

theorem storeOff_safe (a s t : Fin numRegs) (i : Nat) (h1 : Fits w i)
    (h2 : Fits w (c.data.regs a + i)) (ht : t ≠ a) : SafeAll w (storeOff a s t i) c := by
  simp [storeOff, SafeAll, Safe, exec, RAMData.set, Function.update, Ne.symm ht, h1, h2, RAMBinOp.eval]

theorem alloc_safe (d t : Fin numRegs) (n : Nat) (h1 : Fits w n)
    (h2 : Fits w (c.data.regs regHp + n)) (ht : t ≠ regHp) :
    SafeAll w (alloc d t n) c := by
  simp [alloc, SafeAll, Safe, exec, RAMData.set, Function.update, Ne.symm ht, h1, h2, RAMBinOp.eval]

/-! Effects. -/

theorem constR_regs (d : Fin numRegs) (v : Nat) :
    (execs (constR d v) c).data.regs = Function.update c.data.regs d v := by
  simp [constR, exec, RAMData.set]

theorem constR_mem (d : Fin numRegs) (v : Nat) :
    (execs (constR d v) c).data.mem = c.data.mem := by
  simp [constR, exec, RAMData.set]

theorem loadSlot_regs (d t : Fin numRegs) (k : Nat) (ht : t ≠ regFp) :
    (execs (loadSlot d t k) c).data.regs =
      Function.update (Function.update c.data.regs t (c.data.regs regFp + k)) d
        (c.data.mem (c.data.regs regFp + k)) := by
  simp [loadSlot, exec, RAMData.set, Ne.symm ht, RAMBinOp.eval]

theorem loadSlot_mem (d t : Fin numRegs) (k : Nat) :
    (execs (loadSlot d t k) c).data.mem = c.data.mem := by
  simp [loadSlot, exec, RAMData.set]

theorem storeSlot_regs (s t : Fin numRegs) (k : Nat) (ht : t ≠ regFp) :
    (execs (storeSlot s t k) c).data.regs =
      Function.update c.data.regs t (c.data.regs regFp + k) := by
  simp [storeSlot, exec, RAMData.set, Function.update_apply, Ne.symm ht, RAMBinOp.eval]

theorem storeSlot_mem (s t : Fin numRegs) (k : Nat) (ht : t ≠ regFp) (hts : t ≠ s) :
    (execs (storeSlot s t k) c).data.mem =
      Function.update c.data.mem (c.data.regs regFp + k) (c.data.regs s) := by
  simp [storeSlot, exec, RAMData.set, Ne.symm ht, Ne.symm hts, RAMBinOp.eval]

theorem loadOff_regs (d a t : Fin numRegs) (i : Nat) (ht : t ≠ a) :
    (execs (loadOff d a t i) c).data.regs =
      Function.update (Function.update c.data.regs t (c.data.regs a + i)) d
        (c.data.mem (c.data.regs a + i)) := by
  simp [loadOff, exec, RAMData.set, Ne.symm ht, RAMBinOp.eval]

theorem loadOff_mem (d a t : Fin numRegs) (i : Nat) :
    (execs (loadOff d a t i) c).data.mem = c.data.mem := by
  simp [loadOff, exec, RAMData.set]

theorem storeOff_regs (a s t : Fin numRegs) (i : Nat) (ht : t ≠ a) :
    (execs (storeOff a s t i) c).data.regs =
      Function.update c.data.regs t (c.data.regs a + i) := by
  simp [storeOff, exec, RAMData.set, Function.update_apply, Ne.symm ht, RAMBinOp.eval]

theorem storeOff_mem (a s t : Fin numRegs) (i : Nat) (ht : t ≠ a) (hts : t ≠ s) :
    (execs (storeOff a s t i) c).data.mem =
      Function.update c.data.mem (c.data.regs a + i) (c.data.regs s) := by
  simp [storeOff, exec, RAMData.set, Ne.symm ht, Ne.symm hts, RAMBinOp.eval]

/-- (For `d` to hold the old `hp` afterwards, callers also need `d ≠ t` and `d ≠ regHp`.) -/
theorem alloc_regs (d t : Fin numRegs) (n : Nat) (ht : t ≠ regHp) :
    (execs (alloc d t n) c).data.regs =
      Function.update (Function.update (Function.update c.data.regs d (c.data.regs regHp)) t n)
        regHp (c.data.regs regHp + n) := by
  simp [alloc, exec, RAMData.set, Function.update_apply, Ne.symm ht, RAMBinOp.eval]

theorem alloc_mem (d t : Fin numRegs) (n : Nat) :
    (execs (alloc d t n) c).data.mem = c.data.mem := by
  simp [alloc, exec, RAMData.set]

end Gen

/-! ## 4. Representation frame lemmas

Contract v2: a representation `Repr w enc hb hp mem t v x` only reaches cells in the heap window
`[hb, hp)`. Hence it survives raising `hp` (`Repr_mono`) and any memory change outside
`[hb, hp)` (`Repr_stable`): writes to frame slots (below `hb`) and fresh allocation (`≥ hp`). -/

section ReprFrame

variable {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

/-- Memories `mem` and `mem'` agree on the heap window `[hb, hp)`. -/
@[expose] def AgreeOn (hb hp : Nat) (mem mem' : Nat → Nat) : Prop := ∀ a, hb ≤ a → a < hp → mem' a = mem a

theorem AgreeOn.mono {hb hp hb' hp' : Nat} {mem mem' : Nat → Nat} (h : AgreeOn hb hp mem mem')
    (h1 : hb ≤ hb') (h2 : hp' ≤ hp) : AgreeOn hb' hp' mem mem' :=
  fun a ha1 ha2 => h a (by omega) (by omega)

theorem AgreeOn.update {hb hp a v : Nat} {mem : Nat → Nat} (ha : a < hb ∨ hp ≤ a) :
    AgreeOn hb hp mem (Function.update mem a v) :=
  fun b hb1 hb2 => by rw [Function.update_of_ne (by omega)]

theorem triePathBelow_mono (mem : Nat → Nat) {hb hp hp' : Nat} (h : hp ≤ hp') :
    ∀ d p i, triePathBelow mem hb hp d p i → triePathBelow mem hb hp' d p i
  | 0, p, i, hb0 => fun hp0 => by have := hb0 hp0; omega
  | d + 1, p, i, hb0 => fun hp0 => by
      obtain ⟨h0, h1, h2⟩ := hb0 hp0
      exact ⟨h0, by omega, triePathBelow_mono mem h d _ i h2⟩

theorem blobAt_mono (mem : Nat → Nat) {hb hp hp' : Nat} (h : hp ≤ hp') {p : Nat}
    {bs : List Bool} (hbl : BlobAt w mem hb hp p bs) : BlobAt w mem hb hp' p bs :=
  ⟨hbl.1, hbl.2.1, by have := hbl.2.2.1; omega, hbl.2.2.2⟩

/-- **Monotonicity in `hp`.** A representation stays valid when the heap pointer grows. -/
theorem Repr_mono (mem : Nat → Nat) {hb hp hp' : Nat} (h : hp ≤ hp') :
    ∀ (t : Ty S) (v : t.denote) (x : Nat),
      Repr w enc hb hp mem t v x → Repr w enc hb hp' mem t v x
  | .base _, _, _, hr => ⟨hr.1, hr.2.1, blobAt_mono w mem h hr.2.2⟩
  | .unit, _, _, hr => hr
  | .bool, _, _, hr => hr
  | .nat, _, _, hr => hr
  | .opt _, none, _, hr => hr
  | .opt t, some a, x, hr => by
      obtain ⟨h0, h1, h2, h3⟩ := hr
      exact ⟨h0, h1, by omega, Repr_mono mem h t a _ h3⟩
  | .prod t u, v, x, hr => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hr
      exact ⟨h0, h1, by omega, Repr_mono mem h t _ _ h3, Repr_mono mem h u _ _ h4⟩
  | .sum t _, .inl a, x, hr => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hr
      exact ⟨h0, h1, by omega, h3, Repr_mono mem h t _ _ h4⟩
  | .sum _ u, .inr b, x, hr => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hr
      exact ⟨h0, h1, by omega, h3, Repr_mono mem h u _ _ h4⟩
  | .list t, l, x, hr => by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
      refine ⟨h0, h1, by omega, h3, h4, fun k hk => ?_⟩
      obtain ⟨h6, h7, h8⟩ := h5 k hk
      exact ⟨h6, by omega, Repr_mono mem h t _ _ h8⟩
  | .tbl t, m, x, hr => by
      obtain ⟨h0, h1, h2, h3⟩ := hr
      refine ⟨h0, h1, by omega, fun i hi => ?_⟩
      obtain ⟨h4, h5⟩ := h3 i hi
      exact ⟨triePathBelow_mono mem h w _ i h4, Repr_mono mem h t _ _ h5⟩

theorem FrameRepr_mono (mem : Nat → Nat) (fp : Nat) {hb hp hp' : Nat} (h : hp ≤ hp') :
    ∀ {Γ : List (Ty S)} (ρ : Env Γ) (offs : Slots),
      FrameRepr w enc hb hp mem fp ρ offs → FrameRepr w enc hb hp' mem fp ρ offs
  | [], .nil, _, _ => trivial
  | _ :: _, .cons _ _, _ :: _, hf => by
      simp only [FrameRepr] at hf ⊢
      exact ⟨Repr_mono w enc mem h _ _ _ hf.1, FrameRepr_mono mem fp h _ _ hf.2⟩
  | _ :: _, .cons _ _, [], hf => by simp [FrameRepr] at hf

/-! Stability: a representation only reads memory in `[hb, hp)`. -/

theorem cellPtr_succ (m : Nat → Nat) (q n : Nat) : cellPtr m q (n + 1) = m (cellPtr m q n + 1) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ihn => exact ihn (m (q + 1))

theorem cellPtr_congr {mem mem' : Nat → Nat} {hb hp : Nat} (hm : AgreeOn hb hp mem mem')
    (p : Nat) : ∀ k, (∀ j < k, hb ≤ cellPtr mem p j ∧ cellPtr mem p j + 2 ≤ hp) →
      cellPtr mem' p k = cellPtr mem p k
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := cellPtr_congr hm p k (fun j hj => hk j (by omega))
      obtain ⟨h1, h2⟩ := hk k (by omega)
      rw [cellPtr_succ, cellPtr_succ, ih, hm _ (by omega) (by omega)]

theorem trieFind_congr {mem mem' : Nat → Nat} {hb hp : Nat} (hm : AgreeOn hb hp mem mem') :
    ∀ d p i, triePathBelow mem hb hp d p i →
      trieFind mem' d p i = trieFind mem d p i ∧ triePathBelow mem' hb hp d p i
  | 0, p, i, hbp => ⟨rfl, hbp⟩
  | d + 1, p, i, hbp => by
      by_cases hp0 : p = 0
      · subst hp0; exact ⟨by simp [trieFind], fun h => (h rfl).elim⟩
      · obtain ⟨h0, h1, h2⟩ := hbp hp0
        have hq : mem' (p + if i.testBit d then 1 else 0) =
            mem (p + if i.testBit d then 1 else 0) :=
          hm _ (by split <;> omega) (by split <;> omega)
        obtain ⟨ih1, ih2⟩ := trieFind_congr hm d _ i h2
        refine ⟨?_, fun _ => ⟨h0, h1, ?_⟩⟩
        · simp only [trieFind, hp0, ite_false, hq, ih1]
        · rw [hq]; exact ih2

theorem trieFind_below (mem : Nat → Nat) (hb hp : Nat) :
    ∀ d p i b, triePathBelow mem hb hp d p i → trieFind mem d p i = some b →
      hb ≤ b ∧ b + 1 ≤ hp
  | 0, p, i, b, hbp, hf => by
      simp only [trieFind] at hf
      split at hf
      · simp at hf
      · cases hf; exact hbp (by assumption)
  | d + 1, p, i, b, hbp, hf => by
      simp only [trieFind] at hf
      split at hf
      · simp at hf
      · exact trieFind_below mem hb hp d _ i b (hbp (by assumption)).2.2 hf

theorem unpackWords_congr {mem mem' : Nat → Nat} (a n : Nat)
    (hm : ∀ j, j < wordsFor w n → mem' (a + j) = mem (a + j)) :
    unpackWords w mem' a n = unpackWords w mem a n := by
  unfold unpackWords
  congr 1
  refine List.flatMap_congr ?_
  intro j hj
  rw [hm j (List.mem_range.1 hj)]

theorem blobAt_stable {mem mem' : Nat → Nat} {hb hp : Nat} (hm : AgreeOn hb hp mem mem')
    {p : Nat} {bs : List Bool} (hbl : BlobAt w mem hb hp p bs) : BlobAt w mem' hb hp p bs := by
  obtain ⟨h1, h0, h2, h3⟩ := hbl
  refine ⟨by rw [hm p h0 (by omega)]; exact h1, h0, h2, ?_⟩
  rw [unpackWords_congr w (p + 1) bs.length (fun j hj => hm _ (by omega) (by omega))]; exact h3

/-- **Stability.** A representation depends only on memory in the heap window `[hb, hp)`. -/
theorem Repr_stable {mem mem' : Nat → Nat} {hb hp : Nat} (hm : AgreeOn hb hp mem mem') :
    ∀ (t : Ty S) (v : t.denote) (x : Nat),
      Repr w enc hb hp mem t v x → Repr w enc hb hp mem' t v x
  | .base _, _, _, hr => ⟨hr.1, hr.2.1, blobAt_stable w hm hr.2.2⟩
  | .unit, _, _, hr => hr
  | .bool, _, _, hr => hr
  | .nat, _, _, hr => hr
  | .opt _, none, _, hr => hr
  | .opt t, some a, x, hr => by
      obtain ⟨h0, h1, h2, h3⟩ := hr
      refine ⟨h0, h1, h2, ?_⟩
      rw [hm x h1 (by omega)]; exact Repr_stable hm t a _ h3
  | .prod t u, v, x, hr => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hr
      refine ⟨h0, h1, h2, ?_, ?_⟩
      · rw [hm x h1 (by omega)]; exact Repr_stable hm t _ _ h3
      · rw [hm (x + 1) (by omega) (by omega)]; exact Repr_stable hm u _ _ h4
  | .sum t _, .inl a, x, hr => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hr
      refine ⟨h0, h1, h2, by rw [hm x h1 (by omega)]; exact h3, ?_⟩
      rw [hm (x + 1) (by omega) (by omega)]; exact Repr_stable hm t _ _ h4
  | .sum _ u, .inr b, x, hr => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hr
      refine ⟨h0, h1, h2, by rw [hm x h1 (by omega)]; exact h3, ?_⟩
      rw [hm (x + 1) (by omega) (by omega)]; exact Repr_stable hm u _ _ h4
  | .list t, l, x, hr => by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
      have hx1 : mem' (x + 1) = mem (x + 1) := hm _ (by omega) (by omega)
      have hcp : ∀ k, k < l.length →
          cellPtr mem' (mem' (x + 1)) k = cellPtr mem (mem (x + 1)) k := by
        intro k hk
        rw [hx1]
        exact cellPtr_congr hm _ k (fun j hj => ⟨(h5 j (by omega)).1, (h5 j (by omega)).2.1⟩)
      refine ⟨h0, h1, h2, by rw [hm x h1 (by omega)]; exact h3, h4, fun k hk => ?_⟩
      obtain ⟨h6, h7, h8⟩ := h5 k hk
      rw [hcp k hk]
      refine ⟨h6, h7, ?_⟩
      rw [hm _ h6 (by omega)]; exact Repr_stable hm t _ _ h8
  | .tbl t, m, x, hr => by
      obtain ⟨h0, h1, h2, h3⟩ := hr
      have hx1 : mem' (x + 1) = mem (x + 1) := hm _ (by omega) (by omega)
      refine ⟨h0, h1, h2, fun i hi => ?_⟩
      obtain ⟨h4, h5⟩ := h3 i hi
      obtain ⟨hf, hb'⟩ := trieFind_congr hm w _ i h4
      refine ⟨by rw [hx1]; exact hb', ?_⟩
      have hw : tblWord w mem' x i = tblWord w mem x i := by
        unfold tblWord
        rw [hx1, hf]
        split
        · exact hm x h1 (by omega)
        · rename_i b hb
          have := trieFind_below mem _ hp w _ i b h4 hb
          exact hm b this.1 (by omega)
      rw [hw]; exact Repr_stable hm t _ _ h5

/-- Mono + stable in one step: the representation survives any run that keeps `[hb, hp)` and
only raises `hp`. -/
theorem Repr_transfer {mem mem' : Nat → Nat} {hb hp hp' : Nat} (hm : AgreeOn hb hp mem mem')
    (h : hp ≤ hp') (t : Ty S) (v : t.denote) (x : Nat) (hr : Repr w enc hb hp mem t v x) :
    Repr w enc hb hp' mem' t v x :=
  Repr_mono w enc mem' h t v x (Repr_stable w enc hm t v x hr)

/-- **Frame stability.** The frame survives a memory change that keeps the heap window `[hb, hp)`
and every slot word `fp + o` of `offs`. -/
theorem FrameRepr_stable {mem mem' : Nat → Nat} {hb hp : Nat} (hm : AgreeOn hb hp mem mem')
    (fp : Nat) :
    ∀ {Γ : List (Ty S)} (ρ : Env Γ) (offs : Slots),
      (∀ o ∈ offs, mem' (fp + o) = mem (fp + o)) →
      FrameRepr w enc hb hp mem fp ρ offs → FrameRepr w enc hb hp mem' fp ρ offs
  | [], .nil, _, _, _ => trivial
  | _ :: _, .cons _ _, o :: offs, hs, hf => by
      simp only [FrameRepr] at hf ⊢
      refine ⟨?_, FrameRepr_stable hm fp _ offs (fun o' ho' => hs o' (by simp [ho'])) hf.2⟩
      rw [hs o (by simp)]; exact Repr_stable w enc hm _ _ _ hf.1
  | _ :: _, .cons _ _, [], _, hf => by simp [FrameRepr] at hf

/-- Frame mono + stable. -/
theorem FrameRepr_transfer {mem mem' : Nat → Nat} {hb hp hp' : Nat} (hm : AgreeOn hb hp mem mem')
    (h : hp ≤ hp') (fp : Nat) {Γ : List (Ty S)} (ρ : Env Γ) (offs : Slots)
    (hs : ∀ o ∈ offs, mem' (fp + o) = mem (fp + o))
    (hf : FrameRepr w enc hb hp mem fp ρ offs) : FrameRepr w enc hb hp' mem' fp ρ offs :=
  FrameRepr_mono w enc mem' fp h ρ offs (FrameRepr_stable w enc hm fp ρ offs hs hf)

/-- A single write outside `[hb, hp)` (a frame slot or fresh heap) preserves a representation. -/
theorem Repr_update {mem : Nat → Nat} {hb hp a v : Nat} (ha : a < hb ∨ hp ≤ a) (t : Ty S)
    (x : t.denote) (y : Nat) (h : Repr w enc hb hp mem t x y) :
    Repr w enc hb hp (Function.update mem a v) t x y :=
  Repr_stable w enc (AgreeOn.update ha) t x y h

end ReprFrame

end Computational.Proofs.WordRAM.Compile.Prims
