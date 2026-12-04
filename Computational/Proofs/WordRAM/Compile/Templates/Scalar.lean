/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Compose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import

/-!
# DSL → word-RAM compiler: scalar expression templates (Phase R, Phase 2)

Untrusted. Straight-line finishers and their `ExprOK` template lemmas for the scalar and
small-structure constructors of `Expr`. Every template evaluates its children into the slots
`dst + 1` (and `dst + 2`) (`Compose.ExprOK.unary` / `.binary`) and then runs a finisher that
writes the result word into slot `dst`. Scratch registers: `r2 … r5`; `r4` is the address scratch.

Comparisons use truncated subtraction and `x / 0 = 0`: `lt a b = (b - a) / (b - a)`,
`eqN a b = 1 - ((a - b) + (b - a)) / ((a - b) + (b - a))`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Scalar

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameRepr Repr
  EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append loadSlot storeSlot loadOff storeOff alloc constR storeSlot_safe storeSlot_regs
  storeSlot_mem loadSlot_safe loadSlot_regs loadSlot_mem constR_safe constR_regs constR_mem
  AgreeOn Repr_transfer Repr_update loadOff_safe loadOff_regs loadOff_mem)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)

variable {S : Sig}

/-! ## 1. Registers and frame arithmetic -/

/-- Scratch registers. -/
@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩

@[simp] theorem ne_r2_r3 : r2 ≠ r3 := by decide
@[simp] theorem ne_r3_r2 : r3 ≠ r2 := by decide
@[simp] theorem ne_r2_r4 : r2 ≠ r4 := by decide
@[simp] theorem ne_r4_r2 : r4 ≠ r2 := by decide
@[simp] theorem ne_r2_r5 : r2 ≠ r5 := by decide
@[simp] theorem ne_r5_r2 : r5 ≠ r2 := by decide
@[simp] theorem ne_r2_regFp : r2 ≠ regFp := by decide
@[simp] theorem ne_regFp_r2 : regFp ≠ r2 := by decide
@[simp] theorem ne_r2_regHp : r2 ≠ regHp := by decide
@[simp] theorem ne_regHp_r2 : regHp ≠ r2 := by decide
@[simp] theorem ne_r3_r4 : r3 ≠ r4 := by decide
@[simp] theorem ne_r4_r3 : r4 ≠ r3 := by decide
@[simp] theorem ne_r3_r5 : r3 ≠ r5 := by decide
@[simp] theorem ne_r5_r3 : r5 ≠ r3 := by decide
@[simp] theorem ne_r3_regFp : r3 ≠ regFp := by decide
@[simp] theorem ne_regFp_r3 : regFp ≠ r3 := by decide
@[simp] theorem ne_r3_regHp : r3 ≠ regHp := by decide
@[simp] theorem ne_regHp_r3 : regHp ≠ r3 := by decide
@[simp] theorem ne_r4_r5 : r4 ≠ r5 := by decide
@[simp] theorem ne_r5_r4 : r5 ≠ r4 := by decide
@[simp] theorem ne_r4_regFp : r4 ≠ regFp := by decide
@[simp] theorem ne_regFp_r4 : regFp ≠ r4 := by decide
@[simp] theorem ne_r4_regHp : r4 ≠ regHp := by decide
@[simp] theorem ne_regHp_r4 : regHp ≠ r4 := by decide
@[simp] theorem ne_r5_regFp : r5 ≠ regFp := by decide
@[simp] theorem ne_regFp_r5 : regFp ≠ r5 := by decide
@[simp] theorem ne_r5_regHp : r5 ≠ regHp := by decide
@[simp] theorem ne_regHp_r5 : regHp ≠ r5 := by decide
@[simp] theorem ne_regFp_regHp : regFp ≠ regHp := by decide
@[simp] theorem ne_regHp_regFp : regHp ≠ regFp := by decide

/-- Slot addresses and fresh-heap bounds in the window fit a word. -/
theorem pre_fits {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat} {c : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c) :
    (∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k))) ∧
    (∀ j, j ≤ head → Fits w (c.data.regs regHp + j)) ∧
    0 < hb ∧ c.data.regs regFp + dst + room ≤ hb ∧ hb ≤ c.data.regs regHp := by
  obtain ⟨-, -, hb0, hw, hbh, hfit, -⟩ := h
  unfold Fits at hfit ⊢
  refine ⟨fun k hk => ⟨by omega, by omega⟩, fun j hj => by omega, hb0, hw, hbh⟩

/-! ## 2. The store finisher -/

/-- **Store finisher.** A straight-line prefix `pre` that keeps `fp`, raises `hp` by at most
`pre.length`, keeps memory below `hp`, and leaves the result word in register `s ≠ r4`; followed
by `mem[fp + dst] := s`. -/
theorem storeFin {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (pre : List (RAMInstr numRegs)) (s : Fin numRegs) (hs : r4 ≠ s) (hb dst : Nat) (v : t.denote)
    (c : RAMCfg numRegs) (hsafe : SafeAll w pre c)
    (hfd : Fits w dst) (hfa : Fits w (c.data.regs regFp + dst))
    (hfp : (execs pre c).data.regs regFp = c.data.regs regFp)
    (hhp1 : c.data.regs regHp ≤ (execs pre c).data.regs regHp)
    (hhp2 : (execs pre c).data.regs regHp ≤ c.data.regs regHp + pre.length)
    (hmem : ∀ a, a < c.data.regs regHp → (execs pre c).data.mem a = c.data.mem a)
    (hrepr : Repr w enc hb ((execs pre c).data.regs regHp)
      (Function.update (execs pre c).data.mem (c.data.regs regFp + dst)
        ((execs pre c).data.regs s)) t v ((execs pre c).data.regs s)) :
    SafeAll w (pre ++ storeSlot s r4 dst) c ∧
    FinPost w enc t hb dst (pre ++ storeSlot s r4 dst).length v c
      (execs (pre ++ storeSlot s r4 dst) c) := by
  have h4 : r4 ≠ regFp := by decide
  rw [safeAll_append, execs_append]
  refine ⟨⟨hsafe, storeSlot_safe w _ s r4 dst hfd (by rw [hfp]; exact hfa) h4⟩, ?_⟩
  have hr := storeSlot_regs (execs pre c) s r4 dst h4
  have hm := storeSlot_mem (execs pre c) s r4 dst h4 hs
  have hr4p : ∀ q : Fin numRegs, q ≠ r4 →
      (execs (storeSlot s r4 dst) (execs pre c)).data.regs q = (execs pre c).data.regs q := by
    intro q hq; rw [hr, Function.update_of_ne hq]
  have hfp' := hr4p regFp (by decide)
  have hhp' := hr4p regHp (by decide)
  refine ⟨by rw [hfp', hfp], by rw [hhp']; exact hhp1, by rw [hhp']; simp; omega,
    fun a ha hne => ?_, ?_⟩
  · rw [hm, hfp, Function.update_of_ne hne]; exact hmem a ha
  · rw [hhp', hm, hfp, Function.update_self]; exact hrepr

/-! ## 3. Register operations and the generic finishers -/

/-- A straight-line register computation: from `r2 = x`, `r3 = y` it leaves `f x y` in `r2`,
keeps `fp`, `hp` and memory, and is safe whenever `P x y`. -/
structure RegOp (w : Nat) (P : Nat → Nat → Prop) (f : Nat → Nat → Nat) where
  ops : List (RAMInstr numRegs)
  safe : ∀ c : RAMCfg numRegs, P (c.data.regs r2) (c.data.regs r3) → SafeAll w ops c
  val : ∀ c : RAMCfg numRegs, (execs ops c).data.regs r2 = f (c.data.regs r2) (c.data.regs r3)
  fp : ∀ c : RAMCfg numRegs, (execs ops c).data.regs regFp = c.data.regs regFp
  hp : ∀ c : RAMCfg numRegs, (execs ops c).data.regs regHp = c.data.regs regHp
  mem : ∀ c : RAMCfg numRegs, (execs ops c).data.mem = c.data.mem

/-- Binary finisher: `r2 := slot (dst+1); r3 := slot (dst+2); ops; slot dst := r2`. -/
@[expose] def binFin {w : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) (dst : Nat) :
    List (RAMInstr numRegs) :=
  loadSlot r2 r4 (dst + 1) ++ loadSlot r3 r4 (dst + 2) ++ op.ops ++ storeSlot r2 r4 dst

@[simp] theorem binFin_length {w : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
    (op : RegOp w P f) (dst : Nat) : (binFin op dst).length = op.ops.length + 9 := by
  simp [binFin]; omega

theorem binFin_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) (hb dst : Nat) (v : t.denote)
    (c : RAMCfg numRegs) (hf : ∀ k, k < 3 → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hP : P (c.data.mem (c.data.regs regFp + (dst + 1))) (c.data.mem (c.data.regs regFp + (dst + 2))))
    (hrepr : ∀ hp mem, Repr w enc hb hp mem t v (f (c.data.mem (c.data.regs regFp + (dst + 1)))
      (c.data.mem (c.data.regs regFp + (dst + 2))))) :
    SafeAll w (binFin op dst) c ∧ FinPost w enc t hb dst (binFin op dst).length v c
      (execs (binFin op dst) c) := by
  have h4 : r4 ≠ regFp := by decide
  set c1 := execs (loadSlot r2 r4 (dst + 1)) c with hc1
  set c2 := execs (loadSlot r3 r4 (dst + 2)) c1 with hc2
  have r1 := loadSlot_regs (c := c) r2 r4 (dst + 1) h4
  have m1 := loadSlot_mem (c := c) r2 r4 (dst + 1)
  have r2' := loadSlot_regs (c := c1) r3 r4 (dst + 2) h4
  have m2 := loadSlot_mem (c := c1) r3 r4 (dst + 2)
  rw [← hc1] at r1 m1; rw [← hc2] at r2' m2
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by rw [r1]; simp
  have hp1 : c1.data.regs regHp = c.data.regs regHp := by rw [r1]; simp
  have fp2 : c2.data.regs regFp = c.data.regs regFp := by rw [r2']; simp [fp1]
  have hp2 : c2.data.regs regHp = c.data.regs regHp := by rw [r2']; simp [hp1]
  have v2 : c2.data.regs r2 = c.data.mem (c.data.regs regFp + (dst + 1)) := by
    rw [r2']; simp [r1]
  have v3 : c2.data.regs r3 = c.data.mem (c.data.regs regFp + (dst + 2)) := by
    rw [r2']; simp [fp1, m1]
  have mm2 : c2.data.mem = c.data.mem := by rw [m2, m1]
  have hs1 : SafeAll w (loadSlot r2 r4 (dst + 1) ++ loadSlot r3 r4 (dst + 2) ++ op.ops) c := by
    rw [safeAll_append, safeAll_append, execs_append]
    refine ⟨⟨loadSlot_safe w c r2 r4 (dst + 1) (hf 1 (by omega)).1 (hf 1 (by omega)).2 h4,
      loadSlot_safe w c1 r3 r4 (dst + 2) (hf 2 (by omega)).1
        (by rw [fp1]; exact (hf 2 (by omega)).2) h4⟩, ?_⟩
    rw [← hc1, ← hc2]; exact op.safe c2 (by rw [v2, v3]; exact hP)
  have ex : execs (loadSlot r2 r4 (dst + 1) ++ loadSlot r3 r4 (dst + 2) ++ op.ops) c =
      execs op.ops c2 := by rw [execs_append, execs_append]
  have := storeFin (enc := enc) (t := t) (loadSlot r2 r4 (dst + 1) ++ loadSlot r3 r4 (dst + 2) ++
    op.ops) r2 (by decide) hb dst v c hs1 (hf 0 (by omega)).1 (by simpa using (hf 0 (by omega)).2)
    (by rw [ex, op.fp, fp2]) (by rw [ex, op.hp, hp2]) (by rw [ex, op.hp, hp2]; omega)
    (fun a _ => by rw [ex, op.mem, mm2])
    (by rw [ex, op.val, v2, v3]; exact hrepr _ _)
  simpa [binFin] using this

/-- Unary finisher: `r2 := slot (dst+1); ops; slot dst := r2` (`r3` is arbitrary). -/
@[expose] def unFin {w : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) (dst : Nat) :
    List (RAMInstr numRegs) :=
  loadSlot r2 r4 (dst + 1) ++ op.ops ++ storeSlot r2 r4 dst

@[simp] theorem unFin_length {w : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
    (op : RegOp w P f) (dst : Nat) : (unFin op dst).length = op.ops.length + 6 := by
  simp [unFin]; omega

theorem unFin_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) (hb dst : Nat) (v : t.denote)
    (c : RAMCfg numRegs) (hf : ∀ k, k < 2 → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hP : ∀ y, P (c.data.mem (c.data.regs regFp + (dst + 1))) y)
    (hrepr : ∀ y hp mem, Repr w enc hb hp mem t v (f (c.data.mem (c.data.regs regFp + (dst + 1))) y)) :
    SafeAll w (unFin op dst) c ∧ FinPost w enc t hb dst (unFin op dst).length v c
      (execs (unFin op dst) c) := by
  have h4 : r4 ≠ regFp := by decide
  set c1 := execs (loadSlot r2 r4 (dst + 1)) c with hc1
  have r1 := loadSlot_regs (c := c) r2 r4 (dst + 1) h4
  have m1 := loadSlot_mem (c := c) r2 r4 (dst + 1)
  rw [← hc1] at r1 m1
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by rw [r1]; simp
  have hp1 : c1.data.regs regHp = c.data.regs regHp := by rw [r1]; simp
  have v2 : c1.data.regs r2 = c.data.mem (c.data.regs regFp + (dst + 1)) := by rw [r1]; simp
  have hs1 : SafeAll w (loadSlot r2 r4 (dst + 1) ++ op.ops) c := by
    rw [safeAll_append]
    refine ⟨loadSlot_safe w c r2 r4 (dst + 1) (hf 1 (by omega)).1 (hf 1 (by omega)).2 h4, ?_⟩
    rw [← hc1]; exact op.safe c1 (by rw [v2]; exact hP _)
  have ex : execs (loadSlot r2 r4 (dst + 1) ++ op.ops) c = execs op.ops c1 := by
    rw [execs_append]
  have := storeFin (enc := enc) (t := t) (loadSlot r2 r4 (dst + 1) ++ op.ops) r2 (by decide) hb dst
    v c hs1 (hf 0 (by omega)).1 (by simpa using (hf 0 (by omega)).2)
    (by rw [ex, op.fp, fp1]) (by rw [ex, op.hp, hp1]) (by rw [ex, op.hp, hp1]; omega)
    (fun a _ => by rw [ex, op.mem, m1]) (by rw [ex, op.val, v2]; exact hrepr _ _ _)
  simpa [unFin] using this

/-- Constant finisher: `r2 := k; slot dst := r2`. -/
@[expose] def constFin (k dst : Nat) : List (RAMInstr numRegs) := constR r2 k ++ storeSlot r2 r4 dst

@[simp] theorem constFin_length (k dst : Nat) : (constFin k dst).length = 4 := rfl

theorem constFin_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (k hb dst : Nat) (v : t.denote) (c : RAMCfg numRegs) (hk : Fits w k)
    (hf : Fits w dst ∧ Fits w (c.data.regs regFp + dst))
    (hrepr : ∀ hp mem, Repr w enc hb hp mem t v k) :
    SafeAll w (constFin k dst) c ∧ FinPost w enc t hb dst (constFin k dst).length v c
      (execs (constFin k dst) c) := by
  have r1 := constR_regs (c := c) r2 k
  have := storeFin (enc := enc) (t := t) (constR r2 k) r2 (by decide) hb dst v c
    (constR_safe w c r2 k hk) hf.1 hf.2 (by rw [r1]; simp) (by rw [r1]; simp)
    (by rw [r1]; simp) (fun a _ => by rw [constR_mem]) (by rw [r1]; simpa using hrepr _ _)
  simpa [constFin] using this

/-! ## 4. Generic `ExprOK` templates for register operations -/

section Generic

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {p : RAMProgram numRegs}

/-- `Fits w 1` from any frame precondition (the heap base is positive and below a word). -/
theorem fits_one {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat}
    {c : RAMCfg numRegs} (h : FramePre w enc ρ offs hb dst room head c) : Fits w 1 := by
  obtain ⟨-, h2, h3, -, h5⟩ := pre_fits h
  have := h2 0 (Nat.zero_le _)
  unfold Fits at this ⊢; omega

/-- **Binary register-operation template.** Time `tA + tB + ops.length + 9`. -/
theorem ExprOK_bin {Γ : List (Ty S)} {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (b : Expr O Γ tb) {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f)
    (offs : Slots) (dst room : Nat) (o la lb : Nat) (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin op dst))
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ)
    (hval : ∀ (ρ : Env Γ) hb hp mem x y, exprFitsW w enc e ρ → Fits w 1 →
      Repr w enc hb hp mem ta (a.eval ρ) x → Repr w enc hb hp mem tb (b.eval ρ) y →
      P x y ∧ ∀ hp' mem', Repr w enc hb hp' mem' t (e.eval ρ) (f x y)) :
    ExprOK w M enc p o (la + lb + (op.ops.length + 9)) e offs dst room
      (fun ρ => tA ρ + tB ρ + (op.ops.length + 9)) := by
  have := Compose.ExprOK.binary e a b offs dst room o la lb tA tB (binFin op dst) hroom hA hB hfin
    hfits
    (fun ρ hb c hP hE ha hb' =>
      (binFin_spec op hb dst (e.eval ρ) c (fun k hk => (pre_fits hP).1 k (by omega))
        (hval ρ hb _ _ _ _ hE (fits_one hP) ha hb').1 (hval ρ hb _ _ _ _ hE (fits_one hP) ha hb').2).1)
    (fun ρ hb c hP hE ha hb' =>
      (binFin_spec op hb dst (e.eval ρ) c (fun k hk => (pre_fits hP).1 k (by omega))
        (hval ρ hb _ _ _ _ hE (fits_one hP) ha hb').1 (hval ρ hb _ _ _ _ hE (fits_one hP) ha hb').2).2)
  simpa using this

/-- **Unary register-operation template.** Time `tA + ops.length + 6`. -/
theorem ExprOK_un {Γ : List (Ty S)} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f)
    (offs : Slots) (dst room : Nat) (o la : Nat) (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin op dst))
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hval : ∀ (ρ : Env Γ) hb hp mem x, exprFitsW w enc e ρ → Fits w 1 →
      Repr w enc hb hp mem ta (a.eval ρ) x →
      ∀ y, P x y ∧ ∀ hp' mem', Repr w enc hb hp' mem' t (e.eval ρ) (f x y)) :
    ExprOK w M enc p o (la + (op.ops.length + 6)) e offs dst room
      (fun ρ => tA ρ + (op.ops.length + 6)) := by
  have := Compose.ExprOK.unary e a offs dst room o la tA (unFin op dst) hroom hA hfin hfits
    (fun ρ hb c hP hE ha =>
      (unFin_spec op hb dst (e.eval ρ) c (fun k hk => (pre_fits hP).1 k (by omega))
        (fun y => (hval ρ hb _ _ _ hE (fits_one hP) ha y).1)
        (fun y => (hval ρ hb _ _ _ hE (fits_one hP) ha y).2)).1)
    (fun ρ hb c hP hE ha =>
      (unFin_spec op hb dst (e.eval ρ) c (fun k hk => (pre_fits hP).1 k (by omega))
        (fun y => (hval ρ hb _ _ _ hE (fits_one hP) ha y).1)
        (fun y => (hval ρ hb _ _ _ hE (fits_one hP) ha y).2)).2)
  simpa using this

/-- **Constant template.** Time `4`. -/
theorem ExprOK_const {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (k : Nat) (offs : Slots)
    (dst room o : Nat) (hroom : 1 ≤ room) (hfin : BlockAt p o (constFin k dst))
    (hval : ∀ (ρ : Env Γ), exprFitsW w enc e ρ → Fits w 1 → Fits w k ∧
      ∀ hb hp mem, Repr w enc hb hp mem t (e.eval ρ) k) :
    ExprOK w M enc p o 4 e offs dst room (fun _ => 4) :=
  Compose.ExprOK.leaf e offs dst room o (constFin k dst) hroom hfin
    (fun ρ hb c hP hE => (constFin_spec k hb dst (e.eval ρ) c (hval ρ hE (fits_one hP)).1
      ((pre_fits hP).1 0 (by omega)) ((hval ρ hE (fits_one hP)).2 hb)).1)
    (fun ρ hb c hP hE => (constFin_spec k hb dst (e.eval ρ) c (hval ρ hE (fits_one hP)).1
      ((pre_fits hP).1 0 (by omega)) ((hval ρ hE (fits_one hP)).2 hb)).2)

end Generic

/-! ## 5. Register operations for the scalar constructors -/

section Ops

variable (w : Nat)

/-- `(y - x) / (y - x)` is the `x < y` indicator. -/
theorem sub_div_self (x y : Nat) : (y - x) / (y - x) = if x < y then 1 else 0 := by
  split
  · exact Nat.div_self (by omega)
  · rw [show y - x = 0 by omega]

/-- `r2 := r2 + r3`. -/
@[expose] def addOp : RegOp w (fun x y => Fits w (x + y)) (· + ·) where
  ops := [.bin .add r2 r2 r3]
  safe c h := by simpa [SafeAll, Safe, RAMBinOp.eval] using h
  val c := by simp [exec, RAMData.set, RAMBinOp.eval]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

/-- `r2 := r2 - r3` (truncated). -/
@[expose] def subOp : RegOp w (fun x _ => Fits w x) (· - ·) where
  ops := [.bin .sub r2 r2 r3]
  safe c h := by
    simp only [SafeAll, Safe, RAMBinOp.eval, and_true]; unfold Fits at h ⊢; omega
  val c := by simp [exec, RAMData.set, RAMBinOp.eval]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

/-- `r2 := k * r2`. -/
@[expose] def mulKOp (k : Nat) : RegOp w (fun x _ => Fits w k ∧ Fits w (k * x)) (fun x _ => k * x) where
  ops := [.const r3 k, .bin .mul r2 r3 r2]
  safe c h := by simpa [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval] using h
  val c := by simp [exec, RAMData.set, RAMBinOp.eval]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

/-- `r2 := r2 / k`. -/
@[expose] def divKOp (k : Nat) : RegOp w (fun x _ => Fits w k ∧ Fits w x) (fun x _ => x / k) where
  ops := [.const r3 k, .bin .div r2 r2 r3]
  safe c h := by
    simp only [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, Function.update_self,
      Function.update_of_ne ne_r2_r3, and_true]
    unfold Fits at h ⊢; exact ⟨h.1, lt_of_le_of_lt (Nat.div_le_self _ _) h.2⟩
  val c := by simp [exec, RAMData.set, RAMBinOp.eval]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

/-- `r2 := r2 % k`. -/
@[expose] def modKOp (k : Nat) : RegOp w (fun x _ => Fits w k ∧ Fits w x) (fun x _ => x % k) where
  ops := [.const r3 k, .bin .mod r2 r2 r3]
  safe c h := by
    simp only [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, Function.update_self,
      Function.update_of_ne ne_r2_r3, and_true]
    unfold Fits at h ⊢; exact ⟨h.1, lt_of_le_of_lt (Nat.mod_le _ _) h.2⟩
  val c := by simp [exec, RAMData.set, RAMBinOp.eval]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

/-- `r3 := r3 - r2; r2 := r3 / r3` — the `r2 < r3` indicator. -/
@[expose] def ltOp : RegOp w (fun _ y => Fits w y ∧ Fits w 1) (fun x y => if x < y then 1 else 0) where
  ops := [.bin .sub r3 r3 r2, .bin .div r2 r3 r3]
  safe c h := by
    simp only [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, Function.update_self, and_true,
      sub_div_self]
    unfold Fits at h ⊢; refine ⟨by omega, by split <;> omega⟩
  val c := by simp [exec, RAMData.set, RAMBinOp.eval, sub_div_self]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

/-- `r5 := (r2 - r3) + (r3 - r2); r5 := r5 / r5; r2 := 1 - r5` — the `r2 = r3` indicator. -/
@[expose] def eqOp : RegOp w (fun x y => Fits w x ∧ Fits w y ∧ Fits w 1)
    (fun x y => if x = y then 1 else 0) where
  ops := [.bin .sub r5 r2 r3, .bin .sub r3 r3 r2, .bin .add r5 r5 r3, .bin .div r5 r5 r5,
    .const r2 1, .bin .sub r2 r2 r5]
  safe c h := by
    simp only [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, Function.update_self, and_true,
      Function.update_of_ne ne_r3_r5, Function.update_of_ne ne_r5_r3, Function.update_of_ne ne_r5_r2,
      Function.update_of_ne ne_r2_r5]
    have hd := sub_div_self 0 (c.data.regs r2 - c.data.regs r3 + (c.data.regs r3 - c.data.regs r2))
    simp only [Nat.sub_zero] at hd
    rw [hd]
    unfold Fits at h ⊢; refine ⟨by omega, by omega, by omega, by split <;> omega, h.2.2, by omega⟩
  val c := by
    simp only [execs, exec, RAMData.set, RAMBinOp.eval, Function.update_self,
      Function.update_of_ne ne_r3_r5, Function.update_of_ne ne_r2_r5,
      Function.update_of_ne ne_r5_r3, Function.update_of_ne ne_r5_r2]
    have hd := sub_div_self 0 (c.data.regs r2 - c.data.regs r3 + (c.data.regs r3 - c.data.regs r2))
    simp only [Nat.sub_zero] at hd
    rw [hd]; split <;> split <;> omega
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

/-- `r3 := 1; r2 := r3 - r2` — boolean negation. -/
@[expose] def notOp : RegOp w (fun _ _ => Fits w 1) (fun x _ => 1 - x) where
  ops := [.const r3 1, .bin .sub r2 r3 r2]
  safe c h := by
    simp only [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, Function.update_self, and_true,
      Function.update_of_ne ne_r2_r3]
    unfold Fits at h ⊢; omega
  val c := by simp [exec, RAMData.set, RAMBinOp.eval]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

/-- `r2 := r2 * r3` — boolean conjunction on `0/1` words. -/
@[expose] def andOp : RegOp w (fun x y => Fits w (x * y)) (· * ·) where
  ops := [.bin .mul r2 r2 r3]
  safe c h := by simpa [SafeAll, Safe, RAMBinOp.eval] using h
  val c := by simp [exec, RAMData.set, RAMBinOp.eval]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

end Ops

/-! ## 6. Scalar constructor templates

Children of a binary node are evaluated into `dst + 1`, `dst + 2`; of a unary node into `dst + 1`.
Overheads (instructions = steps): `add/sub/and` `10`, `mulK/divK/modK` `8`, `lt` `11`, `eqN` `15`,
`not` `8`, leaves (`unit/bool/nat/none`) `4`. -/

section Instances

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {p : RAMProgram numRegs} {Γ : List (Ty S)}

theorem ExprOK_add (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (addOp w) dst)) :
    ExprOK w M enc p o (la + lb + 10) (Expr.add a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 10) :=
  ExprOK_bin (Expr.add a b) a b (addOp w) offs dst room o la lb tA tB hroom hA hB hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact ⟨h.1, h.2.1⟩)
    (fun ρ hb hp mem x y hE _ ha hb' => by
      simp only [exprFitsW, Expr.eval, Interface.Repr] at hE ha hb' ⊢
      obtain ⟨rfl, -⟩ := ha; obtain ⟨rfl, -⟩ := hb'
      exact ⟨hE.2.2, fun _ _ => ⟨rfl, hE.2.2⟩⟩)

theorem ExprOK_sub (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (subOp w) dst)) :
    ExprOK w M enc p o (la + lb + 10) (Expr.sub a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 10) :=
  ExprOK_bin (Expr.sub a b) a b (subOp w) offs dst room o la lb tA tB hroom hA hB hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact ⟨h.1, h.2⟩)
    (fun ρ hb hp mem x y hE _ ha hb' => by
      simp only [exprFitsW, Expr.eval, Interface.Repr] at hE ha hb' ⊢
      obtain ⟨rfl, hx⟩ := ha; obtain ⟨rfl, -⟩ := hb'
      refine ⟨hx, fun _ _ => ⟨rfl, ?_⟩⟩
      unfold Fits at hx ⊢; omega)

theorem ExprOK_and (a b : Expr O Γ .bool) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (andOp w) dst)) :
    ExprOK w M enc p o (la + lb + 10) (Expr.and a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 10) :=
  ExprOK_bin (Expr.and a b) a b (andOp w) offs dst room o la lb tA tB hroom hA hB hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact ⟨h.1, h.2⟩)
    (fun ρ hb hp mem x y _ h1 ha hb' => by
      simp only [Expr.eval, Interface.Repr] at ha hb' ⊢
      subst ha hb'
      unfold Fits at h1 ⊢
      by_cases hx : a.eval ρ = true <;> by_cases hy : b.eval ρ = true <;> simp [hx, hy]
      all_goals (rintro rfl; simp at h1))

theorem ExprOK_lt (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (ltOp w) dst)) :
    ExprOK w M enc p o (la + lb + 11) (Expr.lt a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 11) :=
  ExprOK_bin (Expr.lt a b) a b (ltOp w) offs dst room o la lb tA tB hroom hA hB hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact ⟨h.1, h.2⟩)
    (fun ρ hb hp mem x y _ h1 ha hb' => by
      simp only [Expr.eval, Interface.Repr] at ha hb' ⊢
      obtain ⟨rfl, -⟩ := ha; obtain ⟨rfl, hy⟩ := hb'
      exact ⟨⟨hy, h1⟩, fun _ _ => by simp⟩)

theorem ExprOK_eqN (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (eqOp w) dst)) :
    ExprOK w M enc p o (la + lb + 15) (Expr.eqN a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 15) :=
  ExprOK_bin (Expr.eqN a b) a b (eqOp w) offs dst room o la lb tA tB hroom hA hB hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact ⟨h.1, h.2⟩)
    (fun ρ hb hp mem x y _ h1 ha hb' => by
      simp only [Expr.eval, Interface.Repr] at ha hb' ⊢
      obtain ⟨rfl, hx⟩ := ha; obtain ⟨rfl, hy⟩ := hb'
      exact ⟨⟨hx, hy, h1⟩, fun _ _ => by simp⟩)

theorem ExprOK_mulK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (mulKOp w k) dst)) :
    ExprOK w M enc p o (la + 8) (Expr.mulK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ExprOK_un (Expr.mulK k a) a (mulKOp w k) offs dst room o la tA hroom hA hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact h.2.1)
    (fun ρ hb hp mem x hE _ ha y => by
      simp only [exprFitsW, Expr.eval, Interface.Repr] at hE ha ⊢
      obtain ⟨rfl, -⟩ := ha
      exact ⟨⟨hE.1, hE.2.2⟩, fun _ _ => ⟨rfl, hE.2.2⟩⟩)

theorem ExprOK_divK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (divKOp w k) dst)) :
    ExprOK w M enc p o (la + 8) (Expr.divK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ExprOK_un (Expr.divK k a) a (divKOp w k) offs dst room o la tA hroom hA hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact h.2)
    (fun ρ hb hp mem x hE _ ha y => by
      simp only [exprFitsW, Expr.eval, Interface.Repr] at hE ha ⊢
      obtain ⟨rfl, hx⟩ := ha
      refine ⟨⟨hE.1, hx⟩, fun _ _ => ⟨rfl, ?_⟩⟩
      unfold Fits at hx ⊢; exact lt_of_le_of_lt (Nat.div_le_self _ _) hx)

theorem ExprOK_modK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (modKOp w k) dst)) :
    ExprOK w M enc p o (la + 8) (Expr.modK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ExprOK_un (Expr.modK k a) a (modKOp w k) offs dst room o la tA hroom hA hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact h.2)
    (fun ρ hb hp mem x hE _ ha y => by
      simp only [exprFitsW, Expr.eval, Interface.Repr] at hE ha ⊢
      obtain ⟨rfl, hx⟩ := ha
      refine ⟨⟨hE.1, hx⟩, fun _ _ => ⟨rfl, ?_⟩⟩
      unfold Fits at hx ⊢; exact lt_of_le_of_lt (Nat.mod_le _ _) hx)

theorem ExprOK_not (a : Expr O Γ .bool) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (notOp w) dst)) :
    ExprOK w M enc p o (la + 8) (Expr.not a) offs dst room (fun ρ => tA ρ + 8) :=
  ExprOK_un (Expr.not a) a (notOp w) offs dst room o la tA hroom hA hfin
    (fun ρ h => by simp only [exprFitsW] at h; exact h)
    (fun ρ hb hp mem x _ h1 ha y => by
      simp only [Expr.eval, Interface.Repr] at ha ⊢
      subst ha
      exact ⟨h1, fun _ _ => by by_cases hx : a.eval ρ = true <;> simp [hx]⟩)

theorem ExprOK_unit (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin 0 dst)) :
    ExprOK w M enc p o 4 (Expr.unit : Expr O Γ .unit) offs dst room (fun _ => 4) :=
  ExprOK_const _ 0 offs dst room o hroom hfin
    (fun ρ _ h1 => ⟨by unfold Fits at h1 ⊢; omega, fun _ _ _ => by simp [Interface.Repr]⟩)

theorem ExprOK_none {t : Ty S} (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin 0 dst)) :
    ExprOK w M enc p o 4 (Expr.none : Expr O Γ (.opt t)) offs dst room (fun _ => 4) :=
  ExprOK_const _ 0 offs dst room o hroom hfin
    (fun ρ _ h1 => ⟨by unfold Fits at h1 ⊢; omega, fun _ _ _ => by simp [Expr.eval, Interface.Repr]⟩)

theorem ExprOK_bool (b : Bool) (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin (if b then 1 else 0) dst)) :
    ExprOK w M enc p o 4 (Expr.bool b : Expr O Γ .bool) offs dst room (fun _ => 4) :=
  ExprOK_const _ _ offs dst room o hroom hfin
    (fun ρ _ h1 => ⟨by unfold Fits at h1 ⊢; split <;> omega, fun _ _ _ => by cases b <;> rfl⟩)

theorem ExprOK_nat (n : Nat) (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin n dst)) :
    ExprOK w M enc p o 4 (Expr.nat n : Expr O Γ .nat) offs dst room (fun _ => 4) :=
  ExprOK_const _ _ offs dst room o hroom hfin
    (fun ρ hE _ => by
      simp only [exprFitsW] at hE
      exact ⟨hE, fun _ _ _ => by simp [Expr.eval, Interface.Repr, hE]⟩)

end Instances

/-! ## 7. Two-cell boxes (`pair`, `inl`, `inr`, `some`) -/

/-- A word source for a box field: a frame slot or a constant. -/
inductive Src
  | slot (k : Nat)
  | const (v : Nat)

/-- Load the source into `r2`. -/
@[expose] def Src.code : Src → List (RAMInstr numRegs)
  | .slot k => loadSlot r2 r4 k
  | .const v => constR r2 v

/-- The source's word in configuration `c`. -/
@[expose] def Src.val (c : RAMCfg numRegs) : Src → Nat
  | .slot k => c.data.mem (c.data.regs regFp + k)
  | .const v => v

/-- Side conditions for loading the source: word-sized operands, slot below `hp`. -/
@[expose] def Src.ok (w : Nat) (c : RAMCfg numRegs) : Src → Prop
  | .slot k => Fits w k ∧ Fits w (c.data.regs regFp + k) ∧ c.data.regs regFp + k < c.data.regs regHp
  | .const v => Fits w v

/-- `r5 := alloc 2; mem[r5] := s0; mem[r5 + 1] := s1`. -/
@[expose] def box2 (s0 s1 : Src) : List (RAMInstr numRegs) :=
  alloc r5 r4 2 ++ s0.code ++ storeOff r5 r2 r4 0 ++ s1.code ++ storeOff r5 r2 r4 1

theorem box2_facts {w : Nat} (s0 s1 : Src) (c : RAMCfg numRegs) (h0 : s0.ok w c) (h1 : s1.ok w c)
    (hf : Fits w (c.data.regs regHp + 2)) :
    SafeAll w (box2 s0 s1) c ∧
    (execs (box2 s0 s1) c).data.regs regFp = c.data.regs regFp ∧
    (execs (box2 s0 s1) c).data.regs regHp = c.data.regs regHp + 2 ∧
    (execs (box2 s0 s1) c).data.regs r5 = c.data.regs regHp ∧
    (execs (box2 s0 s1) c).data.mem = Function.update (Function.update c.data.mem
      (c.data.regs regHp) (s0.val c)) (c.data.regs regHp + 1) (s1.val c) := by
  have f0 : Fits w 0 := by unfold Fits at hf ⊢; omega
  have f1 : Fits w 1 := by unfold Fits at hf ⊢; omega
  have f2 : Fits w 2 := by unfold Fits at hf ⊢; omega
  have fh : Fits w (c.data.regs regHp) := by unfold Fits at hf ⊢; omega
  have fh1 : Fits w (c.data.regs regHp + 1) := by unfold Fits at hf ⊢; omega
  cases s0 <;> cases s1 <;> simp only [Src.ok, Src.val] at h0 h1 ⊢ <;>
    simp [box2, Src.code, alloc, loadSlot, constR, storeOff, SafeAll, Safe, exec, RAMData.set,
      RAMBinOp.eval, Function.update_apply, f0, f1, f2, fh, fh1, hf, h0, h1] <;>
    (split <;> first | rfl | omega)

@[simp] theorem Src.slot_code_length (k : Nat) : (Src.slot k).code.length = 3 := rfl
@[simp] theorem Src.const_code_length (v : Nat) : (Src.const v).code.length = 1 := rfl

@[simp] theorem box2_length (s0 s1 : Src) :
    (box2 s0 s1).length = s0.code.length + s1.code.length + 9 := by
  simp [box2]; omega

/-- Box finisher: `box2 s0 s1; slot dst := r5`. -/
@[expose] def boxFin (s0 s1 : Src) (dst : Nat) : List (RAMInstr numRegs) :=
  box2 s0 s1 ++ storeSlot r5 r4 dst

@[simp] theorem boxFin_length (s0 s1 : Src) (dst : Nat) :
    (boxFin s0 s1 dst).length = s0.code.length + s1.code.length + 12 := by
  simp [boxFin]

theorem boxFin_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (s0 s1 : Src) (hb dst : Nat) (v : t.denote) (c : RAMCfg numRegs) (h0 : s0.ok w c)
    (h1 : s1.ok w c) (hf : Fits w (c.data.regs regHp + 2))
    (hfd : Fits w dst) (hfa : Fits w (c.data.regs regFp + dst))
    (hrepr : Repr w enc hb (c.data.regs regHp + 2)
      (Function.update (Function.update (Function.update c.data.mem (c.data.regs regHp) (s0.val c))
        (c.data.regs regHp + 1) (s1.val c)) (c.data.regs regFp + dst) (c.data.regs regHp))
      t v (c.data.regs regHp)) :
    SafeAll w (boxFin s0 s1 dst) c ∧ FinPost w enc t hb dst (boxFin s0 s1 dst).length v c
      (execs (boxFin s0 s1 dst) c) := by
  obtain ⟨hs, hfp, hhp, h5, hm⟩ := box2_facts s0 s1 c h0 h1 hf
  have hl : 2 ≤ (box2 s0 s1).length := by simp
  exact storeFin (enc := enc) (t := t) (box2 s0 s1) r5 (by decide) hb dst v c hs hfd hfa hfp
    (by omega) (by omega)
    (fun a ha => by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (by rw [hhp, hm, h5]; exact hrepr)

/-- Three writes, two of them fresh (`≥ hp`) and one below `hb`, keep the heap window. -/
theorem agree3 {hb hp q x y z : Nat} {mem : Nat → Nat} (hq : q < hb) :
    AgreeOn hb hp mem (Function.update (Function.update (Function.update mem hp x) (hp + 1) y) q z) :=
  fun a h1 h2 => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

theorem upd3_hp {hp q x y z : Nat} {mem : Nat → Nat} (hq : q < hp) :
    Function.update (Function.update (Function.update mem hp x) (hp + 1) y) q z hp = x := by
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]

theorem upd3_hp1 {hp q x y z : Nat} {mem : Nat → Nat} (hq : q < hp) :
    Function.update (Function.update (Function.update mem hp x) (hp + 1) y) q z (hp + 1) = y := by
  rw [Function.update_of_ne (by omega), Function.update_self]

/-- Projection finisher: `r5 := slot (dst+1); r2 := mem[r5 + i]; slot dst := r2`. -/
@[expose] def projFin (i dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 i ++ storeSlot r2 r4 dst

@[simp] theorem projFin_length (i dst : Nat) : (projFin i dst).length = 9 := rfl

theorem projFin_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (i hb dst : Nat) (v : t.denote) (c : RAMCfg numRegs)
    (hf : ∀ k, k < 2 → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k))) (hi : Fits w i)
    (hfx : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + i))
    (hw : c.data.regs regFp + dst < hb)
    (hr : Repr w enc hb (c.data.regs regHp) c.data.mem t v
      (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i))) :
    SafeAll w (projFin i dst) c ∧ FinPost w enc t hb dst (projFin i dst).length v c
      (execs (projFin i dst) c) := by
  have h4 : r4 ≠ regFp := by decide
  set c1 := execs (loadSlot r5 r4 (dst + 1)) c with hc1
  have r1 := loadSlot_regs (c := c) r5 r4 (dst + 1) h4
  have m1 := loadSlot_mem (c := c) r5 r4 (dst + 1)
  rw [← hc1] at r1 m1
  set c2 := execs (loadOff r2 r5 r4 i) c1 with hc2
  have r2' := loadOff_regs (c := c1) r2 r5 r4 i (by decide)
  have m2 := loadOff_mem (c := c1) r2 r5 r4 i
  rw [← hc2] at r2' m2
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by rw [r1]; simp
  have hp1 : c1.data.regs regHp = c.data.regs regHp := by rw [r1]; simp
  have v5 : c1.data.regs r5 = c.data.mem (c.data.regs regFp + (dst + 1)) := by rw [r1]; simp
  have fp2 : c2.data.regs regFp = c.data.regs regFp := by rw [r2']; simp [fp1]
  have hp2 : c2.data.regs regHp = c.data.regs regHp := by rw [r2']; simp [hp1]
  have v2 : c2.data.regs r2 = c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i) := by
    rw [r2']; simp [v5, m1]
  have hs : SafeAll w (loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 i) c := by
    rw [safeAll_append]
    refine ⟨loadSlot_safe w c r5 r4 (dst + 1) (hf 1 (by omega)).1 (hf 1 (by omega)).2 h4, ?_⟩
    rw [← hc1]; exact loadOff_safe w c1 r2 r5 r4 i hi (by rw [v5]; exact hfx) (by decide)
  have ex : execs (loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 i) c = c2 := by
    rw [execs_append]
  exact storeFin (enc := enc) (t := t) (loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 i) r2
    (by decide) hb dst v c hs (hf 0 (by omega)).1 (by simpa using (hf 0 (by omega)).2)
    (by rw [ex, fp2]) (by rw [ex, hp2]) (by rw [ex, hp2]; omega) (fun a _ => by rw [ex, m2, m1])
    (by rw [ex, hp2, m2, m1, v2]; exact Repr_update w enc (Or.inl hw) _ _ _ hr)

/-- Copy finisher: `r2 := slot k; slot dst := r2`. -/
@[expose] def copyFin (k dst : Nat) : List (RAMInstr numRegs) := loadSlot r2 r4 k ++ storeSlot r2 r4 dst

@[simp] theorem copyFin_length (k dst : Nat) : (copyFin k dst).length = 6 := rfl

theorem copyFin_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (k hb dst : Nat) (v : t.denote) (c : RAMCfg numRegs) (hk : Fits w k)
    (hfk : Fits w (c.data.regs regFp + k)) (hfd : Fits w dst) (hfa : Fits w (c.data.regs regFp + dst))
    (hw : c.data.regs regFp + dst < hb)
    (hr : Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.mem (c.data.regs regFp + k))) :
    SafeAll w (copyFin k dst) c ∧ FinPost w enc t hb dst (copyFin k dst).length v c
      (execs (copyFin k dst) c) := by
  have h4 : r4 ≠ regFp := by decide
  have r1 := loadSlot_regs (c := c) r2 r4 k h4
  have m1 := loadSlot_mem (c := c) r2 r4 k
  exact storeFin (enc := enc) (t := t) (loadSlot r2 r4 k) r2 (by decide) hb dst v c
    (loadSlot_safe w c r2 r4 k hk hfk h4) hfd hfa (by rw [r1]; simp) (by rw [r1]; simp)
    (by rw [r1]; simp) (fun a _ => by rw [m1])
    (by rw [r1, m1]; simpa using Repr_update w enc (Or.inl hw) _ _ _ hr)

/-- Frame slot of a de Bruijn variable. -/
@[expose] def varSlot : {Γ : List (Ty S)} → {t : Ty S} → Slots → Var Γ t → Nat
  | _, _, o :: _, .zero => o
  | _, _, _ :: offs, .succ v => varSlot offs v
  | _, _, [], _ => 0

theorem varSlot_repr {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {hb hp : Nat}
    {mem : Nat → Nat} {fp : Nat} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : Var Γ t) (offs : Slots),
      FrameRepr w enc hb hp mem fp ρ offs →
      varSlot offs v ∈ offs ∧ Repr w enc hb hp mem t (ρ.get v) (mem (fp + varSlot offs v))
  | _, _, .cons _ _, .zero, _ :: _, h => ⟨by simp [varSlot], h.1⟩
  | _, _, .cons _ ρ, .succ v, _ :: offs, h =>
      have ih := varSlot_repr ρ v offs h.2
      ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
  | _, _, .cons _ _, _, [], h => by simp [FrameRepr] at h

/-! ## 8. Variable, projection and box templates

Overheads: `var` `6`, `fst/snd` `9`, `pair` `18`, `inl/inr/some` `16`. -/

section Structs

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {p : RAMProgram numRegs} {Γ : List (Ty S)}

theorem ExprOK_var {t : Ty S} (v : Var Γ t) (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (copyFin (varSlot offs v) dst)) :
    ExprOK w M enc p o 6 (Expr.var v : Expr O Γ t) offs dst room (fun _ => 6) := by
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (copyFin (varSlot offs v) dst).length c →
      SafeAll w (copyFin (varSlot offs v) dst) c ∧
      FinPost w enc t hb dst (copyFin (varSlot offs v) dst).length ((Expr.var v : Expr O Γ t).eval ρ)
        c (execs (copyFin (varSlot offs v) dst) c) := by
    intro ρ hb c hP
    have hpf := pre_fits hP
    obtain ⟨hF, hoffs, -, hw, hbh, -, -⟩ := hP
    obtain ⟨hmem, hr⟩ := varSlot_repr ρ v offs hF
    have hk := hoffs _ hmem
    have h0 := (hpf.1 0 (by omega))
    have fh := hpf.2.1 0 (Nat.zero_le _)
    exact copyFin_spec (varSlot offs v) hb dst _ c
      (by unfold Fits at fh ⊢; omega) (by unfold Fits at fh ⊢; omega) h0.1 (by simpa using h0.2)
      (by omega) hr
  exact Compose.ExprOK.leaf (Expr.var v) offs dst room o (copyFin (varSlot offs v) dst) hroom hfin
    (fun ρ hb c hP _ => (key ρ hb c hP).1) (fun ρ hb c hP _ => (key ρ hb c hP).2)

theorem ExprOK_proj {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (i : Nat) (hi : i < 2)
    (offs : Slots) (dst room o la : Nat) (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (projFin i dst))
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hval : ∀ (ρ : Env Γ) hb hp mem x, Repr w enc hb hp mem ta (a.eval ρ) x →
      hb ≤ x ∧ x + 2 ≤ hp ∧ Repr w enc hb hp mem t (e.eval ρ) (mem (x + i))) :
    ExprOK w M enc p o (la + 9) e offs dst room (fun ρ => tA ρ + 9) := by
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (projFin i dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (projFin i dst) c ∧
      FinPost w enc t hb dst (projFin i dst).length (e.eval ρ) c (execs (projFin i dst) c) := by
    intro ρ hb c hP ha
    have hpf := pre_fits hP
    obtain ⟨hx1, hx2, hr⟩ := hval ρ hb _ _ _ ha
    have fh := hpf.2.1 0 (Nat.zero_le _)
    exact projFin_spec i hb dst _ c (fun k hk => hpf.1 k (by omega))
      (by unfold Fits at fh ⊢; omega) (by unfold Fits at fh ⊢; omega) (by omega) hr
  have := Compose.ExprOK.unary e a offs dst room o la tA (projFin i dst) hroom hA hfin hfits
    (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)
  simpa using this

theorem ExprOK_fst {t u : Ty S} (a : Expr O Γ (.prod t u)) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (projFin 0 dst)) :
    ExprOK w M enc p o (la + 9) (Expr.fst a) offs dst room (fun ρ => tA ρ + 9) :=
  ExprOK_proj (Expr.fst a) a 0 (by omega) offs dst room o la tA hroom hA hfin
    (fun ρ h => by simpa only [exprFitsW] using h)
    (fun ρ hb hp mem x ha => by
      simp only [Interface.Repr] at ha
      exact ⟨ha.2.1, ha.2.2.1, by simpa [Expr.eval] using ha.2.2.2.1⟩)

theorem ExprOK_snd {t u : Ty S} (a : Expr O Γ (.prod t u)) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (projFin 1 dst)) :
    ExprOK w M enc p o (la + 9) (Expr.snd a) offs dst room (fun ρ => tA ρ + 9) :=
  ExprOK_proj (Expr.snd a) a 1 (by omega) offs dst room o la tA hroom hA hfin
    (fun ρ h => by simpa only [exprFitsW] using h)
    (fun ρ hb hp mem x ha => by
      simp only [Interface.Repr] at ha
      exact ⟨ha.2.1, ha.2.2.1, by simpa [Expr.eval] using ha.2.2.2.2⟩)

/-- Frame facts for box finishers. -/
theorem box_pre {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat} {c : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c) (hh : 2 ≤ head) (hr : 1 ≤ room) :
    Fits w (c.data.regs regHp + 2) ∧ (∀ k, k < room → (Src.slot (dst + k)).ok w c) ∧
    (∀ v, Fits w v → (Src.const v).ok w c) ∧ Fits w dst ∧ Fits w (c.data.regs regFp + dst) ∧
    c.data.regs regFp + dst < hb ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w 1 := by
  have hpf := pre_fits h
  obtain ⟨hk, hj, hb0, hw, hbh⟩ := hpf
  have h0 := hk 0 (by omega)
  refine ⟨hj 2 hh, fun k hk' => ⟨(hk k hk').1, (hk k hk').2, by omega⟩, fun v hv => hv, h0.1,
    by simpa using h0.2, by omega, hb0, hbh, fits_one h⟩

theorem ExprOK_pair {t u : Ty S} (a : Expr O Γ t) (b : Expr O Γ u) (offs : Slots)
    (dst room o la lb : Nat) (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst)) :
    ExprOK w M enc p o (la + lb + 18) (Expr.pair a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 18) := by
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem t (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      Repr w enc hb (c.data.regs regHp) c.data.mem u (b.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 2))) →
      SafeAll w (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) c ∧
      FinPost w enc (.prod t u) hb dst (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst).length
        ((Expr.pair a b).eval ρ) c (execs (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) c) := by
    intro ρ hb c hP ha hb'
    obtain ⟨hf, hs, -, hfd, hfa, hw, hb0, hbh, -⟩ := box_pre hP (by simp) (by omega)
    refine boxFin_spec _ _ hb dst _ c (hs 1 (by omega)) (hs 2 (by omega)) hf hfd hfa ?_
    simp only [Interface.Repr, Expr.eval, Src.val]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · rw [upd3_hp (by omega)]
      exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ ha
    · rw [upd3_hp1 (by omega)]
      exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ hb'
  have := Compose.ExprOK.binary (Expr.pair a b) a b offs dst room o la lb tA tB
    (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) hroom hA hB hfin
    (fun ρ h => by simpa only [exprFitsW] using h)
    (fun ρ hb c hP _ ha hb' => (key ρ hb c hP ha hb').1)
    (fun ρ hb c hP _ ha hb' => (key ρ hb c hP ha hb').2)
  simpa using this

theorem ExprOK_inl {t u : Ty S} (a : Expr O Γ t) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.const 0) (.slot (dst + 1)) dst)) :
    ExprOK w M enc p o (la + 16) (Expr.inl a : Expr O Γ (.sum t u)) offs dst room
      (fun ρ => tA ρ + 16) := by
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (boxFin (.const 0) (.slot (dst + 1)) dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem t (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (boxFin (.const 0) (.slot (dst + 1)) dst) c ∧
      FinPost w enc (.sum t u) hb dst (boxFin (.const 0) (.slot (dst + 1)) dst).length
        ((Expr.inl a : Expr O Γ (.sum t u)).eval ρ) c
        (execs (boxFin (.const 0) (.slot (dst + 1)) dst) c) := by
    intro ρ hb c hP ha
    obtain ⟨hf, hs, hc, hfd, hfa, hw, hb0, hbh, h1⟩ := box_pre hP (by simp) (by omega)
    refine boxFin_spec _ _ hb dst _ c (hc 0 (by unfold Fits at h1 ⊢; omega)) (hs 1 (by omega)) hf
      hfd hfa ?_
    simp only [Interface.Repr, Expr.eval, Src.val]
    refine ⟨by omega, by omega, by omega, upd3_hp (by omega), ?_⟩
    rw [upd3_hp1 (by omega)]
    exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ ha
  have := Compose.ExprOK.unary (Expr.inl a : Expr O Γ (.sum t u)) a offs dst room o la tA
    (boxFin (.const 0) (.slot (dst + 1)) dst) hroom hA hfin
    (fun ρ h => by simpa only [exprFitsW] using h)
    (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)
  simpa using this

theorem ExprOK_inr {t u : Ty S} (a : Expr O Γ u) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.const 1) (.slot (dst + 1)) dst)) :
    ExprOK w M enc p o (la + 16) (Expr.inr a : Expr O Γ (.sum t u)) offs dst room
      (fun ρ => tA ρ + 16) := by
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (boxFin (.const 1) (.slot (dst + 1)) dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem u (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (boxFin (.const 1) (.slot (dst + 1)) dst) c ∧
      FinPost w enc (.sum t u) hb dst (boxFin (.const 1) (.slot (dst + 1)) dst).length
        ((Expr.inr a : Expr O Γ (.sum t u)).eval ρ) c
        (execs (boxFin (.const 1) (.slot (dst + 1)) dst) c) := by
    intro ρ hb c hP ha
    obtain ⟨hf, hs, hc, hfd, hfa, hw, hb0, hbh, h1⟩ := box_pre hP (by simp) (by omega)
    refine boxFin_spec _ _ hb dst _ c (hc 1 h1) (hs 1 (by omega)) hf hfd hfa ?_
    simp only [Interface.Repr, Expr.eval, Src.val]
    refine ⟨by omega, by omega, by omega, upd3_hp (by omega), ?_⟩
    rw [upd3_hp1 (by omega)]
    exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ ha
  have := Compose.ExprOK.unary (Expr.inr a : Expr O Γ (.sum t u)) a offs dst room o la tA
    (boxFin (.const 1) (.slot (dst + 1)) dst) hroom hA hfin
    (fun ρ h => by simpa only [exprFitsW] using h)
    (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)
  simpa using this

theorem ExprOK_some {t : Ty S} (a : Expr O Γ t) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.slot (dst + 1)) (.const 0) dst)) :
    ExprOK w M enc p o (la + 16) (Expr.some a) offs dst room (fun ρ => tA ρ + 16) := by
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (boxFin (.slot (dst + 1)) (.const 0) dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem t (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (boxFin (.slot (dst + 1)) (.const 0) dst) c ∧
      FinPost w enc (.opt t) hb dst (boxFin (.slot (dst + 1)) (.const 0) dst).length
        ((Expr.some a).eval ρ) c (execs (boxFin (.slot (dst + 1)) (.const 0) dst) c) := by
    intro ρ hb c hP ha
    obtain ⟨hf, hs, hc, hfd, hfa, hw, hb0, hbh, h1⟩ := box_pre hP (by simp) (by omega)
    refine boxFin_spec _ _ hb dst _ c (hs 1 (by omega)) (hc 0 (by unfold Fits at h1 ⊢; omega)) hf
      hfd hfa ?_
    simp only [Interface.Repr, Expr.eval, Src.val]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [upd3_hp (by omega)]
    exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ ha
  have := Compose.ExprOK.unary (Expr.some a) a offs dst room o la tA
    (boxFin (.slot (dst + 1)) (.const 0) dst) hroom hA hfin
    (fun ρ h => by simpa only [exprFitsW] using h)
    (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)
  simpa using this

end Structs

end Computational.Proofs.WordRAM.Compile.Templates.Scalar
