/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import

/-!
# Macro-free unary word templates (lane L1b)

Untrusted. Two straight-line `.op` finishers that never issue a macro call, with their `GenOK`
generators (stated for an arbitrary macro table `M`):

* **copy** (`copyCode`, 6 instructions): the result is represented by the operand's own word
  (`SameReprSpec`). Covers every op whose operand and result sorts share a bit encoding and whose
  semantics is the identity on encodings (widening, `List UInt8` ↔ `List (BitVec 8)`).
* **head** (`headCode`, `9 + ops` instructions): load the operand pointer, read its header word
  `mem[x]`, apply a register computation `g` (`RegOp`), store the result (`HeadSpec`). Covers the
  length of a byte-string blob, `(9n + 1 - 1) / 9`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.UnaryWord

open _root_.MainSecurity (RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append execs_append
  loadSlot storeSlot loadOff loadSlot_safe loadSlot_regs loadSlot_mem loadOff_safe loadOff_regs
  loadOff_mem Repr_update)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 RegOp copyFin copyFin_spec
  copyFin_length storeFin pre_fits)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)

variable {S : Sig}

/-! ## 1. Copy -/

/-- A representation-preserving op: any word representing the operand also represents the result
(same heap window, same memory). -/
structure SameReprSpec (enc : (b : S.Base) → S.den b → List Bool) {O : Ops S} (o : O.Op) :
    Prop where
  repr : ∀ (w hb hp : Nat) (mem : Nat → Nat) (v : (O.dom o).denote) (x : Nat),
    Repr w enc hb hp mem (O.dom o) v x → Repr w enc hb hp mem (O.cod o) (O.eval o v) x

/-- Copy code: the operand into `dst + 1`, then `slot dst := slot (dst + 1)`. -/
@[expose] def copyCode (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst _ => copyFin (dst + 1) dst)

theorem gen_copy {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (o : O.Op) (sp : SameReprSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (copyCode ga la) (la + 6) (max 2 (ra + 1)) (fun ρ => Xa ρ + 6)
      (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp [copyCode, codeUn, hlA], fun ρ => tA ρ + 6,
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [copyCode, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hblkF : BlockAt p (oP + la) (copyFin (dst + 1) dst) := hlA offs (dst + 1) oP ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (copyFin (dst + 1) dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem (O.dom o) (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (copyFin (dst + 1) dst) c ∧
      FinPost w enc (O.cod o) hb dst (copyFin (dst + 1) dst).length ((Expr.op o a).eval ρ) c
        (execs (copyFin (dst + 1) dst) c) := by
    intro ρ hb c hP ha
    have hpf := pre_fits hP
    have h0 := hpf.1 0 (by omega)
    have h1 := hpf.1 1 (by omega)
    simp only [Nat.add_zero] at h0
    exact copyFin_spec (dst + 1) hb dst _ c h1.1 h1.2 h0.1 h0.2 (by omega)
      (sp.repr w hb _ _ _ _ ha)
  have := Computational.Proofs.WordRAM.Compile.Compose.ExprOK.unary (Expr.op o a) a offs dst room
    oP la tA (copyFin (dst + 1) dst) (by omega) hAok hblkF (fun _ h => h.1)
    (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)
  simpa using this

/-! ## 2. Header word -/

/-- `slot dst := g (mem[slot (dst + 1)])` via a register computation (`r2 := g r2`). -/
@[expose] def headFin {w : Nat} {Q : Nat → Prop} {g : Nat → Nat}
    (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 0 ++ op.ops ++ storeSlot r2 r4 dst

@[simp] theorem headFin_length {w : Nat} {Q : Nat → Prop} {g : Nat → Nat}
    (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) (dst : Nat) :
    (headFin op dst).length = op.ops.length + 9 := by
  simp [headFin]; omega

theorem headFin_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {Q : Nat → Prop} {g : Nat → Nat} (op : RegOp w (fun x _ => Q x) (fun x _ => g x))
    (hb dst : Nat) (v : t.denote) (c : RAMCfg numRegs)
    (hf : ∀ k, k < 2 → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hfx : Fits w (c.data.mem (c.data.regs regFp + (dst + 1))))
    (hw : c.data.regs regFp + dst < hb)
    (hQ : Q (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))))
    (hr : Repr w enc hb (c.data.regs regHp) c.data.mem t v
      (g (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))))) :
    SafeAll w (headFin op dst) c ∧ FinPost w enc t hb dst (headFin op dst).length v c
      (execs (headFin op dst) c) := by
  have h4 : r4 ≠ regFp := by decide
  set c1 := execs (loadSlot r5 r4 (dst + 1)) c with hc1
  have r1 := loadSlot_regs (c := c) r5 r4 (dst + 1) h4
  have m1 := loadSlot_mem (c := c) r5 r4 (dst + 1)
  rw [← hc1] at r1 m1
  set c2 := execs (loadOff r2 r5 r4 0) c1 with hc2
  have r2' := loadOff_regs (c := c1) r2 r5 r4 0 (by decide)
  have m2 := loadOff_mem (c := c1) r2 r5 r4 0
  rw [← hc2] at r2' m2
  set c3 := execs op.ops c2 with hc3
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by rw [r1]; simp
  have hp1 : c1.data.regs regHp = c.data.regs regHp := by rw [r1]; simp
  have v5 : c1.data.regs r5 = c.data.mem (c.data.regs regFp + (dst + 1)) := by rw [r1]; simp
  have fp2 : c2.data.regs regFp = c.data.regs regFp := by rw [r2']; simp [fp1]
  have hp2 : c2.data.regs regHp = c.data.regs regHp := by rw [r2']; simp [hp1]
  have v2 : c2.data.regs r2 = c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))) := by
    rw [r2']; simp [v5, m1]
  have fp3 : c3.data.regs regFp = c.data.regs regFp := by rw [hc3, op.fp, fp2]
  have hp3 : c3.data.regs regHp = c.data.regs regHp := by rw [hc3, op.hp, hp2]
  have m3 : c3.data.mem = c.data.mem := by rw [hc3, op.mem, m2, m1]
  have v3 : c3.data.regs r2 = g (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))) := by
    rw [hc3, op.val, v2]
  have hz : Fits w 0 := by have := (hf 0 (by omega)).1; unfold Fits at this ⊢; omega
  have hs : SafeAll w (loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 0 ++ op.ops) c := by
    rw [safeAll_append, safeAll_append]
    refine ⟨⟨loadSlot_safe w c r5 r4 (dst + 1) (hf 1 (by omega)).1 (hf 1 (by omega)).2 h4, ?_⟩, ?_⟩
    · rw [← hc1]; exact loadOff_safe w c1 r2 r5 r4 0 hz (by rw [v5]; simpa using hfx) (by decide)
    · rw [execs_append, ← hc1, ← hc2]; exact op.safe c2 (by rw [v2]; exact hQ)
  have ex : execs (loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 0 ++ op.ops) c = c3 := by
    rw [execs_append, execs_append]
  have := storeFin (enc := enc) (t := t) (loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 0 ++ op.ops)
    r2 (by decide) hb dst v c hs (hf 0 (by omega)).1 (by simpa using (hf 0 (by omega)).2)
    (by rw [ex, fp3]) (by rw [ex, hp3]) (by rw [ex, hp3]; omega) (fun a _ => by rw [ex, m3])
    (by rw [ex, hp3, m3, v3]; exact Repr_update w enc (Or.inl hw) _ _ _ hr)
  exact this

/-- A header-word op: the operand's representing word `x` lies below `hp`, the header `mem[x]`
satisfies the register computation's side condition `Q`, and `g (mem[x])` represents the result. -/
structure HeadSpec (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) {O : Ops S} (o : O.Op)
    (Q : Nat → Prop) (g : Nat → Nat) : Prop where
  repr : ∀ (hb hp : Nat) (mem : Nat → Nat) (v : (O.dom o).denote) (x : Nat),
    Repr w enc hb hp mem (O.dom o) v x →
      x < hp ∧ Q (mem x) ∧ Repr w enc hb hp mem (O.cod o) (O.eval o v) (g (mem x))

/-- Header code: the operand into `dst + 1`, then `headFin`. -/
@[expose] def headCode {w : Nat} {Q : Nat → Prop} {g : Nat → Nat}
    (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst _ => headFin op dst)

theorem gen_head {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} {Q : Nat → Prop} {g : Nat → Nat}
    (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) (o : O.Op) (sp : HeadSpec w enc o Q g)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (headCode op ga la) (la + (op.ops.length + 9)) (max 2 (ra + 1))
      (fun ρ => Xa ρ + (op.ops.length + 9)) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp [headCode, codeUn, hlA], fun ρ => tA ρ + (op.ops.length + 9),
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [headCode, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hblkF : BlockAt p (oP + la) (headFin op dst) := hlA offs (dst + 1) oP ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (headFin op dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem (O.dom o) (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (headFin op dst) c ∧
      FinPost w enc (O.cod o) hb dst (headFin op dst).length ((Expr.op o a).eval ρ) c
        (execs (headFin op dst) c) := by
    intro ρ hb c hP ha
    have hpf := pre_fits hP
    obtain ⟨hxp, hQ, hr⟩ := sp.repr hb _ _ _ _ ha
    have fh := hpf.2.1 0 (Nat.zero_le _)
    exact headFin_spec op hb dst _ c (fun k hk => hpf.1 k (by omega))
      (by unfold Fits at fh ⊢; omega) (by omega) hQ hr
  have := Computational.Proofs.WordRAM.Compile.Compose.ExprOK.unary (Expr.op o a) a offs dst room
    oP la tA (headFin op dst) (by omega) hAok hblkF (fun _ h => h.1)
    (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)
  simpa using this

/-! ## 3. Byte-string length register op -/

/-- `r2 := (r2 - 1) / 9` (length of a `9n + 1`-bit byte-string blob). -/
@[expose] def lenOp {w : Nat} : RegOp w (fun x _ => Fits w 9 ∧ Fits w x) (fun x _ => (x - 1) / 9) where
  ops := [.const r3 1, .bin .sub r2 r2 r3, .const r3 9, .bin .div r2 r2 r3]
  safe c h := by
    obtain ⟨h9, hx⟩ := h
    simp only [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, Function.update_self,
      Function.update_of_ne (show r2 ≠ r3 by decide),
      and_true]
    unfold Fits at h9 hx ⊢
    refine ⟨by omega, by omega, h9, lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩
  val c := by simp [exec, RAMData.set, RAMBinOp.eval]
  fp c := by simp [exec, RAMData.set]
  hp c := by simp [exec, RAMData.set]
  mem c := by simp [exec, RAMData.set]

@[simp] theorem lenOp_ops_length {w : Nat} : (lenOp (w := w)).ops.length = 4 := rfl

/-! ## 4. One-word blob -/

open Computational.Proofs.WordRAM.Compile.Templates.Scalar (Src boxFin boxFin_spec boxFin_length
  box_pre upd3_hp upd3_hp1)

/-- A one-word-blob op: the result is represented by a fresh two-cell blob `[L, x]` whose payload
word is the operand's representing word `x` (any heap window containing the blob, any memory with
those two cells). -/
structure WordBlobSpec (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) {O : Ops S}
    (o : O.Op) (L : Nat) : Prop where
  fitsL : Fits w L
  repr : ∀ (hb hp : Nat) (mem : Nat → Nat) (v : (O.dom o).denote) (x : Nat),
    Repr w enc hb hp mem (O.dom o) v x →
    ∀ (hb' hp' : Nat) (mem' : Nat → Nat) (p : Nat), 0 < p → hb' ≤ p → p + 2 ≤ hp' →
      mem' p = L → mem' (p + 1) = x → Repr w enc hb' hp' mem' (O.cod o) (O.eval o v) p

/-- One-word-blob code: the operand into `dst + 1`, then `slot dst := alloc [L, slot (dst + 1)]`. -/
@[expose] def wordBlobCode (L : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst _ => boxFin (.const L) (.slot (dst + 1)) dst)

theorem gen_wordBlob {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} (o : O.Op) {L : Nat}
    (sp : WordBlobSpec w enc o L) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (wordBlobCode L ga la) (la + 16) (max 2 (ra + 1)) (fun ρ => Xa ρ + 16)
      (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp [wordBlobCode, codeUn, hlA], fun ρ => tA ρ + 16,
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [wordBlobCode, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hblkF : BlockAt p (oP + la) (boxFin (.const L) (.slot (dst + 1)) dst) :=
    hlA offs (dst + 1) oP ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (boxFin (.const L) (.slot (dst + 1)) dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem (O.dom o) (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (boxFin (.const L) (.slot (dst + 1)) dst) c ∧
      FinPost w enc (O.cod o) hb dst (boxFin (.const L) (.slot (dst + 1)) dst).length
        ((Expr.op o a).eval ρ) c (execs (boxFin (.const L) (.slot (dst + 1)) dst) c) := by
    intro ρ hb c hP ha
    obtain ⟨hf, hs, hc, hfd, hfa, hw, hb0, hbh, -⟩ := box_pre hP (by simp) (by omega)
    refine boxFin_spec _ _ hb dst _ c (hc L sp.fitsL) (hs 1 (by omega)) hf hfd hfa ?_
    exact sp.repr hb _ _ _ _ ha hb _ _ _ (by omega) hbh (le_refl _) (upd3_hp (by omega))
      (upd3_hp1 (by omega))
  have := Computational.Proofs.WordRAM.Compile.Compose.ExprOK.unary (Expr.op o a) a offs dst room
    oP la tA (boxFin (.const L) (.slot (dst + 1)) dst) (by omega) hAok hblkF (fun _ h => h.1)
    (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)
  simpa using this

end Computational.Proofs.WordRAM.Compile.Templates.UnaryWord
