/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.UnaryWord  -- proof-setup: allow-public-import

/-!
# Macro-free one-word scalar templates (lane L1b)

Untrusted. Straight-line finishers for the fixed-width scalar ops on one-word blobs `[L, x]`
(`L ≤ w`; the payload word `x` carries the value in its low `L` bits, its high bits are arbitrary):

* a **loader** puts the payload word(s) in `r2` (and `r3`): `ld1Code` (operand is a blob),
  `ld2Code` (operand is a pair of blobs);
* `maskCode L` (8 instructions, only small literals besides `L`) builds `M = 2 ^ L - 1` at run time
  (`1 <<< (L - 1)`, so it never overflows at `L = w`) and masks `r2`, `r3` with it;
* a register **body** (`Body`): nothing, `ltBody` (`<` indicator), `addBody` / `subBody`
  (wrap-around `+` / `-` mod `2 ^ L`, branch-free, every intermediate `< 2 ^ L`);
* a finisher: store `r2` (`nat` / `bool` result) or box `[L, r2]` (`boxCode`, a fresh blob).

`swStore_spec` / `swBox_spec` give `SafeAll` and `FinPost` of the composite; `gen_sw` turns any
finisher with such a spec into a `GenOK` unary generator (for every macro table `M`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ScalarWord

open _root_.MainSecurity (RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append loadSlot storeSlot loadOff)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 storeFin pre_fits)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)

variable {S : Sig}

/-! ## 1. Registers and preservation -/

@[expose] def q6 : Fin numRegs := ⟨6, by decide⟩
@[expose] def q7 : Fin numRegs := ⟨7, by decide⟩
@[expose] def q8 : Fin numRegs := ⟨8, by decide⟩
@[expose] def q9 : Fin numRegs := ⟨9, by decide⟩
@[expose] def q10 : Fin numRegs := ⟨10, by decide⟩

/-- `c'` keeps `fp`, `hp` and the memory of `c`. -/
@[expose] def Pres (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
    c'.data.mem = c.data.mem

/-- Unfolding set for straight-line register code. -/
macro "sw_simp" : tactic =>
  `(tactic| simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval, Pres,
    Function.update_apply, q6, q7, q8, q9, q10, r2, r3, r4, r5, regFp, regHp, loadSlot, loadOff,
    List.cons_append, List.nil_append, Fin.mk.injEq, reduceCtorEq, ite_true, ite_false,
    ↓reduceIte, OfNat.ofNat_ne_zero, true_and, and_true, Nat.reduceEqDiff] at *)

/-- Closer for the conjunctions left by `sw_simp`. -/
macro "sw_close" : tactic =>
  `(tactic| (and_intros <;> first | rfl | trivial | assumption |
    exact if_congr Iff.rfl rfl rfl |
    ((try simp only [Fits] at *); omega) | ((try simp only [Fits] at *); split_ifs <;> omega)))

/-! ## 2. The mask block -/

/-- `q7 := L; q6 := 1; q10 := (1 <<< (L - 1)) - 1 + (1 <<< (L - 1)); r2 &&&= q10; r3 &&&= q10`. -/
@[expose] def maskCode (L : Nat) : List (RAMInstr numRegs) :=
  [.const q7 L, .const q6 1, .bin .sub q8 q7 q6, .bin .shiftLeft q9 q6 q8,
    .bin .sub q10 q9 q6, .bin .add q10 q10 q9, .bin .and r2 r2 q10, .bin .and r3 r3 q10]

@[simp] theorem maskCode_length (L : Nat) : (maskCode L).length = 8 := rfl

theorem two_pow_half {L : Nat} (h0 : 0 < L) : 2 ^ (L - 1) + 2 ^ (L - 1) = 2 ^ L := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.pow_succ]; omega

theorem maskCode_facts {w : Nat} (L : Nat) (h0 : 0 < L) (hLw : L ≤ w) (c : RAMCfg numRegs) :
    SafeAll w (maskCode L) c ∧
    (execs (maskCode L) c).data.regs r2 = c.data.regs r2 % 2 ^ L ∧
    (execs (maskCode L) c).data.regs r3 = c.data.regs r3 % 2 ^ L ∧
    (execs (maskCode L) c).data.regs q10 = 2 ^ L - 1 ∧
    (execs (maskCode L) c).data.regs q7 = L ∧
    (execs (maskCode L) c).data.regs q6 = 1 ∧
    Pres c (execs (maskCode L) c) := by
  have hh := two_pow_half h0
  have hPw : 2 ^ L ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hLw
  have h1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
  have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
  have hM : 2 ^ (L - 1) - 1 + 2 ^ (L - 1) = 2 ^ L - 1 := by omega
  have m2 := Nat.mod_lt (c.data.regs r2) (Nat.two_pow_pos L)
  have m3 := Nat.mod_lt (c.data.regs r3) (Nat.two_pow_pos L)
  unfold maskCode
  sw_simp
  simp only [Nat.shiftLeft_eq, Nat.one_mul, hM, Nat.and_two_pow_sub_one_eq_mod]
  sw_close

/-! ## 3. Loaders -/

/-- Operand is a blob `x` (slot `dst + 1`): `r2 := mem[x + 1]`. -/
@[expose] def ld1Code (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 1

@[simp] theorem ld1Code_length (dst : Nat) : (ld1Code dst).length = 6 := rfl

theorem ld1_facts {w : Nat} (dst : Nat) (c : RAMCfg numRegs) (hd : Fits w (dst + 1))
    (hfa : Fits w (c.data.regs regFp + (dst + 1))) (h1 : Fits w 1)
    (hx : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)) :
    SafeAll w (ld1Code dst) c ∧
    (execs (ld1Code dst) c).data.regs r2 = c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) ∧
    Pres c (execs (ld1Code dst) c) := by
  unfold ld1Code
  sw_simp; sw_close

/-- Operand is a pair `x` of blobs `pa = mem[x]`, `pb = mem[x + 1]` (slot `dst + 1`):
`r2 := mem[pa + 1]`, `r3 := mem[pb + 1]`. -/
@[expose] def ld2Code (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 0 ++ loadOff r2 r2 r4 1 ++ loadOff r3 r5 r4 1 ++
    loadOff r3 r3 r4 1

@[simp] theorem ld2Code_length (dst : Nat) : (ld2Code dst).length = 15 := rfl

theorem ld2_facts {w : Nat} (dst : Nat) (c : RAMCfg numRegs) (hd : Fits w (dst + 1))
    (hfa : Fits w (c.data.regs regFp + (dst + 1))) (h0 : Fits w 0) (h1 : Fits w 1)
    (hx : Fits w (c.data.mem (c.data.regs regFp + (dst + 1))))
    (hx1 : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (ha : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))) + 1))
    (hb : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) + 1)) :
    SafeAll w (ld2Code dst) c ∧
    (execs (ld2Code dst) c).data.regs r2 =
      c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))) + 1) ∧
    (execs (ld2Code dst) c).data.regs r3 =
      c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) + 1) ∧
    Pres c (execs (ld2Code dst) c) := by
  unfold ld2Code
  sw_simp; sw_close

/-! ## 4. Register bodies -/

/-- A register body run after `maskCode L` (`q10 = 2 ^ L - 1`, `q6 = 1`): from `r2 = a`, `r3 = b`
with `P a b` it leaves `f a b` in `r2`, keeps `q7`, `fp`, `hp` and memory. -/
structure Body (w L : Nat) (P : Nat → Nat → Prop) (f : Nat → Nat → Nat) where
  ops : List (RAMInstr numRegs)
  safe : ∀ c : RAMCfg numRegs, c.data.regs q10 = 2 ^ L - 1 → c.data.regs q6 = 1 →
    P (c.data.regs r2) (c.data.regs r3) → SafeAll w ops c
  val : ∀ c : RAMCfg numRegs, c.data.regs q10 = 2 ^ L - 1 → c.data.regs q6 = 1 →
    P (c.data.regs r2) (c.data.regs r3) →
    (execs ops c).data.regs r2 = f (c.data.regs r2) (c.data.regs r3)
  q7 : ∀ c : RAMCfg numRegs, (execs ops c).data.regs q7 = c.data.regs q7
  pres : ∀ c : RAMCfg numRegs, Pres c (execs ops c)

/-- The empty body. -/
@[expose] def nilBody (w L : Nat) : Body w L (fun _ _ => True) (fun a _ => a) where
  ops := []
  safe _ _ _ _ := trivial
  val _ _ _ _ := rfl
  q7 _ := rfl
  pres _ := ⟨rfl, rfl, rfl⟩

theorem sub_div_self' (x y : Nat) : (y - x) / (y - x) = if x < y then 1 else 0 := by
  split
  · exact Nat.div_self (by omega)
  · rw [show y - x = 0 by omega]

/-- `r3 := r3 - r2; r2 := r3 / r3`: the `a < b` indicator. -/
@[expose] def ltBody (w L : Nat) :
    Body w L (fun _ b => Fits w b ∧ Fits w 1) (fun a b => if a < b then 1 else 0) where
  ops := [.bin .sub r3 r3 r2, .bin .div r2 r3 r3]
  safe c _ _ h := by
    obtain ⟨hb, h1⟩ := h
    sw_simp
    simp only [sub_div_self']
    sw_close
  val c _ _ _ := by
    sw_simp
    simp only [sub_div_self']
    sw_close
  q7 c := by sw_simp
  pres c := by sw_simp

theorem mod_two_cases {x P : Nat} (hx : x < 2 * P) :
    x % P = if P ≤ x then x - P else x := by
  split
  · rw [Nat.mod_eq_sub_mod (by assumption), Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Wrap-around addition mod `2 ^ L`, branch-free with every intermediate `< 2 ^ L`:
`c := M - b; k := [c < a]; r2 := (a + (1 - k) b) - (k c + k)`. -/
@[expose] def addBody (w L : Nat) :
    Body w L (fun a b => a < 2 ^ L ∧ b < 2 ^ L ∧ 2 ≤ 2 ^ L ∧ 2 ^ L ≤ 2 ^ w) (fun a b => (a + b) % 2 ^ L) where
  ops := [.bin .sub q8 q10 r3, .bin .sub q9 r2 q8, .bin .div q9 q9 q9, .bin .mul q8 q8 q9,
    .bin .add q8 q8 q9, .bin .sub q9 q6 q9, .bin .mul r3 r3 q9, .bin .add r2 r2 r3,
    .bin .sub r2 r2 q8]
  safe c hM h1 h := by
    obtain ⟨ha, hb, h2, hw⟩ := h
    sw_simp
    simp only [hM, h1, sub_div_self', Fits] at *
    generalize (2 : Nat) ^ L = P at *
    generalize (2 : Nat) ^ w = W at *
    and_intros <;> (try split_ifs) <;> (try simp only [Nat.sub_self, Nat.sub_zero, Nat.mul_one,
      Nat.mul_zero, Nat.add_zero] at *) <;> omega
  val c hM h1 h := by
    obtain ⟨ha, hb, -, -⟩ := h
    sw_simp
    simp only [hM, h1, sub_div_self']
    rw [mod_two_cases (by omega)]
    generalize (2 : Nat) ^ L = P at *
    split_ifs <;> (try simp only [Nat.sub_self, Nat.sub_zero, Nat.mul_one,
      Nat.mul_zero, Nat.add_zero] at *) <;> omega
  q7 c := by sw_simp
  pres c := by sw_simp

/-- Wrap-around subtraction mod `2 ^ L` (`BitVec.toNat_sub` form), branch-free with every
intermediate `< 2 ^ L`: `k := [a < b]; r2 := (a - b) + (k (M - b) + k a + k)`. -/
@[expose] def subBody (w L : Nat) :
    Body w L (fun a b => a < 2 ^ L ∧ b < 2 ^ L ∧ 2 ≤ 2 ^ L ∧ 2 ^ L ≤ 2 ^ w)
      (fun a b => (2 ^ L - b + a) % 2 ^ L) where
  ops := [.bin .sub q9 r3 r2, .bin .div q9 q9 q9, .bin .sub q8 q10 r3, .bin .mul q8 q8 q9,
    .bin .sub r3 r2 r3, .bin .mul r2 r2 q9, .bin .add q8 q8 r2, .bin .add q8 q8 q9,
    .bin .add r2 r3 q8]
  safe c hM h1 h := by
    obtain ⟨ha, hb, h2, hw⟩ := h
    sw_simp
    simp only [hM, h1, sub_div_self', Fits] at *
    generalize (2 : Nat) ^ L = P at *
    generalize (2 : Nat) ^ w = W at *
    and_intros <;> (try split_ifs) <;> (try simp only [Nat.mul_one,
      Nat.mul_zero, Nat.add_zero] at *) <;> omega
  val c hM h1 h := by
    obtain ⟨ha, hb, -, -⟩ := h
    sw_simp
    simp only [hM, sub_div_self']
    rw [mod_two_cases (by omega)]
    generalize (2 : Nat) ^ L = P at *
    split_ifs <;> (try simp only [Nat.mul_one,
      Nat.mul_zero, Nat.add_zero] at *) <;> omega
  q7 c := by sw_simp
  pres c := by sw_simp

/-! ## 5. The box block -/

/-- `r5 := hp; hp := hp + 2; mem[r5] := q7; mem[r5 + 1] := r2`. -/
@[expose] def boxCode : List (RAMInstr numRegs) :=
  [.copy r5 regHp, .const r4 2, .bin .add regHp regHp r4, .store r5 q7, .const r4 1,
    .bin .add r4 r5 r4, .store r4 r2]

@[simp] theorem boxCode_length : boxCode.length = 7 := rfl

theorem boxCode_facts {w : Nat} (c : RAMCfg numRegs) (hf : Fits w (c.data.regs regHp + 2)) :
    SafeAll w boxCode c ∧
    (execs boxCode c).data.regs regFp = c.data.regs regFp ∧
    (execs boxCode c).data.regs regHp = c.data.regs regHp + 2 ∧
    (execs boxCode c).data.regs r5 = c.data.regs regHp ∧
    (execs boxCode c).data.mem = Function.update (Function.update c.data.mem
      (c.data.regs regHp) (c.data.regs q7)) (c.data.regs regHp + 1) (c.data.regs r2) := by
  unfold boxCode
  sw_simp; sw_close

/-! ## 6. Composite finishers -/

/-- Store finisher: `ld; maskCode L; body; slot dst := r2`. -/
theorem swStore_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (ld : List (RAMInstr numRegs)) (L : Nat)
    (body : Body w L P f) (hb dst : Nat) (v : t.denote) (c : RAMCfg numRegs) (A B : Nat)
    (h0 : 0 < L) (hLw : L ≤ w)
    (hld : SafeAll w ld c) (hA : (execs ld c).data.regs r2 = A)
    (hB : (execs ld c).data.regs r3 = B) (hpres : Pres c (execs ld c))
    (hfd : Fits w dst) (hfa : Fits w (c.data.regs regFp + dst))
    (hP : P (A % 2 ^ L) (B % 2 ^ L))
    (hr : ∀ hp mem, Repr w enc hb hp mem t v (f (A % 2 ^ L) (B % 2 ^ L))) :
    SafeAll w (ld ++ maskCode L ++ body.ops ++ storeSlot r2 r4 dst) c ∧
    FinPost w enc t hb dst (ld ++ maskCode L ++ body.ops ++ storeSlot r2 r4 dst).length v c
      (execs (ld ++ maskCode L ++ body.ops ++ storeSlot r2 r4 dst) c) := by
  obtain ⟨ms, m2, m3, m10, -, m6, mp⟩ := maskCode_facts (w := w) L h0 hLw (execs ld c)
  set c2 := execs (maskCode L) (execs ld c) with hc2
  have v2 : c2.data.regs r2 = A % 2 ^ L := by rw [m2, hA]
  have v3 : c2.data.regs r3 = B % 2 ^ L := by rw [m3, hB]
  have hs : SafeAll w (ld ++ maskCode L ++ body.ops) c := by
    rw [safeAll_append, safeAll_append, execs_append]
    exact ⟨⟨hld, ms⟩, body.safe c2 m10 m6 (by rw [v2, v3]; exact hP)⟩
  have ex : execs (ld ++ maskCode L ++ body.ops) c = execs body.ops c2 := by
    rw [execs_append, execs_append]
  obtain ⟨bf, bh, bm⟩ := body.pres c2
  obtain ⟨mf, mh, mm⟩ := mp
  obtain ⟨lf, lh, lm⟩ := hpres
  exact storeFin (enc := enc) (t := t) (ld ++ maskCode L ++ body.ops) r2 (by decide) hb dst v c hs
    hfd hfa (by rw [ex, bf, mf, lf]) (by rw [ex, bh, mh, lh]) (by rw [ex, bh, mh, lh]; omega)
    (fun a _ => by rw [ex, bm, mm, lm])
    (by rw [ex, body.val c2 m10 m6 (by rw [v2, v3]; exact hP), v2, v3]; exact hr _ _)

/-- Box finisher: `ld; maskCode L; body; slot dst := alloc [L, r2]`. -/
theorem swBox_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (ld : List (RAMInstr numRegs)) (L : Nat)
    (body : Body w L P f) (hb dst : Nat) (v : t.denote) (c : RAMCfg numRegs) (A B : Nat)
    (h0 : 0 < L) (hLw : L ≤ w)
    (hld : SafeAll w ld c) (hA : (execs ld c).data.regs r2 = A)
    (hB : (execs ld c).data.regs r3 = B) (hpres : Pres c (execs ld c))
    (hfd : Fits w dst) (hfa : Fits w (c.data.regs regFp + dst))
    (hf2 : Fits w (c.data.regs regHp + 2)) (_hb0 : 0 < hb) (hbh : hb ≤ c.data.regs regHp)
    (hw : c.data.regs regFp + dst < hb)
    (hP : P (A % 2 ^ L) (B % 2 ^ L))
    (hr : ∀ (hp' : Nat) (mem' : Nat → Nat) (p : Nat), 0 < p → hb ≤ p → p + 2 ≤ hp' →
      mem' p = L → mem' (p + 1) = f (A % 2 ^ L) (B % 2 ^ L) → Repr w enc hb hp' mem' t v p) :
    SafeAll w (ld ++ maskCode L ++ body.ops ++ boxCode ++ storeSlot r5 r4 dst) c ∧
    FinPost w enc t hb dst (ld ++ maskCode L ++ body.ops ++ boxCode ++ storeSlot r5 r4 dst).length
      v c (execs (ld ++ maskCode L ++ body.ops ++ boxCode ++ storeSlot r5 r4 dst) c) := by
  obtain ⟨ms, m2, m3, m10, m7, m6, mp⟩ := maskCode_facts (w := w) L h0 hLw (execs ld c)
  set c2 := execs (maskCode L) (execs ld c) with hc2
  have v2 : c2.data.regs r2 = A % 2 ^ L := by rw [m2, hA]
  have v3 : c2.data.regs r3 = B % 2 ^ L := by rw [m3, hB]
  obtain ⟨bf, bh, bm⟩ := body.pres c2
  obtain ⟨mf, mh, mm⟩ := mp
  obtain ⟨lf, lh, lm⟩ := hpres
  set c3 := execs body.ops c2 with hc3
  have h3h : c3.data.regs regHp = c.data.regs regHp := by rw [bh, mh, lh]
  have h3f : c3.data.regs regFp = c.data.regs regFp := by rw [bf, mf, lf]
  have h3m : c3.data.mem = c.data.mem := by rw [bm, mm, lm]
  have h37 : c3.data.regs q7 = L := by rw [body.q7, m7]
  have h32 : c3.data.regs r2 = f (A % 2 ^ L) (B % 2 ^ L) := by
    rw [body.val c2 m10 m6 (by rw [v2, v3]; exact hP), v2, v3]
  obtain ⟨xs, xf, xh, x5, xm⟩ := boxCode_facts (w := w) c3 (by rw [h3h]; exact hf2)
  have hs : SafeAll w (ld ++ maskCode L ++ body.ops ++ boxCode) c := by
    have e3 : execs body.ops (execs (ld ++ maskCode L) c) = c3 := by rw [execs_append]
    rw [safeAll_append, safeAll_append, safeAll_append, execs_append, execs_append, e3]
    exact ⟨⟨⟨hld, ms⟩, body.safe c2 m10 m6 (by rw [v2, v3]; exact hP)⟩, xs⟩
  have ex : execs (ld ++ maskCode L ++ body.ops ++ boxCode) c = execs boxCode c3 := by
    rw [execs_append, execs_append, execs_append]
  have hl : 2 ≤ (ld ++ maskCode L ++ body.ops ++ boxCode).length := by simp; omega
  exact storeFin (enc := enc) (t := t) (ld ++ maskCode L ++ body.ops ++ boxCode) r5 (by decide) hb
    dst v c hs hfd hfa (by rw [ex, xf, h3f]) (by rw [ex, xh, h3h]; omega)
    (by rw [ex, xh, h3h]; omega)
    (fun a ha => by
      rw [ex, xm, h3h, h3m, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (by
      simp only [ex, xh, x5, xm, h3h, h37, h32]
      exact hr _ _ _ (by omega) hbh (le_refl _) (Computational.Proofs.WordRAM.Compile.Templates.Scalar.upd3_hp (by omega))
        (Computational.Proofs.WordRAM.Compile.Templates.Scalar.upd3_hp1 (by omega)))

/-! ## 7. Generator -/

/-- **Generic unary generator** for a finisher `F dst` of constant length `K` that, from any
`FramePre` entry with the operand in slot `dst + 1`, is safe and meets `FinPost`. -/
theorem gen_sw {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (o : O.Op) (F : Nat → List (RAMInstr numRegs)) (K : Nat)
    (hK : ∀ dst, (F dst).length = K)
    (hF : ∀ (hb dst room : Nat) (c : RAMCfg numRegs) (v : (O.dom o).denote), 2 ≤ room →
      (∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k))) →
      (∀ j, j ≤ K → Fits w (c.data.regs regHp + j)) → 0 < hb →
      c.data.regs regFp + dst + room ≤ hb → hb ≤ c.data.regs regHp →
      Repr w enc hb (c.data.regs regHp) c.data.mem (O.dom o) v
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (F dst) c ∧ FinPost w enc (O.cod o) hb dst K (O.eval o v) c (execs (F dst) c))
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeUn ga la (fun _ dst _ => F dst)) (la + K) (max 2 (ra + 1))
      (fun ρ => Xa ρ + K) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp [codeUn, hlA, hK], fun ρ => tA ρ + K,
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hblkF : BlockAt p (oP + la) (F dst) := hlA offs (dst + 1) oP ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (F dst).length c →
      Repr w enc hb (c.data.regs regHp) c.data.mem (O.dom o) (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (F dst) c ∧
      FinPost w enc (O.cod o) hb dst (F dst).length ((Expr.op o a).eval ρ) c
        (execs (F dst) c) := by
    intro ρ hb c hP ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := pre_fits hP
    rw [hK] at h2 ⊢
    exact hF hb dst room c (a.eval ρ) (by omega) h1 h2 h3 h4 h5 ha
  have := Computational.Proofs.WordRAM.Compile.Compose.ExprOK.unary (Expr.op o a) a offs dst room
    oP la tA (F dst) (by omega) hAok hblkF (fun _ h => h.1)
    (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)
  simpa [hK] using this

end Computational.Proofs.WordRAM.Compile.Templates.ScalarWord
