/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Loop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Scalar  -- proof-setup: allow-public-import

/-!
# Templates.Tables: table templates of the DSL → word-RAM compiler

Untrusted. Code and `ExprOK` lemmas for `tconst`, `tget`, `tset`. A table is a pointer to a header
`[default, root]` over a sparse binary trie of depth `w` (`Interface.Repr`, `trieFind`).

* `tconst_ok`: child into `dst + 1`, then a fresh header `[u, 0]`; child + 13 steps, 2 fresh words.
* `tget_ok`: table into `dst + 1`, index into `dst + 2`, then a `w`-level branch-free trie walk
  (`tgetTail`, 26 instructions): children + `9 * w + 18` steps, no allocation.
* `tset_ok`: table into `dst + 1`, index into `dst + 2`, value into `dst + 3`, then a fresh header,
  a `w`-level branch-free path copy and a fresh leaf box (`tsetTail`, 52 instructions):
  children + `23 * w + 30` steps, `2 * w + 4` fresh words.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Tables

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW trieFind triePathBelow tblWord)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode loopCode_length loopFn
  loopFn_queries loop_det binaryBlock ternaryBlock)
open Computational.Proofs.WordRAM.Compile.Compose (seq_det straight_det)
open Computational.Proofs.WordRAM.Compile.Prims (execs_queries)

/-! ## Scratch registers -/

/-- Scratch register 2. -/
@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
/-- Scratch register 3. -/
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
/-- Scratch register 4. -/
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
/-- Scratch register 5. -/
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩
/-- Scratch register 6. -/
@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
/-- Scratch register 7. -/
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩
/-- Scratch register 8. -/
@[expose] def r8 : Fin numRegs := ⟨8, by decide⟩
/-- Scratch register 9. -/
@[expose] def r9 : Fin numRegs := ⟨9, by decide⟩
/-- Scratch register 10. -/
@[expose] def r10 : Fin numRegs := ⟨10, by decide⟩
/-- Scratch register 11. -/
@[expose] def r11 : Fin numRegs := ⟨11, by decide⟩
/-- Scratch register 12. -/
@[expose] def r12 : Fin numRegs := ⟨12, by decide⟩
/-- Scratch register 13. -/
@[expose] def r13 : Fin numRegs := ⟨13, by decide⟩
/-- Scratch register 14. -/
@[expose] def r14 : Fin numRegs := ⟨14, by decide⟩
/-- Scratch register 15. -/
@[expose] def r15 : Fin numRegs := ⟨15, by decide⟩

/-! ## Trie facts -/

theorem trieFind_zero (mem : Nat → Nat) : ∀ d i, trieFind mem d 0 i = none
  | 0, _ => by simp [trieFind]
  | _ + 1, _ => by simp [trieFind]

theorem triePathBelow_zero (mem : Nat → Nat) (hb hp : Nat) : ∀ d i, triePathBelow mem hb hp d 0 i
  | 0, _ => by simp [triePathBelow]
  | _ + 1, _ => by simp [triePathBelow]

theorem tblWord_none {w : Nat} {mem : Nat → Nat} {x i : Nat}
    (h : trieFind mem w (mem (x + 1)) i = none) : tblWord w mem x i = mem x := by
  simp [tblWord, h]

theorem tblWord_some {w : Nat} {mem : Nat → Nat} {x i b : Nat}
    (h : trieFind mem w (mem (x + 1)) i = some b) : tblWord w mem x i = mem b := by
  simp [tblWord, h]

/-! ## `tconst` -/

/-- Finisher of `tconst` (default word `u` in slot `dst + 1`): a fresh header `[u, 0]`. -/
@[expose] def tconstTail (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r3 1, .bin .add r4 r2 r3, .load r4 r4,
   .copy r5 regHp, .const r6 2, .bin .add regHp regHp r6, .store r5 r4,
   .bin .add r6 r5 r3, .const r7 0, .store r6 r7, .store r2 r5]

theorem tconstTail_length (dst : Nat) : (tconstTail dst).length = 13 := rfl

theorem tconstTail_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w (dst + 1))
    (h2 : Fits w (c.data.regs regFp + dst + 1)) (h3 : Fits w (c.data.regs regHp + 2)) :
    SafeAll w (tconstTail dst) c := by
  simp only [Fits, regFp, regHp] at h1 h2 h3
  have hw0 : w ≠ 0 := by rintro rfl; simp at h3
  simp [tconstTail, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    r5, r6, r7, regFp, regHp, Fits]
  omega

theorem tconstTail_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (tconstTail dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (tconstTail dst) c).data.regs regHp = c.data.regs regHp + 2 ∧
    (execs (tconstTail dst) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem (c.data.regs regHp)
        (c.data.mem (c.data.regs regFp + dst + 1))) (c.data.regs regHp + 1) 0)
        (c.data.regs regFp + dst) (c.data.regs regHp) ∧
    (execs (tconstTail dst) c).queries = c.queries := by
  simp [tconstTail, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7,
    regFp, regHp]

section Templates

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {Γ : List (Ty S)} {p : RAMProgram numRegs}

/-- **`tconst`.** The default `a` evaluates into slot `dst + 1` (`Compose.ExprOK.unary`), then
`tconstTail`: 13 steps, 2 fresh words. -/
theorem tconst_ok {t : Ty S} {o la : Nat} {a : Expr O Γ t} {offs : Slots} {dst room : Nat}
    {ta : Env Γ → Nat} (hroom : 2 ≤ room)
    (ha : ExprOK w M enc p o la a offs (dst + 1) (room - 1) ta)
    (hp : BlockAt p (o + la) (tconstTail dst)) :
    ExprOK w M enc p o (la + 13) (.tconst a) offs dst room (fun ρ => ta ρ + 13) := by
  have h := Computational.Proofs.WordRAM.Compile.Compose.ExprOK.unary (.tconst a) a offs dst room
    o la ta (tconstTail dst) hroom ha hp (fun ρ h => h) ?_ ?_
  · simpa only [tconstTail_length] using h
  · intro ρ hb c hpre _ _
    obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
    simp only [tconstTail_length] at hh
    have hk1 := hk 1 (by omega)
    have hh2 := hh 2 (by omega)
    exact tconstTail_safe w dst c hk1.1 (by simpa only [Nat.add_assoc] using hk1.2) hh2
  · intro ρ hb c hpre hfit hra
    obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
    simp only [tconstTail_length] at hh
    obtain ⟨e1, e2, e3, e4⟩ := tconstTail_exec dst c
    simp only [Nat.add_assoc] at e3
    simp only [FinPost]
    rw [e1, e2, e3]
    have hag : AgreeOn hb (c.data.regs regHp) c.data.mem
        (Function.update (Function.update (Function.update c.data.mem (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1)))) (c.data.regs regHp + 1) 0)
          (c.data.regs regFp + dst) (c.data.regs regHp)) := by
      intro a h1 h2
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    refine ⟨rfl, by omega, by rw [tconstTail_length]; omega, fun a ha hne => ?_, ?_⟩
    · rw [Function.update_of_ne hne, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · rw [Function.update_self]
      have hroot : Function.update (Function.update (Function.update c.data.mem (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1)))) (c.data.regs regHp + 1) 0)
          (c.data.regs regFp + dst) (c.data.regs regHp) (c.data.regs regHp + 1) = 0 := by
        rw [Function.update_of_ne (by omega), Function.update_self]
      have hdef : Function.update (Function.update (Function.update c.data.mem (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1)))) (c.data.regs regHp + 1) 0)
          (c.data.regs regFp + dst) (c.data.regs regHp) (c.data.regs regHp) =
          c.data.mem (c.data.regs regFp + (dst + 1)) := by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      simp only [Interface.Repr, Expr.eval]
      refine ⟨by omega, by omega, by omega, fun i _ => ⟨?_, ?_⟩⟩
      · rw [hroot]; exact triePathBelow_zero _ _ _ _ _
      · rw [tblWord_none (by rw [hroot]; exact trieFind_zero _ _ _), hdef]
        exact Repr_transfer w enc hag (by omega) t _ _ hra

end Templates

/-! ## `tget` -/

theorem shiftAnd_one (i k : Nat) : (i >>> k) &&& 1 = if i.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ k) with h | h <;> simp [h]

theorem trieFind_step (mem : Nat → Nat) (k p i : Nat) :
    trieFind mem (k + 1) p i = trieFind mem k (mem (p + ((i >>> k) &&& 1)) * (p / p)) i := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [trieFind_zero]
  · rw [Nat.div_self hp, Nat.mul_one, shiftAnd_one]
    simp [trieFind, Nat.pos_iff_ne_zero.mp hp]

theorem triePathBelow_step (mem : Nat → Nat) (hb hp k p i : Nat)
    (h : triePathBelow mem hb hp (k + 1) p i) :
    triePathBelow mem hb hp k (mem (p + ((i >>> k) &&& 1)) * (p / p)) i := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simpa using triePathBelow_zero mem hb hp k i
  · rw [Nat.div_self hp0, Nat.mul_one, shiftAnd_one]
    simp only [triePathBelow] at h
    exact (h (Nat.pos_iff_ne_zero.mp hp0)).2.2

theorem triePathBelow_le {mem : Nat → Nat} {hb hp d p i : Nat}
    (h : triePathBelow mem hb hp d p i) : p ≤ hp := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · omega
  · cases d with
    | zero => simp only [triePathBelow] at h; have := h (by omega); omega
    | succ d => simp only [triePathBelow] at h; obtain ⟨-, h2, -⟩ := h (by omega); omega

theorem tblWord_fin {w : Nat} {mem : Nat → Nat} {x i p : Nat}
    (h : trieFind mem 0 p i = trieFind mem w (mem (x + 1)) i) :
    tblWord w mem x i = mem (x * (1 - p / p) + p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [tblWord_none (by rw [← h]; simp [trieFind])]; simp
  · rw [tblWord_some (b := p) (by rw [← h]; simp [trieFind, Nat.pos_iff_ne_zero.mp hp0]),
      Nat.div_self hp0]; simp

@[expose] def tgetSetup (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r7 r2 r6, .load r5 r7,
   .bin .add r7 r7 r6, .load r11 r7, .bin .add r7 r5 r6, .load r3 r7, .const r4 w, .const r9 0]

@[expose] def tgetBody : List (RAMInstr numRegs) :=
  [.bin .sub r4 r4 r6, .bin .shiftRight r7 r11 r4, .bin .and r7 r7 r6, .bin .add r8 r3 r7,
   .bin .div r10 r3 r3, .load r8 r8, .bin .mul r3 r8 r10]

@[expose] def tgetFin : List (RAMInstr numRegs) :=
  [.bin .div r10 r3 r3, .bin .sub r10 r6 r10, .bin .mul r10 r5 r10, .bin .add r10 r10 r3,
   .load r10 r10, .store r2 r10]

theorem tgetBody_safe (w : Nat) (c : RAMCfg numRegs) (k p i : Nat)
    (h4 : c.data.regs r4 = k + 1) (h6 : c.data.regs r6 = 1) (h3 : c.data.regs r3 = p)
    (h11 : c.data.regs r11 = i) (hk : k < 2 ^ w) (hp1 : p + 1 < 2 ^ w) (hi : i < 2 ^ w)
    (hw : 2 ≤ 2 ^ w) (hnf : c.data.mem (p + ((i >>> k) &&& 1)) * (p / p) < 2 ^ w) :
    SafeAll w tgetBody c := by
  simp [r4, r6, r3, r11] at h4 h6 h3 h11
  rw [Nat.and_one_is_mod] at hnf
  have h2 := Nat.mod_lt (i >>> k) (by decide : 2 > 0)
  have hpp := Nat.div_le_self p p
  simp [tgetBody, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r3, r4, r6, r7,
    r8, r10, r11, Fits, h4, h6, h3, h11]
  exact ⟨hk, lt_of_le_of_lt (Nat.shiftRight_le _ _) hi, by omega, by omega, by omega, hnf⟩

theorem tgetBody_exec (c : RAMCfg numRegs) (k p i : Nat)
    (h4 : c.data.regs r4 = k + 1) (h6 : c.data.regs r6 = 1) (h3 : c.data.regs r3 = p)
    (h11 : c.data.regs r11 = i) :
    (execs tgetBody c).data.mem = c.data.mem ∧
    (execs tgetBody c).data.regs regFp = c.data.regs regFp ∧
    (execs tgetBody c).data.regs regHp = c.data.regs regHp ∧
    (execs tgetBody c).data.regs r2 = c.data.regs r2 ∧
    (execs tgetBody c).data.regs r5 = c.data.regs r5 ∧
    (execs tgetBody c).data.regs r6 = 1 ∧
    (execs tgetBody c).data.regs r9 = c.data.regs r9 ∧
    (execs tgetBody c).data.regs r11 = i ∧
    (execs tgetBody c).data.regs r4 = k ∧
    (execs tgetBody c).data.regs r3 = c.data.mem (p + ((i >>> k) &&& 1)) * (p / p) := by
  simp [r4, r6, r3, r11] at h4 h6 h3 h11
  simp [tgetBody, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7,
    r8, r9, r10, r11, regFp, regHp, h4, h6, h3, h11]

theorem tgetSetup_exec (w dst : Nat) (c : RAMCfg numRegs) :
    (execs (tgetSetup w dst) c).data.mem = c.data.mem ∧
    (execs (tgetSetup w dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (tgetSetup w dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (tgetSetup w dst) c).data.regs r2 = c.data.regs regFp + dst ∧
    (execs (tgetSetup w dst) c).data.regs r5 = c.data.mem (c.data.regs regFp + dst + 1) ∧
    (execs (tgetSetup w dst) c).data.regs r6 = 1 ∧
    (execs (tgetSetup w dst) c).data.regs r9 = 0 ∧
    (execs (tgetSetup w dst) c).data.regs r11 = c.data.mem (c.data.regs regFp + dst + 2) ∧
    (execs (tgetSetup w dst) c).data.regs r4 = w ∧
    (execs (tgetSetup w dst) c).data.regs r3 =
      c.data.mem (c.data.mem (c.data.regs regFp + dst + 1) + 1) := by
  simp [tgetSetup, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7,
    r9, r11, regFp, regHp, Nat.add_assoc]

theorem tgetSetup_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + dst + 2)) (hw : Fits w w)
    (hx : Fits w (c.data.mem (c.data.regs regFp + dst + 1) + 1)) :
    SafeAll w (tgetSetup w dst) c := by
  simp only [Fits, regFp, Nat.add_assoc] at h1 h2 hw hx
  simp [tgetSetup, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    r5, r6, r7, r9, r11, regFp, Fits, Nat.add_assoc]
  refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega⟩
  rintro rfl; simp at hx

theorem tgetFin_safe (w : Nat) (c : RAMCfg numRegs) (x p : Nat) (h6 : c.data.regs r6 = 1)
    (h5 : c.data.regs r5 = x) (h3 : c.data.regs r3 = p) (hx : x + 1 < 2 ^ w)
    (hp : p + 1 < 2 ^ w) : SafeAll w tgetFin c := by
  simp [r5, r6, r3] at h5 h6 h3
  have hpp := Nat.div_le_self p p
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp [tgetFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r5,
      r6, r10, Fits, h5, h6, h3]
    exact ⟨by rintro rfl; simp at hx, by omega⟩
  · simp [tgetFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r5,
      r6, r10, Fits, h5, h6, h3, Nat.div_self hp0]
    exact ⟨by rintro rfl; simp at hx, by omega⟩

theorem tgetFin_exec (c : RAMCfg numRegs) (x p a : Nat) (h6 : c.data.regs r6 = 1)
    (h5 : c.data.regs r5 = x) (h3 : c.data.regs r3 = p) (h2 : c.data.regs r2 = a) :
    (execs tgetFin c).data.mem = Function.update c.data.mem a (c.data.mem (x * (1 - p / p) + p)) ∧
    (execs tgetFin c).data.regs regFp = c.data.regs regFp ∧
    (execs tgetFin c).data.regs regHp = c.data.regs regHp := by
  simp [r5, r6, r3, r2] at h5 h6 h3 h2
  simp [tgetFin, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r5, r6, r10,
    regFp, regHp, h5, h6, h3, h2]

/-- Finisher of `tget` at offset `o`: setup, the `w`-level trie walk, select and store. -/
@[expose] def tgetTail (w dst o : Nat) : List (RAMInstr numRegs) :=
  tgetSetup w dst ++ loopCode r4 r9 (o + 11) tgetBody ++ tgetFin

theorem tgetTail_length (w dst o : Nat) : (tgetTail w dst o).length = 26 := by
  simp [tgetTail, tgetSetup, loopCode_length, tgetBody, tgetFin]

/-- Loop invariant of the `tget` walk with `k` levels left. -/
@[expose] def TgetInv (w hb fp hp : Nat) (mem : Nat → Nat) (dst x i k : Nat) (d : RAMData numRegs) : Prop :=
  d.regs regFp = fp ∧ d.regs regHp = hp ∧ d.mem = mem ∧ d.regs r2 = fp + dst ∧ d.regs r5 = x ∧
  d.regs r6 = 1 ∧ d.regs r9 = 0 ∧ d.regs r11 = i ∧ d.regs r4 = k ∧ k ≤ w ∧ hp + 1 < 2 ^ w ∧
  x + 2 ≤ hp ∧ i < 2 ^ w ∧
  trieFind mem k (d.regs r3) i = trieFind mem w (mem (x + 1)) i ∧
  triePathBelow mem hb hp k (d.regs r3) i

theorem tget_step (w hb fp hp : Nat) (mem : Nat → Nat) (dst x i k : Nat) (c : RAMCfg numRegs)
    (h : TgetInv w hb fp hp mem dst x i (k + 1) c.data) :
    SafeAll w tgetBody c ∧ TgetInv w hb fp hp mem dst x i k (execs tgetBody c).data := by
  obtain ⟨hfp, hhp, hm, h2, h5, h6, h9, h11, h4, hkw, hhp1, hx, hi, hf, ht⟩ := h
  have hk : k < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
  have ht' := triePathBelow_step mem hb hp k _ i ht
  have hle := triePathBelow_le ht'
  have hle0 := triePathBelow_le ht
  rw [← hm] at hle
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := tgetBody_exec c k _ i h4 h6 rfl h11
  refine ⟨tgetBody_safe w c k _ i h4 h6 rfl h11 hk (by omega) hi (by omega) (by omega), ?_⟩
  refine ⟨by rw [e2, hfp], by rw [e3, hhp], by rw [e1, hm], by rw [e4, h2], by rw [e5, h5], e6,
    by rw [e7, h9], e8, e9, by omega, hhp1, hx, hi, ?_, ?_⟩
  · rw [e10, ← hf, trieFind_step, hm]
  · rw [e10, hm]; exact ht'

section TgetSpec

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- Entry facts of the `tget` finisher. -/
@[expose] def TgetPre {Γ : List (Ty S)} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (ρ : Env Γ) (offs : Slots) (hb dst room : Nat) (m : (Ty.tbl t).denote) (n : Nat) (X : Prop)
    (c : RAMCfg numRegs) : Prop :=
  FramePre w enc ρ offs hb dst room (9 * w + 18) c ∧ X ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem (.tbl t) m
      (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem .nat n
      (c.data.mem (c.data.regs regFp + (dst + 2)))

/-- Model of the `tget` finisher. -/
@[expose] def tgetG (w dst o : Nat) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs tgetFin (loopFn (o + 11) (o + 11 + 7 + 2) tgetBody w (execs (tgetSetup w dst) c))

theorem tgetTail_spec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ)
    (offs : Slots) (hb dst room o : Nat) (m : (Ty.tbl t).denote) (n : Nat) (X : Prop)
    (hroom : 3 ≤ room) (hp : BlockAt p o (tgetTail w dst o)) :
    BlockSpec (spec := spec) w M p o 26 (TgetPre w enc t ρ offs hb dst room m n X)
      (fun c c' => c' = tgetG w dst o c ∧ c'.queries = c.queries ∧
        FinPost w enc t hb dst (9 * w + 18) (m n) c c')
      (9 * w + 18) (fun c => pure (some (tgetG w dst o c))) := by
  have hS0 := BlockAt.left (BlockAt.left hp)
  have hL0 := BlockAt.right (BlockAt.left hp)
  have hF0 := BlockAt.right hp
  have hsl : (tgetSetup w dst).length = 11 := rfl
  have hbl : tgetBody.length = 7 := rfl
  rw [hsl] at hL0
  rw [List.length_append, hsl, loopCode_length, hbl] at hF0
  have hS := (straight_det (spec := spec) (w := w) (M := M) (tgetSetup w dst) hS0).mono
    (Pre' := fun c => c.pc = o ∧ TgetPre w enc t ρ offs hb dst room m n X c)
    (fun c h => by
      obtain ⟨hpc, hpre, -, hrm, hrn⟩ := h
      obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
      obtain ⟨-, hx1, hx2, -⟩ := hrm
      have hh1 := hh 1 (by omega)
      have hk2 := hk 2 (by omega)
      exact ⟨hpc, tgetSetup_safe w dst c (hk 0 (by omega)).1
        (by simpa only [Nat.add_assoc] using hk2.2) (Nat.lt_two_pow_self)
        (by unfold Fits at hh1 ⊢; simp only [Nat.add_assoc]; omega)⟩)
    (fun _ _ _ h => h) le_rfl
  rw [hsl] at hS
  have hL := loop_det (spec := spec) (w := w) (M := M) (p := p) (o := o + 11) r4 r9 tgetBody w
    (fun _ => w)
    (fun c => TgetInv w hb (c.data.regs regFp) (c.data.regs regHp) c.data.mem dst
      (c.data.regs r5) (c.data.regs r11) w c.data)
    (fun c₀ k d => TgetInv w hb (c₀.data.regs regFp) (c₀.data.regs regHp) c₀.data.mem dst
      (c₀.data.regs r5) (c₀.data.regs r11) k d)
    hL0 (fun _ _ => le_rfl) (fun _ h => h)
    (fun _ _ _ h => ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
    (fun _ _ c h => tget_step _ _ _ _ _ _ _ _ _ c h)
  rw [hbl] at hL
  have hSL := seq_det hS hL (fun c _ hP _ => by
    obtain ⟨hpre, -, hrm, hrn⟩ := hP
    obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
    obtain ⟨-, hx1, hx2, hall⟩ := hrm
    obtain ⟨hn1, hn2⟩ := hrn
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := tgetSetup_exec w dst c
    simp only [Nat.add_assoc] at e5 e8 e10
    have hh1 := hh 1 (by omega)
    unfold Fits at hh1 hn2
    rw [← hn1] at hn2
    refine ⟨rfl, rfl, rfl, by rw [e4, e2], rfl, e6, e7, rfl, e9, le_rfl, by rw [e3]; omega,
      by rw [e5, e3]; omega, by rw [e8]; exact hn2, ?_, ?_⟩
    · rw [e10, e5, e1]
    · rw [e10, e1, e3, e8]; exact (hall _ hn2).1)
  have hF := straight_det (spec := spec) (w := w) (M := M) tgetFin hF0
  have hAll := seq_det hSL hF (fun c _ hP hq => by
    obtain ⟨-, hI⟩ := hq
    obtain ⟨-, hhp, -, -, h5, h6, -, -, -, -, hhp1, hx, -, -, ht⟩ := hI
    have := triePathBelow_le ht
    exact tgetFin_safe w _ _ _ h6 h5 rfl (by omega) (by omega))
  have e26 : 11 + (7 + 2) + tgetFin.length = 26 := rfl
  rw [e26] at hAll
  refine hAll.mono (fun _ h => h) ?_ (by simp only [Nat.reduceAdd]; omega)
  rintro c c' ⟨-, hpre⟩ ⟨hpc, rfl, ⟨-, hI⟩, -⟩
  refine ⟨hpc, rfl, by simp [execs_queries, loopFn_queries], ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := tgetSetup_exec w dst c
  simp only [Nat.add_assoc] at e5 e8 e10
  obtain ⟨g1, g2, g3, g4, g5, g6, -, g8, -, -, hhp1, hx, hi, gf, gt⟩ := hI
  obtain ⟨f1, f2, f3⟩ := tgetFin_exec _ _ _ _ g6 g5 rfl g4
  obtain ⟨hpre', -, hrm, hrn⟩ := hpre
  obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre'
  obtain ⟨-, hx1, hx2, hall⟩ := hrm
  obtain ⟨hn1, hn2⟩ := hrn
  rw [e1, e5, e8, hn1] at gf
  rw [← hn1] at hn2
  have hval := tblWord_fin gf
  simp only [FinPost]
  rw [f1, f2, f3, g1, g2, g3, e1, e2, e3, e5]
  refine ⟨rfl, le_rfl, by omega, fun a ha hne => Function.update_of_ne hne _ _, ?_⟩
  rw [Function.update_self, ← hval]
  have hag : AgreeOn hb (c.data.regs regHp) c.data.mem
      (Function.update c.data.mem (c.data.regs regFp + dst)
        (tblWord w c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))) n)) := by
    intro a h1 h2
    rw [Function.update_of_ne (by omega)]
  rw [hval] at hag ⊢
  exact Repr_transfer w enc hag le_rfl t _ _ (by rw [← hval]; exact (hall n (by rw [hn1] at hn2; exact hn2)).2)

/-- **`tget`.** The table into slot `dst + 1`, the index into `dst + 2` (`Loop.binaryBlock`), then
`tgetTail`: 26 instructions, time `9 * w + 18`, no allocation. -/
theorem tget_ok {Γ : List (Ty S)} {t : Ty S} {o lm li : Nat} {m : Expr O Γ (.tbl t)}
    {i : Expr O Γ .nat} {offs : Slots} {dst room : Nat} {tm ti : Env Γ → Nat} (hroom : 3 ≤ room)
    (hm : ExprOK w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOK w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (hp : BlockAt p (o + lm + li) (tgetTail w dst (o + lm + li))) :
    ExprOK w M enc p o (lm + li + 26) (.tget m i) offs dst room
      (fun ρ => tm ρ + ti ρ + (9 * w + 18)) :=
  binaryBlock (.tget m i) m i offs dst room o lm li 26 (9 * w + 18) tm ti
    (tgetG w dst (o + lm + li)) hroom hm hi (fun _ h => ⟨h.1, h.2⟩)
    (fun ρ hb => tgetTail_spec t ρ offs hb dst room (o + lm + li) (m.eval ρ) (i.eval ρ) _ hroom hp)

end TgetSpec

/-! ## `tset` -/

theorem shr_succ_eq {i j k : Nat} (h : j >>> k = i >>> k) : j >>> (k + 1) = i >>> (k + 1) := by
  rw [Nat.shiftRight_succ, Nat.shiftRight_succ, h]

theorem shr_eq_of {i j k : Nat} (h : j >>> (k + 1) = i >>> (k + 1))
    (hb : (j >>> k) &&& 1 = (i >>> k) &&& 1) : j >>> k = i >>> k := by
  rw [Nat.shiftRight_succ, Nat.shiftRight_succ] at h
  rw [Nat.and_one_is_mod, Nat.and_one_is_mod] at hb
  omega

theorem bit_ne {i j k : Nat} (h : j >>> (k + 1) = i >>> (k + 1)) (hne : j >>> k ≠ i >>> k) :
    (j >>> k) &&& 1 = 1 - ((i >>> k) &&& 1) := by
  rw [Nat.shiftRight_succ, Nat.shiftRight_succ] at h
  rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
  generalize j >>> k = J at h hne ⊢
  generalize i >>> k = I at h hne ⊢
  omega

theorem bit_le (i k : Nat) : (i >>> k) &&& 1 ≤ 1 := Nat.and_le_right

theorem shr_w {w j : Nat} (h : j < 2 ^ w) : j >>> w = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem trieFind_some_mem {mem : Nat → Nat} {hb hp j b : Nat} :
    ∀ d p, trieFind mem d p j = some b → triePathBelow mem hb hp d p j → hb ≤ b ∧ b + 1 ≤ hp
  | 0, p, h, ht => by
      simp only [trieFind] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [triePathBelow] at ht; exact ht (by assumption)
  | d + 1, p, h, ht => by
      simp only [trieFind] at h
      split at h
      · simp at h
      · simp only [triePathBelow] at ht
        exact trieFind_some_mem d _ h (ht (by assumption)).2.2

theorem trie_stable {mem mem' : Nat → Nat} {hb hp H j : Nat}
    (hag : ∀ a, hb ≤ a → a < hp → mem' a = mem a) (hH : hp ≤ H) :
    ∀ d p, triePathBelow mem hb hp d p j →
      trieFind mem' d p j = trieFind mem d p j ∧ triePathBelow mem' hb H d p j
  | 0, p, ht => by
      refine ⟨by simp [trieFind], ?_⟩
      simp only [triePathBelow] at ht ⊢
      intro hp0; have := ht hp0; omega
  | d + 1, p, ht => by
      by_cases hp0 : p = 0
      · subst hp0; exact ⟨by simp [trieFind_zero], triePathBelow_zero _ _ _ _ _⟩
      · simp only [triePathBelow] at ht
        obtain ⟨h1, h2, h3⟩ := ht hp0
        have hm : mem' (p + if j.testBit d then 1 else 0) = mem (p + if j.testBit d then 1 else 0) :=
          hag _ (by omega) (by split <;> omega)
        obtain ⟨ih1, ih2⟩ := trie_stable hag hH d _ h3
        refine ⟨?_, ?_⟩
        · simp only [trieFind, hp0, ite_false, hm]; rw [← hm] at ih1 ⊢; rw [hm] at ih1 ⊢; exact ih1
        · simp only [triePathBelow]; intro _; exact ⟨h1, by omega, by rw [hm]; exact ih2⟩

theorem trieFind_node (mem : Nat → Nat) (k q j : Nat) (hq : q ≠ 0) :
    trieFind mem (k + 1) q j = trieFind mem k (mem (q + ((j >>> k) &&& 1))) j := by
  rw [trieFind_step, Nat.div_self (Nat.pos_of_ne_zero hq), Nat.mul_one]

theorem tPB_node {mem : Nat → Nat} {hb H k q j : Nat} (_hq : q ≠ 0) (h1 : hb ≤ q) (h2 : q + 2 ≤ H)
    (h : triePathBelow mem hb H k (mem (q + ((j >>> k) &&& 1))) j) :
    triePathBelow mem hb H (k + 1) q j := by
  simp only [triePathBelow]; intro _
  refine ⟨h1, h2, ?_⟩
  rw [shiftAnd_one] at h; exact h

@[expose] def tsetSetup (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2,
   .const r6 1, .bin .add r7 r2 r6, .load r5 r7,
   .bin .add r7 r7 r6, .load r11 r7,
   .copy r13 regHp,
   .load r8 r5, .bin .add r7 r5 r6, .load r3 r7, .store r13 r8,
   .const r12 2, .bin .add r12 r13 r12,
   .bin .add r7 r12 r6, .bin .add r8 r13 r6, .store r8 r7,
   .const r9 0, .store r12 r9,
   .const r7 3, .bin .add regHp regHp r7,
   .const r4 w, .const r15 2]

@[expose] def tsetBody : List (RAMInstr numRegs) :=
  [.bin .sub r4 r4 r6,
   .bin .shiftRight r7 r11 r4, .bin .and r7 r7 r6,
   .bin .div r10 r3 r3,
   .bin .add r8 r3 r7, .load r8 r8, .bin .mul r8 r8 r10,
   .bin .sub r14 r6 r7,
   .bin .add r5 r3 r14, .bin .mul r5 r5 r10,
   .bin .sub r10 r6 r10, .bin .mul r10 r10 r12, .bin .add r5 r5 r10,
   .load r5 r5,
   .bin .add r10 regHp r14, .store r10 r5,
   .bin .add r10 regHp r15, .bin .add r14 regHp r7, .store r14 r10,
   .bin .add regHp regHp r15, .copy r3 r8]

@[expose] def tsetFin : List (RAMInstr numRegs) :=
  [.const r7 3, .bin .add r7 r2 r7, .load r7 r7, .store regHp r7, .bin .add regHp regHp r6,
   .store r2 r13]

theorem tsetSetup_exec (w dst : Nat) (c : RAMCfg numRegs) :
    (execs (tsetSetup w dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (tsetSetup w dst) c).data.regs regHp = c.data.regs regHp + 3 ∧
    (execs (tsetSetup w dst) c).data.regs r2 = c.data.regs regFp + dst ∧
    (execs (tsetSetup w dst) c).data.regs r6 = 1 ∧
    (execs (tsetSetup w dst) c).data.regs r9 = 0 ∧
    (execs (tsetSetup w dst) c).data.regs r11 = c.data.mem (c.data.regs regFp + (dst + 2)) ∧
    (execs (tsetSetup w dst) c).data.regs r12 = c.data.regs regHp + 2 ∧
    (execs (tsetSetup w dst) c).data.regs r13 = c.data.regs regHp ∧
    (execs (tsetSetup w dst) c).data.regs r15 = 2 ∧
    (execs (tsetSetup w dst) c).data.regs r4 = w ∧
    (execs (tsetSetup w dst) c).data.regs r3 =
      c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) ∧
    (execs (tsetSetup w dst) c).data.mem = Function.update (Function.update
      (Function.update c.data.mem (c.data.regs regHp)
        (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))))
        (c.data.regs regHp + 1) (c.data.regs regHp + 3)) (c.data.regs regHp + 2) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [tsetSetup, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r8,
    r9, r11, r12, r13, r15, regFp, regHp, Nat.add_assoc]

theorem tsetSetup_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + (dst + 2)))
    (hx : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (hX : Fits w (c.data.regs regHp + 3)) :
    SafeAll w (tsetSetup w dst) c := by
  simp only [Fits, regFp, regHp] at h1 h2 hx hX
  have hw2 : 4 ≤ 2 ^ w := by omega
  have hw : 2 ≤ w := by
    rcases w with _ | _ | w
    · simp at hw2
    · simp at hw2
    · omega
  simp [tsetSetup, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    r5, r6, r7, r8, r9, r11, r12, r13, r15, regFp, regHp, Fits, Nat.add_assoc]
  have := Nat.lt_two_pow_self (n := w)
  refine ⟨?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
    (try refine ⟨?_, ?_⟩) <;> omega

theorem tsetBody_exec (c : RAMCfg numRegs) (k P i Z q : Nat)
    (h4 : c.data.regs r4 = k + 1) (h6 : c.data.regs r6 = 1) (h3 : c.data.regs r3 = P)
    (h11 : c.data.regs r11 = i) (h12 : c.data.regs r12 = Z) (h15 : c.data.regs r15 = 2)
    (hq : c.data.regs regHp = q) :
    (execs tsetBody c).data.mem = Function.update (Function.update c.data.mem
      (q + (1 - ((i >>> k) &&& 1)))
      (c.data.mem ((P + (1 - ((i >>> k) &&& 1))) * (P / P) + (1 - P / P) * Z)))
      (q + ((i >>> k) &&& 1)) (q + 2) ∧
    (execs tsetBody c).data.regs regFp = c.data.regs regFp ∧
    (execs tsetBody c).data.regs regHp = q + 2 ∧
    (execs tsetBody c).data.regs r2 = c.data.regs r2 ∧
    (execs tsetBody c).data.regs r6 = 1 ∧
    (execs tsetBody c).data.regs r9 = c.data.regs r9 ∧
    (execs tsetBody c).data.regs r11 = i ∧
    (execs tsetBody c).data.regs r12 = Z ∧
    (execs tsetBody c).data.regs r13 = c.data.regs r13 ∧
    (execs tsetBody c).data.regs r15 = 2 ∧
    (execs tsetBody c).data.regs r4 = k ∧
    (execs tsetBody c).data.regs r3 = c.data.mem (P + ((i >>> k) &&& 1)) * (P / P) := by
  simp [r3, r4, r6, r11, r12, r15, regHp] at h4 h6 h3 h11 h12 h15 hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [tsetBody, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r8,
    r9, r10, r11, r12, r13, r14, r15, regFp, regHp, h4, h6, h3, h11, h12, h15, hq]

theorem tsetBody_safe (w : Nat) (c : RAMCfg numRegs) (k P i Z q : Nat)
    (h4 : c.data.regs r4 = k + 1) (h6 : c.data.regs r6 = 1) (h3 : c.data.regs r3 = P)
    (h11 : c.data.regs r11 = i) (h12 : c.data.regs r12 = Z) (h15 : c.data.regs r15 = 2)
    (hq : c.data.regs regHp = q) (hk : k < 2 ^ w) (hP : P + 1 < 2 ^ w) (hi : i < 2 ^ w)
    (hZ : Z < 2 ^ w) (hq2 : q + 2 < 2 ^ w)
    (hnf : c.data.mem (P + ((i >>> k) &&& 1)) * (P / P) < 2 ^ w) :
    SafeAll w tsetBody c := by
  simp [r3, r4, r6, r11, r12, r15, regHp] at h4 h6 h3 h11 h12 h15 hq
  rw [Nat.and_one_is_mod] at hnf
  have h2 := Nat.mod_lt (i >>> k) (by decide : 2 > 0)
  have hsh := lt_of_le_of_lt (Nat.shiftRight_le i k) hi
  have hsh' : i / 2 ^ k < 2 ^ w := by rw [← Nat.shiftRight_eq_div_pow]; exact hsh
  have h2' : i / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2'' : i >>> k % 2 = i / 2 ^ k % 2 := by rw [Nat.shiftRight_eq_div_pow]
  rcases Nat.eq_zero_or_pos P with rfl | hP0
  · simp [tsetBody, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r3, r4,
      r5, r6, r7, r8, r10, r11, r12, r14, r15, regHp, Fits, h4, h6, h3, h11, h12,
      h15, hq]
    refine ⟨?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
      (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> (try omega)
    all_goals (rintro rfl; simp at hq2)
  · simp [tsetBody, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r3, r4,
      r5, r6, r7, r8, r10, r11, r12, r14, r15, regHp, Fits, h4, h6, h3, h11, h12,
      h15, hq, Nat.div_self hP0]
    simp [Nat.div_self hP0] at hnf
    refine ⟨?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
      (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> (try omega)
    all_goals (rintro rfl; simp at hq2)

/-- Continuation hypothesis of the `tset` path copy: below node `q` (depth `k`), the indices on
`i`'s path find the new trie `T[i ↦ L]`. -/
@[expose] def TsetHyp (w : Nat) (mem : Nat → Nat) (hb H i k q L : Nat) (T : Nat → Option Nat) : Prop :=
  ∀ j, j < 2 ^ w → j >>> k = i >>> k →
    trieFind mem k q j = (if j = i then some L else T j) ∧ triePathBelow mem hb H k q j

/-- The path built so far: any completion below `q` makes the new root `X + 3` find `T[i ↦ L]`. -/
@[expose] def NewPath (w : Nat) (mc : Nat → Nat) (hb X i k q L root : Nat) (mem0 : Nat → Nat) : Prop :=
  ∀ (mem' : Nat → Nat) (H : Nat), (∀ a, hb ≤ a → a < q → mem' a = mc a) → q ≤ H →
    TsetHyp w mem' hb H i k q L (fun j => trieFind mem0 w root j) →
    TsetHyp w mem' hb H i w (X + 3) L (fun j => trieFind mem0 w root j)

/-- The old node `P` at depth `k` on `i`'s path. -/
@[expose] def OldPath (w : Nat) (mem0 : Nat → Nat) (hb X i k P root : Nat) : Prop :=
  ∀ j, j < 2 ^ w → j >>> k = i >>> k →
    trieFind mem0 k P j = trieFind mem0 w root j ∧ triePathBelow mem0 hb X k P j

theorem old_step {w : Nat} {mem0 : Nat → Nat} {hb X i k P root : Nat}
    (hold : OldPath w mem0 hb X i (k + 1) P root) :
    OldPath w mem0 hb X i k (mem0 (P + ((i >>> k) &&& 1)) * (P / P)) root := by
  intro j hj h
  obtain ⟨hf, ht⟩ := hold j hj (shr_succ_eq h)
  have hb : (j >>> k) &&& 1 = (i >>> k) &&& 1 := by rw [h]
  rw [← hb]
  exact ⟨by rw [← trieFind_step, hf], triePathBelow_step _ _ _ _ _ _ ht⟩

theorem old_node {w : Nat} {mem0 : Nat → Nat} {hb X i k P root : Nat} (hi : i < 2 ^ w)
    (hold : OldPath w mem0 hb X i (k + 1) P root) (hP : P ≠ 0) : hb ≤ P ∧ P + 2 ≤ X := by
  have ht := (hold i hi rfl).2
  simp only [triePathBelow] at ht
  obtain ⟨h1, h2, -⟩ := ht hP
  exact ⟨h1, h2⟩

theorem old_le {w : Nat} {mem0 : Nat → Nat} {hb X i k P root : Nat} (hi : i < 2 ^ w)
    (hold : OldPath w mem0 hb X i k P root) : P ≤ X :=
  triePathBelow_le (hold i hi rfl).2

theorem sib_ok {w : Nat} {mem0 mc mem' : Nat → Nat} {hb X H i k P root Z : Nat}
    (hold : OldPath w mem0 hb X i (k + 1) P root)
    (hmc : ∀ a, hb ≤ a → a < X → mc a = mem0 a) (hZ : mc Z = 0)
    (hag : ∀ a, hb ≤ a → a < X → mem' a = mem0 a) (hXH : X ≤ H)
    {j : Nat} (hj : j < 2 ^ w) (h1 : j >>> (k + 1) = i >>> (k + 1)) (hne : j >>> k ≠ i >>> k) :
    trieFind mem' k (mc ((P + (1 - ((i >>> k) &&& 1))) * (P / P) + (1 - P / P) * Z)) j =
      trieFind mem0 w root j ∧
    triePathBelow mem' hb H k (mc ((P + (1 - ((i >>> k) &&& 1))) * (P / P) + (1 - P / P) * Z))
      j := by
  obtain ⟨hf, ht⟩ := hold j hj h1
  have hbit := bit_ne h1 hne
  rcases Nat.eq_zero_or_pos P with rfl | hP0
  · simp only [Nat.div_zero, Nat.mul_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_add, hZ]
    rw [trieFind_zero] at hf
    exact ⟨by rw [trieFind_zero, ← hf], triePathBelow_zero _ _ _ _ _⟩
  · rw [Nat.div_self hP0, Nat.mul_one, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    have ht0 := ht
    simp only [triePathBelow] at ht0
    obtain ⟨hp1, hp2, -⟩ := ht0 (by omega)
    have ht' := triePathBelow_step _ _ _ _ _ _ ht
    rw [trieFind_step] at hf
    rw [hbit, Nat.div_self hP0, Nat.mul_one] at ht' hf
    have hm : mc (P + (1 - ((i >>> k) &&& 1))) = mem0 (P + (1 - ((i >>> k) &&& 1))) :=
      hmc _ (by omega) (by have := bit_le i k; omega)
    rw [hm]
    obtain ⟨e1, e2⟩ := trie_stable hag hXH k _ ht'
    exact ⟨by rw [e1, hf], e2⟩

theorem new_step {w : Nat} {mc mem0 : Nat → Nat} {hb X i k q L root P Z : Nat}
    (hb0 : 0 < hb) (hX : hb ≤ X) (hXq : X ≤ q)
    (hnew : NewPath w mc hb X i (k + 1) q L root mem0)
    (hold : OldPath w mem0 hb X i (k + 1) P root)
    (hmc : ∀ a, hb ≤ a → a < X → mc a = mem0 a) (hZ : mc Z = 0) :
    NewPath w (Function.update (Function.update mc (q + (1 - ((i >>> k) &&& 1)))
        (mc ((P + (1 - ((i >>> k) &&& 1))) * (P / P) + (1 - P / P) * Z)))
        (q + ((i >>> k) &&& 1)) (q + 2)) hb X i k (q + 2) L root mem0 := by
  intro mem' H hag hqH hyp
  have hbi := bit_le i k
  have hne01 : q + (1 - ((i >>> k) &&& 1)) ≠ q + ((i >>> k) &&& 1) := by omega
  refine hnew mem' H (fun a h1 h2 => by
    rw [hag a h1 (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (by omega) ?_
  intro j hj hjk
  have hq0 : q ≠ 0 := by omega
  have hbj := bit_le j k
  rw [trieFind_node mem' k q j hq0]
  have hv := hag (q + ((j >>> k) &&& 1)) (by omega) (by omega)
  by_cases hb : (j >>> k) &&& 1 = (i >>> k) &&& 1
  · have hjk' := shr_eq_of hjk hb
    rw [hb, Function.update_self] at hv
    obtain ⟨e1, e2⟩ := hyp j hj hjk'
    rw [hb, hv]
    exact ⟨e1, tPB_node hq0 (by omega) (by omega) (by rw [hb, hv]; exact e2)⟩
  · have hne : j >>> k ≠ i >>> k := fun h => hb (by rw [h])
    have hji : j ≠ i := fun h => hne (by rw [h])
    have hb' : (j >>> k) &&& 1 = 1 - ((i >>> k) &&& 1) := by omega
    rw [hb', Function.update_of_ne hne01, Function.update_self] at hv
    obtain ⟨e1, e2⟩ := sib_ok (mem' := mem') (H := H) hold hmc hZ
      (fun a h1 h2 => by
        rw [hag a h1 (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hmc a h1 h2]) (by omega) hj hjk hne
    rw [hb', hv]; simp only [hji, ite_false]
    exact ⟨e1, tPB_node hq0 (by omega) (by omega) (by rw [hb', hv]; exact e2)⟩

theorem new_init {w : Nat} {mc mem0 : Nat → Nat} {hb X i L root : Nat} :
    NewPath w mc hb X i w (X + 3) L root mem0 := fun _ _ _ _ h => h

theorem tblWord_stable {w : Nat} {mem mf : Nat → Nat} {hb hp x j : Nat}
    (hag : ∀ a, hb ≤ a → a < hp → mf a = mem a) (hx1 : hb ≤ x) (hx2 : x + 2 ≤ hp)
    (ht : triePathBelow mem hb hp w (mem (x + 1)) j) :
    tblWord w mf x j = tblWord w mem x j ∧
      trieFind mf w (mf (x + 1)) j = trieFind mem w (mem (x + 1)) j := by
  rw [hag (x + 1) (by omega) (by omega)]
  obtain ⟨e, -⟩ := trie_stable hag le_rfl w _ ht
  refine ⟨?_, e⟩
  unfold tblWord
  rw [hag (x + 1) (by omega) (by omega), e, hag x (by omega) (by omega)]
  split
  · rfl
  · rename_i b h
    have := trieFind_some_mem w _ h ht
    rw [hag b this.1 (by omega)]

theorem TsetHyp.congr {w : Nat} {mem : Nat → Nat} {hb H i k q L : Nat} {T T' : Nat → Option Nat}
    (h : TsetHyp w mem hb H i k q L T) (hT : ∀ j, j < 2 ^ w → T j = T' j) :
    TsetHyp w mem hb H i k q L T' := fun j hj hs => by
  rw [← hT j hj]; exact h j hj hs

theorem tset_hyp0 {w : Nat} {mf : Nat → Nat} {hb i L : Nat} {T : Nat → Option Nat} (hL : hb ≤ L)
    (hL0 : L ≠ 0) : TsetHyp w mf hb (L + 1) i 0 L L T := by
  intro j _ hs
  simp only [Nat.shiftRight_zero] at hs
  subst hs
  refine ⟨by simp [trieFind, hL0], ?_⟩
  simp only [triePathBelow]; intro _; omega

section TsetRepr

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem tset_final {t : Ty S} (m : (Ty.tbl t).denote) (av : t.denote) {orig mf : Nat → Nat}
    {hb X L x i : Nat} (hX : hb ≤ X) (hXL : X + 3 ≤ L)
    (hag : ∀ a, hb ≤ a → a < X → mf a = orig a) (hmX : mf X = orig x) (hmX1 : mf (X + 1) = X + 3)
    (hL : Repr w enc hb (L + 1) mf t av (mf L))
    (hrm : Repr w enc hb X orig (.tbl t) m x)
    (hhyp : TsetHyp w mf hb (L + 1) i w (X + 3) L (fun j => trieFind orig w (orig (x + 1)) j))
    (hi : i < 2 ^ w) :
    Repr w enc hb (L + 1) mf (.tbl t) (fun j => if j = i then av else m j) X := by
  obtain ⟨-, hx1, hx2, hall⟩ := hrm
  refine ⟨by omega, hX, by omega, fun j hj => ?_⟩
  obtain ⟨e1, e2⟩ := hhyp j hj (by rw [shr_w hj, shr_w hi])
  rw [hmX1]
  refine ⟨e2, ?_⟩
  unfold tblWord
  rw [hmX1, e1]
  by_cases hji : j = i
  · subst hji; simpa using hL
  · simp only [hji, ite_false]
    obtain ⟨ht, hr⟩ := hall j hj
    unfold tblWord at hr
    have htr : ∀ y, Repr w enc hb X orig t (m j) y → Repr w enc hb (L + 1) mf t (m j) y :=
      fun y hr' => Repr_transfer w enc (fun a h1 h2 => hag a h1 h2) (by omega) t _ y hr'
    rcases hfd : trieFind orig w (orig (x + 1)) j with _ | b
    · rw [hfd] at hr; simp only; rw [hmX]; exact htr _ hr
    · rw [hfd] at hr
      have := trieFind_some_mem w _ hfd ht
      simp only; rw [hag b this.1 (by omega)]; exact htr _ hr

end TsetRepr

theorem tsetFin_exec (c : RAMCfg numRegs) (a X L : Nat) (h6 : c.data.regs r6 = 1)
    (h2 : c.data.regs r2 = a) (h13 : c.data.regs r13 = X) (hL : c.data.regs regHp = L) :
    (execs tsetFin c).data.mem =
      Function.update (Function.update c.data.mem L (c.data.mem (a + 3))) a X ∧
    (execs tsetFin c).data.regs regFp = c.data.regs regFp ∧
    (execs tsetFin c).data.regs regHp = L + 1 := by
  simp [r2, r6, r13, regHp] at h6 h2 h13 hL
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [tsetFin, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r6, r7, r13, regFp, regHp,
    h6, h2, h13, hL]

theorem tsetFin_safe (w : Nat) (c : RAMCfg numRegs) (a L : Nat) (h6 : c.data.regs r6 = 1)
    (h2 : c.data.regs r2 = a) (hL : c.data.regs regHp = L) (ha : a + 3 < 2 ^ w)
    (hL1 : L + 1 < 2 ^ w) (h3 : 3 < 2 ^ w) : SafeAll w tsetFin c := by
  simp [r2, r6, regHp] at h6 h2 hL
  simp [tsetFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r6, r7, r13,
    regHp, Fits, h6, h2, hL]
  omega

/-- Loop invariant of the `tset` path copy with `k` levels left (`mem0`, `root`: entry memory and
old root). -/
@[expose] def TsetInv (w hb fp dst X i : Nat) (mem0 : Nat → Nat) (root k : Nat) (d : RAMData numRegs) :
    Prop :=
  d.regs regFp = fp ∧ d.regs regHp = X + 3 + 2 * (w - k) ∧ d.regs r2 = fp + dst ∧
  d.regs r6 = 1 ∧ d.regs r9 = 0 ∧ d.regs r11 = i ∧ d.regs r12 = X + 2 ∧ d.regs r13 = X ∧
  d.regs r15 = 2 ∧ d.regs r4 = k ∧ k ≤ w ∧ i < 2 ^ w ∧ 0 < hb ∧ hb ≤ X ∧
  X + 2 * w + 4 < 2 ^ w ∧ (∀ a, a < X + 3 → d.mem a = mem0 a) ∧ mem0 (X + 2) = 0 ∧
  OldPath w mem0 hb X i k (d.regs r3) root ∧
  NewPath w d.mem hb X i k (X + 3 + 2 * (w - k)) (X + 3 + 2 * w) root mem0

theorem tset_step (w hb fp dst X i : Nat) (mem0 : Nat → Nat) (root k : Nat) (c : RAMCfg numRegs)
    (h : TsetInv w hb fp dst X i mem0 root (k + 1) c.data) :
    SafeAll w tsetBody c ∧ TsetInv w hb fp dst X i mem0 root k (execs tsetBody c).data := by
  obtain ⟨hfp, hhp, h2, h6, h9, h11, h12, h13, h15, h4, hkw, hi, hb0, hbX, hfit, hmem, hz, hold,
    hnew⟩ := h
  have hP := old_le hi hold
  have hold' := old_step hold
  have hP' := old_le hi hold'
  have hbi := bit_le i k
  have hm' : c.data.mem (c.data.regs r3 + ((i >>> k) &&& 1)) * (c.data.regs r3 / c.data.regs r3) =
      mem0 (c.data.regs r3 + ((i >>> k) &&& 1)) * (c.data.regs r3 / c.data.regs r3) := by
    rcases Nat.eq_zero_or_pos (c.data.regs r3) with h0 | h0
    · rw [h0]; simp
    · obtain ⟨-, hP2⟩ := old_node hi hold (by omega)
      rw [hmem _ (by omega)]
  have hk : k < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
  have hq : X + 3 + 2 * (w - (k + 1)) + 2 = X + 3 + 2 * (w - k) := by omega
  obtain ⟨e1, e2, e3, e4, e6, e9, e11, e12, e13, e15, e4', e3'⟩ :=
    tsetBody_exec c k _ i (X + 2) _ h4 h6 rfl h11 h12 h15 hhp
  refine ⟨tsetBody_safe w c k _ i (X + 2) _ h4 h6 rfl h11 h12 h15 hhp hk (by omega) hi (by omega)
    (by omega) (by rw [hm']; omega), ?_⟩
  refine ⟨by rw [e2, hfp], by rw [e3, hq], by rw [e4, h2], e6, by rw [e9, h9], e11, e12,
    by rw [e13, h13], e15, e4', by omega, hi, hb0, hbX, hfit, fun a ha => ?_, hz, ?_, ?_⟩
  · rw [e1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem a ha]
  · rw [e3', hm']; exact hold'
  · rw [e1, ← hq]
    exact new_step hb0 hbX (by omega) hnew hold (fun a h1 h2 => hmem a (by omega))
      (by rw [hmem _ (by omega), hz])

/-- Finisher of `tset` at offset `o`: header, the `w`-level path copy, leaf box and store. -/
@[expose] def tsetTail (w dst o : Nat) : List (RAMInstr numRegs) :=
  tsetSetup w dst ++ loopCode r4 r9 (o + 23) tsetBody ++ tsetFin

theorem tsetTail_length (w dst o : Nat) : (tsetTail w dst o).length = 52 := by
  simp [tsetTail, tsetSetup, loopCode_length, tsetBody, tsetFin]

section TsetSpec

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- Entry facts of the `tset` finisher. -/
@[expose] def TsetPre {Γ : List (Ty S)} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (ρ : Env Γ) (offs : Slots) (hb dst room : Nat) (m : (Ty.tbl t).denote) (n : Nat)
    (av : t.denote) (X : Prop) (c : RAMCfg numRegs) : Prop :=
  FramePre w enc ρ offs hb dst room (23 * w + 30) c ∧ X ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem (.tbl t) m
      (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem .nat n
      (c.data.mem (c.data.regs regFp + (dst + 2))) ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem t av
      (c.data.mem (c.data.regs regFp + (dst + 3)))

/-- Model of the `tset` finisher. -/
@[expose] def tsetG (w dst o : Nat) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs tsetFin (loopFn (o + 23) (o + 23 + 21 + 2) tsetBody w (execs (tsetSetup w dst) c))

theorem tsetTail_spec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ)
    (offs : Slots) (hb dst room o : Nat) (m : (Ty.tbl t).denote) (n : Nat) (av : t.denote)
    (X : Prop) (hroom : 4 ≤ room) (hp : BlockAt p o (tsetTail w dst o)) :
    BlockSpec (spec := spec) w M p o 52 (TsetPre w enc t ρ offs hb dst room m n av X)
      (fun c c' => c' = tsetG w dst o c ∧ c'.queries = c.queries ∧
        FinPost w enc (.tbl t) hb dst (23 * w + 30) (fun j => if j = n then av else m j) c c')
      (23 * w + 30) (fun c => pure (some (tsetG w dst o c))) := by
  have hS0 := BlockAt.left (BlockAt.left hp)
  have hL0 := BlockAt.right (BlockAt.left hp)
  have hF0 := BlockAt.right hp
  have hsl : (tsetSetup w dst).length = 23 := rfl
  have hbl : tsetBody.length = 21 := rfl
  rw [hsl] at hL0
  rw [List.length_append, hsl, loopCode_length, hbl] at hF0
  have hS := (straight_det (spec := spec) (w := w) (M := M) (tsetSetup w dst) hS0).mono
    (Pre' := fun c => c.pc = o ∧ TsetPre w enc t ρ offs hb dst room m n av X c)
    (fun c h => by
      obtain ⟨hpc, hpre, -, hrm, -, -⟩ := h
      obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
      obtain ⟨-, hx1, hx2, -⟩ := hrm
      exact ⟨hpc, tsetSetup_safe w dst c (hk 0 (by omega)).1 (hk 2 (by omega)).2
        (by have := hh 0 (by omega); unfold Fits at this ⊢; omega)
        (hh 3 (by omega))⟩)
    (fun _ _ _ h => h) le_rfl
  rw [hsl] at hS
  have hL := loop_det (spec := spec) (w := w) (M := M) (p := p) (o := o + 23) r4 r9 tsetBody w
    (fun _ => w)
    (fun c => TsetInv w hb (c.data.regs regFp) dst (c.data.regs r13) (c.data.regs r11) c.data.mem
      (c.data.regs r3) w c.data)
    (fun c₀ k d => TsetInv w hb (c₀.data.regs regFp) dst (c₀.data.regs r13) (c₀.data.regs r11)
      c₀.data.mem (c₀.data.regs r3) k d)
    hL0 (fun _ _ => le_rfl) (fun _ h => h)
    (fun _ _ _ h => ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.1⟩)
    (fun _ _ c h => tset_step _ _ _ _ _ _ _ _ _ c h)
  rw [hbl] at hL
  have hSL := seq_det hS hL (fun c _ hP _ => by
    obtain ⟨hpre, -, hrm, hrn, -⟩ := hP
    obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
    obtain ⟨-, hx1, hx2, hall⟩ := hrm
    obtain ⟨hn1, hn2⟩ := hrn
    obtain ⟨e1, e2, e3, e6, e9, e11, e12, e13, e15, e4, e3', em⟩ := tsetSetup_exec w dst c
    have hfit := hh (23 * w + 30) le_rfl
    unfold Fits at hfit hn2
    rw [← hn1] at hn2
    have hag : ∀ a, hb ≤ a → a < c.data.regs regHp →
        (execs (tsetSetup w dst) c).data.mem a = c.data.mem a := by
      intro a h1 h2
      rw [em, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    refine ⟨rfl, by rw [e2, e13]; simp, rfl, e6, e9, rfl, by rw [e12, e13], rfl, e15, e4, le_rfl,
      by rw [e11]; exact hn2, hb0, by rw [e13]; exact hbh, by rw [e13]; omega,
      fun _ _ => rfl, by rw [e13, em]; simp, ?_, ?_⟩
    · intro j hj hs
      have ht := (hall j hj).1
      obtain ⟨-, e⟩ := trie_stable hag le_rfl w _ ht
      refine ⟨rfl, ?_⟩
      rw [e3', e13]
      rw [← hag _ (by omega) (by omega)] at e ⊢
      exact e
    · rw [e13]; simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact new_init)
  have hF := straight_det (spec := spec) (w := w) (M := M) tsetFin hF0
  have hAll := seq_det hSL hF (fun c _ hP hq => by
    obtain ⟨-, hI⟩ := hq
    obtain ⟨-, hhp, h2, h6, -, -, -, -, -, -, -, -, -, -, hfit, -⟩ := hI
    obtain ⟨hpre, -, -, -, -⟩ := hP
    obtain ⟨hk, -, -, hw, -⟩ := pre_fits hpre
    obtain ⟨e1, e2, e3, -, -, -, -, e13, -⟩ := tsetSetup_exec w dst c
    rw [e1] at h2
    rw [e13, Nat.sub_zero] at hhp
    exact tsetFin_safe w _ _ _ h6 h2 hhp (by have := (hk 3 (by omega)).2; unfold Fits at this; omega)
      (by omega) (by omega))
  have e52 : 23 + (21 + 2) + tsetFin.length = 52 := rfl
  rw [e52] at hAll
  refine hAll.mono (fun _ h => h) ?_ (by simp only [Nat.reduceAdd]; omega)
  rintro c c' ⟨-, hpre⟩ ⟨hpc, rfl, ⟨-, hI⟩, -⟩
  refine ⟨hpc, rfl, by simp [execs_queries, loopFn_queries], ?_⟩
  obtain ⟨e1, e2, e3, e6, e9, e11, e12, e13, e15, e4, e3', em⟩ := tsetSetup_exec w dst c
  obtain ⟨g1, g2, g3, g6, -, -, -, g13, -, -, -, -, -, hbX, hfit, gmem, -, -, gnew⟩ := hI
  obtain ⟨hpre', -, hrm, hrn, hra⟩ := hpre
  obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre'
  obtain ⟨hn1, hn2⟩ := hrn
  rw [e1] at g1 g3
  rw [e13] at g2 g13 gnew gmem
  rw [e11, hn1, e3'] at gnew
  simp only [Nat.sub_zero] at g2 gnew
  obtain ⟨f1, f2, f3⟩ := tsetFin_exec _ _ _ _ g6 g3 g13 g2
  have hM0 : ∀ a, a < c.data.regs regHp → (execs (tsetSetup w dst) c).data.mem a = c.data.mem a := by
    intro a ha
    rw [em, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hfit' := hh (23 * w + 30) le_rfl
  unfold Fits at hfit'
  simp only [FinPost]
  rw [f1, f2, f3, g1]
  have hv3 : (loopFn (o + 23) (o + 23 + 21 + 2) tsetBody w (execs (tsetSetup w dst) c)).data.mem
      (c.data.regs regFp + dst + 3) = c.data.mem (c.data.regs regFp + dst + 3) := by
    rw [gmem _ (by omega), hM0 _ (by omega)]
  rw [hv3]
  have hag : ∀ a, hb ≤ a → a < c.data.regs regHp →
      Function.update (Function.update
        (loopFn (o + 23) (o + 23 + 21 + 2) tsetBody w (execs (tsetSetup w dst) c)).data.mem
        (c.data.regs regHp + 3 + 2 * w)
        (c.data.mem (c.data.regs regFp + dst + 3))) (c.data.regs regFp + dst) (c.data.regs regHp) a =
        c.data.mem a := by
    intro a h1 h2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), gmem a (by omega),
      hM0 a h2]
  refine ⟨rfl, by omega, by omega, fun a ha hne => ?_, ?_⟩
  · rw [Function.update_of_ne hne, Function.update_of_ne (by omega), gmem a (by omega), hM0 a ha]
  · rw [Function.update_self]
    refine tset_final m av (orig := c.data.mem) (X := c.data.regs regHp)
      (L := c.data.regs regHp + 3 + 2 * w) hbh (by omega) hag ?_ ?_ ?_ hrm ?_ hn2
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        gmem _ (by omega), em]
      simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        gmem _ (by omega), em]
      simp
    · rw [Function.update_of_ne (by omega), Function.update_self]
      refine Repr_transfer (hp := c.data.regs regHp) (hp' := c.data.regs regHp + 3 + 2 * w + 1)
        w enc hag (by omega) t _ _ ?_
      simpa only [Nat.add_assoc] using hra
    · refine (gnew _ _ (fun a h1 h2 => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) (by omega)
        (tset_hyp0 (by omega) (by omega))).congr (fun j hj => ?_)
      obtain ⟨hag0⟩ := (trie_stable (mem := c.data.mem)
        (mem' := (execs (tsetSetup w dst) c).data.mem) (H := c.data.regs regHp)
        (fun a _ h2 => hM0 a h2) le_rfl w _ ((hrm.2.2.2 j hj).1))
      exact hag0

/-- **`tset`.** The table into slot `dst + 1`, the index into `dst + 2`, the value into `dst + 3`
(`Loop.ternaryBlock`), then `tsetTail`: 52 instructions, time `23 * w + 30`, allocation
`2 * w + 4` words (header, `w` path nodes, leaf box). -/
theorem tset_ok {Γ : List (Ty S)} {t : Ty S} {o lm li la : Nat} {m : Expr O Γ (.tbl t)}
    {i : Expr O Γ .nat} {a : Expr O Γ t} {offs : Slots} {dst room : Nat} {tm ti ta : Env Γ → Nat}
    (hroom : 4 ≤ room)
    (hm : ExprOK w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOK w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (ha : ExprOK w M enc p (o + lm + li) la a offs (dst + 3) (room - 3) ta)
    (hp : BlockAt p (o + lm + li + la) (tsetTail w dst (o + lm + li + la))) :
    ExprOK w M enc p o (lm + li + la + 52) (.tset m i a) offs dst room
      (fun ρ => tm ρ + ti ρ + ta ρ + (23 * w + 30)) :=
  ternaryBlock (.tset m i a) m i a offs dst room o lm li la 52 (23 * w + 30) tm ti ta
    (tsetG w dst (o + lm + li + la)) hroom hm hi ha (fun _ h => ⟨h.1, h.2.1, h.2.2⟩)
    (fun ρ hb => tsetTail_spec t ρ offs hb dst room (o + lm + li + la) (m.eval ρ) (i.eval ρ)
      (a.eval ρ) _ hroom hp)

end TsetSpec

end Computational.Proofs.WordRAM.Compile.Templates.Tables
