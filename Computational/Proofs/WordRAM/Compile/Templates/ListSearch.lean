/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ListLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import

/-!
# Templates.ListSearch: the bounded list searches `findB K l q` and `anyB K l q`

Untrusted. Code, `ExprOK` and `GenOK` lemmas for `findB K l q` (`((l.eval ρ).take K).find? q`) and
`anyB K l q` (`.any`). Layout: `l` into slot `dst + 1`; loop state in slots `dst .. dst + 3`
(`A, cur, rem, elem`), body `q` into `dst + 4` in frame `(dst + 3) :: offs`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ListSearch

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt BlockAt.left
  BlockAt.right BlockAt.singleton)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_data condHolds spec_branch)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameRepr Repr
  FrameDiscipline EnvFitsW ValFitsW exprFitsW cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer
  cellPtr_congr cellPtr_succ execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FinPost seq_det straight_det pre_of_mid
  disc_repr FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK loopX blockAt_cast)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits fits_one)
open Computational.Proofs.WordRAM.Compile.Templates.ListLoops (dwFn dwTime dwTime_eq dw_det
  blockSpec_pointwise)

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

/-! ## Code -/

section Code

variable {w : Nat}

/-- Entry of the search (list header in slot `dst + 1`): `n := K - (K - |l|)`; slot `dst := 0`,
slot `dst + 1 :=` first cell `P₀`, slot `dst + 2 := n`, slot `dst + 3 := mem[(n / n) * P₀]`;
`r2 := fp + dst`, `r10 := n`, `r11 := 1` (for `branch (n < 1)`). All loads precede the stores. -/
@[expose] def entryB (K dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r11 1, .bin .add r3 r2 r11,
   .bin .add r4 r3 r11, .bin .add r5 r4 r11, .load r6 r3, .load r7 r6,
   .bin .add r8 r6 r11, .load r8 r8, .const r12 K, .bin .sub r10 r12 r7,
   .bin .sub r10 r12 r10, .bin .div r13 r10 r10, .bin .mul r9 r13 r8, .load r9 r9,
   .const r13 0, .store r2 r13, .store r3 r8, .store r4 r10, .store r5 r9]

/-- Per-item tail (26 steps) of the search loop (after the body wrote `res` into slot `dst + 4`):
`A' := A + (1 - A) * res * cur`, `cur' := mem[cur + 1]`, `n' := n - 1`,
`x' := mem[(n' / n') * cur']` (all loads precede the stores); `r2 := fp + dst`, `r10 := n'`,
`r11 := 0` (for `branch (0 < n')`). -/
@[expose] def postB (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r11 1, .bin .add r3 r2 r11,
   .bin .add r4 r3 r11, .bin .add r5 r4 r11, .bin .add r6 r5 r11, .load r6 r6,
   .load r7 r2, .load r8 r3, .load r9 r4, .bin .sub r12 r11 r7, .bin .mul r12 r12 r6,
   .bin .mul r12 r12 r8, .bin .add r12 r7 r12, .bin .add r13 r8 r11, .load r13 r13,
   .bin .sub r10 r9 r11, .bin .div r6 r10 r10, .bin .mul r6 r6 r13, .load r6 r6,
   .store r2 r12, .store r3 r13, .store r4 r10, .store r5 r6, .const r11 0]

/-- Exit of `anyB` (3 steps, using `r2 = fp + dst` from `entryB`/`postB`): slot `dst := A / A`. -/
@[expose] def anyExit (_dst : Nat) : List (RAMInstr numRegs) :=
  [.load r7 r2, .bin .div r12 r7 r7, .store r2 r12]

theorem entryB_length (K dst : Nat) : (entryB K dst).length = 21 := rfl
theorem postB_length (dst : Nat) : (postB dst).length = 26 := rfl
theorem anyExit_length (dst : Nat) : (anyExit dst).length = 3 := rfl

private theorem div_self_le_one (n : Nat) : n / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  · rw [Nat.div_self hn]

private theorem mask_mul_lt {w n p : Nat} (hw : 0 < 2 ^ w) (hp : 0 < n → p < 2 ^ w) :
    (n / n) * p < 2 ^ w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [hw]
  · rw [Nat.div_self hn, Nat.one_mul]; exact hp hn

theorem entryB_exec (K dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    let hdr := c.data.mem (fp + (dst + 1))
    let n := K - (K - c.data.mem hdr)
    let P0 := c.data.mem (hdr + 1)
    (execs (entryB K dst) c).data.mem =
      Function.update (Function.update (Function.update (Function.update c.data.mem
        (fp + dst) 0) (fp + (dst + 1)) P0) (fp + (dst + 2)) n)
        (fp + (dst + 3)) (c.data.mem ((n / n) * P0)) ∧
    (execs (entryB K dst) c).data.regs regFp = fp ∧
    (execs (entryB K dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (entryB K dst) c).data.regs r2 = fp + dst ∧
    (execs (entryB K dst) c).data.regs r10 = n ∧
    (execs (entryB K dst) c).data.regs r11 = 1 ∧
    (execs (entryB K dst) c).queries = c.queries := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, execs_queries _ _⟩ <;>
  simp [entryB, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r8,
    r9, r10, r11, r12, r13, regFp, regHp, Nat.add_assoc]

theorem entryB_safe (K dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst) (hK : Fits w K)
    (hone : Fits w 1) (h3 : Fits w (c.data.regs regFp + (dst + 3)))
    (hh : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (hP0 : 0 < K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))) →
      Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))) :
    SafeAll w (entryB K dst) c := by
  simp only [Fits, regFp] at h1 hK hone h3 hh hP0
  have hdiv := div_self_le_one (K - (K - c.data.mem (c.data.mem (c.data.regs ⟨1, by decide⟩ + (dst + 1)))))
  have hmul := mask_mul_lt (w := w) (by omega) hP0
  have hw0 : w ≠ 0 := by rintro rfl; simp at hone
  simp [entryB, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp, Fits, Nat.add_assoc]
  repeat' apply And.intro
  all_goals first | exact hw0 | exact hmul | omega

theorem postB_exec (dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    let n' := c.data.mem (fp + (dst + 2)) - 1
    let cur' := c.data.mem (c.data.mem (fp + (dst + 1)) + 1)
    (execs (postB dst) c).data.mem =
      Function.update (Function.update (Function.update (Function.update c.data.mem
        (fp + dst) (c.data.mem (fp + dst) + (1 - c.data.mem (fp + dst)) *
          c.data.mem (fp + (dst + 4)) * c.data.mem (fp + (dst + 1))))
        (fp + (dst + 1)) cur') (fp + (dst + 2)) n')
        (fp + (dst + 3)) (c.data.mem ((n' / n') * cur')) ∧
    (execs (postB dst) c).data.regs regFp = fp ∧
    (execs (postB dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (postB dst) c).data.regs r2 = fp + dst ∧
    (execs (postB dst) c).data.regs r10 = n' ∧
    (execs (postB dst) c).data.regs r11 = 0 ∧
    (execs (postB dst) c).queries = c.queries := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, execs_queries _ _⟩ <;>
  simp [postB, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r8,
    r9, r10, r11, r12, r13, regFp, regHp, Nat.add_assoc]

theorem postB_safe (dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst) (hone : Fits w 1)
    (h4 : Fits w (c.data.regs regFp + (dst + 4)))
    (hcur : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (hn : Fits w (c.data.mem (c.data.regs regFp + (dst + 2))))
    (hres : c.data.mem (c.data.regs regFp + (dst + 4)) ≤ 1)
    (hA : Fits w (c.data.mem (c.data.regs regFp + dst) + (1 - c.data.mem (c.data.regs regFp + dst)) *
            c.data.mem (c.data.regs regFp + (dst + 4)) * c.data.mem (c.data.regs regFp + (dst + 1))))
    (hnext : 0 < c.data.mem (c.data.regs regFp + (dst + 2)) - 1 →
      Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))) :
    SafeAll w (postB dst) c := by
  have hm1 : (1 - c.data.mem (c.data.regs regFp + dst)) * c.data.mem (c.data.regs regFp + (dst + 4))
      ≤ 1 := by simpa using Nat.mul_le_mul (Nat.sub_le 1 (c.data.mem (c.data.regs regFp + dst))) hres
  have hm2 : (1 - c.data.mem (c.data.regs regFp + dst)) * c.data.mem (c.data.regs regFp + (dst + 4))
      * c.data.mem (c.data.regs regFp + (dst + 1)) ≤ c.data.mem (c.data.regs regFp + (dst + 1)) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hm1) (by omega)
  simp only [Fits, regFp] at h1 hone h4 hcur hn hA hm1 hm2 hnext
  have hdiv := div_self_le_one (c.data.mem (c.data.regs ⟨1, by decide⟩ + (dst + 2)) - 1)
  have hmul := mask_mul_lt (w := w) (by omega) hnext
  have hw0 : w ≠ 0 := by rintro rfl; simp at hone
  simp [postB, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp, Fits, Nat.add_assoc]
  repeat' apply And.intro
  all_goals first | exact hw0 | exact hmul | omega

theorem anyExit_exec (dst : Nat) (c : RAMCfg numRegs)
    (hr2 : c.data.regs r2 = c.data.regs regFp + dst) :
    (execs (anyExit dst) c).data.mem = Function.update c.data.mem (c.data.regs regFp + dst)
        (c.data.mem (c.data.regs regFp + dst) / c.data.mem (c.data.regs regFp + dst)) ∧
    (execs (anyExit dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (anyExit dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (anyExit dst) c).queries = c.queries := by
  simp only [r2, regFp] at hr2; refine ⟨?_, ?_, ?_, execs_queries _ _⟩ <;>
  simp [anyExit, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r7, r12, regFp, regHp, hr2]

theorem anyExit_safe (dst : Nat) (c : RAMCfg numRegs) (hone : Fits w 1) :
    SafeAll w (anyExit dst) c := by
  simp only [Fits] at hone; have hdiv := div_self_le_one (c.data.mem (c.data.regs r2))
  simp only [r2] at hdiv
  simp [anyExit, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r7, r12, Fits]
  omega

end Code

/-! ## List and arithmetic helpers -/

section Helpers

variable {α : Type}

theorem sum_map_add_const (f : α → Nat) (k : Nat) :
    ∀ l : List α, (l.map (fun x => f x + k)).sum = (l.map f).sum + k * l.length
  | [] => by simp
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_add_const f k xs, Nat.mul_succ]; omega

theorem sum_map_take_succ (f : α → Nat) (l : List α) (k : Nat) (hk : k < l.length) :
    ((l.take (k + 1)).map f).sum = ((l.take k).map f).sum + f l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList, List.map_append, List.sum_append]; simp

theorem sum_map_take_le (f : α → Nat) : ∀ (l : List α) (k : Nat),
    ((l.take k).map f).sum ≤ (l.map f).sum
  | [], _ | _ :: _, 0 => by simp
  | _ :: xs, k + 1 => by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := sum_map_take_le f xs k; omega

theorem drop_zipIdx {l : List α} {k : Nat} {y : α × Nat} {ys : List (α × Nat)}
    (h : l.zipIdx.drop k = y :: ys) :
    ∃ hk : k < l.length, y = (l[k], k) ∧ l.zipIdx.drop (k + 1) = ys := by
  have hk : k < l.zipIdx.length := by by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons hk] at h; obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp h
  exact ⟨by simpa using hk, by rw [← h1, List.getElem_zipIdx]; simp, h2⟩

theorem find_take_succ (P : α → Bool) (l : List α) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).find? P = ((l.take k).find? P).or (if P l[k] = true then some l[k] else none) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList, List.find?_append, List.find?_singleton]

theorem any_eq_find (P : α → Bool) (l : List α) : l.any P = (l.find? P).isSome := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.find?_isSome]

theorem acc_step (A r c : Nat) : A + (1 - A) * r * c = if A = 0 then r * c else A := by
  by_cases h : A = 0
  · subst h; simp
  · have h1 : 1 - A = 0 := by omega
    simp [h, h1]

theorem sum_map_le_linear {f g : α → Nat} {c : Nat} :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ c + g x) →
      (xs.map f).sum ≤ c * xs.length + (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
      have := h x (by simp); have := sum_map_le_linear xs (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

end Helpers

/-! ## Window runs of the loop state -/

theorem agree_of_mid {dst room s hb : Nat} {c₀ c : RAMCfg numRegs} (h : Mid dst room s c₀ c)
    (hw : c₀.data.regs regFp + dst + room ≤ hb) :
    AgreeOn hb (c₀.data.regs regHp) c₀.data.mem c.data.mem :=
  fun a _ h2 => h.2.2.2 a h2 (Or.inr (by omega))

theorem mid_upd4 {dst room : Nat} {c c' : RAMCfg numRegs} {v0 v1 v2 v3 : Nat} (hroom : 4 ≤ room)
    (hm : c'.data.mem = Function.update (Function.update (Function.update (Function.update
      c.data.mem (c.data.regs regFp + dst) v0) (c.data.regs regFp + (dst + 1)) v1)
      (c.data.regs regFp + (dst + 2)) v2) (c.data.regs regFp + (dst + 3)) v3)
    (hfp : c'.data.regs regFp = c.data.regs regFp) (hhp : c'.data.regs regHp = c.data.regs regHp) :
    Mid dst room 0 c c' := by
  refine ⟨hfp, by omega, by omega, fun a _ ha => ?_⟩
  rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-! ## The loop state -/

section State

variable {S : Sig}

/-- The first cell of the list whose header is in slot `dst + 1`. -/
@[expose] def firstCell (c : RAMCfg numRegs) (dst : Nat) : Nat :=
  c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)

/-- Time of the first `k` iterations (body plus 27 steps of overhead each). -/
@[expose] def preT {α : Type} (tq : α → Nat) (Ls : List α) (k : Nat) : Nat :=
  ((Ls.take k).map (fun x => tq x + 27)).sum

/-- Loop state after `k` items (relative to the configuration `c₁` after `l`). -/
@[expose] def SearchSt (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S) (hb dst room : Nat)
    (c₁ : RAMCfg numRegs) (Ls : List t.denote) (P : t.denote → Bool) (tq : t.denote → Nat)
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = c₁.queries ∧ Mid dst room (preT tq Ls k) c₁ c ∧
  Repr w enc hb (c.data.regs regHp) c.data.mem (.opt t) ((Ls.take k).find? P)
    (c.data.mem (c.data.regs regFp + dst)) ∧
  c.data.mem (c.data.regs regFp + (dst + 1)) = cellPtr c₁.data.mem (firstCell c₁ dst) k ∧
  c.data.mem (c.data.regs regFp + (dst + 2)) = Ls.length - k ∧
  (k < Ls.length → c.data.mem (c.data.regs regFp + (dst + 3)) =
    c₁.data.mem (cellPtr c₁.data.mem (firstCell c₁ dst) k)) ∧
  c.data.regs r2 = c₁.data.regs regFp + dst

/-- Fixed facts at `c₁` (after `l`): the frame with headroom `H`, list header in slot `dst + 1`. -/
@[expose] def SCtx (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)} (ρ : Env Γ)
    (offs : Slots) (t : Ty S) (hb dst room K H : Nat) (c₁ : RAMCfg numRegs)
    (L Ls : List t.denote) (tq : t.denote → Nat) : Prop :=
  5 ≤ room ∧ FramePre w enc ρ offs hb dst room H c₁ ∧
  Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.list t) L
    (c₁.data.mem (c₁.data.regs regFp + (dst + 1))) ∧
  Fits w K ∧ Ls = L.take K ∧ (Ls.map (fun x => tq x + 27)).sum ≤ H

end State

section Steps

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem search_entry {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t : Ty S}
    {hb dst room K H : Nat} {c₁ : RAMCfg numRegs} {L Ls : List t.denote}
    (P : t.denote → Bool) (tq : t.denote → Nat)
    (hctx : SCtx w enc ρ offs t hb dst room K H c₁ L Ls tq) :
    SafeAll w (entryB K dst) c₁ ∧
    SearchSt w enc t hb dst room c₁ Ls P tq 0 (execs (entryB K dst) c₁) ∧
    (execs (entryB K dst) c₁).data.regs r10 = Ls.length ∧
    (execs (entryB K dst) c₁).data.regs r11 = 1 := by
  obtain ⟨hroom, hpre, hrL, hK, rfl, -⟩ := hctx
  obtain ⟨hkf, hhf, hb0, hwb, hbh⟩ := pre_fits hpre
  obtain ⟨hL0, hLb, hLp, hLlen, hLfit, hcells⟩ := hrL
  obtain ⟨e1, e2, e3, er2, e4, e5, e6⟩ := entryB_exec K dst c₁
  have hlen : (L.take K).length = K - (K - L.length) := by simp only [List.length_take]; omega
  have hhp0 := hhf 0 (Nat.zero_le _)
  refine ⟨entryB_safe K dst c₁ (hkf 0 (by omega)).1 hK (fits_one hpre) (hkf 3 (by omega)).2
    (by simp only [Fits] at hhp0 ⊢; omega) (fun hn => by
      have hc0 := (hcells 0 (by rw [hLlen] at hn; omega)).2.1
      simp only [cellPtr, Fits] at hc0 hhp0 ⊢; omega),
    ⟨e6, by simpa [preT] using mid_upd4 (by omega) e1 e2 e3,
     by rw [e1, e2, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]; simp [Interface.Repr],
     by rw [e1, e2, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; rfl,
     by rw [e1, e2, Function.update_of_ne (by omega), Function.update_self, hLlen, hlen]; rfl,
     fun hk0 => by
       have hn_pos : 0 < K - (K - c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))) := by
         rw [hLlen, ← hlen]; exact hk0
       rw [e1, e2, Function.update_self, Nat.div_self hn_pos, Nat.one_mul]; rfl, er2⟩,
    by rw [e4, hLlen, hlen], e5⟩

theorem preT_le {α : Type} (tq : α → Nat) (Ls : List α) (k : Nat) :
    preT tq Ls k ≤ (Ls.map (fun x => tq x + 27)).sum := sum_map_take_le _ Ls k

theorem preT_succ {α : Type} (tq : α → Nat) (Ls : List α) (k : Nat) (hk : k < Ls.length) :
    preT tq Ls (k + 1) = preT tq Ls k + (tq Ls[k] + 27) := sum_map_take_succ _ Ls k hk

/-- The body's precondition at item `k`: frame `(dst + 3) :: offs`, window `[dst + 4, dst + room)`. -/
theorem search_pre {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t : Ty S}
    {hb dst room K H : Nat} {c₁ c : RAMCfg numRegs} {L Ls : List t.denote}
    {P : t.denote → Bool} {tq : t.denote → Nat} {k : Nat}
    (hctx : SCtx w enc ρ offs t hb dst room K H c₁ L Ls tq)
    (hval : ∀ x ∈ Ls, ValFitsW w enc t x)
    (hst : SearchSt w enc t hb dst room c₁ Ls P tq k c) (hk : k < Ls.length) :
    FramePre w enc (.cons Ls[k] ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4) (tq Ls[k]) c := by
  obtain ⟨hroom, hpre, hrL, -, hLs, hH⟩ := hctx; obtain ⟨-, hm, -, -, -, h3, -⟩ := hst
  have hsk : preT tq Ls (k + 1) ≤ H := (preT_le tq Ls (k + 1)).trans hH
  rw [preT_succ tq Ls k hk] at hsk
  obtain ⟨hf, ho, hb0, hw, hbh, hfit, henv⟩ := pre_of_mid (dst' := dst + 4) (room' := room - 4) hpre hm (by omega) (by omega) (by omega)
  have hkL : k < L.length := by subst hLs; simp at hk; omega
  obtain ⟨-, -, -, -, -, hcells⟩ := hrL
  refine ⟨⟨?_, hf⟩, fun o' ho' => by rcases List.mem_cons.mp ho' with rfl | ho' <;> [omega; (have := ho o' ho'; omega)],
    hb0, by omega, hbh, Nat.lt_of_le_of_lt (by omega) hfit, ⟨hval _ (List.getElem_mem hk), henv⟩⟩
  rw [h3 hk, show Ls[k] = L.get ⟨k, hkL⟩ by subst hLs; simp]
  exact Repr_transfer w enc (agree_of_mid hm hpre.2.2.2.1) hm.2.1 t _ _ (hcells k hkL).2.2

/-- One item: after the body (frame discipline into slot `dst + 4`) and `postB`, state advances to `k + 1`. -/
theorem search_step {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t : Ty S}
    {hb dst room K H : Nat} {c₁ c c' : RAMCfg numRegs} {L Ls : List t.denote}
    {P : t.denote → Bool} {tq : t.denote → Nat} {k : Nat}
    (hctx : SCtx w enc ρ offs t hb dst room K H c₁ L Ls tq)
    (hst : SearchSt w enc t hb dst room c₁ Ls P tq k c) (hk : k < Ls.length)
    (hq : c'.queries = c.queries)
    (hd : FrameDiscipline w enc .bool hb (dst + 4) (room - 4) (tq Ls[k]) c (P Ls[k]) c') :
    SafeAll w (postB dst) c' ∧
    SearchSt w enc t hb dst room c₁ Ls P tq (k + 1) (execs (postB dst) c') ∧
    (execs (postB dst) c').data.regs r10 = Ls.length - (k + 1) ∧
    (execs (postB dst) c').data.regs r11 = 0 := by
  obtain ⟨hroom, hpre, hrL, hK, hLs, hH⟩ := hctx; obtain ⟨hq1, hm, hA, h1, h2, h3, -⟩ := hst
  have hsk : preT tq Ls (k + 1) ≤ H := (preT_le tq Ls (k + 1)).trans hH
  rw [preT_succ tq Ls k hk] at hsk
  obtain ⟨hkf, hhf, hb0, hwin, hbh⟩ := pre_fits hpre
  have hkL : k < L.length := by subst hLs; simp at hk; omega
  have hlenL : Ls.length ≤ L.length := by subst hLs; simp
  obtain ⟨-, -, -, -, hLfit, hcells⟩ := hrL
  have hmd : Mid dst room (tq Ls[k]) c c' := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
  have hres : c'.data.mem (c'.data.regs regFp + (dst + 4)) = if P Ls[k] then 1 else 0 := disc_repr hd
  have hfp' : c'.data.regs regFp = c₁.data.regs regFp := hmd.1.trans hm.1
  have hkeep : ∀ j, j < 4 → c'.data.mem (c'.data.regs regFp + (dst + j)) = c.data.mem (c.data.regs regFp + (dst + j)) :=
    fun j hj => by rw [hmd.1]; exact hd.2.2.2.2 _ (by have := hm.2.1; have := hm.1; omega) (Or.inl (by omega))
  have k0 : c'.data.mem (c'.data.regs regFp + dst) = c.data.mem (c.data.regs regFp + dst) := by simpa using hkeep 0 (by omega)
  have k1 := hkeep 1 (by omega); have k2 := hkeep 2 (by omega)
  set cp := cellPtr c₁.data.mem (firstCell c₁ dst) k with hcp
  obtain ⟨hcb, hcp2, hrx⟩ := hcells k hkL
  have hag1 : AgreeOn hb (c₁.data.regs regHp) c₁.data.mem c'.data.mem := agree_of_mid (hm.trans hmd) hwin
  have hcpb : hb ≤ cp ∧ cp + 2 ≤ c₁.data.regs regHp := by simp only [firstCell] at hcp; exact ⟨by omega, by omega⟩
  have hnext : c'.data.mem (cp + 1) = c₁.data.mem (cp + 1) := hag1 _ (by omega) (by omega)
  obtain ⟨e1, e2, e3, er2, e4, e5, e6⟩ := postB_exec dst c'
  rw [k0, k1, k2, hres, h1, h2, hnext] at e1; rw [k2, h2] at e4
  have hmid2 : Mid dst room 0 c' (execs (postB dst) c') := mid_upd4 (by omega) e1 e2 e3
  have hmT : Mid dst room (preT tq Ls (k + 1)) c₁ (execs (postB dst) c') := by
    rw [preT_succ tq Ls k hk]; exact (by simpa using (hm.trans hmd).trans hmid2 : Mid dst room (preT tq Ls k + tq Ls[k]) c₁ _).mono (by omega)
  have hag2 := agree_of_mid hmT hwin
  have hagc : AgreeOn hb (c.data.regs regHp) c.data.mem (execs (postB dst) c').data.mem :=
    agree_of_mid (hmd.trans hmid2) (by rw [hm.1]; exact hwin)
  have hAle : c.data.mem (c.data.regs regFp + dst) + (1 - c.data.mem (c.data.regs regFp + dst)) *
      (if P Ls[k] = true then 1 else 0) * cp ≤ c.data.regs regHp := by
    rw [acc_step]; split_ifs with h0 hP
    · have := hm.2.1; omega
    · omega
    · cases hfk : (Ls.take k).find? P <;> (rw [hfk] at hA; simp only [Interface.Repr] at hA; omega)
  refine ⟨postB_safe dst c' (by simpa using (hkf 0 (by omega)).1) (fits_one hpre)
      (by rw [hfp']; exact (hkf 4 (by omega)).2)
      (by rw [k1, h1]; have := hhf 0 (Nat.zero_le _); unfold Fits at this ⊢; omega)
      (by rw [k2, h2]; unfold Fits at hLfit ⊢; omega) (by rw [hres]; split <;> omega)
      (by rw [k0, k1, hres, h1]; have hH_fit := hhf H le_rfl; have := hm.2.2.1; unfold Fits at hH_fit ⊢; omega)
      (fun hn' => by
        rw [k2, h2] at hn'; rw [k1, h1, hnext]
        have g2 := (hcells (k + 1) (by omega)).2.1
        rw [cellPtr_succ] at g2; simp only [firstCell] at hcp; rw [← hcp] at g2
        have hhp0 := hhf 0 (Nat.zero_le _); unfold Fits at hhp0 ⊢; omega),
    ⟨by rw [e6, hq, hq1], hmT, ?_,
     by rw [e1, e2, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self, cellPtr_succ],
     by rw [e1, e2, Function.update_of_ne (by omega), Function.update_self]; omega,
     fun hk1 => by
       rw [e1, e2, Function.update_self, Nat.div_self (by omega : 0 < Ls.length - k - 1), Nat.one_mul, cellPtr_succ]
       obtain ⟨g1, g2, -⟩ := hcells (k + 1) (by omega); rw [cellPtr_succ] at g1 g2
       simp only [firstCell] at hcp ⊢; rw [hcp]; exact hag1 _ g1 (by omega),
     by rw [er2, hfp']⟩, by rw [e4]; omega, e5⟩
  have hslot0 : (execs (postB dst) c').data.mem ((execs (postB dst) c').data.regs regFp + dst) =
      c.data.mem (c.data.regs regFp + dst) + (1 - c.data.mem (c.data.regs regFp + dst)) *
        (if P Ls[k] = true then 1 else 0) * cp := by
    rw [e1, e2, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  rw [hslot0, find_take_succ P Ls k hk]
  cases hfk : (Ls.take k).find? P with
  | some a =>
    rw [hfk] at hA; obtain ⟨a0, a1, a2, a3⟩ := hA
    have hhpc := (hmd.trans hmid2).2.1
    simp only [acc_step, show c.data.mem (c.data.regs regFp + dst) ≠ 0 by omega, ↓reduceIte, Option.some_or, Interface.Repr]
    exact ⟨a0, a1, by omega, by rw [hagc _ a1 (by omega)]; exact Repr_transfer w enc hagc hhpc t a _ a3⟩
  | none =>
    rw [hfk] at hA; simp only [Interface.Repr] at hA; simp only [hA, acc_step, ↓reduceIte, Option.none_or]
    cases hPk : P Ls[k]
    · simp [Interface.Repr]
    · simp only [ite_true, Nat.one_mul, Interface.Repr]
      refine ⟨by omega, hcpb.1, by have := hmT.2.1; omega, ?_⟩
      rw [show Ls[k] = L.get ⟨k, hkL⟩ by subst hLs; simp, hag2 _ hcpb.1 (by omega)]
      exact Repr_transfer w enc hag2 hmT.2.1 t _ _ hrx

theorem search_step' {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t : Ty S}
    {hb dst room K H : Nat} {c₁ c c' : RAMCfg numRegs} {L Ls : List t.denote}
    {P : t.denote → Bool} {tq : t.denote → Nat} {k : Nat} {x : t.denote}
    (hctx : SCtx w enc ρ offs t hb dst room K H c₁ L Ls tq)
    (hst : SearchSt w enc t hb dst room c₁ Ls P tq k c) (hk : k < Ls.length) (hx : x = Ls[k])
    (hq : c'.queries = c.queries)
    (hd : FrameDiscipline w enc .bool hb (dst + 4) (room - 4) (tq x) c (P x) c') :
    SafeAll w (postB dst) c' ∧
    SearchSt w enc t hb dst room c₁ Ls P tq (k + 1) (execs (postB dst) c') ∧
    (execs (postB dst) c').data.regs r10 = Ls.length - (k + 1) ∧
    (execs (postB dst) c').data.regs r11 = 0 := by
  subst hx; exact search_step hctx hst hk hq hd

end Steps

/-! ## The search tail: entry, skip branch, do-while loop -/

section Tail

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- Time of the search tail over `Ls`. -/
@[expose] def searchT {α : Type} (tq : α → Nat) (Ls : List α) : Nat :=
  (Ls.map (fun x => tq x + 27)).sum + 22

/-- Model of the search tail (entry at `oE`, loop body at `oB`, exit `E`). -/
@[expose] def searchG {α : Type} (K dst oB E : Nat) (Ls : List α)
    (G : α × Nat → RAMCfg numRegs → RAMCfg numRegs) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  match Ls.zipIdx with
  | [] => goto (execs (entryB K dst) c) E
  | y :: ys => dwFn oB E G y ys (goto (execs (entryB K dst) c) oB)

theorem search_tail {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} {t : Ty S}
    (q : Expr O (t :: Γ) .bool) (ρ : Env Γ) (offs : Slots) (hb dst room K H : Nat)
    (L Ls : List t.denote) (tq : t.denote → Nat) (oE lq : Nat)
    (gQ : t.denote → RAMCfg numRegs → RAMCfg numRegs)
    (hq : ∀ x, BlockSpec (spec := spec) w M p (oE + 22) lq
      (fun c => FramePre w enc (.cons x ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4) (tq x) c ∧
        exprFitsW w enc q (.cons x ρ))
      (fun c c' => c' = gQ x c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc .bool hb (dst + 4) (room - 4) (tq x) c (q.eval (.cons x ρ)) c')
      (tq x) (fun c => pure (some (gQ x c))))
    (hE : BlockAt p oE (entryB K dst))
    (hbr0 : p[oE + 21]? = some (.branch (.lt r10 r11) (oE + 22 + (lq + 26 + 1))))
    (hpost : BlockAt p (oE + 22 + lq) (postB dst))
    (hbr1 : p[oE + 22 + (lq + 26)]? = some (.branch (.lt r11 r10) (oE + 22)))
    (c₁ : RAMCfg numRegs) (hctx : SCtx w enc ρ offs t hb dst room K H c₁ L Ls tq)
    (hval : ∀ x ∈ Ls, ValFitsW w enc t x) (hfq : ∀ x ∈ Ls, exprFitsW w enc q (.cons x ρ)) :
    BlockSpec (spec := spec) w M p oE (lq + 49) (fun c => c = c₁)
      (fun c c' => c' = searchG K dst (oE + 22) (oE + 22 + (lq + 26 + 1)) Ls
          (fun y => execs (postB dst) ∘ gQ y.1) c ∧
        SearchSt w enc t hb dst room c₁ Ls (fun x => q.eval (.cons x ρ)) tq Ls.length c')
      (searchT tq Ls)
      (fun c => pure (some (searchG K dst (oE + 22) (oE + 22 + (lq + 26 + 1)) Ls
          (fun y => execs (postB dst) ∘ gQ y.1) c))) := by
  set P : t.denote → Bool := fun x => q.eval (.cons x ρ)
  obtain ⟨hsafe0, hst0, e10, e11⟩ := search_entry P tq hctx
  have hent := (straight_det (spec := spec) (w := w) (M := M) (entryB K dst) hE).mono
    (Pre' := fun c => c.pc = oE ∧ c = c₁) (fun _ h => ⟨h.1, h.2 ▸ hsafe0⟩) (fun _ _ _ h => h) le_rfl
  simp only [entryB_length] at hent
  have hbrS := spec_branch (spec := spec) (w := w) (M := M) (p := p) (o := oE + 21) (.lt r10 r11) _ hbr0 (by omega)
  cases hz : Ls.zipIdx with
  | nil =>
    have hL0 : Ls.length = 0 := by simpa using congrArg List.length hz
    have h1 : CodeSpec (spec := spec) w M p (oE + 21) (oE + 21 + 1)
        (fun c => c.pc = oE + 21 ∧ condHolds c (.lt r10 r11) = true)
        (fun c c' => c' = goto c (oE + 22 + (lq + 26 + 1))) 1 (fun c => pure (some (goto c (oE + 22 + (lq + 26 + 1))))) :=
      (hbrS.mono (fun _ h => h.1) (fun _ _ h h' => by subst h'; simp [h.2]) le_rfl).congr_f (fun _ h => by simp [h.2])
    have h3 : BlockSpec (spec := spec) w M p (oE + 21) (lq + 28)
        (fun c => condHolds c (.lt r10 r11) = true) (fun c c' => c' = goto c (oE + 22 + (lq + 26 + 1)) ∧ True) 1
        (fun c => pure (some (goto c (oE + 22 + (lq + 26 + 1))))) :=
      (h1.widen (lo := oE + 21) (hi := oE + 21 + (lq + 28)) ⟨le_rfl, by omega⟩
        (fun _ _ _ h => by subst h; rintro ⟨-, h2⟩; simp only [goto_pc] at h2; omega)).mono
        (fun _ h => h) (fun _ _ _ h => ⟨by subst h; simp only [goto_pc]; omega, h, trivial⟩) le_rfl
    have hall := seq_det hent h3 (fun _ _ hc _ => by subst hc; simp [condHolds, e10, e11, hL0])
    rw [show 21 + (lq + 28) = lq + 49 by omega] at hall
    exact (hall.congr_f (fun _ _ => by simp only [searchG, hz])).mono (fun _ h => h)
      (by rintro c c' ⟨-, rfl⟩ ⟨hpc, rfl, -, -⟩; exact ⟨hpc, by simp only [searchG, hz], hL0 ▸ hst0⟩)
      (by simp [searchT, hL0])
  | cons y ys =>
    have hL0 : 0 < Ls.length := by have := congrArg List.length hz; simp at this; omega
    obtain ⟨_, hy0, -⟩ := drop_zipIdx (k := 0) (by simpa using hz)
    have h3 : BlockSpec (spec := spec) w M p (oE + 21) 1
        (fun c => condHolds c (.lt r10 r11) = false) (fun c c' => c' = goto c (oE + 21 + 1) ∧ True) 1
        (fun c => pure (some (goto c (oE + 21 + 1)))) :=
      (hbrS.mono (fun _ h => h.1) (fun _ _ h h' => by subst h'; simp [h.2]) le_rfl).congr_f (fun _ h => by simp [h.2])
    have hEB := seq_det hent h3 (fun _ _ hc _ => by rw [hc]; simp only [condHolds, e10, e11, decide_eq_false_iff_not]; omega)
    let Inv : t.denote × Nat → List (t.denote × Nat) → RAMCfg numRegs → Prop := fun y ys c =>
      Ls.zipIdx.drop y.2 = y :: ys ∧ SearchSt w enc t hb dst room c₁ Ls P tq y.2 c
    let J : t.denote × Nat → List (t.denote × Nat) → RAMCfg numRegs → Prop := fun y ys c =>
      Ls.zipIdx.drop (y.2 + 1) = ys ∧ y.2 < Ls.length ∧
      SearchSt w enc t hb dst room c₁ Ls P tq (y.2 + 1) c ∧
      c.data.regs r10 = Ls.length - (y.2 + 1) ∧ c.data.regs r11 = 0
    have hdw := dw_det (spec := spec) (w := w) (M := M) (p := p) (o := oE + 22) (lb := lq + 26)
      (.lt r11 r10) (fun y => execs (postB dst) ∘ gQ y.1) (fun y => tq y.1 + 26) Inv J
      (fun c => SearchSt w enc t hb dst room c₁ Ls P tq Ls.length c) hbr1 (by omega)
      (fun y ys => by
        have hQ := (hq y.1).mono (Pre' := fun c => c.pc = oE + 22 ∧ Inv y ys c)
          (fun _ h => by
            obtain ⟨hk, hy, -⟩ := drop_zipIdx h.2.1; rw [congrArg Prod.fst hy]
            exact ⟨h.1, search_pre hctx hval h.2.2 hk, hfq _ (List.getElem_mem hk)⟩)
          (fun _ _ _ h => h) le_rfl
        have hS := straight_det (spec := spec) (w := w) (M := M) (postB dst) hpost
        simp only [postB_length] at hS
        exact ((seq_det hQ hS (fun _ _ hI hd => by
          obtain ⟨hk, hy, -⟩ := drop_zipIdx hI.1
          exact (search_step' hctx hI.2 hk (congrArg Prod.fst hy) hd.1 hd.2).1)).congr_f (fun _ _ => rfl)).mono
          (fun _ h => h)
          (by rintro _ _ ⟨-, hI⟩ ⟨hpc, rfl, hd, -⟩
              obtain ⟨hk, hy, hdrop⟩ := drop_zipIdx hI.1
              obtain ⟨-, hst, h10, h11⟩ := search_step' hctx hI.2 hk (congrArg Prod.fst hy) hd.1 hd.2
              exact ⟨hpc, rfl, hdrop, hk, hst, h10, h11⟩) le_rfl)
      (fun y _ ⟨hd, hk, hst, h10, h11⟩ => by
        have hn : Ls.length ≤ y.2 + 1 := by have := congrArg List.length hd; simp at this; omega
        exact ⟨by simp [condHolds, h10, h11]; omega, by rwa [show y.2 + 1 = Ls.length by omega] at hst⟩)
      (fun y z zs _ ⟨hd, _, hst, h10, h11⟩ => by
        obtain ⟨_, hz', -⟩ := drop_zipIdx hd
        refine ⟨by simp [condHolds, h10, h11]; omega, ?_⟩
        show Ls.zipIdx.drop z.2 = z :: zs ∧ SearchSt w enc t hb dst room c₁ Ls P tq z.2 _
        rw [congrArg Prod.snd hz']; exact ⟨hd, hst⟩) ys y
    have hall := seq_det hEB hdw (fun c _ hc _ => by
      subst hc; show Ls.zipIdx.drop y.2 = y :: ys ∧ SearchSt w enc t hb dst room c Ls P tq y.2 _
      rw [congrArg Prod.snd hy0]; exact ⟨by simpa using hz, hst0⟩)
    rw [show 21 + 1 + (lq + 26 + 1) = lq + 49 by omega] at hall
    refine (hall.congr_f (fun _ _ => by simp only [searchG, hz])).mono (fun _ h => h)
      (by rintro _ _ ⟨-, rfl⟩ ⟨hpc, rfl, -, hF⟩; exact ⟨hpc, by simp only [searchG, hz], hF⟩) ?_
    rw [dwTime_eq]
    have h1 : ((y :: ys).map (fun y => tq y.1 + 26)).sum = (Ls.map (fun x => tq x + 26)).sum := by
      rw [← hz, show (fun y : t.denote × Nat => tq y.1 + 26) = (fun x => tq x + 26) ∘ Prod.fst from rfl,
        ← List.map_map, List.zipIdx_map_fst]
    have h2 : ys.length + 1 = Ls.length := by have := congrArg List.length hz; simp at this; omega
    rw [h1, searchT, sum_map_add_const, sum_map_add_const]; omega

end Tail

/-! ## Core search composition and `ExprOK` -/

section Core

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- Evaluate `l` into slot `dst + 1`, then run `search_tail` (with headroom `T ≥ tl + searchT`). -/
theorem search_core {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} {t : Ty S}
    (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool)
    (ρ : Env Γ) (offs : Slots) (hb dst room o ll lq T : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hq : ExprOK w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq)
    (hE : BlockAt p (o + ll) (entryB K dst))
    (hbr0 : p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)))
    (hpost : BlockAt p (o + ll + 22 + lq) (postB dst))
    (hbr1 : p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22)))
    (hT : tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K) ≤ T) :
    ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (ll + lq + 49)
        (fun c => FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.findB K l q) ρ)
        (fun c c' => c' = g c ∧ c'.queries = c.queries ∧
          Mid dst room (tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) c c' ∧
          Repr w enc hb (c'.data.regs regHp) c'.data.mem (.opt t)
            (((l.eval ρ).take K).find? (fun x => q.eval (.cons x ρ)))
            (c'.data.mem (c'.data.regs regFp + dst)) ∧
          c'.data.regs r2 = c.data.regs regFp + dst)
        (tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K))
        (fun c => pure (some (g c))) := by
  set L := l.eval ρ; set Ls := L.take K
  set tq' : t.denote → Nat := fun x => tq (.cons x ρ)
  set P : t.denote → Bool := fun x => q.eval (.cons x ρ)
  obtain ⟨gL, hgL⟩ := hl ρ hb (spec := spec)
  choose gQ hgQ using fun x : t.denote => hq (.cons x ρ) hb (spec := spec)
  have hL' := hgL.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.findB K l q) ρ))
    (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), h.2.2.2.1⟩)
    (fun _ _ _ h => h) le_rfl
  let gT : RAMCfg numRegs → RAMCfg numRegs :=
    searchG K dst ((o + ll) + 22) ((o + ll) + 22 + (lq + 26 + 1)) Ls (fun y => execs (postB dst) ∘ gQ y.1)
  have hTail : BlockSpec (spec := spec) w M p (o + ll) (lq + 49)
      (fun c₁ => SCtx w enc ρ offs t hb dst room K (searchT tq' Ls) c₁ L Ls tq' ∧
        (∀ x ∈ Ls, ValFitsW w enc t x) ∧ (∀ x ∈ Ls, exprFitsW w enc q (.cons x ρ)))
      (fun c₁ c' => c' = gT c₁ ∧ SearchSt w enc t hb dst room c₁ Ls P tq' Ls.length c')
      (searchT tq' Ls) (fun c₁ => pure (some (gT c₁))) :=
    blockSpec_pointwise (fun c₁ _ hpre =>
      (search_tail q ρ offs hb dst room K (searchT tq' Ls) L Ls tq' (o + ll) lq gQ hgQ
        hE (by convert hbr0 using 3; omega) hpost (by convert hbr1 using 2; omega)
        c₁ hpre.1 hpre.2.1 hpre.2.2).mono (fun _ h => h)
        (by rintro _ _ ⟨-, rfl⟩ ⟨hpc, h1, h2⟩; exact ⟨hpc, h1, h2⟩) le_rfl)
  have hall := seq_det hL' hTail (fun c _ ⟨hF, hK, hfl, hfq⟩ hqL => by
    have hmL := (Mid.ofDisc hqL.2).widen (dst := dst) (room := room) (by omega) (by omega)
    have hF1 : FramePre w enc ρ offs hb dst room (searchT tq' Ls) (gL c) :=
      FramePre.mono_head (pre_of_mid hF hmL (by omega) le_rfl le_rfl) (by omega)
    exact ⟨⟨hroom, hF1, disc_repr hqL.2, hK, rfl, by unfold searchT; omega⟩,
      fun x hx => (exprFitsW_val w enc l ρ hF.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx), hfq⟩)
  rw [show ll + (lq + 49) = ll + lq + 49 by omega] at hall
  refine ⟨fun c => gT (gL c), hall.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c _ ⟨-, hF, hfit⟩ ⟨hpc, rfl, ⟨hqL, hdL⟩, ⟨hqT, hmT, hrA, -, -, -, hr2T⟩⟩
  have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
  rw [List.take_length] at hrA
  exact ⟨hpc, rfl, hqT.trans hqL, (hmL.trans hmT).mono (by have := preT_le tq' Ls Ls.length; unfold searchT; omega),
    hrA, by rw [hr2T, hmL.1]⟩

/-- **`findB` expression contract.** Time `tl ρ + Σ_{x ∈ take K l} (tq x + 27) + 22`. -/
theorem ExprOK_findB {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (offs : Slots) (dst room o ll lq : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hq : ExprOK w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq)
    (hE : BlockAt p (o + ll) (entryB K dst))
    (hbr0 : p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)))
    (hpost : BlockAt p (o + ll + 22 + lq) (postB dst))
    (hbr1 : p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22))) :
    ExprOK w M enc p o (ll + lq + 49) (.findB K l q) offs dst room
      (fun ρ => tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) := by
  intro ρ hb ι spec _ _
  obtain ⟨g, hg⟩ := search_core (spec := spec) K l q ρ offs hb dst room o ll lq _ tl tq hroom hl hq hE hbr0 hpost hbr1 le_rfl
  exact ⟨g, hg.mono (fun _ h => h) (by rintro _ _ _ ⟨hpc, rfl, hq', hm, hr, -⟩; rw [hm.1] at hr; exact ⟨hpc, rfl, hq', hm.discipline le_rfl hr⟩) le_rfl⟩

/-- **`anyB` expression contract.** Time `tl ρ + Σ_{x ∈ take K l} (tq x + 27) + 25`. -/
theorem ExprOK_anyB {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (offs : Slots) (dst room o ll lq : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hq : ExprOK w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq)
    (hE : BlockAt p (o + ll) (entryB K dst))
    (hbr0 : p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)))
    (hpost : BlockAt p (o + ll + 22 + lq) (postB dst))
    (hbr1 : p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22)))
    (hExit : BlockAt p (o + ll + lq + 49) (anyExit dst)) :
    ExprOK w M enc p o (ll + lq + 52) (.anyB K l q) offs dst room
      (fun ρ => tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K) + 3) := by
  intro ρ hb ι spec _ _
  set T := tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K) + 3
  obtain ⟨gC, hgC⟩ := search_core (spec := spec) K l q ρ offs hb dst room o ll lq T tl tq hroom
    hl hq hE hbr0 hpost hbr1 (by omega)
  have hEx : BlockAt p (o + (ll + lq + 49)) (anyExit dst) := by convert hExit using 1; omega
  have hS := straight_det (spec := spec) (w := w) (M := M) (anyExit dst) hEx
  simp only [anyExit_length] at hS
  have hall := seq_det hgC hS (fun _ _ hP _ => anyExit_safe dst _ (fits_one hP.1))
  rw [show ll + lq + 49 + 3 = ll + lq + 52 by omega] at hall
  refine ⟨fun c => execs (anyExit dst) (gC c), hall.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c _ _ ⟨hpc, rfl, ⟨hqC, hmC, hrC, hr2C⟩, -⟩
  obtain ⟨e1, e2, e3, e4⟩ := anyExit_exec dst (gC c) (by rw [hr2C, hmC.1])
  have hmEx : Mid dst room 0 (gC c) (execs (anyExit dst) (gC c)) :=
    ⟨e2, by omega, by omega, fun _ _ _ => by rw [e1, Function.update_of_ne (by omega)]⟩
  refine ⟨hpc, rfl, e4.trans hqC, ((hmC.trans hmEx).mono (by dsimp only [T]; omega)).discipline le_rfl ?_⟩
  rw [show (execs (anyExit dst) (gC c)).data.mem (c.data.regs regFp + dst) =
      (gC c).data.mem ((gC c).data.regs regFp + dst) / (gC c).data.mem ((gC c).data.regs regFp + dst) by
    rw [← hmC.1, e1, Function.update_self]]
  simp only [Expr.eval, any_eq_find]
  cases hf : ((l.eval ρ).take K).find? (fun x => q.eval (.cons x ρ)) with
  | none => rw [hf] at hrC; simp only [Interface.Repr] at hrC; simp [hrC, Interface.Repr]
  | some _ => rw [hf] at hrC; simp only [Interface.Repr] at hrC; rw [Nat.div_self hrC.1]; simp [Interface.Repr]

end Core

/-! ## Code generators and `GenOK` (`ExtOK.findB_ok` and `ExtOK.anyB_ok`) -/

section Gen

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {B : Nat}

/-- Code generator for `Expr.findB K l q` (`ExtCode.findB`). -/
@[expose] def codeFindB (K : Nat) (gl : Gen) (ll : Nat) (gq : Gen) (lq : Nat) : Gen := fun offs dst o =>
  gl offs (dst + 1) o ++ entryB K dst ++ [.branch (.lt r10 r11) (o + ll + lq + 49)] ++
    gq ((dst + 3) :: offs) (dst + 4) (o + ll + 22) ++ postB dst ++
    [.branch (.lt r11 r10) (o + ll + 22)]

/-- Length of `codeFindB` (`ExtCode.findBLen`). -/
@[expose] def findBLen (_ ll lq : Nat) : Nat := ll + lq + 49

/-- Window requirement of `codeFindB` (`ExtCode.findBReq`). -/
@[expose] def findBReq (_ rl rq : Nat) : Nat := max 5 (max (rl + 1) (rq + 4))

/-- Code generator for `Expr.anyB K l q` (`ExtCode.anyB`). -/
@[expose] def codeAnyB (K : Nat) (gl : Gen) (ll : Nat) (gq : Gen) (lq : Nat) : Gen := fun offs dst o =>
  codeFindB K gl ll gq lq offs dst o ++ anyExit dst

/-- Length of `codeAnyB` (`ExtCode.anyBLen`). -/
@[expose] def anyBLen (_ ll lq : Nat) : Nat := ll + lq + 52

/-- Window requirement of `codeAnyB` (`ExtCode.anyBReq`). -/
@[expose] def anyBReq (_ rl rq : Nat) : Nat := max 5 (max (rl + 1) (rq + 4))

theorem codeFindB_length (K : Nat) {gl gq : Gen} {ll lq : Nat}
    (hlL : ∀ offs dst o, (gl offs dst o).length = ll)
    (hlQ : ∀ offs dst o, (gq offs dst o).length = lq) (offs : Slots) (dst o : Nat) :
    (codeFindB K gl ll gq lq offs dst o).length = ll + lq + 49 := by
  simp only [codeFindB, List.length_append, List.length_cons, List.length_nil, hlL, hlQ, entryB_length, postB_length]; omega

theorem codeFindB_pieces {p : RAMProgram numRegs} {K ll lq dst o : Nat} {gl gq : Gen}
    {offs : Slots} (hlL : ∀ offs dst o, (gl offs dst o).length = ll)
    (hlQ : ∀ offs dst o, (gq offs dst o).length = lq)
    (hblk : BlockAt p o (codeFindB K gl ll gq lq offs dst o)) :
    BlockAt p o (gl offs (dst + 1) o) ∧
    BlockAt p (o + ll) (entryB K dst) ∧
    p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)) ∧
    BlockAt p (o + ll + 22) (gq ((dst + 3) :: offs) (dst + 4) (o + ll + 22)) ∧
    BlockAt p (o + ll + 22 + lq) (postB dst) ∧
    p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22)) := by
  simp only [codeFindB] at hblk
  refine ⟨hblk.left.left.left.left.left,
    blockAt_cast (o + ll) hblk.left.left.left.left.right (by rw [hlL]),
    BlockAt.singleton (blockAt_cast (o + ll + 21) hblk.left.left.left.right
      (by simp only [List.length_append, hlL, entryB_length]; omega)),
    blockAt_cast (o + ll + 22) hblk.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, entryB_length]; omega),
    blockAt_cast (o + ll + 22 + lq) hblk.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlQ, entryB_length]; omega),
    BlockAt.singleton (blockAt_cast (o + ll + lq + 48) hblk.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlQ, entryB_length, postB_length]; omega))⟩

theorem searchT_cost_le {Γ : List (Ty S)} {t : Ty S} (K c0 : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) {tL : Env Γ → Nat} {Xl : Env Γ → Nat}
    {tQ Xq : Env (t :: Γ) → Nat} (hbL : ∀ ρ, tL ρ ≤ B * l.cost + Xl ρ)
    (hbQ : ∀ ρ', tQ ρ' ≤ B * q.cost + Xq ρ') (hB27 : 27 ≤ B) (hc0 : c0 ≤ B) (ρ : Env Γ) :
    tL ρ + (((l.eval ρ).take K).map (fun x => tQ (.cons x ρ) + 27)).sum + c0 ≤
      B * (l.cost + K * (q.cost + 1) + 1) +
        (Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) := by
  have hsum := sum_map_le_linear ((l.eval ρ).take K) (f := fun x => tQ (.cons x ρ) + 27)
    (g := fun x => Xq (.cons x ρ)) (c := B * q.cost + 27) (fun x _ => by have := hbQ (.cons x ρ); omega)
  have hprod : (B * q.cost + 27) * ((l.eval ρ).take K).length ≤ B * (K * (q.cost + 1)) :=
    calc (B * q.cost + 27) * ((l.eval ρ).take K).length
        ≤ (B * (q.cost + 1)) * K := Nat.mul_le_mul (by rw [Nat.mul_add, Nat.mul_one]; omega) (List.length_take_le K _)
      _ = B * (K * (q.cost + 1)) := by rw [Nat.mul_comm _ K, Nat.mul_left_comm]
  have hmul : B * (l.cost + K * (q.cost + 1) + 1) = B * l.cost + B * (K * (q.cost + 1)) + B := by
    simp only [Nat.mul_add, Nat.mul_one]
  have := hbL ρ; unfold loopX; omega

/-- **`findB` generator** (discharges `ExtOK.findB_ok` for any `27 ≤ B`, e.g. `B = 28`). -/
theorem gen_findB {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) {gl gq : Gen} {ll rl lq rq : Nat}
    {Xl : Env Γ → Nat} {Xq : Env (t :: Γ) → Nat}
    (hl : GenOK w M enc B gl ll rl Xl l) (hq : GenOK w M enc B gq lq rq Xq q) (hB27 : 27 ≤ B) :
    GenOK w M enc B (codeFindB K gl ll gq lq) (findBLen K ll lq) (findBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl; obtain ⟨hlQ, tQ, hbQ, okQ⟩ := hq
  refine ⟨codeFindB_length K hlL hlQ, fun ρ => tL ρ + searchT (fun x => tQ (.cons x ρ)) ((l.eval ρ).take K),
    fun ρ => by simp only [searchT, Expr.cost]; have := searchT_cost_le K 22 l q hbL hbQ hB27 (by omega) ρ; omega,
    fun p offs dst room o hr hblk => by
      simp only [findBReq] at hr; obtain ⟨hL, hE, hbr0, hQ, hP, hbr1⟩ := codeFindB_pieces hlL hlQ hblk
      exact ExprOK_findB K l q offs dst room o ll lq tL tQ (by omega)
        (okL p offs (dst + 1) (room - 1) o (by omega) hL)
        (okQ p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 22) (by omega) hQ) hE hbr0 hP hbr1⟩

/-- **`anyB` generator** (discharges `ExtOK.anyB_ok` for any `27 ≤ B`, e.g. `B = 28`). -/
theorem gen_anyB {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) {gl gq : Gen} {ll rl lq rq : Nat}
    {Xl : Env Γ → Nat} {Xq : Env (t :: Γ) → Nat}
    (hl : GenOK w M enc B gl ll rl Xl l) (hq : GenOK w M enc B gq lq rq Xq q) (hB27 : 27 ≤ B) :
    GenOK w M enc B (codeAnyB K gl ll gq lq) (anyBLen K ll lq) (anyBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl; obtain ⟨hlQ, tQ, hbQ, okQ⟩ := hq
  refine ⟨fun offs dst o => by simp only [codeAnyB, anyBLen, List.length_append, codeFindB_length K hlL hlQ, anyExit_length],
    fun ρ => tL ρ + searchT (fun x => tQ (.cons x ρ)) ((l.eval ρ).take K) + 3,
    fun ρ => by simp only [searchT, Expr.cost]; have := searchT_cost_le K 25 l q hbL hbQ hB27 (by omega) ρ; omega,
    fun p offs dst room o hr hblk => by
      simp only [anyBReq] at hr; simp only [codeAnyB] at hblk
      obtain ⟨hL, hE, hbr0, hQ, hP, hbr1⟩ := codeFindB_pieces hlL hlQ hblk.left
      exact ExprOK_anyB K l q offs dst room o ll lq tL tQ (by omega)
        (okL p offs (dst + 1) (room - 1) o (by omega) hL)
        (okQ p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 22) (by omega) hQ)
        hE hbr0 hP hbr1 (blockAt_cast (o + ll + lq + 49) hblk.right (by rw [codeFindB_length K hlL hlQ]; omega))⟩

/-- Specialization of `gen_findB` to `B = 28` matching `ExtOK.findB_ok`. -/
theorem findB_ok {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
    (lq rq : Nat) (Xq : Env (t :: Γ) → Nat)
    (hl : GenOK w M enc 28 gl ll rl Xl l) (hq : GenOK w M enc 28 gq lq rq Xq q) :
    GenOK w M enc 28 (codeFindB K gl ll gq lq) (findBLen K ll lq) (findBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q) :=
  gen_findB K l q hl hq (by omega)

/-- Specialization of `gen_anyB` to `B = 28` matching `ExtOK.anyB_ok`. -/
theorem anyB_ok {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
    (lq rq : Nat) (Xq : Env (t :: Γ) → Nat)
    (hl : GenOK w M enc 28 gl ll rl Xl l) (hq : GenOK w M enc 28 gq lq rq Xq q) :
    GenOK w M enc 28 (codeAnyB K gl ll gq lq) (anyBLen K ll lq) (anyBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q) :=
  gen_anyB K l q hl hq (by omega)

end Gen

end Computational.Proofs.WordRAM.Compile.Templates.ListSearch
