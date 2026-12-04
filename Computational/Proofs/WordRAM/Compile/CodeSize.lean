/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.DescBits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import

/-!
# Compiled code size → `ramProgramBits` (anti-lookup-table bound)

Untrusted. This file is compiler-independent. It bounds `ramProgramBits` for any program in which
most instructions have small fields (`≤ N`: registers, slot numbers, jump targets) and a few carry
wide constants (DSL literals, the frame base `2 ^ (w - 1)`, `w`). Wide fields are charged by their
own bit length, not per instruction.

* `fmax i`: the largest numeric field of `i`. `InstrFieldsLe (fmax i) i` holds.
* `wideBits N i`: `0` if `fmax i ≤ N`, otherwise `natFieldBits (fmax i)`.
* `ramInstrBits_le_wide`: `ramInstrBits i ≤ 8 + 5 * natFieldBits N + 5 * wideBits N i`.
* `ramProgramBits_le_wide`:
  `ramProgramBits p ≤ 28 * (|p| + 2) * bits (|p| + r + N) + 5 * wideSum N p`.
* `exprLitW e ≤ 2 * exprSize e` and `compLitW c ≤ 2 * compSize c`, where `exprLitW` sums
  `2 * bits k + 2 ≥ natFieldBits k` over the static constants of `e`. A compiler that emits each
  literal once therefore has `wideSum ≤ 2 * size + (wide template constants)`.
* `exprNodes e ≤ exprSize e` and `compNodes c ≤ compSize c`. With a per-node overhead `≤ cL`
  (H5's `exprLen`, `cL = 33`), `|compile e| ≤ cL * exprSize e`.
* `ramProgramBits_le_of_size`: the headline form. Given `|p| ≤ cL * s`, `N ≤ cL * s + F`, and
  `wideSum N p ≤ 2 * s + m * (2 * bits W + 2)`, it concludes
  `ramProgramBits p ≤ 28 * (cL * s + 2) * bits (2 * cL * s + r + F) + 10 * s + 5 * m * (2 * bits W + 2)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSize

open _root_.MainSecurity (natFieldBits RAMInstr RAMCond RAMProgram ramInstrBits ramProgramBits)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface bits)
open Computational.Proofs.WordRAM.Compile.DescBits (InstrFieldsLe ProgFieldsLe ramInstrBits_le
  natFieldBits_mono natFieldBits_le_bits bits_mono one_le_bits)
open Computational.Proofs.WordRAM.Compile.Interface (exprSize compSize)

/-! ## 1. Per-instruction wide-field accounting -/

section Instr

variable {r : Nat}

/-- The largest numeric field of an instruction. -/
@[expose] def fmax : RAMInstr r → Nat
  | .const d v => max d.val v
  | .copy d s => max d.val s.val
  | .bin _ d i j => max d.val (max i.val j.val)
  | .load d a => max d.val a.val
  | .store a s => max a.val s.val
  | .jump t => t
  | .branch (.eq i j) t => max i.val (max j.val t)
  | .branch (.lt i j) t => max i.val (max j.val t)
  | .rand d s => max d.val s.val
  | .query p l o n => max p.val (max l.val (max o.val n.val))
  | .macro m p l o n => max m (max p.val (max l.val (max o.val n.val)))
  | .halt p l => max p.val l.val

theorem instrFieldsLe_fmax (i : RAMInstr r) : InstrFieldsLe (fmax i) i := by
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, i, j⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t | ⟨⟨i, j⟩ | ⟨i, j⟩, t⟩ |
      ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩ <;>
    simp only [InstrFieldsLe, fmax] <;> omega

/-- Extra description bits of an instruction whose largest field exceeds `N`. -/
@[expose] def wideBits (N : Nat) (i : RAMInstr r) : Nat :=
  if fmax i ≤ N then 0 else natFieldBits (fmax i)

theorem wideBits_le (N : Nat) (i : RAMInstr r) : wideBits N i ≤ natFieldBits (fmax i) := by
  unfold wideBits; split <;> omega

theorem wideBits_eq_zero {N : Nat} {i : RAMInstr r} (h : InstrFieldsLe N i) :
    wideBits N i = 0 := by
  have : fmax i ≤ N := by
    rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, i, j⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t | ⟨⟨i, j⟩ | ⟨i, j⟩, t⟩ |
        ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩ <;>
      simp only [InstrFieldsLe, fmax] at h ⊢ <;> omega
  simp [wideBits, this]

/-- **Per-instruction split bound**: small fields are charged at `natFieldBits N` each, and a
wide instruction additionally pays `5 * natFieldBits (fmax i)`. -/
theorem ramInstrBits_le_wide (N : Nat) (i : RAMInstr r) :
    ramInstrBits i ≤ 8 + 5 * natFieldBits N + 5 * wideBits N i := by
  unfold wideBits
  split
  · rename_i h
    have := ramInstrBits_le ((instrFieldsLe_fmax i).mono h)
    omega
  · have := ramInstrBits_le (instrFieldsLe_fmax i)
    omega

/-- Total wide-field bits of a program. -/
@[expose] def wideSum (N : Nat) (p : RAMProgram r) : Nat := (p.map (wideBits N)).sum

theorem wideSum_append (N : Nat) (p q : RAMProgram r) :
    wideSum N (p ++ q) = wideSum N p + wideSum N q := by
  simp [wideSum, List.map_append, List.sum_append]

theorem wideSum_cons (N : Nat) (i : RAMInstr r) (p : RAMProgram r) :
    wideSum N (i :: p) = wideBits N i + wideSum N p := by
  simp [wideSum]

theorem instrBitsSum_le_wide (N : Nat) (p : RAMProgram r) :
    (p.map ramInstrBits).sum ≤ p.length * (8 + 5 * natFieldBits N) + 5 * wideSum N p := by
  induction p with
  | nil => simp [wideSum]
  | cons i p ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, wideSum_cons]
    have := ramInstrBits_le_wide N i
    rw [Nat.succ_mul]
    omega

end Instr

/-! ## 2. Program description bits with wide fields -/

section Prog

variable {r : Nat}

/-- `natFieldBits` form of the split program bound. -/
theorem ramProgramBits_le_wide' (N : Nat) (p : RAMProgram r) :
    ramProgramBits p ≤ natFieldBits r + natFieldBits p.length +
      p.length * (8 + 5 * natFieldBits N) + 5 * wideSum N p := by
  unfold ramProgramBits
  have := instrBitsSum_le_wide N p
  omega

/-- **Split program bound, log form.** `N` bounds the small fields (registers, slots, jump
targets); wide fields are paid for in `wideSum N p`. -/
theorem ramProgramBits_le_wide (N : Nat) (p : RAMProgram r) :
    ramProgramBits p ≤ 28 * (p.length + 2) * bits (p.length + r + N) + 5 * wideSum N p := by
  have hp := ramProgramBits_le_wide' N p
  set M := p.length + r + N
  have hr : natFieldBits r ≤ 2 * bits M + 2 :=
    (natFieldBits_mono (by omega : r ≤ M)).trans (natFieldBits_le_bits M)
  have hl : natFieldBits p.length ≤ 2 * bits M + 2 :=
    (natFieldBits_mono (by omega : p.length ≤ M)).trans (natFieldBits_le_bits M)
  have hN : natFieldBits N ≤ 2 * bits M + 2 :=
    (natFieldBits_mono (by omega : N ≤ M)).trans (natFieldBits_le_bits M)
  have h1 := one_le_bits M
  have hmul : p.length * (8 + 5 * natFieldBits N) ≤ p.length * (28 * bits M) :=
    Nat.mul_le_mul_left _ (by omega)
  have : 28 * (p.length + 2) * bits M = p.length * (28 * bits M) + 56 * bits M := by ring
  omega

end Prog

/-! ## 3. Literal and node accounting against `exprSize` / `compSize` -/

section Size

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Wide-field budget of the static constants of `e`: `2 * bits k + 2 ≥ natFieldBits k` per
literal `nat k`, `mulK/divK/modK` factor, and loop bound `K`. -/
@[expose] def exprLitW : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ => 0
  | _, _, .unit => 0
  | _, _, .bool _ => 0
  | _, _, .nat n => 2 * bits n + 2
  | _, _, .add a b => exprLitW a + exprLitW b
  | _, _, .sub a b => exprLitW a + exprLitW b
  | _, _, .mulK k a => 2 * bits k + 2 + exprLitW a
  | _, _, .divK k a => 2 * bits k + 2 + exprLitW a
  | _, _, .modK k a => 2 * bits k + 2 + exprLitW a
  | _, _, .lt a b => exprLitW a + exprLitW b
  | _, _, .eqN a b => exprLitW a + exprLitW b
  | _, _, .not a => exprLitW a
  | _, _, .and a b => exprLitW a + exprLitW b
  | _, _, .ite c a b => exprLitW c + exprLitW a + exprLitW b
  | _, _, .pair a b => exprLitW a + exprLitW b
  | _, _, .fst a => exprLitW a
  | _, _, .snd a => exprLitW a
  | _, _, .inl a => exprLitW a
  | _, _, .inr a => exprLitW a
  | _, _, .none => 0
  | _, _, .some a => exprLitW a
  | _, _, .caseOpt e n s => exprLitW e + exprLitW n + exprLitW s
  | _, _, .caseSum e l r => exprLitW e + exprLitW l + exprLitW r
  | _, _, .letE e b => exprLitW e + exprLitW b
  | _, _, .op _ a => exprLitW a
  | _, _, .nil => 0
  | _, _, .cons x l => exprLitW x + exprLitW l
  | _, _, .len l => exprLitW l
  | _, _, .take n l => exprLitW n + exprLitW l
  | _, _, .appendL K a b => 2 * bits K + 2 + exprLitW a + exprLitW b
  | _, _, .findB K l p => 2 * bits K + 2 + exprLitW l + exprLitW p
  | _, _, .anyB K l p => 2 * bits K + 2 + exprLitW l + exprLitW p
  | _, _, .mapB K l f => 2 * bits K + 2 + exprLitW l + exprLitW f
  | _, _, .foldrB K l z f => 2 * bits K + 2 + exprLitW l + exprLitW z + exprLitW f
  | _, _, .tconst a => exprLitW a
  | _, _, .tget m i => exprLitW m + exprLitW i
  | _, _, .tset m i a => exprLitW m + exprLitW i + exprLitW a

/-- Number of AST nodes of `e`. -/
@[expose] def exprNodes : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ => 1
  | _, _, .unit => 1
  | _, _, .bool _ => 1
  | _, _, .nat _ => 1
  | _, _, .add a b => 1 + exprNodes a + exprNodes b
  | _, _, .sub a b => 1 + exprNodes a + exprNodes b
  | _, _, .mulK _ a => 1 + exprNodes a
  | _, _, .divK _ a => 1 + exprNodes a
  | _, _, .modK _ a => 1 + exprNodes a
  | _, _, .lt a b => 1 + exprNodes a + exprNodes b
  | _, _, .eqN a b => 1 + exprNodes a + exprNodes b
  | _, _, .not a => 1 + exprNodes a
  | _, _, .and a b => 1 + exprNodes a + exprNodes b
  | _, _, .ite c a b => 1 + exprNodes c + exprNodes a + exprNodes b
  | _, _, .pair a b => 1 + exprNodes a + exprNodes b
  | _, _, .fst a => 1 + exprNodes a
  | _, _, .snd a => 1 + exprNodes a
  | _, _, .inl a => 1 + exprNodes a
  | _, _, .inr a => 1 + exprNodes a
  | _, _, .none => 1
  | _, _, .some a => 1 + exprNodes a
  | _, _, .caseOpt e n s => 1 + exprNodes e + exprNodes n + exprNodes s
  | _, _, .caseSum e l r => 1 + exprNodes e + exprNodes l + exprNodes r
  | _, _, .letE e b => 1 + exprNodes e + exprNodes b
  | _, _, .op _ a => 1 + exprNodes a
  | _, _, .nil => 1
  | _, _, .cons x l => 1 + exprNodes x + exprNodes l
  | _, _, .len l => 1 + exprNodes l
  | _, _, .take n l => 1 + exprNodes n + exprNodes l
  | _, _, .appendL _ a b => 1 + exprNodes a + exprNodes b
  | _, _, .findB _ l p => 1 + exprNodes l + exprNodes p
  | _, _, .anyB _ l p => 1 + exprNodes l + exprNodes p
  | _, _, .mapB _ l f => 1 + exprNodes l + exprNodes f
  | _, _, .foldrB _ l z f => 1 + exprNodes l + exprNodes z + exprNodes f
  | _, _, .tconst a => 1 + exprNodes a
  | _, _, .tget m i => 1 + exprNodes m + exprNodes i
  | _, _, .tset m i a => 1 + exprNodes m + exprNodes i + exprNodes a

theorem exprLitW_le {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprLitW e ≤ 2 * exprSize e := by
  induction e <;> simp only [exprLitW, exprSize] <;> omega

theorem exprNodes_le {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprNodes e ≤ exprSize e := by
  induction e <;> simp only [exprNodes, exprSize] <;> omega

/-- Wide-field budget of the static constants of a computation. -/
@[expose] def compLitW : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => exprLitW e
  | _, _, .bind c k => compLitW c + compLitW k
  | _, _, .ite b c d => exprLitW b + compLitW c + compLitW d
  | _, _, .caseOpt e n s => exprLitW e + compLitW n + compLitW s
  | _, _, .caseSum e l r => exprLitW e + compLitW l + compLitW r
  | _, _, .sample _ e => exprLitW e
  | _, _, .query _ e => exprLitW e
  | _, _, .iter n e body => 2 * bits n + 2 + exprLitW e + compLitW body
  | _, _, .findM K l p => 2 * bits K + 2 + exprLitW l + compLitW p
  | _, _, .anyM K l p => 2 * bits K + 2 + exprLitW l + compLitW p
  | _, _, .mapM K l f => 2 * bits K + 2 + exprLitW l + compLitW f
  | _, _, .consumeFirstM K l p mk => 2 * bits K + 2 + exprLitW l + compLitW p + exprLitW mk
  | _, _, .foldM K l z f => 2 * bits K + 2 + exprLitW l + exprLitW z + compLitW f

/-- Number of AST nodes of a computation (expression nodes included). -/
@[expose] def compNodes : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => 1 + exprNodes e
  | _, _, .bind c k => 1 + compNodes c + compNodes k
  | _, _, .ite b c d => 1 + exprNodes b + compNodes c + compNodes d
  | _, _, .caseOpt e n s => 1 + exprNodes e + compNodes n + compNodes s
  | _, _, .caseSum e l r => 1 + exprNodes e + compNodes l + compNodes r
  | _, _, .sample _ e => 1 + exprNodes e
  | _, _, .query _ e => 1 + exprNodes e
  | _, _, .iter _ e body => 1 + exprNodes e + compNodes body
  | _, _, .findM _ l p => 1 + exprNodes l + compNodes p
  | _, _, .anyM _ l p => 1 + exprNodes l + compNodes p
  | _, _, .mapM _ l f => 1 + exprNodes l + compNodes f
  | _, _, .consumeFirstM _ l p mk => 1 + exprNodes l + compNodes p + exprNodes mk
  | _, _, .foldM _ l z f => 1 + exprNodes l + exprNodes z + compNodes f

theorem compLitW_le {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW c ≤ 2 * compSize c := by
  induction c with
  | ret e => have := exprLitW_le e; simp only [compLitW, compSize]; omega
  | bind c k ihc ihk => simp only [compLitW, compSize]; omega
  | ite b c d ihc ihd => have := exprLitW_le b; simp only [compLitW, compSize]; omega
  | caseOpt e n s ihn ihs => have := exprLitW_le e; simp only [compLitW, compSize]; omega
  | caseSum e l r ihl ihr => have := exprLitW_le e; simp only [compLitW, compSize]; omega
  | sample _ e => have := exprLitW_le e; simp only [compLitW, compSize]; omega
  | query _ e => have := exprLitW_le e; simp only [compLitW, compSize]; omega
  | iter n e body ih => have := exprLitW_le e; simp only [compLitW, compSize]; omega
  | findM K l p ih => have := exprLitW_le l; simp only [compLitW, compSize]; omega
  | anyM K l p ih => have := exprLitW_le l; simp only [compLitW, compSize]; omega
  | mapM K l f ih => have := exprLitW_le l; simp only [compLitW, compSize]; omega
  | consumeFirstM K l p mk ih =>
    have := exprLitW_le l; have := exprLitW_le mk; simp only [compLitW, compSize]; omega
  | foldM K l z f ih =>
    have := exprLitW_le l; have := exprLitW_le z; simp only [compLitW, compSize]; omega

theorem compNodes_le {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes c ≤ compSize c := by
  induction c with
  | ret e => have := exprNodes_le e; simp only [compNodes, compSize]; omega
  | bind c k ihc ihk => simp only [compNodes, compSize]; omega
  | ite b c d ihc ihd => have := exprNodes_le b; simp only [compNodes, compSize]; omega
  | caseOpt e n s ihn ihs => have := exprNodes_le e; simp only [compNodes, compSize]; omega
  | caseSum e l r ihl ihr => have := exprNodes_le e; simp only [compNodes, compSize]; omega
  | sample _ e => have := exprNodes_le e; simp only [compNodes, compSize]; omega
  | query _ e => have := exprNodes_le e; simp only [compNodes, compSize]; omega
  | iter n e body ih => have := exprNodes_le e; simp only [compNodes, compSize]; omega
  | findM K l p ih => have := exprNodes_le l; simp only [compNodes, compSize]; omega
  | anyM K l p ih => have := exprNodes_le l; simp only [compNodes, compSize]; omega
  | mapM K l f ih => have := exprNodes_le l; simp only [compNodes, compSize]; omega
  | consumeFirstM K l p mk ih =>
    have := exprNodes_le l; have := exprNodes_le mk; simp only [compNodes, compSize]; omega
  | foldM K l z f ih =>
    have := exprNodes_le l; have := exprNodes_le z; simp only [compNodes, compSize]; omega

end Size

end Computational.Proofs.WordRAM.Compile.CodeSize
