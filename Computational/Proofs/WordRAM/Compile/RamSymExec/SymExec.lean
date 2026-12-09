/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4  -- proof-setup: allow-public-import

/-!
# Verified Reflective Word-RAM Symbolic Evaluator & `ram_symexec` Tactic (`SymExec`)

Untrusted, proof-only, `std3`-axiom-clean reflective symbolic execution engine for native
Word-RAM programs (`RAMInstr`), layered directly on top of `DetBT4`. Zero `native_decide`, zero
`bv_decide`, zero `unsafe`.

## Architecture

* **§1. Symbolic Expressions & Memory (`SymExpr`, `SymMem`, `mkBin`, `addrDisjoint`)**:
  deeply embedded symbolic word expressions and store-log memory with sound constant folding,
  affine offset canonicalization (`base + k₁ + k₂ ↦ base + (k₁ + k₂)`), reflective disjointness
  checking (`addrDisjoint`), store-to-load forwarding, and disjoint-store bypass (`SymMem.read`).
* **§2. Symbolic Register File & Straight-Line Evaluator (`SymState`, `symExecStraight`)**:
  sparse override register file (`SymRegs`, bounded by `r` entries so untouched registers reduce
  to `.initReg i` with zero `Function.update` nesting) and verified straight-line evaluator
  `symExecStraight : List (RAMInstr r) → SymState r → Option (SymState r)`, proved sound once via
  `symExecStraight_sound` and lifted directly to `DetBT4` (`symExecStraight_detBT4`).
* **§3. Canonical Register & Memory Frame Solver**:
  reflective register/memory preservation lemmas (`SymState.reg_preserved`,
  `SymState.mem_preserved`, `SymState.mem_at_preserved_sym`, `SymState.agreeOn_of_writes_outside`,
  `SymState.repr_preserved`, `SymState.blobAt_preserved`) plus standalone syntactic checkers
  (`writesReg`, `isStore`, `NoStore`, `AvoidRegs`, `OnlyWrites`).
* **§4. Bounded-Loop & Structured Control Symbolic Evaluators**:
  symbolic branch-condition evaluator (`symEvalCond`), reflective bounded-loop unroller
  (`symExecBoundedLoop`, proved sound to `DetBT4` via `symExecBoundedLoop_detBT4`), plus
  symbolic bridges for two-arm `ite` (`symExecIte_detBT4`), counted `for` loops
  (`symExecFor_detBT4`), and general `while` loops (`symExecWhile_detBT4`).
* **§5. Proof-Producing Tactic Wrapper Suite**:
  `ram_fits`, `ram_smallp`, `ram_qfree`, `ram_frame`, and `ram_symexec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_queries
  exec_queries AgreeOn Repr_stable)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB loopG QFree QFree.append QFree.cons
  QFree.nil)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 DetBT4Ex iteBlk whileBlk
  forBlk iteG maxField maxFields smallP_of_maxFields_le smallP_of_maxFields_trans smallP_iteBlk
  smallP_whileBlk qfreeCheck qfree_of_check qfree_of_isSimpleAll qfree_iteBlk qfree_whileBlk
  detBT4_straight detBT4_straight_reflective detBT4_ite detBT4_for detBT4_while detBT4_while_constB
  detBT4_loopDone detBT4_loopStep fits_mono fits_zero fits_one fits_pow fits64 fits_two_pow_sub_one
  fits_sub fits_div fits_mod fits_shiftRight fits_and_left fits_and_right fits_or fits_xor
  ramData_mk_regs ramData_mk_mem set_regs set_mem blobAt_stable blockAt_whileBlk_parts)

/-! ## §1. Symbolic Expressions, Memory, Normalization, and Reflective Disjointness -/

section SymExprMem

mutual
  /-- Deeply embedded symbolic Word-RAM expression over initial configuration data. -/
  inductive SymExpr (r : Nat) where
    | const (v : Nat)
    | initReg (i : Fin r)
    | bin (op : RAMBinOp) (lhs rhs : SymExpr r)
    | load (m : SymMem r) (addr : SymExpr r)

  /-- Deeply embedded symbolic Word-RAM memory (chronological store log atop initial memory). -/
  inductive SymMem (r : Nat) where
    | init
    | store (base : SymMem r) (addr val : SymExpr r)
end

mutual
  /-- Concrete evaluation of a symbolic expression against initial `RAMData`. -/
  @[expose] def SymExpr.eval {r : Nat} (d : RAMData r) : SymExpr r → Nat
    | .const v => v
    | .initReg i => d.regs i
    | .bin op lhs rhs => op.eval (lhs.eval d) (rhs.eval d)
    | .load m addr => m.eval d (addr.eval d)

  /-- Concrete evaluation of a symbolic memory against initial `RAMData`. -/
  @[expose] def SymMem.eval {r : Nat} (d : RAMData r) : SymMem r → Nat → Nat
    | .init => d.mem
    | .store base addr val => Function.update (base.eval d) (addr.eval d) (val.eval d)
end

mutual
  /-- Structural Boolean equality on `SymExpr`. -/
  @[expose] def SymExpr.beq {r : Nat} : SymExpr r → SymExpr r → Bool
    | .const v₁, .const v₂ => v₁ == v₂
    | .initReg i₁, .initReg i₂ => i₁ == i₂
    | .bin op₁ l₁ r₁, .bin op₂ l₂ r₂ => op₁ == op₂ && l₁.beq l₂ && r₁.beq r₂
    | .load m₁ a₁, .load m₂ a₂ => m₁.beq m₂ && a₁.beq a₂
    | _, _ => false

  /-- Structural Boolean equality on `SymMem`. -/
  @[expose] def SymMem.beq {r : Nat} : SymMem r → SymMem r → Bool
    | .init, .init => true
    | .store b₁ a₁ v₁, .store b₂ a₂ v₂ => b₁.beq b₂ && a₁.beq a₂ && v₁.beq v₂
    | _, _ => false
end

mutual
  theorem SymExpr.eq_of_beq {r : Nat} : ∀ {e₁ e₂ : SymExpr r}, e₁.beq e₂ = true → e₁ = e₂
    | .const v₁, .const v₂, h => by simp [SymExpr.beq] at h; rw [h]
    | .initReg i₁, .initReg i₂, h => by simp [SymExpr.beq] at h; rw [h]
    | .bin op₁ l₁ r₁, .bin op₂ l₂ r₂, h => by
      simp only [SymExpr.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, SymExpr.eq_of_beq h.1.2, SymExpr.eq_of_beq h.2]
    | .load m₁ a₁, .load m₂ a₂, h => by
      simp only [SymExpr.beq, Bool.and_eq_true] at h
      rw [SymMem.eq_of_beq h.1, SymExpr.eq_of_beq h.2]
    | .const _, .initReg _, h | .const _, .bin _ _ _, h | .const _, .load _ _, h
    | .initReg _, .const _, h | .initReg _, .bin _ _ _, h | .initReg _, .load _ _, h
    | .bin _ _ _, .const _, h | .bin _ _ _, .initReg _, h | .bin _ _ _, .load _ _, h
    | .load _ _, .const _, h | .load _ _, .initReg _, h | .load _ _, .bin _ _ _, h => by
      simp [SymExpr.beq] at h

  theorem SymMem.eq_of_beq {r : Nat} : ∀ {m₁ m₂ : SymMem r}, m₁.beq m₂ = true → m₁ = m₂
    | .init, .init, _ => rfl
    | .store b₁ a₁ v₁, .store b₂ a₂ v₂, h => by
      simp only [SymMem.beq, Bool.and_eq_true] at h
      rw [SymMem.eq_of_beq h.1.1, SymExpr.eq_of_beq h.1.2, SymExpr.eq_of_beq h.2]
    | .init, .store _ _ _, h | .store _ _ _, .init, h => by simp [SymMem.beq] at h
end

/-- Constructor-driven binary simplification: folds `.const`/`.const` and canonicalizes affine
offsets `(x + k₁) + k₂ ↦ x + (k₁ + k₂)` and `k + x ↦ x + k` without ever blocking on symbolic
`Nat` parameters. -/
@[expose] def mkBin {r : Nat} (op : RAMBinOp) (e₁ e₂ : SymExpr r) : SymExpr r :=
  match op, e₁, e₂ with
  | op, .const a, .const b => .const (op.eval a b)
  | .add, .bin .add x (.const k₁), .const k₂ => .bin .add x (.const (k₁ + k₂))
  | .add, .const k₁, .bin .add x (.const k₂) => .bin .add x (.const (k₁ + k₂))
  | .add, .const k, x => .bin .add x (.const k)
  | op, x, y => .bin op x y

theorem mkBin_eval {r : Nat} (d : RAMData r) (op : RAMBinOp) (e₁ e₂ : SymExpr r) :
    (mkBin op e₁ e₂).eval d = op.eval (e₁.eval d) (e₂.eval d) := by
  cases op <;> cases e₁ <;> cases e₂ <;>
    simp only [mkBin, SymExpr.eval, RAMBinOp.eval]
  case add.bin.const op' l' r' k₂ =>
    cases op' <;> cases r' <;> simp only [SymExpr.eval, RAMBinOp.eval]
    all_goals try omega
  case add.const.bin k₁ op' l' r' =>
    cases op' <;> cases r' <;> simp only [SymExpr.eval, RAMBinOp.eval]
    all_goals try omega
  case add.const.initReg => omega
  case add.const.load => omega

/-- Decompose a symbolic expression into an optional base and additive constant offset. -/
@[expose] def splitOffset {r : Nat} : SymExpr r → Option (SymExpr r) × Nat
  | .const k => (none, k)
  | .bin .add x (.const k) => (some x, k)
  | e => (some e, 0)

theorem splitOffset_eval {r : Nat} (d : RAMData r) (e : SymExpr r) :
    ((splitOffset e).1.map (·.eval d)).getD 0 + (splitOffset e).2 = e.eval d := by
  cases e with
  | const k => simp [splitOffset, SymExpr.eval]
  | initReg i => simp [splitOffset, SymExpr.eval]
  | load m a => simp [splitOffset, SymExpr.eval]
  | bin op l r =>
    cases op <;> cases r <;> simp [splitOffset, SymExpr.eval, RAMBinOp.eval]

/-- Reflective address-disjointness recognizer: returns `true` when two symbolic addresses are
provably distinct (distinct constants, or same base with distinct constant offsets). -/
@[expose] def addrDisjoint {r : Nat} (a b : SymExpr r) : Bool :=
  match splitOffset a, splitOffset b with
  | (none, k₁), (none, k₂) => k₁ != k₂
  | (some x₁, k₁), (some x₂, k₂) => x₁.beq x₂ && (k₁ != k₂)
  | _, _ => false

theorem addrDisjoint_sound {r : Nat} {a b : SymExpr r} (h : addrDisjoint a b = true)
    (d : RAMData r) : a.eval d ≠ b.eval d := by
  have ha := splitOffset_eval d a
  have hb := splitOffset_eval d b
  unfold addrDisjoint at h
  rcases h1 : splitOffset a with ⟨o₁, k₁⟩
  rcases h2 : splitOffset b with ⟨o₂, k₂⟩
  rw [h1] at ha h
  rw [h2] at hb h
  cases o₁ <;> cases o₂
  · simp only [bne_iff_ne, ne_eq] at h
    simp only [Option.map_none, Option.getD_none, Nat.zero_add] at ha hb
    omega
  · simp at h
  · simp at h
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have hx := SymExpr.eq_of_beq h.1
    subst hx
    simp only [Option.map_some, Option.getD_some] at ha hb
    omega

/-- Smart symbolic memory read: performs store-to-load forwarding (`a.beq a'`) and disjoint-store
bypass (`addrDisjoint a a'`) without generating proof obligations. -/
@[expose] def SymMem.read {r : Nat} : SymMem r → SymExpr r → SymExpr r
  | .init, a => .load .init a
  | .store base a' v, a =>
    if a.beq a' then v
    else if addrDisjoint a a' then base.read a
    else .load (.store base a' v) a

theorem SymMem.read_eval {r : Nat} (d : RAMData r) :
    ∀ (m : SymMem r) (a : SymExpr r), (m.read a).eval d = m.eval d (a.eval d)
  | .init, _ => rfl
  | .store base a' v, a => by
    unfold SymMem.read
    split
    · rename_i hEq
      have h := SymExpr.eq_of_beq hEq
      subst h
      simp [SymMem.eval]
    · split
      · rename_i _ hDisj
        have hne := addrDisjoint_sound hDisj d
        simp [SymMem.eval, Function.update_of_ne hne, SymMem.read_eval d base a]
      · rfl

/-- Smart symbolic memory write: overwrites an adjacent identical-address store in place. -/
@[expose] def SymMem.write {r : Nat} : SymMem r → SymExpr r → SymExpr r → SymMem r
  | .init, a, v => .store .init a v
  | .store base a' v', a, v =>
    if a.beq a' then .store base a v
    else .store (.store base a' v') a v

theorem SymMem.write_eval {r : Nat} (d : RAMData r) (m : SymMem r) (a v : SymExpr r) :
    (m.write a v).eval d = Function.update (m.eval d) (a.eval d) (v.eval d) := by
  cases m with
  | init => rfl
  | store base a' v' =>
    simp only [SymMem.write]
    split
    · rename_i hEq
      have h := SymExpr.eq_of_beq hEq
      subst h
      simp [SymMem.eval, Function.update_idem]
    · rfl

/-- Per-operation algebraic simplifiers (factored per op so the kernel equation compiler stays
linear and instantaneous). -/
@[expose] def simpAdd {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a + b)
  | x, .const 0 => x
  | .const 0, x => x
  | .bin .add x (.const k₁), .const k₂ => .bin .add x (.const (k₁ + k₂))
  | .const k₁, .bin .add x (.const k₂) => .bin .add x (.const (k₁ + k₂))
  | .const k, x => .bin .add x (.const k)
  | x, y => .bin .add x y

@[expose] def simpSub {r : Nat} (e₁ e₂ : SymExpr r) : SymExpr r :=
  match e₁, e₂ with
  | .const a, .const b => .const (a - b)
  | x, .const 0 => x
  | .bin .add x (.const k₁), .const k₂ =>
    if k₂ ≤ k₁ then (if k₁ = k₂ then x else .bin .add x (.const (k₁ - k₂)))
    else .bin .sub (.bin .add x (.const k₁)) (.const k₂)
  | x, y => if x.beq y then .const 0 else .bin .sub x y

@[expose] def simpMul {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a * b)
  | _, .const 0 => .const 0
  | .const 0, _ => .const 0
  | x, .const 1 => x
  | .const 1, x => x
  | x, y => .bin .mul x y

@[expose] def simpDiv {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a / b)
  | x, .const 1 => x
  | .const 0, _ => .const 0
  | x, y => .bin .div x y

@[expose] def simpMod {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a % b)
  | _, .const 1 => .const 0
  | .const 0, _ => .const 0
  | x, y => .bin .mod x y

@[expose] def simpAnd {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a &&& b)
  | _, .const 0 => .const 0
  | .const 0, _ => .const 0
  | x, y => .bin .and x y

@[expose] def simpOr {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a ||| b)
  | x, .const 0 => x
  | .const 0, x => x
  | x, y => .bin .or x y

@[expose] def simpXor {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a ^^^ b)
  | x, .const 0 => x
  | .const 0, x => x
  | x, y => .bin .xor x y

@[expose] def simpShiftL {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a <<< b)
  | x, .const 0 => x
  | x, y => .bin .shiftLeft x y

@[expose] def simpShiftR {r : Nat} : SymExpr r → SymExpr r → SymExpr r
  | .const a, .const b => .const (a >>> b)
  | x, .const 0 => x
  | x, y => .bin .shiftRight x y

/-- Stronger algebraic simplification pass (`0`/`1` identities + `SymMem.read` forwarding). -/
@[expose] def simpBin {r : Nat} : RAMBinOp → SymExpr r → SymExpr r → SymExpr r
  | .add => simpAdd
  | .sub => simpSub
  | .mul => simpMul
  | .div => simpDiv
  | .mod => simpMod
  | .and => simpAnd
  | .or => simpOr
  | .xor => simpXor
  | .shiftLeft => simpShiftL
  | .shiftRight => simpShiftR

private theorem simpAdd_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpAdd e₁ e₂).eval d = e₁.eval d + e₂.eval d := by
  fun_cases simpAdd e₁ e₂ <;> simp only [SymExpr.eval, RAMBinOp.eval] <;> omega

private theorem simpSub_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpSub e₁ e₂).eval d = e₁.eval d - e₂.eval d := by
  fun_cases simpSub e₁ e₂
  · rfl
  · simp [SymExpr.eval]
  · simp only [SymExpr.eval, RAMBinOp.eval]; omega
  · simp only [SymExpr.eval, RAMBinOp.eval]; omega
  · rfl
  · rename_i h; rw [SymExpr.eq_of_beq h]; simp [SymExpr.eval]
  · rfl

private theorem simpMul_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpMul e₁ e₂).eval d = e₁.eval d * e₂.eval d := by
  fun_cases simpMul e₁ e₂ <;> simp [SymExpr.eval, RAMBinOp.eval]

private theorem simpDiv_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpDiv e₁ e₂).eval d = e₁.eval d / e₂.eval d := by
  fun_cases simpDiv e₁ e₂ <;> simp [SymExpr.eval, RAMBinOp.eval]

private theorem simpMod_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpMod e₁ e₂).eval d = e₁.eval d % e₂.eval d := by
  fun_cases simpMod e₁ e₂ <;> simp [SymExpr.eval, RAMBinOp.eval, Nat.mod_one]

private theorem simpAnd_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpAnd e₁ e₂).eval d = (e₁.eval d &&& e₂.eval d) := by
  fun_cases simpAnd e₁ e₂ <;> simp [SymExpr.eval, RAMBinOp.eval]

private theorem simpOr_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpOr e₁ e₂).eval d = (e₁.eval d ||| e₂.eval d) := by
  fun_cases simpOr e₁ e₂ <;> simp [SymExpr.eval, RAMBinOp.eval]

private theorem simpXor_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpXor e₁ e₂).eval d = (e₁.eval d ^^^ e₂.eval d) := by
  fun_cases simpXor e₁ e₂ <;> simp [SymExpr.eval, RAMBinOp.eval]

private theorem simpShiftL_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpShiftL e₁ e₂).eval d = (e₁.eval d <<< e₂.eval d) := by
  fun_cases simpShiftL e₁ e₂ <;> simp [SymExpr.eval, RAMBinOp.eval]

private theorem simpShiftR_eval {r : Nat} (d : RAMData r) (e₁ e₂ : SymExpr r) :
    (simpShiftR e₁ e₂).eval d = (e₁.eval d >>> e₂.eval d) := by
  fun_cases simpShiftR e₁ e₂ <;> simp [SymExpr.eval, RAMBinOp.eval]

theorem simpBin_eval {r : Nat} (d : RAMData r) (op : RAMBinOp) (e₁ e₂ : SymExpr r) :
    (simpBin op e₁ e₂).eval d = op.eval (e₁.eval d) (e₂.eval d) := by
  cases op with
  | add => exact simpAdd_eval d e₁ e₂
  | sub => exact simpSub_eval d e₁ e₂
  | mul => exact simpMul_eval d e₁ e₂
  | div => exact simpDiv_eval d e₁ e₂
  | mod => exact simpMod_eval d e₁ e₂
  | and => exact simpAnd_eval d e₁ e₂
  | or => exact simpOr_eval d e₁ e₂
  | xor => exact simpXor_eval d e₁ e₂
  | shiftLeft => exact simpShiftL_eval d e₁ e₂
  | shiftRight => exact simpShiftR_eval d e₁ e₂

mutual
  /-- Full expression simplification pass (recursive `simpBin` + `SymMem.read`). -/
  @[expose] def SymExpr.simp {r : Nat} : SymExpr r → SymExpr r
    | .const v => .const v
    | .initReg i => .initReg i
    | .bin op l r => simpBin op l.simp r.simp
    | .load m a => m.simp.read a.simp

  /-- Full memory simplification pass. -/
  @[expose] def SymMem.simp {r : Nat} : SymMem r → SymMem r
    | .init => .init
    | .store b a v => b.simp.write a.simp v.simp
end

mutual
  theorem SymExpr.simp_eval {r : Nat} (d : RAMData r) :
      ∀ (e : SymExpr r), e.simp.eval d = e.eval d
    | .const _ => rfl
    | .initReg _ => rfl
    | .bin op l r => by
      simp only [SymExpr.simp, simpBin_eval, SymExpr.simp_eval d l, SymExpr.simp_eval d r,
        SymExpr.eval]
    | .load m a => by
      simp only [SymExpr.simp, SymMem.read_eval, SymMem.simp_eval d m, SymExpr.simp_eval d a,
        SymExpr.eval]

  theorem SymMem.simp_eval {r : Nat} (d : RAMData r) :
      ∀ (m : SymMem r), m.simp.eval d = m.eval d
    | .init => rfl
    | .store b a v => by
      simp only [SymMem.simp, SymMem.write_eval, SymMem.simp_eval d b, SymExpr.simp_eval d a,
        SymExpr.simp_eval d v, SymMem.eval]
end

end SymExprMem

/-! ## §2. Sparse Symbolic Register File, `SymState`, `symExecStraight`, & Soundness -/

section StraightEvaluator

variable {r : Nat}

/-- Sparse symbolic register file: stores only overwritten registers (at most `r` entries).
Untouched registers resolve directly to `.initReg i`. -/
abbrev SymRegs (r : Nat) := List (Fin r × SymExpr r)

/-- Look up register `i` in `regs`, returning `.initReg i` when untouched. -/
@[expose] def SymRegs.get : SymRegs r → Fin r → SymExpr r
  | [], i => .initReg i
  | (j, v) :: rest, i => if i = j then v else SymRegs.get rest i

/-- Update register `i` in-place (replacing any prior override so size stays `≤ r`). -/
@[expose] def SymRegs.set : SymRegs r → Fin r → SymExpr r → SymRegs r
  | [], i, v => [(i, v)]
  | (j, w) :: rest, i, v => if i = j then (i, v) :: rest else (j, w) :: SymRegs.set rest i v

/-- Concrete register file obtained by evaluating `regs` against initial data `d`. -/
@[expose] def SymRegs.eval (regs : SymRegs r) (d : RAMData r) (i : Fin r) : Nat :=
  (SymRegs.get regs i).eval d

/-- Whether register `i` appears in the sparse override list. -/
@[expose] def SymRegs.hasReg : SymRegs r → Fin r → Bool
  | [], _ => false
  | (j, _) :: rest, i => (i == j) || SymRegs.hasReg rest i

@[simp] theorem SymRegs.get_nil (i : Fin r) :
    SymRegs.get ([] : SymRegs r) i = .initReg i := rfl

@[simp] theorem SymRegs.eval_nil (d : RAMData r) :
    SymRegs.eval ([] : SymRegs r) d = d.regs := by
  funext i; rfl

theorem SymRegs.get_set_self (regs : SymRegs r) (i : Fin r) (v : SymExpr r) :
    SymRegs.get (SymRegs.set regs i v) i = v := by
  induction regs with
  | nil => simp [SymRegs.set, SymRegs.get]
  | cons p rest ih =>
    rcases p with ⟨j, w⟩
    unfold SymRegs.set
    by_cases h : i = j
    · subst h; simp [SymRegs.get]
    · simp [h, SymRegs.get, ih]

theorem SymRegs.get_set_ne (regs : SymRegs r) {i k : Fin r} (hne : k ≠ i) (v : SymExpr r) :
    SymRegs.get (SymRegs.set regs i v) k = SymRegs.get regs k := by
  induction regs with
  | nil => simp [SymRegs.set, SymRegs.get, hne]
  | cons p rest ih =>
    rcases p with ⟨j, w⟩
    unfold SymRegs.set
    by_cases hij : i = j
    · subst hij
      simp [SymRegs.get, hne]
    · simp only [hij, ite_false, SymRegs.get]
      by_cases hkj : k = j
      · simp [hkj]
      · simp [hkj, ih]

theorem SymRegs.eval_set (regs : SymRegs r) (d : RAMData r) (i : Fin r) (v : SymExpr r) :
    SymRegs.eval (SymRegs.set regs i v) d = Function.update (SymRegs.eval regs d) i (v.eval d) := by
  funext k
  by_cases h : k = i
  · subst h
    simp [SymRegs.eval, SymRegs.get_set_self]
  · simp [SymRegs.eval, SymRegs.get_set_ne regs h, Function.update_of_ne h]

theorem SymRegs.get_of_not_hasReg : ∀ (regs : SymRegs r) (i : Fin r),
    SymRegs.hasReg regs i = false → SymRegs.get regs i = .initReg i
  | [], _, _ => rfl
  | (j, _) :: rest, i, h => by
    simp only [SymRegs.hasReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [SymRegs.get, h.1, ite_false]
    exact SymRegs.get_of_not_hasReg rest i h.2

theorem SymRegs.eval_of_not_hasReg (regs : SymRegs r) (d : RAMData r) (i : Fin r)
    (h : SymRegs.hasReg regs i = false) :
    SymRegs.eval regs d i = d.regs i := by
  simp [SymRegs.eval, SymRegs.get_of_not_hasReg regs i h, SymExpr.eval]

/-- Simplify every register expression in a sparse register file. -/
@[expose] def SymRegs.simp : SymRegs r → SymRegs r
  | [] => []
  | (j, v) :: rest => (j, v.simp) :: SymRegs.simp rest

theorem SymRegs.eval_simp (regs : SymRegs r) (d : RAMData r) :
    SymRegs.eval (SymRegs.simp regs) d = SymRegs.eval regs d := by
  funext i
  induction regs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, v⟩
    simp only [SymRegs.simp, SymRegs.eval, SymRegs.get] at ih ⊢
    by_cases h : i = j
    · simp [h, SymExpr.simp_eval]
    · simp [h, ih]

/-- Symbolic state produced by straight-line and bounded-loop Word-RAM symbolic execution. -/
structure SymState (r : Nat) where
  regs : SymRegs r
  mem : SymMem r
  safeObls : List (SymExpr r)
  touchObls : List (SymExpr r)
  steps : Nat

/-- Initial symbolic state before executing any instruction. -/
@[expose] def SymState.init (r : Nat) : SymState r :=
  { regs := [], mem := .init, safeObls := [], touchObls := [], steps := 0 }

/-- Simplify all register, memory, safety, and touched expressions in a `SymState`. -/
@[expose] def SymState.simp (st : SymState r) : SymState r :=
  { regs := SymRegs.simp st.regs
    mem := st.mem.simp
    safeObls := st.safeObls.map SymExpr.simp
    touchObls := st.touchObls.map SymExpr.simp
    steps := st.steps }

/-- Symbolic state agrees with concrete machine data `cur` relative to initial data `d0`. -/
@[expose] def SymState.MatchesData (st : SymState r) (d0 cur : RAMData r) : Prop :=
  cur.regs = SymRegs.eval st.regs d0 ∧ cur.mem = st.mem.eval d0

theorem SymState.matchesData_init (d0 : RAMData r) :
    (SymState.init r).MatchesData d0 d0 :=
  ⟨by simp [SymState.init], rfl⟩

/-- Flat conjunction of `Fits w (e.eval d)` across a list of symbolic expressions. -/
@[expose] def SafeAllObls (w : Nat) (d : RAMData r) : List (SymExpr r) → Prop
  | [] => True
  | e :: es => Fits w (e.eval d) ∧ SafeAllObls w d es

/-- Flat conjunction of `e.eval d < B` across a list of symbolic expressions. -/
@[expose] def TouchAllObls (B : Nat) (d : RAMData r) : List (SymExpr r) → Prop
  | [] => True
  | e :: es => e.eval d < B ∧ TouchAllObls B d es

theorem safeAllObls_iff (w : Nat) (d : RAMData r) (es : List (SymExpr r)) :
    SafeAllObls w d es ↔ ∀ e ∈ es, Fits w (e.eval d) := by
  induction es with
  | nil => simp [SafeAllObls]
  | cons e es ih =>
    simp only [SafeAllObls, ih, List.mem_cons, forall_eq_or_imp]

theorem touchAllObls_iff (B : Nat) (d : RAMData r) (es : List (SymExpr r)) :
    TouchAllObls B d es ↔ ∀ e ∈ es, e.eval d < B := by
  induction es with
  | nil => simp [TouchAllObls]
  | cons e es ih =>
    simp only [TouchAllObls, ih, List.mem_cons, forall_eq_or_imp]

theorem safeAllObls_map_simp (w : Nat) (d : RAMData r) (es : List (SymExpr r)) :
    SafeAllObls w d (es.map SymExpr.simp) ↔ SafeAllObls w d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, SafeAllObls, SymExpr.simp_eval, ih]

theorem touchAllObls_map_simp (B : Nat) (d : RAMData r) (es : List (SymExpr r)) :
    TouchAllObls B d (es.map SymExpr.simp) ↔ TouchAllObls B d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, TouchAllObls, SymExpr.simp_eval, ih]

/-- Symbolically execute one simple Word-RAM instruction (`const`, `copy`, `bin`, `load`, `store`).
Pattern-matches `st` directly (avoiding record-update duplication) so chains of `k` steps stay
strictly `O(k)` in kernel term size. Returns `none` on non-simple instructions. -/
@[expose] def symExecInstr (i : RAMInstr r) : SymState r → Option (SymState r)
  | ⟨regs, mem, safeObls, touchObls, steps⟩ =>
    match i with
    | .const d v =>
      some ⟨SymRegs.set regs d (.const v), mem, .const v :: safeObls, touchObls, steps + 1⟩
    | .copy d s =>
      some ⟨SymRegs.set regs d (SymRegs.get regs s), mem, safeObls, touchObls, steps + 1⟩
    | .bin f d a b =>
      let res := mkBin f (SymRegs.get regs a) (SymRegs.get regs b)
      some ⟨SymRegs.set regs d res, mem, res :: safeObls, touchObls, steps + 1⟩
    | .load d a =>
      let addr := SymRegs.get regs a
      some ⟨SymRegs.set regs d (.load mem addr), mem, safeObls, addr :: touchObls, steps + 1⟩
    | .store a s =>
      let addr := SymRegs.get regs a
      let val := SymRegs.get regs s
      some ⟨regs, .store mem addr val, safeObls, addr :: touchObls, steps + 1⟩
    | _ => none

/-- **Verified straight-line Word-RAM symbolic evaluator**: executes a list of simple instructions
against `st`, accumulating register/memory effects and safety/touched obligations. -/
@[expose] def symExecStraight : List (RAMInstr r) → SymState r → Option (SymState r)
  | [], st => some st
  | i :: is, st =>
    match symExecInstr i st with
    | none => none
    | some st' => symExecStraight is st'

theorem symExecStraight_nil (st : SymState r) : symExecStraight [] st = some st := rfl

theorem symExecStraight_cons (i : RAMInstr r) (is : List (RAMInstr r)) (st : SymState r) :
    symExecStraight (i :: is) st =
      match symExecInstr i st with
      | none => none
      | some st' => symExecStraight is st' := rfl

theorem symExecStraight_append (is js : List (RAMInstr r)) (st : SymState r) :
    symExecStraight (is ++ js) st =
      match symExecStraight is st with
      | none => none
      | some st' => symExecStraight js st' := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, symExecStraight_cons]
    cases symExecInstr i st with
    | none => rfl
    | some st' => exact ih st'

/-- Single-instruction soundness of `symExecInstr`. -/
theorem symExecInstr_sound {i : RAMInstr r} {st st' : SymState r}
    (h : symExecInstr i st = some st') :
    isSimple i = true ∧
    st'.steps = st.steps + 1 ∧
    (∀ e ∈ st.safeObls, e ∈ st'.safeObls) ∧
    (∀ e ∈ st.touchObls, e ∈ st'.touchObls) ∧
    (∀ (d0 : RAMData r) (c : RAMCfg r), st.MatchesData d0 c.data →
      st'.MatchesData d0 (exec i c).data ∧
      (∀ w, (∀ e ∈ st'.safeObls, Fits w (e.eval d0)) → Safe w i c) ∧
      (∀ B, (∀ e ∈ st'.touchObls, e.eval d0 < B) → InstrTouchedBelow B i c)) := by
  rcases st with ⟨regs, mem, safeObls, touchObls, steps⟩
  cases i with
  | const d v =>
    simp only [symExecInstr, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun e he => List.mem_cons_of_mem _ he, fun _ he => he, ?_⟩
    intro d0 c ⟨hregs, hmem⟩
    refine ⟨⟨?_, hmem⟩, ?_, fun _ _ => trivial⟩
    · simp only [exec, RAMData.set, SymRegs.eval_set, hregs, SymExpr.eval]
    · intro w hw
      exact hw (.const v) (List.mem_cons_self ..)
  | copy d s =>
    simp only [symExecInstr, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun _ he => he, fun _ he => he, ?_⟩
    intro d0 c ⟨hregs, hmem⟩
    refine ⟨⟨?_, hmem⟩, fun _ _ => trivial, fun _ _ => trivial⟩
    simp only [exec, RAMData.set, SymRegs.eval_set, hregs, SymRegs.eval]
  | bin f d a b =>
    simp only [symExecInstr, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun e he => List.mem_cons_of_mem _ he, fun _ he => he, ?_⟩
    intro d0 c ⟨hregs, hmem⟩
    refine ⟨⟨?_, hmem⟩, ?_, fun _ _ => trivial⟩
    · simp only [exec, RAMData.set, SymRegs.eval_set, hregs, mkBin_eval, SymRegs.eval]
    · intro w hw
      have hfit := hw (mkBin f (SymRegs.get regs a) (SymRegs.get regs b))
        (List.mem_cons_self ..)
      simpa only [Safe, hregs, mkBin_eval, SymRegs.eval] using hfit
  | load d a =>
    simp only [symExecInstr, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun _ he => he, fun e he => List.mem_cons_of_mem _ he, ?_⟩
    intro d0 c ⟨hregs, hmem⟩
    refine ⟨⟨?_, hmem⟩, fun _ _ => trivial, ?_⟩
    · simp only [exec, RAMData.set, SymRegs.eval_set, hregs, hmem, SymExpr.eval, SymRegs.eval]
    · intro B hB
      have hlt := hB (SymRegs.get regs a) (List.mem_cons_self ..)
      simpa only [InstrTouchedBelow, hregs, SymRegs.eval] using hlt
  | store a s =>
    simp only [symExecInstr, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun _ he => he, fun e he => List.mem_cons_of_mem _ he, ?_⟩
    intro d0 c ⟨hregs, hmem⟩
    refine ⟨⟨hregs, ?_⟩, fun _ _ => trivial, ?_⟩
    · simp only [exec, SymMem.eval, hregs, hmem, SymRegs.eval]
    · intro B hB
      have hlt := hB (SymRegs.get regs a) (List.mem_cons_self ..)
      simpa only [InstrTouchedBelow, hregs, SymRegs.eval] using hlt
  | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
    simp [symExecInstr] at h

/-- **Master soundness theorem (`symExecStraight_sound`)**: any successful symbolic run
`symExecStraight is st0 = some st1` certifies simplicity (`isSimpleAll`, hence `QFree`), exact
step count, exact register & memory semantics for `execs is`, safety (`SafeAll`), and touched
address bounds (`InstrsTouchedBelow`). -/
theorem symExecStraight_sound :
    ∀ (is : List (RAMInstr r)) (st0 st1 : SymState r),
      symExecStraight is st0 = some st1 →
      isSimpleAll is = true ∧
      st1.steps = st0.steps + is.length ∧
      (∀ e ∈ st0.safeObls, e ∈ st1.safeObls) ∧
      (∀ e ∈ st0.touchObls, e ∈ st1.touchObls) ∧
      (∀ (d0 : RAMData r) (c : RAMCfg r), st0.MatchesData d0 c.data →
        st1.MatchesData d0 (execs is c).data ∧
        (∀ w, SafeAllObls w d0 st1.safeObls → SafeAll w is c) ∧
        (∀ B, TouchAllObls B d0 st1.touchObls → InstrsTouchedBelow B is c))
  | [], st0, st1, h => by
    simp only [symExecStraight, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun _ he => he, fun _ he => he, ?_⟩
    intro d0 c hm
    exact ⟨hm, fun _ _ => trivial, fun _ _ => trivial⟩
  | i :: is, st0, st1, h => by
    simp only [symExecStraight] at h
    cases hi : symExecInstr i st0 with
    | none => simp [hi] at h
    | some stMid =>
      rw [hi] at h
      obtain ⟨hsim1, hsteps1, hsafeSub1, htouchSub1, hsem1⟩ := symExecInstr_sound hi
      obtain ⟨hsim2, hsteps2, hsafeSub2, htouchSub2, hsem2⟩ :=
        symExecStraight_sound is stMid st1 h
      refine ⟨by simp [isSimpleAll, hsim1, hsim2], by simp [hsteps2, hsteps1]; omega,
        fun e he => hsafeSub2 e (hsafeSub1 e he),
        fun e he => htouchSub2 e (htouchSub1 e he), ?_⟩
      intro d0 c hm
      obtain ⟨hmMid, hsafe1, htouch1⟩ := hsem1 d0 c hm
      obtain ⟨hmEnd, hsafe2, htouch2⟩ := hsem2 d0 (exec i c) hmMid
      refine ⟨hmEnd, ?_, ?_⟩
      · intro w hOb
        have hOb' := (safeAllObls_iff w d0 st1.safeObls).mp hOb
        refine ⟨hsafe1 w (fun e he => hOb' e (hsafeSub2 e he)), hsafe2 w hOb⟩
      · intro B hOb
        have hOb' := (touchAllObls_iff B d0 st1.touchObls).mp hOb
        refine ⟨htouch1 B (fun e he => hOb' e (htouchSub2 e he)), htouch2 B hOb⟩

/-- Specialization of `symExecStraight_sound` from `SymState.init r`. -/
theorem symExecStraight_init_sound {is : List (RAMInstr r)} {st : SymState r}
    (h : symExecStraight is (SymState.init r) = some st) :
    isSimpleAll is = true ∧
    QFree is ∧
    st.steps = is.length ∧
    (∀ c : RAMCfg r,
      (execs is c).data.regs = SymRegs.eval st.regs c.data ∧
      (execs is c).data.mem = st.mem.eval c.data ∧
      (∀ w, SafeAllObls w c.data st.safeObls → SafeAll w is c) ∧
      (∀ B, TouchAllObls B c.data st.touchObls → InstrsTouchedBelow B is c)) := by
  obtain ⟨hsim, hsteps, -, -, hsem⟩ := symExecStraight_sound is (SymState.init r) st h
  refine ⟨hsim, qfree_of_isSimpleAll hsim, by simpa [SymState.init] using hsteps, fun c => ?_⟩
  obtain ⟨⟨hregs, hmem⟩, hsafe, htouch⟩ := hsem c.data c (SymState.matchesData_init c.data)
  exact ⟨hregs, hmem, hsafe, htouch⟩

/-- Simplified-state corollary: evaluates `is`, then applies `SymState.simp` (with store-load
forwarding and disjoint-store bypass) while preserving exact semantics. -/
theorem symExecStraight_simp_sound {is : List (RAMInstr r)} {st stS : SymState r}
    (h : symExecStraight is (SymState.init r) = some st) (hS : st.simp = stS) :
    isSimpleAll is = true ∧
    QFree is ∧
    stS.steps = is.length ∧
    (∀ c : RAMCfg r,
      (execs is c).data.regs = SymRegs.eval stS.regs c.data ∧
      (execs is c).data.mem = stS.mem.eval c.data ∧
      (∀ w, SafeAllObls w c.data stS.safeObls → SafeAll w is c) ∧
      (∀ B, TouchAllObls B c.data stS.touchObls → InstrsTouchedBelow B is c)) := by
  subst hS
  obtain ⟨hsim, hqf, hsteps, hsem⟩ := symExecStraight_init_sound h
  refine ⟨hsim, hqf, hsteps, fun c => ?_⟩
  obtain ⟨hregs, hmem, hsafe, htouch⟩ := hsem c
  refine ⟨by rw [hregs, SymState.simp, SymRegs.eval_simp],
    by rw [hmem, SymState.simp, SymMem.simp_eval],
    fun w hw => hsafe w ((safeAllObls_map_simp w c.data st.safeObls).mp hw),
    fun B hB => htouch B ((touchAllObls_map_simp B c.data st.touchObls).mp hB)⟩

/-- Direct symbolic-execution constructor for `DetBT4` on straight-line blocks. -/
theorem symExecStraight_detBT4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w N t : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (is : List (RAMInstr numRegs)) {st : SymState numRegs}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is)
    (hrun : symExecStraight is (SymState.init numRegs) = some st)
    (hmax : maxFields is ≤ N)
    (ht : is.length ≤ t)
    (hsafe : ∀ c, Pre c → SafeAllObls w c.data st.safeObls)
    (htch : ∀ c, Pre c → TouchAllObls (B c) c.data st.touchObls)
    (hQ : ∀ c, c.pc = o → Pre c →
      (execs is c).data.regs = SymRegs.eval st.regs c.data →
      (execs is c).data.mem = st.mem.eval c.data →
      Q c (execs is c)) :
    DetBT4 (spec := spec) w M p o is N Pre (execs is) Q t B := by
  obtain ⟨-, hqf, -, hsem⟩ := symExecStraight_init_sound hrun
  refine (detBT4_straight is o N hb
    (fun c hc => (hsem c).2.2.1 w (hsafe c hc))
    (fun c hc => (hsem c).2.2.2 (B c) (htch c hc))
    (smallP_of_maxFields_le hmax) hqf).mono'
    (fun _ hc => hc)
    (fun c hpc hc _ => hQ c hpc hc (hsem c).1 (hsem c).2.1) ht

/-- Simplified-state constructor for `DetBT4` (applies `SymState.simp` so store-load forwarding
and disjoint-store bypass are already reduced in the obligations and postcondition). -/
theorem symExecStraight_detBT4_simp {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w N t : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (is : List (RAMInstr numRegs)) {stS : SymState numRegs}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is)
    (hrun : (symExecStraight is (SymState.init numRegs)).map SymState.simp = some stS)
    (hmax : maxFields is ≤ N)
    (ht : is.length ≤ t)
    (hsafe : ∀ c, Pre c → SafeAllObls w c.data stS.safeObls)
    (htch : ∀ c, Pre c → TouchAllObls (B c) c.data stS.touchObls)
    (hQ : ∀ c, c.pc = o → Pre c →
      (execs is c).data.regs = SymRegs.eval stS.regs c.data →
      (execs is c).data.mem = stS.mem.eval c.data →
      Q c (execs is c)) :
    DetBT4 (spec := spec) w M p o is N Pre (execs is) Q t B := by
  cases h0 : symExecStraight is (SymState.init numRegs) with
  | none => simp [h0] at hrun
  | some st =>
    rw [h0, Option.map_some, Option.some.injEq] at hrun
    obtain ⟨-, hqf, -, hsem⟩ := symExecStraight_simp_sound h0 hrun
    refine (detBT4_straight is o N hb
      (fun c hc => (hsem c).2.2.1 w (hsafe c hc))
      (fun c hc => (hsem c).2.2.2 (B c) (htch c hc))
      (smallP_of_maxFields_le hmax) hqf).mono'
      (fun _ hc => hc)
      (fun c hpc hc _ => hQ c hpc hc (hsem c).1 (hsem c).2.1) ht

end StraightEvaluator

/-! ## §3. Canonical Register & Memory Frame Solver -/

section FrameSolver

variable {r : Nat}

/-- List of `(addr, val)` writes recorded in a symbolic memory (newest first). -/
@[expose] def SymMem.writes : SymMem r → List (SymExpr r × SymExpr r)
  | .init => []
  | .store base a v => (a, v) :: base.writes

/-- `true` iff the symbolic memory has zero stores. -/
@[expose] def SymMem.isInit : SymMem r → Bool
  | .init => true
  | .store _ _ _ => false

theorem SymMem.eval_eq_of_isInit {m : SymMem r} (h : m.isInit = true) (d : RAMData r) :
    m.eval d = d.mem := by
  cases m with
  | init => rfl
  | store _ _ _ => simp [SymMem.isInit] at h

/-- Memory read at `a` is unchanged if `a` differs from every recorded store address. -/
theorem SymMem.eval_at_of_ne (d : RAMData r) :
    ∀ (m : SymMem r) (a : Nat), (∀ p ∈ m.writes, a ≠ p.1.eval d) → m.eval d a = d.mem a
  | .init, _, _ => rfl
  | .store base addr val, a, h => by
    have hne : a ≠ addr.eval d := h (addr, val) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ base.writes, a ≠ p.1.eval d := fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [SymMem.eval, Function.update_of_ne hne]
    exact SymMem.eval_at_of_ne d base a hrest

/-- Reflective single-address memory frame: if `addrDisjoint target a` holds for every recorded
write `(a, _)` in `m`, then `m.eval d (target.eval d) = d.mem (target.eval d)`. -/
theorem SymMem.eval_at_of_symDisjoint {m : SymMem r} {target : SymExpr r}
    (h : (m.writes.all fun p => addrDisjoint target p.1) = true) (d : RAMData r) :
    m.eval d (target.eval d) = d.mem (target.eval d) := by
  refine SymMem.eval_at_of_ne d m (target.eval d) (fun p hp => ?_)
  rw [List.all_eq_true] at h
  exact addrDisjoint_sound (h p hp) d

/-- Range preservation (`AgreeOn lo hi`): holds whenever every recorded write lies outside `[lo, hi)`. -/
theorem SymMem.agreeOn_of_writes_outside {lo hi : Nat} {m : SymMem r} (d : RAMData r)
    (h : ∀ p ∈ m.writes, p.1.eval d < lo ∨ hi ≤ p.1.eval d) :
    AgreeOn lo hi d.mem (m.eval d) := by
  intro z hz1 hz2
  refine SymMem.eval_at_of_ne d m z (fun p hp => ?_)
  rcases h p hp with hlt | hge <;> omega

/-- Flat conjunction of write-outside-interval obligations (`addr < lo ∨ hi ≤ addr`). -/
@[expose] def WritesOutside (lo hi : Nat) (d : RAMData r) : List (SymExpr r × SymExpr r) → Prop
  | [] => True
  | (a, _) :: rest => (a.eval d < lo ∨ hi ≤ a.eval d) ∧ WritesOutside lo hi d rest

theorem writesOutside_iff (lo hi : Nat) (d : RAMData r) (ws : List (SymExpr r × SymExpr r)) :
    WritesOutside lo hi d ws ↔ ∀ p ∈ ws, p.1.eval d < lo ∨ hi ≤ p.1.eval d := by
  induction ws with
  | nil => simp [WritesOutside]
  | cons p rest ih =>
    rcases p with ⟨a, v⟩
    simp only [WritesOutside, ih, List.mem_cons, forall_eq_or_imp]

/-- Canonical register preservation from `symExecStraight`. -/
theorem SymState.reg_preserved {is : List (RAMInstr r)} {st : SymState r}
    (hrun : symExecStraight is (SymState.init r) = some st) (i : Fin r)
    (hnot : SymRegs.hasReg st.regs i = false) (c : RAMCfg r) :
    (execs is c).data.regs i = c.data.regs i := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound hrun
  rw [(hsem c).1]
  exact SymRegs.eval_of_not_hasReg st.regs c.data i hnot

/-- Canonical register value equation from `symExecStraight`. -/
theorem SymState.reg_eq {is : List (RAMInstr r)} {st : SymState r}
    (hrun : symExecStraight is (SymState.init r) = some st) (i : Fin r) (c : RAMCfg r) :
    (execs is c).data.regs i = (SymRegs.get st.regs i).eval c.data := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound hrun
  rw [(hsem c).1]; rfl

/-- Canonical full-memory preservation when no stores occurred. -/
theorem SymState.mem_preserved {is : List (RAMInstr r)} {st : SymState r}
    (hrun : symExecStraight is (SymState.init r) = some st) (hinit : st.mem.isInit = true)
    (c : RAMCfg r) :
    (execs is c).data.mem = c.data.mem := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound hrun
  rw [(hsem c).2.1, SymMem.eval_eq_of_isInit hinit]

/-- Canonical single-address memory preservation via reflective `addrDisjoint`. -/
theorem SymState.mem_at_preserved_sym {is : List (RAMInstr r)} {st : SymState r}
    (hrun : symExecStraight is (SymState.init r) = some st) (target : SymExpr r)
    (hdisj : (st.mem.writes.all fun p => addrDisjoint target p.1) = true) (c : RAMCfg r) :
    (execs is c).data.mem (target.eval c.data) = c.data.mem (target.eval c.data) := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound hrun
  rw [(hsem c).2.1]
  exact SymMem.eval_at_of_symDisjoint hdisj c.data

/-- Canonical `AgreeOn lo hi` memory-range preservation from symbolic writes. -/
theorem SymState.agreeOn_of_writes_outside {is : List (RAMInstr r)} {st : SymState r}
    (hrun : symExecStraight is (SymState.init r) = some st) {lo hi : Nat} (c : RAMCfg r)
    (hout : WritesOutside lo hi c.data st.mem.writes) :
    AgreeOn lo hi c.data.mem (execs is c).data.mem := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound hrun
  rw [(hsem c).2.1]
  exact SymMem.agreeOn_of_writes_outside c.data ((writesOutside_iff lo hi c.data _).mp hout)

/-- Canonical `Repr` preservation across a straight-line block whose stores lie outside `[hb, hp)`. -/
theorem SymState.repr_preserved {S : Sig} {w hb hp : Nat}
    {enc : (b : S.Base) → S.den b → List Bool}
    {is : List (RAMInstr r)} {st : SymState r}
    (hrun : symExecStraight is (SymState.init r) = some st) (c : RAMCfg r)
    (hout : WritesOutside hb hp c.data st.mem.writes)
    (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr w enc hb hp c.data.mem t val ptr) :
    Repr w enc hb hp (execs is c).data.mem t val ptr :=
  Repr_stable w enc (SymState.agreeOn_of_writes_outside hrun c hout) t val ptr hR

/-- Canonical `BlobAt` preservation across a straight-line block whose stores lie outside `[hb, hp)`. -/
theorem SymState.blobAt_preserved {w hb hp ptr : Nat} {bs : List Bool}
    {is : List (RAMInstr r)} {st : SymState r}
    (hrun : symExecStraight is (SymState.init r) = some st) (c : RAMCfg r)
    (hout : WritesOutside hb hp c.data st.mem.writes)
    (hB : BlobAt w c.data.mem hb hp ptr bs) :
    BlobAt w (execs is c).data.mem hb hp ptr bs :=
  blobAt_stable (SymState.agreeOn_of_writes_outside hrun c hout) hB

/-! ### Standalone Syntactic Frame Checkers (zero `SymState` overhead) -/

/-- Register written by a simple instruction (`none` for `store` and non-simple ones). -/
@[expose] def writesReg : RAMInstr r → Option (Fin r)
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => some d
  | _ => none

/-- `true` iff `i` is a `store`. -/
@[expose] def isStore : RAMInstr r → Bool
  | .store _ _ => true
  | _ => false

/-- `true` iff `is` has no `store` instruction. -/
@[expose] def NoStore : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => !isStore i && NoStore is

/-- `true` iff `is` writes no register in `avoid`. -/
@[expose] def AvoidRegs (avoid : List (Fin r)) : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => (match writesReg i with
      | some d => !avoid.contains d
      | none => true) && AvoidRegs avoid is

/-- `true` iff every register written by `is` belongs to `allowed`. -/
@[expose] def OnlyWrites (allowed : List (Fin r)) : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => (match writesReg i with
      | some d => allowed.contains d
      | none => true) && OnlyWrites allowed is

theorem exec_noStore (i : RAMInstr r) (c : RAMCfg r) (hs : isStore i = false) :
    (exec i c).data.mem = c.data.mem := by
  cases i with
  | store => simp [isStore] at hs
  | _ => rfl

theorem execs_noStore : ∀ (is : List (RAMInstr r)) (c : RAMCfg r),
    NoStore is = true → (execs is c).data.mem = c.data.mem
  | [], _, _ => rfl
  | i :: is, c, h => by
    simp only [NoStore, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (execs_noStore is (exec i c) h.2).trans (exec_noStore i c h.1)

theorem exec_avoidRegs (avoid : List (Fin r)) (i : RAMInstr r) (c : RAMCfg r)
    (hw : (match writesReg i with | some d => !avoid.contains d | none => true) = true) :
    ∀ x ∈ avoid, (exec i c).data.regs x = c.data.regs x := by
  cases i with
  | const d _ | copy d _ | bin _ d _ _ | load d _ =>
    simp only [writesReg, Bool.not_eq_true'] at hw
    intro x hx
    have hne : x ≠ d := fun e => by subst e; simp_all
    simp [exec, RAMData.set, Function.update_of_ne hne]
  | _ => intro _ _; rfl

theorem execs_avoidRegs (avoid : List (Fin r)) :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), AvoidRegs avoid is = true →
      ∀ x ∈ avoid, (execs is c).data.regs x = c.data.regs x
  | [], _, _, _, _ => rfl
  | i :: is, c, h, x, hx => by
    simp only [AvoidRegs, Bool.and_eq_true] at h
    exact (execs_avoidRegs avoid is (exec i c) h.2 x hx).trans (exec_avoidRegs avoid i c h.1 x hx)

theorem execs_avoidReg (x : Fin r) (is : List (RAMInstr r)) (c : RAMCfg r)
    (h : AvoidRegs [x] is = true) :
    (execs is c).data.regs x = c.data.regs x :=
  execs_avoidRegs [x] is c h x (List.mem_singleton_self x)

theorem exec_onlyWrites (allowed : List (Fin r)) (i : RAMInstr r) (c : RAMCfg r)
    (hw : (match writesReg i with | some d => allowed.contains d | none => true) = true) :
    ∀ x, x ∉ allowed → (exec i c).data.regs x = c.data.regs x := by
  cases i with
  | const d _ | copy d _ | bin _ d _ _ | load d _ =>
    simp only [writesReg, List.contains_eq_mem, decide_eq_true_eq] at hw
    intro x hx
    have hne : x ≠ d := fun e => hx (e ▸ hw)
    simp [exec, RAMData.set, Function.update_of_ne hne]
  | _ => intro _ _; rfl

theorem execs_onlyWrites (allowed : List (Fin r)) :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), OnlyWrites allowed is = true →
      ∀ x, x ∉ allowed → (execs is c).data.regs x = c.data.regs x
  | [], _, _, _, _ => rfl
  | i :: is, c, h, x, hx => by
    simp only [OnlyWrites, Bool.and_eq_true] at h
    exact (execs_onlyWrites allowed is (exec i c) h.2 x hx).trans
      (exec_onlyWrites allowed i c h.1 x hx)

end FrameSolver

/-! ## §4. Bounded-Loop & Structured Control Symbolic Evaluators -/

section BoundedLoopAndControl

variable {r : Nat}

/-- Reflective branch-condition evaluator on a symbolic state: resolves equality/inequality for
identical expressions, constant pairs, and same-base affine offsets (`x + k₁` vs `x + k₂`). -/
@[expose] def symEvalCond (cnd : RAMCond r) (st : SymState r) : Option Bool :=
  match cnd with
  | .eq i j =>
    let a := (SymRegs.get st.regs i).simp
    let b := (SymRegs.get st.regs j).simp
    if a.beq b then some true
    else if addrDisjoint a b then some false
    else none
  | .lt i j =>
    let a := (SymRegs.get st.regs i).simp
    let b := (SymRegs.get st.regs j).simp
    match splitOffset a, splitOffset b with
    | (none, k₁), (none, k₂) => some (decide (k₁ < k₂))
    | (some x₁, k₁), (some x₂, k₂) =>
      if x₁.beq x₂ then some (decide (k₁ < k₂)) else none
    | _, _ => none

theorem symEvalCond_sound {cnd : RAMCond r} {st : SymState r} {b : Bool}
    (h : symEvalCond cnd st = some b) {d0 : RAMData r} {c : RAMCfg r}
    (hm : st.MatchesData d0 c.data) :
    condHolds c cnd = b := by
  cases cnd with
  | eq i j =>
    simp only [symEvalCond] at h
    have hi : c.data.regs i = (SymRegs.get st.regs i).simp.eval d0 := by
      rw [hm.1, SymRegs.eval, SymExpr.simp_eval]
    have hj : c.data.regs j = (SymRegs.get st.regs j).simp.eval d0 := by
      rw [hm.1, SymRegs.eval, SymExpr.simp_eval]
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      have he := SymExpr.eq_of_beq heq
      simp [condHolds, hi, hj, he]
    · split at h
      · rename_i _ hdisj
        simp only [Option.some.injEq] at h
        subst h
        have hne := addrDisjoint_sound hdisj d0
        simp [condHolds, hi, hj, hne]
      · simp at h
  | lt i j =>
    simp only [symEvalCond] at h
    have hi : c.data.regs i = (SymRegs.get st.regs i).simp.eval d0 := by
      rw [hm.1, SymRegs.eval, SymExpr.simp_eval]
    have hj : c.data.regs j = (SymRegs.get st.regs j).simp.eval d0 := by
      rw [hm.1, SymRegs.eval, SymExpr.simp_eval]
    have hai := splitOffset_eval d0 (SymRegs.get st.regs i).simp
    have hbj := splitOffset_eval d0 (SymRegs.get st.regs j).simp
    rcases h1 : splitOffset (SymRegs.get st.regs i).simp with ⟨o₁, k₁⟩
    rcases h2 : splitOffset (SymRegs.get st.regs j).simp with ⟨o₂, k₂⟩
    rw [h1] at hai h
    rw [h2] at hbj h
    cases o₁ <;> cases o₂
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Option.map_none, Option.getD_none, Nat.zero_add] at hai hbj
      simp [condHolds, hi, hj, ← hai, ← hbj]
    · simp at h
    · simp at h
    · dsimp only at h
      split at h
      · rename_i heq
        simp only [Option.some.injEq] at h
        subst h
        have hx := SymExpr.eq_of_beq heq
        subst hx
        simp only [Option.map_some, Option.getD_some] at hai hbj
        simp [condHolds, hi, hj, ← hai, ← hbj]
      · simp at h

/-- **Reflective bounded-loop symbolic evaluator**: symbolically unrolls `while ¬ cnd do body` up
to `fuel` iterations whenever `symEvalCond` decides the loop guard at each step, returning
`(iterations, finalSymState)`. -/
@[expose] def symExecBoundedLoop :
    Nat → RAMCond r → List (RAMInstr r) → SymState r → Option (Nat × SymState r)
  | 0, _, _, _ => none
  | fuel + 1, cnd, body, st =>
    match symEvalCond cnd st with
    | some true => some (0, st)
    | some false =>
      match symExecStraight body st with
      | none => none
      | some st' =>
        match symExecBoundedLoop fuel cnd body st' with
        | none => none
        | some (k, stEnd) => some (k + 1, stEnd)
    | none => none

/-- Obligation monotonicity across bounded-loop unrolling. -/
theorem symExecBoundedLoop_obls_sub {cnd : RAMCond r} {body : List (RAMInstr r)} :
    ∀ {fuel K : Nat} {st0 stEnd : SymState r},
      symExecBoundedLoop fuel cnd body st0 = some (K, stEnd) →
      (∀ e ∈ st0.safeObls, e ∈ stEnd.safeObls) ∧
      (∀ e ∈ st0.touchObls, e ∈ stEnd.touchObls)
  | 0, _, _, _, h => by simp [symExecBoundedLoop] at h
  | fuel + 1, K, st0, stEnd, h => by
    simp only [symExecBoundedLoop] at h
    cases hc : symEvalCond cnd st0 with
    | none => simp [hc] at h
    | some b =>
      simp only [hc] at h
      cases b with
      | true =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨fun _ he => he, fun _ he => he⟩
      | false =>
        cases hst : symExecStraight body st0 with
        | none => simp [hst] at h
        | some stMid =>
          simp only [hst] at h
          cases hrec : symExecBoundedLoop fuel cnd body stMid with
          | none => simp [hrec] at h
          | some res =>
            simp only [hrec] at h
            rcases res with ⟨K', stEnd'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have h1 := symExecStraight_sound body st0 stMid hst
            have h2 := symExecBoundedLoop_obls_sub hrec
            exact ⟨fun e he => h2.1 e (h1.2.2.1 e he),
              fun e he => h2.2 e (h1.2.2.2.1 e he)⟩

/-- **Soundness of `symExecBoundedLoop` directly to `DetBT4`**: a bounded loop unrolled to
`(K, stEnd)` satisfies `DetBT4` in `K * (body.length + 2) + 1` steps with exact symbolic exit
data `stEnd`. -/
theorem symExecBoundedLoop_detBT4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (fuel : Nat) (cnd : RAMCond numRegs) (body : List (RAMInstr numRegs))
    {st0 stEnd : SymState numRegs} {K : Nat}
    (hb : BlockAt p o (whileBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hrun : symExecBoundedLoop fuel cnd body st0 = some (K, stEnd))
    (d0 : RAMData numRegs) (B : Nat)
    (hsafe : SafeAllObls w d0 stEnd.safeObls)
    (htch : TouchAllObls B d0 stEnd.touchObls) :
    DetBT4 (spec := spec) w M p o (whileBlk cnd body o) N
      (fun c => st0.MatchesData d0 c.data)
      (loopG o (o + body.length + 2) (execs body) K)
      (fun _ c' => stEnd.MatchesData d0 c'.data)
      (K * (body.length + 2) + 1) (fun _ => B) := by
  induction fuel generalizing st0 K with
  | zero => simp [symExecBoundedLoop] at hrun
  | succ fuel ih =>
    simp only [symExecBoundedLoop] at hrun
    cases hc : symEvalCond cnd st0 with
    | none => simp [hc] at hrun
    | some b =>
      simp only [hc] at hrun
      cases b with
      | true =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        simpa [loopG] using detBT4_loopDone (spec := spec) (w := w) (M := M) (p := p) cnd
          (fun c => st0.MatchesData d0 c.data) (fun _ => B) hb hB_small hB_qfree hoN
          (fun _ _ hm => hm) (fun c _ hm => symEvalCond_sound hc hm)
      | false =>
        cases hst : symExecStraight body st0 with
        | none => simp [hst] at hrun
        | some stMid =>
          simp only [hst] at hrun
          cases hrec : symExecBoundedLoop fuel cnd body stMid with
          | none => simp [hrec] at hrun
          | some res =>
            simp only [hrec] at hrun
            rcases res with ⟨K', stEnd'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            have hRest := ih hrec
            obtain ⟨-, -, -, -, hsemB⟩ := symExecStraight_sound body st0 stMid hst
            have hSub := symExecBoundedLoop_obls_sub hrec
            have hSafeMid : SafeAllObls w d0 stMid.safeObls :=
              (safeAllObls_iff w d0 _).mpr fun e he =>
                (safeAllObls_iff w d0 _).mp hsafe e (hSub.1 e he)
            have hTouchMid : TouchAllObls B d0 stMid.touchObls :=
              (touchAllObls_iff B d0 _).mpr fun e he =>
                (touchAllObls_iff B d0 _).mp htch e (hSub.2 e he)
            obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
            have hBody4 : DetBT4 (spec := spec) w M p (o + 1) body N
                (fun c => st0.MatchesData d0 c.data) (execs body)
                (fun _ c1 => stMid.MatchesData d0 c1.data) body.length (fun _ => B) :=
              (detBT4_straight body (o + 1) N hbBody
                (fun c hm => (hsemB d0 c hm).2.1 w hSafeMid)
                (fun c hm => (hsemB d0 c hm).2.2 B hTouchMid)
                hB_small hB_qfree).mono' (fun _ hm => hm)
                (fun c _ hm _ => (hsemB d0 c hm).1) le_rfl
            have hStep := detBT4_loopStep cnd
              (fun c => st0.MatchesData d0 c.data)
              (fun c => stMid.MatchesData d0 c.data)
              (fun c => stEnd'.MatchesData d0 c.data)
              hb hoN (fun _ _ hm => hm) (fun _ _ hm => hm)
              (fun c _ hm => symEvalCond_sound hc hm)
              hBody4 hRest (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
            refine hStep.mono_t ?_
            rw [Nat.succ_mul]
            omega

/-- Symbolic-execution constructor for a straight-line prologue followed by a bounded loop
(`pre ++ whileBlk cnd body (o + pre.length)`), unrolling the loop symbolically from the
prologue's exit state. -/
theorem symExecPrologueBoundedLoop_detBT4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (fuel : Nat) (pre : List (RAMInstr numRegs)) (cnd : RAMCond numRegs)
    (body : List (RAMInstr numRegs)) {stMid stEnd : SymState numRegs} {K : Nat}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (pre ++ whileBlk cnd body (o + pre.length)))
    (hpreRun : symExecStraight pre (SymState.init numRegs) = some stMid)
    (hloopRun : symExecBoundedLoop fuel cnd body stMid = some (K, stEnd))
    (hmaxPre : maxFields pre ≤ N)
    (hmaxBody : maxFields body ≤ N)
    (hsimBody : isSimpleAll body = true)
    (hoN : o + pre.length + (body.length + 2) ≤ N)
    (hsafe : ∀ c, Pre c → SafeAllObls w c.data stEnd.safeObls)
    (htch : ∀ c, Pre c → TouchAllObls (B c) c.data stEnd.touchObls)
    (hQ : ∀ c c', c.pc = o → Pre c → stEnd.MatchesData c.data c'.data → Q c c') :
    DetBT4 (spec := spec) w M p o (pre ++ whileBlk cnd body (o + pre.length)) N Pre
      (fun c => loopG (o + pre.length) (o + pre.length + body.length + 2)
        (execs body) K (execs pre c))
      Q (pre.length + (K * (body.length + 2) + 1)) B := by
  have hSub := symExecBoundedLoop_obls_sub hloopRun
  obtain ⟨_, hpreQf, -, hpreSem⟩ := symExecStraight_init_sound hpreRun
  have hB_small : SmallP N body := smallP_of_maxFields_le hmaxBody
  have hB_qfree : QFree body := qfree_of_isSimpleAll hsimBody
  have hPreSmall : SmallP N pre := smallP_of_maxFields_le hmaxPre
  refine ⟨hb, ?_, smallP_append.mpr ⟨hPreSmall, smallP_whileBlk cnd hB_small hoN⟩,
    QFree.append hpreQf (qfree_whileBlk cnd _ hB_qfree)⟩
  have hRunFor (c0 : RAMCfg numRegs) (hc0 : Pre c0) :
      DetBT4 (spec := spec) w M p o (pre ++ whileBlk cnd body (o + pre.length)) N
        (fun c => c = c0)
        (fun c => loopG (o + pre.length) (o + pre.length + body.length + 2)
          (execs body) K (execs pre c))
        (fun c c' => stEnd.MatchesData c.data c'.data)
        (pre.length + (K * (body.length + 2) + 1)) (fun _ => B c0) := by
    have hPre4 : DetBT4 (spec := spec) w M p o pre N (fun c => c = c0) (execs pre)
        (fun _ c1 => stMid.MatchesData c0.data c1.data) pre.length (fun _ => B c0) := by
      refine (detBT4_straight pre o N hb.left ?_ ?_ hPreSmall hpreQf).mono' (fun _ h => h) ?_ le_rfl
      · intro c hc
        subst hc
        exact (hpreSem c).2.2.1 w ((safeAllObls_iff w c.data _).mpr fun e he =>
          (safeAllObls_iff w c.data _).mp (hsafe c hc0) e (hSub.1 e he))
      · intro c hc
        subst hc
        exact (hpreSem c).2.2.2 (B c) ((touchAllObls_iff (B c) c.data _).mpr fun e he =>
          (touchAllObls_iff (B c) c.data _).mp (htch c hc0) e (hSub.2 e he))
      · intro c _ hc _
        subst hc
        exact ⟨(hpreSem c).1, (hpreSem c).2.1⟩
    have hLoop4 := symExecBoundedLoop_detBT4 (spec := spec) (w := w) (M := M) (p := p)
      fuel cnd body hb.right hB_small hB_qfree hoN hloopRun c0.data (B c0)
      (hsafe c0 hc0) (htch c0 hc0)
    exact (DetBT4.detBT4_seq hPre4 hLoop4 (fun _ _ _ hm => hm)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).mono'
      (fun _ h => h) (fun c _ hc hq => by subst hc; exact hq.2) le_rfl
  exact
    { run := fun c ⟨hpc, hc⟩ T hT => (hRunFor c hc).det.run c ⟨hpc, rfl⟩ T hT
      post := fun c ⟨hpc, hc⟩ c' hc' => by
        obtain ⟨⟨hpc', rfl, hm, htch'⟩, htime⟩ := (hRunFor c hc).det.post c ⟨hpc, rfl⟩ c' hc'
        exact ⟨⟨hpc', rfl, hQ c _ hpc hc hm, htch'⟩, htime⟩ }

/-- Symbolic-execution constructor for two-arm `iteBlk cnd blkE blkT o`. -/
theorem symExecIte_detBT4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (cnd : RAMCond numRegs) (blkE blkT : List (RAMInstr numRegs))
    {stE stT : SymState numRegs}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o))
    (hrunE : symExecStraight blkE (SymState.init numRegs) = some stE)
    (hrunT : symExecStraight blkT (SymState.init numRegs) = some stT)
    (hmaxE : maxFields blkE ≤ N) (hmaxT : maxFields blkT ≤ N)
    (hoN : o + (blkE.length + 2 + blkT.length) ≤ N)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hsafeE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      SafeAllObls w c.data stE.safeObls)
    (hsafeT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      SafeAllObls w c.data stT.safeObls)
    (htchE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      TouchAllObls (B c) c.data stE.touchObls)
    (htchT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      TouchAllObls (B c) c.data stT.touchObls)
    (hQE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      (execs blkE (goto c (o + 1))).data.regs = SymRegs.eval stE.regs c.data →
      (execs blkE (goto c (o + 1))).data.mem = stE.mem.eval c.data →
      Q c (goto (execs blkE (goto c (o + 1))) (o + (blkE.length + 2 + blkT.length))))
    (hQT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      (execs blkT (goto c (o + blkE.length + 2))).data.regs = SymRegs.eval stT.regs c.data →
      (execs blkT (goto c (o + blkE.length + 2))).data.mem = stT.mem.eval c.data →
      Q c (execs blkT (goto c (o + blkE.length + 2)))) :
    DetBT4 (spec := spec) w M p o (iteBlk cnd blkE blkT o) N Pre
      (iteG o blkE.length blkT.length cnd (execs blkE) (execs blkT))
      Q (1 + max blkT.length (blkE.length + 1)) B := by
  obtain ⟨-, hbE, -, hbT⟩ := DetBT4.blockAt_iteBlk_parts hb
  have hE := symExecStraight_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    blkE hbE hrunE hmaxE le_rfl
    (Pre := fun c => ∃ c0, c0.pc = o ∧ Pre c0 ∧ condHolds c0 cnd = false ∧ c = goto c0 (o + 1))
    (B := B)
    (Q := fun c c' => ∀ c0, c0.pc = o → Pre c0 → condHolds c0 cnd = false →
      c = goto c0 (o + 1) → Q c0 (goto c' (o + (blkE.length + 2 + blkT.length))))
    (fun c ⟨c0, hpc0, hP0, hcnd0, hc⟩ => by subst hc; exact hsafeE c0 hpc0 hP0 hcnd0)
    (fun c ⟨c0, hpc0, hP0, hcnd0, hc⟩ => by subst hc; rw [hBgoto]; exact htchE c0 hpc0 hP0 hcnd0)
    (fun c _ _ hregs hmem c0 hpc0 hP0 hcnd0 hc => by
      subst hc; exact hQE c0 hpc0 hP0 hcnd0 hregs hmem)
  have hT := symExecStraight_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    blkT hbT hrunT hmaxT le_rfl
    (Pre := fun c => ∃ c0, c0.pc = o ∧ Pre c0 ∧ condHolds c0 cnd = true ∧
      c = goto c0 (o + blkE.length + 2))
    (B := B)
    (Q := fun c c' => ∀ c0, c0.pc = o → Pre c0 → condHolds c0 cnd = true →
      c = goto c0 (o + blkE.length + 2) → Q c0 c')
    (fun c ⟨c0, hpc0, hP0, hcnd0, hc⟩ => by subst hc; exact hsafeT c0 hpc0 hP0 hcnd0)
    (fun c ⟨c0, hpc0, hP0, hcnd0, hc⟩ => by subst hc; rw [hBgoto]; exact htchT c0 hpc0 hP0 hcnd0)
    (fun c _ _ hregs hmem c0 hpc0 hP0 hcnd0 hc => by
      subst hc; exact hQT c0 hpc0 hP0 hcnd0 hregs hmem)
  refine (detBT4_ite cnd hb hE hT hoN
    (fun c hpc hc hq => ⟨c, hpc, hc, hq, rfl⟩)
    (fun c hpc hc hq => ⟨c, hpc, hc, hq, rfl⟩)
    (fun c _ _ _ => by rw [hBgoto])
    (fun c _ _ _ => by rw [hBgoto])).mono' (fun _ hc => hc) ?_ le_rfl
  intro c hpc hc hpost
  cases hcond : condHolds c cnd
  · simp only [iteG, hcond, Bool.false_eq_true, ite_false] at hpost ⊢
    exact hpost c hpc hc hcond rfl
  · simp only [iteG, hcond, ite_true] at hpost ⊢
    exact hpost c hpc hc hcond rfl

/-- Symbolic-execution constructor for a counted `for` loop (`forBlk cnd body o`) whose body is
a straight-line block verified via `symExecStraight`. -/
theorem symExecFor_detBT4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (cnd : RAMCond numRegs) (body : List (RAMInstr numRegs)) {stB : SymState numRegs}
    (Inv : Nat → RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o))
    (hrunB : symExecStraight body (SymState.init numRegs) = some stB)
    (hmaxB : maxFields body ≤ N)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hsafeB : ∀ k c, Inv (k + 1) c → SafeAllObls w c.data stB.safeObls)
    (htchB : ∀ k c, Inv (k + 1) c → TouchAllObls (B c) c.data stB.touchObls)
    (hStep : ∀ k c, Inv (k + 1) c →
      (execs body c).data.regs = SymRegs.eval stB.regs c.data →
      (execs body c).data.mem = stB.mem.eval c.data →
      Inv k (execs body c) ∧ B (execs body c) ≤ B c)
    (K : Nat) :
    DetBT4 (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (loopG o (o + body.length + 2) (execs body) K) (fun _ c' => Inv 0 c')
      (K * (body.length + 2) + 1) B := by
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  obtain ⟨-, hqfB, -, hsemB⟩ := symExecStraight_init_sound hrunB
  refine detBT4_for cnd Inv B hb (smallP_of_maxFields_le hmaxB) hqfB hoN hInv hBgoto hcnd0 hcndS
    (fun k => symExecStraight_detBT4 body hbBody hrunB hmaxB le_rfl (hsafeB k) (htchB k)
      (fun c _ hc hregs hmem => (hStep k c hc hregs hmem).1))
    (fun k c hc => by
      have hInv1 := hInv (k + 1) c (o + 1) hc
      have hle := (hStep k (goto c (o + 1)) hInv1 (hsemB _).1 (hsemB _).2.1).2
      rwa [hBgoto] at hle) K

/-- Symbolic-execution constructor for a measure-decreasing `while` loop (`whileBlk cnd body o`)
whose body is a straight-line block verified via `symExecStraight`. -/
theorem symExecWhile_detBT4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {α : Type} {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (cnd : RAMCond numRegs) (body : List (RAMInstr numRegs)) {stB : SymState numRegs}
    (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat) (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (whileBlk cnd body o))
    (hrunB : symExecStraight body (SymState.init numRegs) = some stB)
    (hmaxB : maxFields body ≤ N)
    (hoN : o + (body.length + 2) ≤ N)
    (hgoto : ∀ a c pc', St a c → St a (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hdone : ∀ a, meas a = 0 →
      1 ≤ cost a ∧ ∀ c, c.pc = o → St a c → condHolds c cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c, c.pc = o → St a c → condHolds c cnd = false) ∧
      ∃ a', meas a' < meas a ∧ body.length + 2 + cost a' ≤ cost a ∧
        (∀ c, St a c → SafeAllObls w c.data stB.safeObls) ∧
        (∀ c, St a c → TouchAllObls (B c) c.data stB.touchObls) ∧
        (∀ c, St a c →
          (execs body c).data.regs = SymRegs.eval stB.regs c.data →
          (execs body c).data.mem = stB.mem.eval c.data →
          St a' (execs body c) ∧ B (execs body c) ≤ B c))
    (a0 : α) :
    ∃ a_end, meas a_end = 0 ∧
      DetBT4Ex (spec := spec) w M p o (whileBlk cnd body o) N
        (St a0) (fun _ c' => St a_end c') (cost a0) B := by
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  obtain ⟨-, hqfB, -, hsemB⟩ := symExecStraight_init_sound hrunB
  refine detBT4_while_constB cnd St meas cost B hb (smallP_of_maxFields_le hmaxB) hqfB hoN
    hgoto hBgoto hdone (fun a hpos => ?_) a0
  obtain ⟨hcndF, a', hlt, hcost, hsafeB, htchB, hStepB⟩ := hstep a hpos
  refine ⟨hcndF, a', body.length, execs body, hlt, hcost,
    symExecStraight_detBT4 body hbBody hrunB hmaxB le_rfl hsafeB htchB
      (fun c _ hc hregs hmem => (hStepB c hc hregs hmem).1),
    fun c _ hc => ?_⟩
  have h1 := hgoto a c (o + 1) hc
  have hle := (hStepB (goto c (o + 1)) h1 (hsemB _).1 (hsemB _).2.1).2
  rwa [hBgoto] at hle

end BoundedLoopAndControl

/-- Non-deprecated positive `ite` reduction used by `ram_symexec` dischargers. -/
theorem sym_ite_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  by_cases hp : p
  · simp [hp]
  · exact absurd h hp

/-- Non-deprecated negative `ite` reduction used by `ram_symexec` dischargers. -/
theorem sym_ite_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  by_cases hp : p
  · exact absurd hp h
  · simp [hp]

/-! ## §5. Proof-Producing Tactic Wrapper Suite (`ram_fits`, `ram_smallp`, `ram_qfree`, `ram_frame`, `ram_symexec`) -/

section Tactics

open Lean Elab Tactic Meta

/-- Helper: run `tac` on `g`; returns `true` iff `g` is closed cleanly with no errors or `sorry`. -/
meta def tryClose (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  let nErr := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  try
    let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g (evalTactic tac)
    let pf ← instantiateMVars (mkMVar g)
    let nErr' := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
    if gs.isEmpty && !pf.hasSorry && nErr' == nErr then return true
    s.restore; return false
  catch _ => s.restore; return false

/-- Split every hypothesis that is reducibly a conjunction. -/
meta partial def splitHypAnds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``And 2 then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return ← splitHypAnds gs[0].mvarId
      else return g
  return g

/-- Split a reducibly conjunctive goal into its conjuncts left to right (`True` yields `[]`). -/
meta partial def splitGoalAnds (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``And 2 then
    let a := t.getArg! 0
    let b := t.getArg! 1
    let ga ← mkFreshExprSyntheticOpaqueMVar a
    let gb ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    return (← splitGoalAnds ga.mvarId!) ++ (← splitGoalAnds gb.mvarId!)
  else if t.isConstOf ``True then
    g.assign (mkConst ``True.intro); return []
  else return [g]

/-- `ram_fits`: shape-dispatched `std3` closer for `Fits w e` obligations. -/
syntax (name := ramFits) "ram_fits" : tactic

@[tactic ramFits] meta def evalRamFits : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    if ← tryClose g (← `(tactic| assumption)) then replaceMainGoal []; return
    let baseTacs : List (TSyntax `tactic) := [
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_zero),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_one (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_two_pow_sub_one),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits64
            (by assumption) (by decide)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits64
            (by omega) (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_pow
            (by assumption) (by decide)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_pow
            (by assumption) (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_mono
            Nat.lt_two_pow_self (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_mono
            (Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_two_pow_sub_one) (by omega)),
      ← `(tactic| (unfold MainSecurity.Fits; omega))]
    for t in baseTacs do
      if ← tryClose g t then replaceMainGoal []; return
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if ty.isAppOfArity ``MainSecurity.Fits 2 then
        let h ← Term.exprToSyntax d.toExpr
        let hTacs : List (TSyntax `tactic) := [
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_mono $h (by omega)),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_sub $h),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_div $h),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_mod $h),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_shiftRight $h),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_and_left $h),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.fits_and_right $h)]
        for t in hTacs do
          if ← tryClose g t then replaceMainGoal []; return
    throwError "ram_fits: could not close{indentExpr (← g.getType)}"

/-- A `simp` argument syntax node (`simpStar`, `simpErase`, or `simpLemma`) for `[$xs,*]` splices. -/
abbrev SimpArgStx :=
  TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma]

/-- Build a clean `Array SimpArgStx` from user terms plus constant names (avoiding mixed
`[$arr,*, lit]` antiquotations). -/
meta def mkSimpArgs (terms : Array Term) (names : Array Name) : MacroM (Array SimpArgStx) := do
  let mut out : Array SimpArgStx := #[]
  for t in terms do
    let l ← `(Lean.Parser.Tactic.simpLemma| $t:term)
    out := out.push ⟨l.raw⟩
  for nm in names do
    let id := mkIdent nm
    let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
    out := out.push ⟨l.raw⟩
  return out

/-- `ram_smallp`: closes `SmallP N blk` or `maxFields blk ≤ N` using reflective `maxFields` + `omega`. -/
syntax (name := ramSmallP) "ram_smallp" (" [" term,* "]")? : tactic

@[tactic ramSmallP] meta def evalRamSmallP : Tactic := fun stx =>
  Lean.Elab.Tactic.focus do
    let extraTerms : Array Term :=
      if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
    let allArgs ← liftMacroM <| mkSimpArgs extraTerms #[
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.iteBlk,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.whileBlk,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.forBlk,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.maxFields,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.maxFields_append,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.maxField,
      ``List.cons_append, ``List.nil_append, ``List.append_assoc,
      ``List.length_append, ``List.length_cons, ``List.length_nil,
      ``Nat.max_le, ``Nat.zero_le, ``true_and, ``and_true]
    let g ← getMainGoal
    let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    if ty.isAppOfArity ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP 2 then
      evalTactic (← `(tactic|
        refine Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.smallP_of_maxFields_le ?_))
    evalTactic (← `(tactic| (try simp only [$allArgs,*]; try omega)))

/-- `ram_qfree`: closes `QFree blk` using reflective `qfreeCheck`. -/
syntax (name := ramQFree) "ram_qfree" (" [" term,* "]")? : tactic

@[tactic ramQFree] meta def evalRamQFree : Tactic := fun stx =>
  Lean.Elab.Tactic.focus do
    let extraTerms : Array Term :=
      if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
    let allArgs ← liftMacroM <| mkSimpArgs extraTerms #[
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.iteBlk,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.whileBlk,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.forBlk,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.qfreeCheck,
      ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.qfreeCheck_append,
      ``Computational.Proofs.WordRAM.Compile.MacroExtDet.isQuery,
      ``List.cons_append, ``List.nil_append, ``List.append_assoc,
      ``Bool.not_false, ``Bool.true_and, ``Bool.and_true]
    evalTactic (← `(tactic|
      (refine Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.qfree_of_check ?_;
       try simp only [$allArgs,*];
       first | done | rfl | decide)))

/-- `ram_frame`: canonical register/memory/`AgreeOn` frame closer for straight-line `execs`. -/
syntax (name := ramFrame) "ram_frame" : tactic

@[tactic ramFrame] meta def evalRamFrame : Tactic := fun _ => do
  let g ← getMainGoal
  let closed ← g.withContext do
    if ← tryClose g (← `(tactic| first | rfl | assumption | omega)) then return true
    if ← tryClose g (← `(tactic|
      exact Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec.execs_noStore _ _
        (by first | rfl | decide))) then return true
    if ← tryClose g (← `(tactic|
      exact Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec.execs_avoidReg _ _ _
        (by first | rfl | decide))) then return true
    if ← tryClose g (← `(tactic|
      (simp only [Function.update_self]; first | rfl | assumption | omega))) then return true
    if ← tryClose g (← `(tactic|
      (simp (discharger := first | assumption | omega) only [Function.update_of_ne];
       first | rfl | assumption | omega))) then return true
    return false
  if closed then replaceMainGoal []
  else throwError "ram_frame: could not close{indentExpr (← g.getType)}"

/-- `ram_symexec` tactic syntax:
* `ram_symexec`: symbolically executes a straight-line `DetBT4` / `DetBT4Ex` goal using
  `symExecStraight_detBT4`, automatically discharging `SmallP`, `QFree`, `SafeAll`,
  `InstrsTouchedBelow`, timing, and register/memory frame conjuncts.
* `ram_symexec using hb`: supplies `BlockAt p o blk` explicitly.
* `ram_symexec [d₁, ...]`: unfolds block definitions `d₁, ...` before symbolic execution.
* `ram_symexec unfolding [I₁, ...]`: unfolds predicate definitions `I₁, ...` in pre/postconditions. -/
syntax (name := ramSymExec)
  "ram_symexec" (" using " term:max)? (" [" term,* "]")? (" unfolding" " [" ident,* "]")? : tactic

/-- `ram_symexec_simp`: like `ram_symexec`, but applies `SymState.simp` (reflective store-load
forwarding and `addrDisjoint` store bypass) before discharging obligations and postconditions. -/
syntax (name := ramSymExecSimp)
  "ram_symexec_simp" (" using " term:max)? (" [" term,* "]")? (" unfolding" " [" ident,* "]")? : tactic

/-- Shared constant names for evaluating `SymExpr`, `SymRegs`, `SymMem`, `SafeAllObls`, and
`TouchAllObls`. -/
meta def symEvalNames : Array Name := #[
  ``SafeAllObls, ``TouchAllObls, ``WritesOutside,
  ``SymState.simp, ``SymRegs.eval, ``SymRegs.get, ``SymRegs.set, ``SymRegs.simp,
  ``SymMem.eval, ``SymMem.read, ``SymMem.write, ``SymMem.simp, ``SymMem.writes,
  ``SymExpr.eval, ``SymExpr.simp,
  ``mkBin, ``simpBin, ``simpAdd, ``simpSub, ``simpMul, ``simpDiv, ``simpMod,
  ``simpAnd, ``simpOr, ``simpXor, ``simpShiftL, ``simpShiftR,
  ``MainSecurity.RAMBinOp.eval,
  ``Computational.Proofs.WordRAM.Compile.Prims.execs_pc,
  ``Computational.Proofs.WordRAM.Compile.Prims.execs_time,
  ``Computational.Proofs.WordRAM.Compile.Prims.execs_queries,
  ``Computational.Proofs.WordRAM.Compile.Prims.exec_queries,
  ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.ramData_mk_regs,
  ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.ramData_mk_mem,
  ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.set_regs,
  ``Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.set_mem,
  ``Function.update_self, ``Function.update_apply,
  ``ite_true, ``ite_false, ``true_and, ``and_true]

/-- Find a `BlockAt` hypothesis in the local context when `using hb` is omitted. -/
meta def findBlockAtHyp (g : MVarId) : MetaM (Option Expr) := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOf ``Computational.Proofs.WordRAM.RamLib.Spec.BlockAt then
      return some d.toExpr
  return none

/-- Core implementation shared by `ram_symexec` and `ram_symexec_simp`. -/
meta def runRamSymExec (useSimp : Bool) (hbOpt : Option Term)
    (blkTerms : Array Term) (unfIdents : Array Ident) : TacticM Unit :=
  Lean.Elab.Tactic.focus do
    -- Handle `DetBT4Ex` (`∃ g, DetBT4 ...`) transparently.
    let g0 ← getMainGoal
    let t0 ← g0.withContext do whnfR (← instantiateMVars (← g0.getType))
    if t0.isAppOfArity ``Exists 2 then
      evalTactic (← `(tactic| refine ⟨_, ?_⟩))
    -- Resolve `BlockAt` term.
    let g1 ← getMainGoal
    let hbTerm : Term ← match hbOpt with
      | some t => pure t
      | none =>
        match ← findBlockAtHyp g1 with
        | some e => g1.withContext do Term.exprToSyntax e
        | none => throwError "ram_symexec: no `BlockAt` hypothesis found (pass `using hb`)"
    -- Build clean `Array SimpArgStx` lists (never mixing `$arr,*` with trailing literals).
    let runNames : Array Name :=
      if useSimp then
        #[``List.cons_append, ``List.nil_append, ``List.append_assoc,
          ``symExecStraight, ``symExecInstr, ``SymState.init, ``SymState.simp,
          ``SymRegs.set, ``SymRegs.get, ``SymRegs.simp,
          ``SymMem.simp, ``SymMem.write, ``SymMem.read,
          ``SymExpr.simp, ``SymExpr.beq, ``SymMem.beq,
          ``mkBin, ``simpBin, ``simpAdd, ``simpSub, ``simpMul, ``simpDiv, ``simpMod,
          ``simpAnd, ``simpOr, ``simpXor, ``simpShiftL, ``simpShiftR,
          ``splitOffset, ``addrDisjoint,
          ``MainSecurity.RAMBinOp.eval, ``Option.map_some, ``List.map_cons, ``List.map_nil,
          ``ite_true, ``ite_false, ``sym_ite_neg, ``sym_ite_pos,
          ``Bool.false_eq_true, ``Bool.true_eq_false,
          ``Bool.and_true, ``Bool.true_and, ``Bool.and_false, ``Bool.false_and,
          ``Bool.or_true, ``Bool.true_or, ``Bool.or_false, ``Bool.false_or,
          ``beq_self_eq_true, ``bne_iff_ne]
      else
        #[``List.cons_append, ``List.nil_append, ``List.append_assoc,
          ``symExecStraight, ``symExecInstr, ``SymState.init,
          ``SymRegs.set, ``SymRegs.get, ``mkBin, ``MainSecurity.RAMBinOp.eval,
          ``ite_true, ``ite_false, ``sym_ite_neg, ``sym_ite_pos,
          ``Bool.false_eq_true, ``Bool.true_eq_false,
          ``beq_self_eq_true]
    let runSimpArgs ← liftMacroM <| mkSimpArgs blkTerms runNames
    let timeSimpArgs ← liftMacroM <| mkSimpArgs blkTerms
      #[``List.length_append, ``List.length_cons, ``List.length_nil]
    let evalArgs ← liftMacroM <| mkSimpArgs #[] symEvalNames
    let condArgs ← liftMacroM <| mkSimpArgs #[]
      #[``sym_ite_neg, ``sym_ite_pos, ``Function.update_of_ne]
    let mut unfArgs : Array SimpArgStx := #[]
    for id in unfIdents do
      let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
      unfArgs := unfArgs.push ⟨l.raw⟩
    -- Unhygienic binder names so residual subgoals can cleanly reference `c`, `hpc`, `hregs`, `hmem`.
    let cId := mkIdent `c
    let hcId := mkIdent `hc
    let hpcId := mkIdent `hpc
    let hregsId := mkIdent `hregs
    let hmemId := mkIdent `hmem
    -- Apply `symExecStraight_detBT4` or `symExecStraight_detBT4_simp`.
    let runTac ← if useSimp then
      `(tactic|
        refine Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec.symExecStraight_detBT4_simp
          _ $hbTerm
          (by
            (try simp +decide
              (discharger := first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption))
              only [$runSimpArgs,*])
            rfl)
          ?_ ?_
          (fun $cId $hcId => ?_) (fun $cId $hcId => ?_)
          (fun $cId $hpcId $hcId $hregsId $hmemId => ?_))
    else
      `(tactic|
        refine Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec.symExecStraight_detBT4
          _ $hbTerm
          (by
            (try simp +decide
              (discharger := first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption))
              only [$runSimpArgs,*])
            rfl)
          ?_ ?_
          (fun $cId $hcId => ?_) (fun $cId $hcId => ?_)
          (fun $cId $hpcId $hcId $hregsId $hmemId => ?_))
    evalTactic runTac
    let [gMax, gTime, gSafe, gTouch, gPost] ← getGoals
      | throwError "ram_symexec: unexpected subgoal count after applying symbolic soundness"
    let mut remaining : List MVarId := []
    -- 1. Discharge `maxFields is ≤ N`.
    let maxTac ← `(tactic| ram_smallp [$blkTerms,*])
    if !(← tryClose gMax maxTac) then
      remaining := remaining ++ [gMax]
    -- 2. Discharge `is.length ≤ t`.
    let timeTac ← `(tactic|
      ((try simp only [$timeSimpArgs,*]); first | exact Nat.le_refl _ | omega))
    if !(← tryClose gTime timeTac) then
      remaining := remaining ++ [gTime]
    -- Helper: unfold user invariants and split conjunctive hypotheses.
    let prepGoal (g : MVarId) : TacticM MVarId := do
      let mut cur := g
      if !unfArgs.isEmpty then
        let s ← saveState
        try
          match ← withoutRecover <| Term.withoutErrToSorry <|
              Tactic.run cur (evalTactic (← `(tactic| simp only [$unfArgs,*] at *))) with
          | [g'] => cur := g'
          | _ => s.restore
        catch _ => s.restore
      splitHypAnds cur
    let normTac ← `(tactic|
      ((try dsimp only);
       (try simp +decide only [$evalArgs,*]);
       (try simp
         (discharger := first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption) | omega)
         only [$condArgs,*]);
       (try simp +decide only [$evalArgs,*]);
       (try simp only [Function.update_self])))
    -- 3. Discharge `SafeAllObls`.
    let gSafe ← prepGoal gSafe
    let safeGs ← match ← withoutRecover <| Term.withoutErrToSorry <|
        Tactic.run gSafe (evalTactic normTac) with
      | [] => pure []
      | gs => gs.flatMapM fun gi => splitGoalAnds gi
    let fitsC ← `(tactic| first | ram_fits | assumption | omega)
    for gi in safeGs do
      if !(← tryClose gi fitsC) then
        remaining := remaining ++ [gi]
    -- 4. Discharge `TouchAllObls`.
    let gTouch ← prepGoal gTouch
    let touchGs ← match ← withoutRecover <| Term.withoutErrToSorry <|
        Tactic.run gTouch (evalTactic normTac) with
      | [] => pure []
      | gs => gs.flatMapM fun gi => splitGoalAnds gi
    let touchC ← `(tactic| first | assumption | omega)
    for gi in touchGs do
      if !(← tryClose gi touchC) then
        remaining := remaining ++ [gi]
    -- 5. Normalize and discharge `Q` postcondition conjuncts.
    let gPost ← prepGoal gPost
    let postPrepTac ← `(tactic|
      ((try dsimp only);
       (try simp only [$hregsId:term, $hmemId:term]);
       (try simp +decide only [$evalArgs,*]);
       (try simp
         (discharger := first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption) | omega)
         only [$condArgs,*]);
       (try simp +decide only [$evalArgs,*]);
       (try simp only [Function.update_self])))
    let initPostGs ← splitGoalAnds gPost
    let mut postGs : List MVarId := []
    for gi in initPostGs do
      let gs ← match ← withoutRecover <| Term.withoutErrToSorry <|
          Tactic.run gi (evalTactic postPrepTac) with
        | [] => pure []
        | gs => gs.flatMapM fun gj => splitGoalAnds gj
      postGs := postGs ++ gs
    let postCloseTac ← `(tactic|
      first
        | done
        | rfl
        | assumption
        | omega
        | ram_fits
        | ram_frame
        | ((try unfold Computational.Proofs.WordRAM.Compile.Prims.AgreeOn);
           intros;
           (try simp
             (discharger := first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption) | omega)
             only [$condArgs,*]);
           (try simp +decide only [$evalArgs,*]);
           (try simp
             (discharger := first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption) | omega)
             only [$condArgs,*]);
           (try simp only [Function.update_self]);
           first | done | rfl | assumption | omega))
    for gi in postGs do
      if !(← tryClose gi postCloseTac) then
        remaining := remaining ++ [gi]
    setGoals remaining

/-- Parse optional `using hb`, `[d₁, ...]`, and `unfolding [I₁, ...]` clauses. -/
meta def parseSymExecArgs (stx : Syntax) : Option Term × Array Term × Array Ident :=
  let hbOpt : Option Term := if stx[1].isNone then none else some ⟨stx[1][1]⟩
  let blkTerms : Array Term :=
    if stx[2].isNone then #[] else stx[2][1].getSepArgs.map (⟨·⟩)
  let unfIdents : Array Ident :=
    if stx[3].isNone then #[] else stx[3][2].getSepArgs.map (⟨·⟩)
  (hbOpt, blkTerms, unfIdents)

@[tactic ramSymExec] meta def evalRamSymExec : Tactic := fun stx => do
  let (hbOpt, blkTerms, unfIdents) := parseSymExecArgs stx
  runRamSymExec false hbOpt blkTerms unfIdents

@[tactic ramSymExecSimp] meta def evalRamSymExecSimp : Tactic := fun stx => do
  let (hbOpt, blkTerms, unfIdents) := parseSymExecArgs stx
  runRamSymExec true hbOpt blkTerms unfIdents

end Tactics

end Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

