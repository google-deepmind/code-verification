/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: foundational predicate, block combinators, and DSL contracts

Untrusted, strictly additive sidecar (`Compile/Touched/*`). Proves that compiled DSL word-RAM
blocks only touch memory addresses strictly below a ceiling (`c.data.regs regHp + time ρ` inside a
phase), discharging the linker hypothesis `∀ a ∈ c.touched, a < bankSize` without modifying any
specification, linker, or existing compiler file.

## Architecture

* `TouchedBelow B c c'`: exit-only preorder `∀ a ∈ c'.touched \ c.touched, a < B`.
* `InstrTouchedBelow` / `InstrsTouchedBelow`: straight-line counterpart of `Prims.Safe` /
  `Prims.SafeAll`, with closed-form lemmas for `constR`, `alloc`, `loadSlot`, `storeSlot`,
  `loadOff`, `storeOff`, and `runIn_simple_tail` (which extracts `c' = execs fin c` from any
  non-faulting `runIn` of simple instructions without re-proving `SafeAll`).
* `RunTouched` / `BlockTouched` / `BlockExitsTouched`: model-free region/block contracts directly on
  `RamLib.Run.runIn`, independent of existential step-function or joint-computation witnesses.
  Monotonicity of `runIn` exits in the deadline `T` (`runIn_some_mono_T`) bridges `BlockTouched`
  back and forth with any existing `CodeSpec`, `BlockSpec`, `DetB`, or `JSpec` as a black box.
* `ExprTouched` / `ExprOKT` / `GenOKT`, `InlineOp.OKT` / `InlineTbl.OKT`, `ExtOKT` / `ExtOKOnT`,
  and `CompTouched` / `CompOKGT` / `GenOKCT` / `GenOKCFT` / `ExtOKCT`: `Sig`/`Ops`-parametric DSL
  contracts. Because both `ExprOK`/`ExprTouched` and `CompOKG`/`CompTouched` are monotone in
  `time`, any existing `GenOK` / `GenOKC` theorem combines black-box with a touched-only proof via
  `max time₁ time₂` (`GenOKT.of_genOK`, `GenOKCT.of_genOKC`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Basic

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMInstr RAMCond
  Fits wordsFor packBits ramStep ramInstrPreCost ramStepWithin)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Run (obind mem_support_obind runIn runInK InR
  runIn_out runIn_step runIn_eq_ite runIn_sub runIn_some runIn_congr_prog)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.RamLib.Instr (adv goto condHolds queryCfg macroCfg)
open Computational.Proofs.WordRAM.RamLib.Control (loopModel loopModel_zero loopModel_succ
  loopExitModel loopExitModel_zero loopExitModel_succ)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr cellPtr
  triePathBelow exprFitsW wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll ramStep_simple straight_spec
  constR alloc loadSlot storeSlot loadOff storeOff)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (loopG)
open Computational.Proofs.WordRAM.Compile.Compose (Mid pre_of_mid repr_keep disc_repr
  FramePre.mono_head ExprOK.mono_time)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (atPc JSpec CompOKG CompOKG.mono_time CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode loopX foldrX codeUn
  codeBin codeTern blockAt_cast)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtCodeC)

/-! ## 1. `TouchedBelow`: exit-only touched-address preorder -/

section Preorder

variable {r : Nat}

/-- Every newly touched address between `c` and `c'` lies strictly below `B`. -/
@[expose] def TouchedBelow (B : Nat) (c c' : RAMCfg r) : Prop :=
  ∀ a ∈ c'.touched \ c.touched, a < B

theorem touchedBelow_iff {B : Nat} {c c' : RAMCfg r} :
    TouchedBelow B c c' ↔ ∀ a ∈ c'.touched, a ∉ c.touched → a < B := by
  simp only [TouchedBelow, Finset.mem_sdiff, and_imp]

@[simp] theorem TouchedBelow.refl (B : Nat) (c : RAMCfg r) : TouchedBelow B c c := by
  intro a ha; simp at ha

theorem TouchedBelow.of_subset {B : Nat} {c c' : RAMCfg r} (h : c'.touched ⊆ c.touched) :
    TouchedBelow B c c' := by
  intro a ha
  rw [Finset.mem_sdiff] at ha
  exact absurd (h ha.1) ha.2

theorem TouchedBelow.of_eq {B : Nat} {c c' : RAMCfg r} (h : c'.touched = c.touched) :
    TouchedBelow B c c' :=
  TouchedBelow.of_subset (by rw [h])

theorem TouchedBelow.trans {B : Nat} {c c₁ c₂ : RAMCfg r}
    (h1 : TouchedBelow B c c₁) (h2 : TouchedBelow B c₁ c₂) : TouchedBelow B c c₂ := by
  rw [touchedBelow_iff] at h1 h2 ⊢
  intro a ha2 ha0
  by_cases ha1 : a ∈ c₁.touched
  · exact h1 a ha1 ha0
  · exact h2 a ha2 ha1

theorem TouchedBelow.mono {B B' : Nat} {c c' : RAMCfg r}
    (h : TouchedBelow B c c') (hB : B ≤ B') : TouchedBelow B' c c' :=
  fun a ha => Nat.lt_of_lt_of_le (h a ha) hB

theorem TouchedBelow.mem_lt {B : Nat} {c c' : RAMCfg r}
    (h : TouchedBelow B c c') (hc : ∀ a ∈ c.touched, a < B) :
    ∀ a ∈ c'.touched, a < B := by
  intro a ha
  by_cases h0 : a ∈ c.touched
  · exact hc a h0
  · exact h a (Finset.mem_sdiff.2 ⟨ha, h0⟩)

theorem TouchedBelow.sdiff_lt {B : Nat} {s : Finset Nat} {c c' : RAMCfg r}
    (hc : ∀ a ∈ c.touched \ s, a < B) (h : TouchedBelow B c c') :
    ∀ a ∈ c'.touched \ s, a < B := by
  intro a ha
  rw [Finset.mem_sdiff] at ha
  by_cases h0 : a ∈ c.touched
  · exact hc a (Finset.mem_sdiff.2 ⟨h0, ha.2⟩)
  · exact h a (Finset.mem_sdiff.2 ⟨ha.1, h0⟩)

@[simp] theorem TouchedBelow.goto_self (B : Nat) (c : RAMCfg r) (pc' : Nat) :
    TouchedBelow B c (goto c pc') :=
  TouchedBelow.of_eq rfl

@[simp] theorem TouchedBelow.goto_left {B : Nat} {c c' : RAMCfg r} {pc' : Nat} :
    TouchedBelow B (goto c pc') c' ↔ TouchedBelow B c c' := Iff.rfl

@[simp] theorem TouchedBelow.goto_right {B : Nat} {c c' : RAMCfg r} {pc' : Nat} :
    TouchedBelow B c (goto c' pc') ↔ TouchedBelow B c c' := Iff.rfl

@[simp] theorem TouchedBelow.atPc_left {B : Nat} {c c' : RAMCfg r} {o : Nat} :
    TouchedBelow B (atPc c o) c' ↔ TouchedBelow B c c' := Iff.rfl

@[simp] theorem TouchedBelow.atPc_right {B : Nat} {c c' : RAMCfg r} {o : Nat} :
    TouchedBelow B c (atPc c' o) ↔ TouchedBelow B c c' := Iff.rfl

@[simp] theorem TouchedBelow.adv_same (B : Nat) (c : RAMCfg r) (x : RAMData r) :
    TouchedBelow B c (adv c x c.touched) :=
  TouchedBelow.of_eq rfl

theorem TouchedBelow.of_insert {B : Nat} {c c' : RAMCfg r} {a : Nat}
    (hc' : c'.touched = insert a c.touched) (ha : a < B) : TouchedBelow B c c' := by
  rw [touchedBelow_iff, hc']
  intro x hx hnx
  rcases Finset.mem_insert.1 hx with rfl | hx'
  · exact ha
  · exact absurd hx' hnx

theorem TouchedBelow.adv_insert {B : Nat} {c : RAMCfg r} {x : RAMData r} {a : Nat} (ha : a < B) :
    TouchedBelow B c (adv c x (insert a c.touched)) :=
  TouchedBelow.of_insert rfl ha

theorem TouchedBelow.of_ico {B : Nat} {c c' : RAMCfg r} {a n : Nat}
    (hc' : c'.touched = c.touched ∪ Finset.Ico a (a + n)) (ha : n = 0 ∨ a + n ≤ B) :
    TouchedBelow B c c' := by
  rw [touchedBelow_iff, hc']
  intro x hx hnx
  rcases Finset.mem_union.1 hx with hx0 | hico
  · exact absurd hx0 hnx
  · rw [Finset.mem_Ico] at hico
    rcases ha with rfl | hle <;> omega

theorem TouchedBelow.of_ico_le {B : Nat} {c c' : RAMCfg r} {a n : Nat}
    (hc' : c'.touched = c.touched ∪ Finset.Ico a (a + n)) (ha : a + n ≤ B) :
    TouchedBelow B c c' :=
  TouchedBelow.of_ico hc' (Or.inr ha)

theorem TouchedBelow.of_ico2 {B : Nat} {c c' : RAMCfg r} {a nw o ow : Nat}
    (hc' : c'.touched = c.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ow))
    (ha : nw = 0 ∨ a + nw ≤ B) (ho : ow = 0 ∨ o + ow ≤ B) :
    TouchedBelow B c c' := by
  rw [touchedBelow_iff, hc']
  intro x hx hnx
  rcases Finset.mem_union.1 hx with hx1 | hico2
  · rcases Finset.mem_union.1 hx1 with hx0 | hico1
    · exact absurd hx0 hnx
    · rw [Finset.mem_Ico] at hico1
      rcases ha with rfl | hle <;> omega
  · rw [Finset.mem_Ico] at hico2
    rcases ho with rfl | hle <;> omega

theorem TouchedBelow.of_ico2_le {B : Nat} {c c' : RAMCfg r} {a nw o ow : Nat}
    (hc' : c'.touched = c.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ow))
    (ha : a + nw ≤ B) (ho : o + ow ≤ B) :
    TouchedBelow B c c' :=
  TouchedBelow.of_ico2 hc' (Or.inr ha) (Or.inr ho)

theorem queryCfg_touchedBelow {ι : Type} {spec : OracleSpec ι}
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w B : Nat} {c : RAMCfg r} {ptr len out outLen : Fin r}
    {q : spec.Domain} {ans : spec.Range q}
    (hptr : wordsFor w (c.data.regs len) = 0 ∨
      c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B)
    (hout : (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length = 0 ∨
      c.data.regs out +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤ B) :
    TouchedBelow B c (queryCfg w c ptr len out outLen q ans) :=
  TouchedBelow.of_ico2 rfl hptr hout

theorem macroCfg_touchedBelow {w B : Nat} {M : RAMMacros} {c : RAMCfg r}
    {ptr len out outLen : Fin r} {id : Nat} {bits : List Bool}
    (hptr : wordsFor w (c.data.regs len) = 0 ∨
      c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B)
    (hout : (packBits w bits).length = 0 ∨ c.data.regs out + (packBits w bits).length ≤ B) :
    TouchedBelow B c (macroCfg w M c ptr len out outLen id bits) :=
  TouchedBelow.of_ico2 rfl hptr hout

end Preorder

/-! ## 2. Simple instructions and `Prims` code generators -/

section PrimsTouched

variable {r : Nat}

/-- Boolean recognizer for simple instructions (`const`, `copy`, `bin`, `load`, `store`). -/
@[expose] def isSimple : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ => true
  | _ => false

/-- All instructions in `is` are simple (decidable by `rfl` on concrete straight-line code). -/
@[expose] def isSimpleAll : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => isSimple i && isSimpleAll is

@[simp] theorem isSimpleAll_nil : isSimpleAll ([] : List (RAMInstr r)) = true := rfl

@[simp] theorem isSimpleAll_cons (i : RAMInstr r) (is : List (RAMInstr r)) :
    isSimpleAll (i :: is) = (isSimple i && isSimpleAll is) := rfl

@[simp] theorem isSimpleAll_append (is js : List (RAMInstr r)) :
    isSimpleAll (is ++ js) = (isSimpleAll is && isSimpleAll js) := by
  induction is with
  | nil => simp
  | cons i is ih => simp [ih, Bool.and_assoc]

/-- Single simple-instruction address guard: only `load` and `store` touch memory. -/
@[expose] def InstrTouchedBelow (B : Nat) (i : RAMInstr r) (c : RAMCfg r) : Prop :=
  match i with
  | .load _ a => c.data.regs a < B
  | .store a _ => c.data.regs a < B
  | _ => True

/-- Straight-line list of simple instructions stays below `B` at each step. -/
@[expose] def InstrsTouchedBelow (B : Nat) : List (RAMInstr r) → RAMCfg r → Prop
  | [], _ => True
  | i :: is, c => InstrTouchedBelow B i c ∧ InstrsTouchedBelow B is (exec i c)

@[simp] theorem instrsTouchedBelow_nil (B : Nat) (c : RAMCfg r) :
    InstrsTouchedBelow B [] c := trivial

@[simp] theorem instrsTouchedBelow_cons (B : Nat) (i : RAMInstr r) (is : List (RAMInstr r))
    (c : RAMCfg r) :
    InstrsTouchedBelow B (i :: is) c ↔
      InstrTouchedBelow B i c ∧ InstrsTouchedBelow B is (exec i c) := Iff.rfl

@[simp] theorem instrsTouchedBelow_append (B : Nat) (is js : List (RAMInstr r)) (c : RAMCfg r) :
    InstrsTouchedBelow B (is ++ js) c ↔
      InstrsTouchedBelow B is c ∧ InstrsTouchedBelow B js (execs is c) := by
  induction is generalizing c with
  | nil => simp [InstrsTouchedBelow]
  | cons i is ih =>
    simp only [List.cons_append, InstrsTouchedBelow, ih,
      Computational.Proofs.WordRAM.Compile.Prims.execs_cons, and_assoc]

theorem InstrTouchedBelow.mono {B B' : Nat} {i : RAMInstr r} {c : RAMCfg r}
    (h : InstrTouchedBelow B i c) (hB : B ≤ B') : InstrTouchedBelow B' i c := by
  cases i <;> simp only [InstrTouchedBelow] at h ⊢ <;> omega

theorem InstrsTouchedBelow.mono {B B' : Nat} {is : List (RAMInstr r)} {c : RAMCfg r}
    (h : InstrsTouchedBelow B is c) (hB : B ≤ B') : InstrsTouchedBelow B' is c := by
  induction is generalizing c with
  | nil => trivial
  | cons i is ih => exact ⟨h.1.mono hB, ih h.2⟩

theorem exec_touchedBelow {B : Nat} {i : RAMInstr r} {c : RAMCfg r}
    (h : InstrTouchedBelow B i c) : TouchedBelow B c (exec i c) := by
  cases i with
  | load d a => exact TouchedBelow.of_insert rfl h
  | store a s => exact TouchedBelow.of_insert rfl h
  | _ => exact TouchedBelow.of_eq rfl

theorem execs_touchedBelow {B : Nat} {is : List (RAMInstr r)} {c : RAMCfg r}
    (h : InstrsTouchedBelow B is c) : TouchedBelow B c (execs is c) := by
  induction is generalizing c with
  | nil => exact TouchedBelow.refl B c
  | cons i is ih => exact (exec_touchedBelow h.1).trans (ih h.2)

@[simp] theorem constR_isSimpleAll (d : Fin numRegs) (v : Nat) :
    isSimpleAll (constR d v) = true := rfl

@[simp] theorem alloc_isSimpleAll (d t : Fin numRegs) (n : Nat) :
    isSimpleAll (alloc d t n) = true := rfl

@[simp] theorem loadSlot_isSimpleAll (d t : Fin numRegs) (k : Nat) :
    isSimpleAll (loadSlot d t k) = true := rfl

@[simp] theorem storeSlot_isSimpleAll (s t : Fin numRegs) (k : Nat) :
    isSimpleAll (storeSlot s t k) = true := rfl

@[simp] theorem loadOff_isSimpleAll (d a t : Fin numRegs) (i : Nat) :
    isSimpleAll (loadOff d a t i) = true := rfl

@[simp] theorem storeOff_isSimpleAll (a s t : Fin numRegs) (i : Nat) :
    isSimpleAll (storeOff a s t i) = true := rfl

@[simp] theorem constR_instrsTouchedBelow (B : Nat) (d : Fin numRegs) (v : Nat)
    (c : RAMCfg numRegs) : InstrsTouchedBelow B (constR d v) c := by
  simp [constR, InstrsTouchedBelow, InstrTouchedBelow]

theorem constR_touched (B : Nat) (d : Fin numRegs) (v : Nat) (c : RAMCfg numRegs) :
    TouchedBelow B c (execs (constR d v) c) :=
  execs_touchedBelow (constR_instrsTouchedBelow B d v c)

@[simp] theorem alloc_instrsTouchedBelow (B : Nat) (d t : Fin numRegs) (n : Nat)
    (c : RAMCfg numRegs) : InstrsTouchedBelow B (alloc d t n) c := by
  simp [alloc, InstrsTouchedBelow, InstrTouchedBelow]

theorem alloc_touched (B : Nat) (d t : Fin numRegs) (n : Nat) (c : RAMCfg numRegs) :
    TouchedBelow B c (execs (alloc d t n) c) :=
  execs_touchedBelow (alloc_instrsTouchedBelow B d t n c)

theorem loadSlot_instrsTouchedBelow {B : Nat} (d t : Fin numRegs) (k : Nat) {c : RAMCfg numRegs}
    (ht : t ≠ regFp) (hk : c.data.regs regFp + k < B) :
    InstrsTouchedBelow B (loadSlot d t k) c := by
  simp [loadSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    Ne.symm ht, _root_.MainSecurity.RAMBinOp.eval, hk]

theorem loadSlot_touched {B : Nat} (d t : Fin numRegs) (k : Nat) {c : RAMCfg numRegs}
    (ht : t ≠ regFp) (hk : c.data.regs regFp + k < B) :
    TouchedBelow B c (execs (loadSlot d t k) c) :=
  execs_touchedBelow (loadSlot_instrsTouchedBelow d t k ht hk)

theorem storeSlot_instrsTouchedBelow {B : Nat} (s t : Fin numRegs) (k : Nat) {c : RAMCfg numRegs}
    (ht : t ≠ regFp) (hk : c.data.regs regFp + k < B) :
    InstrsTouchedBelow B (storeSlot s t k) c := by
  simp [storeSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    Ne.symm ht, _root_.MainSecurity.RAMBinOp.eval, hk]

theorem storeSlot_touched {B : Nat} (s t : Fin numRegs) (k : Nat) {c : RAMCfg numRegs}
    (ht : t ≠ regFp) (hk : c.data.regs regFp + k < B) :
    TouchedBelow B c (execs (storeSlot s t k) c) :=
  execs_touchedBelow (storeSlot_instrsTouchedBelow s t k ht hk)

theorem loadOff_instrsTouchedBelow {B : Nat} (d a t : Fin numRegs) (i : Nat) {c : RAMCfg numRegs}
    (ht : t ≠ a) (hi : c.data.regs a + i < B) :
    InstrsTouchedBelow B (loadOff d a t i) c := by
  simp [loadOff, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    Ne.symm ht, _root_.MainSecurity.RAMBinOp.eval, hi]

theorem loadOff_touched {B : Nat} (d a t : Fin numRegs) (i : Nat) {c : RAMCfg numRegs}
    (ht : t ≠ a) (hi : c.data.regs a + i < B) :
    TouchedBelow B c (execs (loadOff d a t i) c) :=
  execs_touchedBelow (loadOff_instrsTouchedBelow d a t i ht hi)

theorem storeOff_instrsTouchedBelow {B : Nat} (a s t : Fin numRegs) (i : Nat) {c : RAMCfg numRegs}
    (ht : t ≠ a) (hi : c.data.regs a + i < B) :
    InstrsTouchedBelow B (storeOff a s t i) c := by
  simp [storeOff, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    Ne.symm ht, _root_.MainSecurity.RAMBinOp.eval, hi]

theorem storeOff_touched {B : Nat} (a s t : Fin numRegs) (i : Nat) {c : RAMCfg numRegs}
    (ht : t ≠ a) (hi : c.data.regs a + i < B) :
    TouchedBelow B c (execs (storeOff a s t i) c) :=
  execs_touchedBelow (storeOff_instrsTouchedBelow a s t i ht hi)

end PrimsTouched

/-! ## 3. Model-free region/block touched contracts (`RunTouched`, `BlockTouched`) -/

section Region

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- An unsafe simple instruction faults immediately (`ramStep = pure .fault`). -/
theorem ramStep_simple_unsafe (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r)
    (i : RAMInstr r) (hp : p[c.pc]? = some i) (hsimp : isSimple i = true) (hns : ¬ Safe w i c) :
    ramStep (spec := spec) w M p c = pure .fault := by
  unfold ramStep
  rw [hp]
  cases i <;> simp_all [isSimple, Safe]

/-- **Simple straight-line tail**: any non-faulting exit of `runIn w M p lo (o' + fin.length) T c₁`
from `c₁.pc = o'` (with `lo ≤ o'`) where `fin` is simple (`isSimpleAll fin = true`) automatically
satisfies `SafeAll w fin c₁` and `c₂ = execs fin c₁`. -/
theorem runIn_simple_tail (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo T : Nat) :
    ∀ (fin : List (RAMInstr r)) (o' : Nat) (c₁ c₂ : RAMCfg r),
      lo ≤ o' → c₁.pc = o' → BlockAt p o' fin → isSimpleAll fin = true →
      some c₂ ∈ support (runIn (spec := spec) w M p lo (o' + fin.length) T c₁) →
      SafeAll w fin c₁ ∧ c₂ = execs fin c₁
  | [], o', c₁, c₂, _, hpc, _, _, hc₂ => by
    simp only [List.length_nil, Nat.add_zero] at hc₂
    rw [runIn_out w M p lo o' T c₁ (by simp only [InR]; omega)] at hc₂
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₂
    exact ⟨trivial, hc₂⟩
  | i :: is, o', c₁, c₂, hlo, hpc, hb, hsimp, hc₂ => by
    simp only [isSimpleAll_cons, Bool.and_eq_true] at hsimp
    have hi : p[c₁.pc]? = some i := by rw [hpc]; simpa using hb 0 (by simp)
    have hrest : BlockAt p (o' + 1) is := by
      intro k hk
      have := hb (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    have hhi : o' + (i :: is).length = (o' + 1) + is.length := by simp; omega
    rw [runIn_eq_ite] at hc₂
    have hR : InR lo (o' + (i :: is).length) c₁.pc := by simp only [InR, List.length_cons]; omega
    rw [ite_eq_left hR] at hc₂
    split_ifs at hc₂ with hT
    · by_cases hs : Safe w i c₁
      · have hst := ramStep_simple (spec := spec) w M p c₁ i hi hs
        unfold ramStepWithin at hc₂
        rw [hi] at hc₂
        dsimp only at hc₂
        split_ifs at hc₂ with hpre
        · rw [hst, pure_bind] at hc₂
          dsimp only at hc₂
          split_ifs at hc₂ with hpost
          · rw [pure_bind] at hc₂
            simp only [runInK, Computational.Proofs.WordRAM.Compile.Prims.exec_time,
              Nat.lt_succ_self, ite_true] at hc₂
            rw [hhi] at hc₂
            obtain ⟨hs_rest, rfl⟩ := runIn_simple_tail w M p lo T is (o' + 1) (exec i c₁) c₂
              (by omega) (by simp [hpc]) hrest hsimp.2 hc₂
            exact ⟨⟨hs, hs_rest⟩, rfl⟩
          · simp [runInK] at hc₂
        · simp [runInK] at hc₂
      · have hfl := ramStep_simple_unsafe (spec := spec) w M p c₁ i hi hsimp.1 hs
        unfold ramStepWithin at hc₂
        rw [hi] at hc₂
        dsimp only at hc₂
        split_ifs at hc₂ with hpre
        · rw [hfl, pure_bind] at hc₂
          simp [runInK] at hc₂
        · simp [runInK] at hc₂
    · simp at hc₂

/-- Raising `maxTime` preserves every `.next` outcome of `ramStepWithin`. -/
theorem mem_support_ramStepWithin_mono_T (w : Nat) (M : RAMMacros) {T T' : Nat} (hTT' : T ≤ T')
    (p : RAMProgram r) (c c₁ : RAMCfg r)
    (hs : RAMStep.next c₁ ∈ support (ramStepWithin (spec := spec) w M T p c)) :
    RAMStep.next c₁ ∈ support (ramStepWithin (spec := spec) w M T' p c) := by
  unfold ramStepWithin at hs ⊢
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs
  · simp only [hp] at hs ⊢
    split_ifs at hs with hpre
    · obtain ⟨s, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hs
      cases s with
      | next c₂ =>
        dsimp only at hs1
        split_ifs at hs1 with hc₂
        · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs1
          cases hs1
          have hpre' : c.time + ramInstrPreCost w M instr c.data.regs ≤ T' := by omega
          have hc₁' : c₁.time ≤ T' := by omega
          rw [ite_eq_left hpre']
          exact (mem_support_bind_iff _ _ _).2
            ⟨.next c₁, hs0, by dsimp only; rw [ite_eq_left hc₁']; simp⟩
        · simp at hs1
      | halt _ _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
      | fault => simp at hs1
    · simp at hs

/-- **Deadline monotonicity of `runIn` exits**: any exit `some c'` reachable against deadline `T`
is also reachable against every larger deadline `T' ≥ T`. -/
theorem runIn_some_mono_T (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi : Nat)
    {T T' : Nat} (hTT' : T ≤ T') :
    ∀ (c c' : RAMCfg r), some c' ∈ support (runIn (spec := spec) w M p lo hi T c) →
      some c' ∈ support (runIn (spec := spec) w M p lo hi T' c) := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    rw [runIn_eq_ite] at hc'
    split_ifs at hc' with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_support_bind_iff _ _ _).1 hc'
      cases s with
      | next c₁ =>
        simp only [runInK] at hk
        split_ifs at hk with ht
        · have hs' := mem_support_ramStepWithin_mono_T w M hTT' p c c₁ hs
          have hc'₁ := ih (T - c₁.time) (by omega) c₁ rfl c' hk
          rw [runIn_step w M p lo hi T' c hR (by omega)]
          exact (mem_support_bind_iff _ _ _).2
            ⟨.next c₁, hs', by simp only [runInK, ite_eq_left ht]; exact hc'₁⟩
        · simp at hk
      | halt _ _ => simp [runInK] at hk
      | fault => simp [runInK] at hk
    · simp at hc'
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      cases hc'
      rw [runIn_out w M p lo hi T' c hR]
      simp

/-- **Model-free region touched contract**: for every deadline `T` and entry `c` satisfying `Pre`,
every exit `some c'` of `runIn w M p lo hi T c` touches only addresses `< B c`. -/
@[expose] def RunTouched (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi : Nat)
    (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  ∀ (T : Nat) (c c' : RAMCfg r), Pre c →
    some c' ∈ support (runIn (spec := spec) w M p lo hi T c) →
    TouchedBelow (B c) c c'

/-- **Model-free straight-line block touched contract** on `[o, o + len)` entered at `pc = o`. -/
abbrev BlockTouched (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  RunTouched (spec := spec) w M p o (o + len) (fun c => c.pc = o ∧ Pre c) B

/-- Straight-line block contract recording both exit `pc = o + len` and `TouchedBelow (B c) c c'`.
Used for finishers sequenced after prefix blocks without needing existential model witnesses. -/
@[expose] def BlockExitsTouched (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  ∀ (T : Nat) (c c' : RAMCfg r), c.pc = o → Pre c →
    some c' ∈ support (runIn (spec := spec) w M p o (o + len) T c) →
    c'.pc = o + len ∧ TouchedBelow (B c) c c'

section Combinators

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

theorem BlockExitsTouched.toBlockTouched {o len : Nat} {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (h : BlockExitsTouched (spec := spec) w M p o len Pre B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  fun T c c' hc hc' => (h T c c' hc.1 hc.2 hc').2

theorem BlockExitsTouched.mono {o len : Nat} {Pre Pre' : RAMCfg r → Prop}
    {B B' : RAMCfg r → Nat} (h : BlockExitsTouched (spec := spec) w M p o len Pre B)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c)
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) :
    BlockExitsTouched (spec := spec) w M p o len Pre' B' := by
  intro T c c' hpc hc hc'
  obtain ⟨hpc', hT⟩ := h T c c' hpc (hPre c hpc hc) hc'
  exact ⟨hpc', hT.mono (hB c hpc hc)⟩

theorem RunTouched.mono {lo hi : Nat} {Pre Pre' : RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : RunTouched (spec := spec) w M p lo hi Pre B)
    (hPre : ∀ c, Pre' c → Pre c) (hB : ∀ c, Pre' c → B c ≤ B' c) :
    RunTouched (spec := spec) w M p lo hi Pre' B' :=
  fun T c c' hc hc' => (h T c c' (hPre c hc) hc').mono (hB c hc)

theorem BlockTouched.mono {o len : Nat} {Pre Pre' : RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : BlockTouched (spec := spec) w M p o len Pre B)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c)
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) :
    BlockTouched (spec := spec) w M p o len Pre' B' :=
  RunTouched.mono h (fun c hc => ⟨hc.1, hPre c hc.1 hc.2⟩) (fun c hc => hB c hc.1 hc.2)

theorem RunTouched.vacuous {lo hi : Nat} {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hPre : ∀ c, ¬ Pre c) : RunTouched (spec := spec) w M p lo hi Pre B :=
  fun _ c _ hc => absurd hc (hPre c)

theorem BlockTouched.vacuous {o len : Nat} {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hPre : ∀ c, c.pc = o → ¬ Pre c) : BlockTouched (spec := spec) w M p o len Pre B :=
  fun _ c _ hc => absurd hc.2 (hPre c hc.1)

theorem RunTouched.congr_prog {p' : RAMProgram r} {lo hi : Nat} {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (h : RunTouched (spec := spec) w M p lo hi Pre B)
    (hp : ∀ i, lo ≤ i → i < hi → p[i]? = p'[i]?) :
    RunTouched (spec := spec) w M p' lo hi Pre B := by
  intro T c c' hc hc'
  rw [← runIn_congr_prog w M T hp c] at hc'
  exact h T c c' hc hc'

theorem BlockTouched.transfer {p' : RAMProgram r} {o : Nat} {blk : RAMProgram r}
    {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockTouched (spec := spec) w M p o blk.length Pre B)
    (hp : BlockAt p o blk) (hp' : BlockAt p' o blk) :
    BlockTouched (spec := spec) w M p' o blk.length Pre B :=
  h.congr_prog fun i h1 h2 => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [hp j (by omega), hp' j (by omega)]

theorem BlockTouched.embed {blk p₁ p₂ : RAMProgram r} {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (h : BlockTouched (spec := spec) w M p p₁.length blk.length Pre B)
    (hp : BlockAt p p₁.length blk) :
    BlockTouched (spec := spec) w M (p₁ ++ blk ++ p₂) p₁.length blk.length Pre B :=
  h.transfer hp (blockAt_append p₁ blk p₂)

/-- **Black-box bridge `CodeSpec → RunTouched`**. -/
theorem runTouched_of_codeSpec {lo hi t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hS : CodeSpec (spec := spec) w M p lo hi Pre Post t f)
    (hf : ∀ c c', Pre c → some c' ∈ support (f c) → TouchedBelow (B c) c c') :
    RunTouched (spec := spec) w M p lo hi Pre B := by
  intro T c c' hc hc'
  have hc'' := runIn_some_mono_T w M p lo hi (le_max_left T (c.time + t)) c c' hc'
  rw [hS.run c hc _ (le_max_right T (c.time + t))] at hc''
  exact hf c c' hc hc''

/-- **Black-box bridge `CodeSpec + RunTouched → model TouchedBelow`**. -/
theorem touchedBelow_of_codeSpec {lo hi t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hS : CodeSpec (spec := spec) w M p lo hi Pre Post t f)
    (hT : RunTouched (spec := spec) w M p lo hi Pre B)
    {c c' : RAMCfg r} (hc : Pre c) (hc' : some c' ∈ support (f c)) :
    TouchedBelow (B c) c c' := by
  rw [← hS.run c hc (c.time + t) le_rfl] at hc'
  exact hT (c.time + t) c c' hc hc'

/-- **Black-box bridge `BlockSpec → BlockExitsTouched`**. -/
theorem blockExitsTouched_of_blockSpec {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hS : BlockSpec (spec := spec) w M p o len Pre Post t f)
    (hf : ∀ c c', c.pc = o → Pre c → some c' ∈ support (f c) → TouchedBelow (B c) c c') :
    BlockExitsTouched (spec := spec) w M p o len Pre B := by
  intro T c c' hpc hc hc'
  have hc'' := runIn_some_mono_T w M p o (o + len) (le_max_left T (c.time + t)) c c' hc'
  rw [hS.run c ⟨hpc, hc⟩ _ (le_max_right T (c.time + t))] at hc''
  exact ⟨(hS.post c ⟨hpc, hc⟩ c' hc'').1.1, hf c c' hpc hc hc''⟩

/-- **Black-box bridge `BlockSpec → BlockTouched`**. -/
theorem blockTouched_of_blockSpec {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hS : BlockSpec (spec := spec) w M p o len Pre Post t f)
    (hf : ∀ c c', c.pc = o → Pre c → some c' ∈ support (f c) → TouchedBelow (B c) c c') :
    BlockTouched (spec := spec) w M p o len Pre B :=
  (blockExitsTouched_of_blockSpec hS hf).toBlockTouched

/-- **Black-box bridge `BlockSpec + BlockTouched → model TouchedBelow`**. -/
theorem touchedBelow_of_blockSpec {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hS : BlockSpec (spec := spec) w M p o len Pre Post t f)
    (hT : BlockTouched (spec := spec) w M p o len Pre B)
    {c c' : RAMCfg r} (hpc : c.pc = o) (hc : Pre c) (hc' : some c' ∈ support (f c)) :
    TouchedBelow (B c) c c' :=
  touchedBelow_of_codeSpec hS hT ⟨hpc, hc⟩ hc'

/-- **Deterministic `BlockSpec` / `DetB` → `BlockExitsTouched`**. -/
theorem blockExitsTouched_of_det {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r} {B : RAMCfg r → Nat}
    (hS : BlockSpec (spec := spec) w M p o len Pre Post t (fun c => pure (some (g c))))
    (hg : ∀ c, c.pc = o → Pre c → TouchedBelow (B c) c (g c)) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  blockExitsTouched_of_blockSpec hS fun c c' hpc hc hc' => by
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
    subst hc'
    exact hg c hpc hc

/-- **Deterministic `BlockSpec` / `DetB` → `BlockTouched`**. -/
theorem blockTouched_of_det {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r} {B : RAMCfg r → Nat}
    (hS : BlockSpec (spec := spec) w M p o len Pre Post t (fun c => pure (some (g c))))
    (hg : ∀ c, c.pc = o → Pre c → TouchedBelow (B c) c (g c)) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  (blockExitsTouched_of_det hS hg).toBlockTouched

/-- **Deterministic `BlockSpec` / `DetB` + `BlockTouched` → `TouchedBelow (B c) c (g c)`**. -/
theorem touchedBelow_of_det {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r} {B : RAMCfg r → Nat}
    (hS : BlockSpec (spec := spec) w M p o len Pre Post t (fun c => pure (some (g c))))
    (hT : BlockTouched (spec := spec) w M p o len Pre B)
    {c : RAMCfg r} (hpc : c.pc = o) (hc : Pre c) :
    TouchedBelow (B c) c (g c) :=
  touchedBelow_of_blockSpec hS hT hpc hc (by simp)

/-- **`JSpec` → `BlockExitsTouched`**. -/
theorem blockExitsTouched_of_jSpec {o len t : Nat} {α : Type} {Pre : RAMCfg r → Prop}
    {D : RAMCfg r → α → RAMCfg r → Prop}
    {F : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hJ : JSpec (spec := spec) w M p o len Pre D t F)
    (hF : ∀ c v c', c.pc = o → Pre c → some (v, c') ∈ support (F c) → TouchedBelow (B c) c c') :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  blockExitsTouched_of_blockSpec hJ.toBlockSpec fun c c' hpc hc hc' => by
    rw [support_map] at hc'
    obtain ⟨o', ho', he⟩ := hc'
    rcases o' with _ | ⟨v, c''⟩
    · cases he
    · cases he
      exact hF c v c'' hpc hc ho'

/-- **`JSpec` → `BlockTouched`**. -/
theorem blockTouched_of_jSpec {o len t : Nat} {α : Type} {Pre : RAMCfg r → Prop}
    {D : RAMCfg r → α → RAMCfg r → Prop}
    {F : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hJ : JSpec (spec := spec) w M p o len Pre D t F)
    (hF : ∀ c v c', c.pc = o → Pre c → some (v, c') ∈ support (F c) → TouchedBelow (B c) c c') :
    BlockTouched (spec := spec) w M p o len Pre B :=
  (blockExitsTouched_of_jSpec hJ hF).toBlockTouched

/-- **`JSpec` + `BlockTouched` → joint model `TouchedBelow`**. -/
theorem touchedBelow_of_jSpec {o len t : Nat} {α : Type} {Pre : RAMCfg r → Prop}
    {D : RAMCfg r → α → RAMCfg r → Prop}
    {F : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hJ : JSpec (spec := spec) w M p o len Pre D t F)
    (hT : BlockTouched (spec := spec) w M p o len Pre B)
    {c c' : RAMCfg r} {v : α} (hpc : c.pc = o) (hc : Pre c)
    (hv : some (v, c') ∈ support (F c)) :
    TouchedBelow (B c) c c' :=
  touchedBelow_of_blockSpec hJ.toBlockSpec hT hpc hc
    (by rw [support_map]; exact ⟨some (v, c'), hv, rfl⟩)

/-- **Simple straight-line block → `BlockExitsTouched` (NO `SafeAll` proof needed!)**:
`runIn_simple_tail` automatically rules out faulting runs and equates `c' = execs is c`. -/
theorem simple_blockExitsTouched {o : Nat} (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    BlockExitsTouched (spec := spec) w M p o is.length Pre B := by
  intro T c c' hpc hc hc'
  obtain ⟨-, rfl⟩ := runIn_simple_tail w M p o T is o c c' le_rfl hpc hb hsimp hc'
  exact ⟨by simp [hpc], execs_touchedBelow (htch c hpc hc)⟩

/-- **Simple straight-line block → `BlockTouched` (NO `SafeAll` proof needed!)**. -/
theorem simple_blockTouched {o : Nat} (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    BlockTouched (spec := spec) w M p o is.length Pre B :=
  (simple_blockExitsTouched is hb hsimp htch).toBlockTouched

/-- **Straight-line simple-instruction block → `BlockTouched` (with `SafeAll`)**. -/
theorem straight_blockTouched {o : Nat} (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is)
    (hsafe : ∀ c, c.pc = o → Pre c → SafeAll w is c)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    BlockTouched (spec := spec) w M p o is.length Pre B :=
  blockTouched_of_det
    ((straight_spec (spec := spec) w M p is o hb).mono
      (fun c hc => ⟨hc.1, hsafe c hc.1 hc.2⟩) (fun _ _ _ h => h) le_rfl)
    (fun c hpc hc => execs_touchedBelow (htch c hpc hc))

/-- **Prefix `BlockSpec` + suffix `BlockExitsTouched` → `BlockExitsTouched` of `[o, o + (la + lb))`**
without needing a `BlockSpec` witness for the suffix. -/
theorem blockExitsTouched_seq_of_left {o la lb tA : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA : RAMCfg r → RAMCfg r → Prop}
    {fA : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {BA BB B : RAMCfg r → Nat}
    (hSA : BlockSpec (spec := spec) w M p o la PreA PostA tA fA)
    (hTA : BlockTouched (spec := spec) w M p o la PreA BA)
    (hTB : BlockExitsTouched (spec := spec) w M p (o + la) lb PreB BB)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ →
      PreB c₁ ∧ BB c₁ ≤ B c) :
    BlockExitsTouched (spec := spec) w M p o (la + lb) PreA B := by
  intro T c c₂ hpc hc hc₂
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + la) T ⟨le_rfl, by omega⟩ c] at hc₂
  obtain ⟨c₁, hc₁, hc₂'⟩ := mem_support_obind hc₂
  have hc₁' := runIn_some_mono_T w M p o (o + la) (le_max_left T (c.time + tA)) c c₁ hc₁
  rw [hSA.run c ⟨hpc, hc⟩ _ (le_max_right T (c.time + tA))] at hc₁'
  obtain ⟨⟨hpc₁, hpA⟩, -⟩ := hSA.post c ⟨hpc, hc⟩ c₁ hc₁'
  obtain ⟨hpreB, hBB⟩ := hmid c c₁ hpc hc hpc₁ hpA
  have t1 := (hTA T c c₁ ⟨hpc, hc⟩ hc₁).mono (hBA c hpc hc)
  rw [runIn_sub (spec := spec) w M p (a := o + la) (b := o + la + lb) T ⟨by omega, by omega⟩ c₁]
    at hc₂'
  obtain ⟨c₃, hc₃, hc₂''⟩ := mem_support_obind hc₂'
  obtain ⟨hpc₃, t2⟩ := hTB T c₁ c₃ hpc₁ hpreB hc₃
  rw [runIn_out w M p o (o + (la + lb)) T c₃ (by simp only [InR]; omega)] at hc₂''
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₂''
  subst hc₂''
  exact ⟨by omega, t1.trans (t2.mono hBB)⟩

/-- **Sequential composition of `BlockTouched`** alongside existing `BlockSpec`s. -/
theorem blockTouched_seq {o la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB : RAMCfg r → RAMCfg r → Prop}
    {fA fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {BA BB B : RAMCfg r → Nat}
    (hSA : BlockSpec (spec := spec) w M p o la PreA PostA tA fA)
    (hTA : BlockTouched (spec := spec) w M p o la PreA BA)
    (hSB : BlockSpec (spec := spec) w M p (o + la) lb PreB PostB tB fB)
    (hTB : BlockTouched (spec := spec) w M p (o + la) lb PreB BB)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ →
      PreB c₁ ∧ BB c₁ ≤ B c) :
    BlockTouched (spec := spec) w M p o (la + lb) PreA B :=
  (blockExitsTouched_seq_of_left hSA hTA
    (blockExitsTouched_of_blockSpec hSB
      (fun _ _ hpc₁ hpreB hc₂ => touchedBelow_of_blockSpec hSB hTB hpc₁ hpreB hc₂))
    hBA hmid).toBlockTouched

end Combinators

/-! ### Control-flow model touched lemmas (`ite`, `loopModel`, `loopG`, `loopExitModel`) -/

section ControlModels

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **`ite` model touched bound** (matches `RamLib.Control.ite_spec`). -/
theorem ite_model_touchedBelow {o le lt : Nat} {cnd : RAMCond r} {B : Nat} {c c'' : RAMCfg r}
    {fT fE : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hT : condHolds c cnd = true →
      ∀ c', some c' ∈ support (fT (goto c (o + le + 2))) → TouchedBelow B c c')
    (hE : condHolds c cnd = false →
      ∀ c', some c' ∈ support (fE (goto c (o + 1))) → TouchedBelow B c c')
    (hc'' : some c'' ∈ support
      (if condHolds c cnd = true then fT (goto c (o + le + 2))
       else obind (fE (goto c (o + 1))) (fun c' => pure (some (goto c' (o + (le + 2 + lt))))))) :
    TouchedBelow B c c'' := by
  cases hq : condHolds c cnd
  · simp only [hq, Bool.false_eq_true, ite_false] at hc''
    obtain ⟨c', hc', heq⟩ := mem_support_obind hc''
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at heq
    subst heq
    exact TouchedBelow.goto_right.2 (hE hq c' hc')
  · simp only [hq, ite_true] at hc''
    exact hT hq c'' hc''

/-- **Counted-loop model touched bound** (`RamLib.Control.loopModel`). -/
theorem loopModel_touchedBelow (o e : Nat)
    (fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r)))
    (Inv : Nat → RAMCfg r → Prop) (B : Nat)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hB : ∀ k c c', Inv (k + 1) c → some c' ∈ support (fB c) → Inv k c' ∧ TouchedBelow B c c') :
    ∀ (K : Nat) (c c' : RAMCfg r), Inv K c →
      some c' ∈ support (loopModel o e fB K c) → TouchedBelow B c c'
  | 0, c, c', _, hc' => by
    simp only [loopModel_zero, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
    cases hc'
    exact TouchedBelow.goto_self B c e
  | k + 1, c, c'', hK, hc'' => by
    simp only [loopModel_succ] at hc''
    obtain ⟨c₁, hc₁, hc₂⟩ := mem_support_obind hc''
    obtain ⟨hInv₁, hT₁⟩ := hB k (goto c (o + 1)) c₁ (hInv (k + 1) c (o + 1) hK) hc₁
    have hT₂ := loopModel_touchedBelow o e fB Inv B hInv hB k (goto c₁ o) c''
      (hInv k c₁ o hInv₁) hc₂
    exact (TouchedBelow.goto_left.1 hT₁).trans (TouchedBelow.goto_left.1 hT₂)

/-- **Deterministic counted-loop touched bound** (`MacroExtDet.loopG`). -/
theorem loopG_touchedBelow (o e : Nat) (gB : RAMCfg r → RAMCfg r)
    (Inv : Nat → RAMCfg r → Prop) (B : Nat)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hB : ∀ k c, Inv (k + 1) c → Inv k (gB c) ∧ TouchedBelow B c (gB c)) :
    ∀ (K : Nat) (c : RAMCfg r), Inv K c → TouchedBelow B c (loopG o e gB K c)
  | 0, c, _ => TouchedBelow.goto_self B c e
  | k + 1, c, hK => by
    simp only [loopG]
    obtain ⟨hInv₁, hT₁⟩ := hB k (goto c (o + 1)) (hInv (k + 1) c (o + 1) hK)
    have hT₂ := loopG_touchedBelow o e gB Inv B hInv hB k (goto (gB (goto c (o + 1))) o)
      (hInv k _ o hInv₁)
    exact (TouchedBelow.goto_left.1 hT₁).trans (TouchedBelow.goto_left.1 hT₂)

/-- **Early-exit counted-loop model touched bound** (`RamLib.Control.loopExitModel`). -/
theorem loopExitModel_touchedBelow (o e x : Nat)
    (fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r)))
    (Inv : Nat → RAMCfg r → Prop) (B : Nat)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hB : ∀ k c c', Inv (k + 1) c → some c' ∈ support (fB c) →
      (c'.pc = x ∨ Inv k c') ∧ TouchedBelow B c c') :
    ∀ (K : Nat) (c c' : RAMCfg r), Inv K c →
      some c' ∈ support (loopExitModel o e x fB K c) → TouchedBelow B c c'
  | 0, c, c', _, hc' => by
    simp only [loopExitModel_zero, support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hc'
    cases hc'
    exact TouchedBelow.goto_self B c e
  | k + 1, c, c'', hK, hc'' => by
    simp only [loopExitModel_succ] at hc''
    obtain ⟨c₁, hc₁, hc₂⟩ := mem_support_obind hc''
    obtain ⟨hSt, hT₁⟩ := hB k (goto c (o + 1)) c₁ (hInv (k + 1) c (o + 1) hK) hc₁
    have hT₁' : TouchedBelow B c c₁ := TouchedBelow.goto_left.1 hT₁
    split_ifs at hc₂ with hx
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₂
      subst hc₂; exact hT₁'
    · rcases hSt with hxeq | hInv₁
      · exact absurd hxeq hx
      · have hT₂ := loopExitModel_touchedBelow o e x fB Inv B hInv hB k (goto c₁ o) c''
          (hInv k c₁ o hInv₁) hc₂
        exact hT₁'.trans (TouchedBelow.goto_left.1 hT₂)

end ControlModels

end Region

/-! ## 4. Frame and `Repr` address bounds -/

section Bounds

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem framePre_slot_lt_hb {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots}
    {hb dst room head : Nat} {c : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c) {k : Nat} (hk : k ∈ offs) :
    c.data.regs regFp + k < hb := by
  obtain ⟨-, ho, -, hw, -⟩ := h
  have := ho k hk
  omega

theorem framePre_slot_lt_hp {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots}
    {hb dst room head : Nat} {c : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c) {k : Nat} (hk : k ∈ offs) :
    c.data.regs regFp + k < c.data.regs regHp := by
  have h1 := framePre_slot_lt_hb h hk
  have h2 := h.2.2.2.2.1
  omega

theorem framePre_win_lt_hb {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots}
    {hb dst room head : Nat} {c : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c) {j : Nat} (hj : j < room) :
    c.data.regs regFp + (dst + j) < hb := by
  have hw := h.2.2.2.1
  omega

theorem framePre_win_lt_hp {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots}
    {hb dst room head : Nat} {c : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c) {j : Nat} (hj : j < room) :
    c.data.regs regFp + (dst + j) < c.data.regs regHp := by
  have h1 := framePre_win_lt_hb h hj
  have h2 := h.2.2.2.2.1
  omega

theorem repr_blob_bounds {hb hp x : Nat} {mem : Nat → Nat} {b : S.Base} {v : S.den b}
    (h : Repr w enc hb hp mem (.base b) v x) :
    0 < x ∧ hb ≤ x ∧ x + 1 + wordsFor w (enc b v).length ≤ hp ∧ mem x = (enc b v).length := by
  obtain ⟨h0, -, hlen, hbx, hxp, -⟩ := h
  exact ⟨h0, hbx, hxp, hlen⟩

theorem repr_opt_some_bounds {hb hp x : Nat} {mem : Nat → Nat} {t : Ty S} {a : t.denote}
    (h : Repr w enc hb hp mem (.opt t) (some a) x) :
    0 < x ∧ hb ≤ x ∧ x + 1 ≤ hp ∧ Repr w enc hb hp mem t a (mem x) := h

theorem repr_prod_bounds {hb hp x : Nat} {mem : Nat → Nat} {t u : Ty S} {v : (Ty.prod t u).denote}
    (h : Repr w enc hb hp mem (.prod t u) v x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧
      Repr w enc hb hp mem t v.1 (mem x) ∧ Repr w enc hb hp mem u v.2 (mem (x + 1)) := h

theorem repr_sum_bounds {hb hp x : Nat} {mem : Nat → Nat} {t u : Ty S} {v : (Ty.sum t u).denote}
    (h : Repr w enc hb hp mem (.sum t u) v x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp := by
  cases v with
  | inl a => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | inr b => exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem repr_list_bounds {hb hp x : Nat} {mem : Nat → Nat} {t : Ty S} {l : List t.denote}
    (h : Repr w enc hb hp mem (.list t) l x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = l.length ∧
      ∀ k (hk : k < l.length),
        hb ≤ cellPtr mem (mem (x + 1)) k ∧ cellPtr mem (mem (x + 1)) k + 2 ≤ hp ∧
        Repr w enc hb hp mem t (l.get ⟨k, hk⟩) (mem (cellPtr mem (mem (x + 1)) k)) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

theorem repr_tbl_bounds {hb hp x : Nat} {mem : Nat → Nat} {t : Ty S} {m : Nat → t.denote}
    (h : Repr w enc hb hp mem (.tbl t) m x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧
      ∀ i, Fits w i → triePathBelow mem hb hp w (mem (x + 1)) i :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi => (h.2.2.2 i hi).1⟩

end Bounds

/-! ## 5. Expression touched contracts (`ExprTouched`, `ExprOKT`, `GenOKT`, `InlineTbl.OKT`) -/

section ExprContracts

variable {S : Sig}

/-- **Expression block touched contract**: under `FramePre` with headroom `time ρ` and `exprFitsW`,
every exit of `[o, o + len)` touches only addresses `< c.data.regs regHp + time ρ`. -/
@[expose] def ExprTouched (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat)
    (e : Expr O Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
    BlockTouched (spec := spec) w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc e ρ)
      (fun c => c.data.regs regHp + time ρ)

/-- Bundled `ExprOK` + `ExprTouched` sharing the same `time` witness. -/
@[expose] def ExprOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat)
    (e : Expr O Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ExprOK w M enc p o len e offs dst room time ∧
  ExprTouched w M enc p o len e offs dst room time

theorem ExprTouched.mono_time {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {Γ : List (Ty S)}
    {t : Ty S} {o len : Nat} {e : Expr O Γ t} {offs : Slots} {dst room : Nat}
    {time time' : Env Γ → Nat} (h : ExprTouched w M enc p o len e offs dst room time)
    (ht : ∀ ρ, time ρ ≤ time' ρ) : ExprTouched w M enc p o len e offs dst room time' := by
  intro ρ hb ι spec _ _
  refine (h ρ hb (spec := spec)).mono
    (fun c _ hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩)
    (fun c _ _ => by have := ht ρ; omega)

theorem ExprOKT.mono_time {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {Γ : List (Ty S)}
    {t : Ty S} {o len : Nat} {e : Expr O Γ t} {offs : Slots} {dst room : Nat}
    {time time' : Env Γ → Nat} (h : ExprOKT w M enc p o len e offs dst room time)
    (ht : ∀ ρ, time ρ ≤ time' ρ) : ExprOKT w M enc p o len e offs dst room time' :=
  ⟨ExprOK.mono_time h.1 ht, ExprTouched.mono_time h.2 ht⟩

/-- Touched-only generator witness (to pair with an existing black-box `GenOK`). -/
@[expose] def GenTouched {O : Ops S} (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (B : Nat) {Γ : List (Ty S)} {t : Ty S}
    (g : Gen) (len req : Nat) (X : Env Γ → Nat) (e : Expr O Γ t) : Prop :=
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ B * e.cost + X ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → ExprTouched w M enc p o len e offs dst room time

/-- **Bundled expression generator contract** (`GenOK` + `ExprTouched` at a shared `time`). -/
@[expose] def GenOKT {O : Ops S} (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (B : Nat) {Γ : List (Ty S)} {t : Ty S}
    (g : Gen) (len req : Nat) (X : Env Γ → Nat) (e : Expr O Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ B * e.cost + X ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → ExprOKT w M enc p o len e offs dst room time

theorem GenOKT.toGenOK {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {B : Nat} {Γ : List (Ty S)} {t : Ty S}
    {g : Gen} {len req : Nat} {X : Env Γ → Nat} {e : Expr O Γ t}
    (h : GenOKT w M enc B g len req X e) : GenOK w M enc B g len req X e := by
  obtain ⟨hl, time, hb, hok⟩ := h
  exact ⟨hl, time, hb, fun p offs dst room o hr hblk => (hok p offs dst room o hr hblk).1⟩

theorem GenOKT.toGenTouched {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {B : Nat} {Γ : List (Ty S)} {t : Ty S}
    {g : Gen} {len req : Nat} {X : Env Γ → Nat} {e : Expr O Γ t}
    (h : GenOKT w M enc B g len req X e) : GenTouched w M enc B g len req X e := by
  obtain ⟨-, time, hb, hok⟩ := h
  exact ⟨time, hb, fun p offs dst room o hr hblk => (hok p offs dst room o hr hblk).2⟩

theorem GenOKT.mono_X {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {B : Nat} {Γ : List (Ty S)} {t : Ty S}
    {g : Gen} {len req : Nat} {X X' : Env Γ → Nat} {e : Expr O Γ t}
    (h : GenOKT w M enc B g len req X e) (hX : ∀ ρ, X ρ ≤ X' ρ) :
    GenOKT w M enc B g len req X' e := by
  obtain ⟨hl, time, hb, hok⟩ := h
  exact ⟨hl, time, fun ρ => by have := hb ρ; have := hX ρ; omega, hok⟩

/-- **Black-box upgrade**: combine any existing `GenOK` theorem with a `GenTouched` proof via
`max time₁ time₂`. -/
theorem GenOKT.of_genOK {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {B : Nat} {Γ : List (Ty S)} {t : Ty S}
    {g : Gen} {len req : Nat} {X : Env Γ → Nat} {e : Expr O Γ t}
    (hOK : GenOK w M enc B g len req X e) (hT : GenTouched w M enc B g len req X e) :
    GenOKT w M enc B g len req X e := by
  obtain ⟨hl, t₁, hb₁, ok₁⟩ := hOK
  obtain ⟨t₂, hb₂, ok₂⟩ := hT
  refine ⟨hl, fun ρ => max (t₁ ρ) (t₂ ρ), fun ρ => max_le (hb₁ ρ) (hb₂ ρ), ?_⟩
  intro p offs dst room o hr hblk
  exact ⟨ExprOK.mono_time (ok₁ p offs dst room o hr hblk) (fun _ => le_max_left _ _),
    ExprTouched.mono_time (ok₂ p offs dst room o hr hblk) (fun _ => le_max_right _ _)⟩

/-! ### Generic `ExprTouched` / `GenTouched` template builders (leaf, unary, binary, ternary) -/

section ExprTemplates

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}

/-- **Leaf `ExprTouched`** from a general `BlockTouched` finisher. -/
theorem ExprTouched.leaf {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (offs : Slots)
    (dst room o k tk : Nat) {p : RAMProgram numRegs}
    (hfin : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      BlockTouched (spec := spec) w M p o k
        (fun c => FramePre w enc ρ offs hb dst room tk c ∧ exprFitsW w enc e ρ)
        (fun c => c.data.regs regHp + tk)) :
    ExprTouched w M enc p o k e offs dst room (fun _ => tk) :=
  fun ρ hb _ _ _ _ => hfin ρ hb

/-- **Leaf `ExprTouched`** for a simple straight-line finisher `fin` (NO `SafeAll` needed!). -/
theorem ExprTouched.leaf_simple {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (offs : Slots)
    (dst room o tk : Nat) {p : RAMProgram numRegs} (fin : List (RAMInstr numRegs))
    (hfin : BlockAt p o fin) (hsimp : isSimpleAll fin = true)
    (htch : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room tk c → exprFitsW w enc e ρ →
      InstrsTouchedBelow (c.data.regs regHp + tk) fin c) :
    ExprTouched w M enc p o fin.length e offs dst room (fun _ => tk) := by
  intro ρ hb ι spec _ _
  exact simple_blockTouched fin hfin hsimp (fun c _ hc => htch ρ hb c hc.1 hc.2)

/-- **Unary `ExprTouched`**: child `a` into `dst + 1`, then a `BlockExitsTouched` finisher of
length `k` and time/heap budget `tk ρ`. Reuses `hA : ExprOK` as a black box. -/
theorem ExprTouched.unary {Γ : List (Ty S)} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (offs : Slots) (dst room o la k : Nat) (tA tk : Env Γ → Nat) {p : RAMProgram numRegs}
    (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hfin : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      BlockExitsTouched (spec := spec) w M p (o + la) k
        (fun c => FramePre w enc ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))))
        (fun c => c.data.regs regHp + tk ρ)) :
    ExprTouched w M enc p o (la + k) e offs dst room (fun ρ => tA ρ + tk ρ) := by
  intro ρ hb ι spec _ _
  obtain ⟨gA, hSA⟩ := hA ρ hb (spec := spec)
  have hPreA : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room (tA ρ + tk ρ) c ∧ exprFitsW w enc e ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tA ρ) c ∧ exprFitsW w enc a ρ := by
    intro c hc
    exact ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      hc.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      hfits ρ hc.2⟩
  have hSA' := hSA.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room (tA ρ + tk ρ) c ∧
      exprFitsW w enc e ρ))
    (fun c hc => ⟨hc.1, hPreA c hc.2⟩) (fun _ _ _ h => h) le_rfl
  have hTA' := (hTA ρ hb (spec := spec)).mono (fun c _ hc => hPreA c hc) (fun _ _ _ => le_rfl)
  refine (blockExitsTouched_seq_of_left hSA' hTA' (hfin ρ hb (spec := spec))
    (fun c _ _ => by dsimp only; omega) ?_).toBlockTouched
  rintro c c₁ _ ⟨hP, hE⟩ _ ⟨rfl, -, hdA⟩
  have hm := (Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega)
  have hP₁ : FramePre w enc ρ offs hb dst room (tk ρ) (gA c) :=
    FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega)
  have hhp : (gA c).data.regs regHp ≤ c.data.regs regHp + tA ρ := hdA.2.2.1
  exact ⟨⟨hP₁, hE, disc_repr hdA⟩, by dsimp only; omega⟩

/-- **Unary `ExprTouched` for a simple straight-line finisher `fin`** (NO `SafeAll` proof needed!). -/
theorem ExprTouched.unary_simple {Γ : List (Ty S)} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (offs : Slots) (dst room o la : Nat) (tA tk : Env Γ → Nat) {p : RAMProgram numRegs}
    (fin : List (RAMInstr numRegs)) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) fin) (hsimp : isSimpleAll fin = true)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (htch : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (tk ρ) c → exprFitsW w enc e ρ →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      InstrsTouchedBelow (c.data.regs regHp + tk ρ) fin c) :
    ExprTouched w M enc p o (la + fin.length) e offs dst room (fun ρ => tA ρ + tk ρ) :=
  ExprTouched.unary e a offs dst room o la fin.length tA tk hroom hA hTA hfits
    fun ρ hb _ _ _ _ =>
      simple_blockExitsTouched fin hfin hsimp (fun c _ hc => htch ρ hb c hc.1 hc.2.1 hc.2.2)

/-- **Binary `ExprTouched`**: child `a` into `dst + 1`, child `b` into `dst + 2`, then a
`BlockExitsTouched` finisher of length `k` and budget `tk ρ`. Reuses `hA, hB : ExprOK` black-box. -/
theorem ExprTouched.binary {Γ : List (Ty S)} {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (b : Expr O Γ tb) (offs : Slots) (dst room o la lb k : Nat) (tA tB tk : Env Γ → Nat)
    {p : RAMProgram numRegs} (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ)
    (hfin : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      BlockExitsTouched (spec := spec) w M p (o + la + lb) k
        (fun c => FramePre w enc ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 2))))
        (fun c => c.data.regs regHp + tk ρ)) :
    ExprTouched w M enc p o (la + lb + k) e offs dst room (fun ρ => tA ρ + tB ρ + tk ρ) := by
  intro ρ hb ι spec _ _
  obtain ⟨gA, hSA⟩ := hA ρ hb (spec := spec)
  obtain ⟨gB, hSB⟩ := hB ρ hb (spec := spec)
  have hPreA : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tk ρ) c ∧ exprFitsW w enc e ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tA ρ) c ∧ exprFitsW w enc a ρ := by
    intro c hc
    exact ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      hc.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (hfits ρ hc.2).1⟩
  have hSA' := hSA.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tk ρ) c ∧
      exprFitsW w enc e ρ))
    (fun c hc => ⟨hc.1, hPreA c hc.2⟩) (fun _ _ _ h => h) le_rfl
  have hTA' := (hTA ρ hb (spec := spec)).mono (fun c _ hc => hPreA c hc) (fun _ _ _ => le_rfl)
  let PreMid := fun c₁ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (tB ρ + tk ρ) c₁ ∧
    exprFitsW w enc e ρ ∧
    Repr w enc hb (c₁.data.regs regHp) c₁.data.mem ta (a.eval ρ)
      (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))
  have hPreB : ∀ c₁ : RAMCfg numRegs, PreMid c₁ →
      FramePre w enc ρ offs hb (dst + 2) (room - 2) (tB ρ) c₁ ∧ exprFitsW w enc b ρ := by
    intro c₁ hc₁
    exact ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 2) (room' := room - 2)
      hc₁.1 (Mid.refl dst room c₁) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (hfits ρ hc₁.2.1).2⟩
  have hSB' := hSB.mono (Pre' := fun c₁ => c₁.pc = o + la ∧ PreMid c₁)
    (fun c₁ hc₁ => ⟨hc₁.1, hPreB c₁ hc₁.2⟩) (fun _ _ _ h => h) le_rfl
  have hTB' := (hTB ρ hb (spec := spec)).mono (fun c₁ _ hc₁ => hPreB c₁ hc₁) (fun _ _ _ => le_rfl)
  have hfin' : BlockExitsTouched (spec := spec) w M p ((o + la) + lb) k
      (fun c => FramePre w enc ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
          (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
          (c.data.mem (c.data.regs regFp + (dst + 2))))
      (fun c => c.data.regs regHp + tk ρ) := by
    simpa [Nat.add_assoc] using hfin ρ hb (spec := spec)
  have hBF : BlockExitsTouched (spec := spec) w M p (o + la) (lb + k) PreMid
      (fun c₁ => c₁.data.regs regHp + (tB ρ + tk ρ)) := by
    refine blockExitsTouched_seq_of_left hSB' hTB' hfin'
      (fun _ _ _ => by omega) ?_
    rintro c₁ c₂ _ ⟨hP₁, hE, hRa⟩ _ ⟨rfl, -, hdB⟩
    have hmB := Mid.ofDisc hdB
    have hmB' := hmB.widen (dst := dst) (room := room) (by omega) (by omega)
    have hP₂ : FramePre w enc ρ offs hb dst room (tk ρ) (gB c₁) :=
      FramePre.mono_head (pre_of_mid hP₁ hmB' (by omega) le_rfl le_rfl) (by omega)
    have hP₁_sub : FramePre w enc ρ offs hb (dst + 2) (room - 2) (tB ρ) c₁ := (hPreB c₁ ⟨hP₁, hE, hRa⟩).1
    have hRa₂ := repr_keep (by omega) hP₁_sub.2.2.2.1 hP₁_sub.2.2.2.2.1 hmB hRa
    have hhpB : (gB c₁).data.regs regHp ≤ c₁.data.regs regHp + tB ρ := hdB.2.2.1
    exact ⟨⟨hP₂, hE, hRa₂, disc_repr hdB⟩, by omega⟩
  have hAll : BlockExitsTouched (spec := spec) w M p o (la + (lb + k))
      (fun c => FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tk ρ) c ∧ exprFitsW w enc e ρ)
      (fun c => c.data.regs regHp + (tA ρ + tB ρ + tk ρ)) := by
    refine blockExitsTouched_seq_of_left hSA' hTA' hBF
      (fun _ _ _ => by omega) ?_
    rintro c c₁ _ ⟨hP, hE⟩ _ ⟨rfl, -, hdA⟩
    have hmA := (Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega)
    have hP₁ : FramePre w enc ρ offs hb dst room (tB ρ + tk ρ) (gA c) :=
      FramePre.mono_head (pre_of_mid hP hmA (by omega) le_rfl le_rfl) (by omega)
    have hhpA : (gA c).data.regs regHp ≤ c.data.regs regHp + tA ρ := hdA.2.2.1
    exact ⟨⟨hP₁, hE, disc_repr hdA⟩, by omega⟩
  simpa [Nat.add_assoc] using hAll.toBlockTouched

/-- **Binary `ExprTouched` for a simple straight-line finisher `fin`** (NO `SafeAll` needed!). -/
theorem ExprTouched.binary_simple {Γ : List (Ty S)} {t ta tb : Ty S} (e : Expr O Γ t)
    (a : Expr O Γ ta) (b : Expr O Γ tb) (offs : Slots) (dst room o la lb : Nat)
    (tA tB tk : Env Γ → Nat) {p : RAMProgram numRegs} (fin : List (RAMInstr numRegs))
    (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) fin) (hsimp : isSimpleAll fin = true)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ)
    (htch : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (tk ρ) c → exprFitsW w enc e ρ →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 2))) →
      InstrsTouchedBelow (c.data.regs regHp + tk ρ) fin c) :
    ExprTouched w M enc p o (la + lb + fin.length) e offs dst room
      (fun ρ => tA ρ + tB ρ + tk ρ) :=
  ExprTouched.binary e a b offs dst room o la lb fin.length tA tB tk hroom hA hTA hB hTB hfits
    fun ρ hb _ _ _ _ =>
      simple_blockExitsTouched fin hfin hsimp
        (fun c _ hc => htch ρ hb c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)

/-- **Ternary `ExprTouched`**: children `a, b, d` into `dst + 1, dst + 2, dst + 3`, then a
`BlockExitsTouched` finisher of length `k` and budget `tk ρ`. -/
theorem ExprTouched.ternary {Γ : List (Ty S)} {t ta tb td : Ty S} (e : Expr O Γ t)
    (a : Expr O Γ ta) (b : Expr O Γ tb) (d : Expr O Γ td) (offs : Slots)
    (dst room o la lb ld k : Nat) (tA tB tD tk : Env Γ → Nat) {p : RAMProgram numRegs}
    (hroom : 4 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hD : ExprOK w M enc p (o + la + lb) ld d offs (dst + 3) (room - 3) tD)
    (hTD : ExprTouched w M enc p (o + la + lb) ld d offs (dst + 3) (room - 3) tD)
    (hfits : ∀ ρ, exprFitsW w enc e ρ →
      exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ ∧ exprFitsW w enc d ρ)
    (hfin : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      BlockExitsTouched (spec := spec) w M p (o + la + lb + ld) k
        (fun c => FramePre w enc ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 2))) ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem td (d.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 3))))
        (fun c => c.data.regs regHp + tk ρ)) :
    ExprTouched w M enc p o (la + lb + ld + k) e offs dst room
      (fun ρ => tA ρ + tB ρ + tD ρ + tk ρ) := by
  intro ρ hb ι spec _ _
  obtain ⟨gA, hSA⟩ := hA ρ hb (spec := spec)
  obtain ⟨gB, hSB⟩ := hB ρ hb (spec := spec)
  obtain ⟨gD, hSD⟩ := hD ρ hb (spec := spec)
  have hPreA : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tD ρ + tk ρ) c ∧ exprFitsW w enc e ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tA ρ) c ∧ exprFitsW w enc a ρ :=
    fun c hc => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      hc.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (hfits ρ hc.2).1⟩
  have hSA' := hSA.mono
    (Pre' := fun c => c.pc = o ∧
      (FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tD ρ + tk ρ) c ∧ exprFitsW w enc e ρ))
    (fun c hc => ⟨hc.1, hPreA c hc.2⟩) (fun _ _ _ h => h) le_rfl
  have hTA' := (hTA ρ hb (spec := spec)).mono (fun c _ hc => hPreA c hc) (fun _ _ _ => le_rfl)
  let PM1 := fun c₁ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (tB ρ + tD ρ + tk ρ) c₁ ∧ exprFitsW w enc e ρ ∧
    Repr w enc hb (c₁.data.regs regHp) c₁.data.mem ta (a.eval ρ)
      (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))
  let PM2 := fun c₂ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (tD ρ + tk ρ) c₂ ∧ exprFitsW w enc e ρ ∧
    Repr w enc hb (c₂.data.regs regHp) c₂.data.mem ta (a.eval ρ)
      (c₂.data.mem (c₂.data.regs regFp + (dst + 1))) ∧
    Repr w enc hb (c₂.data.regs regHp) c₂.data.mem tb (b.eval ρ)
      (c₂.data.mem (c₂.data.regs regFp + (dst + 2)))
  have hPreD : ∀ c₂ : RAMCfg numRegs, PM2 c₂ →
      FramePre w enc ρ offs hb (dst + 3) (room - 3) (tD ρ) c₂ ∧ exprFitsW w enc d ρ :=
    fun c₂ hc₂ => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 3) (room' := room - 3)
      hc₂.1 (Mid.refl dst room c₂) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (hfits ρ hc₂.2.1).2.2⟩
  have hSD0 : BlockSpec (spec := spec) w M p (o + la + lb) ld PM2
      (fun c c' => c' = gD c ∧ c'.queries = c.queries ∧
        Computational.Proofs.WordRAM.Compile.Interface.FrameDiscipline w enc td hb (dst + 3)
          (room - 3) (tD ρ) c (d.eval ρ) c')
      (tD ρ) (fun c => pure (some (gD c))) :=
    hSD.mono (Pre' := fun c₂ => c₂.pc = o + la + lb ∧ PM2 c₂)
      (fun c₂ hc₂ => ⟨hc₂.1, hPreD c₂ hc₂.2⟩) (fun _ _ _ h => h) le_rfl
  have hTD0 : BlockTouched (spec := spec) w M p (o + la + lb) ld PM2
      (fun c₂ => c₂.data.regs regHp + tD ρ) :=
    (hTD ρ hb (spec := spec)).mono (fun c₂ _ hc₂ => hPreD c₂ hc₂) (fun _ _ _ => le_rfl)
  have hfin0 : BlockExitsTouched (spec := spec) w M p (o + la + lb + ld) k
      (fun c => FramePre w enc ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
          (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
          (c.data.mem (c.data.regs regFp + (dst + 2))) ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem td (d.eval ρ)
          (c.data.mem (c.data.regs regFp + (dst + 3))))
      (fun c => c.data.regs regHp + tk ρ) :=
    hfin ρ hb (spec := spec)
  have hDF : BlockExitsTouched (spec := spec) w M p (o + la + lb) (ld + k) PM2
      (fun c₂ => c₂.data.regs regHp + (tD ρ + tk ρ)) := by
    refine blockExitsTouched_seq_of_left hSD0 hTD0 hfin0
      (fun _ _ _ => by omega) ?_
    rintro c₂ c₃ _ ⟨hP₂, hE, hRa, hRb⟩ _ ⟨rfl, -, hdD⟩
    have hmD := Mid.ofDisc hdD
    have hmD' := hmD.widen (dst := dst) (room := room) (by omega) (by omega)
    have hP₃ : FramePre w enc ρ offs hb dst room (tk ρ) (gD c₂) :=
      FramePre.mono_head (pre_of_mid hP₂ hmD' (by omega) le_rfl le_rfl) (by omega)
    have hP₂_sub := (hPreD c₂ ⟨hP₂, hE, hRa, hRb⟩).1
    have hRa₃ := repr_keep (by omega) hP₂_sub.2.2.2.1 hP₂_sub.2.2.2.2.1 hmD hRa
    have hRb₃ := repr_keep (by omega) hP₂_sub.2.2.2.1 hP₂_sub.2.2.2.2.1 hmD hRb
    have hhpD : (gD c₂).data.regs regHp ≤ c₂.data.regs regHp + tD ρ := hdD.2.2.1
    exact ⟨⟨hP₃, hE, hRa₃, hRb₃, disc_repr hdD⟩, by omega⟩
  have hPreB : ∀ c₁ : RAMCfg numRegs, PM1 c₁ →
      FramePre w enc ρ offs hb (dst + 2) (room - 2) (tB ρ) c₁ ∧ exprFitsW w enc b ρ :=
    fun c₁ hc₁ => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 2) (room' := room - 2)
      hc₁.1 (Mid.refl dst room c₁) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (hfits ρ hc₁.2.1).2.1⟩
  have hSB' := hSB.mono (Pre' := fun c₁ => c₁.pc = o + la ∧ PM1 c₁)
    (fun c₁ hc₁ => ⟨hc₁.1, hPreB c₁ hc₁.2⟩) (fun _ _ _ h => h) le_rfl
  have hTB' := (hTB ρ hb (spec := spec)).mono (fun c₁ _ hc₁ => hPreB c₁ hc₁) (fun _ _ _ => le_rfl)
  have hBDF : BlockExitsTouched (spec := spec) w M p (o + la) (lb + (ld + k)) PM1
      (fun c₁ => c₁.data.regs regHp + (tB ρ + tD ρ + tk ρ)) := by
    refine blockExitsTouched_seq_of_left hSB' hTB' hDF
      (fun _ _ _ => by omega) ?_
    rintro c₁ c₂ _ ⟨hP₁, hE, hRa⟩ _ ⟨rfl, -, hdB⟩
    have hmB := Mid.ofDisc hdB
    have hmB' := hmB.widen (dst := dst) (room := room) (by omega) (by omega)
    have hP₂ : FramePre w enc ρ offs hb dst room (tD ρ + tk ρ) (gB c₁) :=
      FramePre.mono_head (pre_of_mid hP₁ hmB' (by omega) le_rfl le_rfl) (by omega)
    have hP₁_sub := (hPreB c₁ ⟨hP₁, hE, hRa⟩).1
    have hRa₂ := repr_keep (by omega) hP₁_sub.2.2.2.1 hP₁_sub.2.2.2.2.1 hmB hRa
    have hhpB : (gB c₁).data.regs regHp ≤ c₁.data.regs regHp + tB ρ := hdB.2.2.1
    exact ⟨⟨hP₂, hE, hRa₂, disc_repr hdB⟩, by omega⟩
  have hAll : BlockExitsTouched (spec := spec) w M p o (la + (lb + (ld + k)))
      (fun c => FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tD ρ + tk ρ) c ∧
        exprFitsW w enc e ρ)
      (fun c => c.data.regs regHp + (tA ρ + tB ρ + tD ρ + tk ρ)) := by
    refine blockExitsTouched_seq_of_left hSA' hTA' hBDF
      (fun _ _ _ => by omega) ?_
    rintro c c₁ _ ⟨hP, hE⟩ _ ⟨rfl, -, hdA⟩
    have hmA := (Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega)
    have hP₁ : FramePre w enc ρ offs hb dst room (tB ρ + tD ρ + tk ρ) (gA c) :=
      FramePre.mono_head (pre_of_mid hP hmA (by omega) le_rfl le_rfl) (by omega)
    have hhpA : (gA c).data.regs regHp ≤ c.data.regs regHp + tA ρ := hdA.2.2.1
    exact ⟨⟨hP₁, hE, disc_repr hdA⟩, by omega⟩
  simpa [Nat.add_assoc] using hAll.toBlockTouched

/-- **`GenTouched` for a leaf generator** `(fun offs dst _ => fin offs dst)`. -/
theorem genTouched_leaf {B : Nat} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (fin : Slots → Nat → List (RAMInstr numRegs)) (k tk : Nat) {X : Env Γ → Nat}
    (hk : ∀ ρ, tk ≤ B * e.cost + X ρ)
    (htch : ∀ (p : RAMProgram numRegs) offs dst room o, 1 ≤ room →
      BlockAt p o (fin offs dst) → ExprTouched w M enc p o k e offs dst room (fun _ => tk)) :
    GenTouched w M enc B (fun offs dst _ => fin offs dst) k 1 X e :=
  ⟨fun _ => tk, hk, htch⟩

/-- **`GenTouched` for a unary `codeUn ga la fin` generator** with variable extra time `Xfin`. -/
theorem genTouched_un {B : Nat} {Γ : List (Ty S)} {t ta : Ty S} (e : Expr O Γ t)
    (a : Expr O Γ ta) {ga : Gen} {la ra rfin : Nat} {Xa Xfin : Env Γ → Nat}
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) (k : Nat) (tk : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) (hrfin : 2 ≤ rfin)
    (hcost : ∀ ρ, B * a.cost + tk ρ ≤ B * e.cost + Xfin ρ)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hfin : ∀ (p : RAMProgram numRegs) offs dst room o, rfin ≤ room →
      BlockAt p (o + la) (fin offs dst (o + la)) →
      ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
        [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
        BlockExitsTouched (spec := spec) w M p (o + la) k
          (fun c => FramePre w enc ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧
            Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
              (c.data.mem (c.data.regs regFp + (dst + 1))))
          (fun c => c.data.regs regHp + tk ρ)) :
    GenTouched w M enc B (codeUn ga la fin) (la + k) (max rfin (ra + 1))
      (fun ρ => Xa ρ + Xfin ρ) e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun ρ => tA ρ + tk ρ,
    fun ρ => by have := hbA ρ; have := hcost ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeUn] at hblk
  have h1 := hblk.left
  have h2 := blockAt_cast (o + la) hblk.right (by rw [hlA])
  obtain ⟨hAok, hAT⟩ := okA p offs (dst + 1) (room - 1) o (by omega) h1
  exact ExprTouched.unary e a offs dst room o la k tA tk (by omega) hAok hAT hfits
    (hfin p offs dst room o (by omega) h2)

/-- **`GenTouched` for a simple straight-line unary `codeUn ga la fin` generator**. -/
theorem genTouched_un_simple {B : Nat} {Γ : List (Ty S)} {t ta : Ty S} (e : Expr O Γ t)
    (a : Expr O Γ ta) {ga : Gen} {la ra rfin : Nat} {Xa Xfin : Env Γ → Nat}
    (fin : Slots → Nat → List (RAMInstr numRegs)) (k : Nat) (tk : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) (hrfin : 2 ≤ rfin)
    (hlen : ∀ offs dst, (fin offs dst).length = k)
    (hsimp : ∀ offs dst, isSimpleAll (fin offs dst) = true)
    (hcost : ∀ ρ, B * a.cost + tk ρ ≤ B * e.cost + Xfin ρ)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (htch : ∀ offs dst room (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs), rfin ≤ room →
      FramePre w enc ρ offs hb dst room (tk ρ) c → exprFitsW w enc e ρ →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      InstrsTouchedBelow (c.data.regs regHp + tk ρ) (fin offs dst) c) :
    GenTouched w M enc B (codeUn ga la (fun offs dst _ => fin offs dst)) (la + k)
      (max rfin (ra + 1)) (fun ρ => Xa ρ + Xfin ρ) e :=
  genTouched_un e a (fun offs dst _ => fin offs dst) k tk hA hrfin hcost hfits
    fun _ offs dst room _ hrf hblk ρ hb _ _ _ _ =>
      hlen offs dst ▸ simple_blockExitsTouched (fin offs dst) hblk (hsimp offs dst)
        (fun c _ hc => htch offs dst room ρ hb c hrf hc.1 hc.2.1 hc.2.2)

/-- **`GenTouched` for a binary `codeBin ga gb la lb fin` generator**. -/
theorem genTouched_bin {B : Nat} {Γ : List (Ty S)} {t ta tb : Ty S} (e : Expr O Γ t)
    (a : Expr O Γ ta) (b : Expr O Γ tb) {ga gb : Gen} {la lb ra rb rfin : Nat}
    {Xa Xb Xfin : Env Γ → Nat}
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) (k : Nat) (tk : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b)
    (hrfin : 3 ≤ rfin)
    (hcost : ∀ ρ, B * a.cost + B * b.cost + tk ρ ≤ B * e.cost + Xfin ρ)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ)
    (hfin : ∀ (p : RAMProgram numRegs) offs dst room o, rfin ≤ room →
      BlockAt p (o + la + lb) (fin offs dst (o + la + lb)) →
      ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
        [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
        BlockExitsTouched (spec := spec) w M p (o + la + lb) k
          (fun c => FramePre w enc ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧
            Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
              (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
            Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
              (c.data.mem (c.data.regs regFp + (dst + 2))))
          (fun c => c.data.regs regHp + tk ρ)) :
    GenTouched w M enc B (codeBin ga gb la lb fin) (la + lb + k)
      (max rfin (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ + Xfin ρ) e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun ρ => tA ρ + tB ρ + tk ρ,
    fun ρ => by have := hbA ρ; have := hbB ρ; have := hcost ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeBin] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + la) hblk.left.right (by rw [hlA])
  have h3 := blockAt_cast (o + la + lb) hblk.right
    (by simp only [List.length_append, hlA, hlB]; omega)
  obtain ⟨hAok, hAT⟩ := okA p offs (dst + 1) (room - 1) o (by omega) h1
  obtain ⟨hBok, hBT⟩ := okB p offs (dst + 2) (room - 2) (o + la) (by omega) h2
  exact ExprTouched.binary e a b offs dst room o la lb k tA tB tk (by omega) hAok hAT hBok hBT
    hfits (hfin p offs dst room o (by omega) h3)

end ExprTemplates

/-! ### `InlineOp.OKT`, `InlineTbl.OKT`, `ExtOKT`, and `ExtOKOnT` -/

/-- Macro-free `GenOKT` correctness of a single `InlineOp` entry. -/
@[expose] def InlineOp.OKT {O : Ops S} {o : O.Op} (w : Nat)
    (enc : (b : S.Base) → S.den b → List Bool) (B : Nat) (io : InlineOp O o) : Prop :=
  ∀ (M : RAMMacros) {Γ : List (Ty S)} (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat),
    GenOKT w M enc B ga la ra Xa a →
    GenOKT w M enc B (io.code ga la) (io.len la) (io.req ra) (fun ρ => Xa ρ + io.x (a.eval ρ))
      (Expr.op o a)

theorem InlineOp.OKT.toOK {O : Ops S} {o : O.Op} {w B : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {io : InlineOp O o}
    (_h : InlineOp.OKT w enc B io) : True := trivial

/-- **Black-box upgrade for `InlineOp`**: combine an existing `io.OK w enc B` theorem with a
touched-only generator proof. -/
theorem InlineOp.OKT.of_OK {O : Ops S} {o : O.Op} {w B : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {io : InlineOp O o}
    (hOK : io.OK w enc B)
    (hT : ∀ (M : RAMMacros) {Γ : List (Ty S)} (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
      (Xa : Env Γ → Nat),
      GenOKT w M enc B ga la ra Xa a →
      GenTouched w M enc B (io.code ga la) (io.len la) (io.req ra)
        (fun ρ => Xa ρ + io.x (a.eval ρ)) (Expr.op o a)) :
    InlineOp.OKT w enc B io :=
  fun M _ a ga la ra Xa hA => GenOKT.of_genOK (hOK M a ga la ra Xa hA.toGenOK)
    (hT M a ga la ra Xa hA)

/-- Every entry in an `InlineTbl` satisfies `InlineOp.OKT`. -/
@[expose] def InlineTbl.OKT {O : Ops S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (B : Nat) (t : InlineTbl O) : Prop :=
  ∀ (o : O.Op) (io : InlineOp O o), t o = some io → InlineOp.OKT w enc B io

theorem InlineTbl.empty_OKT (O : Ops S) (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (B : Nat) : InlineTbl.OKT w enc B (fun _ => none : InlineTbl O) :=
  fun _ _ h => by cases h

theorem InlineTbl.orElse_OKT {O : Ops S} {w B : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t₁ t₂ : InlineTbl O} (h₁ : InlineTbl.OKT w enc B t₁) (h₂ : InlineTbl.OKT w enc B t₂) :
    InlineTbl.OKT w enc B (t₁.orElse t₂) := by
  intro o io h
  unfold InlineTbl.orElse at h
  cases h1 : t₁ o with
  | some io' =>
    rw [h1] at h; cases h
    exact h₁ o _ h1
  | none =>
    rw [h1] at h
    exact h₂ o io h

/-- `ExtOK` bundled with `ExprTouched` (`GenOKT` on every hole). -/
structure ExtOKT {O : Ops S} (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (B : Nat) (E : ExtCode O) : Prop where
  findB_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
    (lq rq : Nat) (Xq : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gq lq rq Xq q →
    GenOKT w M enc B (E.findB K gl ll gq lq) (E.findBLen K ll lq) (E.findBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q)
  anyB_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
    (lq rq : Nat) (Xq : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gq lq rq Xq q →
    GenOKT w M enc B (E.anyB K gl ll gq lq) (E.anyBLen K ll lq) (E.anyBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)
  mapB_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gf lf rf Xf f →
    GenOKT w M enc B (E.mapB K gl ll gf lf) (E.mapBLen K ll lf) (E.mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f)
  foldrB_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat)
    (Xf : Env (t :: u :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gz lz rz Xz z →
    GenOKT w M enc B gf lf rf Xf f →
    GenOKT w M enc B (E.foldrB K gl ll gz lz gf lf) (E.foldrBLen K ll lz lf)
      (E.foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f)
  op_ok : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat),
    GenOKT w M enc B ga la ra Xa a →
    GenOKT w M enc B (E.op o ga la) (E.opLen o la) (E.opReq o ra)
      (fun ρ => Xa ρ + E.opX o (a.eval ρ)) (Expr.op o a)

/-- Op-relativized `ExtOKT` (`op_ok` required only on ops satisfying `P`). -/
structure ExtOKOnT {O : Ops S} (P : O.Op → Prop) (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (B : Nat) (E : ExtCode O) : Prop where
  findB_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
    (lq rq : Nat) (Xq : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gq lq rq Xq q →
    GenOKT w M enc B (E.findB K gl ll gq lq) (E.findBLen K ll lq) (E.findBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q)
  anyB_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
    (lq rq : Nat) (Xq : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gq lq rq Xq q →
    GenOKT w M enc B (E.anyB K gl ll gq lq) (E.anyBLen K ll lq) (E.anyBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)
  mapB_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gf lf rf Xf f →
    GenOKT w M enc B (E.mapB K gl ll gf lf) (E.mapBLen K ll lf) (E.mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f)
  foldrB_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat)
    (Xf : Env (t :: u :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gz lz rz Xz z →
    GenOKT w M enc B gf lf rf Xf f →
    GenOKT w M enc B (E.foldrB K gl ll gz lz gf lf) (E.foldrBLen K ll lz lf)
      (E.foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f)
  op_ok : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat), P o →
    GenOKT w M enc B ga la ra Xa a →
    GenOKT w M enc B (E.op o ga la) (E.opLen o la) (E.opReq o ra)
      (fun ρ => Xa ρ + E.opX o (a.eval ρ)) (Expr.op o a)

theorem ExtOKT.toOn {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {B : Nat} {E : ExtCode O}
    (P : O.Op → Prop) (h : ExtOKT w M enc B E) : ExtOKOnT P w M enc B E where
  findB_ok := h.findB_ok
  anyB_ok := h.anyB_ok
  mapB_ok := h.mapB_ok
  foldrB_ok := h.foldrB_ok
  op_ok o a ga la ra Xa _ ha := h.op_ok o a ga la ra Xa ha

theorem extOKOnT_withInlineE {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {P : O.Op → Prop}
    (E : ExtCode O) (t : InlineTbl O)
    (hE : ExtOKOnT P w M enc B E) (ht : InlineTbl.OKT w enc B t) :
    ExtOKOnT (fun o => t.Covers o ∨ P o) w M enc B (withInlineE E t) where
  findB_ok := hE.findB_ok
  anyB_ok := hE.anyB_ok
  mapB_ok := hE.mapB_ok
  foldrB_ok := hE.foldrB_ok
  op_ok o a ga la ra Xa hP hA := by
    dsimp only [withInlineE]
    cases h : t o with
    | some io => exact ht o io h M a ga la ra Xa hA
    | none =>
      have hP' : P o := by
        rcases hP with hc | hp
        · exact absurd h hc
        · exact hp
      exact hE.op_ok o a ga la ra Xa hP' hA

theorem extOKOnT_withInlineE_covers {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (E : ExtCode O) (t : InlineTbl O)
    (hE : ExtOKOnT (fun _ => False) w M enc B E) (ht : InlineTbl.OKT w enc B t) :
    ExtOKOnT t.Covers w M enc B (withInlineE E t) := by
  have h := extOKOnT_withInlineE E t hE ht
  exact { findB_ok := h.findB_ok, anyB_ok := h.anyB_ok, mapB_ok := h.mapB_ok,
          foldrB_ok := h.foldrB_ok,
          op_ok := fun o a ga la ra Xa hc hA => h.op_ok o a ga la ra Xa (Or.inl hc) hA }

end ExprContracts

/-! ## 6. Computation touched contracts (`CompTouched`, `CompOKGT`, `GenOKCT`, `GenOKCFT`) -/

section CompContracts

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Computation block touched contract**: under `FramePre` with headroom `time ρ` and
`compFitsW w enc A cm ρ`, every non-faulting exit of `[o, o + len)` over `wireSpec I` touches only
addresses `< c.data.regs regHp + time ρ` (bad answers fault in `runIn` by `CompOKG`!). -/
@[expose] def CompTouched (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat)
    (cm : Comp O I Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat),
    BlockTouched (spec := wireSpec I) w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ)
      (fun c => c.data.regs regHp + time ρ)

/-- Bundled `CompOKG` + `CompTouched` sharing the same `time` witness. -/
@[expose] def CompOKGT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat)
    (cm : Comp O I Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  CompOKG w M enc A p o len cm offs dst room time ∧
  CompTouched w M enc A p o len cm offs dst room time

theorem CompTouched.mono_time {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {p : RAMProgram numRegs}
    {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t} {offs : Slots}
    {dst room : Nat} {time time' : Env Γ → Nat}
    (h : CompTouched w M enc A p o len cm offs dst room time) (ht : ∀ ρ, time ρ ≤ time' ρ) :
    CompTouched w M enc A p o len cm offs dst room time' := by
  intro ρ hb
  refine (h ρ hb).mono
    (fun c _ hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩)
    (fun c _ _ => by have := ht ρ; omega)

theorem CompOKGT.mono_time {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {p : RAMProgram numRegs}
    {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t} {offs : Slots}
    {dst room : Nat} {time time' : Env Γ → Nat}
    (h : CompOKGT w M enc A p o len cm offs dst room time) (ht : ∀ ρ, time ρ ≤ time' ρ) :
    CompOKGT w M enc A p o len cm offs dst room time' :=
  ⟨CompOKG.mono_time h.1 ht, CompTouched.mono_time h.2 ht⟩

theorem CompTouched_ret {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat}
    (e : Expr O Γ t) {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : ExprTouched w M enc p o len e offs dst room time) :
    CompTouched w M enc A p o len (Comp.ret e : Comp O I Γ t) offs dst room time :=
  fun ρ hb => h ρ hb (spec := wireSpec I)

theorem CompOKGT_ret {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat}
    (e : Expr O Γ t) {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : ExprOKT w M enc p o len e offs dst room time) :
    CompOKGT w M enc A p o len (Comp.ret e : Comp O I Γ t) offs dst room time :=
  ⟨CompOKG_ret e h.1, CompTouched_ret e h.2⟩

/-- Touched-only computation generator witness with arbitrary bound `F : Env Γ → Nat`. -/
@[expose] def GenCFTouched (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (F : Env Γ → Nat)
    (cm : Comp O I Γ t) : Prop :=
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompTouched w M enc A p o len cm offs dst room time

/-- **Bundled computation generator with arbitrary time bound `F`** (covers both static
`B * cm.cost + X ρ` and per-kind input-specialized `B * costAtS cm ρ + X ρ`). -/
@[expose] def GenOKCFT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (F : Env Γ → Nat)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKGT w M enc A p o len cm offs dst room time

/-- **Bundled computation generator** (`GenOKC` + `CompTouched` at a shared `time`). -/
abbrev GenOKCT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat)
    (X : Env Γ → Nat) (cm : Comp O I Γ t) : Prop :=
  GenOKCFT w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm

/-- Touched-only computation generator witness for `B * cm.cost + X ρ`. -/
abbrev GenCTouched (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat)
    (X : Env Γ → Nat) (cm : Comp O I Γ t) : Prop :=
  GenCFTouched w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm

theorem GenOKCFT.mono {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {F F' : Env Γ → Nat} {cm : Comp O I Γ t}
    (h : GenOKCFT w M enc A g len req F cm) (hF : ∀ ρ, F ρ ≤ F' ρ) :
    GenOKCFT w M enc A g len req F' cm := by
  obtain ⟨hl, time, hb, ok⟩ := h
  exact ⟨hl, time, fun ρ => (hb ρ).trans (hF ρ), ok⟩

theorem GenOKCT.toGenOKC {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {X : Env Γ → Nat} {cm : Comp O I Γ t} (h : GenOKCT w M enc A B g len req X cm) :
    GenOKC w M enc A B g len req X cm := by
  obtain ⟨hl, time, hb, ok⟩ := h
  exact ⟨hl, time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).1⟩

theorem GenOKCT.toF {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {X : Env Γ → Nat} {cm : Comp O I Γ t} (h : GenOKCT w M enc A B g len req X cm) :
    GenOKCFT w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm := h

theorem GenOKCT.mono_X {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {X X' : Env Γ → Nat} {cm : Comp O I Γ t} (h : GenOKCT w M enc A B g len req X cm)
    (hX : ∀ ρ, X ρ ≤ X' ρ) : GenOKCT w M enc A B g len req X' cm :=
  GenOKCFT.mono h (fun ρ => by have := hX ρ; omega)

/-- **Black-box upgrade for `GenOKCF` (`F : Env Γ → Nat`)**: combine any existing `CompOKG`
generator witness with a `GenCFTouched` proof via `max time₁ time₂`. -/
theorem GenOKCFT.of_pair {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {F : Env Γ → Nat} {cm : Comp O I Γ t}
    (hlen : ∀ offs dst o, (g offs dst o).length = len)
    (hOK : ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
      ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
        BlockAt p o (g offs dst o) → CompOKG w M enc A p o len cm offs dst room time)
    (hT : GenCFTouched w M enc A g len req F cm) :
    GenOKCFT w M enc A g len req F cm := by
  obtain ⟨t₁, hb₁, ok₁⟩ := hOK
  obtain ⟨t₂, hb₂, ok₂⟩ := hT
  refine ⟨hlen, fun ρ => max (t₁ ρ) (t₂ ρ), fun ρ => max_le (hb₁ ρ) (hb₂ ρ), ?_⟩
  intro p offs dst room o hr hblk
  exact ⟨CompOKG.mono_time (ok₁ p offs dst room o hr hblk) (fun _ => le_max_left _ _),
    CompTouched.mono_time (ok₂ p offs dst room o hr hblk) (fun _ => le_max_right _ _)⟩

/-- **Black-box upgrade for `GenOKC`**: combine any existing `GenOKC` theorem with a `GenCTouched`
proof via `max time₁ time₂`. -/
theorem GenOKCT.of_genOKC {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {X : Env Γ → Nat} {cm : Comp O I Γ t}
    (hOK : GenOKC w M enc A B g len req X cm)
    (hT : GenCTouched w M enc A B g len req X cm) :
    GenOKCT w M enc A B g len req X cm :=
  GenOKCFT.of_pair hOK.1 hOK.2 hT

/-- `ExtOKC` bundled with `CompTouched` (`GenOKT` / `GenOKCT` on every hole). -/
structure ExtOKCT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (E : ExtCode O) (EC : ExtCodeC O I) : Prop where
  ite_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t) (gb : Gen)
    (lb rb : Nat) (Xb : Env Γ → Nat) (gc : Gen) (lc rc : Nat) (Xc : Env Γ → Nat) (gd : Gen)
    (ld rd : Nat) (Xd : Env Γ → Nat),
    GenOKT w M enc B gb lb rb Xb b → GenOKCT w M enc A B gc lc rc Xc c →
    GenOKCT w M enc A B gd ld rd Xd d →
    GenOKCT w M enc A B (EC.ite gb lb gc lc gd ld) (EC.iteLen lb lc ld) (EC.iteReq rb rc rd)
      (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ) (Comp.ite b c d)
  caseOpt_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gn : Gen) (ln rn : Nat)
    (Xn : Env Γ → Nat) (gs : Gen) (ls rs : Nat) (Xs : Env (t :: Γ) → Nat),
    GenOKT w M enc B ge le re Xe e → GenOKCT w M enc A B gn ln rn Xn n →
    GenOKCT w M enc A B gs ls rs Xs s →
    GenOKCT w M enc A B (EC.caseOpt ge le gn ln gs ls) (EC.caseOptLen le ln ls)
      (EC.caseOptReq re rn rs)
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Comp.caseOpt e n s)
  caseSum_ok : ∀ {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (ge : Gen) (le re : Nat)
    (Xe : Env Γ → Nat) (gl : Gen) (ll rl : Nat) (Xl : Env (t :: Γ) → Nat) (gr : Gen) (lr rr : Nat)
    (Xr : Env (u :: Γ) → Nat),
    GenOKT w M enc B ge le re Xe e → GenOKCT w M enc A B gl ll rl Xl l →
    GenOKCT w M enc A B gr lr rr Xr r →
    GenOKCT w M enc A B (EC.caseSum ge le gl ll gr lr) (EC.caseSumLen le ll lr)
      (EC.caseSumReq re rl rr)
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Comp.caseSum e l r)
  sample_ok : ∀ {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (ge : Gen)
    (le re : Nat) (Xe : Env Γ → Nat),
    GenOKT w M enc B ge le re Xe e →
    GenOKCT w M enc A B (EC.sample s ge le) (EC.sampleLen s le) (EC.sampleReq s re)
      (fun ρ => Xe ρ + EC.sampX s (e.eval ρ)) (Comp.sample s e)
  query_ok : ∀ {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (ge : Gen)
    (le re : Nat) (Xe : Env Γ → Nat),
    GenOKT w M enc B ge le re Xe e →
    GenOKCT w M enc A B (EC.query g ge le) (EC.queryLen g le) (EC.queryReq g re)
      (fun ρ => Xe ρ + EC.queryX g (e.eval ρ)) (Comp.query g e)
  iter_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gb : Gen)
    (lb rb : Nat) (Xb : Env (t :: Γ) → Nat) (Y : Env Γ → Nat),
    GenOKT w M enc B ge le re Xe e → GenOKCT w M enc A B gb lb rb Xb body →
    (∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      Xb (.cons a ρ) ≤ Y ρ) →
    GenOKCT w M enc A B (EC.iter n ge le gb lb) (EC.iterLen n le lb) (EC.iterReq n re rb)
      (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body)
  findM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gp : Gen)
    (lp rp : Nat) (Xp : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCT w M enc A B gp lp rp Xp p →
    GenOKCT w M enc A B (EC.findM K gl ll gp lp) (EC.findMLen K ll lp) (EC.findMReq K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.findM K l p)
  anyM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gp : Gen)
    (lp rp : Nat) (Xp : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCT w M enc A B gp lp rp Xp p →
    GenOKCT w M enc A B (EC.anyM K gl ll gp lp) (EC.anyMLen K ll lp) (EC.anyMReq K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.anyM K l p)
  mapM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCT w M enc A B gf lf rf Xf f →
    GenOKCT w M enc A B (EC.mapM K gl ll gf lf) (EC.mapMLen K ll lf) (EC.mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f)
  consumeFirstM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (gl : Gen) (ll rl : Nat)
    (Xl : Env Γ → Nat) (gp : Gen) (lp rp : Nat) (Xp : Env (t :: Γ) → Nat) (gm : Gen)
    (lm rm : Nat) (Xm : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCT w M enc A B gp lp rp Xp p →
    GenOKT w M enc B gm lm rm Xm mk →
    GenOKCT w M enc A B (EC.consumeFirstM K gl ll gp lp gm lm) (EC.consumeFirstMLen K ll lp lm)
      (EC.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk)
  foldM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat)
    (Xf : Env (t :: u :: Γ) → Nat) (Y : Env Γ → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gz lz rz Xz z →
    GenOKCT w M enc A B gf lf rf Xf f →
    (∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
        ((l.eval ρ).take k)), Xf (.cons x (.cons acc ρ)) ≤ Y ρ) →
    GenOKCT w M enc A B (EC.foldM K gl ll gz lz gf lf) (EC.foldMLen K ll lz lf)
      (EC.foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f)

end CompContracts

end Computational.Proofs.WordRAM.Compile.Touched.Basic
