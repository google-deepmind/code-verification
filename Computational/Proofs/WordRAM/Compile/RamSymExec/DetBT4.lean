/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import

/-!
# Unified 4-in-1 Deterministic Word-RAM Block Judgment (`DetBT4`)

Untrusted, proof-only, `std3`-axiom-clean foundation for native Word-RAM execution templates.

`DetBT4 w M p o blk N Pre g Q t B` bundles four previously separate proof obligations into a
single compositional judgment for a concrete instruction block `blk` placed at offset `o` in `p`:

1. **Functional & timing correctness** (`DetB`): deterministic execution to `g c` in `≤ t` steps
   establishing postcondition `Q c (g c)` and exit `pc = o + blk.length`;
2. **Touched-address bound** (`BlockExitsTouched` / `BlockTouched` / `TouchedBelow`): every newly
   touched memory address lies strictly below `B c`;
3. **Code-size field bound** (`SmallP N blk`): every non-register immediate / jump target / macro
   id in `blk` is `≤ N` (implying `wideSum N blk = 0` once `15 ≤ N`);
4. **Query-freeness** (`QFree blk`): `blk` contains no `query` instructions (automatically
   preserving `RAMCfg.queries`).

## Contents

* **§1.** Control-flow block constructors (`iteBlk`, `whileBlk`, `forBlk`) and `BlockAt` algebra.
* **§2.** Reflective `SmallP` (`maxField`, `maxFields`) and `QFree` (`qfreeCheck`) checkers.
* **§3.** `Fits`, `RAMData`, `Function.update`, `AgreeOn`, `Repr`, and `BlobAt` frame lemmas.
* **§4.** `DetBT4` and existential `DetBT4Ex` definitions, forgetful projections to `DetB`,
  `BlockExitsTouched`, `BlockTouched`, `SmallP`, `QFree`, `NoQ`, `queries`, and `wideSum`.
* **§5.** Compositional constructors: `detBT4_nil`, `detBT4_vac`, `detBT4_straight`,
  `detBT4_straight_reflective`, `detBT4_macro`, `detBT4_seq` (plus `seq3`/`seq4`), `detBT4_ite`
  (plus single-arm and empty-arm specializations), `detBT4_while` (general measure-decreasing
  while loop + functional specialization), `detBT4_for` (fixed-time, variable-time `detBT4_forV`,
  and iteration-dependent `detBT4_forK`), and parameterization (`detBT4_param*`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor packBits writeWords)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time goto_data goto_queries
  condHolds spec_branch macroRun macroOK macroCfg)
open Computational.Proofs.WordRAM.RamLib.Control (ite_spec jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll AgreeOn Repr_stable
  Repr_mono)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq det_vac
  det_ite_true det_ite_false det_loop det_macro loopG isQuery QFree NoQ noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopV det_loopK)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow BlockTouched BlockExitsTouched
  blockTouched_of_det blockExitsTouched_of_det touchedBelow_of_det macroCfg_touchedBelow)

/-! ## §1. Control-Flow Block Constructors and `BlockAt` Algebra -/

section ControlBlocks

variable {r : Nat}

/-- Structured `if cnd then blkT else blkE` block at offset `o`, matching `RamLib.Control.ite_spec`:
`branch cnd (o + le + 2) :: blkE ++ [jump (o + (le + 2 + lt))] ++ blkT`. -/
@[expose] def iteBlk (cnd : RAMCond r) (blkE blkT : List (RAMInstr r)) (o : Nat) :
    List (RAMInstr r) :=
  .branch cnd (o + blkE.length + 2) ::
    (blkE ++ (.jump (o + (blkE.length + 2 + blkT.length)) :: blkT))

/-- Structured `while ¬ cnd do body` block at offset `o`, matching `RamLib.Control.loop_spec`:
`branch cnd (o + lb + 2) :: body ++ [jump o]`. -/
@[expose] def whileBlk (cnd : RAMCond r) (body : List (RAMInstr r)) (o : Nat) :
    List (RAMInstr r) :=
  .branch cnd (o + body.length + 2) :: (body ++ [.jump o])

/-- Structured counted `for` loop block at offset `o` (same layout as `whileBlk`). -/
abbrev forBlk (cnd : RAMCond r) (body : List (RAMInstr r)) (o : Nat) :
    List (RAMInstr r) :=
  whileBlk cnd body o

@[simp] theorem iteBlk_length (cnd : RAMCond r) (blkE blkT : List (RAMInstr r)) (o : Nat) :
    (iteBlk cnd blkE blkT o).length = blkE.length + 2 + blkT.length := by
  simp only [iteBlk, List.length_cons, List.length_append]
  omega

@[simp] theorem whileBlk_length (cnd : RAMCond r) (body : List (RAMInstr r)) (o : Nat) :
    (whileBlk cnd body o).length = body.length + 2 := by
  simp only [whileBlk, List.length_cons, List.length_append, List.length_nil]

@[simp] theorem forBlk_length (cnd : RAMCond r) (body : List (RAMInstr r)) (o : Nat) :
    (forBlk cnd body o).length = body.length + 2 :=
  whileBlk_length cnd body o

variable {p : RAMProgram r}

theorem blockAt_nil (o : Nat) : BlockAt p o [] := by
  intro i hi; simp at hi

theorem blockAt_eq_off {o o' : Nat} {blk : List (RAMInstr r)}
    (h : BlockAt p o blk) (ho : o = o' := by omega) : BlockAt p o' blk :=
  ho ▸ h

theorem blockAt_eq_blk {o : Nat} {blk blk' : List (RAMInstr r)}
    (h : BlockAt p o blk) (heq : blk = blk') : BlockAt p o blk' :=
  heq ▸ h

theorem blockAt_split {o oB : Nat} {a b : List (RAMInstr r)}
    (h : BlockAt p o (a ++ b)) (ho : o + a.length = oB := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p oB b :=
  ⟨h.left, ho ▸ h.right⟩

theorem blockAt_split_eq {o oB : Nat} {a b full : List (RAMInstr r)}
    (h : BlockAt p o full) (heq : full = a ++ b)
    (ho : o + a.length = oB := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p oB b := by
  rw [heq] at h
  exact ⟨h.left, ho ▸ h.right⟩

theorem blockAt_split3 {o : Nat} {a b c : List (RAMInstr r)}
    (h : BlockAt p o (a ++ b ++ c)) :
    BlockAt p o a ∧ BlockAt p (o + a.length) b ∧ BlockAt p (o + a.length + b.length) c := by
  have hab := h.left
  have hc := h.right
  simp only [List.length_append] at hc
  exact ⟨hab.left, hab.right, by simpa [Nat.add_assoc] using hc⟩

theorem blockAt_split4 {o : Nat} {a b c d : List (RAMInstr r)}
    (h : BlockAt p o (a ++ b ++ c ++ d)) :
    BlockAt p o a ∧ BlockAt p (o + a.length) b ∧
      BlockAt p (o + a.length + b.length) c ∧
      BlockAt p (o + a.length + b.length + c.length) d := by
  obtain ⟨ha, hb, hc⟩ := blockAt_split3 h.left
  have hd := h.right
  simp only [List.length_append] at hd
  exact ⟨ha, hb, hc, by simpa [Nat.add_assoc] using hd⟩

theorem blockAt_cons {o : Nat} {i : RAMInstr r} {rest : List (RAMInstr r)}
    (h : BlockAt p o (i :: rest)) : p[o]? = some i ∧ BlockAt p (o + 1) rest := by
  have h' : BlockAt p o ([i] ++ rest) := h
  exact ⟨h'.left.singleton, h'.right⟩

theorem blockAt_join {o : Nat} {a b : List (RAMInstr r)}
    (ha : BlockAt p o a) (hb : BlockAt p (o + a.length) b) :
    BlockAt p o (a ++ b) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i < a.length
  · rw [List.getElem?_append_left h1]
    exact ha i h1
  · have h2 : i - a.length < b.length := by omega
    rw [List.getElem?_append_right (by omega),
      show o + i = o + a.length + (i - a.length) by omega]
    exact hb (i - a.length) h2

theorem blockAt_take {o : Nat} {l sub : List (RAMInstr r)}
    (h : BlockAt p o l) (hs : l.take sub.length = sub) : BlockAt p o sub := by
  intro i hi
  have hlen : sub.length ≤ l.length := by
    have := congrArg List.length hs
    simp only [List.length_take] at this
    omega
  rw [h i (by omega), ← hs, List.getElem?_take_of_lt hi]

theorem blockAt_sub {o k : Nat} {l sub : List (RAMInstr r)}
    (h : BlockAt p o l) (hs : (l.drop k).take sub.length = sub) : BlockAt p (o + k) sub := by
  intro i hi
  have hlen : sub.length ≤ l.length - k := by
    have := congrArg List.length hs
    simp only [List.length_take, List.length_drop] at this
    omega
  rw [Nat.add_assoc, h (k + i) (by omega), ← hs, List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem blockAt_iteBlk_parts {o : Nat} {cnd : RAMCond r} {blkE blkT : List (RAMInstr r)}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o)) :
    p[o]? = some (.branch cnd (o + blkE.length + 2)) ∧
      BlockAt p (o + 1) blkE ∧
      p[o + 1 + blkE.length]? = some (.jump (o + (blkE.length + 2 + blkT.length))) ∧
      BlockAt p (o + blkE.length + 2) blkT := by
  obtain ⟨hbr, hrest⟩ := blockAt_cons hb
  have hE : BlockAt p (o + 1) blkE := hrest.left
  have hJT : BlockAt p (o + 1 + blkE.length)
      (.jump (o + (blkE.length + 2 + blkT.length)) :: blkT) := hrest.right
  obtain ⟨hj, hT⟩ := blockAt_cons hJT
  refine ⟨hbr, hE, hj, blockAt_eq_off hT (by omega)⟩

theorem blockAt_whileBlk_parts {o : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    (hb : BlockAt p o (whileBlk cnd body o)) :
    p[o]? = some (.branch cnd (o + body.length + 2)) ∧
      BlockAt p (o + 1) body ∧
      p[o + 1 + body.length]? = some (.jump o) := by
  obtain ⟨hbr, hrest⟩ := blockAt_cons hb
  have hB : BlockAt p (o + 1) body := hrest.left
  have hj : p[o + 1 + body.length]? = some (.jump o) := hrest.right.singleton
  exact ⟨hbr, hB, hj⟩

theorem blockAt_forBlk_parts {o : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    (hb : BlockAt p o (forBlk cnd body o)) :
    p[o]? = some (.branch cnd (o + body.length + 2)) ∧
      BlockAt p (o + 1) body ∧
      p[o + 1 + body.length]? = some (.jump o) :=
  blockAt_whileBlk_parts hb

end ControlBlocks

/-! ## §2. Reflective `SmallP` and `QFree` Checkers & Structural Rules -/

section SmallPAndQFree

/-- Largest non-register immediate, jump target, or macro id in a single instruction. -/
@[expose] def maxField : RAMInstr numRegs → Nat
  | .const _ v => v
  | .jump t => t
  | .branch _ t => t
  | .macro m _ _ _ _ => m
  | _ => 0

/-- Largest non-register immediate, jump target, or macro id across a block. -/
@[expose] def maxFields : List (RAMInstr numRegs) → Nat
  | [] => 0
  | i :: xs => max (maxField i) (maxFields xs)

@[simp] theorem maxFields_nil : maxFields [] = 0 := rfl

@[simp] theorem maxFields_cons (i : RAMInstr numRegs) (xs : List (RAMInstr numRegs)) :
    maxFields (i :: xs) = max (maxField i) (maxFields xs) := rfl

@[simp] theorem maxFields_append (xs ys : List (RAMInstr numRegs)) :
    maxFields (xs ++ ys) = max (maxFields xs) (maxFields ys) := by
  induction xs with
  | nil => simp [maxFields]
  | cons i xs ih =>
    simp only [List.cons_append, maxFields_cons, ih, Nat.max_assoc]

theorem smallF_of_maxField_le {N : Nat} {i : RAMInstr numRegs} (h : maxField i ≤ N) :
    SmallF N i := by
  cases i <;> simp only [SmallF, maxField] at h ⊢ <;> trivial

theorem maxField_le_of_smallF {N : Nat} {i : RAMInstr numRegs} (h : SmallF N i) :
    maxField i ≤ N := by
  cases i <;> simp only [SmallF, maxField] at h ⊢ <;> omega

theorem smallP_of_maxFields_le {N : Nat} :
    ∀ {xs : List (RAMInstr numRegs)}, maxFields xs ≤ N → SmallP N xs
  | [], _ => trivial
  | i :: xs, h => by
    simp only [maxFields, Nat.max_le] at h
    exact ⟨smallF_of_maxField_le h.1, smallP_of_maxFields_le h.2⟩

theorem maxFields_le_of_smallP {N : Nat} :
    ∀ {xs : List (RAMInstr numRegs)}, SmallP N xs → maxFields xs ≤ N
  | [], _ => Nat.zero_le N
  | _ :: _, ⟨h1, h2⟩ =>
    Nat.max_le.mpr ⟨maxField_le_of_smallF h1, maxFields_le_of_smallP h2⟩

theorem smallP_iff_maxFields_le {N : Nat} {xs : List (RAMInstr numRegs)} :
    SmallP N xs ↔ maxFields xs ≤ N :=
  ⟨maxFields_le_of_smallP, smallP_of_maxFields_le⟩

theorem smallP_of_maxFields_trans {N K : Nat} {xs : List (RAMInstr numRegs)}
    (hK : maxFields xs ≤ K) (hKN : K ≤ N) : SmallP N xs :=
  smallP_of_maxFields_le (le_trans hK hKN)

theorem smallP_mono {N M : Nat} (hNM : N ≤ M) {xs : List (RAMInstr numRegs)}
    (h : SmallP N xs) : SmallP M xs :=
  smallP_of_maxFields_le (le_trans (maxFields_le_of_smallP h) hNM)

theorem smallP_nil {N : Nat} : SmallP N [] := trivial

theorem smallP_cons {N : Nat} {i : RAMInstr numRegs} {xs : List (RAMInstr numRegs)}
    (hi : SmallF N i) (hxs : SmallP N xs) : SmallP N (i :: xs) :=
  ⟨hi, hxs⟩

theorem smallP_iteBlk {N o : Nat} (cnd : RAMCond numRegs) {blkE blkT : List (RAMInstr numRegs)}
    (hE : SmallP N blkE) (hT : SmallP N blkT) (ho : o + (blkE.length + 2 + blkT.length) ≤ N) :
    SmallP N (iteBlk cnd blkE blkT o) := by
  simp only [iteBlk, SmallP, SmallF, smallP_append]
  exact ⟨by omega, hE, by omega, hT⟩

theorem smallP_whileBlk {N o : Nat} (cnd : RAMCond numRegs) {body : List (RAMInstr numRegs)}
    (hB : SmallP N body) (ho : o + (body.length + 2) ≤ N) :
    SmallP N (whileBlk cnd body o) := by
  simp only [whileBlk, SmallP, SmallF, smallP_append]
  exact ⟨by omega, hB, by omega, trivial⟩

theorem wideSum_eq_zero_of_maxFields_le {N : Nat} (hN : 15 ≤ N) {xs : List (RAMInstr numRegs)}
    (h : maxFields xs ≤ N) : wideSum N xs = 0 :=
  wideSum_of_smallP hN (smallP_of_maxFields_le h)

/-- Decidable Boolean recognizer for `QFree`. -/
@[expose] def qfreeCheck {r : Nat} : List (RAMInstr r) → Bool
  | [] => true
  | i :: xs => !isQuery i && qfreeCheck xs

@[simp] theorem qfreeCheck_nil {r : Nat} : qfreeCheck ([] : List (RAMInstr r)) = true := rfl

@[simp] theorem qfreeCheck_cons {r : Nat} (i : RAMInstr r) (xs : List (RAMInstr r)) :
    qfreeCheck (i :: xs) = (!isQuery i && qfreeCheck xs) := rfl

@[simp] theorem qfreeCheck_append {r : Nat} (xs ys : List (RAMInstr r)) :
    qfreeCheck (xs ++ ys) = (qfreeCheck xs && qfreeCheck ys) := by
  induction xs with
  | nil => simp [qfreeCheck]
  | cons i xs ih => simp only [List.cons_append, qfreeCheck_cons, ih, Bool.and_assoc]

theorem qfree_of_check {r : Nat} :
    ∀ {xs : List (RAMInstr r)}, qfreeCheck xs = true → QFree xs
  | [], _ => QFree.nil
  | i :: xs, h => by
    simp only [qfreeCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact QFree.cons h.1 (qfree_of_check h.2)

theorem check_of_qfree {r : Nat} :
    ∀ {xs : List (RAMInstr r)}, QFree xs → qfreeCheck xs = true
  | [], _ => rfl
  | i :: xs, h => by
    have h1 : isQuery i = false := h i (List.mem_cons_self ..)
    have h2 : QFree xs := fun j hj => h j (List.mem_cons_of_mem i hj)
    simp only [qfreeCheck, h1, Bool.not_false, Bool.true_and]
    exact check_of_qfree h2

theorem qfree_iff_check {r : Nat} {xs : List (RAMInstr r)} :
    QFree xs ↔ qfreeCheck xs = true :=
  ⟨check_of_qfree, qfree_of_check⟩

theorem isQuery_false_of_isSimple {r : Nat} {i : RAMInstr r} (h : isSimple i = true) :
    isQuery i = false := by
  cases i <;> simp [isSimple, isQuery] at h ⊢

theorem qfree_of_isSimpleAll {r : Nat} :
    ∀ {xs : List (RAMInstr r)}, isSimpleAll xs = true → QFree xs
  | [], _ => QFree.nil
  | i :: xs, h => by
    simp only [isSimpleAll, Bool.and_eq_true] at h
    exact QFree.cons (isQuery_false_of_isSimple h.1) (qfree_of_isSimpleAll h.2)

theorem qfree_iteBlk {r : Nat} (cnd : RAMCond r) {blkE blkT : List (RAMInstr r)} (o : Nat)
    (hE : QFree blkE) (hT : QFree blkT) : QFree (iteBlk cnd blkE blkT o) :=
  QFree.cons rfl (QFree.append hE (QFree.cons rfl hT))

theorem qfree_whileBlk {r : Nat} (cnd : RAMCond r) {body : List (RAMInstr r)} (o : Nat)
    (hB : QFree body) : QFree (whileBlk cnd body o) :=
  QFree.cons rfl (QFree.append hB (QFree.cons rfl QFree.nil))

theorem qfree_macro {r : Nat} (id : Nat) (ptr len out outLen : Fin r) :
    QFree [.macro id ptr len out outLen] :=
  QFree.cons rfl QFree.nil

end SmallPAndQFree

/-! ## §3. `Fits`, `RAMData`, `Function.update`, `AgreeOn`, `Repr`, and `BlobAt` Frame Helpers -/

section FrameHelpers

theorem fits_mono {w a b : Nat} (h : Fits w b) (hab : a ≤ b) : Fits w a :=
  Nat.lt_of_le_of_lt hab h

theorem fits_zero {w : Nat} : Fits w 0 := Nat.two_pow_pos w

theorem fits_one {w : Nat} (hw : 1 ≤ w) : Fits w 1 := by
  unfold Fits
  have h : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  omega

theorem fits_pow {w k c : Nat} (hw : k ≤ w) (hc : c < 2 ^ k) : Fits w c :=
  Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hw)

theorem fits64 {w c : Nat} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c :=
  fits_pow hw hc

theorem fits_two_pow_sub_one {w : Nat} : Fits w (2 ^ w - 1) :=
  Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos

theorem fits_sub {w a b : Nat} (h : Fits w a) : Fits w (a - b) :=
  fits_mono h (Nat.sub_le a b)

theorem fits_div {w a b : Nat} (h : Fits w a) : Fits w (a / b) :=
  fits_mono h (Nat.div_le_self a b)

theorem fits_mod {w a b : Nat} (h : Fits w a) : Fits w (a % b) :=
  fits_mono h (Nat.mod_le a b)

theorem fits_shiftRight {w a b : Nat} (h : Fits w a) : Fits w (a >>> b) :=
  fits_mono h (Nat.shiftRight_le a b)

theorem fits_and_left {w a b : Nat} (h : Fits w a) : Fits w (a &&& b) :=
  fits_mono h (Nat.and_le_left (n := a) (m := b))

theorem fits_and_right {w a b : Nat} (h : Fits w b) : Fits w (a &&& b) :=
  fits_mono h (Nat.and_le_right (n := a) (m := b))

theorem fits_or {w a b : Nat} (ha : Fits w a) (hb : Fits w b) : Fits w (a ||| b) :=
  Nat.or_lt_two_pow ha hb

theorem fits_xor {w a b : Nat} (ha : Fits w a) (hb : Fits w b) : Fits w (a ^^^ b) :=
  Nat.xor_lt_two_pow ha hb

theorem ramData_mk_regs {r : Nat} (regs : Fin r → Nat) (mem : Nat → Nat) :
    (RAMData.mk regs mem).regs = regs := rfl

theorem ramData_mk_mem {r : Nat} (regs : Fin r → Nat) (mem : Nat → Nat) :
    (RAMData.mk regs mem).mem = mem := rfl

theorem set_regs {r : Nat} (d : RAMData r) (i : Fin r) (v : Nat) :
    (d.set i v).regs = Function.update d.regs i v := rfl

theorem set_mem {r : Nat} (d : RAMData r) (i : Fin r) (v : Nat) :
    (d.set i v).mem = d.mem := rfl

theorem upd_self_eq {α : Type} [DecidableEq α] {β : Type} {f g : α → β} {a : α}
    {v w0 : β} (hg : g = Function.update f a v) (hv : v = w0) : g a = w0 := by
  rw [hg, Function.update_self, hv]

theorem upd_ne_eq {α : Type} [DecidableEq α] {β : Type} {f g : α → β} {a z : α}
    {v w0 : β} (hg : g = Function.update f a v) (hne : z ≠ a) (hz : f z = w0) :
    g z = w0 := by
  rw [hg, Function.update_of_ne hne, hz]

theorem upd_at_ne {β : Type} (f : Nat → β) (b : Nat) (v : β) (a : Nat)
    (h : a ≠ b := by omega) : Function.update f b v a = f a :=
  Function.update_of_ne h v f

theorem agreeOn_refl {lo hi : Nat} (m : Nat → Nat) : AgreeOn lo hi m m :=
  fun _ _ _ => rfl

theorem agreeOn_symm {lo hi : Nat} {m₁ m₂ : Nat → Nat} (h : AgreeOn lo hi m₁ m₂) :
    AgreeOn lo hi m₂ m₁ :=
  fun z h1 h2 => (h z h1 h2).symm

theorem agreeOn_trans {lo hi : Nat} {m₁ m₂ m₃ : Nat → Nat}
    (h12 : AgreeOn lo hi m₁ m₂) (h23 : AgreeOn lo hi m₂ m₃) : AgreeOn lo hi m₁ m₃ :=
  fun z h1 h2 => (h23 z h1 h2).trans (h12 z h1 h2)

theorem agreeOn_mono {lo lo' hi hi' : Nat} {m₁ m₂ : Nat → Nat}
    (h : AgreeOn lo hi m₁ m₂) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : AgreeOn lo' hi' m₁ m₂ :=
  fun z h1 h2 => h z (le_trans hlo h1) (lt_of_lt_of_le h2 hhi)

theorem agreeOn_upd_outside {lo hi a v : Nat} {m0 m m' : Nat → Nat}
    (hag : AgreeOn lo hi m0 m) (hm : m' = Function.update m a v)
    (hout : a < lo ∨ hi ≤ a) : AgreeOn lo hi m0 m' :=
  fun z hz1 hz2 => by rw [hm, Function.update_of_ne (by omega)]; exact hag z hz1 hz2

theorem agreeOn_of_mem_eq {lo hi : Nat} {m0 m m' : Nat → Nat}
    (hag : AgreeOn lo hi m0 m) (hm : m' = m) : AgreeOn lo hi m0 m' :=
  fun z hz1 hz2 => (congrFun hm z).trans (hag z hz1 hz2)

theorem agreeOn_of_keep {lo hi hp_cur : Nat} {m0 m m' : Nat → Nat}
    (hag : AgreeOn lo hi m0 m) (hle : hi ≤ hp_cur)
    (hkeep : ∀ z, z < hp_cur → m' z = m z) : AgreeOn lo hi m0 m' :=
  fun z hz1 hz2 => (hkeep z (lt_of_lt_of_le hz2 hle)).trans (hag z hz1 hz2)

theorem agreeOn_writeWords_outside {lo hi a : Nat} {ws : List Nat} {m0 m : Nat → Nat}
    (hag : AgreeOn lo hi m0 m) (hout : a + ws.length ≤ lo ∨ hi ≤ a) :
    AgreeOn lo hi m0 (writeWords m a ws) := by
  intro z hz1 hz2
  unfold writeWords
  have hnot : ¬ (a ≤ z ∧ z < a + ws.length) := by omega
  simp only [hnot, ite_false]
  exact hag z hz1 hz2

theorem repr_upd_outside {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur a v : Nat} {m m' : Nat → Nat} (hm : m' = Function.update m a v)
    (hout : a < hb ∨ hp_cur ≤ a) (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr w enc hb hp_cur m t val ptr) :
    Repr w enc hb hp_cur m' t val ptr :=
  Repr_stable w enc (fun z hz1 hz2 => by rw [hm, Function.update_of_ne (by omega)]) t val ptr hR

theorem repr_of_mem_eq {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur : Nat} {m m' : Nat → Nat} (hm : m' = m)
    (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr w enc hb hp_cur m t val ptr) :
    Repr w enc hb hp_cur m' t val ptr :=
  Repr_stable w enc (fun z _ _ => congrFun hm z : AgreeOn hb hp_cur m m') t val ptr hR

theorem repr_of_keep {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp hp' : Nat} {m m' : Nat → Nat} (hhp : hp ≤ hp')
    (hkeep : ∀ z, z < hp → m' z = m z)
    (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr w enc hb hp m t val ptr) :
    Repr w enc hb hp' m' t val ptr :=
  Repr_mono w enc m' hhp t val ptr
    (Repr_stable w enc (fun z _ hz2 => hkeep z hz2) t val ptr hR)

theorem repr_congr_val {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur : Nat} {m : Nat → Nat} (t : Ty S) {v1 v2 : t.denote} (hv : v1 = v2) (ptr : Nat)
    (hR : Repr w enc hb hp_cur m t v1 ptr) :
    Repr w enc hb hp_cur m t v2 ptr := by
  subst hv; exact hR

theorem repr_congr_ptr {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur : Nat} {m : Nat → Nat} (t : Ty S) (val : t.denote) {p1 p2 : Nat}
    (hp_eq : p1 = p2) (hR : Repr w enc hb hp_cur m t val p1) :
    Repr w enc hb hp_cur m t val p2 := by
  subst hp_eq; exact hR

theorem blobAt_stable {w hb hp ptr : Nat} {m m' : Nat → Nat} {bs : List Bool}
    (hag : AgreeOn hb hp m m') (hB : BlobAt w m hb hp ptr bs) :
    BlobAt w m' hb hp ptr bs := by
  obtain ⟨hlen, hlo, hhi, hunp⟩ := hB
  refine ⟨(hag ptr hlo (by omega)).trans hlen, hlo, hhi, ?_⟩
  have hfm :
      ((List.range (wordsFor w bs.length)).flatMap fun i =>
        _root_.MainSecurity.wordBits w (m' (ptr + 1 + i))) =
      ((List.range (wordsFor w bs.length)).flatMap fun i =>
        _root_.MainSecurity.wordBits w (m (ptr + 1 + i))) := by
    apply List.flatMap_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [hag (ptr + 1 + i) (by omega) (by omega)]
  calc
    _root_.MainSecurity.unpackWords w m' (ptr + 1) bs.length
      = _root_.MainSecurity.unpackWords w m (ptr + 1) bs.length := by
        unfold _root_.MainSecurity.unpackWords
        rw [hfm]
    _ = bs := hunp

theorem blobAt_mono {w hb hp hp' ptr : Nat} {m : Nat → Nat} {bs : List Bool}
    (hle : hp ≤ hp') (hB : BlobAt w m hb hp ptr bs) :
    BlobAt w m hb hp' ptr bs :=
  ⟨hB.1, hB.2.1, le_trans hB.2.2.1 hle, hB.2.2.2⟩

end FrameHelpers

/-! ## §4. The 4-in-1 Judgment `DetBT4`, Existential `DetBT4Ex`, and Forgetful Projections -/

section DetBT4Def

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

set_option linter.dupNamespace false in
/-- **4-in-1 deterministic Word-RAM block judgment**: bundles `BlockAt p o blk`, functional
deterministic execution `DetB` with `TouchedBelow (B c) c c'`, `SmallP N blk`, and `QFree blk`. -/
structure DetBT4 (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (blk : List (RAMInstr numRegs)) (N : Nat)
    (Pre : RAMCfg numRegs → Prop)
    (g : RAMCfg numRegs → RAMCfg numRegs)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (t : Nat) (B : RAMCfg numRegs → Nat) : Prop where
  /-- `blk` sits at offset `o` in the ambient program `p`. -/
  blockAt : BlockAt p o blk
  /-- Deterministic execution to `g c` in `≤ t` steps establishing `Q c (g c)` and
  `TouchedBelow (B c) c (g c)`. -/
  det : DetB (spec := spec) w M p o blk.length Pre g
    (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') t
  /-- Every non-register immediate / jump target / macro id in `blk` is `≤ N`. -/
  small : SmallP N blk
  /-- `blk` contains no `query` instructions. -/
  qfree : QFree blk

/-- Existential exit-function wrapper around `DetBT4` (useful for loops and parameterized blocks). -/
abbrev DetBT4Ex (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (blk : List (RAMInstr numRegs)) (N : Nat)
    (Pre : RAMCfg numRegs → Prop)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (t : Nat) (B : RAMCfg numRegs → Nat) : Prop :=
  ∃ g, DetBT4 (spec := spec) w M p o blk N Pre g Q t B

variable {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-! ### Forgetful Projections -/

set_option linter.dupNamespace false in
/-- Project `DetBT4` to plain `DetB`. -/
theorem DetBT4.toDetB {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    DetB (spec := spec) w M p o blk.length Pre g Q t :=
  h.det.mono' (fun _ hc => hc) (fun _ _ _ hq => hq.1) le_rfl

set_option linter.dupNamespace false in
/-- Project `DetBT4` to `BlockSpec`. -/
theorem DetBT4.toBlockSpec {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    BlockSpec (spec := spec) w M p o blk.length Pre
      (fun c c' => c' = g c ∧ Q c c') t (fun c => pure (some (g c))) :=
  h.toDetB

set_option linter.dupNamespace false in
/-- Extract `TouchedBelow (B c) c (g c)` at any entry configuration satisfying `Pre`. -/
theorem DetBT4.touched {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    {c : RAMCfg numRegs} (hpc : c.pc = o) (hc : Pre c) :
    TouchedBelow (B c) c (g c) :=
  (h.det.facts hpc hc).2.1.2

set_option linter.dupNamespace false in
/-- Project `DetBT4` to model-free `BlockExitsTouched`. -/
theorem DetBT4.toBlockExitsTouched {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    BlockExitsTouched (spec := spec) w M p o blk.length Pre B :=
  blockExitsTouched_of_det h.det (fun _ hpc hc => h.touched hpc hc)

set_option linter.dupNamespace false in
/-- Project `DetBT4` to model-free `BlockTouched`. -/
theorem DetBT4.toBlockTouched {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    BlockTouched (spec := spec) w M p o blk.length Pre B :=
  blockTouched_of_det h.det (fun _ hpc hc => h.touched hpc hc)

set_option linter.dupNamespace false in
/-- Project `DetBT4` to `SmallP N blk`. -/
theorem DetBT4.toSmallP {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    SmallP N blk :=
  h.small

set_option linter.dupNamespace false in
/-- Project `DetBT4` to `QFree blk`. -/
theorem DetBT4.toQFree {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    QFree blk :=
  h.qfree

set_option linter.dupNamespace false in
/-- Project `DetBT4` to region query-freeness `NoQ p o (o + blk.length)`. -/
theorem DetBT4.toNoQ {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    NoQ p o (o + blk.length) :=
  noQ_of_block h.blockAt h.qfree

set_option linter.dupNamespace false in
/-- Every `DetBT4` block preserves `RAMCfg.queries` automatically. -/
theorem DetBT4.queries {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    {c : RAMCfg numRegs} (hpc : c.pc = o) (hc : Pre c) :
    (g c).queries = c.queries :=
  h.det.queries h.toNoQ hpc hc

set_option linter.dupNamespace false in
/-- All five exit guarantees of a `DetBT4` block at once. -/
theorem DetBT4.facts {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    {c : RAMCfg numRegs} (hpc : c.pc = o) (hc : Pre c) :
    (g c).pc = o + blk.length ∧ Q c (g c) ∧ TouchedBelow (B c) c (g c) ∧
      (g c).time ≤ c.time + t ∧ (g c).queries = c.queries := by
  obtain ⟨hpc', ⟨hq, htch⟩, htime⟩ := h.det.facts hpc hc
  exact ⟨hpc', hq, htch, htime, h.queries hpc hc⟩

set_option linter.dupNamespace false in
/-- Wide-field sum of any `DetBT4` block vanishes once `15 ≤ N`. -/
theorem DetBT4.wideSum_eq_zero {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) (hN : 15 ≤ N) :
    wideSum N blk = 0 :=
  wideSum_of_smallP hN h.small

set_option linter.dupNamespace false in
/-- Lift `DetBT4` to existential `DetBT4Ex`. -/
theorem DetBT4.toEx {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B :=
  ⟨g, h⟩

theorem DetBT4Ex.toDetB {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    ∃ g, DetB (spec := spec) w M p o blk.length Pre g Q t :=
  let ⟨g, hg⟩ := h; ⟨g, hg.toDetB⟩

theorem DetBT4Ex.toBlockExitsTouched {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    BlockExitsTouched (spec := spec) w M p o blk.length Pre B :=
  let ⟨_, hg⟩ := h; hg.toBlockExitsTouched

theorem DetBT4Ex.toBlockTouched {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    BlockTouched (spec := spec) w M p o blk.length Pre B :=
  let ⟨_, hg⟩ := h; hg.toBlockTouched

theorem DetBT4Ex.toSmallP {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    SmallP N blk :=
  let ⟨_, hg⟩ := h; hg.small

theorem DetBT4Ex.toQFree {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    QFree blk :=
  let ⟨_, hg⟩ := h; hg.qfree

theorem DetBT4Ex.toNoQ {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    NoQ p o (o + blk.length) :=
  let ⟨_, hg⟩ := h; hg.toNoQ

/-! ### Structural Transformations & Black-Box Upgrades -/

set_option linter.dupNamespace false in
/-- Full consequence rule for `DetBT4`. -/
theorem DetBT4.mono {o N N' t t' : Nat} {blk : List (RAMInstr numRegs)}
    {Pre Pre' : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q Q' : RAMCfg numRegs → RAMCfg numRegs → Prop} {B B' : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (ht : t ≤ t')
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c)
    (hN : N ≤ N') :
    DetBT4 (spec := spec) w M p o blk N' Pre' g Q' t' B' where
  blockAt := h.blockAt
  det := h.det.mono' hPre
    (fun c hpc hc ⟨hq, htb⟩ => ⟨hQ c hpc hc hq, htb.mono (hB c hpc hc)⟩) ht
  small := smallP_mono hN h.small
  qfree := h.qfree

set_option linter.dupNamespace false in
/-- Strengthen `Pre`, weaken `Q`, and raise `t` while keeping `N` and `B` fixed. -/
theorem DetBT4.mono' {o N t t' : Nat} {blk : List (RAMInstr numRegs)}
    {Pre Pre' : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q Q' : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (ht : t ≤ t') :
    DetBT4 (spec := spec) w M p o blk N Pre' g Q' t' B :=
  h.mono hPre hQ ht (fun _ _ _ => le_rfl) le_rfl

set_option linter.dupNamespace false in
/-- Raise the code-size field bound `N ≤ N'`. -/
theorem DetBT4.mono_N {o N N' t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) (hN : N ≤ N') :
    DetBT4 (spec := spec) w M p o blk N' Pre g Q t B :=
  h.mono (fun _ hc => hc) (fun _ _ _ hq => hq) le_rfl (fun _ _ _ => le_rfl) hN

set_option linter.dupNamespace false in
/-- Raise the time bound `t ≤ t'`. -/
theorem DetBT4.mono_t {o N t t' : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) (ht : t ≤ t') :
    DetBT4 (spec := spec) w M p o blk N Pre g Q t' B :=
  h.mono (fun _ hc => hc) (fun _ _ _ hq => hq) ht (fun _ _ _ => le_rfl) le_rfl

set_option linter.dupNamespace false in
/-- Raise the touched-address ceiling `B c ≤ B' c`. -/
theorem DetBT4.mono_B {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B B' : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hB : ∀ c, c.pc = o → Pre c → B c ≤ B' c) :
    DetBT4 (spec := spec) w M p o blk N Pre g Q t B' :=
  h.mono (fun _ hc => hc) (fun _ _ _ hq => hq) le_rfl hB le_rfl

set_option linter.dupNamespace false in
/-- Replace the exit function by one agreeing on the precondition. -/
theorem DetBT4.congr_g {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g g' : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hg : ∀ c, c.pc = o → Pre c → g c = g' c) :
    DetBT4 (spec := spec) w M p o blk N Pre g' Q t B where
  blockAt := h.blockAt
  det := h.det.congr_g hg
  small := h.small
  qfree := h.qfree

set_option linter.dupNamespace false in
/-- Rewrite the block term along `blk = blk'`. -/
theorem DetBT4.eq_blk {o N t : Nat} {blk blk' : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) (heq : blk = blk') :
    DetBT4 (spec := spec) w M p o blk' N Pre g Q t B :=
  heq ▸ h

set_option linter.dupNamespace false in
/-- Transfer `DetBT4` to any other ambient program `p'` placing `blk` at the same offset `o`. -/
theorem DetBT4.transfer {p' : RAMProgram numRegs} {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hp' : BlockAt p' o blk) :
    DetBT4 (spec := spec) w M p' o blk N Pre g Q t B where
  blockAt := hp'
  det := BlockSpec.transfer h.det h.blockAt hp'
  small := h.small
  qfree := h.qfree

set_option linter.dupNamespace false in
/-- Embed `DetBT4` into `p₁ ++ blk ++ p₂`. -/
theorem DetBT4.embed {blk p₁ p₂ : RAMProgram numRegs} {N t : Nat}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p p₁.length blk N Pre g Q t B) :
    DetBT4 (spec := spec) w M (p₁ ++ blk ++ p₂) p₁.length blk N Pre g Q t B :=
  h.transfer (blockAt_append p₁ blk p₂)

/-- Consequence rule for existential `DetBT4Ex`. -/
theorem DetBT4Ex.mono {o N N' t t' : Nat} {blk : List (RAMInstr numRegs)}
    {Pre Pre' : RAMCfg numRegs → Prop}
    {Q Q' : RAMCfg numRegs → RAMCfg numRegs → Prop} {B B' : RAMCfg numRegs → Nat}
    (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c c', c.pc = o → Pre' c → Q c c' → Q' c c')
    (ht : t ≤ t')
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c)
    (hN : N ≤ N') :
    DetBT4Ex (spec := spec) w M p o blk N' Pre' Q' t' B' :=
  let ⟨g, hg⟩ := h
  ⟨g, hg.mono hPre (fun c hpc hc hq => hQ c (g c) hpc hc hq) ht hB hN⟩

theorem DetBT4Ex.eq_blk {o N t : Nat} {blk blk' : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B)
    (heq : blk = blk') :
    DetBT4Ex (spec := spec) w M p o blk' N Pre Q t B :=
  heq ▸ h

theorem DetBT4Ex.transfer {p' : RAMProgram numRegs} {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B)
    (hp' : BlockAt p' o blk) :
    DetBT4Ex (spec := spec) w M p' o blk N Pre Q t B :=
  let ⟨g, hg⟩ := h; ⟨g, hg.transfer hp'⟩

theorem DetBT4Ex.embed {blk p₁ p₂ : RAMProgram numRegs} {N t : Nat}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (h : DetBT4Ex (spec := spec) w M p p₁.length blk N Pre Q t B) :
    DetBT4Ex (spec := spec) w M (p₁ ++ blk ++ p₂) p₁.length blk N Pre Q t B :=
  h.transfer (blockAt_append p₁ blk p₂)

/-- Black-box upgrade: combine an existing `DetB` with `BlockTouched`, `SmallP`, and `QFree`. -/
theorem detBT4_of_detB {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o blk)
    (hD : DetB (spec := spec) w M p o blk.length Pre g Q t)
    (hT : BlockTouched (spec := spec) w M p o blk.length Pre B)
    (hS : SmallP N blk) (hQ : QFree blk) :
    DetBT4 (spec := spec) w M p o blk N Pre g Q t B where
  blockAt := hb
  det := hD.mono' (fun _ hc => hc)
    (fun _ hpc hc hq => ⟨hq, touchedBelow_of_det hD hT hpc hc⟩) le_rfl
  small := hS
  qfree := hQ

/-- Black-box upgrade: combine an existing `DetB` with direct `TouchedBelow`, `SmallP`, `QFree`. -/
theorem detBT4_of_detB_touched {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o blk)
    (hD : DetB (spec := spec) w M p o blk.length Pre g Q t)
    (hT : ∀ c, c.pc = o → Pre c → TouchedBelow (B c) c (g c))
    (hS : SmallP N blk) (hQ : QFree blk) :
    DetBT4 (spec := spec) w M p o blk N Pre g Q t B where
  blockAt := hb
  det := hD.mono' (fun _ hc => hc) (fun c hpc hc hq => ⟨hq, hT c hpc hc⟩) le_rfl
  small := hS
  qfree := hQ

end DetBT4Def

/-! ## §5. Compositional `DetBT4` Rules -/

section Combinators

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-! ### Empty, Vacuous, Straight-Line, and Macro Blocks -/

/-- Empty block `[]`: zero steps, identity exit function, arbitrary `N` and `B`. -/
theorem detBT4_nil (o N : Nat) (Pre : RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o [] N Pre id (fun c c' => c' = c) 0 B where
  blockAt := blockAt_nil o
  det := (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (blockAt_nil o)).mono'
    (fun _ _ => trivial) (fun c _ _ _ => ⟨rfl, TouchedBelow.refl (B c) c⟩) le_rfl
  small := trivial
  qfree := QFree.nil

/-- Vacuous precondition `False`: discharges unreachable branches. -/
theorem detBT4_vac (o N t : Nat) (blk : List (RAMInstr numRegs))
    (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (g : RAMCfg numRegs → RAMCfg numRegs)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o blk N (fun _ => False) g Q t B where
  blockAt := hb
  det := det_vac o blk.length t g _
  small := hS
  qfree := hQ

/-- Existential vacuous rule when `∀ c, Pre c → False`. -/
theorem detBT4Ex_vac {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (hF : ∀ c, Pre c → False) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B :=
  ⟨id, (detBT4_vac o N t blk hb hS hQ id Q B).mono' hF (fun _ _ hc _ => (hF _ hc).elim) le_rfl⟩

/-- Straight-line simple block `is`: discharges all 4 components from `SafeAll`,
`InstrsTouchedBelow`, `SmallP`, and `QFree`. -/
theorem detBT4_straight (is : List (RAMInstr numRegs)) (o N : Nat)
    {Pre : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is)
    (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c)
    (hS : SmallP N is) (hQ : QFree is) :
    DetBT4 (spec := spec) w M p o is N Pre (execs is) (fun _ _ => True) is.length B where
  blockAt := hb
  det := (det_straight (spec := spec) (w := w) (M := M) (p := p) is o hb).mono'
    hsafe (fun c _ hc _ => ⟨trivial, execs_touchedBelow (htch c hc)⟩) le_rfl
  small := hS
  qfree := hQ

/-- Reflective straight-line rule: uses `isSimpleAll is = true` (giving `QFree` automatically)
and `maxFields is ≤ N` (giving `SmallP` automatically). -/
theorem detBT4_straight_reflective (is : List (RAMInstr numRegs)) (o N : Nat)
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is)
    (hsim : isSimpleAll is = true)
    (hmax : maxFields is ≤ N)
    (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c)
    (hQ : ∀ c, c.pc = o → Pre c → Q c (execs is c)) :
    DetBT4 (spec := spec) w M p o is N Pre (execs is) Q is.length B :=
  (detBT4_straight is o N hb hsafe htch (smallP_of_maxFields_le hmax)
    (qfree_of_isSimpleAll hsim)).mono' (fun _ hc => hc) (fun c hpc hc _ => hQ c hpc hc) le_rfl

/-- Single deterministic `macro` instruction `[.macro id ptr len out outLen]`. -/
theorem detBT4_macro {o N : Nat} (id : Nat) (ptr len out outLen : Fin numRegs)
    (hb : BlockAt p o [.macro id ptr len out outLen]) (t : Nat) (ht : 1 ≤ t)
    (hid : id ≤ N) {Pre : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (outBits : RAMCfg numRegs → List Bool)
    (hfit : ∀ c, Pre c → Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hrun : ∀ c, Pre c → macroRun (spec := spec) w M c ptr len id = pure (some (outBits c)))
    (hok : ∀ c, Pre c → macroOK w c out (outBits c))
    (htime : ∀ c, Pre c →
      1 + M.cost id + wordsFor w (c.data.regs len) + (packBits w (outBits c)).length ≤ t)
    (hptrB : ∀ c, Pre c →
      wordsFor w (c.data.regs len) = 0 ∨ c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B c)
    (houtB : ∀ c, Pre c →
      (packBits w (outBits c)).length = 0 ∨
        c.data.regs out + (packBits w (outBits c)).length ≤ B c) :
    DetBT4 (spec := spec) w M p o [.macro id ptr len out outLen] N Pre
      (fun c => macroCfg w M c ptr len out outLen id (outBits c)) (fun _ _ => True) t B where
  blockAt := hb
  det := (det_macro (spec := spec) (w := w) (M := M) (p := p) id ptr len out outLen
    hb.singleton t ht outBits hfit hrun hok htime).mono'
    (fun _ hc => hc)
    (fun c _ hc _ => ⟨trivial, macroCfg_touchedBelow (hptrB c hc) (houtB c hc)⟩) le_rfl
  small := ⟨hid, trivial⟩
  qfree := qfree_macro id ptr len out outLen

/-! ### Sequential Composition (`detBT4_seq`, `seq3`, `seq4`) -/

/-- **Sequential composition** of adjacent `DetBT4` blocks `blkA` and `blkB` into `blkA ++ blkB`. -/
theorem detBT4_seq {o N tA tB : Nat} {blkA blkB : List (RAMInstr numRegs)}
    {PreA PreB : RAMCfg numRegs → Prop}
    {gA gB : RAMCfg numRegs → RAMCfg numRegs}
    {QA QB : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BA BB B : RAMCfg numRegs → Nat}
    (hA : DetBT4 (spec := spec) w M p o blkA N PreA gA QA tA BA)
    (hB : DetBT4 (spec := spec) w M p (o + blkA.length) blkB N PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c) :
    DetBT4 (spec := spec) w M p o (blkA ++ blkB) N PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) B where
  blockAt := blockAt_join hA.blockAt hB.blockAt
  det := by
    have hseq := det_seq hA.det hB.det (fun c hpc hc hq => hmid c hpc hc hq.1)
    rw [List.length_append]
    refine hseq.mono' (fun _ hc => hc) (fun c hpc hc h => ?_) le_rfl
    obtain ⟨⟨hqa, hta⟩, ⟨hqb, htb⟩⟩ := h
    refine ⟨⟨hqa, hqb⟩, ?_⟩
    exact (hta.mono (hBA c hpc hc)).trans (htb.mono (hBB c hpc hc hqa))
  small := smallP_append.mpr ⟨hA.small, hB.small⟩
  qfree := QFree.append hA.qfree hB.qfree

/-- Sequential composition with a unified exit bound `B` and relational postcondition `Q`. -/
theorem detBT4_seq_post {o N tA tB t : Nat} {blkA blkB : List (RAMInstr numRegs)}
    {PreA PreB : RAMCfg numRegs → Prop}
    {gA gB : RAMCfg numRegs → RAMCfg numRegs}
    {QA QB Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BA BB B : RAMCfg numRegs → Nat}
    (hA : DetBT4 (spec := spec) w M p o blkA N PreA gA QA tA BA)
    (hB : DetBT4 (spec := spec) w M p (o + blkA.length) blkB N PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c)
    (hQ : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) → Q c (gB (gA c)))
    (ht : tA + tB ≤ t := by omega) :
    DetBT4 (spec := spec) w M p o (blkA ++ blkB) N PreA (fun c => gB (gA c)) Q t B :=
  (detBT4_seq hA hB hmid hBA hBB).mono' (fun _ hc => hc)
    (fun c hpc hc ⟨hqa, hqb⟩ => hQ c hpc hc hqa hqb) ht

/-- Existential sequential composition with `Mid` invariant and explicit offset/time checks. -/
theorem detBT4Ex_seq {o oB N tA tB t : Nat} {blkA blkB : List (RAMInstr numRegs)}
    {Pre Mid Post : RAMCfg numRegs → Prop} {BA BB B : RAMCfg numRegs → Nat}
    (hA : DetBT4Ex (spec := spec) w M p o blkA N Pre (fun _ c' => Mid c') tA BA)
    (hB : DetBT4Ex (spec := spec) w M p oB blkB N Mid (fun _ c'' => Post c'') tB BB)
    (ho : o + blkA.length = oB := by simp; try omega)
    (hBA : ∀ c, c.pc = o → Pre c → BA c ≤ B c)
    (hBB : ∀ c c', c.pc = o → Pre c → Mid c' → BB c' ≤ B c)
    (ht : tA + tB ≤ t := by omega) :
    DetBT4Ex (spec := spec) w M p o (blkA ++ blkB) N Pre (fun _ c'' => Post c'') t B := by
  subst ho
  obtain ⟨gA, hgA⟩ := hA
  obtain ⟨gB, hgB⟩ := hB
  exact ⟨_, (detBT4_seq hgA hgB (fun _ _ _ hm => hm) hBA
    (fun c hpc hc hm => hBB c (gA c) hpc hc hm)).mono'
    (fun _ hc => hc) (fun _ _ _ h => h.2) ht⟩

/-- Three-stage sequential composition `blkA ++ blkB ++ blkC`. -/
theorem detBT4_seq3 {o N tA tB tC : Nat} {blkA blkB blkC : List (RAMInstr numRegs)}
    {PreA PreB PreC : RAMCfg numRegs → Prop}
    {gA gB gC : RAMCfg numRegs → RAMCfg numRegs}
    {QA QB QC : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BA BB BC B : RAMCfg numRegs → Nat}
    (hA : DetBT4 (spec := spec) w M p o blkA N PreA gA QA tA BA)
    (hB : DetBT4 (spec := spec) w M p (o + blkA.length) blkB N PreB gB QB tB BB)
    (hC : DetBT4 (spec := spec) w M p (o + blkA.length + blkB.length) blkC N PreC gC QC tC BC)
    (hAB : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBC : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) → PreC (gB (gA c)))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c)
    (hBCt : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) →
      BC (gB (gA c)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (blkA ++ blkB ++ blkC) N PreA (fun c => gC (gB (gA c)))
      (fun c c''' => (QA c (gA c) ∧ QB (gA c) (gB (gA c))) ∧ QC (gB (gA c)) c''')
      (tA + tB + tC) B := by
  have hAB4 := detBT4_seq hA hB hAB hBA hBB
  have hC' : DetBT4 (spec := spec) w M p (o + (blkA ++ blkB).length) blkC N PreC gC QC tC BC := by
    simpa [List.length_append, Nat.add_assoc] using hC
  exact detBT4_seq hAB4 hC'
    (fun c hpc hc ⟨hqa, hqb⟩ => hBC c hpc hc hqa hqb)
    (fun _ _ _ => le_rfl)
    (fun c hpc hc ⟨hqa, hqb⟩ => hBCt c hpc hc hqa hqb)

/-- Four-stage sequential composition `blkA ++ blkB ++ blkC ++ blkD`. -/
theorem detBT4_seq4 {o N tA tB tC tD : Nat} {blkA blkB blkC blkD : List (RAMInstr numRegs)}
    {PreA PreB PreC PreD : RAMCfg numRegs → Prop}
    {gA gB gC gD : RAMCfg numRegs → RAMCfg numRegs}
    {QA QB QC QD : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BA BB BC BD B : RAMCfg numRegs → Nat}
    (hA : DetBT4 (spec := spec) w M p o blkA N PreA gA QA tA BA)
    (hB : DetBT4 (spec := spec) w M p (o + blkA.length) blkB N PreB gB QB tB BB)
    (hC : DetBT4 (spec := spec) w M p (o + blkA.length + blkB.length) blkC N PreC gC QC tC BC)
    (hD : DetBT4 (spec := spec) w M p (o + blkA.length + blkB.length + blkC.length) blkD N
      PreD gD QD tD BD)
    (hAB : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBC : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) → PreC (gB (gA c)))
    (hCD : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) →
      QC (gB (gA c)) (gC (gB (gA c))) → PreD (gC (gB (gA c))))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c)
    (hBCt : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) →
      BC (gB (gA c)) ≤ B c)
    (hBDt : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) →
      QC (gB (gA c)) (gC (gB (gA c))) → BD (gC (gB (gA c))) ≤ B c) :
    DetBT4 (spec := spec) w M p o (blkA ++ blkB ++ blkC ++ blkD) N PreA
      (fun c => gD (gC (gB (gA c))))
      (fun c c4 => ((QA c (gA c) ∧ QB (gA c) (gB (gA c))) ∧
        QC (gB (gA c)) (gC (gB (gA c)))) ∧ QD (gC (gB (gA c))) c4)
      (tA + tB + tC + tD) B := by
  have h3 := detBT4_seq3 hA hB hC hAB hBC hBA hBB hBCt
  have hD' : DetBT4 (spec := spec) w M p (o + (blkA ++ blkB ++ blkC).length) blkD N
      PreD gD QD tD BD := by
    simpa [List.length_append, Nat.add_assoc] using hD
  exact detBT4_seq h3 hD'
    (fun c hpc hc ⟨⟨hqa, hqb⟩, hqc⟩ => hCD c hpc hc hqa hqb hqc)
    (fun _ _ _ => le_rfl)
    (fun c hpc hc ⟨⟨hqa, hqb⟩, hqc⟩ => hBDt c hpc hc hqa hqb hqc)

/-! ### Conditional Branching (`detBT4_ite`, `detBT4_ite_true`, `detBT4_ite_false`) -/

/-- Exit function of a two-arm deterministic `iteBlk cnd blkE blkT o`. -/
@[expose] def iteG (o le lt : Nat) (cnd : RAMCond numRegs)
    (gE gT : RAMCfg numRegs → RAMCfg numRegs) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  if condHolds c cnd = true then gT (goto c (o + le + 2))
  else goto (gE (goto c (o + 1))) (o + (le + 2 + lt))

/-- **Two-arm `ite` composition**: combines `DetBT4` for both `else` and `then` arms into a
single `DetBT4` on `iteBlk cnd blkE blkT o` with time `1 + max tT (tE + 1)`. -/
theorem detBT4_ite {o N tE tT : Nat} (cnd : RAMCond numRegs)
    {blkE blkT : List (RAMInstr numRegs)}
    {Pre PreE PreT : RAMCfg numRegs → Prop}
    {gE gT : RAMCfg numRegs → RAMCfg numRegs}
    {QE QT : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BE BT B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o))
    (hE : DetBT4 (spec := spec) w M p (o + 1) blkE N PreE gE QE tE BE)
    (hT : DetBT4 (spec := spec) w M p (o + blkE.length + 2) blkT N PreT gT QT tT BT)
    (hoN : o + (blkE.length + 2 + blkT.length) ≤ N)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      PreT (goto c (o + blkE.length + 2)))
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1)))
    (hBT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      BT (goto c (o + blkE.length + 2)) ≤ B c)
    (hBE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      BE (goto c (o + 1)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (iteBlk cnd blkE blkT o) N Pre
      (iteG o blkE.length blkT.length cnd gE gT)
      (fun c c' =>
        if condHolds c cnd = true then QT (goto c (o + blkE.length + 2)) c'
        else QE (goto c (o + 1)) (gE (goto c (o + 1))))
      (1 + max tT (tE + 1)) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj, -⟩ := blockAt_iteBlk_parts hb
    have hite := ite_spec (spec := spec) (w := w) (M := M) (p := p) cnd (Pre := Pre)
      hbr hj hT.det hE.det hPT hPE
    rw [iteBlk_length]
    refine det_of ((hite.congr_f
      (f' := fun c => pure (some (iteG o blkE.length blkT.length cnd gE gT c))) ?_).mono
      (fun _ hc => hc) ?_ le_rfl)
    · intro c _
      unfold iteG
      cases hq : condHolds c cnd <;> simp
    · rintro c c'' ⟨hpc, hP⟩ ⟨hpc'', hpost⟩
      refine ⟨hpc'', ?_⟩
      cases hq : condHolds c cnd
      · simp only [hq, Bool.false_eq_true, ite_false] at hpost ⊢
        obtain ⟨c', ⟨rfl, hqe, hte⟩, rfl⟩ := hpost
        exact ⟨hqe, (TouchedBelow.goto_right.mpr (TouchedBelow.goto_left.mp hte)).mono
          (hBE c hpc hP hq)⟩
      · simp only [hq, ite_true] at hpost ⊢
        obtain ⟨rfl, hqt, htt⟩ := hpost
        exact ⟨hqt, (TouchedBelow.goto_left.mp htt).mono (hBT c hpc hP hq)⟩
  small := smallP_iteBlk cnd hE.small hT.small hoN
  qfree := qfree_iteBlk cnd o hE.qfree hT.qfree

/-- Single-arm `ite` when `condHolds c cnd = true` on `Pre` (only the `then` arm runs). -/
theorem detBT4_ite_true {o N tT : Nat} (cnd : RAMCond numRegs)
    {blkE blkT : List (RAMInstr numRegs)}
    {Pre PreT : RAMCfg numRegs → Prop} {gT : RAMCfg numRegs → RAMCfg numRegs}
    {QT : RAMCfg numRegs → RAMCfg numRegs → Prop} {BT B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o))
    (hE_small : SmallP N blkE) (hE_qfree : QFree blkE)
    (hT : DetBT4 (spec := spec) w M p (o + blkE.length + 2) blkT N PreT gT QT tT BT)
    (hoN : o + (blkE.length + 2 + blkT.length) ≤ N)
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + blkE.length + 2)))
    (hBT : ∀ c, c.pc = o → Pre c → BT (goto c (o + blkE.length + 2)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (iteBlk cnd blkE blkT o) N Pre
      (fun c => gT (goto c (o + blkE.length + 2)))
      (fun c c' => QT (goto c (o + blkE.length + 2)) c') (tT + 2) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj, -⟩ := blockAt_iteBlk_parts hb
    rw [iteBlk_length]
    exact (det_ite_true cnd hbr hj hT.det hcnd hPT).mono' (fun _ hc => hc)
      (fun c hpc hc ⟨hqt, htt⟩ =>
        ⟨hqt, (TouchedBelow.goto_left.mp htt).mono (hBT c hpc hc)⟩) le_rfl
  small := smallP_iteBlk cnd hE_small hT.small hoN
  qfree := qfree_iteBlk cnd o hE_qfree hT.qfree

/-- Single-arm `ite` when `condHolds c cnd = false` on `Pre` (only the `else` arm runs). -/
theorem detBT4_ite_false {o N tE : Nat} (cnd : RAMCond numRegs)
    {blkE blkT : List (RAMInstr numRegs)}
    {Pre PreE : RAMCfg numRegs → Prop} {gE : RAMCfg numRegs → RAMCfg numRegs}
    {QE : RAMCfg numRegs → RAMCfg numRegs → Prop} {BE B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o))
    (hE : DetBT4 (spec := spec) w M p (o + 1) blkE N PreE gE QE tE BE)
    (hT_small : SmallP N blkT) (hT_qfree : QFree blkT)
    (hoN : o + (blkE.length + 2 + blkT.length) ≤ N)
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hBE : ∀ c, c.pc = o → Pre c → BE (goto c (o + 1)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (iteBlk cnd blkE blkT o) N Pre
      (fun c => goto (gE (goto c (o + 1))) (o + (blkE.length + 2 + blkT.length)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj, -⟩ := blockAt_iteBlk_parts hb
    rw [iteBlk_length]
    exact (det_ite_false cnd hbr hj hE.det hcnd hPE).mono' (fun _ hc => hc)
      (fun c hpc hc ⟨hqe, hte⟩ =>
        ⟨hqe, (TouchedBelow.goto_right.mpr (TouchedBelow.goto_left.mp hte)).mono
          (hBE c hpc hc)⟩) le_rfl
  small := smallP_iteBlk cnd hE.small hT_small hoN
  qfree := qfree_iteBlk cnd o hE.qfree hT_qfree

/-- One-sided guard `iteBlk cnd blkE [] o` (do `blkE` when `cnd` is false, skip when true). -/
theorem detBT4_ite_empty_then {o N tE : Nat} (cnd : RAMCond numRegs)
    {blkE : List (RAMInstr numRegs)}
    {Pre PreE : RAMCfg numRegs → Prop} {gE : RAMCfg numRegs → RAMCfg numRegs}
    {QE : RAMCfg numRegs → RAMCfg numRegs → Prop} {BE B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd blkE [] o))
    (hE : DetBT4 (spec := spec) w M p (o + 1) blkE N PreE gE QE tE BE)
    (hoN : o + (blkE.length + 2) ≤ N)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1)))
    (hBE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → BE (goto c (o + 1)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (iteBlk cnd blkE [] o) N Pre
      (iteG o blkE.length 0 cnd gE id)
      (fun c c' =>
        if condHolds c cnd = true then c' = goto c (o + blkE.length + 2)
        else QE (goto c (o + 1)) (gE (goto c (o + 1))))
      (tE + 2) B := by
  have hT := detBT4_nil (spec := spec) (w := w) (M := M) (p := p)
    (o + blkE.length + 2) N (fun _ => True) (fun _ => 0)
  exact (detBT4_ite (B := B) cnd hb hE hT (by simpa using hoN) (fun _ _ _ _ => trivial) hPE
    (fun _ _ _ _ => Nat.zero_le _) hBE).mono_t (by omega)

/-- One-sided guard `iteBlk cnd [] blkT o` (do `blkT` when `cnd` is true, skip when false). -/
theorem detBT4_ite_empty_else {o N tT : Nat} (cnd : RAMCond numRegs)
    {blkT : List (RAMInstr numRegs)}
    {Pre PreT : RAMCfg numRegs → Prop} {gT : RAMCfg numRegs → RAMCfg numRegs}
    {QT : RAMCfg numRegs → RAMCfg numRegs → Prop} {BT B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd [] blkT o))
    (hT : DetBT4 (spec := spec) w M p (o + 2) blkT N PreT gT QT tT BT)
    (hoN : o + (2 + blkT.length) ≤ N)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true → PreT (goto c (o + 2)))
    (hBT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true → BT (goto c (o + 2)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (iteBlk cnd [] blkT o) N Pre
      (iteG o 0 blkT.length cnd id gT)
      (fun c c' =>
        if condHolds c cnd = true then QT (goto c (o + 2)) c'
        else True)
      (1 + max tT 1) B := by
  have hE := detBT4_nil (spec := spec) (w := w) (M := M) (p := p)
    (o + 1) N (fun _ => True) (fun _ => 0)
  have hT' : DetBT4 (spec := spec) w M p (o + ([] : List (RAMInstr numRegs)).length + 2)
      blkT N PreT gT QT tT BT := by simpa using hT
  exact (detBT4_ite (B := B) cnd hb hE hT' (by simpa using hoN)
    (fun c hpc hc hq => hPT c hpc hc hq) (fun _ _ _ _ => trivial)
    (fun c hpc hc hq => hBT c hpc hc hq) (fun _ _ _ _ => Nat.zero_le _)).mono'
    (fun _ hc => hc) (fun c _ _ h => by
      cases hq : condHolds c cnd <;> simp only [hq, ite_true, Bool.false_eq_true, ite_false] at h ⊢
      exact h) le_rfl

/-- Existential two-arm `ite` composition. -/
theorem detBT4Ex_ite {o N tE tT : Nat} (cnd : RAMCond numRegs)
    {blkE blkT : List (RAMInstr numRegs)}
    {Pre PreE PreT : RAMCfg numRegs → Prop}
    {Post : RAMCfg numRegs → Prop}
    {BE BT B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o))
    (hE : DetBT4Ex (spec := spec) w M p (o + 1) blkE N PreE (fun _ c' => Post c') tE BE)
    (hT : DetBT4Ex (spec := spec) w M p (o + blkE.length + 2) blkT N PreT
      (fun _ c' => Post c') tT BT)
    (hoN : o + (blkE.length + 2 + blkT.length) ≤ N)
    (hPostGoto : ∀ c pc', Post c → Post (goto c pc'))
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      PreT (goto c (o + blkE.length + 2)))
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1)))
    (hBT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      BT (goto c (o + blkE.length + 2)) ≤ B c)
    (hBE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      BE (goto c (o + 1)) ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (iteBlk cnd blkE blkT o) N Pre
      (fun _ c' => Post c') (1 + max tT (tE + 1)) B := by
  obtain ⟨gE, hgE⟩ := hE
  obtain ⟨gT, hgT⟩ := hT
  refine ⟨_, (detBT4_ite cnd hb hgE hgT hoN hPT hPE hBT hBE).mono' (fun _ hc => hc) ?_ le_rfl⟩
  intro c _ _ hq
  cases hcond : condHolds c cnd
  · simp only [iteG, hcond, Bool.false_eq_true, ite_false] at hq ⊢
    exact hPostGoto _ _ hq
  · simp only [iteG, hcond, ite_true] at hq ⊢
    exact hq

/-! ### While Loops (`detBT4_loopDone`, `detBT4_loopStep`, `detBT4_while`, `detBT4_while_det`) -/

/-- Base step of a `whileBlk`: condition holds at entry, so the loop exits in 1 step. -/
theorem detBT4_loopDone {o N : Nat} (cnd : RAMCond numRegs) {body : List (RAMInstr numRegs)}
    (Pre : RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (whileBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hPreGoto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true) :
    DetBT4 (spec := spec) w M p o (whileBlk cnd body o) N Pre
      (fun c => goto c (o + body.length + 2)) (fun _ c' => Pre c') 1 B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, -⟩ := blockAt_whileBlk_parts hb
    rw [whileBlk_length]
    refine det_of ?_
    have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + body.length + 2)
      hbr (by omega)).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    have h1 := CodeSpec.widen (lo := o) (hi := o + (body.length + 2)) ⟨le_rfl, by omega⟩ h0
      (fun c c' ⟨hc, hp0⟩ h => by
        rw [h, hcnd c hc hp0]; simp only [ite_true, goto_pc, InR]; omega)
    refine (h1.mono (fun _ h => h) ?_ le_rfl).congr_f ?_
    · rintro c c' ⟨hc, hp0⟩ rfl
      rw [hcnd c hc hp0]
      exact ⟨by simp; omega, hPreGoto c _ hp0, TouchedBelow.goto_self (B c) c _⟩
    · rintro c ⟨hc, hp0⟩
      simp [hcnd c hc hp0]
  small := smallP_whileBlk cnd hB_small hoN
  qfree := qfree_whileBlk cnd o hB_qfree

/-- Inductive step of a `whileBlk`: condition is false at entry, run body once, jump back,
and continue with `hRest`. -/
theorem detBT4_loopStep {o N t1 t2 : Nat} (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)}
    (Pre Mid Post : RAMCfg numRegs → Prop)
    {g1 g2 : RAMCfg numRegs → RAMCfg numRegs}
    {B1 B2 B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (whileBlk cnd body o))
    (hoN : o + (body.length + 2) ≤ N)
    (hPreGoto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hMidGoto : ∀ c pc', Mid c → Mid (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hBody : DetBT4 (spec := spec) w M p (o + 1) body N Pre g1 (fun _ c1 => Mid c1) t1 B1)
    (hRest : DetBT4 (spec := spec) w M p o (whileBlk cnd body o) N Mid g2
      (fun _ c2 => Post c2) t2 B2)
    (hB1 : ∀ c, c.pc = o → Pre c → B1 (goto c (o + 1)) ≤ B c)
    (hB2 : ∀ c, c.pc = o → Pre c →
      B2 (goto (g1 (goto c (o + 1))) o) ≤ B c) :
    DetBT4 (spec := spec) w M p o (whileBlk cnd body o) N Pre
      (fun c => g2 (goto (g1 (goto c (o + 1))) o))
      (fun _ c2 => Post c2) (t1 + 2 + t2) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj⟩ := blockAt_whileBlk_parts hb
    rw [whileBlk_length]
    refine det_of ?_
    have hBk : BlockSpec (spec := spec) w M p (o + 1) body.length Pre
        (fun c0 c1 => c1 = g1 c0 ∧ Mid c1 ∧ TouchedBelow (B1 c0) c0 c1) t1
        (fun c => pure (some (g1 c))) :=
      hBody.det
    have hBJ := jumpAfter hBk hj (by simp only [InR]; omega)
    have hR0 := hRest.det
    rw [whileBlk_length] at hR0
    have hR : CodeSpec (spec := spec) w M p o (o + (body.length + 2))
        (fun c => c.pc = o ∧ Mid c)
        (fun c1 c2 => c2.pc = o + (body.length + 2) ∧ Post c2 ∧ TouchedBelow (B2 c1) c1 c2) t2
        (fun c => pure (some (g2 c))) :=
      hR0.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
    have hC := CodeSpec.seq' (lo := o) (hi := o + (body.length + 2)) ⟨by omega, by omega⟩ hBJ hR
      (fun _ _ _ h => by
        obtain ⟨h1, c1, ⟨_, hm, -⟩, rfl⟩ := h
        exact ⟨h1, hMidGoto c1 o hm⟩)
    have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + body.length + 2)
      hbr (by omega)).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h) ?_
      (by omega)
    · rintro c c' ⟨hc, hp0⟩ rfl
      rw [hcnd c hc hp0]
      exact ⟨by simp, hPreGoto c _ hp0⟩
    · rintro c ⟨hc, hp0⟩
      simp [hcnd c hc hp0, obind_pure_some]
    · rintro c c2 ⟨hpc, hp0⟩ ⟨c0, rfl, c1j, ⟨_, c1, ⟨rfl, _, ht1⟩, rfl⟩, hpc2, hpost, ht2⟩
      rw [hcnd c hpc hp0] at ht1 ht2
      simp only [Bool.false_eq_true, ite_false] at ht1 ht2
      have ht1' : TouchedBelow (B c) c (goto (g1 (goto c (o + 1))) o) :=
        TouchedBelow.goto_right.mpr
          ((TouchedBelow.goto_left.mp ht1).mono (hB1 c hpc hp0))
      exact ⟨hpc2, hpost, ht1'.trans (ht2.mono (hB2 c hpc hp0))⟩
  small := smallP_whileBlk cnd hBody.small hoN
  qfree := qfree_whileBlk cnd o hBody.qfree

/-- **General measure-decreasing `while` loop (`detBT4_while`)**: proves all 4 properties
(`DetB`, `BlockExitsTouched`, `SmallP`, `QFree`) by strong induction on `meas a`, allowing
iteration-dependent body times and state-indexed touched ceilings `B a c`. -/
theorem detBT4_while {α : Type} {o N : Nat} (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)}
    (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat)
    (B : α → RAMCfg numRegs → Nat)
    (hb : BlockAt p o (whileBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hgoto : ∀ a c pc', St a c → St a (goto c pc'))
    (hdone : ∀ a, meas a = 0 →
      1 ≤ cost a ∧ ∀ c, c.pc = o → St a c → condHolds c cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c, c.pc = o → St a c → condHolds c cnd = false) ∧
      ∃ a' tB gB B1, meas a' < meas a ∧ tB + 2 + cost a' ≤ cost a ∧
        DetBT4 (spec := spec) w M p (o + 1) body N (St a) gB (fun _ c' => St a' c') tB B1 ∧
        (∀ c, c.pc = o → St a c → B1 (goto c (o + 1)) ≤ B a c) ∧
        (∀ c, c.pc = o → St a c → B a' (goto (gB (goto c (o + 1))) o) ≤ B a c))
    (a0 : α) :
    ∃ a_end, meas a_end = 0 ∧
      DetBT4Ex (spec := spec) w M p o (whileBlk cnd body o) N
        (St a0) (fun _ c' => St a_end c') (cost a0) (B a0) := by
  suffices hmain : ∀ n (a : α), meas a = n →
      ∃ a_end, meas a_end = 0 ∧
        DetBT4Ex (spec := spec) w M p o (whileBlk cnd body o) N
          (St a) (fun _ c' => St a_end c') (cost a) (B a) from
    hmain (meas a0) a0 rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨hc1, hcnd0⟩ := hdone a hn
      have hD := detBT4_loopDone (spec := spec) (w := w) (M := M) (p := p) cnd (St a) (B a)
        hb hB_small hB_qfree hoN (hgoto a) hcnd0
      exact ⟨a, hn, _, hD.mono_t hc1⟩
    · obtain ⟨hcndF, a', tB, gB, B1, hlt, hcost, hgB, hB1, hB2⟩ := hstep a (hn ▸ hpos)
      obtain ⟨a_end, hend0, gR, hgR⟩ := ih (meas a') (hn ▸ hlt) a' rfl
      have hS := detBT4_loopStep cnd (St a) (St a') (St a_end) hb hoN
        (hgoto a) (hgoto a') hcndF hgB hgR hB1 hB2
      exact ⟨a_end, hend0, _, hS.mono_t hcost⟩

/-- Specialized `detBT4_while` with a single uniform touched ceiling `B : RAMCfg numRegs → Nat`
that is non-increasing along body steps. -/
theorem detBT4_while_constB {α : Type} {o N : Nat} (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)}
    (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat)
    (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (whileBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hgoto : ∀ a c pc', St a c → St a (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hdone : ∀ a, meas a = 0 →
      1 ≤ cost a ∧ ∀ c, c.pc = o → St a c → condHolds c cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c, c.pc = o → St a c → condHolds c cnd = false) ∧
      ∃ a' tB gB, meas a' < meas a ∧ tB + 2 + cost a' ≤ cost a ∧
        DetBT4 (spec := spec) w M p (o + 1) body N (St a) gB (fun _ c' => St a' c') tB B ∧
        (∀ c, c.pc = o → St a c → B (gB (goto c (o + 1))) ≤ B c))
    (a0 : α) :
    ∃ a_end, meas a_end = 0 ∧
      DetBT4Ex (spec := spec) w M p o (whileBlk cnd body o) N
        (St a0) (fun _ c' => St a_end c') (cost a0) B :=
  detBT4_while cnd St meas cost (fun _ => B) hb hB_small hB_qfree hoN hgoto hdone
    (fun a hpos => by
      obtain ⟨hcndF, a', tB, gB, hlt, hcost, hgB, hBstep⟩ := hstep a hpos
      exact ⟨hcndF, a', tB, gB, B, hlt, hcost, hgB,
        fun c _ _ => by rw [hBgoto],
        fun c hpc hc => by rw [hBgoto]; exact hBstep c hpc hc⟩) a0

/-- Functional `while` loop with explicit next-state transition `stepA : α → α`, yielding an
explicitly computable exit state `whileState` when termination measure is known. -/
theorem detBT4_while_det {α : Type} {o N : Nat} (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)}
    (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat) (stepA : α → α)
    (B : α → RAMCfg numRegs → Nat)
    (hb : BlockAt p o (whileBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hgoto : ∀ a c pc', St a c → St a (goto c pc'))
    (hdone : ∀ a, meas a = 0 →
      1 ≤ cost a ∧ ∀ c, c.pc = o → St a c → condHolds c cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c, c.pc = o → St a c → condHolds c cnd = false) ∧
      meas (stepA a) < meas a ∧
      ∃ tB gB B1, tB + 2 + cost (stepA a) ≤ cost a ∧
        DetBT4 (spec := spec) w M p (o + 1) body N (St a) gB (fun _ c' => St (stepA a) c') tB B1 ∧
        (∀ c, c.pc = o → St a c → B1 (goto c (o + 1)) ≤ B a c) ∧
        (∀ c, c.pc = o → St a c → B (stepA a) (goto (gB (goto c (o + 1))) o) ≤ B a c))
    (a0 : α) :
    ∃ a_end, meas a_end = 0 ∧
      DetBT4Ex (spec := spec) w M p o (whileBlk cnd body o) N
        (St a0) (fun _ c' => St a_end c') (cost a0) (B a0) :=
  detBT4_while cnd St meas cost B hb hB_small hB_qfree hoN hgoto hdone
    (fun a hpos => by
      obtain ⟨hcndF, hlt, tB, gB, B1, hcost, hgB, hB1, hB2⟩ := hstep a hpos
      exact ⟨hcndF, stepA a, tB, gB, B1, hlt, hcost, hgB, hB1, hB2⟩) a0

/-! ### Counted `for` Loops (`detBT4_for`, `detBT4_forV`, `detBT4_forK`, `detBT4_for_ex`) -/

/-- Helper: `TouchedBelow` propagates through `K` iterations of `loopG`. -/
private theorem loopG_touchedBelow {o lb : Nat} {gB : RAMCfg numRegs → RAMCfg numRegs}
    (Inv : Nat → RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat)
    (hInvGoto : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hStep : ∀ k c, Inv (k + 1) c →
      Inv k (gB (goto c (o + 1))) ∧
        TouchedBelow (B c) (goto c (o + 1)) (gB (goto c (o + 1))) ∧
        B (gB (goto c (o + 1))) ≤ B c) :
    ∀ K c, Inv K c → TouchedBelow (B c) c (loopG o (o + lb + 2) gB K c)
  | 0, c, _ => TouchedBelow.goto_self (B c) c _
  | k + 1, c, hc => by
    obtain ⟨hInv', ht1, hB'⟩ := hStep k c hc
    have hRec := loopG_touchedBelow (lb := lb) Inv B hInvGoto hBgoto hStep k
      (goto (gB (goto c (o + 1))) o) (hInvGoto k _ o hInv')
    rw [hBgoto] at hRec
    have ht1' : TouchedBelow (B c) c (goto (gB (goto c (o + 1))) o) :=
      TouchedBelow.goto_right.mpr (TouchedBelow.goto_left.mp ht1)
    exact ht1'.trans (hRec.mono hB')

/-- **Counted `for` loop (`detBT4_for`)**: executes `body` exactly `K` times with fixed body
time `tB` and total time `K * (tB + 2) + 1`, discharging all 4 `DetBT4` obligations at once. -/
theorem detBT4_for {o N tB : Nat} (cnd : RAMCond numRegs) {body : List (RAMInstr numRegs)}
    (Inv : Nat → RAMCfg numRegs → Prop) {gB : RAMCfg numRegs → RAMCfg numRegs}
    (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hBody : ∀ k, DetBT4 (spec := spec) w M p (o + 1) body N (Inv (k + 1)) gB
      (fun _ c' => Inv k c') tB B)
    (hBmono : ∀ k c, Inv (k + 1) c → B (gB (goto c (o + 1))) ≤ B c)
    (K : Nat) :
    DetBT4 (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (loopG o (o + body.length + 2) gB K) (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj⟩ := blockAt_forBlk_parts hb
    rw [forBlk_length]
    have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) cnd Inv hbr hj hInv hcnd0 hcndS
      (fun k => (hBody k).toDetB) K
    refine hL.mono' (fun _ hc => hc) (fun c _ hc h0 => ⟨h0, ?_⟩) le_rfl
    refine loopG_touchedBelow Inv B hInv hBgoto (fun k c' hc' => ?_) K c hc
    have hf := (hBody k).facts (c := goto c' (o + 1)) (by simp) (hInv (k + 1) c' (o + 1) hc')
    rw [hBgoto] at hf
    exact ⟨hf.2.1, hf.2.2.1, hBmono k c' hc'⟩
  small := smallP_whileBlk cnd hB_small hoN
  qfree := qfree_whileBlk cnd o hB_qfree

/-- **Counted `for` loop with variable per-iteration time `tB : Nat → Nat` (`detBT4_forV`)**:
total time `loopT tB K`. -/
theorem detBT4_forV {o N : Nat} (tB : Nat → Nat) (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)}
    (Inv : Nat → RAMCfg numRegs → Prop) {gB : RAMCfg numRegs → RAMCfg numRegs}
    (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hBody : ∀ k, DetBT4 (spec := spec) w M p (o + 1) body N (Inv (k + 1)) gB
      (fun _ c' => Inv k c') (tB k) B)
    (hBmono : ∀ k c, Inv (k + 1) c → B (gB (goto c (o + 1))) ≤ B c)
    (K : Nat) :
    DetBT4 (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (loopG o (o + body.length + 2) gB K) (fun _ c' => Inv 0 c') (loopT tB K) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj⟩ := blockAt_forBlk_parts hb
    rw [forBlk_length]
    have hL := det_loopV (spec := spec) (w := w) (M := M) (p := p) tB cnd Inv hbr hj hInv hcnd0
      hcndS (fun k => (hBody k).toDetB) K
    refine hL.mono' (fun _ hc => hc) (fun c _ hc h0 => ⟨h0, ?_⟩) le_rfl
    refine loopG_touchedBelow Inv B hInv hBgoto (fun k c' hc' => ?_) K c hc
    have hf := (hBody k).facts (c := goto c' (o + 1)) (by simp) (hInv (k + 1) c' (o + 1) hc')
    rw [hBgoto] at hf
    exact ⟨hf.2.1, hf.2.2.1, hBmono k c' hc'⟩
  small := smallP_whileBlk cnd hB_small hoN
  qfree := qfree_whileBlk cnd o hB_qfree

/-- **Counted `for` loop with iteration-dependent existential body (`detBT4_forK`)**:
uses `κ : RAMCfg numRegs → Nat` to read remaining iteration count `k + 1`. -/
theorem detBT4_forK {o N : Nat} (tB : Nat → Nat) (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)}
    (Inv : Nat → RAMCfg numRegs → Prop) (κ : RAMCfg numRegs → Nat)
    (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hBody : ∀ k, DetBT4Ex (spec := spec) w M p (o + 1) body N (Inv (k + 1))
      (fun c c' => Inv k c' ∧ B c' ≤ B c) (tB k) B)
    (K : Nat) :
    DetBT4Ex (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (fun _ c' => Inv 0 c') (loopT tB K) B := by
  classical
  choose G hG using hBody
  refine ⟨_, (detBT4_forV tB cnd Inv (gB := fun c => G (κ c - 1) c) B hb hB_small hB_qfree hoN
    hInv hBgoto hcnd0 hcndS ?_ ?_ K)⟩
  · intro k
    refine ((hG k).congr_g (fun c _ hc => by rw [hκ k c hc]; rfl)).mono'
      (fun _ hc => hc) (fun _ _ _ hq => hq.1) le_rfl
  · intro k c hc
    have hInv1 := hInv (k + 1) c (o + 1) hc
    have hκ1 := hκ k (goto c (o + 1)) hInv1
    have hf := (hG k).facts (c := goto c (o + 1)) (by simp) hInv1
    have hle : B (G k (goto c (o + 1))) ≤ B (goto c (o + 1)) := hf.2.1.2
    rw [hκ1]
    rwa [hBgoto] at hle

/-- Existential fixed-time counted `for` loop (`detBT4_for_ex`). -/
theorem detBT4_for_ex {o N tB : Nat} (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)}
    (Inv : Nat → RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hBody : ∀ k, DetBT4Ex (spec := spec) w M p (o + 1) body N (Inv (k + 1))
      (fun c c' => Inv k c' ∧ B c' ≤ B c) tB B)
    (K : Nat) :
    DetBT4Ex (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) B := by
  have h := detBT4_while_constB (spec := spec) (w := w) (M := M) (p := p) cnd
    Inv id (fun k => k * (tB + 2) + 1) B hb hB_small hB_qfree hoN hInv hBgoto
    (fun k hk => by subst hk; exact ⟨by omega, hcnd0⟩)
    (fun k hk => by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      obtain ⟨gB, hgB⟩ := hBody k'
      refine ⟨hcndS k', k', tB, gB, by simp, by rw [Nat.succ_mul]; omega,
        hgB.mono' (fun _ hc => hc) (fun _ _ _ hq => hq.1) le_rfl, fun c _ hc => ?_⟩
      have hf := hgB.facts (c := goto c (o + 1)) (by simp) (hInv (k' + 1) c (o + 1) hc)
      have hle := hf.2.1.2
      rwa [hBgoto] at hle) K
  obtain ⟨k_end, hk0, g, hg⟩ := h
  simp only [id] at hk0
  subst hk0
  exact ⟨g, hg⟩

/-! ### Parameterization (`detBT4_param`, `detBT4_param_wit`, `detBT4_param_guard`) -/

/-- Parameterize a `DetBT4Ex` proof by an auxiliary ghost value `φ c : α`. -/
theorem detBT4_param {α : Type} {o N t : Nat} {blk : List (RAMInstr numRegs)}
    (Pre : RAMCfg numRegs → Prop) (φ : RAMCfg numRegs → α)
    (Pa : α → RAMCfg numRegs → Prop) (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a : α, DetBT4Ex (spec := spec) w M p o blk N (Pa a) Q t B) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B := by
  classical
  choose G hG using h
  refine ⟨fun c => G (φ c) c, ?_⟩
  refine ⟨hb, ?_, hS, hQ⟩
  exact
    { run := fun c ⟨hpc, hc⟩ T hT => (hG (φ c)).det.run c ⟨hpc, hPa c hc⟩ T hT
      post := fun c ⟨hpc, hc⟩ c' hc' => (hG (φ c)).det.post c ⟨hpc, hPa c hc⟩ c' hc' }

/-- Parameterize `DetBT4Ex` by `param c`, automatically discharging vacuous `v` with no witness. -/
theorem detBT4_param_wit {α : Type} {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (param : RAMCfg numRegs → α)
    (h : ∀ v : α, (∃ c, Pre c ∧ param c = v) →
      DetBT4Ex (spec := spec) w M p o blk N (fun c => Pre c ∧ param c = v) Q t B) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B :=
  detBT4_param Pre param (fun v c => Pre c ∧ param c = v) Q B hb hS hQ
    (fun _ hc => ⟨hc, rfl⟩)
    (fun v => by
      by_cases hv : ∃ c, Pre c ∧ param c = v
      · exact h v hv
      · exact detBT4Ex_vac hb hS hQ (fun c hc => hv ⟨c, hc⟩))

/-- Parameterize `DetBT4Ex` by `param c` under an explicit guard `G (param c)`. -/
theorem detBT4_param_guard {α : Type} {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (param : RAMCfg numRegs → α) (G : α → Prop)
    (hG : ∀ c, Pre c → G (param c))
    (h : ∀ v : α, G v →
      DetBT4Ex (spec := spec) w M p o blk N (fun c => Pre c ∧ param c = v) Q t B) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B :=
  detBT4_param Pre param (fun v c => Pre c ∧ param c = v) Q B hb hS hQ
    (fun _ hc => ⟨hc, rfl⟩)
    (fun v => by
      by_cases hv : G v
      · exact h v hv
      · exact detBT4Ex_vac hb hS hQ (fun c ⟨hp, heq⟩ => hv (heq ▸ hG c hp)))

end Combinators

end Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4

