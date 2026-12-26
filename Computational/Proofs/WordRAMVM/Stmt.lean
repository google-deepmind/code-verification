/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.ISA -- proof-setup: allow-public-import

/-!
# Structured Imperative Statements and One-Pass VM Compiler (`WordRAMVM.Stmt`)

Defines the non-dependent imperative `Stmt` AST, its algebraic code-length function `stmtCodeLen`,
the 1-pass compiler `compileStmt` generating exact local PCs for `iteEq`/`iteLt`/`whileLt`/
`whileNeq`, `compileStmt_getElem?` indexing lemmas, and the `CodeAt` code-slice predicate used by
`Hoare.lean` so structured proofs never unfold `List.append`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.Stmt

open MainSecurity (RAMBinOp)
open Computational.Proofs.WordRAMVM.ISA (VMBulkOp VMStopKind VMInstr VMFunc VMProg fetchInstr)

/-! ## 1. Structured Imperative AST -/

set_option linter.dupNamespace false in
/-- Non-dependent structured imperative statements compiled to `VMInstr`. -/
inductive Stmt where
  | skip
  | const (d imm : Nat)
  | mov (d s : Nat)
  | bin (op : RAMBinOp) (d a b : Nat)
  | load (d base off : Nat)
  | store (base off val : Nat)
  | alloc (d nReg : Nat)
  | seq (s1 s2 : Stmt)
  | iteEq (a b : Nat) (sT sE : Stmt)
  | iteLt (a b : Nat) (sT sE : Stmt)
  | whileLt (a b : Nat) (body : Stmt)
  | whileNeq (a b : Nat) (body : Stmt)
  | call (fnId frameOff : Nat)
  | rand (d boundReg : Nat)
  | query (ptrReg lenReg outReg outLenReg : Nat)
  | yieldAdv
  | bulk (op : VMBulkOp) (dstReg srcReg lenReg : Nat)
  | stop (kind : VMStopKind) (ptrReg lenReg : Nat)
  deriving DecidableEq, Repr

/-! ## 2. Algebraic Code Length and 1-Pass Compiler -/

/-- Exact number of `VMInstr` instructions emitted by `compileStmt basePC s`. -/
@[expose] def stmtCodeLen : Stmt → Nat
  | .skip => 0
  | .const _ _ => 1
  | .mov _ _ => 1
  | .bin _ _ _ _ => 1
  | .load _ _ _ => 1
  | .store _ _ _ => 1
  | .alloc _ _ => 1
  | .seq s1 s2 => stmtCodeLen s1 + stmtCodeLen s2
  | .iteEq _ _ sT sE => stmtCodeLen sE + stmtCodeLen sT + 2
  | .iteLt _ _ sT sE => stmtCodeLen sE + stmtCodeLen sT + 2
  | .whileLt _ _ body => stmtCodeLen body + 3
  | .whileNeq _ _ body => stmtCodeLen body + 2
  | .call _ _ => 1
  | .rand _ _ => 1
  | .query _ _ _ _ => 1
  | .yieldAdv => 1
  | .bulk _ _ _ _ => 1
  | .stop _ _ _ => 1

/-- Compile `s` into `VMInstr`s located at `[basePC, basePC + stmtCodeLen s)`. -/
@[expose] def compileStmt (basePC : Nat) : Stmt → List VMInstr
  | .skip => []
  | .const d imm => [.const d imm]
  | .mov d s => [.mov d s]
  | .bin op d a b => [.bin op d a b]
  | .load d base off => [.load d base off]
  | .store base off val => [.store base off val]
  | .alloc d nReg => [.alloc d nReg]
  | .seq s1 s2 =>
      compileStmt basePC s1 ++ compileStmt (basePC + stmtCodeLen s1) s2
  | .iteEq a b sT sE =>
      let lenE := stmtCodeLen sE
      let lenT := stmtCodeLen sT
      [.brEq a b (basePC + lenE + 2)] ++
        compileStmt (basePC + 1) sE ++
        [.jmp (basePC + lenE + lenT + 2)] ++
        compileStmt (basePC + lenE + 2) sT
  | .iteLt a b sT sE =>
      let lenE := stmtCodeLen sE
      let lenT := stmtCodeLen sT
      [.brLt a b (basePC + lenE + 2)] ++
        compileStmt (basePC + 1) sE ++
        [.jmp (basePC + lenE + lenT + 2)] ++
        compileStmt (basePC + lenE + 2) sT
  | .whileLt a b body =>
      let lenB := stmtCodeLen body
      [.brLt a b (basePC + 2), .jmp (basePC + lenB + 3)] ++
        compileStmt (basePC + 2) body ++
        [.jmp basePC]
  | .whileNeq a b body =>
      let lenB := stmtCodeLen body
      [.brEq a b (basePC + lenB + 2)] ++
        compileStmt (basePC + 1) body ++
        [.jmp basePC]
  | .call fnId frameOff => [.call fnId frameOff]
  | .rand d boundReg => [.rand d boundReg]
  | .query p l o ol => [.query p l o ol]
  | .yieldAdv => [.yieldAdv]
  | .bulk op d s l => [.bulk op d s l]
  | .stop kind p l => [.stop kind p l]

/-- Compile a function body `body` at `pc = 0` with a trailing `VMInstr.ret`. -/
@[expose] def compileFunc (body : Stmt) : VMFunc :=
  (compileStmt 0 body ++ [VMInstr.ret]).toArray

theorem compileStmt_length (basePC : Nat) (s : Stmt) :
    (compileStmt basePC s).length = stmtCodeLen s := by
  induction s generalizing basePC with
  | seq s1 s2 ih1 ih2 =>
      simp [compileStmt, stmtCodeLen, ih1, ih2]
  | iteEq a b sT sE ihT ihE =>
      simp [compileStmt, stmtCodeLen, ihT, ihE]
      omega
  | iteLt a b sT sE ihT ihE =>
      simp [compileStmt, stmtCodeLen, ihT, ihE]
      omega
  | whileLt a b body ih =>
      simp [compileStmt, stmtCodeLen, ih]
  | whileNeq a b body ih =>
      simp [compileStmt, stmtCodeLen, ih]
  | _ => rfl

theorem compileFunc_size (body : Stmt) :
    (compileFunc body).size = stmtCodeLen body + 1 := by
  simp [compileFunc, compileStmt_length]

/-! ## 3. Indexing Lemmas (`compileStmt_getElem?`) -/

theorem compileStmt_seq_getElem?_left (basePC : Nat) (s1 s2 : Stmt) (i : Nat)
    (hi : i < stmtCodeLen s1) :
    (compileStmt basePC (.seq s1 s2))[i]? = (compileStmt basePC s1)[i]? := by
  simp only [compileStmt]
  rw [List.getElem?_append_left (by rw [compileStmt_length]; exact hi)]

theorem compileStmt_seq_getElem?_right (basePC : Nat) (s1 s2 : Stmt) (i : Nat) :
    (compileStmt basePC (.seq s1 s2))[stmtCodeLen s1 + i]? =
      (compileStmt (basePC + stmtCodeLen s1) s2)[i]? := by
  simp only [compileStmt]
  rw [List.getElem?_append_right (by rw [compileStmt_length]; omega)]
  simp [compileStmt_length]

theorem compileStmt_iteEq_getElem?_branch (basePC a b : Nat) (sT sE : Stmt) :
    (compileStmt basePC (.iteEq a b sT sE))[0]? =
      some (.brEq a b (basePC + stmtCodeLen sE + 2)) := by
  simp [compileStmt]

theorem compileStmt_iteEq_getElem?_else (basePC a b : Nat) (sT sE : Stmt) (i : Nat)
    (hi : i < stmtCodeLen sE) :
    (compileStmt basePC (.iteEq a b sT sE))[1 + i]? = (compileStmt (basePC + 1) sE)[i]? := by
  simp only [compileStmt, List.cons_append, List.nil_append, Nat.add_comm 1 i]
  rw [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [List.length_append, compileStmt_length]; omega)]
  rw [List.getElem?_append_left (by rw [compileStmt_length]; exact hi)]

theorem compileStmt_iteEq_getElem?_jmp (basePC a b : Nat) (sT sE : Stmt) :
    (compileStmt basePC (.iteEq a b sT sE))[1 + stmtCodeLen sE]? =
      some (.jmp (basePC + stmtCodeLen sE + stmtCodeLen sT + 2)) := by
  simp only [compileStmt, List.cons_append, List.nil_append, Nat.add_comm 1 (stmtCodeLen sE)]
  rw [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [List.length_append, compileStmt_length]; simp)]
  rw [List.getElem?_append_right (by rw [compileStmt_length])]
  simp [compileStmt_length]

theorem compileStmt_iteEq_getElem?_then (basePC a b : Nat) (sT sE : Stmt) (i : Nat) :
    (compileStmt basePC (.iteEq a b sT sE))[stmtCodeLen sE + 2 + i]? =
      (compileStmt (basePC + stmtCodeLen sE + 2) sT)[i]? := by
  simp only [compileStmt, List.cons_append, List.nil_append]
  have hidx : stmtCodeLen sE + 2 + i = (stmtCodeLen sE + 1 + i) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [List.length_append, compileStmt_length]; simp)]
  have hsub : stmtCodeLen sE + 1 + i - ((compileStmt (basePC + 1) sE).length + 1) = i := by
    rw [compileStmt_length]; omega
  simp [List.length_append, hsub]

theorem compileStmt_iteLt_getElem?_branch (basePC a b : Nat) (sT sE : Stmt) :
    (compileStmt basePC (.iteLt a b sT sE))[0]? =
      some (.brLt a b (basePC + stmtCodeLen sE + 2)) := by
  simp [compileStmt]

theorem compileStmt_iteLt_getElem?_else (basePC a b : Nat) (sT sE : Stmt) (i : Nat)
    (hi : i < stmtCodeLen sE) :
    (compileStmt basePC (.iteLt a b sT sE))[1 + i]? = (compileStmt (basePC + 1) sE)[i]? := by
  simp only [compileStmt, List.cons_append, List.nil_append, Nat.add_comm 1 i]
  rw [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [List.length_append, compileStmt_length]; omega)]
  rw [List.getElem?_append_left (by rw [compileStmt_length]; exact hi)]

theorem compileStmt_iteLt_getElem?_jmp (basePC a b : Nat) (sT sE : Stmt) :
    (compileStmt basePC (.iteLt a b sT sE))[1 + stmtCodeLen sE]? =
      some (.jmp (basePC + stmtCodeLen sE + stmtCodeLen sT + 2)) := by
  simp only [compileStmt, List.cons_append, List.nil_append, Nat.add_comm 1 (stmtCodeLen sE)]
  rw [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [List.length_append, compileStmt_length]; simp)]
  rw [List.getElem?_append_right (by rw [compileStmt_length])]
  simp [compileStmt_length]

theorem compileStmt_iteLt_getElem?_then (basePC a b : Nat) (sT sE : Stmt) (i : Nat) :
    (compileStmt basePC (.iteLt a b sT sE))[stmtCodeLen sE + 2 + i]? =
      (compileStmt (basePC + stmtCodeLen sE + 2) sT)[i]? := by
  simp only [compileStmt, List.cons_append, List.nil_append]
  have hidx : stmtCodeLen sE + 2 + i = (stmtCodeLen sE + 1 + i) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [List.length_append, compileStmt_length]; simp)]
  have hsub : stmtCodeLen sE + 1 + i - ((compileStmt (basePC + 1) sE).length + 1) = i := by
    rw [compileStmt_length]; omega
  simp [List.length_append, hsub]

theorem compileStmt_whileLt_getElem?_branch (basePC a b : Nat) (body : Stmt) :
    (compileStmt basePC (.whileLt a b body))[0]? = some (.brLt a b (basePC + 2)) := by
  simp [compileStmt]

theorem compileStmt_whileLt_getElem?_exitJmp (basePC a b : Nat) (body : Stmt) :
    (compileStmt basePC (.whileLt a b body))[1]? =
      some (.jmp (basePC + stmtCodeLen body + 3)) := by
  simp [compileStmt]

theorem compileStmt_whileLt_getElem?_body (basePC a b : Nat) (body : Stmt) (i : Nat)
    (hi : i < stmtCodeLen body) :
    (compileStmt basePC (.whileLt a b body))[2 + i]? = (compileStmt (basePC + 2) body)[i]? := by
  simp only [compileStmt, List.cons_append, List.nil_append]
  have hidx : 2 + i = (i + 1) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [compileStmt_length]; exact hi)]

theorem compileStmt_whileLt_getElem?_backJmp (basePC a b : Nat) (body : Stmt) :
    (compileStmt basePC (.whileLt a b body))[2 + stmtCodeLen body]? = some (.jmp basePC) := by
  simp only [compileStmt, List.cons_append, List.nil_append]
  have hidx : 2 + stmtCodeLen body = (stmtCodeLen body + 1) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [compileStmt_length])]
  simp [compileStmt_length]

theorem compileStmt_whileNeq_getElem?_branch (basePC a b : Nat) (body : Stmt) :
    (compileStmt basePC (.whileNeq a b body))[0]? =
      some (.brEq a b (basePC + stmtCodeLen body + 2)) := by
  simp [compileStmt]

theorem compileStmt_whileNeq_getElem?_body (basePC a b : Nat) (body : Stmt) (i : Nat)
    (hi : i < stmtCodeLen body) :
    (compileStmt basePC (.whileNeq a b body))[1 + i]? = (compileStmt (basePC + 1) body)[i]? := by
  simp only [compileStmt, List.cons_append, List.nil_append, Nat.add_comm 1 i]
  rw [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [compileStmt_length]; exact hi)]

theorem compileStmt_whileNeq_getElem?_backJmp (basePC a b : Nat) (body : Stmt) :
    (compileStmt basePC (.whileNeq a b body))[1 + stmtCodeLen body]? = some (.jmp basePC) := by
  simp only [compileStmt, List.cons_append, List.nil_append, Nat.add_comm 1 (stmtCodeLen body)]
  rw [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [compileStmt_length])]
  simp [compileStmt_length]

/-! ## 4. `CodeAt` Code-Slice Predicate and Extraction Lemmas -/

/-- Function `fnId` of `prog` contains the instruction slice `code` starting at `basePC`. -/
@[expose] def CodeAt (prog : VMProg) (fnId basePC : Nat) (code : List VMInstr) : Prop :=
  ∀ i < code.length, fetchInstr prog fnId (basePC + i) = code[i]?

theorem CodeAt.nil (prog : VMProg) (fnId basePC : Nat) :
    CodeAt prog fnId basePC [] := by
  intro i hi; simp at hi

theorem CodeAt.singleton {prog : VMProg} {fnId basePC : Nat} {ins : VMInstr}
    (h : CodeAt prog fnId basePC [ins]) :
    fetchInstr prog fnId basePC = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

theorem CodeAt.of_fn {prog : VMProg} {fnId : Nat} {fn : VMFunc}
    (hFn : prog[fnId]? = some fn) :
    CodeAt prog fnId 0 fn.toList := by
  intro i hi
  simp [fetchInstr, hFn]

theorem CodeAt.append_left {prog : VMProg} {fnId basePC : Nat} {c1 c2 : List VMInstr}
    (h : CodeAt prog fnId basePC (c1 ++ c2)) :
    CodeAt prog fnId basePC c1 := by
  intro i hi
  have h1 := h i (by simp; omega)
  rw [List.getElem?_append_left hi] at h1
  exact h1

theorem CodeAt.append_right {prog : VMProg} {fnId basePC : Nat} {c1 c2 : List VMInstr}
    (h : CodeAt prog fnId basePC (c1 ++ c2)) :
    CodeAt prog fnId (basePC + c1.length) c2 := by
  intro i hi
  have h1 := h (c1.length + i) (by simp; omega)
  rw [List.getElem?_append_right (by omega)] at h1
  simpa [Nat.add_assoc] using h1

theorem CodeAt_compileFunc_body {prog : VMProg} {fnId : Nat} {body : Stmt}
    (hFn : prog[fnId]? = some (compileFunc body)) :
    CodeAt prog fnId 0 (compileStmt 0 body) := by
  have hAll := CodeAt.of_fn hFn
  simp only [compileFunc, List.toList_toArray] at hAll
  exact hAll.append_left

theorem CodeAt_compileFunc_ret {prog : VMProg} {fnId : Nat} {body : Stmt}
    (hFn : prog[fnId]? = some (compileFunc body)) :
    fetchInstr prog fnId (stmtCodeLen body) = some .ret := by
  have hAll := CodeAt.of_fn hFn
  simp only [compileFunc, List.toList_toArray] at hAll
  have hR := hAll.append_right
  rw [compileStmt_length, Nat.zero_add] at hR
  exact hR.singleton

theorem CodeAt_seq_left {prog : VMProg} {fnId basePC : Nat} {s1 s2 : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.seq s1 s2))) :
    CodeAt prog fnId basePC (compileStmt basePC s1) := by
  intro i hi
  rw [compileStmt_length] at hi
  have h0 := h i (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_seq_getElem?_left _ _ _ _ hi] at h0
  exact h0

theorem CodeAt_seq_right {prog : VMProg} {fnId basePC : Nat} {s1 s2 : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.seq s1 s2))) :
    CodeAt prog fnId (basePC + stmtCodeLen s1) (compileStmt (basePC + stmtCodeLen s1) s2) := by
  intro i hi
  rw [compileStmt_length] at hi
  have h0 := h (stmtCodeLen s1 + i) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_seq_getElem?_right] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_iteEq_branch {prog : VMProg} {fnId basePC a b : Nat} {sT sE : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT sE))) :
    fetchInstr prog fnId basePC = some (.brEq a b (basePC + stmtCodeLen sE + 2)) := by
  have h0 := h 0 (by rw [compileStmt_length]; simp [stmtCodeLen])
  rw [compileStmt_iteEq_getElem?_branch] at h0
  simpa using h0

theorem CodeAt_iteEq_else {prog : VMProg} {fnId basePC a b : Nat} {sT sE : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT sE))) :
    CodeAt prog fnId (basePC + 1) (compileStmt (basePC + 1) sE) := by
  intro i hi
  rw [compileStmt_length] at hi
  have h0 := h (1 + i) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_iteEq_getElem?_else _ _ _ _ _ _ hi] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_iteEq_jmp {prog : VMProg} {fnId basePC a b : Nat} {sT sE : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT sE))) :
    fetchInstr prog fnId (basePC + 1 + stmtCodeLen sE) =
      some (.jmp (basePC + stmtCodeLen sE + stmtCodeLen sT + 2)) := by
  have h0 := h (1 + stmtCodeLen sE) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_iteEq_getElem?_jmp] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_iteEq_then {prog : VMProg} {fnId basePC a b : Nat} {sT sE : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT sE))) :
    CodeAt prog fnId (basePC + stmtCodeLen sE + 2) (compileStmt (basePC + stmtCodeLen sE + 2) sT) := by
  intro i hi
  rw [compileStmt_length] at hi
  have h0 := h (stmtCodeLen sE + 2 + i) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_iteEq_getElem?_then] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_iteLt_branch {prog : VMProg} {fnId basePC a b : Nat} {sT sE : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.iteLt a b sT sE))) :
    fetchInstr prog fnId basePC = some (.brLt a b (basePC + stmtCodeLen sE + 2)) := by
  have h0 := h 0 (by rw [compileStmt_length]; simp [stmtCodeLen])
  rw [compileStmt_iteLt_getElem?_branch] at h0
  simpa using h0

theorem CodeAt_iteLt_else {prog : VMProg} {fnId basePC a b : Nat} {sT sE : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.iteLt a b sT sE))) :
    CodeAt prog fnId (basePC + 1) (compileStmt (basePC + 1) sE) := by
  intro i hi
  rw [compileStmt_length] at hi
  have h0 := h (1 + i) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_iteLt_getElem?_else _ _ _ _ _ _ hi] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_iteLt_jmp {prog : VMProg} {fnId basePC a b : Nat} {sT sE : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.iteLt a b sT sE))) :
    fetchInstr prog fnId (basePC + 1 + stmtCodeLen sE) =
      some (.jmp (basePC + stmtCodeLen sE + stmtCodeLen sT + 2)) := by
  have h0 := h (1 + stmtCodeLen sE) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_iteLt_getElem?_jmp] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_iteLt_then {prog : VMProg} {fnId basePC a b : Nat} {sT sE : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.iteLt a b sT sE))) :
    CodeAt prog fnId (basePC + stmtCodeLen sE + 2) (compileStmt (basePC + stmtCodeLen sE + 2) sT) := by
  intro i hi
  rw [compileStmt_length] at hi
  have h0 := h (stmtCodeLen sE + 2 + i) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_iteLt_getElem?_then] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_whileLt_branch {prog : VMProg} {fnId basePC a b : Nat} {body : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.whileLt a b body))) :
    fetchInstr prog fnId basePC = some (.brLt a b (basePC + 2)) := by
  have h0 := h 0 (by rw [compileStmt_length]; simp [stmtCodeLen])
  rw [compileStmt_whileLt_getElem?_branch] at h0
  simpa using h0

theorem CodeAt_whileLt_exitJmp {prog : VMProg} {fnId basePC a b : Nat} {body : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.whileLt a b body))) :
    fetchInstr prog fnId (basePC + 1) = some (.jmp (basePC + stmtCodeLen body + 3)) := by
  have h0 := h 1 (by rw [compileStmt_length]; simp [stmtCodeLen])
  rw [compileStmt_whileLt_getElem?_exitJmp] at h0
  exact h0

theorem CodeAt_whileLt_body {prog : VMProg} {fnId basePC a b : Nat} {body : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.whileLt a b body))) :
    CodeAt prog fnId (basePC + 2) (compileStmt (basePC + 2) body) := by
  intro i hi
  rw [compileStmt_length] at hi
  have h0 := h (2 + i) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_whileLt_getElem?_body _ _ _ _ _ hi] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_whileLt_backJmp {prog : VMProg} {fnId basePC a b : Nat} {body : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.whileLt a b body))) :
    fetchInstr prog fnId (basePC + 2 + stmtCodeLen body) = some (.jmp basePC) := by
  have h0 := h (2 + stmtCodeLen body) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_whileLt_getElem?_backJmp] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_whileNeq_branch {prog : VMProg} {fnId basePC a b : Nat} {body : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq a b body))) :
    fetchInstr prog fnId basePC = some (.brEq a b (basePC + stmtCodeLen body + 2)) := by
  have h0 := h 0 (by rw [compileStmt_length]; simp [stmtCodeLen])
  rw [compileStmt_whileNeq_getElem?_branch] at h0
  simpa using h0

theorem CodeAt_whileNeq_body {prog : VMProg} {fnId basePC a b : Nat} {body : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq a b body))) :
    CodeAt prog fnId (basePC + 1) (compileStmt (basePC + 1) body) := by
  intro i hi
  rw [compileStmt_length] at hi
  have h0 := h (1 + i) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_whileNeq_getElem?_body _ _ _ _ _ hi] at h0
  simpa [Nat.add_assoc] using h0

theorem CodeAt_whileNeq_backJmp {prog : VMProg} {fnId basePC a b : Nat} {body : Stmt}
    (h : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq a b body))) :
    fetchInstr prog fnId (basePC + 1 + stmtCodeLen body) = some (.jmp basePC) := by
  have h0 := h (1 + stmtCodeLen body) (by rw [compileStmt_length]; simp [stmtCodeLen]; omega)
  rw [compileStmt_whileNeq_getElem?_backJmp] at h0
  simpa [Nat.add_assoc] using h0

end Computational.Proofs.WordRAMVM.Stmt
