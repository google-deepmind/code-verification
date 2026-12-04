/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompileOn  -- proof-setup: allow-public-import

/-!
# Inline-op table (`InlineOp`, `withInlineE`)

Untrusted. An `InlineOp O o` is plain RAM code for one DSL op `o` (generator, length, window and
extra time), and `InlineOp.OK` is its compositional correctness *for every macro table `M`*: the
code never issues a macro call, so it is correct under `RAMMacros.none`.

`withInlineE E tbl` overrides `E`'s `.op` hole by the table entry whenever `tbl o = some io`, keeping
`E`'s code for every other op and all bounded-loop fields. `extOKOn_withInlineE` gives `ExtOKOn`
on `{o | tbl o ≠ none}` (plus whatever `E` already satisfied), so the op-relativized compiler
`compileExpr_okOn` applies to every program whose ops are all in the table.

The table entry type is deliberately minimal (pure code + extra-time function) so that other entry
sources (blob equality, word ops, bit-stream ops, and later op-as-query code) are just functions
`(o : O.Op) → Option (InlineOp O o)` combined with `InlineTbl.orElse`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineOps

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)

variable {S : Sig}

/-- Plain RAM code for one op `o`: generator from the operand's generator and length, code
length, window, and extra time on the actual operand. -/
structure InlineOp (O : Ops S) (o : O.Op) where
  code : Gen → Nat → Gen
  len : Nat → Nat
  req : Nat → Nat
  x : (O.dom o).denote → Nat

/-- Macro-free correctness of an inline op: for **every** macro table `M`, the code is a correct
generator for `.op o a` whenever the operand's code is. -/
@[expose] def InlineOp.OK {O : Ops S} {o : O.Op} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (B : Nat) (io : InlineOp O o) : Prop :=
  ∀ (M : RAMMacros) {Γ : List (Ty S)} (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat),
    GenOK w M enc B ga la ra Xa a →
    GenOK w M enc B (io.code ga la) (io.len la) (io.req ra) (fun ρ => Xa ρ + io.x (a.eval ρ))
      (Expr.op o a)

/-- An inline table. -/
abbrev InlineTbl (O : Ops S) : Type := (o : O.Op) → Option (InlineOp O o)

/-- Left-biased union of inline tables. -/
@[expose] def InlineTbl.orElse {O : Ops S} (t₁ t₂ : InlineTbl O) : InlineTbl O := fun o =>
  match t₁ o with
  | some io => some io
  | none => t₂ o

/-- Every entry of the table is `OK`. -/
@[expose] def InlineTbl.OK {O : Ops S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (B : Nat)
    (t : InlineTbl O) : Prop :=
  ∀ (o : O.Op) (io : InlineOp O o), t o = some io → io.OK w enc B

/-- The ops covered by a table. -/
@[expose] def InlineTbl.Covers {O : Ops S} (t : InlineTbl O) (o : O.Op) : Prop := t o ≠ none

theorem InlineTbl.orElse_OK {O : Ops S} {w B : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t₁ t₂ : InlineTbl O} (h₁ : t₁.OK w enc B) (h₂ : t₂.OK w enc B) :
    (t₁.orElse t₂).OK w enc B := by
  intro o io h
  unfold InlineTbl.orElse at h
  cases h1 : t₁ o with
  | some io' =>
    rw [h1] at h
    cases h
    exact h₁ o _ h1
  | none =>
    rw [h1] at h
    exact h₂ o io h

theorem InlineTbl.orElse_covers {O : Ops S} {t₁ t₂ : InlineTbl O} {o : O.Op}
    (h : t₁.Covers o ∨ t₂.Covers o) : (t₁.orElse t₂).Covers o := by
  unfold InlineTbl.Covers InlineTbl.orElse
  cases h1 : t₁ o with
  | some io => simp
  | none =>
    rcases h with h | h
    · exact absurd h1 h
    · simpa [InlineTbl.Covers] using h

/-- Override `E`'s `.op` hole by the table entries. -/
@[expose] def withInlineE {O : Ops S} (E : ExtCode O) (t : InlineTbl O) : ExtCode O :=
  { E with
    op := fun o ga la => match t o with
      | some io => io.code ga la
      | none => E.op o ga la
    opLen := fun o la => match t o with
      | some io => io.len la
      | none => E.opLen o la
    opReq := fun o ra => match t o with
      | some io => io.req ra
      | none => E.opReq o ra
    opX := fun o v => match t o with
      | some io => io.x v
      | none => E.opX o v }

@[simp] theorem withInlineE_opX_some {O : Ops S} (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    {io : InlineOp O o} (h : t o = some io) (v : (O.dom o).denote) :
    (withInlineE E t).opX o v = io.x v := by
  simp [withInlineE, h]

@[simp] theorem withInlineE_opX_none {O : Ops S} (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    (h : t o = none) (v : (O.dom o).denote) :
    (withInlineE E t).opX o v = E.opX o v := by
  simp [withInlineE, h]

@[simp] theorem withInlineE_opLen_some {O : Ops S} (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    {io : InlineOp O o} (h : t o = some io) (la : Nat) :
    (withInlineE E t).opLen o la = io.len la := by
  simp [withInlineE, h]

@[simp] theorem withInlineE_opLen_none {O : Ops S} (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    (h : t o = none) (la : Nat) :
    (withInlineE E t).opLen o la = E.opLen o la := by
  simp [withInlineE, h]

@[simp] theorem withInlineE_opReq_some {O : Ops S} (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    {io : InlineOp O o} (h : t o = some io) (ra : Nat) :
    (withInlineE E t).opReq o ra = io.req ra := by
  simp [withInlineE, h]

@[simp] theorem withInlineE_opReq_none {O : Ops S} (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    (h : t o = none) (ra : Nat) :
    (withInlineE E t).opReq o ra = E.opReq o ra := by
  simp [withInlineE, h]

/-- **`ExtOKOn` transfer**: with `E` correct on `P` (and on all loop fields), the override is
correct on `P ∨ covered`, under any macro table `M`. -/
theorem extOKOn_withInlineE {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {P : O.Op → Prop} (E : ExtCode O) (t : InlineTbl O)
    (hE : ExtOKOn P w M enc B E) (ht : t.OK w enc B) :
    ExtOKOn (fun o => t.Covers o ∨ P o) w M enc B (withInlineE E t) where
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

/-- Covered-only form (`E` contributes just its loop fields): `ExtOKOn t.Covers`. -/
theorem extOKOn_withInlineE_covers {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (E : ExtCode O) (t : InlineTbl O)
    (hE : ExtOKOn (fun _ => False) w M enc B E) (ht : t.OK w enc B) :
    ExtOKOn t.Covers w M enc B (withInlineE E t) := by
  have h := extOKOn_withInlineE E t hE ht
  exact { findB_ok := h.findB_ok, anyB_ok := h.anyB_ok, mapB_ok := h.mapB_ok,
          foldrB_ok := h.foldrB_ok,
          op_ok := fun o a ga la ra Xa hc hA => h.op_ok o a ga la ra Xa (Or.inl hc) hA }

end Computational.Proofs.WordRAM.Compile.InlineOps
