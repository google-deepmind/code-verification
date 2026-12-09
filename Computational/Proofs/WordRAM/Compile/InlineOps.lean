/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompileOn  -- proof-setup: allow-public-import

/-! # Inline-op table (`InlineOp`, `InlineTbl`, `withInlineE`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineOps

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open ExprCompile (Gen GenOK ExtCode)
open ExprCompileOn (ExtOKOn)

variable {S : Sig} {O : Ops S}

structure InlineOp (O : Ops S) (o : O.Op) where
  code : Gen → Nat → Gen
  len : Nat → Nat
  req : Nat → Nat
  x : (O.dom o).denote → Nat

@[expose] def InlineOp.OK {o : O.Op} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (B : Nat) (io : InlineOp O o) : Prop :=
  ∀ (M : RAMMacros) {Γ : List (Ty S)} (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat), GenOK w M enc B ga la ra Xa a →
    GenOK w M enc B (io.code ga la) (io.len la) (io.req ra) (fun ρ => Xa ρ + io.x (a.eval ρ))
      (Expr.op o a)

abbrev InlineTbl (O : Ops S) : Type := (o : O.Op) → Option (InlineOp O o)

@[expose] def InlineTbl.orElse (t₁ t₂ : InlineTbl O) : InlineTbl O := fun o =>
  match t₁ o with | some io => some io | none => t₂ o

@[expose] def InlineTbl.OK (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (B : Nat)
    (t : InlineTbl O) : Prop :=
  ∀ (o : O.Op) (io : InlineOp O o), t o = some io → io.OK w enc B

@[expose] def InlineTbl.Covers (t : InlineTbl O) (o : O.Op) : Prop := t o ≠ none

theorem InlineTbl.orElse_OK {w B : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t₁ t₂ : InlineTbl O} (h₁ : t₁.OK w enc B) (h₂ : t₂.OK w enc B) :
    (t₁.orElse t₂).OK w enc B := fun o io h => by
  unfold InlineTbl.orElse at h
  cases h1 : t₁ o <;> rw [h1] at h
  · exact h₂ o io h
  · cases h; exact h₁ o _ h1

theorem InlineTbl.orElse_covers {t₁ t₂ : InlineTbl O} {o : O.Op}
    (h : t₁.Covers o ∨ t₂.Covers o) : (t₁.orElse t₂).Covers o := by
  unfold InlineTbl.Covers InlineTbl.orElse
  cases h1 : t₁ o with
  | some _ => exact Option.some_ne_none _
  | none => exact h.elim (absurd h1) id

@[expose] def withInlineE (E : ExtCode O) (t : InlineTbl O) : ExtCode O :=
  { E with
    op := fun o ga la => match t o with | some io => io.code ga la | none => E.op o ga la
    opLen := fun o la => match t o with | some io => io.len la | none => E.opLen o la
    opReq := fun o ra => match t o with | some io => io.req ra | none => E.opReq o ra
    opX := fun o v => match t o with | some io => io.x v | none => E.opX o v }

@[simp] theorem withInlineE_opX_some (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    {io : InlineOp O o} (h : t o = some io) (v : (O.dom o).denote) :
    (withInlineE E t).opX o v = io.x v := by simp [withInlineE, h]

@[simp] theorem withInlineE_opX_none (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    (h : t o = none) (v : (O.dom o).denote) :
    (withInlineE E t).opX o v = E.opX o v := by simp [withInlineE, h]

@[simp] theorem withInlineE_opLen_some (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    {io : InlineOp O o} (h : t o = some io) (la : Nat) :
    (withInlineE E t).opLen o la = io.len la := by simp [withInlineE, h]

@[simp] theorem withInlineE_opLen_none (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    (h : t o = none) (la : Nat) :
    (withInlineE E t).opLen o la = E.opLen o la := by simp [withInlineE, h]

@[simp] theorem withInlineE_opReq_some (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    {io : InlineOp O o} (h : t o = some io) (ra : Nat) :
    (withInlineE E t).opReq o ra = io.req ra := by simp [withInlineE, h]

@[simp] theorem withInlineE_opReq_none (E : ExtCode O) (t : InlineTbl O) {o : O.Op}
    (h : t o = none) (ra : Nat) :
    (withInlineE E t).opReq o ra = E.opReq o ra := by simp [withInlineE, h]

theorem extOKOn_withInlineE {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {P : O.Op → Prop} (E : ExtCode O) (t : InlineTbl O)
    (hE : ExtOKOn P w M enc B E) (ht : t.OK w enc B) :
    ExtOKOn (fun o => t.Covers o ∨ P o) w M enc B (withInlineE E t) where
  findB_ok := hE.findB_ok; anyB_ok := hE.anyB_ok; mapB_ok := hE.mapB_ok; foldrB_ok := hE.foldrB_ok
  op_ok o a ga la ra Xa hP hA := by
    dsimp only [withInlineE]
    cases h : t o with
    | some io => exact ht o io h M a ga la ra Xa hA
    | none => exact hE.op_ok o a ga la ra Xa (hP.resolve_left (not_not.mpr h)) hA

theorem extOKOn_withInlineE_covers {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (E : ExtCode O) (t : InlineTbl O)
    (hE : ExtOKOn (fun _ => False) w M enc B E) (ht : t.OK w enc B) :
    ExtOKOn t.Covers w M enc B (withInlineE E t) :=
  let h := extOKOn_withInlineE E t hE ht
  { h with op_ok := fun o a ga la ra Xa hc hA => h.op_ok o a ga la ra Xa (Or.inl hc) hA }

end Computational.Proofs.WordRAM.Compile.InlineOps
