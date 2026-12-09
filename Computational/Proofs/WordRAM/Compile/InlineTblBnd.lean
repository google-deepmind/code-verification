/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeReq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import

/-! # Static bounds of inline tables (`InlineTblBnd`) -/

public section

namespace Computational.Proofs.WordRAM.Compile.InlineTblBnd

open _root_.ReductionDsl (Sig Ops)
open ExprCompile (Gen ExtCode codeUn)
open InlineOps (InlineOp InlineTbl withInlineE)
open DynSites (OpTableOKSize)
open CodeSizeReq (ExtR)
open CodeSizeCompile (ExtL GenW FinW genW_un)
open CodeSizeDepth (ExtWOp genW_mono_L)

variable {S : Sig} {O : Ops S}

structure TblBnd (t : InlineTbl O) (X : (o : O.Op) → (O.dom o).denote → Nat) (R L N : Nat) (W : O.Op → Nat) : Prop where
  x_le : ∀ o (io : InlineOp O o), t o = some io → ∀ v, io.x v ≤ X o v
  req_le : ∀ o (io : InlineOp O o), t o = some io → ∀ ra, io.req ra ≤ ra + R
  len_le : ∀ o (io : InlineOp O o), t o = some io → ∀ la, io.len la ≤ la + L
  genW : ∀ o (io : InlineOp O o), t o = some io → ∀ (ga : Gen) (la ra La : Nat),
    GenW N ga la ra La → GenW N (io.code ga la) (io.len la) (io.req ra) (W o + La)

theorem TblBnd.of_entry {t : InlineTbl O} {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (h : ∀ o (io : InlineOp O o), t o = some io →
      (∀ v, io.x v ≤ X o v) ∧ (∀ ra, io.req ra ≤ ra + R) ∧ (∀ la, io.len la ≤ la + L) ∧
      ∀ (ga : Gen) (la ra La : Nat), GenW N ga la ra La → GenW N (io.code ga la) (io.len la) (io.req ra) (W o + La)) :
    TblBnd t X R L N W :=
  ⟨fun o io hio => (h o io hio).1, fun o io hio => (h o io hio).2.1,
   fun o io hio => (h o io hio).2.2.1, fun o io hio => (h o io hio).2.2.2⟩

theorem TblBnd.unEntry {o : O.Op} {X : (O.dom o).denote → Nat} {R L N W lf : Nat}
    {fin : Interface.Slots → Nat → Nat → List (MainSecurity.RAMInstr Interface.numRegs)} {x : (O.dom o).denote → Nat}
    (hx : ∀ v, x v ≤ X v) (hR : 2 ≤ R) (hL : lf ≤ L) (hf : FinW N fin lf 2 W) :
    let io : InlineOp O o := ⟨fun ga la => codeUn ga la fin, (· + lf), fun ra => max 2 (ra + 1), x⟩
    (∀ v, io.x v ≤ X v) ∧ (∀ ra, io.req ra ≤ ra + R) ∧ (∀ la, io.len la ≤ la + L) ∧
    ∀ (ga : Gen) (la ra La : Nat), GenW N ga la ra La → GenW N (io.code ga la) (io.len la) (io.req ra) (W + La) :=
  ⟨hx, fun _ => by dsimp only; omega, fun _ => by dsimp only; omega, fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA hf le_rfl⟩

theorem orElse_some {t₁ t₂ : InlineTbl O} {o : O.Op} {io : InlineOp O o} (h : t₁.orElse t₂ o = some io) :
    t₁ o = some io ∨ t₂ o = some io := by
  unfold InlineTbl.orElse at h; cases h1 : t₁ o <;> rw [h1] at h; exact Or.inr h; exact Or.inl h

theorem TblBnd.mono {t : InlineTbl O} {X X' : (o : O.Op) → (O.dom o).denote → Nat}
    {R R' L L' N : Nat} {W W' : O.Op → Nat} (h : TblBnd t X R L N W)
    (hX : ∀ o v, X o v ≤ X' o v) (hR : R ≤ R') (hL : L ≤ L') (hW : ∀ o, W o ≤ W' o) :
    TblBnd t X' R' L' N W' where
  x_le o io hio v := (h.x_le o io hio v).trans (hX o v)
  req_le o io hio ra := (h.req_le o io hio ra).trans (by omega)
  len_le o io hio la := (h.len_le o io hio la).trans (by omega)
  genW o io hio ga la ra La hA := genW_mono_L (h.genW o io hio ga la ra La hA) (Nat.add_le_add_right (hW o) La)

theorem TblBnd.orElse {t₁ t₂ : InlineTbl O} {X : (o : O.Op) → (O.dom o).denote → Nat}
    {R L N : Nat} {W : O.Op → Nat} (h₁ : TblBnd t₁ X R L N W) (h₂ : TblBnd t₂ X R L N W) :
    TblBnd (t₁.orElse t₂) X R L N W :=
  TblBnd.of_entry fun o io hio => (orElse_some hio).elim
    (fun h => ⟨h₁.x_le o io h, h₁.req_le o io h, h₁.len_le o io h, h₁.genW o io h⟩)
    (fun h => ⟨h₂.x_le o io h, h₂.req_le o io h, h₂.len_le o io h, h₂.genW o io h⟩)

theorem TblBnd.none {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat} :
    TblBnd (O := O) (fun _ => Option.none) X R L N W := TblBnd.of_entry fun _ _ h => nomatch h

theorem withInlineE_opTableOKSize (E : ExtCode O) (t : InlineTbl O) {P : O.Op → Prop}
    {κc κw : Nat} {sz : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (hE : OpTableOKSize E.opX P κc κw sz) (ht : TblBnd t (fun o v => κc * O.cost o + κw * sz o v) R L N W) :
    OpTableOKSize (withInlineE E t).opX (fun o => t.Covers o ∨ P o) κc κw sz := fun o ho x => by
  cases h : t o with
  | some io => rw [InlineOps.withInlineE_opX_some E t h]; exact ht.x_le o io h x
  | none => rw [InlineOps.withInlineE_opX_none E t h]; exact hE o (ho.resolve_left (not_not.mpr h)) x

theorem withInlineE_opTableOKSize_covers (E : ExtCode O) (t : InlineTbl O)
    {κc κw : Nat} {sz : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (ht : TblBnd t (fun o v => κc * O.cost o + κw * sz o v) R L N W) :
    OpTableOKSize (withInlineE E t).opX t.Covers κc κw sz := fun o ho x =>
  withInlineE_opTableOKSize E t (P := fun _ => False) (fun _ h _ => h.elim) ht o (Or.inl ho) x

theorem withInlineE_extR (E : ExtCode O) (t : InlineTbl O) {C : Nat}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (hE : ExtR C E) (ht : TblBnd t X R L N W) (hR : R ≤ C) : ExtR C (withInlineE E t) where
  findB := hE.findB; anyB := hE.anyB; mapB := hE.mapB; foldrB := hE.foldrB
  op o ra := by
    cases h : t o with
    | some io => rw [InlineOps.withInlineE_opReq_some E t h]; exact (ht.req_le o io h ra).trans (by omega)
    | none => rw [InlineOps.withInlineE_opReq_none E t h]; exact hE.op o ra

theorem withInlineE_extL (E : ExtCode O) (t : InlineTbl O) {C : Nat}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (hE : ExtL C E) (ht : TblBnd t X R L N W) (hL : L ≤ C) : ExtL C (withInlineE E t) where
  findB := hE.findB; anyB := hE.anyB; mapB := hE.mapB; foldrB := hE.foldrB
  op o la := by
    cases h : t o with
    | some io => rw [InlineOps.withInlineE_opLen_some E t h]; exact (ht.len_le o io h la).trans (by omega)
    | none => rw [InlineOps.withInlineE_opLen_none E t h]; exact hE.op o la

theorem withInlineE_extWOp (E : ExtCode O) (t : InlineTbl O) {N : Nat} {opW : O.Op → Nat}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {R L : Nat} {W : O.Op → Nat}
    (hE : ExtWOp N opW E) (ht : TblBnd t X R L N W) (hW : ∀ o, W o ≤ opW o) :
    ExtWOp N opW (withInlineE E t) where
  findB := hE.findB; anyB := hE.anyB; mapB := hE.mapB; foldrB := hE.foldrB
  op o ga la ra La hA := by
    dsimp only [withInlineE]
    cases h : t o with
    | some io => exact genW_mono_L (ht.genW o io h ga la ra La hA) (Nat.add_le_add_right (hW o) La)
    | none => exact hE.op o ga la ra La hA

end Computational.Proofs.WordRAM.Compile.InlineTblBnd
