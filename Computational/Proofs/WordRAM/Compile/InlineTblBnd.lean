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

/-!
# Static bounds of inline tables (`InlineTblBnd`)

Untrusted, proofs-only. `TblBnd t X R L N W` packages the four static obligations every
inline-table entry carries into the form-1 budget chain: extra time `io.x v ≤ X o v`, window
`io.req ra ≤ ra + R`, code length `io.len la ≤ la + L`, and wide-field bits `GenW N … (W o + La)`.
`TblBnd` is closed under `InlineTbl.orElse` and monotone, so per-family tables (blob equality, word
ops, literals, `finVal`, bit-stream ops) combine without re-proving. Transfers to the consumers:
`withInlineE_opTableOKSize` (`OpTableOKSize`, the only place op time enters the budget),
`withInlineE_extR` (`ExtR`), `withInlineE_extL` (`ExtL`), `withInlineE_extWOp` (`ExtWOp`), each
from the fallback `E`'s fact plus `TblBnd`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.InlineTblBnd

open _root_.ReductionDsl (Sig Ops)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp genW_mono_L)

variable {S : Sig} {O : Ops S}

/-- **Static bounds of an inline table**: extra time `X`, window `+R`, length `+L`, and `W o` wide
bits at small-field cap `N`. -/
structure TblBnd (t : InlineTbl O) (X : (o : O.Op) → (O.dom o).denote → Nat)
    (R L N : Nat) (W : O.Op → Nat) : Prop where
  x_le : ∀ o (io : InlineOp O o), t o = some io → ∀ v, io.x v ≤ X o v
  req_le : ∀ o (io : InlineOp O o), t o = some io → ∀ ra, io.req ra ≤ ra + R
  len_le : ∀ o (io : InlineOp O o), t o = some io → ∀ la, io.len la ≤ la + L
  genW : ∀ o (io : InlineOp O o), t o = some io → ∀ (ga : Gen) (la ra La : Nat),
    GenW N ga la ra La → GenW N (io.code ga la) (io.len la) (io.req ra) (W o + La)

/-- Case split of an `orElse` lookup. -/
theorem orElse_some {t₁ t₂ : InlineTbl O} {o : O.Op} {io : InlineOp O o}
    (h : t₁.orElse t₂ o = some io) : t₁ o = some io ∨ t₂ o = some io := by
  unfold InlineTbl.orElse at h
  cases h1 : t₁ o with
  | some io' => rw [h1] at h; exact Or.inl h
  | none => rw [h1] at h; exact Or.inr h

theorem TblBnd.mono {t : InlineTbl O} {X X' : (o : O.Op) → (O.dom o).denote → Nat}
    {R R' L L' N : Nat} {W W' : O.Op → Nat} (h : TblBnd t X R L N W)
    (hX : ∀ o v, X o v ≤ X' o v) (hR : R ≤ R') (hL : L ≤ L') (hW : ∀ o, W o ≤ W' o) :
    TblBnd t X' R' L' N W' where
  x_le o io hio v := (h.x_le o io hio v).trans (hX o v)
  req_le o io hio ra := (h.req_le o io hio ra).trans (by omega)
  len_le o io hio la := (h.len_le o io hio la).trans (by omega)
  genW o io hio ga la ra La hA :=
    genW_mono_L (h.genW o io hio ga la ra La hA) (Nat.add_le_add_right (hW o) La)

/-- `TblBnd` is closed under `orElse` (common bounds). -/
theorem TblBnd.orElse {t₁ t₂ : InlineTbl O} {X : (o : O.Op) → (O.dom o).denote → Nat}
    {R L N : Nat} {W : O.Op → Nat} (h₁ : TblBnd t₁ X R L N W) (h₂ : TblBnd t₂ X R L N W) :
    TblBnd (t₁.orElse t₂) X R L N W where
  x_le o io hio v := by
    rcases orElse_some hio with h | h
    · exact h₁.x_le o io h v
    · exact h₂.x_le o io h v
  req_le o io hio ra := by
    rcases orElse_some hio with h | h
    · exact h₁.req_le o io h ra
    · exact h₂.req_le o io h ra
  len_le o io hio la := by
    rcases orElse_some hio with h | h
    · exact h₁.len_le o io h la
    · exact h₂.len_le o io h la
  genW o io hio ga la ra La hA := by
    rcases orElse_some hio with h | h
    · exact h₁.genW o io h ga la ra La hA
    · exact h₂.genW o io h ga la ra La hA

/-- The empty table satisfies every bound. -/
theorem TblBnd.none {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat}
    {W : O.Op → Nat} : TblBnd (O := O) (fun _ => Option.none) X R L N W where
  x_le _ _ h := by cases h
  req_le _ _ h := by cases h
  len_le _ _ h := by cases h
  genW _ _ h := by cases h

/-! ## Transfers to the budget-chain consumers -/

/-- **Op-time transfer**: the override meets the size-cost table on `covered ∨ P` when `E` meets it
on `P` and the table's time bound is the same size-cost form. -/
theorem withInlineE_opTableOKSize (E : ExtCode O) (t : InlineTbl O) {P : O.Op → Prop}
    {κc κw : Nat} {sz : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (hE : OpTableOKSize E.opX P κc κw sz)
    (ht : TblBnd t (fun o v => κc * O.cost o + κw * sz o v) R L N W) :
    OpTableOKSize (withInlineE E t).opX (fun o => t.Covers o ∨ P o) κc κw sz := by
  intro o ho x
  cases h : t o with
  | some io =>
    rw [InlineOps.withInlineE_opX_some E t h]
    exact ht.x_le o io h x
  | none =>
    rw [InlineOps.withInlineE_opX_none E t h]
    rcases ho with hc | hp
    · exact absurd h hc
    · exact hE o hp x

/-- Covered-only form of `withInlineE_opTableOKSize` (no fallback obligation). -/
theorem withInlineE_opTableOKSize_covers (E : ExtCode O) (t : InlineTbl O)
    {κc κw : Nat} {sz : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (ht : TblBnd t (fun o v => κc * O.cost o + κw * sz o v) R L N W) :
    OpTableOKSize (withInlineE E t).opX t.Covers κc κw sz := by
  intro o ho x
  have h := withInlineE_opTableOKSize E t (P := fun _ => False) (fun _ h _ => h.elim) ht o
    (Or.inl ho) x
  exact h

/-- **Window transfer** (`ExtR`). -/
theorem withInlineE_extR (E : ExtCode O) (t : InlineTbl O) {C : Nat}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (hE : ExtR C E) (ht : TblBnd t X R L N W) (hR : R ≤ C) : ExtR C (withInlineE E t) where
  findB := hE.findB
  anyB := hE.anyB
  mapB := hE.mapB
  foldrB := hE.foldrB
  op o ra := by
    cases h : t o with
    | some io =>
      rw [InlineOps.withInlineE_opReq_some E t h]
      exact (ht.req_le o io h ra).trans (by omega)
    | none =>
      rw [InlineOps.withInlineE_opReq_none E t h]
      exact hE.op o ra

/-- **Length transfer** (`ExtL`). -/
theorem withInlineE_extL (E : ExtCode O) (t : InlineTbl O) {C : Nat}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (hE : ExtL C E) (ht : TblBnd t X R L N W) (hL : L ≤ C) : ExtL C (withInlineE E t) where
  findB := hE.findB
  anyB := hE.anyB
  mapB := hE.mapB
  foldrB := hE.foldrB
  op o la := by
    cases h : t o with
    | some io =>
      rw [InlineOps.withInlineE_opLen_some E t h]
      exact (ht.len_le o io h la).trans (by omega)
    | none =>
      rw [InlineOps.withInlineE_opLen_none E t h]
      exact hE.op o la

/-- **Width transfer** (`ExtWOp`): the table's wide bits must fit `opW`. -/
theorem withInlineE_extWOp (E : ExtCode O) (t : InlineTbl O) {N : Nat} {opW : O.Op → Nat}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {R L : Nat} {W : O.Op → Nat}
    (hE : ExtWOp N opW E) (ht : TblBnd t X R L N W) (hW : ∀ o, W o ≤ opW o) :
    ExtWOp N opW (withInlineE E t) where
  findB := hE.findB
  anyB := hE.anyB
  mapB := hE.mapB
  foldrB := hE.foldrB
  op o ga la ra La hA := by
    show GenW N (match t o with | some io => io.code ga la | none => E.op o ga la)
      (match t o with | some io => io.len la | none => E.opLen o la)
      (match t o with | some io => io.req ra | none => E.opReq o ra) (opW o + La)
    cases h : t o with
    | some io =>
      exact genW_mono_L (ht.genW o io h ga la ra La hA) (Nat.add_le_add_right (hW o) La)
    | none => exact hE.op o ga la ra La hA

end Computational.Proofs.WordRAM.Compile.InlineTblBnd
