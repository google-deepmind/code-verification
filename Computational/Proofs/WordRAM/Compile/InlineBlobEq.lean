/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LoopBaseExt  -- proof-setup: allow-public-import

/-!
# Inline blob-equality entries (lane L1a)

Untrusted. The length-first in-RAM `codeBlobEq` generator of `Templates/BlobEqW` is already
macro-free; `gen_blobEq` is stated for an arbitrary macro table `M`. This file repackages any
`BlobEqSpec` table as an `InlineTbl` and proves it `OK`; `atomicBlobEqTbl` is the instance for
`AtomicPureOp` (`pbytesEq`, `bytesEq`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBlobEq

open _root_.ReductionDsl (Sig Ops AtomicPureOp atomicSig atomicPureOps)
open _root_.MainSecurity (BitCodec)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec codeBlobEq gen_blobEq
  atomicPureBlobEq?)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)

variable {S : Sig} {O : Ops S}

/-- The inline entry of a blob-equality op. -/
@[expose] def blobEqOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : BlobEqSpec enc o) : InlineOp O o where
  code := codeBlobEq w
  len := fun la => la + 48
  req := opReq
  x := sp.extra w

/-- Inline table from a `BlobEqSpec` table. -/
@[expose] def blobEqTbl (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) : InlineTbl O := fun o =>
  (spec? o).map (blobEqOp w)

theorem blobEqOp_OK (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : BlobEqSpec enc o) : (blobEqOp w sp).OK w enc B :=
  fun _M _Γ a ga la ra Xa hA => gen_blobEq o sp a ga la ra Xa hA

theorem blobEqTbl_OK (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) : (blobEqTbl w spec?).OK w enc B := by
  intro o io h
  unfold blobEqTbl at h
  cases hs : spec? o with
  | none => rw [hs] at h; cases h
  | some sp =>
    rw [hs] at h
    cases h
    exact blobEqOp_OK w B sp

theorem blobEqTbl_covers (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) {o : O.Op} {sp : BlobEqSpec enc o}
    (h : spec? o = some sp) : (blobEqTbl w spec?).Covers o := by
  simp [InlineTbl.Covers, blobEqTbl, h]

/-- `AtomicPureOp` instance (`pbytesEq`, `bytesEq`). -/
@[expose] def atomicBlobEqTbl (w ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    InlineTbl (atomicPureOps ℓ Pt) :=
  blobEqTbl w (atomicPureBlobEq? ℓ Pt)

theorem atomicBlobEqTbl_OK (w B ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    (atomicBlobEqTbl w ℓ Pt).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  blobEqTbl_OK w B _

/-- The loop base contributes all bounded-loop fields under **any** macro table `M` (its loop
templates never issue macro calls); its `.op` hole is a placeholder, hence `ExtOKOn ⊥`. -/
theorem loopBase_extOKOn {w B : Nat} {M : _root_.MainSecurity.RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (hB : 28 ≤ B) :
    Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn (fun _ => False) w M enc B (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase O) where
  findB_ok K l q _ _ _ _ _ _ _ _ hl hq := Computational.Proofs.WordRAM.Compile.Templates.ListSearch.gen_findB K l q hl hq (by omega)
  anyB_ok K l q _ _ _ _ _ _ _ _ hl hq := Computational.Proofs.WordRAM.Compile.Templates.ListSearch.gen_anyB K l q hl hq (by omega)
  mapB_ok K l f _ _ _ _ _ _ _ _ hl hf := Computational.Proofs.WordRAM.Compile.Templates.ListMap.gen_mapB K l f hl hf hB
  foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf := Computational.Proofs.WordRAM.Compile.Templates.ListMap.gen_foldrB K l z f hl hz hf (by omega)
  op_ok _ _ _ _ _ _ h _ := h.elim

/-- **Macro-free `ExtCode` from an inline table**: loop templates plus table entries; correct on
exactly the covered ops under any macro table (in particular `RAMMacros.none`). -/
@[expose] def inlineE (t : InlineTbl O) : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O :=
  Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase O) t

theorem inlineE_extOKOn {w B : Nat} {M : _root_.MainSecurity.RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (t : InlineTbl O) (hB : 28 ≤ B)
    (ht : t.OK w enc B) : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn t.Covers w M enc B (inlineE t) :=
  Computational.Proofs.WordRAM.Compile.InlineOps.extOKOn_withInlineE_covers _ t (loopBase_extOKOn hB) ht

end Computational.Proofs.WordRAM.Compile.InlineBlobEq
