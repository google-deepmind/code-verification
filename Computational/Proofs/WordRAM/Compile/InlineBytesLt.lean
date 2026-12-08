/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BytesLt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline `bytesLtOp` entry (lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBytesLt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps)
open ExprCompile (codeUn)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineConvOps (unaryDetBT4_both)
open Templates.BytesLt (ltFin ltFin_length ltExtra ltFin_detBT4 ltIters ltIters_le_left ltIters_le_right)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def ltX (m n : ℕ+) (v : ((atomicPureOps ℓ Pt).dom (.bytesLtOp m n)).denote) : Nat := ltExtra v.1 v.2

@[expose] def atomicBytesLtTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bytesLtOp m n => some ⟨fun ga la => codeUn ga la (fun _ dst oF => ltFin w dst oF), (· + 85), opReq, ltX ℓ Pt m n⟩
  | _ => none

private theorem atomicBytesLtTbl_both (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp} {io : InlineOp (atomicPureOps ℓ Pt) o}
    (h : atomicBytesLtTbl ℓ Pt w o = some io) : io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with
  | bytesLtOp m n =>
    cases h
    exact unaryDetBT4_both (ltFin w) 85 (ltFin_length w) (ltX ℓ Pt m n)
      fun {_ι} {spec} _ _ {M} p dst room oF hb v hrm hblk =>
        (ltFin_detBT4 (spec := spec) (M := M) v.1 v.2 hb dst room oF hrm hw hblk).mono
          (fun _ ⟨h1, ⟨_, hbx, hx2, ⟨_, _, hBx⟩, ⟨_, _, hBy⟩⟩⟩ => ⟨h1, hbx, hx2, hBx, hBy⟩)
          (fun _ _ _ _ ⟨hq, hfp, hhp, hmem⟩ => ⟨hq, hfp, by rw [hhp], by rw [hhp]; omega,
            fun _ _ hne => by rw [hmem, Function.update_of_ne hne], by show _ = _; rw [hmem, Function.update_self]; rfl⟩)
          le_rfl (fun _ _ _ => le_rfl) le_rfl
  | _ => cases h

theorem atomicBytesLtTbl_OK (w B : Nat) (hw : 16 ≤ w) : (atomicBytesLtTbl ℓ Pt w).OK w sE B :=
  fun _ _ h => (atomicBytesLtTbl_both ℓ Pt w B hw h).1
theorem atomicBytesLtTbl_OKT (w B : Nat) (hw : 16 ≤ w) : InlineTbl.OKT w sE B (atomicBytesLtTbl ℓ Pt w) :=
  fun _ _ h => (atomicBytesLtTbl_both ℓ Pt w B hw h).2
omit [BitCodec Pt] in
theorem atomicBytesLtTbl_covers (w : Nat) (m n : ℕ+) : (atomicBytesLtTbl ℓ Pt w).Covers (.bytesLtOp m n) :=
  Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicBytesLtTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ m n v, (atomicPureOps ℓ Pt).ioW (.bytesLtOp m n) v ≤ s (.bytesLtOp m n) v) :
    TblBnd (atomicBytesLtTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 85 N (fun _ => 44) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | bytesLtOp m n =>
      cases h
      exact TblBnd.unEntry (fun v => by
        have hK := ltIters_le_left v.1 v.2; have hK' := ltIters_le_right v.1 v.2
        have hio : (1 + ((v.1.length + 31) / 32 + 1) + ((v.2.length + 31) / 32 + 1)) + 1 ≤ s (.bytesLtOp m n) v := hs m n v
        show ltExtra v.1 v.2 ≤ 1377 * (atomicPureOps ℓ Pt).cost (.bytesLtOp m n) + 1377 * s (.bytesLtOp m n) v
        unfold ltExtra; generalize ltIters v.1 v.2 = K at hK hK'; omega) (by omega) le_rfl
        fun _ dst oF hd ho => ⟨ltFin_length w dst oF, by widesum_auto⟩
    | _ => cases h

end Computational.Proofs.WordRAM.Compile.InlineBytesLt
