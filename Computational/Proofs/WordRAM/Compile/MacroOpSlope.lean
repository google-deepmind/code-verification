/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSitesBudget  -- proof-setup: allow-public-import

/-!
# Sharp per-op marshalling slopes for the word-codec macro table (`MacroOpSlope`, E8.3 prototype)

Untrusted. `MacroE2E.opTableOKHonest_word54` charges every macro-call `.op o` at the *global*
slope `kappa54 = 31162 = 2 * (4 * 54² + 68 * 54 + 245)`, where `54` is the largest type-node count
of *any* `atomicPureOps` signature (`spqrStateSplit`). The macro extra time `macroOpX` is pure
marshalling (serializer + deserializer + heap growth; the op body is the `B * O.cost o` part), and
its exact shape only depends on the node counts of *this* op's own signature:

* `wordMacroSpec_opX_le_split` (generic, any lawful `SigCodec`): with `nd = tyNodes (O.dom o)`,
  `nc = tyNodes (O.cod o)`,
  `macroOpX ≤ (21 + 2 nd) + (FS nd + 13) * (O.dom o).io x + (FD nc + 13) * (O.cod o).io y`.
  This is a two-slope bound: a per-op constant plus per-I/O-word slopes on operand and result.
* `pqE_opX_le_split`: the same for the PQXDH base code `pqE w hw` (definitional transfer).
* `pqLin_nodes`: every `opLinB` operator (the T1 op universe: every T1 program phase passes
  `compOpsB (opBlobB 2)`, and `opBlobB` implies `opLinB` off literals / appends) has
  `nd ≤ 18`, `nc ≤ 18` (kernel case split).
* `pqE_opTableOKHonestOn_lin`: hence an honest op table on `opLinB` ops at slope
  `kappaLin = FD 18 + 13 = 1377` (vs `31162`), absorbing the fixed term into `57 ≤ 57 * dom.io`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroOpSlope

open _root_.ReductionDsl (Sig Ty Ops SigCodec AtomicPureOp pqAtomicSig pqAtomicOps pqAtomicSamplers)
open _root_.MainSecurity (BitCodec packBits)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes SigCodec.Lawful)
open Computational.Proofs.WordRAM.Compile.MacroExt (macroW0 macroOpX macroExtCode)
open Computational.Proofs.WordRAM.Compile.MacroWordSpec (wordMacroSpec LeafIO FS FD
  serNoTbl_time_le desNoTbl_time_alloc_le serNoTbl_words_le outW_le_any)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat (serNoTbl desNoTbl serNoTbl_stk_le)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (OpTableOKHonestOn)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)

/-! ## 1. Generic two-slope bound -/

section Generic

variable {S : Sig} [SigCodec S] {O : Ops S}

/-- **Two-slope macro-call bound.** Per-op constant `21 + 2 nd` plus per-I/O-word slopes
`FS nd + 13` (operand) and `FD nc + 13` (result), where `nd`, `nc` are the node counts of *this*
op's signature. -/
theorem wordMacroSpec_opX_le_split (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S)
    (hL : LeafIO S) (idE : O.Op → Nat) (decE : Nat → Option O.Op)
    (hdec : ∀ o, decE (idE o) = some o) (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl)
    (o : O.Op) (x : (O.dom o).denote) :
    macroOpX (wordMacroSpec w hw hS hL idE decE hdec hno o) x ≤
      21 + 2 * tyNodes (O.dom o) + (FS (tyNodes (O.dom o)) + 13) * (O.dom o).io x +
        (FD (tyNodes (O.cod o)) + 13) * (O.cod o).io (O.eval o x) := by
  have h64 : 64 ≤ w := hw
  have hw0 : 0 < w := by omega
  have hl : macroOpX (wordMacroSpec w hw hS hL idE decE hdec hno o) x =
      21 + (serNoTbl w hw0 (O.dom o) (hno o).1).time x +
        (desNoTbl w hw0 (O.cod o) (hno o).2).time (O.eval o x) +
        (serNoTbl w hw0 (O.dom o) (hno o).1).stk + (serNoTbl w hw0 (O.dom o) (hno o).1).words x +
        (packBits w (@BitCodec.encode _ ((O.cod o).wordCodec w) (O.eval o x))).length +
        (desNoTbl w hw0 (O.cod o) (hno o).2).alloc (O.eval o x) := rfl
  have ht := serNoTbl_time_le h64 hL hw0 (O.dom o) (hno o).1 x
  have hs := serNoTbl_stk_le w hw0 (O.dom o) (hno o).1
  have hwd := serNoTbl_words_le h64 hL hw0 (O.dom o) (hno o).1 x
  have hd := desNoTbl_time_alloc_le h64 hL hw0 (O.cod o) (hno o).2 (O.eval o x)
  have ho := outW_le_any h64 hL (O.cod o) (O.eval o x)
  rw [hl, Nat.add_mul, Nat.add_mul]
  omega

end Generic

/-! ## 2. The PQXDH base code -/

open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqE pqLawful)
open Computational.Proofs.WordRAM.Compile.MacroWordSpecSum (macroOpX_sum_eq decL decL_enc)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (atomicLeafIO_empty pqAtomicOps_shape)
open Computational.Proofs.WordRAM.Compile.PqOpCode (pqOpEnc pqOpDec pqOpDec_enc')

/-- **`pqE` two-slope bound** (definitional transfer of `wordMacroSpec_opX_le_split`). -/
theorem pqE_opX_le_split (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (x : (pqAtomicOps.dom o).denote) :
    (pqE w hw).opX o x ≤
      21 + 2 * tyNodes (pqAtomicOps.dom o) +
        (FS (tyNodes (pqAtomicOps.dom o)) + 13) * (pqAtomicOps.dom o).io x +
        (FD (tyNodes (pqAtomicOps.cod o)) + 13) * (pqAtomicOps.cod o).io (pqAtomicOps.eval o x) :=
  (macroOpX_sum_eq (X := pqAtomicSamplers) w (show macroW0 ≤ w from hw) pqLawful
      (atomicLeafIO_empty 0) pqOpEnc pqOpDec pqOpDec_enc' pqAtomicOps_shape.noTbl o x).trans_le
    (wordMacroSpec_opX_le_split (O := pqAtomicOps) w (show macroW0 ≤ w from hw) pqLawful
      (atomicLeafIO_empty 0) (fun o => pqOpEnc (.inl o)) (decL (O := pqAtomicOps) (X := pqAtomicSamplers) pqOpDec)
      (decL_enc (O := pqAtomicOps) (X := pqAtomicSamplers) pqOpEnc pqOpDec pqOpDec_enc') pqAtomicOps_shape.noTbl
      o x)

/-! ## 3. Node counts on the `opLinB` universe and the sharp honest table -/

/-- Every `opLinB` operator has at most `18` type nodes in its domain and codomain (max attained by
`partneredInnerBytes`: `nd = 18`; `parsePreKeyWire`: `nc = 17`). Node counts never inspect the
`ℕ+` width parameters, so each case closes by `Nat.ble` evaluation. -/
theorem pqLin_nodes : ∀ o : AtomicPureOp, opLinB o = true →
    tyNodes (pqAtomicOps.dom o) ≤ 18 ∧ tyNodes (pqAtomicOps.cod o) ≤ 18 := by
  intro o h
  cases o <;> first
    | (exact absurd h (by decide))
    | exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- Sharp slope on `opLinB`: `21 + 2·18 + FS 18 + 13 = 1349 ≤ 1377 = FD 18 + 13`. -/
abbrev kappaLin : Nat := 1377

/-- **Honest op table on `opLinB` at slope `kappaLin = 1377`** (vs `kappa54 = 31162`, a `22.6×`
improvement), with no change to the op implementation: the macro extra time is pure marshalling,
linear in the operand/result I/O size with a slope set by *this* op's node counts. -/
theorem pqE_opTableOKHonestOn_lin (w : Nat) (hw : 64 ≤ w) :
    OpTableOKHonestOn (pqE w hw).opX (fun o => opLinB o = true) kappaLin := by
  intro o ho x
  show (pqE w hw).opX o x ≤ 1377 * pqAtomicOps.honestCost o x
  have hb := pqE_opX_le_split w hw o x
  obtain ⟨hnd, hnc⟩ := pqLin_nodes o ho
  have hiod := Computational.Proofs.WordRAM.Compile.MacroWordSpec.io_pos (atomicLeafIO_empty 0)
    (pqAtomicOps.dom o) (pqAtomicOps_shape.noTbl o).1 x
  have hFS := Computational.Proofs.WordRAM.Compile.MacroWordSpec.FS_mono hnd
  have hFD := Computational.Proofs.WordRAM.Compile.MacroWordSpec.FD_mono hnc
  have e18 : FS 18 = 1279 := rfl
  have f18 : FD 18 = 1364 := rfl
  have hd : (FS (tyNodes (pqAtomicOps.dom o)) + 13) * (pqAtomicOps.dom o).io x ≤
      1292 * (pqAtomicOps.dom o).io x := Nat.mul_le_mul_right _ (by omega)
  have hc : (FD (tyNodes (pqAtomicOps.cod o)) + 13) * (pqAtomicOps.cod o).io (pqAtomicOps.eval o x) ≤
      1377 * (pqAtomicOps.cod o).io (pqAtomicOps.eval o x) := Nat.mul_le_mul_right _ (by omega)
  have hcost : pqAtomicOps.honestCost o x =
      pqAtomicOps.cost o + ((pqAtomicOps.dom o).io x +
        (pqAtomicOps.cod o).io (pqAtomicOps.eval o x)) := rfl
  rw [hcost, Nat.mul_add, Nat.mul_add]
  have : 57 ≤ 57 * (pqAtomicOps.dom o).io x := Nat.le_mul_of_pos_right _ hiod
  omega

end Computational.Proofs.WordRAM.Compile.MacroOpSlope
