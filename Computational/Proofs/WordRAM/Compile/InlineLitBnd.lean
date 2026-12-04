/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineLitOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import

/-!
# Static bounds of the literal table (lane L1e)

Untrusted. `atomicLitTbl_tblBnd`: the literal table `atomicLitTbl w K` (`64 ≤ w`) meets
`TblBnd … (fun o v => 1377 * cost o + 1377 * s o v) 7 (litL K) N (fun o => 62 * cost o)` for
every size function `s` and every small-field cap `N ≥ 15`. The code-length bound
`litL K = 4 * ((9 K + 1) / 64) + 14` is constant in the op (`litL 32 = litL 35 = 30`).
`atomicLitTbl_tblBnd_K`: the same with the constant width `W = fun _ => litWK K`
(`litWK K = 54 K + 10`, `litWK 36 = 1954`, independent of `w` and of the phantom width `m`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineLitBnd

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp atomicPureOps)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl litL atomicLitTbl_x_le
  atomicLitTbl_req_le atomicLitTbl_len_le_const atomicLitTbl_genW atomicLitTbl_cases
  litW_litWords_le finW_lit litWords)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

/-- **`TblBnd` of the literal table** (any `s`, any `N ≥ 15`, `64 ≤ w`): `R = 7`,
`L = litL K`, `W o = 62 * cost o`. -/
theorem atomicLitTbl_tblBnd (w K : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicLitTbl ℓ Pt w K)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 (litL K) N
      (fun o => 62 * (atomicPureOps ℓ Pt).cost o) where
  x_le o io h v := atomicLitTbl_x_le ℓ Pt w K hw o io h v (s o v)
  req_le o io h ra := atomicLitTbl_req_le ℓ Pt w K hw o io h ra
  len_le o io h la := atomicLitTbl_len_le_const ℓ Pt w K hw o io h la
  genW o io h ga la ra La hA := by
    have h' := atomicLitTbl_genW ℓ Pt w K (by omega) hN o io h ga la ra La hA
    rw [Nat.add_comm] at h'
    exact h'

/-! ## Constant width bound -/

/-- Constant wide-bit bound of a literal entry of `≤ K` bytes: `6 * (9 K + 1) + 4`, independent of
the phantom width `m` and of the word size `w`. -/
@[expose] def litWK (K : Nat) : Nat := 54 * K + 10

theorem litWK_36 : litWK 36 = 1954 := rfl

/-- **Width obligation with a constant** (`atomicLitTbl w K`, any `0 < w`, `N ≥ 15`): every entry
adds `≤ litWK K` wide-field bits (the literal has `≤ K` bytes, so `9 n + 1 ≤ 9 K + 1` codec bits
and `litW_litWords_le` gives `≤ 6 (9 K + 1) + 4`). -/
theorem atomicLitTbl_genW_K (w K : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicLitTbl ℓ Pt w K o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) (La + litWK K) := by
  obtain ⟨m, n, bs, hnK, -, hl, -, rfl, -⟩ := atomicLitTbl_cases ℓ Pt w K o io h
  have hW := litW_litWords_le hw bs
  rw [hl] at hW
  exact genW_un hA (finW_lit hN (litWords w bs)) (by unfold litWK; omega)

/-- **`TblBnd` of the literal table with constant width** `W = fun _ => litWK K` (any `s`,
`N ≥ 15`, `64 ≤ w`; `R = 7`, `L = litL K`). -/
theorem atomicLitTbl_tblBnd_K (w K : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicLitTbl ℓ Pt w K)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 (litL K) N
      (fun _ => litWK K) where
  x_le o io h v := atomicLitTbl_x_le ℓ Pt w K hw o io h v (s o v)
  req_le o io h ra := atomicLitTbl_req_le ℓ Pt w K hw o io h ra
  len_le o io h la := atomicLitTbl_len_le_const ℓ Pt w K hw o io h la
  genW o io h ga la ra La hA := by
    have h' := atomicLitTbl_genW_K ℓ Pt w K (by omega) hN o io h ga la ra La hA
    rw [Nat.add_comm] at h'
    exact h'

end Computational.Proofs.WordRAM.Compile.InlineLitBnd

-- AUTO-BRIDGE BEGIN
namespace Computational.Proofs.WordRAM.Compile.InlineLitOps
export Computational.Proofs.WordRAM.Compile.InlineLitBnd
  (atomicLitTbl_tblBnd litWK litWK_36 atomicLitTbl_genW_K atomicLitTbl_tblBnd_K)
end Computational.Proofs.WordRAM.Compile.InlineLitOps
-- AUTO-BRIDGE END
