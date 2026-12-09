/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineLitOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import

/-! # Static bounds of the literal table (lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineLitBnd

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp atomicPureOps)
open InlineTblBnd (TblBnd)
open InlineOps (InlineOp)
open ExprCompile (Gen)
open CodeSizeCompile (GenW genW_un)
open InlineLitOps (atomicLitTbl litL atomicLitTbl_cases litW_litWords_le finW_lit litWords litWords_length wordsFor_le64)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def litWK (K : Nat) : Nat := 54 * K + 10
theorem litWK_36 : litWK 36 = 1954 := rfl

theorem atomicLitTbl_genW_K (w K : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicLitTbl ℓ Pt w K o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) (La + litWK K) := by
  obtain ⟨_, n, bs, hnK, -, hl, -, rfl, -⟩ := atomicLitTbl_cases ℓ Pt w K o io h
  have hW := litW_litWords_le hw bs; rw [hl] at hW
  exact genW_un hA (finW_lit hN (litWords w bs)) (by unfold litWK; omega)

private theorem litBnd_core (w K : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) (W : AtomicPureOp → Nat)
    (hW : ∀ o m n, n ≤ K → (atomicPureOps ℓ Pt).cost o = (m : Nat) + n → 0 < (m : Nat) → 6 * (9 * n + 1) + 4 ≤ W o) :
    TblBnd (atomicLitTbl ℓ Pt w K) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 (litL K) N W :=
  TblBnd.of_entry fun o io h => by
    obtain ⟨m, n, bs, hnK, -, hl, hc, rfl, -⟩ := atomicLitTbl_cases ℓ Pt w K o io h
    have hwl := litWords_length (w := w) (by omega) bs; have h64 := wordsFor_le64 (L := 9 * n + 1) hw; have hm := m.pos
    have hdiv := Nat.div_le_div_right (c := 64) (show 9 * n + 1 ≤ 9 * K + 1 by omega)
    refine ⟨fun _ => by show 4 * (litWords w bs).length + 6 ≤ _; rw [hwl, hl, hc]; omega,
      fun _ => by show max 2 (_ + 1) ≤ _; omega,
      fun _ => by show _ + (4 * (litWords w bs).length + 6) ≤ _ + litL K; rw [hwl, hl]; unfold litL; omega,
      fun ga la ra La hA => by
        rw [Nat.add_comm]; have hlt := litW_litWords_le (w := w) (by omega) bs; rw [hl] at hlt
        exact genW_un hA (finW_lit hN (litWords w bs)) (by have := hW o m n hnK hc hm; omega)⟩

theorem atomicLitTbl_tblBnd (w K : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicLitTbl ℓ Pt w K) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v)
      7 (litL K) N (fun o => 62 * (atomicPureOps ℓ Pt).cost o) :=
  litBnd_core ℓ Pt w K hw hN s _ fun _ _ _ _ hc hm => by rw [hc]; omega

theorem atomicLitTbl_tblBnd_K (w K : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicLitTbl ℓ Pt w K) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v)
      7 (litL K) N (fun _ => litWK K) :=
  litBnd_core ℓ Pt w K hw hN s _ fun _ _ _ hnK _ _ => by unfold litWK; omega

end Computational.Proofs.WordRAM.Compile.InlineLitBnd

-- AUTO-BRIDGE BEGIN
namespace Computational.Proofs.WordRAM.Compile.InlineLitOps
export Computational.Proofs.WordRAM.Compile.InlineLitBnd
  (atomicLitTbl_tblBnd litWK litWK_36 atomicLitTbl_genW_K atomicLitTbl_tblBnd_K)
end Computational.Proofs.WordRAM.Compile.InlineLitOps
-- AUTO-BRIDGE END
