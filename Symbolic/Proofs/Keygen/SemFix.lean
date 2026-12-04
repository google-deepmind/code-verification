/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Closed `realOpaqueSem` Readiness and `seed64` `kemDecap` Fix (`S01`)

Adapts the composed opaque symbol semantics to the 64-byte-seed-keyed `concretizeKemRej`
(`Concretization.lean:178`) and proves that the zero-existential closed `realOpaqueSem interp`
satisfies `GhostAndSemMatchKeygenSetup` for all `2 + nA + nB` Kyber-1024 keys and real XEdDSA
signing (with swapped `(nonce, msg)` order).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SemFix

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics allFuns concretizeAll concretizeKemRej kemFuns
)
open DY.Libsignal.Composed.Refinement.Keygen (
  GhostAndSemMatchKeygenSetup KeygenSetup KeygenSetupWF RealPrimsMatchKg
  realCliHooksKg realKemDecap realKemPk realOpaqueSem setupRandomsAtN
)

private theorem toByteVec_toList_of_length {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (CryptoGames.MLKEM.toByteVec n bs).toList = bs := by
  apply List.ext_getElem
  · rw [List.Vector.toList_length, h]
  · intro i hi₁ hi₂
    simp only [CryptoGames.MLKEM.toByteVec, List.Vector.toList, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂,
      Option.getD_some]

private theorem kyber1024KeyPair_snd_length (seed : HwBytes) :
    (CryptoGames.MLKEM.kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [CryptoGames.MLKEM.kyber1024KeyPair]
  exact List.Vector.toList_length _

unseal DY.Bytes in
private instance subKemRejSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeKemRej S) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _
    ⟨fun _ _ => by
      simp only [concretizeAll, allFuns, kemFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl⟩

/-- The closed, zero-existential `realOpaqueSem interp` satisfies `GhostAndSemMatchKeygenSetup`
for every ghost agreeing with `ks.fresh` on `setupRandomsAtN ks` across all `2 + nA + nB`
Kyber-1024 keys whenever `RealPrimsMatchKg interp` holds. -/
theorem realOpaqueSem_ready
    (interp : ExternInterpretation)
    (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (g : Ghost) (hσ : ∀ p ∈ setupRandomsAtN ks, g.σ p.1 p.2 = ks.fresh p.1 p.2) :
    GhostAndSemMatchKeygenSetup interp CryptoGames.MLKEM.kyber1024KeyPair ks
      (realOpaqueSem interp) g := by
  let _ := hwf
  refine ⟨hσ, fun seed _ => ⟨by dsimp only [realOpaqueSem, realKemPk], fun ct hct => ?_⟩⟩
  have hdec := hmatch.2.2.2.2.2.2
    (CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair seed).2)
    (CryptoGames.MLKEM.toByteVec 1568 ct)
  rw [toByteVec_toList_of_length (kyber1024KeyPair_snd_length seed),
      toByteVec_toList_of_length hct] at hdec
  dsimp only [realOpaqueSem, realKemDecap]
  simp only [hct, ↓reduceIte]
  dsimp only [realCliHooksKg] at hdec
  rw [hdec]
  rfl

/-- Unfolding lemma confirming `gamma` on `kemRejKey` passes the 64-byte seed `gamma interp S g sk`
directly into `S.kemDecap` (`Concretization.lean:178`). -/
theorem gamma_kemRejKey_seed64
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk ct : DY.Bytes) :
    DY.Libsignal.Composed.Refinement.gamma interp S g (DY.PQKem.kemRejKey sk ct) =
      S.kemDecap
        (DY.Libsignal.Composed.Refinement.gamma interp S g sk)
        (DY.Libsignal.Composed.Refinement.gamma interp S g ct) := by
  unfold DY.Libsignal.Composed.Refinement.gamma DY.Libsignal.Composed.Refinement.gamma'
  change ((({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemRej S) (concretizeAll interp S g)]
  rfl

end Symbolic.Proofs.Keygen.SemFix
