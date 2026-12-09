/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0

/-!
# Shared Table Lemmas for `SyntheticRecvChainPrivRetained`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.I0Laws

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprPubOfOpt rcprSecretIdx rcprPointIdx rcprDhByIdx rcprLookupPub
   rcprAesPerm rcprAesPermFast
   rcprAesPt0 rcprAesK0 rcprAesIv0 rcprAesCt0
   rcprAesPt1 rcprAesK1 rcprAesIv1 rcprAesCt1)

theorem rcprPointIdx_rcprPubOfOpt : ∀ o : Option (Fin 7),
    rcprPointIdx (rcprPubOfOpt o) = o
  | none => by decide
  | some i => by revert i; decide

theorem rcprPointIdx_rcprLookupPub (s : HwBytes) :
    rcprPointIdx (rcprLookupPub s) = rcprSecretIdx s :=
  rcprPointIdx_rcprPubOfOpt (rcprSecretIdx s)

theorem rcprDhByIdx_comm (i j : Fin 7) : rcprDhByIdx i j = rcprDhByIdx j i := by
  revert i j; decide

theorem rcprAesPerm_pt0 : rcprAesPerm rcprAesK0 rcprAesIv0 rcprAesPt0 = rcprAesCt0 := by
  decide +kernel

theorem rcprAesPerm_pt1 : rcprAesPerm rcprAesK1 rcprAesIv1 rcprAesPt1 = rcprAesCt1 := by
  decide +kernel

theorem rcprAesPermFast_eq (k iv text : HwBytes) :
    rcprAesPermFast k iv text = rcprAesPerm k iv text := by
  unfold rcprAesPermFast
  split
  · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact rcprAesPerm_pt0.symm
  · split
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact rcprAesPerm_pt1.symm
    · rfl

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.I0Laws

end
