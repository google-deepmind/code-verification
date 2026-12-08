/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynArgs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim -- proof-setup: allow-public-import

/-!
# Query-Arm Kind Classifier for Audit-M5 `Auth.int` & `Auth.cpa` (`PqCanonAuthIntDynGlue`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue

open _root_.SignalPqxdh (AuthQuery Setup isAuthOnlineQuery)
open _root_.SignalPqxdh.Costed (authCodec authQenc)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)

theorem authQenc_arm_kind (S : Setup) (t : AuthQuery S) :
    let qv := (authCodec S).qenc t
    (∀ u, qv = .inl u → (authGame S).kind t = 0) ∧
    (∀ u, qv = .inr (.inl u) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inl x)) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inl x))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → (authGame S).kind t ≠ 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → (authGame S).kind t ≠ 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → (authGame S).kind t = 0) := by
  intro qv
  dsimp only [qv]
  cases t <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro _ h <;>
    dsimp only [authCodec, authQenc, authGame, authQueryKind, isAuthOnlineQuery] at h ⊢ <;>
    first | exact rfl | exact Nat.one_ne_zero | nomatch h

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue
