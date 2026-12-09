/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`gsAtomicTy` in the exported definition)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps

/-! # `GsTransWF`: `gs.trans` ciphertext bound (`HaltedKindGsTransWFDef`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)

@[expose] def GsTransWF (ℓ : ℕ) {Pt : Type} (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ r ∈ gs.2.2.2.2.2.2.1, r.2.2.1.length ≤ 2 * ℓ + 130000

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
