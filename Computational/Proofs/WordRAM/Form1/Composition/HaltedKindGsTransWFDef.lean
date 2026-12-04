/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`gsAtomicTy` in the exported definition)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps

/-!
# `GsTransWF`: the `gs.trans` ciphertext bound (single definition, #66 GENERIC-KOK)

Untrusted, definition only. The single home of `GsTransWF`, kept in a minimal module so that
both the arm `KCOK` statements (`HaltedKindStepKCOK`, Dl / Ij pre conjunct) and the per-arm
preservation proofs (`HaltedKindGsTransWF`, P4a) import the same constant. The namespace is
`HaltedKindGsTransWFDef` (matching the file name; consumers `open … (GsTransWF)`).

Every record `(pos, (msg, (ct, isComp)))` of the atomic game state's transcript `gs.trans`
(slot 7 of `e2eGsTy`) carries a ciphertext of at most `2 * ℓ + 130000` bytes. Only
`SM.GameState.record` (transmit / challenge, honest `out.2`) prepends to `trans`; deliver / inject /
corr only filter, so the bound is the honest-wire bound (`HaltedKindDrSendSem.msgEncode_wire`).
Discharged in the glue (P3) from the reach invariant; never a leaf / headline premise.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)

/-- **`gs.trans` ciphertext bound**: every transcript record `(pos, (msg, (ct, isComp)))` of the
game state has `ct.length ≤ 2 ℓ + 130000`. -/
@[expose] def GsTransWF (ℓ : ℕ) {Pt : Type} (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ r ∈ gs.2.2.2.2.2.2.1, r.2.2.1.length ≤ 2 * ℓ + 130000

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
