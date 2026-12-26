/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Bound

/-!
# Pure Active-Count Constants for One-Key PQXDH `KeyInd`

Extracts the two pure `Nat` constants `activeSigBudget` and `fgActiveTotalIndexCount` out of
`KeyInd1KeyActiveProgs.lean` so shallow VCVio reductions and game-hop proofs do not import
`ReductionDsl`. Defined in `Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs` and
publicly re-exported by `KeyInd1KeyActiveProgs.lean` for backwards compatibility.
-/

set_option autoImplicit false

open SignalPqxdh (Setup QueryBudget activeIdCount activeSpkCount activeOpkCount
  activeSendCount activeSendOpkCount)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs

public section

/-- Clamped signing-oracle budget `min b.q_total (min S.N_spk_tot S.N_recv)` so `.nat` literals stay
    bounded by `b.q_total` while remaining `≤ min S.N_spk_tot S.N_recv`. -/
@[expose] def activeSigBudget (S : Setup) (b : QueryBudget) : Nat :=
  min b.q_total (min S.N_spk_tot S.N_recv)

/-- Total active DH pair count across the four PQXDH DH legs:
    `n_id * n_spk + n_send * n_spk + n_send * n_id + n_send_opk * n_opk`. -/
@[expose] def fgActiveTotalIndexCount (S : Setup) (q_on : Nat) : Nat :=
  let n_id := activeIdCount S q_on
  let n_spk := activeSpkCount S q_on
  let n_opk := activeOpkCount S q_on
  let n_send := activeSendCount S q_on
  let n_send_opk := activeSendOpkCount S q_on
  n_id * n_spk + n_send * n_spk + n_send * n_id + n_send_opk * n_opk

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
