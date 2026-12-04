/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase  -- proof-setup: allow-public-import re-exports restrictDomain wire wrappers and IterSumHT

/-!
# Closed Dynamic & Wrapped `< bankSz w` `RAMPhaseHaltsStepAt` Theorems Across All 9 Slice `s2` (`Fs`) Transducers (`SessionTouchedLWire`)

**Not trusted.** Re-export facade for `SessionTouchedLWireBase` (and §3 dynamic `Fs` closers).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedLWire

export Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (
  CompOKGHT_iter_sum
  genCHT_iter_sum
)
export Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (
  RedGenOK1HTSum
  RedGenOK2HTSum
  compileComp_fsEMF97_okHTSum
  dynSlotWireRed_genHTSum
  dynLSaltRed_genHTSum
)
export Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (
  dynPrgRedZero_genHTSum
  dynPrgRedAuth_genHTSum
  dynMultiRed_genHTSum
  dynMultiRedAuth_genHTSum
)
end Computational.Proofs.WordRAM.Session.SessionTouchedLWire
