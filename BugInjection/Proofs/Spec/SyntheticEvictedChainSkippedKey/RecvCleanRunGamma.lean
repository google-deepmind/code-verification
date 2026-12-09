/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost

/-!
# Concrete Pre-Key Ciphertext Term Unfolding

Unfolds `o1.ct` to the concrete `DY.PQKem.kemEncap` first projection at `t4_length`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma

open scoped DY.Libsignal.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd aliceOut aliceOutOpt)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4_length pqskB o1)

theorem o1_ct_eq :
    o1.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (rnd 23 32)).1 := by
  dsimp only [o1, aliceOut, aliceOutOpt,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement]
  rw [t4_length]; rfl

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma
