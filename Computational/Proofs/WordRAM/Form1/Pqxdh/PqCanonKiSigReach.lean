/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link  -- proof-setup: allow-public-import

/-!
# Sampler Support Inclusion for Canonical `KeyInd` `sig`/`gdh` (`PqCanonKiSigReach`)

Untrusted, proof-side only (`Computational/Proofs/`). Exports `pqBaseSampFn_support_subset`,
showing that the base Word-RAM sampler re-implementation `pqBaseSampFn w hw` has support
contained in `pqAuthSigAndDdhIface.smp.samp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigReach

open OracleComp
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)

/-- The base sampler re-implementation has the support of the interface sampler. -/
theorem pqBaseSampFn_support_subset (w : ℕ) (hw : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x) :=
  fun s x => (support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s x)).subset

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigReach
