/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import PrimCapGuard

/-!
# Unconditional `PrimCapGuard` Closer (`BankedSessionChainGuard`)

**Not trusted.** Discharges `PrimCapGuard` unconditionally from fixed-width `Pt` (`≤ 512` bits).
-/

public section

set_option autoImplicit false

open CryptoVerification.E2E.Abstract (SessPrimBundle)
open MainSecurity (BitCodec)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (PrimCapGuard)

namespace Computational.Proofs.WordRAM.Session.BankedSessionChainGuard

/-- Unconditional discharge of `PrimCapGuard` from fixed-width `Pt` encoding (`≤ 512` bits). -/
theorem primCapGuard_of_fixed_width {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (sP : SessPrimBundle ℓ Pt) (w : ℕ)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    PrimCapGuard ℓ Pt sP w :=
  ⟨hPtFixed⟩

end Computational.Proofs.WordRAM.Session.BankedSessionChainGuard
