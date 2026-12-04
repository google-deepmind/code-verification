/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness -- proof-setup: allow-public-import

/-!
# Unconditional Native Word-RAM Transducer Linkers for Lemma 1 (`PqxdhLinksClosed`)

Untrusted leaf module (`0` `ReductionDsl` imports, `std3` axioms only) combining SC1's 7
single-stage native word-RAM linkers (`PqxdhLink1Witness`) with SC7p's unconditional 2-stage
native word-RAM linker soundness (`PqxdhLink2Witness.link2ExecSound`) to close both
`KeyIndTransducerLinks S keyIndAdviceBudget` and `AuthTransducerLinks S authAdviceBudget` with zero
remaining hypotheses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.PqxdhLinksClosed

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.Abstract (authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks
  KeyIndTransducerLinks)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (authTransducerLinks_of_oneStage
  keyIndTransducerLinks_of_oneStage link2ExecSound)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (authTransducerLinks_of_exec
  auth_ck_link auth_gdh_link auth_int_link auth_mk_link auth_sig_link
  keyIndTransducerLinks_of_exec keyInd_gdh_link keyInd_sig_link)

/-- **Unconditional `KeyIndTransducerLinks` at `keyIndAdviceBudget` (`2 ^ 35`):**
closes all 3 arms (`sig`, `gdh`, `shcr`) of Lemma 1a's native transducer-linking contract. -/
theorem keyIndTransducerLinks (S : Setup) : KeyIndTransducerLinks S keyIndAdviceBudget :=
  keyIndTransducerLinks_of_exec (link2ExecSound S)

/-- **Unconditional `AuthTransducerLinks` at `authAdviceBudget` (`2 ^ 38`):**
closes all 7 arms (`sig`, `shcr`, `gdh`, `ck`, `mk`, `cpa`, `int`) of Lemma 1b's native
transducer-linking contract. -/
theorem authTransducerLinks (S : Setup) : AuthTransducerLinks S authAdviceBudget :=
  authTransducerLinks_of_exec (link2ExecSound S)

/-- Parameterized unconditional `KeyIndTransducerLinks` for any `D_red ≤ 2 ^ 48`. -/
theorem keyIndTransducerLinks_at (S : Setup) {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    KeyIndTransducerLinks S D_red :=
  ⟨keyInd_sig_link hD48, keyInd_gdh_link hD48,
    PqxdhLink2Witness.keyInd_shcr_link_of_exec (link2ExecSound S) hD48⟩

/-- Parameterized unconditional `AuthTransducerLinks` for any `D_red ≤ 2 ^ 48`. -/
theorem authTransducerLinks_at (S : Setup) {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    AuthTransducerLinks S D_red :=
  ⟨auth_sig_link hD48,
    PqxdhLink2Witness.auth_shcr_link_of_exec (link2ExecSound S) hD48,
    auth_gdh_link hD48,
    auth_ck_link hD48,
    auth_mk_link hD48,
    PqxdhLink2Witness.auth_cpa_link_of_exec (link2ExecSound S) hD48,
    auth_int_link hD48⟩

end Computational.Proofs.WordRAM.Link.PqxdhLinksClosed
