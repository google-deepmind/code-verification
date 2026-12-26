/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.HndlAbstractInSec
public import Computational.Specifications.Game.StatementPqKeygenHndl
public import Computational.Specifications.LibsignalCli.KeygenBudgets

/-!
# Wire and Primitive Budgets for Post-Quantum HNDL `keygen`-Backed CLI Statements

**Trusted: definitions used by the statement.** Defines the HNDL wire floor (`hndlCliWireBound`)
and Mode-3 HNDL handshake primitive Word-RAM time/description budgets (`cliKeygenHndlPrimTime`,
`cliKeygenHndlPrimDesc`) shared by `ReadableCommon.lean` and `ReadableHeadlines.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.E2E.Abstract

open _root_.MainSecurity (ramLinkFactor)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (pqxdhDescH pqxdhTimeH)
open _root_.CryptoVerification.E2E (keyIndReductionBudget)

/-- HNDL CLI wire-bit floor `n + 290 * min (min bK.q_on bK.q_total) S.N_dh`, ensuring
`hndlKeyIndAnsBound S bK 0 ≤ sessionGameAnsBound ℓ qep n_h` for `.revealDhSecrets` answers. -/
def hndlCliWireBound (S : Setup) (b : QueryBudget) (qStart n : ℕ) : ℕ :=
  let bK := keyIndReductionBudget S qStart b
  n + 290 * min (min bK.q_on bK.q_total) S.N_dh

/-- Native Word-RAM time budget for the Mode-3 HNDL handshake primitive reductions
(`InSecKemIndCcaMPrim` and `InSecHkdfPrfMPrim`) at HNDL wire cap `n_h`:
`2 * pqxdhTimeH S bK bK.q_ro (cliKeygenTimeKi ... n_h) (n_h + 2 ^ 18) + 512 * cliKeygenAdvKMPrimCap ...`. -/
def cliKeygenHndlPrimTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (T_A n_h : ℕ) : ℕ :=
  let bK := keyIndReductionBudget S qStart b
  let T_ki := cliKeygenTimeKi S ℓ qep b qStart qs T_A n_h
  let cAdvK := cliKeygenAdvKMPrimCap S ℓ qep b qStart qs
  2 * pqxdhTimeH S bK bK.q_ro T_ki (n_h + 2 ^ 18) + 512 * cAdvK

/-- Native Word-RAM description-bit budget for the Mode-3 HNDL handshake primitive reductions:
`pqxdhDescH (2 ^ 27) (ramLinkFactor * D_A + 2 ^ 29)`, which unfolds to the two-hop bound
`2 ^ 20 * D_A + 2 ^ 39 + 2 ^ 27 + 2 ^ 20` (`ramLinkFactor ^ 2 = 2 ^ 20`, versus flat
`2 ^ 10 * D_A + 2 ^ 33` for `D_sess`). -/
def cliKeygenHndlPrimDesc (D_A : ℕ) : ℕ :=
  pqxdhDescH (2 ^ 27) (ramLinkFactor * D_A + 2 ^ 29)

end CryptoVerification.E2E.Abstract
