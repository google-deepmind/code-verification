/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.HeadlineClean

/-!
# Single-Session Double Ratchet + SPQR Security Statement (Lemma 2)

**Trusted: the statement.**

Top-level statement for Lemma 2 (`CryptoVerification.E2E.session_secure`): bounds single-session
Double Ratchet + SPQR V1 distinguishing bias against Word-RAM adversaries using honest uniform SPQR
send coins (`DEV-KFF1`) under early-Bob corruption refusal, in terms of the eight session
primitives, Signal's 8-byte MAC forgery terms, and the linear ML-KEM decapsulation-failure term
`2 * q * δ_spqr` (`DEV-SPQR6`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec

namespace CryptoVerification.E2E.Readable

open MainSecurity (BitCodec)
open MainSecurity.Complexity (AdmissibleBudget)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (SMHonestSendCoins)
open CryptoVerification.E2E.Abstract (
  SessAdvA SessGA SessionQueryProfile SessionScenario evalSessInSecs sessionAbstractBound
  sessionPrimCap sessionTimeH
)

/-- **Lemma 2 (single-session Double Ratchet + SPQR V1 security, `DEV-SPQR6`, `DEV-KFF1`).** For
any valid session scenario, 32-bit-bounded query profile, and Word-RAM adversary using honest
uniform SPQR send coins, bounds single-session distinguishing bias by the eight session primitives
plus `2 * qp.q * sc.δ_spqr`. -/
def SessionSecureReadable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) : Prop :=
  ∀ (sc : SessionScenario Pt ℓ)
    (qp : SessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq qp))
    (A : SessAdvA ℓ),
    MakesAtMostQueries A qp.q →
    SMHonestSendCoins A →
    res.RealizesBudget (SessGA ℓ) sc.gameAnsBudget qp.q A →
    let T_H     := sessionTimeH ℓ sc.qep qp.q res.steps res.n
    let D_H     := 2 ^ 10 * res.advice + 2 ^ 33
    let primCap := sessionPrimCap ℓ sc.qep qp.q
    sc.advantage A ≤
      sessionAbstractBound sc.C sc.Dh sc.encPt sc.qep qp.q sc.δ_dh
        (evalSessInSecs ℓ Pt sc.primBundle sc.qep qp.q res.w T_H D_H primCap) +
      2 * (qp.q : ℝ≥0∞) * sc.δ_spqr

end CryptoVerification.E2E.Readable
