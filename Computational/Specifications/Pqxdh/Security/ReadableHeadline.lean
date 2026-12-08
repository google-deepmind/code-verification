/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.HeadlineClean

/-!
# One-Key PQXDH Security Statements (Lemma 1)

**Trusted: the statement.**

Top-level statements for Lemma 1 (`SignalPqxdh.Security.headlineδ`):
- `PqxdhCorrectReadable`: functional correctness of honest key derivation;
- `PqxdhKeyIndReadable`: one-key random-oracle HKDF key indistinguishability (`DEV-PQ14`) in the
  classical DH regime with a δ-correct KEM (`DEV-PQ21`);
- `PqxdhAuthReadable`: one-key first-message payload privacy and authentication (`DEV-C5`),
  including Signal's 8-byte MAC forgery floor inside `pqxdhAuthBound`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace SignalPqxdh.Security.Readable

open MainSecurity (ramWireMax)
open MainSecurity.Complexity (AdmissibleBudget)
open SignalPqxdh (
  Auth1KeyAdvantage AuthAdversary BoundedAdv KeyInd1KeyRoAdvantage KeyIndAdversary PqxdhCorrect
  Primitives QueryBudget Setup WellFormedPrimitivesδ authSpec keyIndSpec pqxdhAuthBound
  pqxdhKeyIndBoundActive
)
open SignalPqxdh.Security (
  authGdhQueryBudget gdhPrimQueryBudget gdhQueryBudget kemDecapsFailureTerm
  kemDecapsFailureTermActive primQueryBudget
)
open SignalPqxdh.Security.Abstract (
  InSecAeadCpa InSecGapDh InSecGapSig InSecKemShCr InSecPrfCk InSecPrfHmac InSecPrfMsgKeys
  PqxdhScenario pqxdhAuthMachineReq pqxdhKeyIndMachineReq pqxdhTimeH
)

/-- **Lemma 1c (PQXDH Functional Correctness):** honest Alice and Bob derive identical session keys
for every well-formed primitive tuple `P`. -/
def PqxdhCorrectReadable : Prop :=
  ∀ P : Primitives, WellFormedPrimitivesδ P → PqxdhCorrect P

/-- **Lemma 1a (key indistinguishability, `DEV-PQ14`, `DEV-PQ21`).** In the one-key random-oracle
HKDF handshake game (classical DH regime, wire length capped by `ramWireMax`), adversary advantage
is bounded by XEdDSA Gap-EUF-CMA, Kyber shared-key collision resistance, X25519 Gap-DH, collision
terms, and active KEM decapsulation failure. -/
def PqxdhKeyIndReadable : Prop :=
  ∀ (S : Setup)
    (sc : PqxdhScenario S)
    (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)),
    res.n ≤ ramWireMax →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      res.Realizes (keyIndSpec S) res.n b.q_total A.1.run →
      let T_H := pqxdhTimeH S b b.q_ro res.steps (res.n + 2 ^ 18)
      let D_H := 2 ^ 10 * res.advice + 2 ^ 27 + 2 ^ 20
      KeyInd1KeyRoAdvantage S sc.P A.1 ≤
        pqxdhKeyIndBoundActive S b.q_on
          (InSecGapSig sc.P res.w T_H D_H
            (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b))
          (InSecKemShCr sc.P res.w (2 * T_H) D_H (primQueryBudget S b))
          (InSecGapDh sc.P res.w T_H D_H
            (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)) +
        kemDecapsFailureTermActive S b.q_on sc.δ_kem

/-- **Lemma 1b (first-message privacy and authentication, `DEV-C5`, `DEV-PQ21`).** In the two-oracle
first-message game (classical DH regime, wire length capped by `ramWireMax`), adversary advantage is
bounded by the seven handshake and symmetric primitives, Signal's 8-byte MAC forgery floor, and KEM
decapsulation failure. -/
def PqxdhAuthReadable : Prop :=
  ∀ (S : Setup)
    (sc : PqxdhScenario S)
    (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)),
    res.n ≤ ramWireMax →
    ∀ (A : BoundedAdv (AuthAdversary S) b),
      res.Realizes (authSpec S) res.n b.q_total A.1.run →
      let T_H := pqxdhTimeH S b (b.q_ro + b.q_roRoot) res.steps (max (res.n + 2 ^ 18) (2 ^ 20))
      let D_H := 2 ^ 10 * res.advice + 2 ^ 30 + 2 ^ 20
      Auth1KeyAdvantage S sc.P A.1 ≤
        pqxdhAuthBound S b.q_roRoot
          (InSecGapSig sc.P res.w T_H D_H
            (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b))
          (InSecKemShCr sc.P res.w (2 * T_H) D_H (primQueryBudget S b))
          (InSecGapDh sc.P res.w T_H D_H
            (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b))
          (InSecPrfCk sc.P res.w T_H D_H (primQueryBudget S b))
          (InSecPrfMsgKeys sc.P res.w T_H D_H (S.N_recv_tot + 1) (primQueryBudget S b))
          (InSecAeadCpa sc.P res.w res.n (2 * T_H) D_H (primQueryBudget S b))
          (InSecPrfHmac sc.P res.w T_H D_H (S.N_recv_tot + 1) (primQueryBudget S b)) +
        kemDecapsFailureTerm S sc.δ_kem

end SignalPqxdh.Security.Readable
