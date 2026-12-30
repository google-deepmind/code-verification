/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Specifications.Pqxdh.Security.AbstractInSec

/-!
# Post-Quantum HNDL & Hybrid PQXDH Bounds and Experiments (Layer 2)

**Trusted in part.** Only `pqxdhHndlKeyIndBoundActive` and `pqxdhHndlKeyIndAdvantageBoundActiveδ`
are in the trusted closure of `libsignal_cli_pq_secure_post_quantum_hndl` (Theorem 2c);
`pqxdhHndlKeyIndBoundδ` and the hybrid `min` companion definitions (`KeyInd1KeyHybrid`,
`KeyInd1KeyHybridRo`, `KeyIndHybridRoSoundAt`, `pqxdhKeyInd1KeyHybridExp`,
`pqxdhKeyInd1KeyHybridExpForHandshake`) used by `Pqxdh/Security/HeadlineHndlClean.lean` are checked
by Lean.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security.Abstract

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.NativeCodecs SignalPqxdh.Hndl

/-! ## 1. Concrete Additive Post-Quantum HNDL Advantage Bound (`pqxdhHndlKeyIndBoundδ`) -/

/-- Activity-bounded standard-model post-quantum HNDL `KeyInd` bound (without KEM decapsulation
failure): combines Kyber-1024 `KemIndCca`, standard-model `HkdfPrf` (zero RO), `KemShCr`, Kyber
PQSPK public-key collision freedom (`2 ^ -255` per pair), and ephemeral `ekAPk` sampling collision
freedom (`2 ^ -250` per pair, purely information-theoretic). Zero Gap-DH / X25519 / XEdDSA
hardness terms. -/
noncomputable def pqxdhHndlKeyIndBoundActive
    (S : Setup) (q_on : Nat)
    (epsKemIndCca epsHkdfPrf epsKemShCr : ℝ≥0∞) : ℝ≥0∞ :=
  let n_spk := activeSpkCount S q_on
  let n_send := activeSendCount S q_on
  2 * (n_spk : ℝ≥0∞) * (n_send : ℝ≥0∞) * epsKemIndCca +
  2 * (n_spk : ℝ≥0∞) * (n_send : ℝ≥0∞) * epsHkdfPrf +
  (n_spk : ℝ≥0∞) * (n_send : ℝ≥0∞) * epsKemShCr +
  ((n_spk * (n_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
  ((n_send * (n_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251

/-- Activity-bounded HNDL `KeyInd` bound under a δ-correct KEM (`pqxdhHndlKeyIndBoundActive` plus
`kemDecapsFailureTerm S δ`). -/
noncomputable def pqxdhHndlKeyIndAdvantageBoundActiveδ
    (S : Setup) (q_on : Nat) (δ : ℝ≥0∞)
    (epsKemIndCca epsHkdfPrf epsKemShCr : ℝ≥0∞) : ℝ≥0∞ :=
  pqxdhHndlKeyIndBoundActive S q_on epsKemIndCca epsHkdfPrf epsKemShCr +
    kemDecapsFailureTerm S δ

/-- **Concrete additive word-RAM HNDL `KeyInd` bound (`pqxdhHndlKeyIndBoundδ`):** evaluates
`pqxdhHndlKeyIndAdvantageBoundActiveδ` at `(InSecKemIndCca, InSecHkdfPrf, InSecKemShCr)` with
`2 * T` on two-stage `InSecKemShCr` (matching `pqxdhKeyIndInSecBoundδ` in
`Pqxdh/Security/AbstractInSec.lean`) and zero Gap-DH / X25519 / XEdDSA hardness terms. -/
noncomputable def pqxdhHndlKeyIndBoundδ (S : Setup) (P : Primitives)
    (b : QueryBudget) (δ : ℝ≥0∞) (w T D : ℕ) : ℝ≥0∞ :=
  pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
    (InSecKemIndCca P w T D (hndlKemDecQueryBudget S b) (primQueryBudget S b))
    (InSecHkdfPrf P w T D (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b))
    (InSecKemShCr P w (2 * T) D (primQueryBudget S b))

/-! ## 3. Hybrid `min` Companion Statement (Classical DH + Post-Quantum PQSPK Freshness) -/

/-- One-key hybrid key-indistinguishability experiment over handshake oracle `ki`: returns a uniform
coin unless every tested session satisfies **both** classical DH freshness (`useRo = true`) **and**
post-quantum PQSPK freshness (`useRo = false`). -/
def pqxdhKeyInd1KeyHybridExpForHandshake (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (A : KeyIndAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  let allTestedClassical :=
    finalSt.sessions.all (fun s =>
      !s.tested ||
        isKeyIndInitStillFresh P true finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
    finalSt.respSessions.all (fun r =>
      !r.tested ||
        isKeyIndRespStillFresh P true finalSt.principals finalSt.spkBundles finalSt.sessions r)
  let allTestedHndl :=
    finalSt.sessions.all (fun s =>
      !s.tested ||
        isKeyIndInitStillFresh P false finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
    finalSt.respSessions.all (fun r =>
      !r.tested ||
        isKeyIndRespStillFresh P false finalSt.principals finalSt.spkBundles finalSt.sessions r)
  if !(allTestedClassical && allTestedHndl) then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

/-- Real-HKDF hybrid handshake experiment (`pqxdhKeyIndImpl1KeyReal`, both DH and PQSPK fresh).

Intentionally delegates to `pqxdhKeyIndImpl1KeyReal` (which disables `.revealDhSecrets`), rather
than `pqxdhKeyIndImpl1KeyHndl`: enabling `.revealDhSecrets` in the classical+PQ hybrid `min`
game would trivially break the classical DH half (`classicalBound`) whenever Kyber is broken.
The full harvest-now-decrypt-later corruption oracle with `.revealDhSecrets` enabled is captured
by `KeyInd1KeyHndl` / `PqxdhHndlKeyIndAbstractδ` above. -/
def pqxdhKeyInd1KeyHybridExp (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  pqxdhKeyInd1KeyHybridExpForHandshake S P (pqxdhKeyIndImpl1KeyReal S P) A

/-- Distinguishing advantage (`boolBias`) of `A` in the real-HKDF hybrid handshake game. -/
noncomputable def KeyInd1KeyHybrid (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ≥0∞ :=
  𝒟[pqxdhKeyInd1KeyHybridExp S P A].boolBias

/-- Distinguishing advantage (`boolBias`) of `A` in the RO-HKDF hybrid handshake game. -/
noncomputable def KeyInd1KeyHybridRo (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ℝ≥0∞ :=
  𝒟[pqxdhKeyInd1KeyHybridExpForHandshake S P (pqxdhKeyIndImpl1KeyRo S P) A].boolBias

/-- Explicit random-oracle heuristic (`KeyIndHybridRoSoundAt`) on the hybrid handshake game:
`KeyInd1KeyHybrid S P B ≤ KeyInd1KeyHybridRo S P B + ε_ro` (`ε_ro = 0` in the ROM, `ε_ro = 1`
unconditionally). -/
def KeyIndHybridRoSoundAt (S : Setup) (P : Primitives) (w n T D : ℕ)
    (b : QueryBudget) (ε_ro : ℝ≥0∞) : Prop :=
  ∀ (B : BoundedAdv (KeyIndAdversary S) b),
    GameAdvRAMWithinBudget (keyIndSpec S) w n (hndlKeyIndAnsBudget S b n) T b.q_total D B.1.run →
    KeyInd1KeyHybrid S P B.1 ≤ KeyInd1KeyHybridRo S P B.1 + ε_ro

end SignalPqxdh.Security.Abstract
