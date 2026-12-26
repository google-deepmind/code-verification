/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Tests.NonVacuity.KeyIndUnboundedAttack
public import Computational.Tests.NonVacuity.UnboundedWins.AuthAttack
public import Computational.Tests.NonVacuity.UnboundedWins.CliAttack
public import Computational.Tests.NonVacuity.UnboundedWins.ComposedAttack
public import Computational.Tests.NonVacuity.UnboundedWins.SessionAttack

/-!
# Unbounded-Adversary Non-Vacuity for All Five Headline Games (`#1338`)

**Checked by Lean.** Strictly `0`-TCB (`Computational/Tests/NonVacuity/`). Proves all five
unbounded-adversary non-vacuity theorems against the **live** Word-RAM headline security games on
`HEAD`, demonstrating that none of the headline games is vacuous (no overly strict freshness
predicate and no silent challenge oracle) and that every headline bound relies essentially on
computational hardness (word-RAM complexity budgets rather than query bounds alone):

| # | Live Headline | Game / Advantage | Proved Theorem(s) | Queries | Lower Bound |
|---|---|---|---|---|---|
| 1a | Lemma 1a (`PqxdhKeyIndReadable`) | `KeyInd1KeyRealAdvantage` / `KeyInd1KeyRoAdvantage` | `keyInd1KeyReal_unbounded_wins`, `keyInd1KeyRo_unbounded_wins`, `keyInd1KeyRo_delta_unbounded_wins` | 6 (`⟨1, 0, 6, 5⟩`) | `1 - 2^-256` (perfect KEM) / `1 - (sc.δ_kem + 2^-256)` (`PqxdhScenario`) |
| 1b | Lemma 1b (`PqxdhAuthReadable`) | `Auth1KeyAdvantage` / `PqxdhScenario.auth1KeyAdvantage` | `auth1Key_unbounded_wins` | 6 (`⟨1, 1, 6, 4⟩`) | `1 - sc.δ_kem` |
| 2 | Lemma 2 (`SessionSecureReadable`) | `SM.gameR` / `SessionScenario.advantage` | `session_unbounded_wins` | 28 SM (honest coins) | `1 - (120 * sc.δ_dh + 56 * sc.δ_spqr)` (`14 ≤ sc.qep`) |
| 3 | Lemma 3a/3b (`ModelSecureStandardModelReadable` / `ModelSecureRandomOracleReadable`) | `ComposedAdvantage` (`modelIface`) | `composed_unbounded_wins_unlinked`, `composed_unbounded_wins_scenario` (unlinked, `14 ≤ sc.qep`); `composed_unbounded_wins_epoch1` (linked at `modelPrims X W`, `1 ≤ qep`) | 32 (3 KI + 1 `startDR` + 28 SM) / 5 (3 KI + 1 `startDR` + 1 SM) | `1 - (120 * sc.δ_dh + 56 * sc.δ_spqr)` / `1 - 2 * δ_kem` |
| 4 | Theorem 2a/2b (`CliSecureStandardModel` / `CliSecureRandomOracleHkdf`) | `CliAdvantage` (`CliPqxdhElfCorrect elf`) | `cliPqxdh_unbounded_wins` | 5 (3 KI + 1 `startDR` + 1 SM) | `1 - (2 * δ_kem + 2 * kemDecapsFailureTermActive d.setup 3 δ_kem + 2 * SampleNttDivergenceProb elf d A)` |

## Noteworthy Game Findings

1. **Epoch-cap requirement (`14 ≤ qep`) in `SessionSecureReadable` and unlinked `ComposedAdvantage`:**
   `SessionSecureReadable` enforces `configRefuseEarlyBobCorr`, which blocks corruption queries
   while `st.epoch .A < 10` (`noAliceCorrWhileAliceBelowEpoch10` and
   `noBobCorrWhileAliceBelowEpoch10`), while sampling the initial session key uniformly and
   independently of the transcript. Our Alice-corruption attack (`sessionUnboundedAdv`, which does
   not rely on any handshake-to-session primitive link) advances to epoch 11 so that both
   `10 ≤ st.epoch .A` and Alice's R1-window parity check (`Party.A.sendsIn 11 = true`) hold,
   corrupts Alice, ratchets across epochs 12–13 while Alice's SPQR state remains in
   `{.keysSampled, .headerSent}` (Bob runs `K.encaps1` around epochs 5–6, but by epoch 13 Alice has
   not yet received all 30 lane-0 points of `ct1` to decapsulate, so her epoch-13 `States.send`
   ignores its RNG tape), and challenges Bob at epoch 14 (where `safeCh Δ .B` holds with `Δ = 3`).
   Consequently, `session_unbounded_wins` and the unlinked `composed_unbounded_wins_unlinked`
   require `14 ≤ sc.qep` (strictly stronger than `1 ≤ sc.qep`, which suffices for the linked
   epoch-1 attack `composed_unbounded_wins_epoch1` at `P = modelPrims X W`, where the handshake
   transcript determines the initial root and SPQR keys without any `corr` query).
2. **Unlinked `ComposedAdvantage` non-vacuity:**
   `ModelSecureStandardModelReadable` (`CompositionBaseScenario`) imposes no algebraic link between
   the PQXDH primitive tuple `P` and the session primitives `(C, K, Dh)`. Despite that lack of link,
   `composed_unbounded_wins_unlinked` breaks `ComposedAdvantage` for **every**
   `CompositionBaseScenario` (with zero `δ_kem` hypothesis!) by opening one self-session and
   driving the 28-query single-session attack inside SM instance `0`.
3. **`SampleNTT` divergence caveat in `CliAdvantage` (Theorem 2a/2b):**
   `CliPqxdhElfCorrect elf` specifies `cliRun elf` only off `CliReachesSampleNttStuckKeygen elf`
   (an `elf` that always diverges on `SampleNTT` satisfies `CliPqxdhElfCorrect` vacuously). The
   lower bound in `cliPqxdh_unbounded_wins` therefore honestly subtracts
   `2 * SampleNttDivergenceProb elf d A` (alongside `2 * kemDecapsFailureTermActive d.setup 3 δ_kem`
   from the adapter KEM-failure coupling and `2 * δ_kem` from epoch-1 KEM decapsulation). The
   theorem is strictly L4-decoupled (quantified over any `elf : ElfImage` satisfying
   `CliPqxdhElfCorrect elf`, with zero transitive import of `CliElf`, `Main`, or `ElfHeadlinePq`).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp MeasureTheory

namespace CryptoVerification.Tests.NonVacuity.UnboundedWins

open Arm64.Process (ElfImage)
open CryptoGames CryptoGames.LibsignalSM Ratchet.LibsignalInst LibsignalSession SM CKA
open CryptoVerification.LibsignalSession CryptoVerification.E2E CryptoVerification.E2E.Abstract
  CryptoVerification.E2E.Readable
open CryptoVerification.LibsignalCli.Readable (
  CliAdvantage KeygenDeployment SampleNttDivergenceProb
)
open CryptoVerification.SignalSession (CliPqxdhElfCorrect)

/-! ## 1. `KeyInd1KeyReal` & `KeyInd1KeyRo` (Lemma 1a `PqxdhKeyIndReadable`) -/

/-- **Headline Game 1 (real-HKDF `KeyInd`, perfect KEM):** re-export of
`SignalPqxdh.NonVacuity.KeyIndUnboundedAttack.keyInd1KeyRealAdvantage_unbounded_attack`.
A 6-query unbounded adversary breaks `KeyInd1KeyRealAdvantage` with advantage `≥ 1 - 2^-256`. -/
theorem keyInd1KeyReal_unbounded_wins (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (hP : SignalPqxdh.WellFormedPrimitives P)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : SignalPqxdh.KeyIndAdversary S, SignalPqxdh.QueryBounded A ⟨1, 0, 6, 5⟩ ∧
      1 - ENNReal.ofReal (1 / (2 : ℝ) ^ 256) ≤ SignalPqxdh.KeyInd1KeyRealAdvantage S P A :=
  SignalPqxdh.NonVacuity.KeyIndUnboundedAttack.keyInd1KeyRealAdvantage_unbounded_attack
    S P hP hId hR hL

/-- **Headline Game 1 (random-oracle `KeyInd`, perfect KEM):** re-export of
`SignalPqxdh.NonVacuity.KeyIndUnboundedAttack.keyInd1KeyRoAdvantage_unbounded_attack`.
A 6-query unbounded adversary breaks `KeyInd1KeyRoAdvantage` with advantage `≥ 1 - 2^-256`. -/
theorem keyInd1KeyRo_unbounded_wins (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (hP : SignalPqxdh.WellFormedPrimitives P)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : SignalPqxdh.KeyIndAdversary S, SignalPqxdh.QueryBounded A ⟨1, 0, 6, 5⟩ ∧
      1 - ENNReal.ofReal (1 / (2 : ℝ) ^ 256) ≤ SignalPqxdh.KeyInd1KeyRoAdvantage S P A :=
  SignalPqxdh.NonVacuity.KeyIndUnboundedAttack.keyInd1KeyRoAdvantage_unbounded_attack
    S P hP hId hR hL

/-- **Headline Game 1 (live Lemma 1a `PqxdhKeyIndReadable`, δ-correct KEM):**
for every `PqxdhScenario S` with `1 < S.N_id`, `0 < S.N_recv`, and `0 < S.N_no_opk`, a 6-query
unbounded adversary breaks `sc.keyIndRoAdvantage` with advantage `≥ 1 - (sc.δ_kem + 2^-256)`. -/
theorem keyInd1KeyRo_delta_unbounded_wins (S : SignalPqxdh.Setup)
    (sc : SignalPqxdh.Security.Abstract.PqxdhScenario S)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : SignalPqxdh.KeyIndAdversary S, SignalPqxdh.QueryBounded A ⟨1, 0, 6, 5⟩ ∧
      1 - (sc.δ_kem + ENNReal.ofReal (1 / (2 : ℝ) ^ 256)) ≤ sc.keyIndRoAdvantage A :=
  AuthAttack.pqxdhScenario_keyIndRo_unbounded_attack S sc hId hR hL

/-! ## 2. `Auth1Key` (Lemma 1b `PqxdhAuthReadable`) -/

/-- **Headline Game 2 (live Lemma 1b `PqxdhAuthReadable`):**
for every `PqxdhScenario S` with `1 < S.N_id`, `0 < S.N_recv`, and `0 < S.N_no_opk`, a 6-query
unbounded adversary (`⟨1, 1, 6, 4⟩`) breaks `sc.auth1KeyAdvantage` with advantage `≥ 1 - sc.δ_kem`. -/
theorem auth1Key_unbounded_wins (S : SignalPqxdh.Setup)
    (sc : SignalPqxdh.Security.Abstract.PqxdhScenario S)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : SignalPqxdh.AuthAdversary S, SignalPqxdh.QueryBounded A ⟨1, 1, 6, 4⟩ ∧
      1 - sc.δ_kem ≤ sc.auth1KeyAdvantage A :=
  AuthAttack.pqxdhScenario_auth1Key_unbounded_attack S sc hId hR hL

/-! ## 3. Single-Session `SM.gameR` (Lemma 2 `SessionSecureReadable`) -/

/-- **Headline Game 3 (live Lemma 2 `SessionSecureReadable`):**
for every `SessionScenario Pt ℓ` with `0 < ℓ` and `14 ≤ sc.qep`, a 28-query honest-coin unbounded
adversary breaks `sc.advantage` (the single-session `SM.gameR` bias under `configRefuseEarlyBobCorr`)
with advantage `≥ 1 - (120 * sc.δ_dh + 56 * sc.δ_spqr)`. -/
theorem session_unbounded_wins {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [MainSecurity.BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (sc : SessionScenario Pt ℓ) (hℓpos : 0 < ℓ) (hqep : 14 ≤ sc.qep) :
    ∃ A : SessAdvA ℓ,
      SM.MakesAtMostQueries A 28 ∧
      SMHonestSendCoins A ∧
      1 - (120 * sc.δ_dh + 56 * sc.δ_spqr) ≤ sc.advantage A :=
  SessionAttack.session_unbounded_attack sc hℓpos hqep

/-! ## 4. Multi-Session `ComposedAdvantage` (Lemma 3a/3b `ModelSecure*Readable`) -/

/-- **Headline Game 4a (live Lemma 3a `ModelSecureStandardModelReadable`, unlinked):**
for **every** `CompositionBaseScenario Pt S ℓ` (with no link between `sc.P` and `(sc.C, sc.K, sc.Dh)`
and no `δ_kem` premise) with `1 ≤ S.N_id`, `1 ≤ S.N_recv`, `1 ≤ S.N_send_no_opk`, `0 < ℓ`, and
`14 ≤ sc.qep`, a 32-query honest-coin unbounded adversary breaks `sc.composedAdvantage` with
advantage `≥ 1 - (120 * sc.δ_dh + 56 * sc.δ_spqr)`. -/
theorem composed_unbounded_wins_unlinked {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [MainSecurity.BitCodec Pt] [Inhabited Pt]
    {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (sc : CompositionBaseScenario Pt S ℓ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (hℓpos : 0 < ℓ) (hqep : 14 ≤ sc.qep)
    (qp : MultiSessionQueryProfile)
    (hqTot : 3 ≤ qp.b.q_total) (hqOn : 3 ≤ qp.b.q_on) (hqStart : 1 ≤ qp.qStart)
    (hqs0 : 28 ≤ qp.qs 0) :
    ∃ A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool,
      qp.BoundsModel A ∧
      ModelHonestSendCoins A ∧
      1 - (120 * sc.δ_dh + 56 * sc.δ_spqr) ≤ sc.composedAdvantage A :=
  ComposedAttack.composed_unbounded_attack_unlinked sc
    hNid hNrecv hNsend hℓpos hqep qp hqTot hqOn hqStart hqs0

/-- **Headline Game 4b (live Lemma 3b `ModelSecureRandomOracleReadable`, unlinked):**
specialization of `composed_unbounded_wins_unlinked` to `CompositionScenario Pt S ℓ`. -/
theorem composed_unbounded_wins_scenario {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [MainSecurity.BitCodec Pt] [Inhabited Pt]
    {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (hℓpos : 0 < ℓ) (hqep : 14 ≤ sc.qep)
    (qp : MultiSessionQueryProfile)
    (hqTot : 3 ≤ qp.b.q_total) (hqOn : 3 ≤ qp.b.q_on) (hqStart : 1 ≤ qp.qStart)
    (hqs0 : 28 ≤ qp.qs 0) :
    ∃ A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool,
      qp.BoundsModel A ∧
      ModelHonestSendCoins A ∧
      1 - (120 * sc.δ_dh + 56 * sc.δ_spqr) ≤ sc.composedAdvantage A :=
  ComposedAttack.composed_unbounded_attack_unlinked_scenario sc
    hNid hNrecv hNsend hℓpos hqep qp hqTot hqOn hqStart hqs0

/-- **Headline Game 4c (linked 5-query epoch-1 attack on `ComposedAdvantage` at `modelPrims X W`):**
when PQXDH and `(W.C, W.Q.K)` are linked via `P := modelPrims X W`, a 5-query honest-coin
adversary breaks `ComposedAdvantage` already at `1 ≤ qep` with advantage `≥ 1 - 2 * δ_kem`
(no `corr` query and zero `δ_dh` / `δ_spqr` loss). -/
theorem composed_unbounded_wins_epoch1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (ℓ qep : ℕ) (δ_dh δ_kem : ℝ≥0∞)
    (hWF : SignalPqxdh.WellFormedPrimitivesδ (modelPrims X W))
    (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (hGroupKem : SessionGroupAndKemOK ℓ W.C W.Q.K Dh encPt encT decT δ_dh)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (hℓpos : 0 < ℓ) (hqep : 1 ≤ qep)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqTot : 3 ≤ b.q_total) (hqOn : 3 ≤ b.q_on) (hqStart : 1 ≤ qStart) (hqs0 : 1 ≤ qs 0) :
    let P := modelPrims X W
    ∃ A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool,
      ModelAdversaryPerInstanceBounded A b qStart qs ∧
      ModelHonestSendCoins A ∧
      1 - 2 * δ_kem ≤
        ComposedAdvantage
          (modelIface (ℓ := ℓ) P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT)
          A :=
  ComposedAttack.composed_unbounded_attack_epoch1 S X W Dh encPt encT decT ℓ qep δ_dh δ_kem
    hWF hKem hGroupKem hNid hNrecv hNsend hℓpos hqep b qStart qs hqTot hqOn hqStart hqs0

/-! ## 5. `CliAdvantage` (Theorem 2a/2b `CliSecureStandardModel` / `CliSecureRandomOracleHkdf`) -/

/-- **Headline Game 5 (live Theorem 2a/2b `CliAdvantage`, L4-decoupled):**
for every `elf : ElfImage` satisfying `CliPqxdhElfCorrect elf` and every `d : KeygenDeployment`
satisfying the non-degeneracy bounds and Theorem 2's statistical Kyber premises, a 5-query
honest-coin unbounded adversary breaks `CliAdvantage elf d A` with advantage at least
`1 - (2 * δ_kem + 2 * kemDecapsFailureTermActive d.setup 3 δ_kem + 2 * SampleNttDivergenceProb elf d A)`
where `δ_kem = ε_kyber + 2^-112`. -/
theorem cliPqxdh_unbounded_wins (elf : ElfImage) (hElf : CliPqxdhElfCorrect elf)
    (d : KeygenDeployment)
    (hNid : 1 ≤ d.setup.N_id) (hNsend : 1 ≤ d.setup.N_send_no_opk)
    (hℓpos : 0 < d.msgLen) (hqep : 1 ≤ d.maxEpochs)
    (hqTot : 3 ≤ d.queries.b.q_total) (hqOn : 3 ≤ d.queries.b.q_on)
    (hqStart : 1 ≤ d.queries.qStart) (hqs0 : 1 ≤ d.queries.qs 0)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen keygenPrimitives
           pure (pk == targetPk)] {true}
        ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (ε_kyber : ℝ≥0∞) (hKyberNoise : SignalPqxdh.KyberNoiseGap ε_kyber) :
    let δ_kem := ε_kyber + 1 / (2 : ℝ≥0∞) ^ 112
    ∃ A : CliGameAdversary d.setup d.msgLen (BitVec 512),
      d.queries.BoundsKeygenCli A ∧
      CliHonestSendCoins A ∧
      1 - (2 * δ_kem + 2 * SignalPqxdh.Security.kemDecapsFailureTermActive d.setup 3 δ_kem +
            2 * SampleNttDivergenceProb elf d A) ≤
        CliAdvantage elf d A :=
  CliAttack.cliAdvantage_unbounded_attack elf hElf d hNid hNsend hℓpos hqep
    hqTot hqOn hqStart hqs0 hKemColl ε_kyber hKyberNoise

end CryptoVerification.Tests.NonVacuity.UnboundedWins
