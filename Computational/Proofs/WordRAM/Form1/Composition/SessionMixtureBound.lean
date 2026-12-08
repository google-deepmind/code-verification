/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound  -- proof-setup: allow-public-import HaltedModelRAMLink appears in public signatures
public import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse  -- proof-setup: allow-public-import hiddenSaltMixAvgG/sessionAdvantageMixAvgG appear in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix
import Computational.Proofs.WordRAM.Session.DslMaps

/-!
# Mixture-Averaged Session & Halted Composition Bounds (`SessionMixtureBound`, SC5)

Untrusted, proofs only. Bridges the multi-wire mixture-averaged `DeliverForge` bound
(`sessionAdvantageMixAvgGMW`) from `AbstractBoundCollapse` to `gameRTrackHalted`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound

open scoped ENNReal
open OracleComp
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh dummyKey)
open _root_.CryptoGames.SM (Adversary MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes DhKerUniform Encaps1Total configRefuseEarlyBobCorr
  paramsIdsWithSpqr sessionSchemeFixedSpk v1SessionRedsHaltedClamped)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix (
  boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (sessionAdvantageMixAvgGMW)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)

/-- Multi-wire tracker-halted single-session 5-hop mixture bias bound into
`sessionAdvantageMixAvgGMW` on `dslMaps` of `v1SessionRedsHaltedClamped ℓ` (hoists the 8-byte
HMAC-SHA256 forgery floor out of the per-slot FS-AEAD sum; consumable by both L3 and Main). -/
theorem boolBias_gameRTrackHalted_session_mixAvg_mw_le
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt)
    (hK : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x)
    (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hker : DhKerUniform Dh)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q) :
    𝒟[oa >>= fun o =>
        Prod.fst <$>
          gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ oa ida idb s
        (fun o => dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
        A :=
  boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le ℓ C K Dh encPt encT decT
    hK hD hℓ hDh hX hdec hdum hz hker qep q hq32 δ hδ oa ida idb s A hA

end Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound
