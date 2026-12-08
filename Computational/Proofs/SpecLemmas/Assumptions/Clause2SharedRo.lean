/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Assumptions.Clause1Standard -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Complexity.ConcreteSecurityLemmas
import Computational.Proofs.SpecLemmas.Complexity.TwoClauseLemmas

/-!
# Clause 2: Unified Shared-Lazy-RO Soundness (`DEV-CLI16`) (`Clause2SharedRo`)

**Checked by Lean.** Layer 2 modular assumption module (`Computational/Specifications/Assumptions/`),
strictly additive and outside `Computational/Theorems/` closure. Its import closure contains only
`Assumptions/Clause1Standard`, `Complexity/*`, `Composition/HeadlineClean`,
`LibsignalCli/HeadlineClean`, `MainSecurity/*`, and Mathlib/VCVio — nothing from
`Proofs/ReductionDsl/` or `Proofs/`.

## Unified Shared Lazy Random Oracle (`KeyInd1KeyRoMPrimShared`)

Clause 2 of Lemma 3 (`ModelSecureAt`) and the Main CLI theorem (`CliRunnerSecure`) replaces the
protocol-level real-HKDF handshake term `InSecKeyInd1KeyRealMPrim` with the concrete 3-primitive
PQXDH bound `pqxdhKeyIndMPrimInSecBoundδ` (`GapSigMPrim`, `KemShCrMPrim`, `GapDhMPrim`) plus an
explicit random-oracle idealization gap `ε_ro`, guarded by two explicit hypotheses:

1. **Unified shared lazy RO soundness (`KeyIndRoSoundMPrimAt ... ε_ro`, `DEV-CLI16` Option (b)):**
   In `mprimKeyIndSharedImpl true`, both handshake KDF calls (`.roQuery`, `initiate*`, `accept*`
   in `pqxdhKeyIndImpl1KeyRo`) and `MPrimGA`'s `primSpec.hkdfDerive96` (`primImplSharedHkdf true`)
   consult and update the **same** lazy table `st.roCache` via `evalHkdfOrRo true`. Consequently,
   querying `.roQuery x` and `primSpec.hkdfDerive96 x` on the same `x` always returns identical
   `DRKey`s — the 1-query separate-channel consistency detector has advantage `0` (verified in
   `Proofs/WordRAM/Abstract/NonVacuityWitness.lean`, alongside `keyIndRoSoundMPrimAt_one` and
   `keyIndRoSoundMPrimAt_zero_of_ro`). Furthermore, `mprimKeyIndSharedImpl` enforces fail-closed
   domain separation (`isSharedRoSafePrimQuery` / `isSharedRoSafeSessOp`, enumerating every
   constructor explicitly), answering raw arbitrary-input `.sym (.hmacSha256Op _)`, `.grp _`
   (`extractPrfTag`, `rootExpandPrg`), `.samplePt`, and the 8 unformatted session/AEAD `primSpec`
   helpers (`rootCreateChain`, `aeadEnc`, `aeadDec`, etc.) with constant `default` in both worlds.
   Among allowed session/SPQR ops, every `HKDF-Expand`, wire-MAC, `chainStep`, and fixed-32-byte
   `HKDF-Extract` call is provably message-disjoint from `hkdfDerive96`'s `HKDF-Expand` inputs
   (`INFO_PQXDH`), while the variable-length `HKDF-Extract` calls in `spqrChainFromVn` (`Chain.new`)
   and `Authenticator.update` (`spqrNegotiateInit`/`spqrBraidSend`/`spqrBraidRecv`) are protected by
   key separation (fixed salt/key `0^32`, colliding with `PRK = HMAC(0^32, secrets)` with prob
   `2^-256`) and non-exposure of raw extract output (expanded strictly under disjoint labels
   `chainStartInfo` / `updateLabel ++ ep`).
   * In an idealized black-box HMAC-SHA256 / HKDF ROM (where `MP.P.hkdfDerive96` is independent of
     the adversary's program/advice `g`), `ε_ro` is negligible (`O(q^2 / 2^256)` under idealized
     HMAC, `0` under an idealized HKDF RO).
   * Against arbitrary non-uniform advice `D ≥ 768` for a fixed concrete `MP.P` (the standard
     auxiliary-input ROM caveat), `ε_ro` explicitly records the gap; unconditionally `ε_ro = 1`.
2. **Wire-bit ceiling (`res.n ≤ ramWireMax = 2 ^ 20`):**
   Clause 2 routes the intermediate `KeyInd` adversary through Lemma 1's PQXDH reductions, which
   require `n ≤ ramWireMax` (`128 KiB`) so every handshake query fits inside the `2 ^ 17`-bit
   target answer and bit-trie bounds on `RAMWordWindow`. Clause 1 does not invoke Lemma 1 and
   therefore carries no `n ≤ ramWireMax` cap.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.E2E.Abstract

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security.Abstract
open CryptoGames.RFC7748
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E CryptoVerification.SignalSession

/-! ## 1. Shared-RO Clause 2 hypothesis record & consistency / monotonicity facts -/

/-- Bundles the two explicit Clause 2 hypotheses for `p : Clause1Params`:
* `hWire : p.n_ki ≤ ramWireMax` (`2 ^ 20` bits = `128 KiB`), required by Lemma 1's PQXDH reduction;
* `hSound : KeyIndRoSoundMPrimAt ... ε_ro` (`DEV-CLI16` shared lazy RO soundness gap `ε_ro`). -/
structure Clause2SharedRoHypothesis {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (p : Clause1Params) where
  /-- Explicit shared-lazy-RO idealization gap `ε_ro` (`0` in idealized black-box ROM). -/
  ε_ro : ℝ≥0∞
  /-- Wire-bit ceiling `p.n_ki ≤ ramWireMax = 2 ^ 20` required by Clause 2's Lemma 1 routing. -/
  hWire : p.n_ki ≤ ramWireMax
  /-- Shared-RO soundness over `KeyIndMPrimProgRAMWithin` (`mprimKeyIndSharedImpl`). -/
  hSound : KeyIndRoSoundMPrimAt ℓ Pt S MP p.w p.n_ki p.T_ki p.D_B p.b_ki p.cAdvK ε_ro

/-- `KeyIndRoSoundMPrimAt` is monotone in the allowed idealization gap `ε_ro`. -/
theorem keyIndRoSoundMPrimAt_mono {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt} {w n_ki T D : ℕ} {b : QueryBudget} {q_mprim : ℕ}
    {ε₁ ε₂ : ℝ≥0∞} (hLe : ε₁ ≤ ε₂)
    (h : KeyIndRoSoundMPrimAt ℓ Pt S MP w n_ki T D b q_mprim ε₁) :
    KeyIndRoSoundMPrimAt ℓ Pt S MP w n_ki T D b q_mprim ε₂ :=
  fun g hg => (h g hg).trans (add_le_add_right hLe _)

/-- Weakening `ε_ro` in a `Clause2SharedRoHypothesis` preserves validity. -/
def Clause2SharedRoHypothesis.weaken {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt} {p : Clause1Params}
    (h : Clause2SharedRoHypothesis S MP p) {ε' : ℝ≥0∞} (hLe : h.ε_ro ≤ ε') :
    Clause2SharedRoHypothesis S MP p where
  ε_ro := ε'
  hWire := h.hWire
  hSound := keyIndRoSoundMPrimAt_mono hLe h.hSound

/-- **Exact shared-table consistency:** in `mprimKeyIndSharedImpl true`, querying
`primSpec.hkdfDerive96 ikm` via `MPrimGA` updates `st.roCache` using the exact same
`evalHkdfOrRo true MP.P st.roCache ikm` transition as `pqxdhKeyIndImpl1KeyRo` on `.roQuery ikm`. -/
theorem mprimKeyIndSharedImpl_ro_same_table {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (ikm : SignalPqxdh.Bytes) :
    (do
      let dk ← mprimKeyIndSharedImpl ℓ Pt true S MP (.inl (.inl (.hkdfDerive96 ikm)))
      return KeyIndResponse.drKeyResp dk) =
    mprimKeyIndSharedImpl ℓ Pt true S MP (.inr (.roQuery ikm)) := by
  funext st
  simp only [mprimKeyIndSharedImpl, isSharedRoSafePrimQuery, ↓reduceIte, primImplSharedHkdf,
    pqxdhKeyIndImpl1KeyRo, pqxdhKeyIndImpl, Bool.not_true, Bool.false_eq_true, pure_bind,
    bind_assoc]

/-- **Raw `.hmacSha256Op` neutralization:** in `mprimKeyIndSharedImpl` (for both `useRo = false`
and `useRo = true`), arbitrary-key/arbitrary-message `.sym (.hmacSha256Op w)` queries return
constant `0#256` independent of `MP.sP.C.F`, preventing a 5-query adversary from recomputing
`HKDF-SHA256(0^32, ikm, INFO_PQXDH, 96)` via the session oracle. -/
theorem mprimKeyIndSharedImpl_hmacSha256_const {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w : ℕ+) (k : BitVec 256) (msg : CryptoVerification.E2E.Bytes) :
    mprimKeyIndSharedImpl ℓ Pt useRo S MP (.inl (.inr ⟨.sym (.hmacSha256Op w), (k, msg)⟩)) =
      pure (0#256 : BitVec 256) :=
  rfl

/-- Bridge: `Clause2SharedRoHypothesis.hSound` matches `(sc.overhead advice qp res).sharedRoSound`
for Lemma 3 (`ModelSecure`). -/
theorem Clause2SharedRoHypothesis.ofComposition_sharedRoSound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (advice : CompositionAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp))
    (h : Clause2SharedRoHypothesis S sc.primBundle (Clause1Params.ofComposition sc advice qp res)) :
    (sc.overhead advice qp res).sharedRoSound h.ε_ro :=
  h.hSound

/-- Bridge: `Clause2SharedRoHypothesis.hSound` matches `(sc.overhead advice qp res).sharedRoSound`
for the Main CLI theorem (`CliRunnerSecure`). -/
theorem Clause2SharedRoHypothesis.ofCli_sharedRoSound {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (sc : CliScenario kem S ℓ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp))
    (h : Clause2SharedRoHypothesis S (kem.modelPrimsBundle ℓ)
      (Clause1Params.ofCli sc advice qp res)) :
    (sc.overhead advice qp res).sharedRoSound h.ε_ro :=
  h.hSound

/-! ## 2. Direct projections tying Clause 2 to `TwoClauseSecurity.underSharedRo` -/

/-- Projection of shared-lazy-RO Clause 2 from `TwoClauseSecurity`. -/
theorem twoClause_clause2_bound
    {adv commonTerms realKeyIndTerm roPrimTerm ε_ro : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (hTC : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hWire : wireBits ≤ ramWireMax) (hSound : roSound ε_ro) :
    adv ≤ 2 * (roPrimTerm + ε_ro) + commonTerms :=
  hTC.underSharedRo hWire ε_ro hSound

/-- Direct shared-RO Clause 2 projection from Lemma 3 (`ModelSecureAt`). -/
theorem modelSecure_clause2 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {advice : CompositionAdvice} {S : Setup} {ℓ : ℕ}
    (hSec : ModelSecureAt (Pt := Pt) advice S ℓ)
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hRo : Clause2SharedRoHypothesis S sc.primBundle
      (Clause1Params.ofComposition sc advice qp res))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hCoins : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A)) :
    let ov := sc.overhead advice qp res
    sc.composedAdvantage A ≤
      2 * (ov.pqxdhPrimBound + hRo.ε_ro) + (ov.sessionBoundSum + sc.spqrKemFailTerm qp) :=
  (hSec sc qp res A hBnd hCoins hRAM).underSharedRo hRo.hWire hRo.ε_ro hRo.hSound

/-- Direct shared-RO Clause 2 projection from the Main CLI headline (`CliRunnerSecure`). -/
theorem cliRunnerSecure_clause2 {advice : CliAdvice} {kem : KemChoice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice kem run exc? S ℓ)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hRo : Clause2SharedRoHypothesis S (kem.modelPrimsBundle ℓ)
      (Clause1Params.ofCli sc advice qp res))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsCli A)
    (hCoins : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A)) :
    let ov := sc.overhead advice qp res
    sc.advantage run A ≤
      2 * (ov.pqxdhPrimBound + hRo.ε_ro) +
        (ov.sessionBoundSum + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A) :=
  (hSec sc qp res A hBnd hCoins hRAM).underSharedRo hRo.hWire hRo.ε_ro hRo.hSound

/-- Combining Clauses 1 & 2 via `TwoClauseSecurity.le_min` on Lemma 3 (`ModelSecureAt`). -/
theorem modelSecure_clause1_and_clause2_min {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {advice : CompositionAdvice} {S : Setup}
    {ℓ : ℕ}
    (hSec : ModelSecureAt (Pt := Pt) advice S ℓ)
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hRo : Clause2SharedRoHypothesis S sc.primBundle
      (Clause1Params.ofComposition sc advice qp res))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hCoins : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A)) :
    let ov := sc.overhead advice qp res
    let common := ov.sessionBoundSum + sc.spqrKemFailTerm qp
    sc.composedAdvantage A ≤
      min (2 * ov.inSecKeyIndReal + common) (2 * (ov.pqxdhPrimBound + hRo.ε_ro) + common) :=
  Computational.Proofs.SpecLemmas.Complexity.TwoClauseLemmas.le_min
    (hSec sc qp res A hBnd hCoins hRAM) hRo.hWire hRo.hSound

/-- Combining Clauses 1 & 2 via `TwoClauseSecurity.le_min` on the Main CLI headline
(`CliRunnerSecure`). -/
theorem cliRunnerSecure_clause1_and_clause2_min {advice : CliAdvice} {kem : KemChoice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice kem run exc? S ℓ)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hRo : Clause2SharedRoHypothesis S (kem.modelPrimsBundle ℓ)
      (Clause1Params.ofCli sc advice qp res))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsCli A)
    (hCoins : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A)) :
    let ov := sc.overhead advice qp res
    let common := ov.sessionBoundSum + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A
    sc.advantage run A ≤
      min (2 * ov.inSecKeyIndReal + common) (2 * (ov.pqxdhPrimBound + hRo.ε_ro) + common) :=
  Computational.Proofs.SpecLemmas.Complexity.TwoClauseLemmas.le_min
    (hSec sc qp res A hBnd hCoins hRAM) hRo.hWire hRo.hSound

end CryptoVerification.E2E.Abstract
