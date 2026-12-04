/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.Assumptions
public import Computational.Specifications.Assumptions.KeyInd1KeyReal

/-!
# Key indistinguishability with one-key identities and a random-oracle key derivation

**Trusted in part.** The promoted modular abstract word-RAM headlines (`HeadlineClean.lean`) unfold
`KeyInd1KeyRoAdvantage` and `pqxdhKeyIndImpl1KeyRo`; `KeyIndRoGap` (retained for legacy/Form-1
statements) is checked by Lean. Read with `Computational/Specifications/Pqxdh/Game.lean`
(`pqxdhKeyIndImpl`), `Assumptions.lean` (`GapDhWithSign`, `KemShCr`, `GapSigEufCma`), and
`KeyInd1KeyReal.lean`. See `Computational/docs/TRUSTED_BASE.md` and
`Computational/docs/DEVIATIONS.md` (DEV-CLI16).

The CLI and multi-session composition statements relate the real one-key handshake game
(`KeyInd1KeyRealAdvantage` / `KeyInd1KeyRealMPrimAdvantage`) to the one-key random-oracle game
(`KeyInd1KeyRoAdvantage` / shared-RO `KeyInd1KeyRoMPrimSharedAdvantage`, replacing `P.hkdfDerive96`
with one shared lazy `HkdfRO` cache across `.roQuery`, `initiate*`/`accept*`, and `MPrimGA`'s
`primSpec.hkdfDerive96`, DEV-PQ14 / DEV-CLI16), while Lemma 1 bounds `KeyInd1KeyRoAdvantage` under
`GapSigEufCma`, `KemShCr`, and `GapDhWithSign`. Against `pqxdhKeyIndImpl1KeyReal`,
`pqxdhKeyIndImpl1KeyRo` differs only in using `evalHkdfOrRo true` (`HkdfRO`) rather than
`evalHkdfOrRo false` (`P.hkdfDerive96`), as checked in
`Computational/Tests/Guards/KeyInd1KeyRoGuard.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

open OracleComp OracleSpec ENNReal

/-- Key-indistinguishability oracle with single-scalar identities and random-oracle key derivation.
Delegates `.initPrin u` to `pqxdhKeyIndImpl1KeyReal` and all other queries to
`pqxdhKeyIndImpl true S P`, which uses one shared lazy `HkdfRO` cache (`evalHkdfOrRo true`) across
`.roQuery`, `initiate*`, and `accept*` and disables `.revealDhSecrets`. -/
def pqxdhKeyIndImpl1KeyRo (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q =>
  match q with
  | .initPrin u => pqxdhKeyIndImpl1KeyReal S P (.initPrin u)
  | q => pqxdhKeyIndImpl true S P q

/-- Evaluate `primSpec` against a shared `KeyIndState S`: when `useRo = true`, `.hkdfDerive96`
consults and updates the **same** lazy `st.roCache` as `pqxdhKeyIndImpl1KeyRo` (`evalHkdfOrRo true`),
ensuring consistency between `.roQuery`, handshake KDF calls, and `primSpec.hkdfDerive96`; when
`useRo = false`, it evaluates concrete `P.hkdfDerive96` without mutating `st.roCache`. All other
`primSpec` queries delegate to `primImpl P`. -/
def primImplSharedHkdf (useRo : Bool) (S : Setup) (P : Primitives) :
    QueryImpl primSpec (StateT (KeyIndState S) ProbComp)
  | .hkdfDerive96 ikm => do
    let st ← get
    let (dk, roCache') ← liftM (evalHkdfOrRo useRo P st.roCache ikm)
    set { st with roCache := roCache' }
    return dk
  | q => liftM (primImpl P q)

/-- One-key key-indistinguishability experiment over an extended oracle `impl` (e.g.
`MPrimGA ℓ Pt + keyIndSpec S`) sharing `KeyIndState S`: runs `oa` from `KeyIndState.empty S secb`
and returns a uniform coin if any tested session fails classical freshness (flag `true`), or
`b' == secb` otherwise. Coincides definitionally with `pqxdhKeyInd1KeyExpForHandshake` when
`E = keyIndSpec S`. -/
def pqxdhKeyInd1KeyExpForShared {ιE : Type} {E : OracleSpec ιE}
    (S : Setup) (P : Primitives)
    (impl : QueryImpl E (StateT (KeyIndState S) ProbComp))
    (oa : OracleComp (unifSpec + E) Bool) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let fullImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
    impl
  let (b', finalSt) ← (simulateQ fullImpl oa).run initSt
  let allTestedClean :=
    finalSt.sessions.all (fun s =>
      !s.tested ||
        isKeyIndInitStillFresh P true finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
    finalSt.respSessions.all (fun r =>
      !r.tested ||
        isKeyIndRespStillFresh P true finalSt.principals finalSt.spkBundles finalSt.sessions r)
  if !allTestedClean then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

/-- Distinguishing advantage of `A` in `pqxdhKeyInd1KeyExpForHandshake` against
`pqxdhKeyIndImpl1KeyRo`. -/
noncomputable def KeyInd1KeyRoAdvantage (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ℝ≥0∞ :=
  𝒟[pqxdhKeyInd1KeyExpForHandshake S P (pqxdhKeyIndImpl1KeyRo S P) A].boolBias

/-- Opaque game-level HKDF-vs-RO gap (`HkdfRO`, DEV-PQ14; retained for legacy/Form-1 statements —
promoted abstract Clause 2 uses `KeyIndRoSoundMPrimAt` in `Composition/HeadlineAbstract.lean`):
bounds `KeyInd1KeyRealAdvantage` by `KeyInd1KeyRoAdvantage + ε`.

This legacy unshared wrapper (`KeyIndRoGap`, DEV-CLI16) is an unproved game-level gap hypothesis
and is **not** satisfied at `ε = 0` even in an idealized ROM whenever `A` can distinguish real
`P.hkdfDerive96` from the independent lazy RO `evalHkdfOrRo true` (via a separate
`primSpec.hkdfDerive96` oracle channel, or non-uniform advice hardcoding `P.hkdfDerive96 []`).
Clause 1 of Lemma 3 / Main CLI is unaffected, and promoted abstract Clause 2 (`KeyIndRoSoundMPrimAt`
in `Composition/HeadlineAbstract.lean`) now uses the unified shared lazy RO `mprimKeyIndSharedImpl`
(see `Computational/docs/DEVIATIONS.md`, `DEV-CLI16`). -/
def KeyIndRoGap (S : Setup) (P : Primitives) (A : KeyIndAdversary S) (ε : ℝ≥0∞) : Prop :=
  KeyInd1KeyRealAdvantage S P A ≤ KeyInd1KeyRoAdvantage S P A + ε

end SignalPqxdh
