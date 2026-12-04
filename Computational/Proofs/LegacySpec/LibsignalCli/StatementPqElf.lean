/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPq
public import Computational.Specifications.Game.StatementPqOomGame
public import Computational.Proofs.LegacySpec.Reductions.Pqxdh.StatementPqReds
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Specifications.Assumptions.Kyber1024Correct
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta
public import Computational.Specifications.LibsignalCli.ElfNative

@[expose] public section

set_option autoImplicit false

/-!
# Whole-process ELF security statement for the PQXDH CLI

**Not trusted (moved out of `Specifications/`, D-14b).** No headline theorem depends on
this module; it was moved verbatim during the `ReductionDsl` retirement and is kept for the
existing proofs that use it.

**Checked by Lean.** Defines `CliPqxdhBinaryCorrectAndSecure`, the legacy `ReductionDsl` correctness and
cryptographic security predicate formerly instantiated at `cliElfBytes` in `Computational/Theorems/Main.lean`.
Read alongside `StatementPq.lean` (`cliPqExp`, `CliPqxdhAdvantage`), `StatementPqOomGame.lean`
(`CliPqxdhFlagProb`, `CliKemFailProb`), `StatementPqReds.lean`,
`Computational/Specifications/Assumptions/Kyber1024Correct.lean` (`KyberNoiseGap`),
`LibsignalBinary/Specifications/CryptoGames/KEM/Kyber1024KeyGen.lean` (`kyber1024KemKeyGen`),
`LibsignalBinary/Specifications/CryptoGames/DH/X25519Group.lean` (`X25519Pt`, `x25519Dh`,
`x25519EncPt`, `x25519EncT`, `x25519DecT`, `x25519Delta`), and
`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean` (`CliPqxdhElfCorrect`, `cliRun`).
See `Computational/docs/TRUSTED_BASE.md` and
`Computational/docs/DEVIATIONS.md`.

`CliPqxdhSecurityFor S ℓ ForRuns` is stated at the closed primitive bundle `realPEParams`
(FIPS 180-4 SHA-256 / SHA-512 compression, FIPS 197 AES-256, RFC 7748 X25519, round-3 Kyber-1024
encapsulation/decapsulation, FIPS 203 ML-KEM-768 incremental), the concrete Curve25519 prime-order
x-only subgroup (`X25519Pt`, `x25519Dh`, `x25519EncPt`, `x25519EncT`, `x25519DecT`, explicit
point-fiber bound `x25519Delta = 1 / 2 ^ 250`), and the concrete Curve25519/XEdDSA and round-3
CRYSTALS-Kyber-1024 unreached model operations
(`realUnreachedPrims CryptoGames.MLKEM.kyber1024KemKeyGen`: `x25519Base`, scalar arithmetic mod
`edOrderL`, cofactor-clearing subgroup projection `realPow8`, real XEdDSA signing `realXeddsaSign`,
reference DDH predicate `realIsValidDhTriple`, and concrete Kyber-1024 key generation
`kyber1024KemKeyGen`). It asserts cost- and query-bounded reductions (`L_cli`, `RK`, `D`, `reds`)
and establishes two upper bounds in `ℝ≥0∞` on `CliPqxdhAdvantage` for the runs selected by
`ForRuns`: first against `KeyInd1KeyRealAdvantage`, and second (given the HKDF random-oracle
idealization gap `KeyIndRoGap`, DEV-CLI16) against `pqxdhKeyIndAdvantageBoundActiveδ`
(`GapSigEufCma`, `KemShCr`, `GapDhWithSign`). Both bounds instantiate the Kyber-1024 decapsulation
failure parameter to `ε + 1 / 2 ^ 112` under the `SHA3-512` (`G`) + `SHAKE-256` (`PRF`) CBD-noise
idealization gap `KyberNoiseGap ε` (DEV-PQ21; key-generation wire lengths `(1568, 3168)` are
discharged unconditionally by `kyber1024_kem_delta_correct`), and include the Double Ratchet prefix
sum `prefixSum`, `2 * CliKemFailProb` evaluated directly on the adversary `A` (since
adversary-chosen send randomness controls the SPQR V1 ML-KEM-768 coins), and, when
`exc? = some exc`, `2 * CliPqxdhFlagProb` for excused aborts (`withExcusedAbortTerm`). The only
remaining primitive premise on `kyber1024KemKeyGen` is the `≤ 1 / 2 ^ 255` public-key collision
bound `_hKemColl` (which cannot be proved unconditionally for concrete unkeyed `SHA3-512` `G`
without an idealization on `SHA3-512`; see DEV-PQ21). The KEM-generic counterpart over an arbitrary
`kemKeyGen` and `δ_kem` lives in `StatementPqElfAnyKem.lean` (`CliPqxdhSecurityForAnyKem`).

`CliPqxdhElfSecure` specializes `CliPqxdhSecurityFor` to the hook-free, unpatched `Program.pureMem`
ELF runner `cliRun elf` (starting directly from plain `ElfImage.loadState` with zero instruction
overrides, zero external hooks, and zero initial memory patches) at the closed primitive bundle
`realPEParams` (`realCrypto`, `realPqxdhPrims`: FIPS 180-4 SHA-256 / SHA-512 compression, FIPS 197
AES-256, RFC 7748 X25519, round-3 Kyber-1024, and FIPS 203 ML-KEM-768 incremental, matching
`CliPqxdhElfCorrect` in `CliPqxdhBinaryCorrectAndSecure`), the concrete Curve25519 prime-order
x-only subgroup, and concrete round-3 CRYSTALS-Kyber-1024 key generation `kyber1024KemKeyGen`, with
`exc? := some (CliReachesSampleNttStuck elf)` (adding the `2 * CliPqxdhFlagProb` `SampleNTT`
seed-divergence term via `withExcusedAbortTerm`, DEV-CLI22) and no `.OutOfMemory` hypothesis or
allocation-failure term under the modelled 1 GiB physical-memory budget. Every instruction executes
directly from plain loaded ELF memory, including stock Rust `std` panic paths (running through musl
`abort` to `.Signaled 6`) and `aes`, `sha2`, `spqr`, and `std_detect` LSE CPU-feature probes against
the pinned auxv (`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`: FP, ASIMD, AES, PMULL, SHA1, SHA2, CRC32,
ATOMICS/LSE, CPUID, ASIMDRDM, DCPOP, SHA3, and SHA512 enabled; `AT_RANDOM` = 16 zero bytes); the
`.symtab` trust point is limited to the 5 `SampleNTT` entry addresses (`Obj.lookupUnique`) used only
in the `CliReachesSampleNttStuck` excuse.

Scope follows `Computational/docs/DEVIATIONS.md`: unpartnered first-message payload privacy and
authentication are covered by the `Auth` conjunct of Lemma 1 rather than folded into this game
(DEV-C5), and as in `CliBinaryPq.lean`, the statement applies to the modelled auxv
(`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`, DEV-CLI10) and excludes subsequent calls after an accepted
non-matching pre-key `recv` (DEV-CLI11).
-/

open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.RFC7748 CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession

/-! ## Canonical CLI PQXDH security proposition -/

/-- Canonical CLI PQXDH security statement at `realPEParams`, the concrete Curve25519 prime-order
x-only subgroup (`X25519Pt`, `x25519Dh`, `x25519EncPt`, `x25519EncT`, `x25519DecT`,
`x25519Delta = 1 / 2 ^ 250`), and round-3 CRYSTALS-Kyber-1024 key generation
`CryptoGames.MLKEM.kyber1024KemKeyGen` with concrete decapsulation failure parameter
`ε + 1 / 2 ^ 112` under `SignalPqxdh.KyberNoiseGap ε` (DEV-PQ21; key-generation wire lengths
`(1568, 3168)` proved unconditionally by `kyber1024_kem_delta_correct`, public-key collision bound
`_hKemColl` retained as a premise), parameterized by the run quantifier `ForRuns` over
`(run, exc?)`. Asserts cost- and query-bounded reductions and bounds `CliPqxdhAdvantage` against
`KeyInd1KeyRealAdvantage` and (given `KeyIndRoGap`) `pqxdhKeyIndAdvantageBoundActiveδ`.
Cost bounds (`CliAdapterCostBounded`, `CompositionCostedReductionFamilyBounded`) track both total
queries `qTot = b.q_total + qStart + qDR` and per-kind counts (`bhKindCounts b qStart qDR`)
separating online queries (`b.q_on`, `qStart`, `qDR`) from offline random-oracle queries
(`b.q_ro`), while the `KeyInd` bound depends only on `b_ki.q_on`. -/
def CliPqxdhSecurityFor
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (ForRuns : (CliRun → Option (Inputs → Prop) → Prop) → Prop) :
    Prop :=
  ∃ (L_cli : CliToModelAdapterProg S ℓ x25519DecT x25519EncT)
    (RK : SignalPqxdh.Security.KeyIndCostedReductionFamily S)
    (D : SessionCostedReductionFamily X25519Pt ℓ)
    (reds : ∀ (P : SignalPqxdh.Primitives) (qep : ℕ),
        CompositionCostedReductionFamily S ℓ P realPEParams.C realPEParams.Q.K qep
          x25519DecT x25519EncT),
    SignalPqxdh.Security.KeyIndCostedReductionBounds S RK ∧
    SignalPqxdh.Security.KeyIndReductionQueryBounds S RK.eval ∧
    SessionCostedReductionFamilyBounded ℓ D ∧
    ((∀ (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ),
        CliAdapterCostBounded x25519DecT x25519EncT b qStart qDR L_cli) ∧
     (∀ (P : SignalPqxdh.Primitives) (qep : ℕ),
        CompositionCostedReductionFamilyBounded P realPEParams.C realPEParams.Q.K qep
          x25519DecT x25519EncT (reds P qep))) ∧
    ForRuns fun run exc? =>
      let X := realUnreachedPrims CryptoGames.MLKEM.kyber1024KemKeyGen
      let P := modelPrims X realPEParams
      ∀ (_hKemColl : ∀ targetPk,
            𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen P; pure (pk == targetPk)] {true}
              ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qInst := Finset.sup (Finset.range qStart) qs
        let qTot := b.q_total + qStart + qDR
        let B_A := L_cli.eval (fun _ => cliGameAdversaryReassoc A) ()
        let Re := reds P qep b qStart qDR qInst
        let b_ki := keyIndReductionBudget S qStart b
        let advK : SignalPqxdh.KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
        ∃ (hK : SignalPqxdh.QueryBounded advK b_ki),
          (∀ k < qStart,
            ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
            ∀ flip,
            SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
          let prefixSum :=
            ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              bhPrefixFullBoundMixV1With S P ℓ D realPEParams.C realPEParams.Q.K
                x25519Dh x25519EncPt x25519EncT x25519DecT qep qTot (qs k) x25519Delta k flip Re B_A
          CliPqxdhAdvantage S run X realPEParams ℓ qep x25519DecT x25519EncT A ≤
            withExcusedAbortTerm S run X realPEParams ℓ qep x25519DecT x25519EncT A exc?
              (2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P advK + prefixSum +
                SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
                2 * CliKemFailProb S run X realPEParams ℓ qep x25519DecT x25519EncT A) ∧
          (∀ ε_ro : ℝ≥0∞, SignalPqxdh.KeyIndRoGap S P advK ε_ro →
            CliPqxdhAdvantage S run X realPEParams ℓ qep x25519DecT x25519EncT A ≤
              withExcusedAbortTerm S run X realPEParams ℓ qep x25519DecT x25519EncT A exc?
                (2 * (let R := RK.eval
                      let Ab : SignalPqxdh.BoundedAdv (SignalPqxdh.KeyIndAdversary S) b_ki := ⟨advK, hK⟩
                      SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ S b_ki.q_on (ε + 1 / 2 ^ 112)
                        (SignalPqxdh.GapSigEufCma P P.isValidDhTriple (R.sig _ Ab))
                        (SignalPqxdh.KemShCr P (R.shcr _ Ab))
                        (SignalPqxdh.GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdh _ Ab)) + ε_ro)
                  + prefixSum + SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112)
                  + 2 * CliKemFailProb S run X realPEParams ℓ qep x25519DecT x25519EncT A))

end CryptoVerification.E2E

namespace CryptoVerification.LibsignalCli

open Arm64 Arm64.Process
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec
  CryptoVerification.E2E CryptoVerification.SignalSession

/-! ## Whole-process ELF security statements -/

/-- Specializes `CliPqxdhSecurityFor` to the hook-free, unpatched `Program.pureMem` ELF runner
`cliRun elf` at the closed primitive bundle `realPEParams`, the concrete Curve25519 prime-order
x-only subgroup (`X25519Pt`, `x25519Dh`, `x25519Delta = 1 / 2 ^ 250`), and round-3
CRYSTALS-Kyber-1024 key generation `kyber1024KemKeyGen` (`δ_kem = ε + 1 / 2 ^ 112` under
`KyberNoiseGap ε`), with `exc? := some (CliReachesSampleNttStuck elf)` (adding the
`2 * CliPqxdhFlagProb` `SampleNTT` seed-divergence term, DEV-CLI22) and no `.OutOfMemory`
hypothesis. -/
abbrev CliPqxdhElfSecure (S : SignalPqxdh.Setup) (ℓ : ℕ) (elf : ElfImage) : Prop :=
  CliPqxdhSecurityFor S ℓ fun Bound =>
    Bound (cliRun elf) (some (CliReachesSampleNttStuck elf))

/-- `bytes` parses as an `ElfImage` satisfying both `CliPqxdhElfCorrect` and `CliPqxdhElfSecure`. -/
def CliPqxdhBinaryCorrectAndSecure (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliPqxdhElfCorrect elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ),
      CliPqxdhElfSecure S ℓ elf

end CryptoVerification.LibsignalCli
