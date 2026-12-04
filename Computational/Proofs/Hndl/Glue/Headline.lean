/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.PqxdhHndl
public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.Hndl.Glue.GameEquivBase
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.Hndl.CompCli.Headline
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims

/-!
# End-to-End Standard-Model Post-Quantum HNDL ELF-Direct CLI Security Headlines

Plugs the proved standard-model 1-key HNDL PQXDH handshake security theorem (`PR #1591`,
`Computational/Proofs/Hndl/Pqxdh/HeadlineProof.lean`) directly into the ELF-direct multi-session
HNDL CLI composition theorem (`PR #1586`, `Computational/Proofs/Hndl/CompCli/Headline.lean`) via
the zero-loss game/type equivalence adapters in `GameEquivBase.lean`, landing on the Tier-1
standard-model primitive games of `PR #1580` (`SignalPqxdh.Hndl.KemIndCca` and
`SignalPqxdh.Hndl.HkdfPrf` in `Assumptions/HndlAssumptions.lean`).

## Headline Theorems

1. **`cliPqxdhHndlSecureAnyKem_unconditional_of_elfCorrect` &
   `cliPqxdhHndlSecure_unconditional_of_binaryCorrect`:**
   Single unconditional, end-to-end, ELF-direct standard-model Tier-1 HNDL security theorems
   (KEM-generic and concrete Round-3 CRYSTALS-Kyber-1024 with `δ_kem = ε + 1 / 2 ^ 112` under
   `KyberNoiseGap ε`) with:
   * **zero** remaining handshake security hypothesis (`KeyInd1KeyHndlAdvantage` discharged),
   * **zero** random oracle (`useRo = false`, real `P.hkdfDerive96`),
   * **zero** classical X25519 / Gap-DH / XEdDSA / CKA hardness assumptions (`.revealDhSecrets`
     enabled on the handshake, zero-DDH symmetric-ratchet bound on sessions),
   * explicit `Bounded` query-budget certificates on all three transparent (`@[expose]`),
     `Primitives`-agnostic straight-line handshake reductions (`hndlCtCollSpecAdv`,
     `hndlKemCcaPrimRoSpecAdv`, `hndlHkdfPrfPrimRoSpecAdv`),
   * `0 sorry` and strictly `std3` axioms (`[propext, Classical.choice, Quot.sound]`).
2. **`cliPqxdhHndlSecure_scalar_unconditional_of_binaryCorrect` &
   `cliPqxdhHndlSecure_fullScalar_of_binaryCorrect`:**
   Closed-form scalar convenience wrappers combining the unconditional `#1591` handshake bound
   with `#1586`'s 7-primitive zero-DDH `SessHndlAdvClasses` / `SessHndlInSecValues` session bound
   (and optionally 2-primitive `HndlHandshakeAdvClasses` / `HndlHandshakeInSecValues` for a full
   9-primitive closed-form bound with zero unbounded `∀ B` quantifiers).
3. **`cliPqxdhHndlSecure_ramSeam_of_binaryCorrect`:**
   Conditional Word-RAM cost-lifting seam theorem replacing the explicit handshake reductions with
   `#1580`'s `(w, T, D)`-bounded `InSecKemIndCca` and `InSecHkdfPrf` suprema (using the
   `primSpec`-routed `.roQuery` reductions for arbitrary `b.q_ro ≥ 0`, with zero `P`-embedding).

## Instantiation on `cliElfBytes` (`CliElfLib`)

Because `Computational.lean` is a `@[default_target]` library subject to `scripts/check_lib_roots.py`
L4 (`DEFAULT-REACHES-CLIELF`), modules imported by `Computational.lean` must not import
`LibsignalBinary.Specifications.SignalSession.CliElf` or `LibsignalBinary.Proofs.CliElfProof`.
All binary headlines here take `(bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes)`
and instantiate on the concrete AArch64 `libsignal-cli` ELF in one line inside `CliElfLib`
(`Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean` / `Computational/Theorems/Main.lean`):

```lean
cliPqxdhHndlSecure_unconditional_of_binaryCorrect cliElfBytes libsignal_cli_pq_binary_correct_proof
```

## Remaining Word-RAM Cost-Lifting Seam (Follow-Up Task)

This glue layer closes the entire `OracleComp`-level standard-model HNDL chain (`#1591` + `#1586`
+ `#1580` game definitions). Connecting these explicit straight-line reductions to `#1580`'s
`(w, T, D)`-bounded native Word-RAM `InSec*` suprema (`HeadlineHndlAbstract.PqxdhHndlKeyIndAbstractδ`
and a Word-RAM-lifted HNDL CLI headline) requires the following cleanly isolated follow-up pieces:

1. **Word-RAM compilation of `#1591`'s three handshake reductions:**
   Compile `hndlCtCollSpecAdv`, `hndlKemCcaSpecAdv` / `hndlKemCcaPrimRoSpecAdv`, and
   `hndlHkdfPrfSpecAdv` / `hndlHkdfPrfPrimRoSpecAdv` (all `@[expose]` straight-line,
   non-rewinding, `Primitives`-agnostic `OracleComp` reductions over
   `PrimBaseSpec + {kemCcaSpec, hkdfPrfSpec}`) into `KemIndCcaNativeRAMWithin w T D` and
   `HkdfPrfNativeRAMWithin w T D` (then apply `GameEquivBase.pqxdh_hndl_key_ind_inSec_of_ramLifting`,
   `GameEquivBase.compCli_hndl_key_ind_inSec_of_ramLifting`, or
   `cliPqxdhHndlSecure_ramSeam_of_binaryCorrect`).
2. **Word-RAM membership for `#1586`'s zero-DDH session reductions (`MultiSessHndlRedsInClasses`):**
   Instantiate `cls : SessHndlAdvClasses X25519Pt ℓ` with the 7 Word-RAM symmetric/KDF classes
   (`SessMPrimOracleAdvRAMWithin` / `SessMPrimPrgAdvRAMWithin`) and lift `bhHndlKindRedWithSessionTracked`
   and `bhHndlPrefixRedWithSessionTracked` (reusing the existing `WordRAM/Form1/Composition/` and
   `WordRAM/Session/` cost-lifting machinery with `.revealDhSecrets` enabled and SM `corr-P` stripped).
3. **Budget & bound-shape alignment between `#1591` and `#1580`'s `HeadlineHndlAbstract`:**
   * **Query budgets:** `#1591` proves `q_dec ≤ b.q_total`, `q_prf ≤ b.q_total`, and
     `q_prim ≤ hndlRedPrimBudget S b`, whereas `#1580`'s `pqxdhHndlKeyIndBoundδ` uses
     `hndlKemDecQueryBudget S b = min (min b.q_on b.q_total) S.N_recv_tot`,
     `hndlHkdfPrfQueryBudget S b = min (min b.q_on b.q_total) S.N_sess_tot + 1`, and
     `primQueryBudget S b`.
   * **Static vs. activity-bounded scaling & `ctColl` vs. `KemShCr`:** `#1591`'s
     `hndlPqxdhAdvantageBound` scales by static `S.N_spk_tot` / `S.N_send_tot` and bounds honest
     KEM ciphertext collisions via the 1-query `KemIndCca` adversary `hndlCtCollSpecAdv` (needing
     zero `KemShCr`), whereas `#1580`'s `pqxdhHndlKeyIndBoundδ` scales by `activeSpkCount S b.q_on`
     / `activeSendCount S b.q_on` and uses `InSecKemShCr`.
   * **`.roQuery` routing (already closed for arbitrary `b.q_ro ≥ 0`):** `#1586`'s
     `CompCli.Defs.pqxdhKeyIndImpl1KeyHndl` answers `.roQuery secrets` via stateless
     `P.hkdfDerive96 secrets`, whereas `#1580`/`#1591`'s `pqxdhKeyIndImpl1KeyHndl` returns
     `.noneResp`. The CLI reductions `hndlKemCcaPrimRoSpecAdv` and `hndlHkdfPrfPrimRoSpecAdv`
     route `.roQuery secrets` directly through `primSpec.hkdfDerive96 secrets` (charging
     `1 ≤ hndlStepPrimBudget S b` primitive query per `.roQuery` within the same
     `hndlRedPrimBudget S b` bound, with zero `P`-embedding), and `GameEquivBase` proves exact
     `ProbComp` and advantage equality to `#1591` via `stripRoQuery P`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Glue.Headline

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliPqxdhExcusedAbort L_bh cliGameAdversaryReassoc keyIndReductionBudget modelPrims
  realUnreachedPrims stageOneAsProbComp v1SessionRedsHaltedRaw)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuck cliRun realPEParams)
open SignalPqxdh.Hndl (HkdfPrfNativeRAMWithin InSecHkdfPrf InSecKemIndCca KemIndCcaNativeRAMWithin)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.Hndl.Pqxdh.Defs (hndlPqxdhAdvantageBound hndlRedPrimBudget)
open Computational.Proofs.Hndl.CompCli.Defs (CliKemFailProbHndl CliPqxdhHndlAdvantage
  CliPqxdhHndlFlagProb MultiSessHndlRedsInClasses SessHndlAdvClasses SessHndlInSecValues
  SessHndlPrimitiveBounds bhHndlKindRedWithSessionTracked bhHndlPrefixRedWithSessionTracked
  pqxdhKeyIndImpl1KeyHndl sessionHndlAdvantageBound sessionHndlScalarBound guardPostCorrCli)
open Computational.Proofs.Hndl.CompCli.Headline (cliPqxdhHndlSecureAnyKem_of_elfCorrect
  cliPqxdhHndlSecure_scalar_of_binaryCorrect)
open Computational.Proofs.Hndl.Glue.GameEquivBase (HndlHandshakeAdvClasses
  HndlHandshakeInSecValues HndlHandshakePrimitiveBounds HndlHandshakeRedsInClasses
  compCli_hndl_key_ind_inSec_of_ramLifting compCli_keyInd1KeyHndlBoundAt_of_pqxdh
  hndlCtCollSpecAdv hndlCtCollSpecAdv_bounded hndlHandshakeBoundForCompCli
  hndlHandshakeBoundForCompCli_le_scalar hndlHkdfPrfPrimRoSpecAdv
  hndlHkdfPrfPrimRoSpecAdv_bounded hndlKemCcaPrimRoSpecAdv hndlKemCcaPrimRoSpecAdv_bounded)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  cryptoWellFormedPrimitivesδ_realUnreachedPrims)

/-! ## 1. Unconditional End-to-End Standard-Model HNDL Security (KEM-Generic & Kyber-1024) -/

/-- **KEM-generic unconditional multi-session HNDL CLI security on any `CliPqxdhElfCorrect` ELF:**
eliminates the handshake `KeyInd1KeyHndlAdvantage` term completely using `#1591`, replacing it
with `2 * hndlHandshakeBoundForCompCli` expressed directly over `#1580`'s
`SignalPqxdh.Hndl.KemIndCca` and `SignalPqxdh.Hndl.HkdfPrf`, together with explicit query-budget
certificates for all three straight-line handshake reductions. Zero random oracle and zero
classical X25519/Gap-DH/XEdDSA/CKA hardness assumptions. -/
theorem cliPqxdhHndlSecureAnyKem_unconditional_of_elfCorrect
    (elf : ElfImage) (hElf : CliPqxdhElfCorrect elf)
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
    (hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
      (kemKeyGen seed).2.length = 3168)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
             (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
           pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (δ_kem : ℝ≥0∞)
    (hKemBin : SignalPqxdh.KemDeltaCorrect
      (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let X := realUnreachedPrims kemKeyGen
    let P := modelPrims X realPEParams
    let T := kemFailCoreTracker
      (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
      (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
      realPEParams.C.F realPEParams.Q.K
    let ki := pqxdhKeyIndImpl1KeyHndl S P
    let bK := keyIndReductionBudget S qStart b
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
    let advK : SignalPqxdh.KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
    let redKem := hndlKemCcaPrimRoSpecAdv S bK advK
    let redPrf := hndlHkdfPrfPrimRoSpecAdv S bK advK
    (hndlCtCollSpecAdv.Bounded ∧ hndlCtCollSpecAdv.q_dec = 0 ∧ hndlCtCollSpecAdv.q_prim = 1) ∧
    (redKem.Bounded ∧ redKem.q_dec ≤ bK.q_total ∧ redKem.q_prim ≤ hndlRedPrimBudget S bK) ∧
    (redPrf.Bounded ∧ redPrf.q_prf ≤ bK.q_total ∧ redPrf.q_prim ≤ hndlRedPrimBudget S bK) ∧
    CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      2 * hndlHandshakeBoundForCompCli S P δ_kem bK advK +
        (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
            realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
            (min qep (qs k + 4)) (qs k) x25519Delta
            (stageOneAsProbComp
              ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
            (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
            (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K
              qep x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
        2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  intro X P T ki bK qDR qTot B_A advK redKem redPrf
  obtain ⟨hQ, hCli⟩ := cliPqxdhHndlSecureAnyKem_of_elfCorrect elf hElf S ℓ kemKeyGen hKemValid
    hKemColl δ_kem hKemBin qep hℓ b qStart qs hq32 A hA
  have hWf := cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl
  have hKi : Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage S P advK ≤
      hndlHandshakeBoundForCompCli S P δ_kem bK advK :=
    compCli_keyInd1KeyHndlBoundAt_of_pqxdh S P hWf δ_kem hKemBin bK advK hQ
  refine ⟨hndlCtCollSpecAdv_bounded, hndlKemCcaPrimRoSpecAdv_bounded S bK advK,
    hndlHkdfPrfPrimRoSpecAdv_bounded S bK advK, hCli.trans ?_⟩
  gcongr

/-- **Unconditional end-to-end ELF-direct standard-model Tier-1 HNDL security headline
(Round-3 CRYSTALS-Kyber-1024):**
Plugs `#1591`'s proved standard-model PQXDH HNDL handshake bound directly into `#1586`'s
ELF-direct binary HNDL composition theorem (`cliPqxdhHndlSecure_of_binaryCorrect`) on any ELF
binary `bytes` satisfying `CliPqxdhBinaryCorrect bytes` (instantiable at `cliElfBytes` in one line
via `libsignal_cli_pq_binary_correct_proof`), with:
* **zero** remaining handshake security hypothesis,
* **zero** random oracle,
* **zero** classical X25519 / Gap-DH / XEdDSA / CKA hardness assumptions,
* explicit `Bounded` query-budget certificates on the `#1580`-typed handshake reductions, and
* `0 sorry` / `std3` axioms only. -/
theorem cliPqxdhHndlSecure_unconditional_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let ki := pqxdhKeyIndImpl1KeyHndl S P
        let bK := keyIndReductionBudget S qStart b
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qTot := b.q_total + qStart + qDR
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        let redKem := hndlKemCcaPrimRoSpecAdv S bK advK
        let redPrf := hndlHkdfPrfPrimRoSpecAdv S bK advK
        (hndlCtCollSpecAdv.Bounded ∧ hndlCtCollSpecAdv.q_dec = 0 ∧ hndlCtCollSpecAdv.q_prim = 1) ∧
        (redKem.Bounded ∧ redKem.q_dec ≤ bK.q_total ∧ redKem.q_prim ≤ hndlRedPrimBudget S bK) ∧
        (redPrf.Bounded ∧ redPrf.q_prf ≤ bK.q_total ∧ redPrf.q_prim ≤ hndlRedPrimBudget S bK) ∧
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlHandshakeBoundForCompCli S P (ε + 1 / 2 ^ 112) bK advK +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
                realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
                (min qep (qs k + 4)) (qs k) x25519Delta
                (stageOneAsProbComp
                  ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                    x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
                (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
                (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K
                  qep x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  exact ⟨elf, hParse, hElf, fun S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 A hA =>
    cliPqxdhHndlSecureAnyKem_unconditional_of_elfCorrect elf hElf S ℓ kyber1024KemKeyGen hKemValid
      hKemColl (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) qep hℓ b qStart qs hq32 A hA⟩

/-! ## 2. Scalar Convenience Wrappers (Session `SessHndlAdvClasses` & Full 9-Primitive) -/

/-- **Unconditional scalar-session ELF-direct standard-model HNDL headline (Round-3 Kyber-1024):**
Plugs `#1591` directly into `#1586`'s `cliPqxdhHndlSecure_scalar_of_binaryCorrect` via
`compCli_keyInd1KeyHndlBoundAt_of_pqxdh`, eliminating the handshake hypothesis completely while
bounding the `qStart` sessions via `#1586`'s 7-primitive zero-DDH `SessHndlAdvClasses` /
`SessHndlInSecValues` interface. -/
theorem cliPqxdhHndlSecure_scalar_unconditional_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (cls : SessHndlAdvClasses X25519Pt ℓ)
        (E : SessHndlInSecValues)
        (_hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ cls E)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hCls : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
          S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
          b qStart qs
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
          cls),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let bK := keyIndReductionBudget S qStart b
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlHandshakeBoundForCompCli S P (ε + 1 / 2 ^ 112) bK advK +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta E) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  obtain ⟨elf, hParse, hElf, hSec⟩ := cliPqxdhHndlSecure_scalar_of_binaryCorrect bytes hL4
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  refine ⟨elf, hParse, hElf, ?_⟩
  intro S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 cls E hE A hA hCls
  have hWf := cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen hKemValid hKemColl
  have hHndlKi := compCli_keyInd1KeyHndlBoundAt_of_pqxdh S
    (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
    hWf (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) (keyIndReductionBudget S qStart b)
  exact hSec S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32
    (hndlHandshakeBoundForCompCli S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
      (ε + 1 / 2 ^ 112) (keyIndReductionBudget S qStart b))
    hHndlKi cls E hE A hA hCls

/-- **Full 9-primitive closed-form scalar ELF-direct standard-model HNDL headline (Round-3
Kyber-1024):**
Combines `#1591` (2 post-quantum handshake primitives: `KemIndCca`, `HkdfPrf` via
`HndlHandshakeAdvClasses` / `HndlHandshakeInSecValues`) and `#1586` (7 symmetric/KDF session
primitives via `SessHndlAdvClasses` / `SessHndlInSecValues`) into a single closed-form bound on
`CliPqxdhHndlAdvantage` with zero random oracle, zero classical DH/signature hardness, and zero
unbounded `∀ B` primitive quantifiers. -/
theorem cliPqxdhHndlSecure_fullScalar_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (clsH : HndlHandshakeAdvClasses)
        (H : HndlHandshakeInSecValues)
        (_hH : HndlHandshakePrimitiveBounds
          (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams) clsH H)
        (clsS : SessHndlAdvClasses X25519Pt ℓ)
        (E : SessHndlInSecValues)
        (_hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ clsS E)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hClsH :
          let X := realUnreachedPrims kyber1024KemKeyGen
          let P := modelPrims X realPEParams
          let T := kemFailCoreTracker
            (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
            (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
            realPEParams.C.F realPEParams.Q.K
          let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
          let advK : SignalPqxdh.KeyIndAdversary S :=
            ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
          HndlHandshakeRedsInClasses S (keyIndReductionBudget S qStart b) advK clsH)
        (_hClsS : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
          S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
          b qStart qs
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
          clsS),
        let X := realUnreachedPrims kyber1024KemKeyGen
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlPqxdhAdvantageBound S (ε + 1 / 2 ^ 112) H.kemIndCca H.kemIndCca H.hkdfPrf +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta E) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  obtain ⟨elf, hParse, hElf, hSec⟩ :=
    cliPqxdhHndlSecure_scalar_unconditional_of_binaryCorrect bytes hL4
  refine ⟨elf, hParse, hElf, ?_⟩
  intro S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 clsH H hH clsS E hE A hA hClsH hClsS
  have hBase := hSec S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 clsS E hE A hA hClsS
  have hHand := hndlHandshakeBoundForCompCli_le_scalar S
    (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
    (ε + 1 / 2 ^ 112) (keyIndReductionBudget S qStart b) _ clsH H hH hClsH
  refine hBase.trans ?_
  gcongr

/-! ## 3. Word-RAM Cost-Lifting Seam Theorem (`#1580` `InSec*` Bridge) -/

/-- **Word-RAM Cost-Lifting Seam Theorem on `CliPqxdhBinaryCorrect`:**
Cleanly isolates the exact remaining Word-RAM cost-lifting obligations needed to express the
handshake term directly in terms of `#1580`'s `(w, T, D)`-bounded `InSecKemIndCca` and
`InSecHkdfPrf` suprema (alongside `#1586`'s `SessHndlAdvClasses` for the 7 session primitives). -/
theorem cliPqxdhHndlSecure_ramSeam_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (w T D q_dec q_prf q_prim : ℕ)
        (_hq_dec : (keyIndReductionBudget S qStart b).q_total ≤ q_dec)
        (_hq_prf : (keyIndReductionBudget S qStart b).q_total ≤ q_prf)
        (_hq_prim1 : 1 ≤ q_prim)
        (_hq_prim : hndlRedPrimBudget S (keyIndReductionBudget S qStart b) ≤ q_prim)
        (clsS : SessHndlAdvClasses X25519Pt ℓ)
        (E : SessHndlInSecValues)
        (_hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ clsS E)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hRam :
          let X := realUnreachedPrims kyber1024KemKeyGen
          let P := modelPrims X realPEParams
          let Tkr := kemFailCoreTracker
            (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
            (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
            realPEParams.C.F realPEParams.Q.K
          let bK := keyIndReductionBudget S qStart b
          let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
          let advK : SignalPqxdh.KeyIndAdversary S :=
            ⟨(bhHndlKindRedWithSessionTracked Tkr P realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
          KemIndCcaNativeRAMWithin w T D hndlCtCollSpecAdv ∧
          KemIndCcaNativeRAMWithin w T D (hndlKemCcaPrimRoSpecAdv S bK advK) ∧
          HkdfPrfNativeRAMWithin w T D (hndlHkdfPrfPrimRoSpecAdv S bK advK))
        (_hClsS : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
          S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
          b qStart qs
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
          clsS),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlPqxdhAdvantageBound S (ε + 1 / 2 ^ 112)
                (InSecKemIndCca P w T D q_dec q_prim)
                (InSecKemIndCca P w T D q_dec q_prim)
                (InSecHkdfPrf P w T D q_prf q_prim) +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta E) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  obtain ⟨elf, hParse, hElf, hSec⟩ := cliPqxdhHndlSecure_scalar_of_binaryCorrect bytes hL4
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  refine ⟨elf, hParse, hElf, ?_⟩
  intro S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 w T D q_dec q_prf q_prim
    hq_dec hq_prf hq_prim1 hq_prim clsS E hE A hA hRam hClsS
  classical
  let X := realUnreachedPrims kyber1024KemKeyGen
  let P := modelPrims X realPEParams
  let bK := keyIndReductionBudget S qStart b
  have hWf := cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen hKemValid hKemColl
  let ε_inSec : SignalPqxdh.KeyIndAdversary S → ℝ≥0∞ := fun advK =>
    if
        KemIndCcaNativeRAMWithin w T D hndlCtCollSpecAdv ∧
        KemIndCcaNativeRAMWithin w T D (hndlKemCcaPrimRoSpecAdv S bK advK) ∧
        HkdfPrfNativeRAMWithin w T D (hndlHkdfPrfPrimRoSpecAdv S bK advK) then
      hndlPqxdhAdvantageBound S (ε + 1 / 2 ^ 112)
        (InSecKemIndCca P w T D q_dec q_prim)
        (InSecKemIndCca P w T D q_dec q_prim)
        (InSecHkdfPrf P w T D q_prf q_prim)
    else
      hndlHandshakeBoundForCompCli S P (ε + 1 / 2 ^ 112) bK advK
  have hKi : Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlBoundAt S P bK ε_inSec := by
    intro advK hQ
    dsimp only [ε_inSec]
    split_ifs with hR
    · exact compCli_hndl_key_ind_inSec_of_ramLifting S P hWf (ε + 1 / 2 ^ 112) (hKemDelta ε hGap)
        bK ⟨advK, hQ⟩ w T D q_dec q_prf q_prim hq_dec hq_prf hq_prim1 hq_prim hR.1 hR.2.1 hR.2.2
    · exact compCli_keyInd1KeyHndlBoundAt_of_pqxdh S P hWf (ε + 1 / 2 ^ 112) (hKemDelta ε hGap)
        bK advK hQ
  have hBase := hSec S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 ε_inSec hKi clsS E hE A hA hClsS
  dsimp only [ε_inSec, X, P, bK] at hBase ⊢
  dsimp only at hRam
  simp only [hRam] at hBase
  exact hBase

end Computational.Proofs.Hndl.Glue.Headline
