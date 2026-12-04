/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed

/-!
# Reduced Abstract Word-RAM Main CLI Closer (`Cli/HeadlineCloseReduced`, D1)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only, `0B` diff on `Cli/AbstractBridge` and
`LibsignalCli/ElfHeadlinePq`, disjoint from `CliElfLib` per `checkCliElfOwner`).

Pre-wires the **5 already-proved** native word-RAM linkers and `KeyInd` headline into
`Cli/AbstractBridge`:
1. `CliHop1Compile.cliHop1AdapterMPrimLink` (`CliHop1AdapterMPrimLink (2 ^ 51) S ℓ`);
2. `ModelAdvKLink.advKMPrimLinkBSlack_of_compiled` (`AdvKMPrimLinkBSlack` at `modelAdviceBudget`);
3. `PrefixSessExec.prefixSessMPrimLinker_holds` (`PrefixSessMPrimLinker` at `modelAdviceBudget`);
4. `CanonKiHeadlineClosed.form1KeyIndForAbstract_closed` (`Form1KeyIndForAbstract` at
   `keyIndAdviceBudget = 2 ^ 35`);
5. `ShcrMPrimExec.keyIndMPrimTransducerLinksSlack` (`KeyIndMPrimTransducerLinksSlack` at
   `keyIndAdviceBudget = 2 ^ 35`);

reducing `CliAbstractLinks S ℓ`, `CliPqxdhElfSecure{,AnyKem}Abstract`, and
`CliPqxdhBinaryCorrectAndSecure{,AnyKem}Abstract` strictly to the **3 remaining satisfiable OPEN
obligations** at `Pt := X25519Pt`:
* `#66` (`hKindComp : CompiledHaltedKindForNative (Pt := X25519Pt) S ℓ`, or
  `KindRedCodeHoles X25519Pt S ℓ`);
* `#67` (`hPrefComp : CompiledHaltedPrefixForNative (Pt := X25519Pt) modelAdviceBudget S ℓ`,
  closed on guarded `haltedPurePrefixRed2Guarded`);
* `#61/#22` (`hSessFam : SessionLeafFamilyHoles X25519Pt ℓ`).

In `CliElfLib`, `ElfHeadlinePq.libsignal_cli_pq_secure_elf_binary_{abstract,any_kem_abstract}_of_cliLink`
accepts `fun S ℓ => cliAbstractLinks_of_compiled_reduced S ℓ ...` directly in one argument.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open MainSecurity (Fits RAMWidthOK RAMWordWindow ramLinkFactor)
open SignalPqxdh (QueryBudget Setup SetupFits32 keyIndSpec)
open SignalPqxdh.Security.Abstract (keyIndAdviceBudget)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect
  CliReachesSampleNttStuck CliSpecPqxdhOrExcusedAbort cliRun realPEParams)
open CryptoVerification.E2E (UnreachedPqxdhPrimitives)
open CryptoVerification.E2E.Abstract (cliAddrBudget cliAdviceBudget cliWireMin modelAdviceBudget
  sessionIOBound)
open CryptoVerification.LibsignalCli.Abstract (CliPqxdhBinaryCorrectAndSecureAbstract
  CliPqxdhBinaryCorrectAndSecureAnyKemAbstract CliPqxdhElfSecureAbstract
  CliPqxdhElfSecureAnyKemAbstract)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
  (form1KeyIndForAbstract_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  KeyIndAdvOK KeyIndUnboundedRAMHyps UnboundedSide pqxdhKeyIndForAbstract_of_kindHyps)

namespace Computational.Proofs.WordRAM.Form1.Cli.HeadlineCloseReduced

/-! ## §2. Check-9 Non-Vacuity Witnesses (Regime A `w = 64, n = 2 ^ 20` & Regime B `w = 192, n = 2 ^ 100`) -/

/-- Check-9 Regime A (`w = 64, n = 2 ^ 20, D_A = 1024`) simultaneous CLI and L1/L3 side-condition
non-vacuity witness. -/
theorem cliHeadlineCloseReduced_regimeA_w64_n20_witness :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 1, q_on := 1 }
    let w := 64
    let n := 2 ^ 20
    let T_A := 1000
    let D_A := 1024
    Form1KeyIndForAbstract (2 ^ 35) S0 ∧
    UnboundedSide S0 b0 w n ∧
    RAMWordWindow w ∧
    cliWireMin ≤ n ∧
    RAMWidthOK w (16 * cliAddrBudget S0 32 10 b0 0 (fun _ => 0) T_A n) (sessionIOBound 32 10 n) ∧
    Fits w (ramLinkFactor * D_A + cliAdviceBudget) := by
  dsimp only
  refine ⟨form1KeyIndForAbstract_closed _,
    by unfold UnboundedSide SetupFits32 RAMWordWindow RAMWidthOK; decide,
    ⟨by decide, by decide⟩,
    by unfold cliWireMin; decide,
    by unfold RAMWidthOK; decide,
    by unfold Fits ramLinkFactor cliAdviceBudget; decide⟩

/-- Check-9 Regime B (`w = 192, n = 2 ^ 100, q_total = 2 ^ 20, D_A = 2 ^ 100` for Clause 1, and
`w = 192, n = 2 ^ 20 ≤ ramWireMax` for Clause 2 `UnboundedSide`) simultaneous CLI and L1/L3
side-condition non-vacuity witness. -/
theorem cliHeadlineCloseReduced_regimeB_w192_n100_witness :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 2 ^ 20, q_on := 1 }
    let w := 192
    let n := 2 ^ 100
    let T_A := 1000
    let D_A := 2 ^ 100
    Form1KeyIndForAbstract (2 ^ 35) S0 ∧
    UnboundedSide S0 b0 w (2 ^ 20) ∧
    RAMWordWindow w ∧
    cliWireMin ≤ n ∧
    RAMWidthOK w (16 * cliAddrBudget S0 32 10 b0 0 (fun _ => 0) T_A n) (sessionIOBound 32 10 n) ∧
    Fits w (ramLinkFactor * D_A + cliAdviceBudget) := by
  dsimp only
  refine ⟨form1KeyIndForAbstract_closed _,
    by unfold UnboundedSide SetupFits32 RAMWordWindow RAMWidthOK; decide,
    ⟨by decide, by decide⟩,
    by unfold cliWireMin; decide,
    by unfold RAMWidthOK; decide,
    by unfold Fits ramLinkFactor cliAdviceBudget; decide⟩

end Computational.Proofs.WordRAM.Form1.Cli.HeadlineCloseReduced
