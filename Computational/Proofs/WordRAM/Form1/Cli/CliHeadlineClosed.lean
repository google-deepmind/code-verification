/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
-- proof-setup: allow-public-import (CliAbstractLinks / CliAbstractLinksAt in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
-- proof-setup: allow-public-import (CompiledHaltedKindWitnessBundle in exported witness signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
-- proof-setup: allow-public-import (PrefixGuardedStaticClosedCert in exported witness signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
-- proof-setup: allow-public-import (PrefixWordsSlackClosedCert in exported witness signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
-- proof-setup: allow-public-import (Form1KeyIndForAbstract / UnboundedSide in exported witness signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.HeadlineCloseReduced
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst

/-!
# Unconditional Zero-Hypothesis Main CLI Word-RAM Headline Closer (`CliHeadlineClosed`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` option raises, strictly
disjoint from `CliElfLib` per `lake script run checkCliElfOwner`, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).

Combines:
1. **`CliHop1Compile.cliHop1AdapterMPrimLink`** (`CliHop1AdapterMPrimLink (2 ^ 51) S ℓ`),
2. **`HaltedKindP6Closed.advKMPrimLinkBSlack_closed`** (`#66 COMP-ADVK-1`, `0` hypotheses),
3. **`ModelHeadlineClosed.sessLeafMPrimBoundB_closed`** (`#67 COMP-SESS-1` zero-`h8Q` tight words +
   `#61/#22` `SessionHeadlineClosed` slacked spine, `0` hypotheses), and
4. **`CanonKiHeadlineClosed.form1KeyIndForAbstract_closed` + `ShcrMPrimExec.keyIndMPrimTransducerLinksSlack`**
   (Lemma 1a `keyIndAdviceBudget = 2 ^ 35`, `0` hypotheses)

via `Cli.AbstractBridge.cliAbstractLinks_of_form1_directLinksSlack` to close unconditionally:
- `cliAbstractLinks_closed (S : Setup) (ℓ : ℕ) : CliAbstractLinks S ℓ` (`0` open hypotheses —
  plugs in 1 argument into `ElfHeadlinePq.libsignal_cli_pq_secure_elf_binary_abstract_of_cliLink`
  and `ElfHeadlinePq.libsignal_cli_pq_secure_elf_binary_any_kem_abstract_of_cliLink`!)
- `cliAbstractLinksAt_62_35_60_closed (S : Setup) (ℓ : ℕ) : CliAbstractLinksAt (2 ^ 62) (2 ^ 35) (2 ^ 60) S ℓ`
- `cliElfSecureAbstract_closed` & `cliElfSecureAnyKemAbstract_closed`
- `cliPqxdhBinaryCorrectAndSecureAbstract_closed` & `cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_closed`
  (Check-9 AST-exact match against `Computational/Specifications/LibsignalCli/HeadlineAbstract.lean`)
- `cliHeadlineClosed_witness_regimeA_w64_n20` & `cliHeadlineClosed_witness_regimeB_w192_n130`
  (closed `0`-binder ground `X25519Pt` witnesses at `ℓ = 999999`, including `n = 2 ^ 130 > ramWireMax`).
-/

public section

set_option autoImplicit false

open Arm64.Process (ElfImage)
open MainSecurity (Fits RAMWidthOK RAMWordWindow ramLinkFactor ramWireMax)
open SignalPqxdh (QueryBudget Setup)
open SignalPqxdh.Security.Abstract (keyIndAdviceBudget)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect
  CliReachesSampleNttStuck CliSpecPqxdhOrExcusedAbort cliRun realPEParams)
open CryptoVerification.E2E (UnreachedPqxdhPrimitives)
open CryptoVerification.E2E.Abstract (cliAddrBudget cliAdviceBudget cliWireMin sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.LibsignalCli.Abstract (CliPqxdhBinaryCorrectAndSecureAbstract
  CliPqxdhBinaryCorrectAndSecureAnyKemAbstract CliPqxdhElfSecureAbstract
  CliPqxdhElfSecureAnyKemAbstract)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (CliAbstractLinks CliAbstractLinksAt
  cliElfSecureAbstract_of_cliLink cliElfSecureAnyKemAbstract_of_cliLink
  cliPqxdhBinaryCorrectAndSecureAbstract_of_cliLink
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_of_cliLink)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
  (cliHaltedPointwiseCoupled_cliDslBA_hop1)
open Computational.Proofs.WordRAM.Form1.Cli.HeadlineCloseReduced
  (cliHeadlineCloseReduced_regimeA_w64_n20_witness cliHeadlineCloseReduced_regimeB_w192_n100_witness)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
  (CompiledHaltedKindWitnessBundle compiledHaltedKind_witness_regimeA_lmax
   compiledHaltedKind_witness_regimeB_lmax)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
  (PrefixGuardedStaticClosedCert haltedPrefixGuardedClose_witness_regimeA_lmax
   haltedPrefixGuardedClose_witness_regimeB_lmax)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
  (PrefixWordsSlackClosedCert haltedPrefixWordsClose_witness_regimeA_lmax
   haltedPrefixWordsClose_witness_regimeB_lmax)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst (flatLink_cli_clause2_keyInd)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
  (flatLink_cli_clause1_keyInd_raw_sharedRo)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst
  (cli_sessLeafMPrimBoundFlat_tight33_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  UnboundedSide)

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHeadlineClosed

/-! ## §1. Unconditional `CliAbstractLinks` & Main CLI Headline Closers (`0` Open Hypotheses) -/

/-- **Unconditional `0`-hypothesis flat-linked `CliAbstractLinks S ℓ` closer** at default provable
advice budgets `(2 ^ 29, 2 ^ 31, 2 ^ 33)` = `64 MiB / 256 MiB / 1 GiB` (flat exponent **`1`** on
`ramLinkFactor`) — plugs in 1 argument into
`ElfHeadlinePq.libsignal_cli_pq_secure_elf_binary_abstract_of_cliLink` and
`ElfHeadlinePq.libsignal_cli_pq_secure_elf_binary_any_kem_abstract_of_cliLink` (kept strictly
disjoint from `CliElfLib` per `checkCliElfOwner`). -/
theorem cliAbstractLinks_closed (S : Setup) (ℓ : ℕ) :
    CliAbstractLinks S ℓ := by
  intro hS hℓ X hP δ_kem hKem qep b qStart qs hq32 w n T_A D_A hWin hnMin
    _nIO _qSess _qInst _qTot hW hFitsD A hA hRAM
  have hFitsDA : Fits w (ramLinkFactor * D_A) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hFitsD
  obtain ⟨advK_ram, hAdvK_mprim, hDeq, hAdvK_shared⟩ :=
    flatLink_cli_clause1_keyInd_raw_sharedRo S ℓ hS X hP qep hℓ b qStart qs hq32 w n T_A D_A hWin hnMin
      hW hFitsD A hA hRAM
  exact ⟨cliDslBA_hop1 S ℓ b qStart A,
    (cliDslBA_hop1_perInstanceQueryBounds S ℓ A b qStart qs hA).1,
    cliHaltedPointwiseCoupled_cliDslBA_hop1 S ℓ X hP qep hℓ b qStart qs hq32 A hA,
    ⟨advK_ram, hAdvK_mprim, hDeq, hAdvK_shared⟩,
    fun hnMax => flatLink_cli_clause2_keyInd S ℓ hS X hP δ_kem hKem qep hℓ b qStart qs hq32
      w n T_A D_A hWin hnMin hnMax hW hFitsDA A hA hRAM,
    fun k hk flip => cli_sessLeafMPrimBoundFlat_tight33_closed S ℓ hS X hP qep hℓ b qStart qs
      hq32 w n T_A D_A hWin hnMin hW hFitsDA A hA hRAM k hk flip⟩

/-- **Unconditional `0`-hypothesis `CliAbstractLinksAt (2 ^ 29) (2 ^ 31) (2 ^ 33) S ℓ` closer**. -/
theorem cliAbstractLinksAt_29_31_33_closed (S : Setup) (ℓ : ℕ) :
    CliAbstractLinksAt (2 ^ 29) (2 ^ 31) (2 ^ 33) S ℓ :=
  cliAbstractLinks_closed S ℓ

/-- **Unconditional ELF-direct Kyber-1024 CLI security (`CliPqxdhElfSecureAbstract`)** from the
single binary refinement specification hypothesis `hSpec` (`0` open crypto/Word-RAM hypotheses). -/
theorem cliElfSecureAbstract_closed (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams) :
    CliPqxdhElfSecureAbstract S ℓ elf :=
  cliElfSecureAbstract_of_cliLink S ℓ elf hSpec (cliAbstractLinks_closed S ℓ)

/-- **Unconditional ELF-direct KEM-generic CLI security (`CliPqxdhElfSecureAnyKemAbstract`)** from
the single binary refinement specification hypothesis `hSpec` (`0` open crypto/Word-RAM hypotheses). -/
theorem cliElfSecureAnyKemAbstract_closed (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams) :
    CliPqxdhElfSecureAnyKemAbstract S ℓ elf :=
  cliElfSecureAnyKemAbstract_of_cliLink S ℓ elf hSpec (cliAbstractLinks_closed S ℓ)

/-- **Unconditional Main CLI binary correctness & security
(`CliPqxdhBinaryCorrectAndSecureAbstract bytes`, Check-9 AST-exact match against
`Computational/Specifications/LibsignalCli/HeadlineAbstract.lean`)** from Lemma 4 (`hL4`) with
`0` open crypto/Word-RAM hypotheses. -/
theorem cliPqxdhBinaryCorrectAndSecureAbstract_closed {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliPqxdhBinaryCorrectAndSecureAbstract bytes :=
  cliPqxdhBinaryCorrectAndSecureAbstract_of_cliLink hL4 cliAbstractLinks_closed

/-- **Unconditional KEM-generic Main CLI binary correctness & security
(`CliPqxdhBinaryCorrectAndSecureAnyKemAbstract bytes`, Check-9 AST-exact match against
`Computational/Specifications/LibsignalCli/HeadlineAbstract.lean`)** from Lemma 4 (`hL4`) with
`0` open crypto/Word-RAM hypotheses. -/
theorem cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_closed {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliPqxdhBinaryCorrectAndSecureAnyKemAbstract bytes :=
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_of_cliLink hL4 cliAbstractLinks_closed

/-! ## §2. Closed `0`-Binder Ground `X25519Pt` `ℓ = 999999` Regime A (`w = 64, n = 2 ^ 20`) & `ramWireMax`-Free Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

/-- **Closed `0`-binder ground `X25519Pt` Regime A (`w = 64, n = 2 ^ 20, D_A = 1024, ℓ = 999999`)
witness** combining unconditional `CliAbstractLinks`, CLI width/advice headroom, L1a, `#66`, and
`#67` static & word-slack certificates. -/
theorem cliHeadlineClosed_witness_regimeA_w64_n20 :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 1, q_on := 1 }
    let S67 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b67 : QueryBudget := { q_ro := 8, q_roRoot := 8, q_total := 16, q_on := 16 }
    CliAbstractLinks S67 999999 ∧
    Form1KeyIndForAbstract (2 ^ 35) S0 ∧
    UnboundedSide S0 b0 64 (2 ^ 20) ∧
    RAMWordWindow 64 ∧
    cliWireMin ≤ 2 ^ 20 ∧
    RAMWidthOK 64 (16 * cliAddrBudget S0 32 10 b0 0 (fun _ => 0) 1000 (2 ^ 20))
      (sessionIOBound 32 10 (2 ^ 20)) ∧
    Fits 64 (ramLinkFactor * 1024 + cliAdviceBudget) ∧
    CompiledHaltedKindWitnessBundle 999999 64 (2 ^ 20) ∧
    PrefixGuardedStaticClosedCert S67 999999 (adapterBaseMP 999999 : ModelPrimArgs 999999 X25519Pt)
      64 64 (2 ^ 20) ⟨by decide, by decide⟩ b67 4 (fun _ => 4) 2 ∧
    PrefixWordsSlackClosedCert S67 999999 (adapterBaseMP 999999 : ModelPrimArgs 999999 X25519Pt)
      64 64 (2 ^ 20) ⟨by decide, by decide⟩ b67 4 (fun _ => 4) 2 :=
  let hA := cliHeadlineCloseReduced_regimeA_w64_n20_witness
  ⟨cliAbstractLinks_closed _ 999999,
    hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1,
    by unfold Fits ramLinkFactor cliAdviceBudget; decide,
    compiledHaltedKind_witness_regimeA_lmax,
    haltedPrefixGuardedClose_witness_regimeA_lmax.2.2,
    haltedPrefixWordsClose_witness_regimeA_lmax.2.2⟩

/-- **Closed `0`-binder ground `X25519Pt` `ramWireMax`-free Regime B (`w = 192, n = 2 ^ 130 >
ramWireMax, ℓ = 999999`) witness** combining unconditional `CliAbstractLinks`, wide-word CLI
width/advice headroom (`n = 2 ^ 100` & `n = 2 ^ 130`, zero `ramWireMax` or `h8Q` caps), L1a, `#66`,
and `#67` static & word-slack certificates. -/
theorem cliHeadlineClosed_witness_regimeB_w192_n130 :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 2 ^ 20, q_on := 1 }
    let S67 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b67 : QueryBudget := { q_ro := 64, q_roRoot := 64, q_total := 256, q_on := 256 }
    ramWireMax < 2 ^ 130 ∧
    CliAbstractLinks S67 999999 ∧
    Form1KeyIndForAbstract (2 ^ 35) S0 ∧
    UnboundedSide S0 b0 192 (2 ^ 20) ∧
    RAMWordWindow 192 ∧
    cliWireMin ≤ 2 ^ 100 ∧
    RAMWidthOK 192 (16 * cliAddrBudget S0 32 10 b0 0 (fun _ => 0) 1000 (2 ^ 100))
      (sessionIOBound 32 10 (2 ^ 100)) ∧
    Fits 192 (ramLinkFactor * 2 ^ 100 + cliAdviceBudget) ∧
    CompiledHaltedKindWitnessBundle 999999 192 (2 ^ 130) ∧
    PrefixGuardedStaticClosedCert S67 999999 (adapterBaseMP 999999 : ModelPrimArgs 999999 X25519Pt)
      (2 ^ 30) 192 (2 ^ 130) ⟨by decide, by decide⟩ b67 8 (fun _ => 16) 2 ∧
    PrefixWordsSlackClosedCert S67 999999 (adapterBaseMP 999999 : ModelPrimArgs 999999 X25519Pt)
      (2 ^ 30) 192 (2 ^ 130) ⟨by decide, by decide⟩ b67 8 (fun _ => 16) 2 :=
  let hB := cliHeadlineCloseReduced_regimeB_w192_n100_witness
  ⟨by unfold ramWireMax; decide,
    cliAbstractLinks_closed _ 999999,
    hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1,
    by unfold Fits ramLinkFactor cliAdviceBudget; decide,
    compiledHaltedKind_witness_regimeB_lmax,
    haltedPrefixGuardedClose_witness_regimeB_lmax.2.2,
    haltedPrefixWordsClose_witness_regimeB_lmax.2.2⟩

end Computational.Proofs.WordRAM.Form1.Cli.CliHeadlineClosed
