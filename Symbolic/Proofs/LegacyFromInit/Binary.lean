/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.LegacyFromInit.AsmSecure

/-!
# Binary Security Statement for `libsignal-cli`

**Checked by Lean.** Legacy `FromInit` specification moved out of `Symbolic/Specifications/` for internal proof reuse (`Symbolic/Proofs/Swarm/` and `BugInjection/Proofs/Spec/`).

Defines the binary security predicate `SignalSessionSecureLegacy bytes` for the ARM64 ELF binary
implementing PQXDH, SPQR, and the Triple Ratchet at the real primitives, via the run-parametric
predicate `SignalSessionSecureForLegacy R`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Security

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement
  (AllSecurityQueriesHoldOnHwTrace Explains
   ProtocolSetup ProtocolSetupWF)
open DY.Libsignal.Composed.Refinement.Cli
  (CliElfProgressLegacy CliTraces CliTurn CoinsFresh ExternContractsHoldCli
   InvertsGuarded NextEventCollides RealPrimsAdmissibleLegacy RealPrimsMatch
   SetupSymbolSemantics elfRel initDirs withRealSpqr)
open CryptoVerification.SignalSession (Inputs Outcome)

/-- Protocol security over run relation `R` from `initDirs` at the real primitives, with the seven
SPQR fields and `vk` of `S : OpaqueSymbolSemantics` fixed via `withRealSpqr interp T`. -/
@[expose] def SignalSessionSecureForLegacy
    (R : Inputs → Option Outcome → Prop) : Prop :=
  ∀ interp : ExternInterpretation, ExternContractsHoldCli interp → RealPrimsMatch interp →
  ∀ r : ProtocolSetup, ProtocolSetupWF r →
  ∃ T : SetupSymbolSemantics,
    let S := withRealSpqr interp T
    ∀ evs : List CliEvent,
      CliTraces R interp r (CliTurn.init (initDirs interp r)) evs →
      InvertsGuarded interp r evs →
      CoinsFresh r evs →
      (
        (∃ g ss vis, Explains interp r S g ss vis evs) ∧
        AllSecurityQueriesHoldOnHwTrace interp r S evs)
      ∨ (∃ (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent),
          evs = evs₁ ++ .run ev :: evs₂ ∧
          (∃ g ss vis,
            Explains interp r S g ss vis evs₁ ∧
            NextEventCollides interp r S g ss vis evs₁ ev) ∧
          AllSecurityQueriesHoldOnHwTrace interp r S evs₁)

/-- Whole-process symbolic security and no-fault progress of ELF image `bytes` at the real
primitives: the real primitives obey the symbolic laws (`RealPrimsAdmissibleLegacy`); `bytes` parses as
`elf` (with its 5 `SampleNTT` addresses resolved fail-closed from `.symtab` via `Obj.lookupUnique`);
progress holds (`CliElfProgressLegacy`); and `SignalSessionSecureForLegacy` holds on guarded, coin-fresh traces
(`CliTraces` with `ValidCall` / `InputsFor` / `LeaksFrom`, `InvertsGuarded`, and `CoinsFresh`) over
`elfRel elf` (no `RealHooksAgreeOnInput` filter) with real SPQR V1 semantics (`withRealSpqr`) for
every extern interpretation agreeing with `realCliHooks` (`RealPrimsMatch`). -/
@[expose] def SignalSessionSecureLegacy (bytes : List (BitVec 8)) : Prop :=
  RealPrimsAdmissibleLegacy ∧
  ∃ elf : ElfImage,
    ElfImage.parse bytes = .ok elf ∧
    CliElfProgressLegacy elf ∧
    SignalSessionSecureForLegacy (elfRel elf)

end DY.Libsignal.Composed.Security
