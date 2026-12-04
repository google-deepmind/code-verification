/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Specifications.Security.AsmSecure

/-!
# Directory-Opaque Binary Security Statement for `libsignal-cli`

**Trusted: the statement.**

Defines the directory-opaque symbolic security predicate `SignalSessionSecure bytes`
starting from `emptyDirs` through ARM64 ELF execution of `keygen` (`0 ≤ nA, nB ≤ 100`, arbitrary
valid `(aliceAddr, bobAddr)`), raw byte-copy out-of-band identity pinning (`pinPeerIdentity`),
raw `public/` bundle copy (`bundleFromPublic`), dual-list coin freshness (`CoinsFreshKeygen`),
and fully closed `realOpaqueSem` (zero `RecordCodecs/Proto.lean`, zero `PqDir.lean`, zero
`CliSetup.lean`, zero `CliElf.lean`, zero existential `SetupSymbolSemantics`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Security

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement.Cli (
  CliElfProgress RealPrimsAdmissible elfRel
)
open DY.Libsignal.Composed.Refinement.Keygen (
  AllSecurityQueriesHoldOnHwTraceKeygen CliEventKg CliTracesKeygen CliTurnKg
  CoinsFreshKeygen ExplainsKeygen ExternContractsHoldKeygen InvertsGuardedKeygen
  KeygenBoot KeygenSetup KeygenSetupWF NextEventCollidesKeygen
  RealPrimsMatchKg realOpaqueSem
)
open CryptoVerification.SignalSession (Inputs Outcome)

/-- Directory-opaque protocol security over run relation `R` starting from `emptyDirs` +
`KeygenBoot` + `pinPeerIdentity`, with all 11 fields of `OpaqueSymbolSemantics` fixed to
`realOpaqueSem interp` (zero existential `SetupSymbolSemantics`). -/
@[expose] def SignalSessionSecureFor (R : Inputs → Option Outcome → Prop) : Prop :=
  ∀ interp : ExternInterpretation, ExternContractsHoldKeygen interp → RealPrimsMatchKg interp →
  ∀ ks : KeygenSetup, KeygenSetupWF ks →
  ∀ kb : KeygenBoot R ks,
    let S := realOpaqueSem interp
    let kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair
    ∀ evs : List CliEventKg,
      CliTracesKeygen R kemKeyGen ks kb.rawDirB (CliTurnKg.init kb.initDirs) evs →
      InvertsGuardedKeygen interp kemKeyGen ks evs →
      CoinsFreshKeygen ks evs →
      ((∃ g ss vis, ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) ∧
        AllSecurityQueriesHoldOnHwTraceKeygen interp kemKeyGen ks kb S evs)
      ∨ (∃ (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg),
          evs = evs₁ ++ .run ev :: evs₂ ∧
          (∃ g ss vis,
            ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs₁ ∧
            NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev) ∧
          AllSecurityQueriesHoldOnHwTraceKeygen interp kemKeyGen ks kb S evs₁)

/-- Whole-process directory-opaque symbolic security and progress for ELF image `bytes` starting
from `emptyDirs` through `keygen` → `pinPeerIdentity` → `init` / `send` / `recv` with closed
`realOpaqueSem` (zero `RecordCodecs/Proto.lean`, zero `PqDir.lean`, zero `initDirs`, zero `∃ T`). -/
@[expose] def SignalSessionSecure (bytes : List (BitVec 8)) : Prop :=
  RealPrimsAdmissible ∧
  ∃ elf : ElfImage,
    ElfImage.parse bytes = .ok elf ∧
    CliElfProgress elf ∧
    SignalSessionSecureFor (elfRel elf)

end DY.Libsignal.Composed.Security
