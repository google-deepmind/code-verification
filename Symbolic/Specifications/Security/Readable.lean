/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Specifications.Security.Binary

/-!
# Symbolic Binary Security and Trace Refinement Statements

**Trusted: the statement.**

Top-level directory-opaque statements for binary trace refinement (`CompRefinesCliBinaryReadable`,
proved in `Symbolic/Theorems/Refinement.lean`) and end-to-end binary security
(`SignalSessionSecureReadable`, proved in `Symbolic/Theorems/Security.lean`).

Separates:
1. **Boot and extern wiring (`TwoPartyKeygenContext`):** two distinct parties bootstrapped from
   empty directories via `keygen` (`0 ≤ nA, nB ≤ 100`) with out-of-band identity pinning and
   `realOpaqueSem`.
2. **Trace admissibility premises** kept explicit outside the record: `ValidGuardedTrace`,
   `InvertsGuarded`, and (for security only, not refinement) `CoinsFresh`.
3. **All ten symbolic security properties** (`Cheval.FSQuery`, `Cheval.PCSQuery`, and the eight
   `PQXDH.*` handshake properties) listed directly in the conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Security.Readable

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement (Ghost Step VisEntry)
open DY.Libsignal.Composed.Refinement.Cli (CliElfProgress elfRel)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliEventKg CliTracesKeygen CliTurnKg CoinsFreshKeygen ExplainsKeygen ExternContractsHoldKeygen
  HwAttackerKnowsKeygen InvertsGuardedKeygen KeygenBoot KeygenSetup KeygenSetupWF
  NextEventCollidesKeygen RealPrimsMatchKg realOpaqueSem runTraceN
)
open DY.Libsignal.TripleRatchet

/-- Two-party (`alice ≠ bob`) execution context bootstrapped from empty directories via `keygen`
(`0 ≤ nA, nB ≤ 100`) with out-of-band identity pinning and a symbolic extern interpretation
obeying the cryptographic laws and matching the binary's primitives. Trace-level premises
(`ValidGuardedTrace`, `InvertsGuarded`, `CoinsFresh`) stay explicit on the top-level statements. -/
structure TwoPartyKeygenContext (R : Inputs → Option Outcome → Prop) where
  /-- Extern interpretation of X25519, AES-256-CBC, SHA-256, and Kyber-1024. -/
  interp : ExternInterpretation
  /-- Algebraic X25519 (including canonical keys & 8-torsion rejection), AES-CBC, and HMAC laws. -/
  hContracts : ExternContractsHoldKeygen interp
  /-- `interp` agrees with the closed primitives (`realCliHooksKg`) executed by the linked ELF. -/
  hRealPrims : RealPrimsMatchKg interp
  /-- Two distinct parties (`alice ≠ bob`), valid ACI addresses, `0 ≤ nA, nB ≤ 100`, coin tapes. -/
  ks : KeygenSetup
  /-- `alice ≠ bob`, distinct valid ACI addresses, `nA, nB ≤ 100`, exact `452 + 352 * n` B tapes. -/
  hSetupWF : KeygenSetupWF ks
  /-- Both parties ran `keygen` from `emptyDir` (exit `0`, empty `stdout`) and pinned peer IKs OOB. -/
  kb : KeygenBoot R ks

namespace TwoPartyKeygenContext

variable {R : Inputs → Option Outcome → Prop} (ctx : TwoPartyKeygenContext R)

/-- Guarded post-boot CLI trace enforcing fixed roles (Alice `init`, Bob pre-key `recv`), verbatim
public bundle transfer, honest SPQR headers, Bob single-session lockout, current-directory-only
leaks, no corrupt identity registration, and immediate trace stop on `SIGABRT`. -/
abbrev ValidGuardedTrace (evs : List CliEventKg) : Prop :=
  CliTracesKeygen R CryptoGames.MLKEM.kyber1024KeyPair ctx.ks ctx.kb.rawDirB
    (CliTurnKg.init ctx.kb.initDirs) evs

/-- `invertDH` occurs only after `breakDH` on an honest DH secret; `invertKEM` only after
`breakKEM` on one of the `2 + nA + nB` keygen Kyber-1024 seeds. -/
abbrev InvertsGuarded (evs : List CliEventKg) : Prop :=
  InvertsGuardedKeygen ctx.interp CryptoGames.MLKEM.kyber1024KeyPair ctx.ks evs

/-- Dual-list CSPRNG freshness: pairwise distinct (`Nodup`) clamped 32-byte X25519 keys (across
`keygen` and post-boot exit-0 `init`/`recv`, plus clamped Kyber encap entropy) and pairwise
distinct (`Nodup`) 64-byte `keygen` XEdDSA nonces and Kyber-1024 seeds. -/
abbrev CoinsFresh (evs : List CliEventKg) : Prop :=
  CoinsFreshKeygen ctx.ks evs

/-- Trace `evs` is faithfully explained by composed symbolic model run `(g, ss, vis)` under
closed `realOpaqueSem ctx.interp` (with `KeygenPublicMatches` on `keygen` `public/*` outputs). -/
abbrev Explains (g : Ghost) (ss : List Step) (vis : List VisEntry)
    (evs : List CliEventKg) : Prop :=
  ExplainsKeygen ctx.interp CryptoGames.MLKEM.kyber1024KeyPair ctx.ks ctx.kb
    (realOpaqueSem ctx.interp) g ss vis evs

/-- Next CLI event `ev` after explained prefix `evs₁` triggers a concrete byte-level collision or
mismatch (term/memo collision, 8-byte MAC forgery or cross-seed collision, Kyber-1024 decapsulation
mismatch, or ratchet-key byte reselection collision). -/
abbrev NextEventCollides (g : Ghost) (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEventKg) (ev : RunEvent) : Prop :=
  NextEventCollidesKeygen ctx.interp CryptoGames.MLKEM.kyber1024KeyPair ctx.ks ctx.kb
    (realOpaqueSem ctx.interp) g ss vis evs₁ ev

end TwoPartyKeygenContext

/-- Directory-opaque binary trace refinement and progress (`Proven.Refinement.comp_refines_cli`).
Unlike `SignalSessionSecureReadable`, trace refinement does not require `CoinsFresh`. -/
def CompRefinesCliBinaryReadable (bytes : List (BitVec 8)) : Prop :=
  -- [0. Real ELF primitives satisfy symbolic laws & ELF image parses]
  (∃ interp : ExternInterpretation,
    ExternContractsHoldKeygen interp ∧ RealPrimsMatchKg interp) ∧
  ∃ elf : ElfImage,
    ElfImage.parse bytes = .ok elf ∧
    -- [1. Binary progress (keygen exits 0 with empty stdout; post-boot halts, up to SampleNTT)]
    CliElfProgress elf ∧
    -- [2. Two-party keygen context (emptyDirs → keygen → OOB pinning)]
    ∀ (ctx : TwoPartyKeygenContext (elfRel elf))
      -- [3. Trace admissibility premises (CoinsFresh not required for refinement)]
      (evs : List CliEventKg),
      ctx.ValidGuardedTrace evs →
      ctx.InvertsGuarded evs →
      -- [4. Full trace explained, or explained prefix up to first concrete collision]
      (∃ g ss vis, ctx.Explains g ss vis evs) ∨
      (∃ (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg),
        evs = evs₁ ++ .run ev :: evs₂ ∧
        ∃ g ss vis,
          ctx.Explains g ss vis evs₁ ∧
          ctx.NextEventCollides g ss vis evs₁ ev)

/-- End-to-end binary symbolic security and progress (`Proven.Security.signal_session_secure`):
adds `CoinsFresh` and asserts all ten symbolic security properties (classical ratchet FS/PCS and
eight PQXDH handshake properties) up to the first concrete collision. -/
def SignalSessionSecureReadable (bytes : List (BitVec 8)) : Prop :=
  -- [0. Real ELF primitives satisfy symbolic laws & ELF image parses]
  (∃ interp : ExternInterpretation,
    ExternContractsHoldKeygen interp ∧ RealPrimsMatchKg interp) ∧
  ∃ elf : ElfImage,
    ElfImage.parse bytes = .ok elf ∧
    -- [1. Binary progress (keygen exits 0 with empty stdout; post-boot halts, up to SampleNTT)]
    CliElfProgress elf ∧
    -- [2. Two-party keygen context (emptyDirs → keygen → OOB pinning)]
    ∀ (ctx : TwoPartyKeygenContext (elfRel elf))
      -- [3. Trace admissibility and freshness premises]
      (evs : List CliEventKg),
      ctx.ValidGuardedTrace evs →
      ctx.InvertsGuarded evs →
      ctx.CoinsFresh evs →
      -- [4. All ten symbolic security properties]
      let AllTenSecurityQueries (prefixEvs : List CliEventKg) : Prop :=
        ∀ g ss vis, ctx.Explains g ss vis prefixEvs →
          let tr    := runTraceN ctx.ks ss
          let Knows := HwAttackerKnowsKeygen ctx.ks vis
          -- Ratchet security (Cheval et al., 2026; SPQR is opaque and `ExposedSpqr` excuses nothing)
          Cheval.FSQuery tr Knows ∧
          Cheval.PCSQuery tr Knows ∧
          -- Handshake security (Bhargavan et al., 2024, Theorems 1 and 7–9)
          PQXDH.AliceInitiatorSecrecyQuery tr Knows ∧
          PQXDH.BobResponderSecrecyQuery tr Knows ∧
          PQXDH.AuthenticationQuery tr ∧
          PQXDH.PeerAuthenticationQuery tr ∧
          PQXDH.ForwardSecrecyQuery tr Knows ∧
          PQXDH.KCIQuery tr ∧
          PQXDH.SessionIndependenceQuery tr Knows ∧
          PQXDH.HNDLQuery tr Knows
      -- [5. Full trace explained and secure, or secure up to first concrete collision]
      ((∃ g ss vis, ctx.Explains g ss vis evs) ∧ AllTenSecurityQueries evs) ∨
      (∃ (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg),
        evs = evs₁ ++ .run ev :: evs₂ ∧
        (∃ g ss vis,
          ctx.Explains g ss vis evs₁ ∧
          ctx.NextEventCollides g ss vis evs₁ ev) ∧
        AllTenSecurityQueries evs₁)

end DY.Libsignal.Composed.Security.Readable
