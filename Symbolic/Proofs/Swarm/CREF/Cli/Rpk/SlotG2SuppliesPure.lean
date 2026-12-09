/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.PkDispatchAtPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SlotsZ6Pure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSendBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2HelpersPure -- proof-setup: allow-public-import

public section

cref_hide_foreign_instances
set_option autoImplicit false

/-!
# Pointwise `CleanBy` Supplies for Ratchet-Key Dispatch

Supplies byte-chain reselection (`RcvByteChainReselectAt`), non-junk skipped-key
provenance (`RcvSkippedNotJunkSeedProvAt`), and existing-chain ratchet-key
dispatch (`NoRatchetPkDispatchAtSt`) from `CleanBy`.
-/

namespace Symbolic.Swarm.CREF.CliPure

cref_open

open DY.Libsignal.TripleRatchet (RecvChain recvChainFor consumeMessageKey computeMac
  messageVersion TRState TRSignalMsg parseTrSignalMsg trMsgKeys TREvent)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarKnownCk (SkippedVarConcl)

/-- Byte-chain reselection statement at `(r₀, S, g, ms₁, τ₁)`. -/
abbrev RcvByteChainReselectAt := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.RcvByteChainReselectAt

abbrev rcv_byteChainReselectAt_of_c16 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_byteChainReselectAt_of_c16

/-- Non-junk `SkippedKeyStored` provenance and non-low-order ratchet-key supply. -/
abbrev RcvSkippedNotJunkSeedProvAt := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.RcvSkippedNotJunkSeedProvAt

abbrev rcv_skippedNotJunkSeedProvAt_of_notLowAll := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_skippedNotJunkSeedProvAt_of_notLowAll

/-- Combines MAC case analysis, honest-send skeleton uniqueness, and own-key seed
exclusion into `mkSeed.AttackerKnows ∨ AuthenticDecryptRepB3_g1`. -/
abbrev rcv_g1_authentic_or_seed_known := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_g1_authentic_or_seed_known

/-- Packages `rcv_g1_authentic_or_seed_known` into `SkippedVarConcl` when `msg₀.ratchetKey = pk`. -/
abbrev rcv_skippedVar_of_rk_eq := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_skippedVar_of_rk_eq

theorem rcv_hPkDNR_of_reselect
    {interpretation : ExternInterpretation} (hext : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interpretation)
    {r₀ : ProtocolSetup} (hwf : ProtocolSetupWF r₀) {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {g' : Ghost} {ms₁ : List Move} {τ₁ : List MachineEvent} (hc : CleanBy interpretation r₀ S who ok g' ms₁ τ₁)
    (hSkel : TR.G1.HonestSkelUniq interpretation r₀ S g' ms₁)
    (hABS' : TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g' ms₁)
    (hRes : RcvByteChainReselectAt interpretation r₀ S g' ms₁ τ₁) :
    TR.RecvDecStepAt.NoRatchetPkDispatchAtSt interpretation r₀ S g' ms₁ τ₁ :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_hPkDNR_of_reselect hext.1 hwf hc hSkel hABS' hRes

theorem rcv_hPkDNR_of_cleanBy
    {interpretation : ExternInterpretation} (hext : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interpretation)
    {r₀ : ProtocolSetup} (hwf : ProtocolSetupWF r₀) {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {g' : Ghost} {ms₁ : List Move} {τ₁ : List MachineEvent} (hc : CleanBy interpretation r₀ S who ok g' ms₁ τ₁)
    (hSkel : TR.G1.HonestSkelUniq interpretation r₀ S g' ms₁)
    (hABS' : TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g' ms₁) :
    TR.RecvDecStepAt.NoRatchetPkDispatchAtSt interpretation r₀ S g' ms₁ τ₁ :=
  rcv_hPkDNR_of_reselect hext hwf hc hSkel hABS' (rcv_byteChainReselectAt_of_c16 interpretation r₀ S g' ms₁ τ₁)

end Symbolic.Swarm.CREF.CliPure
