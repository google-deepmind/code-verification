/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.EquationalTheory.DiffieHellman
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.X25519
public import Symbolic.Proofs.Swarm.CREF.TR.G1.CaseSplit -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSendBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SpinePeelPureA
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.ProvBAux
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SkippedProvBPureA
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepMacTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.NotOpaqueMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieAPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPureA -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import Symbolic.Proofs.Swarm.Leaves.IC14_Stage1Trials
import Symbolic.Proofs.Swarm.CREF.TR.RecvCol
public import LibsignalBinary.Proofs.TripleRatchetReprGhostDefs
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2ProvBPureA

/-!
# Skipped-Key MAC Authenticity and Variant Seed Exposure

Proves attacker-built seed exclusion, MAC case analysis over `whisperTrials`,
authentic decrypt representation or seed exposure, and variant-ratchet-key seed
exposure for logged `TREvent.SkippedKeyStored` seeds.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalSessionRepr
open CryptoVerification.LibsignalTripleRatchetRepr CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalProtoCodec
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (SessionInfo computeMac hmac messageVersion litByte)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg parseTrSignalMsg trMsgKeys)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol ExternCryptoLawsHold)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry
open Symbolic.Swarm.CREF.TR.G1

/-- Excludes `G1cOwnKeyCaseB3` for any logged `TREvent.SkippedKeyStored` seed not known to the attacker. -/
theorem attackerBuiltSeed_false_skipped_stage1
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (s : SessionInfo) (st₀ : TRState)
    (pk mkSeed k_own : DY.Bytes) (rIdx srcIdx skIdx : Nat)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms))
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored s pk msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hnk : ¬mkSeed.AttackerKnows (runTraceMoves r₀ ms))
    (hCase : TR.G1.G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own) :
    False :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.attackerBuiltSeed_false_skipped_stage1 interpretation r₀ S g ms t₀ msg₀ s st₀ pk mkSeed k_own rIdx srcIdx skIdx hreach hKem32 hparse₀ hlog hnk hCase

/-- Splits a non-colliding `SkippedKeyStored` MAC match into attacker-known seed,
honest-send match (`G1bHonestSendCaseB3`), or own-key match (`G1cOwnKeyCaseB3`). -/
theorem g1a_case_split_byteSkippedSeed_stage1
    (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬ RecvCollision interpretation r₀ S g ms t₀)
    (p₀ : Participant) (st₀ : TRState) (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (pk mkSeed : DY.Bytes) (rIdx srcIdx skIdx : Nat)
    (hfind₀ : (TripleRatchet.findRecvChain st₀.toDRState.recv pk).isSome = true)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p₀) pk msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hγ_rk : gamma interpretation S g pk = gamma interpretation S g msg₀.ratchetKey)
    (k_own : DY.Bytes) (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : b.drop (b.length - 8) =
      gamma interpretation S g
        (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire)) :
    mkSeed.AttackerKnows (runTraceMoves r₀ ms) ∨
    G1bHonestSendCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own ∨
    G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.g1a_case_split_byteSkippedSeed_stage1 interpretation r₀ S g ms b t₀ msg₀ hreach ht₀ hparse₀ hver₀ hNotCol p₀ st₀ hst₀ pk mkSeed rIdx srcIdx skIdx hfind₀ hlog hγ_rk k_own hk_own hMacBytes

theorem recv_mac_authentic_or_seed_known_skipped_stage1
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g' : Ghost) (ms₁ : List Move) (body ptext : HwBytes)
    (m : SignalMessage) (p₀ : Participant) (st₀_src : TRState)
    (t₀ seed k_own : DY.Bytes) (msg₀ : TRSignalMsg) (rIdx srcIdx skIdx : Nat)
    (hIk : TR.G1.AvailableIkShapeId r₀ ms₁)
    (hreach : (runTraceMoves r₀ ms₁).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g' (runTraceMoves r₀ ms₁))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬RecvCollision interpretation r₀ S g' ms₁ t₀)
    (hst₀_src : st₀_src ∈ availableStates r₀ (runTraceMoves r₀ ms₁))
    (hfind₀ : (TripleRatchet.findRecvChain st₀_src.toDRState.recv msg₀.ratchetKey).isSome = true)
    (hlog : (runTraceMoves r₀ ms₁).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀_src.sessionInfo p₀) msg₀.ratchetKey msg₀.counter seed rIdx srcIdx) skIdx)
    (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st₀_src msg₀)
    (hMacBytes : body.drop (body.length - 8) =
      gamma interpretation S g' (computeMac (trMsgKeys k_own seed).macKey st₀_src.peerIk st₀_src.myIk msg₀.wire))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g' (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g' (trMsgKeys k_own seed).iv).take 16] = some ptext) :
    seed.AttackerKnows (runTraceMoves r₀ ms₁) ∨
      TR.G1.AuthenticDecryptRepB3_g1 interpretation r₀ S g' ms₁ body ptext msg₀ st₀_src seed k_own :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.recv_mac_authentic_or_seed_known_skipped_stage1 interpretation hEq r₀ S g' ms₁ body ptext m p₀ st₀_src t₀ seed k_own msg₀ rIdx srcIdx skIdx hIk hreach hKem32 htry ht₀ hparse₀ hver₀ hNotCol hst₀_src hfind₀ hlog hk_own hMacBytes hDecOk

/-- When `msg₀.ratchetKey` is an X25519 variant on a `SkippedKeyStored` trial, `seed` is attacker-known. -/
theorem slotG2_seed_known_of_provB_variant_stage1
    (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (body : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (p_src : Participant) (st_src : TRState)
    (pk seed k_own : DY.Bytes) (rIdx srcIdx skIdx : Nat) (y : DY.X25519.Variant.SubF DY.Bytes)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms))
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀)
    (hst_src : st_src ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hfind_src : (TripleRatchet.findRecvChain st_src.toDRState.recv pk).isSome = true)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st_src.sessionInfo p_src) pk msg₀.counter seed rIdx srcIdx) skIdx)
    (hγ_rk : gamma interpretation S g pk = gamma interpretation S g msg₀.ratchetKey)
    (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st_src msg₀)
    (hMacBytes : body.drop (body.length - 8) =
      gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st_src.peerIk st_src.myIk msg₀.wire))
    (hVar₀ : msg₀.ratchetKey.view? DY.X25519.Variant.SubF = some y) :
    seed.AttackerKnows (runTraceMoves r₀ ms) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.slotG2_seed_known_of_provB_variant_stage1 interpretation r₀ S g ms body t₀ msg₀ p_src st_src pk seed k_own rIdx srcIdx skIdx y hreach hKem32 ht₀ hparse₀ hver₀ hNotCol hst_src hfind_src hlog hγ_rk hk_own hMacBytes hVar₀

end Symbolic.Swarm.CREF.CliPure
