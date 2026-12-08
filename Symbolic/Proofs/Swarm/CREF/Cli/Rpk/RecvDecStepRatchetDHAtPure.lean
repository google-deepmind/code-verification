/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeIdInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SpqrSemDef -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPure -- proof-setup: allow-public-import

/-!
# Authentic or Swapped-Key Seed-Known Disjunction for DH Ratchet Decrypt

Derives either a `gamma`-equivalent attacker-known sender ratchet key with attacker-known message
seed or an `AuthenticDecryptRep` witness with `TermShapeId` when a DH-ratchet decrypt succeeds
without a receive collision.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt

cref_open
open DY.Libsignal.TripleRatchet (findRecvChain chainKeyAt kdfCk computeMac createChain TRState TRSignalMsg parseTrSignalMsg trMsgKeys)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol ExternCryptoLawsHold)
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR (SpqrSem)

/-- Under `ExplainsMoves`, `G1cAttackerBuiltSeedExcl'`, and `¬RecvCollision`, a DH-ratchet decrypt
yields either a `gamma`-equivalent `theirPk_c` whose derived seed is attacker-known or an
`AuthenticDecryptRep` witness at some honest salt. -/
theorem recv_mac_authentic_or_rkSwap_seed_known_of_not_collision_explains'
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) {who : List Participant} {ok : Nat → Bool}
    (g : Ghost) (ms : List Move) {τ₁ : List MachineEvent} (b ptext : HwBytes) (parsed : SignalMessage)
    (hEx : ExplainsMoves interpretation r₀ S who ok g ms τ₁)
    (hABS' : Symbolic.Swarm.CREF.TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀)
    (st₀ : TRState) (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hfind : findRecvChain st₀.recv msg₀.ratchetKey = none)
    (mkSeed : DY.Bytes) (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (k_own : DY.Bytes) (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : b.drop (b.length - 8) =
      gamma interpretation S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [parsed.ciphertext, gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext) :
    (∃ theirPk_c : DY.Bytes,
      let seed_c := (kdfCk (chainKeyAt (createChain st₀.rk theirPk_c st₀.dhs).2 msg₀.counter.toNat)).2
      Symbolic.Swarm.CREF.TR.G1.TermShapeId theirPk_c ∧ theirPk_c.AttackerKnows (runTraceMoves r₀ ms) ∧
      gamma interpretation S g theirPk_c = gamma interpretation S g msg₀.ratchetKey ∧
      seed_c.AttackerKnows (runTraceMoves r₀ ms) ∧
      gamma interpretation S g seed_c = gamma interpretation S g mkSeed) ∨
    (∃ salt₁ ∈ honestSalts r₀ ms, Symbolic.Swarm.CREF.TR.G1.TermShapeId msg₀.ratchetKey ∧
      Symbolic.Swarm.CREF.TR.G1.AuthenticDecryptRep interpretation r₀ S g ms b ptext msg₀ st₀ mkSeed salt₁ ∧
      gamma interpretation S g (computeMac (trMsgKeys salt₁ mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire) =
        b.drop (b.length - 8) ∧
      interpretation aesCbcDecryptSymbol
        [parsed.ciphertext, gamma interpretation S g (trMsgKeys salt₁ mkSeed).cipherKey,
         (gamma interpretation S g (trMsgKeys salt₁ mkSeed).iv).take 16] = some ptext) :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.recv_mac_authentic_or_rkSwap_seed_known_of_not_collision_explains'
    interpretation hEq r₀ S g ms b ptext parsed hEx hABS' hreach hTryFrom t₀ msg₀ ht₀ hparse₀
    hNotCol st₀ hst₀ hfind mkSeed hseed k_own hk_own hMacBytes hDecOk

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
