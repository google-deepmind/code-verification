/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSkippedG1AtPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotG2SuppliesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.IfacePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SkippedNotJunkFixPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotG2ProvBPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SkippedProvBPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SupplyVck
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TR.SkippedVarLit
import Symbolic.Proofs.Swarm.CREF.TR.VarRecvSeedKnown
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvCol -- shake: keep
public import LibsignalBinary.Proofs.TripleRatchetReprGhostDefs
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2ProvBPure

/-!
# Skipped-Key Ratchet-Key Dispatch

Dispatches cached skipped-key decrypt steps across initial responder chains,
honest skeleton uniqueness, and X25519 variant ratchet keys to establish
`SkippedPkDispatchAtK`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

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
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain recvChainFor consumeMessageKey computeMac
  messageVersion)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg parseTrSignalMsg trMsgKeys)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol ExternCryptoLawsHold)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.TR.G1

theorem slotG2_skipped_provB_dispatch_at {interpretation : ExternInterpretation}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move} {τ₁ : List MachineEvent}
    (p p_src : Participant) (body ptBytes : HwBytes) (m : SignalMessage) (st₀ st_src : TRState)
    (c₀ : RecvChain) (t₀ pk seed k_own : DY.Bytes) (msg₀ : TRSignalMsg) (rIdx srcIdx skIdx : Nat)
    (hmp : MatchedPrefix interpretation r S who g ms τ₁) (hat : RecvAtFacts interpretation r S g ms)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r S g ms body) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion) (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter)
    (hNotCol : ¬RecvCollision interpretation r S g ms t₀)
    (_hst_src_at : TR.G1.TRStateStoredAt p_src st_src srcIdx (runTraceMoves r ms))
    (hst_src : st_src ∈ availableStates r (runTraceMoves r ms))
    (hsinfo_eq : st_src.sessionInfo p_src = st₀.sessionInfo p) (_hinit : st_src.initiator = false)
    (hc₀_mem : c₀ ∈ st_src.recv) (hc₀_rk : c₀.ratchetKey = pk) (_hc₀_rIdx : c₀.rIdx = rIdx) (_hlt : msg₀.counter < c₀.index)
    (hk_own : k_own ∈ ownKeys r (runTraceMoves r ms) st_src msg₀)
    (hlog : (runTraceMoves r ms).EventLoggedAt (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter) seed rIdx srcIdx) skIdx)
    (hIW : TR.G1.InstallWitnessTR r (runTraceMoves r ms)) (hγ_pk : gamma interpretation S g pk = m.senderRatchetKey.bytes.toList)
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st_src.peerIk st_src.myIk msg₀.wire))
    (hPeerK : st_src.peerIk.AttackerKnows (runTraceMoves r ms)) (hMyK : st_src.myIk.AttackerKnows (runTraceMoves r ms))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey, (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes) :
    ∃ (t₁ : DY.Bytes) (msg₁ : TRSignalMsg),
      t₁ ∈ recvRepresentations interpretation r S g ms body ∧ parseTrSignalMsg t₁ = some msg₁ ∧
      msg₁.version = messageVersion ∧ msg₁.ratchetKey = pk ∧ msg₁.counter = msg₀.counter ∧
      body.drop (body.length - 8) = gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st_src.peerIk st_src.myIk msg₁.wire) ∧
      (seed.AttackerKnows (runTraceMoves r ms) ∨ ∃ salt ∈ honestSalts r ms,
        AuthenticDecryptRepB3_g1 interpretation r S g ms body ptBytes t₁ msg₁ st_src salt seed ∧
        gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st_src.peerIk st_src.myIk msg₁.wire) =
          gamma interpretation S g (computeMac (trMsgKeys salt seed).macKey st_src.peerIk st_src.myIk msg₁.wire) ∧
        interpretation aesCbcDecryptSymbol [m.ciphertext, gamma interpretation S g (trMsgKeys salt seed).cipherKey,
          (gamma interpretation S g (trMsgKeys salt seed).iv).take 16] = some ptBytes) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.slotG2_skipped_provB_dispatch_at hEq p p_src body ptBytes m st₀ st_src c₀ t₀ pk seed k_own msg₀ rIdx srcIdx skIdx hmp hat htry ht₀ hparse₀ hver₀ hctr₀ hNotCol _hst_src_at hst_src hsinfo_eq _hinit hc₀_mem hc₀_rk _hc₀_rIdx _hlt hk_own hlog hIW hγ_pk hMacBytes hPeerK hMyK hDecOk

theorem rcv_honestSkelUniq_of_matchedPrefix
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost} {ms : List Move} {τ : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g ms τ) :
    TR.G1.HonestSkelUniq interpretation r S g ms :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_honestSkelUniq_of_matchedPrefix hmp

theorem snjf_skippedVarConcl'
    {interpretation : ExternInterpretation} (hext : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interpretation)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ms : List Move} {acc : List MachineEvent} (hc : CleanBy interpretation r S who ok g ms acc)
    (hNJ : RcvSkippedNotJunkSeedProvAt interpretation r S g ms)
    (hRes : RcvByteChainReselectAt interpretation r S g ms acc)
    (p : Participant) (body ptBytes : HwBytes) (m : SignalMessage) (st₀ st_prov : TRState)
    (t₀ pk seed k_own : DY.Bytes) (msg₀ : TRSignalMsg) (rIdx srcIdx skIdx : Nat)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r S g ms body) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion) (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter)
    (hNotCol : ¬RecvCollision interpretation r S g ms t₀) (hNotRS : ¬ReselectCollision interpretation r S g ms t₀)
    (hst_prov : st_prov ∈ availableStates r (runTraceMoves r ms))
    (hseed_pk : ∀ msg, msg.version = messageVersion → msg.ratchetKey = pk →
      msg.counter = msg₀.counter → recvSeed st_prov msg = some seed)
    (hk_own : k_own ∈ ownKeys r (runTraceMoves r ms) st_prov msg₀)
    (hlog : (runTraceMoves r ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter) seed rIdx srcIdx) skIdx)
    (hHist : TR.G1.RecvHistInvTR interpretation S g r ms) (hIW : TR.G1.InstallWitnessTR r (runTraceMoves r ms))
    (hγ_pk : gamma interpretation S g pk = m.senderRatchetKey.bytes.toList)
    (hMacBytes : body.drop (body.length - 8) =
      gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire))
    (hPeerK : st_prov.peerIk.AttackerKnows (runTraceMoves r ms)) (hMyK : st_prov.myIk.AttackerKnows (runTraceMoves r ms))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes)
    (hAliasLoc : ∀ (c₀ c_ex : RecvChain), recvChainFor st_prov.toDRState pk = some (c₀, true) →
      findRecvChain st_prov.recv msg₀.ratchetKey = some c_ex → msg₀.ratchetKey ≠ pk → ¬TR.G1.JunkTR pk →
      (∃ x, pk.view? DY.X25519.Variant.SubF = some x) →
      pk.AttackerKnows (runTraceMoves r ms) → ¬seed.AttackerKnows (runTraceMoves r ms) → False) :
    TR.RecvDecStep.SkippedVarKnownCk.SkippedVarConcl interpretation r S g ms body ptBytes m st_prov pk seed k_own :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.snjf_skippedVarConcl' hext hwf hc hNJ hRes p body ptBytes m st₀ st_prov t₀ pk seed k_own msg₀ rIdx srcIdx skIdx htry ht₀ hparse₀ hver₀ hctr₀ hNotCol hNotRS hst_prov hseed_pk hk_own hlog hHist hIW hγ_pk hMacBytes hPeerK hMyK hDecOk hAliasLoc

theorem skipped_pk_dispatch_atK'
    {interpretation : ExternInterpretation} (hext : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interpretation)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ms : List Move} {acc : List MachineEvent} (hc : CleanBy interpretation r S who ok g ms acc)
    (hNJ : RcvSkippedNotJunkSeedProvAt interpretation r S g ms)
    (hRes : RcvByteChainReselectAt interpretation r S g ms acc)
    (hbf : TR.SkippedInstallByteFresh interpretation S g r ms)
    (hAliasB : SkippedFreshAliasExclB interpretation r S g ms acc) :
    SkippedPkDispatchAtK interpretation r S g ms acc :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.skipped_pk_dispatch_atK' hext hwf hc hNJ hRes hbf hAliasB

end Symbolic.Swarm.CREF.CliPure
