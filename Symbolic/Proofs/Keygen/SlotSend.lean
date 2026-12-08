/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.Ghosts -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.ModelSteps -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.SignalSession.SM.RecordInj.Primitives
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Specifications.SignalSession.CliProcess
import Symbolic.Proofs.Keygen.PqPartyInvN
import Symbolic.Proofs.Keygen.SemFix
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.CodecInj
import Symbolic.Proofs.Refinement.EncodeWithSound
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.ByteSpecs
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.CBadG2.MacGuess
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendCoinsBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendEvalBridge
import Symbolic.Proofs.Swarm.CREF.Grow.Defs
import Symbolic.Proofs.Swarm.CREF.SendWire.GhostInvariance
import Symbolic.Proofs.Swarm.CREF.SendWire.PendingPure
import Symbolic.Proofs.Swarm.CREF.SendWire.PendingPureA
import Symbolic.Proofs.Swarm.CREF.SendWire.StateInv
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer
import Symbolic.Proofs.Swarm.SHARED.HmacLen
import Symbolic.Proofs.Swarm.SHARED.HookAuthPure
import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
import Symbolic.Proofs.Swarm.SHARED.SpqrBytesOblig
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.Swarm.TRREF.GrowthSend
import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.DyWP.TraceWP
import Symbolic.Proofs.DyWP.FsBootEnv
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.StepWP

/-!
# Shared Direct-`ExplainsKeygen` `send` Slot (`SlotSend`)

Proves the pure `realOpaqueSem` ↔ `realPEParams` SPQR send bridge, address-parametric pending and
whisper `SignalMessage` / `PreKeySignalMessage` concretization, `Step.messageEncrypt` trace and
`stepView` alignment, `RunMatchesKeygen` / `ModelRunWFN` / `GhostWFKeygen` / `¬ ReadCollisionKeygen`
preservation, and ghost-update prefix invariance for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr` (`nsb-syn-26`).
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.Keygen.SlotSend

open CryptoGames (Party)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HKDF (Salt)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey OutgoingTripleRatchet PublicKey SenderChain
  SessionState ShaCompress SignalMessage SignalProtocolError aesCbcEncrypt computeMac macLength
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams RecordExtras firstMessageBody pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeKey encodeVarint protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1 (
  AuthApi Ciphertext1 EncapsulationState Header KEY_GENERATION_SEED_SIZE Keys MlKem
  PolyApi PqRatchetStatePB SHARED_SECRET_SIZE Secret Send SerializedState SpqrApiDeps
  SpqrApiResult States StatesPanic StatesResult V1Send decodeState encaps1
  expectEncodeBytes generate sendAfterStates spqrDeps spqrHkdfWith spqrPolyApi spqrV1
  toSpqrModel
)
open CryptoVerification.LibsignalTripleRatchet (SpqrModel)
open CryptoVerification.SignalSession (
  Address Cmd PqParty realCrypto realPEParams realPqxdhPrims
)
open DY (ExecTrace Participant Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (
  BundlePreKeyIds Ghost OpaqueSymbolSemantics Step VisEntry VisEventKind allFuns concretizeAll
  concretizeConcat concretizeRandom concretizeTrWire concatFuns ecKey encDraws encSendEntry
  encryptOwnSpqrKeyIdx exposures gamma gamma' kyberKey lastSent newRandoms pendingPreKey pubBytes
  randTerm runSteps spqrKeyBytes stepView trWireFuns
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BytesMatchEntryKeygen CliCallKg CliEventKg DrawsMatchKeygen ExplainsKeygen GhostAndSemMatchKeygenSetup
  GhostWFKeygen KeygenBoot KeygenPublicMatches KeygenSetup KeygenSetupWF MatchesEventsAtKeygen
  MatchesEventsKeygen MatchesSetupPeerKg ModelRunWFN OutputsMatchKeygen PartyPublicMatches
  PathFaithfulAtKg PreKeyBundleLayoutMatchesKg PreKeyRecvMatchesKeygen PreKeyRecvOpkMatchesKeygen
  ReadCollisionKeygen ReadsFaithfullyKeygen RealPrimsMatchKg RunMatchesKeygen
  SendMatchesKeygen StepReadsCollisionOnKeygen StepsStateFaithfulN keygenIkSec keygenRegId
  nextBobBaseKeyKg realCliHooksKg realOpaqueSem realSpqrChainKeyKg realSpqrInitKg realSpqrSendKeyKg
  realSpqrSendMsgKg realSpqrSendStateKg runTraceN sentBodyKg setupRandomsAtN setupTraceN
)
open DY.Libsignal.PQXDH.Refinement (preKeyWire wirePrekeyTag)
open DY.Libsignal.Refinement (
  EncodingVariation FieldItem HonestWF WireFields aesCbcEncryptSymbol encodeField encodeWith
  paddedVarint sha256CompressFunction trWireBytes tryFrom_encodeWith
)
open DY.TrWire (canonicalVariation)
open DY.Libsignal.TripleRatchet (TRState kdfCk parseTrSignalMsg trHonestWireMsg trMsgKeys u32Max)
open DY.Libsignal.Composed.Refinement (trWireBytes_canonical)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ValidAddressPair ValidCliAddress parseUuidBytes_length
  pqSendModelFor pqxdhSessionParamsFor serializeAddress serializeAddresses
)
open Symbolic.Swarm.CREF.Cli.Slots (statesDrawSize trSendDrawSize)
open Symbolic.Swarm.CREF.CliPure.SndPure (
  preKeySignalMessage_serialized_eq_preKeyWire psm_field_lengths_lt_of_wire_lt
  serializeContent_some_addr_eq
)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (
  SpqrInitA2B32 SpqrInitA2BKdf gamma_computeMac_tr gamma_kdfCk_fst_tr gamma_kdfCk_snd_tr
  gamma_spqrIdx_one gamma_spqrInit gamma_spqrSendKey gamma_spqrSendMsg gamma_spqrSendState
  gamma_symEnc_tr gamma_trMsgKeys_eq_generateKeys serializeContent_eq_append_bytesField5
  serializeContent_tr_eq_encodeWith spqrInitA2B32_of_kdf
)
open Symbolic.Swarm.CREF.SendWire (
  clearSendAddr encMac encMsg encSt encTr encTr_length encWire exposures_encTr
  gamma'_setSendAddr_of_stampsLt gamma_randTerm_ne_zero gamma_sendGhost_coins gamma_sendGhost_pt
  gamma_setSendAddr_of_stampsLt isFreshSendWire isFreshSendWire_encWire newRandoms_encTr
  sendGhost sendGhost_addr_encWire setSendAddr updateFreshAt
)
open Symbolic.Swarm.CREF.TR (StateRel TRKeyShape gamma_spqrChainKey)
open Symbolic.Swarm.CREF.TR.FreshSigma (
  StampsLt VisStampsLt gamma'_updateFreshAt_of_stampsLt gamma_updateFreshAt_of_stampsLt
)
open Symbolic.Swarm.SHARED.HookAuth (HmacFn hmacFnOfSha spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes (
  spqrChainKeyB spqrInitB spqrLeBytes4 spqrSendB spqrSendB_fresh_first_of_some
)
open Symbolic.Swarm.TRREF.SpqrSemOf (
  saltToBytes spqrDepsWithMac spqrDepsWithMac_hmacFnOfSha spqrV1WithMac_hmacFnOfSha
)
open Symbolic.Swarm.CREF.Grow (SpqrOooBounded)
open Symbolic.Swarm.TRREF (spqr_send_growth)

open CryptoGames.CBC (AesKey Block bytesToBlock)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (serializeContent)
open CryptoGames.LibsignalSession.Mut (exec)
open CryptoGames.LibsignalSessionApi (PendingPreKey)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.Ratchet (chainHmac chainKeySeed clampScalar)
open CryptoVerification.E2E (encodeRecordUnderExtras)
open CryptoVerification.E2E.Record (bytesField encPendingKyber encPendingPreKey encodeRecord int32Field
  lenField optUint32Field)
open CryptoVerification.LibsignalProtoCodec (encodeUint32Field)
open CryptoVerification.LibsignalSpqrV1 (EpochSecret HkdfFn)
open CryptoVerification.SignalSession (Inputs Outcome baseKeysFile fileCapBytes filesOf sessionFile)
open CryptoVerification.SignalSession.SM.RecordInj (encodeKey_append_inj encodeVarint_append_inj)
open DY.Bytes.PartialFunction (combine_eq)
open DY.Bytes.PartialProof2 (combine)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement (clamp clampByte newIndices sessionBaseKeys sessionHandshakeEvents
  sessionHasDecrypted)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen (BundlePreKeyIdsKg CliTurnKg activeBobBaseKeyKg
  availableStatesKeygen bobDoneLrBaseKeysKg bobDonePqPksKg inputKindKg runEventOfKg runWrappedKg
  scrubDir)
open DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg (after)
open DY.Libsignal.PQXDH (PQXDHEvent opkUsedB)
open DY.Libsignal.Refinement (lastWithTag)
open DY.Libsignal.Rust (RecordRec)
open DY.Libsignal.TripleRatchet (TREvent getStoredLocalStateAt? isCurrentSnapshot)
open DY.Libsignal.TripleRatchet.TREvent (SkippedKeyStored)
open DY.PersistentLocalState (LocalState getLocalState)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (addrOfParty encodeDirFor)
open Swarm.Phase0WholeFunctionBridge (sessionToSessionRec)
open Symbolic.Proofs.Keygen.SlotEnv (PartyInvFor StepInvAtKg StepInvKg finalInitIdsKg runSteps_append
  runSteps_le)
open Symbolic.Proofs.Swarm.UA.PendingPreKey (handshakeSessionValid_reachable pendingPreKey_eq_ppkOf)
open Symbolic.Swarm.CREF.Cli (pqSession reachPqInvPure_of_wfPqFor
  recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sessionToRecordRecPending)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (mut_exec_bind)
open Symbolic.Swarm.CREF.SendWire (TREntry at?_append_eq_some at?_append_non_entry at?_append_of_lt
  at?_encTr_of_lt at?_eq_none_of_not_lt getLocalState_fst_encTr_new getLocalState_fst_encTr_of_lt
  isCurrentSnapshot_encTr_new)
open Symbolic.Swarm.CREF.TR (Runs eraseSkipped eraseUnmodelled length_hmacWith normPending
  recordBytes_injective sessionOf)
open Symbolic.Swarm.CREF.TR.FreshSigma (MemoRel at?_eq_some_of_getLocalState_some memoStampsLt_of_mem)
open Symbolic.Swarm.CREF.TR.Pure (slots_NonEmptyV1Q slots_RecordCanonical_Q)
open Symbolic.Swarm.CREF.TR.Runs (sendMessage)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrAuthApiWithMac)

/-! ## 1. Closed `realOpaqueSem` ↔ `realPEParams` SPQR Send & Draw-Size Bridge -/

/-- Closed SPQR V1 send model used directly by both `realPEParams` and `realOpaqueSem`. -/
@[expose] noncomputable def realSpqrModel : SpqrModel := spqrV1 realCrypto.F realPqxdhPrims.K

/-- State-only SPQR `send` draw size (`0`, `32`, or `64` bytes) for `realPEParams`. -/
noncomputable def realSendDrawSize (st : HwBytes) : Nat :=
  trSendDrawSize realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st

/-- Exact prefix (`0`, `32`, or `64` bytes) of `r_coins` drawn by `realSpqrModel.send`. -/
noncomputable def realSendCoins (pq r_coins : HwBytes) : HwBytes := r_coins.take (realSendDrawSize pq)

private theorem generate_eq_match_kg (K : MlKem) (tape : HwBytes) : generate K tape =
      match (if h : (tape.take KEY_GENERATION_SEED_SIZE).length = KEY_GENERATION_SEED_SIZE
             then some ⟨tape.take KEY_GENERATION_SEED_SIZE, h⟩ else none) with
      | none => .error (.rngExhausted KEY_GENERATION_SEED_SIZE tape.length)
      | some seed =>
        let (hdr, ek, dk) := K.fromSeed seed
        .ok ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList }, tape.drop KEY_GENERATION_SEED_SIZE) := rfl

private theorem encaps1_eq_match_kg (K : MlKem) (hdr : Header) (tape : HwBytes) : encaps1 K hdr tape =
      match (if h1 : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE
             then some ⟨tape.take SHARED_SECRET_SIZE, h1⟩ else none) with
      | none => .error (.rngExhausted SHARED_SECRET_SIZE tape.length)
      | some rand =>
        match K.encaps1 hdr rand with
        | none => .error .encaps1Failed
        | some (ct1, es, ss) =>
          .ok ((ct1.toList, es.toList, ss.toList), tape.drop SHARED_SECRET_SIZE) := rfl

private def keysOf_kg (K : MlKem) (seed : List.Vector (BitVec 8) 64) : Keys :=
  let (hdr, ek, dk) := K.fromSeed seed
  { ek := ek.toList, dk := dk.toList, hdr := hdr.toList }

private def encaps1Out_kg (K : MlKem) (hdr : Header) (rand : List.Vector (BitVec 8) 32) (rest : HwBytes) :
    Except StatesPanic ((Ciphertext1 × EncapsulationState × Secret) × HwBytes) :=
  match K.encaps1 hdr rand with
  | none => .error .encaps1Failed
  | some (ct1, es, ss) => .ok ((ct1.toList, es.toList, ss.toList), rest)

private theorem length_take_of_le_kg {n : Nat} {tape : HwBytes} (h : n ≤ tape.length) :
    (tape.take n).length = n := by rw [List.length_take]; omega

private theorem generate_of_le_kg (K : MlKem) {tape : HwBytes} (h : 64 ≤ tape.length) :
    generate K tape = .ok (keysOf_kg K ⟨tape.take 64, length_take_of_le_kg h⟩, tape.drop 64) := by
  rw [generate_eq_match_kg]
  have hlen : (tape.take KEY_GENERATION_SEED_SIZE).length = KEY_GENERATION_SEED_SIZE := length_take_of_le_kg h
  rw [dite_eq_left hlen]; rfl

private theorem generate_take_kg (K : MlKem) {tape : HwBytes} (h : 64 ≤ tape.length) :
    generate K (tape.take 64) = .ok (keysOf_kg K ⟨tape.take 64, length_take_of_le_kg h⟩, []) := by
  have h' : 64 ≤ (tape.take 64).length := by rw [length_take_of_le_kg h]
  rw [generate_of_le_kg K h']; simp only [List.drop_take, Nat.sub_self, List.take_zero]
  have hv : (⟨(tape.take 64).take 64, length_take_of_le_kg h'⟩ : List.Vector (BitVec 8) 64) =
      ⟨tape.take 64, length_take_of_le_kg h⟩ := Subtype.ext (by simp)
  rw [hv]

private theorem encaps1_of_le_kg (K : MlKem) (hdr : Header) {tape : HwBytes} (h : 32 ≤ tape.length) :
    encaps1 K hdr tape = encaps1Out_kg K hdr ⟨tape.take 32, length_take_of_le_kg h⟩ (tape.drop 32) := by
  rw [encaps1_eq_match_kg]
  have hlen : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE := length_take_of_le_kg h
  rw [dite_eq_left hlen]; rfl

private theorem encaps1_take_kg (K : MlKem) (hdr : Header) {tape : HwBytes} (h : 32 ≤ tape.length) :
    encaps1 K hdr (tape.take 32) = encaps1Out_kg K hdr ⟨tape.take 32, length_take_of_le_kg h⟩ [] := by
  have h' : 32 ≤ (tape.take 32).length := by rw [length_take_of_le_kg h]
  rw [encaps1_of_le_kg K hdr h']; simp only [List.drop_take, Nat.sub_self, List.take_zero]
  have hv : (⟨(tape.take 32).take 32, length_take_of_le_kg h'⟩ : List.Vector (BitVec 8) 32) =
      ⟨tape.take 32, length_take_of_le_kg h⟩ := Subtype.ext (by simp)
  rw [hv]

private theorem ok_bind_kg {ε α β : Type} (x : α) (f : α → Except ε β) : (Except.ok x : Except ε α) >>= f = f x := rfl

private theorem liftM_spqr_ok_kg {α : Type} (v : α) :
    (liftM (Except.ok v : Except CryptoVerification.LibsignalSpqrV1.SpqrPanic α) :
      Except StatesPanic α) = .ok v := rfl

private def statesSendCore_kg {P : PolyApi} {Au : AuthApi} (K : MlKem) (s : States P Au)
    (pre : HwBytes) : StatesResult (V1Send P Au) := (s.send K pre).map Prod.fst

private theorem states_send_eq_kg {P : PolyApi} {Au : AuthApi} (K : MlKem) (s : States P Au)
    (tape : HwBytes) (h : statesDrawSize s ≤ tape.length) :
    s.send K tape = (statesSendCore_kg K s (tape.take (statesDrawSize s))).map
        (fun o => (o, tape.drop (statesDrawSize s))) := by
  unfold statesSendCore_kg; cases s
  case keysUnsampled st =>
    simp only [statesDrawSize] at h ⊢
    simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header,
      generate_of_le_kg K h, generate_take_kg K h, ok_bind_kg]
    generalize keysOf_kg K ⟨tape.take 64, length_take_of_le_kg h⟩ = keys
    rcases hm : Au.mac_hdr st.uc.auth st.uc.epoch keys.hdr with _ | mac; · rfl
    simp only [liftM_spqr_ok_kg, ok_bind_kg]
    rcases he : expectEncodeBytes P "v1/chunked/send_ek.rs:63" (keys.hdr ++ mac) with _ | enc; · rfl
    simp only [ok_bind_kg]
    rcases hn : P.next_chunk enc with _ | ⟨enc', chunk⟩ <;> rfl
  case headerReceived st =>
    simp only [statesDrawSize] at h ⊢
    simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1,
      encaps1_of_le_kg K _ h, encaps1_take_kg K _ h, encaps1Out_kg]
    generalize (⟨tape.take 32, length_take_of_le_kg h⟩ : List.Vector (BitVec 8) 32) = rand
    rcases hk : K.encaps1 st.uc.hdr rand with _ | ⟨ct1, es, ss⟩; · rfl
    simp only [ok_bind_kg]
    rcases hh : Au.hkdf_to_vec (List.replicate 32 0#8) ss.toList _ 32 with _ | secret; · rfl
    simp only [liftM_spqr_ok_kg, ok_bind_kg]
    rcases hu : Au.update st.uc.auth st.uc.epoch secret with _ | auth; · rfl
    simp only [liftM_spqr_ok_kg, ok_bind_kg]
    rcases he : expectEncodeBytes P "v1/chunked/send_ct.rs:131" ct1.toList with _ | enc; · rfl
    simp only [ok_bind_kg]
    rcases hn : P.next_chunk enc with _ | ⟨enc', chunk⟩ <;> rfl
  all_goals
    simp only [statesDrawSize, List.take_zero, List.drop_zero]
    first | rfl | (simp only [States.send, bind, Except.bind]; split <;> rfl)

private def preSend_kg (D : SpqrApiDeps) (state : SerializedState) :
    Except (SpqrApiResult Send) (PqRatchetStatePB D.V1StatePB × D.States) :=
  match decodeState D state with
  | .error e => .error (.error (.err e))
  | .ok statePb =>
    match statePb.inner with
    | none => .error (.ok { state := [], msg := [], key := none })
    | some pb =>
      match D.statesFromPb pb with
      | .error e => .error (.error e)
      | .ok st0 => .ok (statePb, st0)

private def sendPost_kg (D : SpqrApiDeps) (hkdf : HkdfFn) (statePb : PqRatchetStatePB D.V1StatePB)
    (q : SpqrApiResult (D.MessageV1 × Option EpochSecret × D.States) × HwBytes) :
    SpqrApiResult Send × HwBytes :=
  let (sendRes, tape') := q
  match sendRes with
  | .error e => (.error e, tape')
  | .ok (msg, key, st1) => (sendAfterStates D hkdf statePb msg key st1, tape')

private theorem sendPost_eq_kg (D : SpqrApiDeps) (hkdf : HkdfFn) (statePb : PqRatchetStatePB D.V1StatePB)
    (q : SpqrApiResult (D.MessageV1 × Option EpochSecret × D.States) × HwBytes) :
    sendPost_kg D hkdf statePb q = ((match q.1 with
        | .error e => .error e
        | .ok (msg, key, st1) => sendAfterStates D hkdf statePb msg key st1), q.2) := by
  rcases q with ⟨r, t⟩; rcases r with _ | ⟨_, _, _⟩ <;> rfl

private theorem send_eq_preSend_kg (D : SpqrApiDeps) (hkdf : HkdfFn) (state tape : HwBytes) :
    CryptoVerification.LibsignalSpqrV1.send D hkdf state tape = match preSend_kg D state with
      | .error r => (r, tape)
      | .ok (statePb, st0) => sendPost_kg D hkdf statePb (D.statesSend st0 tape) := by
  unfold CryptoVerification.LibsignalSpqrV1.send preSend_kg sendPost_kg
  rcases decodeState D state with _ | statePb; · rfl
  dsimp only; rcases statePb.inner with _ | pb; · rfl
  dsimp only; rcases D.statesFromPb pb with _ | st0 <;> rfl

private theorem send_of_preSend_ok_kg (D : SpqrApiDeps) (hkdf : HkdfFn) {st : HwBytes}
    {statePb : PqRatchetStatePB D.V1StatePB} {st0 : D.States}
    (hp : preSend_kg D st = .ok (statePb, st0)) (tape : HwBytes) :
    CryptoVerification.LibsignalSpqrV1.send D hkdf st tape = ((match (D.statesSend st0 tape).1 with
        | .error e => .error e
        | .ok (msg, key, st1) => sendAfterStates D hkdf statePb msg key st1),
       (D.statesSend st0 tape).2) := by
  have h1 := send_eq_preSend_kg D hkdf st tape
  rw [hp] at h1
  exact h1.trans (sendPost_eq_kg D hkdf statePb (D.statesSend st0 tape))

private theorem trSendDrawSize_eq_kg (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st : HwBytes) :
    trSendDrawSize F K mac st = match preSend_kg (spqrDepsWithMac F K mac) st with
      | .error _ => 0
      | .ok (_, st0) => statesDrawSize st0 := by
  unfold trSendDrawSize preSend_kg
  rcases decodeState (spqrDepsWithMac F K mac) st with _ | statePb; · rfl
  dsimp only; rcases statePb.inner with _ | pb; · rfl
  dsimp only; rcases (spqrDepsWithMac F K mac).statesFromPb pb with _ | st0 <;> rfl

private def statesSendBody_kg (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st0 : States spqrPolyApi (spqrAuthApiWithMac F mac)) (t : HwBytes) :
    SpqrApiResult (CryptoVerification.LibsignalSpqrV1.Message spqrPolyApi × Option EpochSecret ×
      States spqrPolyApi (spqrAuthApiWithMac F mac)) × HwBytes :=
  match st0.send K t with
  | .ok (sOut, tape') => (.ok (sOut.msg, sOut.key, sOut.state), tape')
  | .error (.err e) => (.error (.err e), t)
  | .error (.panic _) => (.error (.panic .v1), t)

private theorem statesSend_fst_take_kg (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st0 : States spqrPolyApi (spqrAuthApiWithMac F mac)) (tape : HwBytes) (h : statesDrawSize st0 ≤ tape.length) :
    ((spqrDepsWithMac F K mac).statesSend st0 (tape.take (statesDrawSize st0))).1 =
      ((spqrDepsWithMac F K mac).statesSend st0 tape).1 := by
  have h' : statesDrawSize st0 ≤ (tape.take (statesDrawSize st0)).length := by
    rw [length_take_of_le_kg h]
  change (statesSendBody_kg F K mac st0 (tape.take (statesDrawSize st0))).1 = (statesSendBody_kg F K mac st0 tape).1
  unfold statesSendBody_kg
  rw [states_send_eq_kg K st0 (tape.take _) h', List.take_take, Nat.min_self, states_send_eq_kg K st0 tape h]
  rcases statesSendCore_kg K st0 (tape.take (statesDrawSize st0)) with e | _
  · cases e <;> rfl
  · rfl

theorem realSendDrawSize_cases (st : HwBytes) :
    realSendDrawSize st = 0 ∨ realSendDrawSize st = 32 ∨ realSendDrawSize st = 64 := by
  unfold realSendDrawSize; rw [trSendDrawSize_eq_kg]
  rcases preSend_kg _ st with _ | ⟨_, st0⟩
  · exact .inl rfl
  · cases st0 <;> simp [statesDrawSize]

theorem realSendDrawSize_le_64 (st : HwBytes) : realSendDrawSize st ≤ 64 := by
  rcases realSendDrawSize_cases st with h | h | h <;> omega

theorem realSpqr_send_take_drawSize (st tape : HwBytes) (hlen : realSendDrawSize st ≤ tape.length) :
    realSpqrModel.send st (tape.take (realSendDrawSize st)) = realSpqrModel.send st tape ∧
      (realSpqrModel.sendPanics st (tape.take (realSendDrawSize st)) ↔ realSpqrModel.sendPanics st tape) := by
  let F := realCrypto.F
  let K := realPqxdhPrims.K
  let mac := hmacFnOfSha F
  have hdeps : spqrDepsWithMac F K mac = spqrDeps F K := spqrDepsWithMac_hmacFnOfSha F K
  have hfst : (CryptoVerification.LibsignalSpqrV1.send (spqrDepsWithMac F K mac) (spqrHkdfWith F)
        st (tape.take (trSendDrawSize F K mac st))).1 =
      (CryptoVerification.LibsignalSpqrV1.send (spqrDepsWithMac F K mac) (spqrHkdfWith F) st tape).1 := by
    change trSendDrawSize F K mac st ≤ tape.length at hlen
    rw [trSendDrawSize_eq_kg] at hlen ⊢
    rcases hp : preSend_kg (spqrDepsWithMac F K mac) st with r | ⟨statePb, st0⟩
    · rw [send_eq_preSend_kg, send_eq_preSend_kg, hp]
    · rw [hp] at hlen; dsimp only at hlen ⊢
      rw [send_of_preSend_ok_kg _ _ hp, send_of_preSend_ok_kg _ _ hp]
      dsimp only; rw [statesSend_fst_take_kg F K mac st0 tape hlen]
  rw [hdeps] at hfst
  have hfst' : (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F)
        st (tape.take (realSendDrawSize st))).1 =
      (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F) st tape).1 := hfst
  refine ⟨?_, ?_⟩
  · change (toSpqrModel (spqrDeps F K) (spqrHkdfWith F)).send st (tape.take (realSendDrawSize st)) =
      (toSpqrModel (spqrDeps F K) (spqrHkdfWith F)).send st tape
    unfold toSpqrModel; dsimp only; rw [hfst']
  · change (toSpqrModel (spqrDeps F K) (spqrHkdfWith F)).sendPanics st (tape.take (realSendDrawSize st)) ↔
      (toSpqrModel (spqrDeps F K) (spqrHkdfWith F)).sendPanics st tape
    unfold toSpqrModel CryptoVerification.LibsignalSpqrV1.sendPanicsPureB; dsimp only; rw [hfst']

private theorem spqrV1WithMac_real_eq :
    spqrV1WithMac realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) = realSpqrModel := by
  unfold spqrV1WithMac realSpqrModel
  rw [Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
  rfl

private theorem realSpqrInitKg_eq_spqrInitB (k p : HwBytes) :
    realSpqrInitKg k p = spqrInitB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) k p := by
  unfold realSpqrInitKg spqrInitB
  rw [Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
  rfl

private theorem realSpqrChainKeyKg_eq_spqrChainKeyB (k p idxBytes : HwBytes) :
    realSpqrChainKeyKg k p idxBytes = spqrChainKeyB realCrypto.F k p idxBytes := rfl

theorem realSpqr_send_growth (pq rest pq' : HwBytes) (salt : Salt) (msgPq : HwBytes)
    (hb : SpqrOooBounded pq) (hlen : pq.length < 2 ^ 32) (h : realSpqrModel.send pq rest = some (pq', salt, msgPq)) :
    SpqrOooBounded pq' ∧ pq'.length ≤ pq.length + 2 ^ 17 := by
  have h' : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrV1WithMac realCrypto.F realPqxdhPrims.K
      (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOfSha realCrypto.F)).send pq rest =
      some (pq', salt, msgPq) := by
    rw [spqrV1WithMac_hmacFnOfSha]; exact h
  obtain ⟨k, hB⟩ : ∃ k, Symbolic.Swarm.TRREF.SpqrSemOf.spqrSendB realCrypto.F realPqxdhPrims.K
      (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOfSha realCrypto.F) pq rest = some (pq', k, msgPq) := by
    cases salt with
    | none => exact ⟨[], by simp only [Symbolic.Swarm.TRREF.SpqrSemOf.spqrSendB, h']⟩
    | some v => exact ⟨v.toList, by simp only [Symbolic.Swarm.TRREF.SpqrSemOf.spqrSendB, h']⟩
  have hg := spqr_send_growth realCrypto.F realPqxdhPrims.K
    (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOfSha realCrypto.F) pq rest pq' k msgPq hb hlen hB
  have h14 : (2 : Nat) ^ 14 ≤ 2 ^ 17 := by decide
  exact ⟨hg.1, le_trans hg.2 (Nat.add_le_add_left h14 _)⟩

/-- Transparent variant of `SpqrInitA2B32` for direct `realOpaqueSem` SPQR send concretization. -/
@[expose] def SpqrInitA2B32Kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : DY.Bytes) : Prop :=
  ∀ authKey params, b.view? DY.Spqr.InitState.SubF = some ⟨authKey, params⟩ →
    (gamma interp S g authKey).length = 32 ∧ gamma interp S g params = [0#8]

theorem spqrInitA2B32Kg_of_kdf (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {b : DY.Bytes} (h : SpqrInitA2BKdf b) :
    SpqrInitA2B32Kg interp S g b := by
  intro authKey params hx
  obtain ⟨rfl, s, m, rfl⟩ := h authKey params hx
  exact ⟨by rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_kdfExtract_tr]
            exact length_hmacWith _ _ _,
    Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b interp S g⟩

/-- Direct SPQR `send` concretization bridge for the closed zero-existential `realOpaqueSem interp`
against `realSpqrModel = spqrV1 realCrypto.F realPqxdhPrims.K` (zero `mlkemOf` or `compSemOf`). -/
theorem gamma_spqrSend_realOpaqueSem (interp : ExternInterpretation) (g : Ghost) (stSpqr coinsTerm : DY.Bytes)
    {newPqState pqMsgBytes : HwBytes} {salt? : Salt} (hinit : SpqrInitA2B32Kg interp (realOpaqueSem interp) g stSpqr)
    (hsend : realSpqrModel.send (gamma interp (realOpaqueSem interp) g stSpqr)
      (gamma interp (realOpaqueSem interp) g coinsTerm) = some (newPqState, salt?, pqMsgBytes)) :
    let S := realOpaqueSem interp
    gamma interp S g (DY.Spqr.spqrSend stSpqr coinsTerm).1 = newPqState ∧
    gamma interp S g (DY.Spqr.spqrSend stSpqr coinsTerm).2.1 = spqrKeyBytes (saltToBytes salt?) ∧
    gamma interp S g (DY.Spqr.spqrSend stSpqr coinsTerm).2.2 = pqMsgBytes := by
  dsimp only
  set S := realOpaqueSem interp
  have hst' : S.sendState (gamma interp S g stSpqr) (gamma interp S g coinsTerm) = newPqState := by
    change realSpqrSendStateKg _ _ = _
    unfold realSpqrSendStateKg
    change (match realSpqrModel.send _ _ with | some (st', _, _) => st' | none => []) = _
    rw [hsend]
  have hkey' : S.sendKey (gamma interp S g stSpqr) (gamma interp S g coinsTerm) = saltToBytes salt? := by
    change realSpqrSendKeyKg _ _ = _
    unfold realSpqrSendKeyKg
    change (match realSpqrModel.send _ _ with | some (_, some v, _) => v.toList | _ => []) = _
    rw [hsend]
    cases salt? <;> rfl
  have hmsg' : S.sendMsg (gamma interp S g stSpqr) (gamma interp S g coinsTerm) = pqMsgBytes := by
    change realSpqrSendMsgKg _ _ = _
    unfold realSpqrSendMsgKg
    change (match realSpqrModel.send _ _ with | some (_, _, msg) => msg | none => []) = _
    rw [hsend]
  refine ⟨(gamma_spqrSendState interp S g stSpqr coinsTerm).trans hst', ?_,
    (gamma_spqrSendMsg interp S g stSpqr coinsTerm).trans hmsg'⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF stSpqr
  unfold DY.Spqr.spqrSend; dsimp only; split
  · next authKey params hx =>
    obtain ⟨hk, hp⟩ := hinit authKey params hx
    rw [hx] at hpv; dsimp only at hpv
    have hst_eq : stSpqr = DY.Spqr.spqrInit authKey params := hpv.symm
    have hsendB : spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F)
        (spqrInitB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) (gamma interp S g authKey) [0#8])
        (gamma interp S g coinsTerm) = some (newPqState, saltToBytes salt?, pqMsgBytes) := by
      rw [← realSpqrInitKg_eq_spqrInitB, ← hp]
      have hinit_gam : gamma interp S g stSpqr =
          realSpqrInitKg (gamma interp S g authKey) (gamma interp S g params) := by
        rw [hst_eq, gamma_spqrInit]; rfl
      rw [← hinit_gam]
      unfold spqrSendB
      rw [spqrV1WithMac_real_eq, hsend]
      cases salt? <;> rfl
    have hkey := (spqrSendB_fresh_first_of_some realCrypto.F realPqxdhPrims.K
      (hmacFnOfSha realCrypto.F) (gamma interp S g authKey) (gamma interp S g coinsTerm)
      newPqState (saltToBytes salt?) pqMsgBytes hk hsendB).1
    rw [gamma_spqrChainKey, gamma_spqrIdx_one, hp]
    change spqrKeyBytes (realSpqrChainKeyKg (gamma interp S g authKey) [0#8] (spqrLeBytes4 1#32)) = _
    rw [realSpqrChainKeyKg_eq_spqrChainKeyB]
    exact congrArg spqrKeyBytes hkey.symm
  · rw [gamma_spqrSendKey, hkey']

theorem realCrypto_aesCbcEncrypt_eq (interp : ExternInterpretation)
    (hmatch : RealPrimsMatchKg interp) (key : BitVec 256) (iv : BitVec 128) (pt : HwBytes) :
    aesCbcEncrypt realCrypto.E key iv pt =
      (interp aesCbcEncryptSymbol [pt, keyToBytes32 key, blockToBytesLE iv]).getD [] := by
  have hk_len : (keyToBytes32 key).length = 32 := by
    simp [CryptoGames.HMAC.keyToBytes32]
  have hiv_len : (blockToBytesLE iv).length = 16 := by
    simp [CryptoGames.CBC.blockToBytesLE]
  have henc := hmatch.2.1 pt (keyToBytes32 key) (blockToBytesLE iv) hk_len hiv_len
  have hk_rt : bytesToKey32 (keyToBytes32 key) = key :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.bytesToKey32_keyToBytes32 key
  have hiv_rt : bytesToBlock (blockToBytesLE iv) = iv := ByteSpecs.bytesToBlock_blockToBytesLE iv
  dsimp only [realCliHooksKg] at henc
  rw [hk_rt, hiv_rt] at henc
  rw [henc]
  rfl

/-! ## 2. Address-Parametric `sendPendingGhostFor` & Inner-Message Wire Bridge -/

private def sendGhostCore (g : Ghost) (ts : Nat) (pt coins addrBytes : HwBytes) : Ghost :=
  setSendAddr { g with σ := updateFreshAt (updateFreshAt g.σ ts 32 pt) (ts + 1) coins.length coins } ts addrBytes

private theorem sendGhostCore_addr_encWire (g : Ghost) (st : TRState) (coinsLen ts : Nat)
    (pt coins addrBytes : HwBytes) :
    (sendGhostCore g ts pt coins addrBytes).addr (encWire st coinsLen ts) = addrBytes := by
  simp [sendGhostCore, setSendAddr, isFreshSendWire_encWire]

private theorem gamma_sendGhostCore_pt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (pt coins addrBytes : HwBytes) :
    gamma interp S (sendGhostCore g ts pt coins addrBytes) (randTerm ts 32) = pt := by
  rw [gamma_randTerm_ne_zero _ _ _ ts 32 (by decide)]
  simp [sendGhostCore, setSendAddr, updateFreshAt]

unseal DY.Bytes in
private instance subRandomSS (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (DY.Libsignal.Composed.Refinement.concretizeRandom g) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, combine_eq]; rfl⟩

unseal DY.Bytes in
private instance subConcatSS (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction concretizeConcat (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, concatFuns, combine_eq]; rfl⟩

unseal DY.Bytes in
private instance subTrWireSS (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeTrWire g) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, trWireFuns, combine_eq]; rfl⟩

private theorem gamma_sendGhostCore_coins_all (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins addrBytes : HwBytes) :
    gamma interp S (sendGhostCore g ts pt coins addrBytes) (randTerm (ts + 1) coins.length) = coins := by
  by_cases h : coins.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h; subst hnil
    unfold gamma gamma' randTerm
    rw [DY.Bytes.rec_eq (concretizeRandom (sendGhostCore g ts pt [] addrBytes))
      (concretizeAll interp S (sendGhostCore g ts pt [] addrBytes))]; rfl
  · rw [gamma_randTerm_ne_zero _ _ _ (ts + 1) coins.length h]
    simp [sendGhostCore, setSendAddr, updateFreshAt]

private theorem parseUuidPairs_eq_cli : ∀ l : List Char,
    LibsignalBinary.Proofs.Cli.AddressParamDefs.parseUuidPairs l =
      DY.Libsignal.Composed.Refinement.Cli.parseUuidBytes.pairs
        (fun c => if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.parseUuidPairs
      DY.Libsignal.Composed.Refinement.Cli.parseUuidBytes.pairs
    rw [parseUuidPairs_eq_cli rest]
    rfl

private theorem parseUuidBytes_eq_cli (s : String) : LibsignalBinary.Proofs.Cli.AddressParamDefs.parseUuidBytes s =
      DY.Libsignal.Composed.Refinement.Cli.parseUuidBytes s :=
  parseUuidPairs_eq_cli (s.toList.filter (· != '-'))

theorem serializeAddresses_eq_cli (a b : Address) :
    serializeAddresses a b = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses a b := by
  unfold serializeAddresses DY.Libsignal.Composed.Refinement.Cli.serializeAddresses
    serializeAddress DY.Libsignal.Composed.Refinement.Cli.serializeAddress
  rw [parseUuidBytes_eq_cli, parseUuidBytes_eq_cli]

theorem serializeAddress_length_for {a : Address} (ha : ValidCliAddress a) : (serializeAddress a).length = 18 := by
  unfold serializeAddress
  simp [parseUuidBytes_length ha.1]

theorem serializeAddresses_length_for {aA aB : Address} (hpair : ValidAddressPair aA aB) :
    (serializeAddresses aA aB).length = 36 := by
  unfold serializeAddresses
  rw [List.length_append, serializeAddress_length_for hpair.1, serializeAddress_length_for hpair.2.1]

theorem encodeBytesField6_of_length_36 {addr : HwBytes} (hlen : addr.length = 36) : encodeBytesField 6 (some addr) =
      (if addr = [] then [] else encodeField 6 0 0 (.bytes addr)) := by
  have hne : addr ≠ [] := by intro h; subst h; cases hlen
  simp only [hne, ↓reduceIte]
  unfold encodeBytesField encodeField
  dsimp only
  rw [hlen]
  have hk : encodeKey 6 .lengthDelimited = paddedVarint (6 * 8 + 2) 0 := by
    rw [paddedVarint]; decide
  have hl : encodeVarint (BitVec.ofNat 64 36) = paddedVarint 36 0 := by
    rw [paddedVarint]; decide
  rw [hk, hl]

theorem serializeContent_pendingFor_eq_trWireBytes (rk : PublicKey)
    (counter previousCounter : BitVec 32) (ctext pqMsgBytes addr : HwBytes)
    (haddr : addr.length = 36) (hct : ctext.length < 2 ^ 64) (hpq : pqMsgBytes.length < 2 ^ 64) :
    serializeContent protoSignalCodec 4#8 rk counter previousCounter ctext pqMsgBytes (some addr) =
      trWireBytes addr canonicalVariation
        ⟨4, rk.bytes.toList, counter.toNat, previousCounter.toNat, ctext⟩ pqMsgBytes := by
  rw [serializeContent_some_addr_eq,
      serializeContent_tr_eq_encodeWith rk counter previousCounter ctext pqMsgBytes hct hpq,
      encodeBytesField6_of_length_36 haddr,
      trWireBytes_canonical]

theorem ctext_and_pq_length_lt_of_inner_lt_for (F : ShaCompress) (macKey : BitVec 256)
    (rk : PublicKey) (counter previousCounter : BitVec 32) (ctext pqMsgBytes : HwBytes)
    (localId remote : IdentityKey) (addr : Option HwBytes)
    (hmsg : (SignalMessage.new F protoSignalCodec 4#8 macKey addr
      rk counter previousCounter ctext localId remote pqMsgBytes).serialized.length < 2 ^ 64) :
    ctext.length < 2 ^ 64 ∧ pqMsgBytes.length < 2 ^ 64 := by
  dsimp only [SignalMessage.new] at hmsg
  cases addr with
  | none =>
    rw [List.length_append, serializeContent_eq_append_bytesField5, List.length_append] at hmsg
    have h1 : ctext.length ≤ (serializeContent protoSignalCodec 4#8 rk counter
          previousCounter ctext [] none).length := by
      dsimp [serializeContent, protoSignalCodec, CryptoVerification.LibsignalProtoCodec.encode, encodeBytesField]
      simp only [List.length_append]; omega
    have h2 : pqMsgBytes.length ≤ (bytesField 5 pqMsgBytes).length := by
      unfold bytesField lenField
      split_ifs with h <;> simp [h]; omega
    omega
  | some a =>
    rw [List.length_append, serializeContent_some_addr_eq, List.length_append,
        serializeContent_eq_append_bytesField5, List.length_append] at hmsg
    have h1 : ctext.length ≤ (serializeContent protoSignalCodec 4#8 rk counter
          previousCounter ctext [] none).length := by
      dsimp [serializeContent, protoSignalCodec, CryptoVerification.LibsignalProtoCodec.encode, encodeBytesField]
      simp only [List.length_append]; omega
    have h2 : pqMsgBytes.length ≤ (bytesField 5 pqMsgBytes).length := by
      unfold bytesField lenField
      split_ifs with h <;> simp [h]; omega
    omega

private theorem gamma_concat_ss (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (a b : DY.Bytes) :
    gamma interp S g (DY.Concat.concat a b) = gamma interp S g a ++ gamma interp S g b := by
  unfold gamma gamma'
  show ((({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack).rec (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)]
  rfl

private theorem gamma_trHonestWireMsg_ss (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes) :
    gamma interp S g (trHonestWireMsg rk c pc ct pq) =
      trWireBytes (g.addr (trHonestWireMsg rk c pc ct pq)) canonicalVariation
        ⟨4, gamma interp S g rk, c.toNat, pc.toNat, gamma interp S g ct⟩
        (gamma interp S g pq) := by
  unfold trHonestWireMsg gamma gamma'
  change (((⟨4, rk, c, pc, ct, pq, DY.TrWire.canonicalVariation⟩ :
    DY.TrWire.TrWireMsg.SubF DY.Bytes).pack).rec (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)]
  rfl

/-- General inner-`SignalMessage` concretization under `realOpaqueSem interp` for BOTH whisper
(`addrs = none`, `g' = sendGhost g ts pt coins`) and address-parametric pending-prekey
(`addrs = some (serializeAddresses aA aB)`, `g' = sendPendingGhostFor g ts pt coins aA aB`). -/
theorem innerMsg_serialized_eq_gamma_encMsg_real (interp : ExternInterpretation) (hmatch : RealPrimsMatchKg interp)
    (g' : Ghost) (ts : Nat) (pt coins : HwBytes) (st : TRState)
    (sc : SenderChain) (localId remote : IdentityKey) (previousCounter : BitVec 32)
    (addrs : Option HwBytes) (newPqState pqMsgBytes : HwBytes) (salt? : Salt) (hinit : SpqrInitA2BKdf st.spqr)
    (hpt_gam : gamma interp (realOpaqueSem interp) g' (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (realOpaqueSem interp) g' (randTerm (ts + 1) coins.length) = coins)
    (haddr_gam : g'.addr (encWire st coins.length ts) = addrs.getD [])
    (haddr_len : ∀ a, addrs = some a → a.length = 36)
    (hsend : realSpqrModel.send (gamma interp (realOpaqueSem interp) g' st.spqr) coins =
      some (newPqState, salt?, pqMsgBytes))
    (hidx : sc.chainKey.index = st.ns.toBitVec) (hpctr : previousCounter = st.pn.toBitVec)
    (hck : keyToBytes32 sc.chainKey.key = gamma interp (realOpaqueSem interp) g' st.cks)
    (hrk : sc.ratchetKey.publicKey.bytes.toList =
      gamma interp (realOpaqueSem interp) g' (DY.DiffieHellman.dhPk st.dhs))
    (hloc : localId.serialize = gamma interp (realOpaqueSem interp) g' st.myIk)
    (hrem : remote.serialize = gamma interp (realOpaqueSem interp) g' st.peerIk) (hinner_lt :
      let F := realCrypto.F
      let mk := (sc.chainKey.messageKeys F).generateKeys F salt?
      let ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv pt
      (SignalMessage.new F protoSignalCodec 4#8 mk.macKey addrs
        sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId remote
        pqMsgBytes).serialized.length < 2 ^ 64) :
    let S := realOpaqueSem interp
    let F := realCrypto.F
    let mk := (sc.chainKey.messageKeys F).generateKeys F salt?
    let ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv pt
    let coinsTerm := randTerm (ts + 1) coins.length
    gamma interp S g' (DY.Spqr.spqrSend st.spqr coinsTerm).1 = newPqState ∧
    gamma interp S g' (kdfCk st.cks).1 = chainHmac F sc.chainKey.key chainKeySeed ∧
    (SignalMessage.new F protoSignalCodec 4#8 mk.macKey addrs
      sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId remote
      pqMsgBytes).serialized = gamma interp S g' (encMsg st coins.length ts) := by
  dsimp only
  set S := realOpaqueSem interp
  set F := realCrypto.F
  have hF : F = sha256CompressFunction interp := hmatch.1
  set coinsTerm := randTerm (ts + 1) coins.length
  have hsend_gam : realSpqrModel.send (gamma interp S g' st.spqr)
      (gamma interp S g' coinsTerm) = some (newPqState, salt?, pqMsgBytes) := by
    rw [hcoins_gam]; exact hsend
  obtain ⟨hspqr1, hspqr2, hspqr3⟩ := gamma_spqrSend_realOpaqueSem interp g' st.spqr coinsTerm
    (spqrInitA2B32Kg_of_kdf interp S g' hinit) hsend_gam
  have hstep : gamma interp S g' (kdfCk st.cks).1 = chainHmac F sc.chainKey.key chainKeySeed := by
    rw [gamma_kdfCk_fst_tr, ← hck, hF]; rfl
  refine ⟨hspqr1, hstep, ?_⟩
  set seed := (kdfCk st.cks).2
  set pqSalt := (DY.Spqr.spqrSend st.spqr coinsTerm).2.1
  set pqTerm := (DY.Spqr.spqrSend st.spqr coinsTerm).2.2
  set keys := trMsgKeys pqSalt seed
  set mk := (sc.chainKey.messageKeys F).generateKeys F salt?
  set ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv pt
  obtain ⟨hct_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt_for F mk.macKey
    sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsgBytes localId remote addrs
    hinner_lt
  have hseed : (sc.chainKey.messageKeys F).seed = gamma interp S g' seed := by
    rw [gamma_kdfCk_snd_tr, ← hck, hF]; rfl
  have hmkg : sc.chainKey.messageKeys F = ⟨gamma interp S g' seed, sc.chainKey.index⟩ := by
    cases hmk : sc.chainKey.messageKeys F
    have hs : (sc.chainKey.messageKeys F).seed = gamma interp S g' seed := hseed
    have hc : (sc.chainKey.messageKeys F).counter = sc.chainKey.index := rfl
    rw [hmk] at hs hc; subst hs hc; rfl
  have hgen := gamma_trMsgKeys_eq_generateKeys interp S g' pqSalt seed sc.chainKey.index salt? hspqr2
  dsimp only at hgen
  have hmk_c : keyToBytes32 mk.cipherKey = gamma interp S g' keys.cipherKey := by
    dsimp only [mk]; rw [hmkg, hF]; exact hgen.1
  have hmk_m : keyToBytes32 mk.macKey = gamma interp S g' keys.macKey := by
    dsimp only [mk]; rw [hmkg, hF]; exact hgen.2.1
  have hmk_iv : blockToBytesLE mk.iv = (gamma interp S g' keys.iv).take 16 := by
    dsimp only [mk]; rw [hmkg, hF]; exact hgen.2.2.1
  have hct_gam : ctext = gamma interp S g' (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32)) := by
    dsimp only [ctext]
    rw [realCrypto_aesCbcEncrypt_eq interp hmatch, ← hpt_gam, hmk_c, hmk_iv, gamma_symEnc_tr]
  have hwire_def : encWire st coins.length ts = trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
        (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32)) pqTerm := rfl
  have hwire_gam : serializeContent protoSignalCodec 4#8
      sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsgBytes addrs =
      gamma interp S g' (encWire st coins.length ts) := by
    cases addrs with
    | none =>
      rw [serializeContent_tr_eq_encodeWith _ _ _ _ _ hct_lt hpq_lt, hwire_def,
          gamma_trHonestWireMsg_ss, ← hwire_def, haddr_gam, Option.getD_none,
          trWireBytes_canonical, hrk, hidx, hpctr, hct_gam, hspqr3]
      simp
    | some a =>
      have ha36 := haddr_len a rfl
      rw [serializeContent_pendingFor_eq_trWireBytes _ _ _ _ _ a ha36 hct_lt hpq_lt, hwire_def,
          gamma_trHonestWireMsg_ss, ← hwire_def, haddr_gam, Option.getD_some,
          hrk, hidx, hpctr, hct_gam, hspqr3]
      rfl
  have hmac_gam := gamma_computeMac_tr interp S g' keys.macKey st.myIk st.peerIk
    (encWire st coins.length ts) localId remote mk.macKey hmk_m hloc hrem _ hwire_gam
  dsimp only [SignalMessage.new, encMsg, encMac]
  rw [gamma_concat_ss interp S g' _ _, ← hwire_gam, hF, ← hmac_gam]

private theorem paddedVarint_zero_len_aux_kg : ∀ (k n : Nat), n < 128 ^ (k + 1) → (paddedVarint n 0).length ≤ k + 1
  | 0, n, h => by
    have h' : n < 128 := by simpa using h
    rw [paddedVarint]; simp [h']
  | k + 1, n, h => by
    rw [paddedVarint]
    by_cases h' : n < 128
    · simp [h']
    · have ih := paddedVarint_zero_len_aux_kg k (n / 128)
        (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h; exact h)
      simp only [h', false_and, ↓reduceIte, List.length_cons]
      omega

private theorem paddedVarint_zero_len_le_kg (n : Nat) (h : n < 2 ^ 64) : (paddedVarint n 0).length ≤ 10 :=
  paddedVarint_zero_len_aux_kg 9 n (lt_of_lt_of_le h (by decide))

private theorem fieldWF_bytes_kg (t : Nat) (b : HwBytes) (h1 : 1 ≤ t) (h2 : t < 2 ^ 20)
    (ht : t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6) (hb : b.length < 2 ^ 64) :
    DY.Libsignal.Refinement.FieldWF t 0 0 (.bytes b) where
  tag_pos := h1
  tag_lt := lt_of_lt_of_le h2 (by decide)
  key_len := paddedVarint_zero_len_le_kg _
    (by show t * 8 + 2 < 2 ^ 64; rcases ht with rfl | rfl | rfl | rfl <;> decide)
  head_lt := hb
  head_len := paddedVarint_zero_len_le_kg _ hb
  wireType := by simp only [DY.Libsignal.Refinement.WireTypeOk]; omega

private theorem fieldWF_varint_kg (t n : Nat) (ht : t = 2 ∨ t = 3) (hn : n < 2 ^ 64) :
    DY.Libsignal.Refinement.FieldWF t 0 0 (.varint n) where
  tag_pos := by omega
  tag_lt := by rcases ht with rfl | rfl <;> decide
  key_len := paddedVarint_zero_len_le_kg _ (by show t * 8 + 0 < 2 ^ 64; rcases ht with rfl | rfl <;> decide)
  head_lt := hn
  head_len := paddedVarint_zero_len_le_kg _ hn
  wireType := by simp only [DY.Libsignal.Refinement.WireTypeOk]; omega

private def honestExtras_kg (addr pq : HwBytes) : List FieldItem :=
  (if pq = [] then [] else [.extra 5 (.bytes pq) 0 0]) ++ (if addr = [] then [] else [.extra 6 (.bytes addr) 0 0])

private def honestVar_kg (addr pq : HwBytes) : EncodingVariation :=
  ⟨4, [], 0, 0, [.known 1 0 0, .known 2 0 0, .known 3 0 0, .known 4 0 0] ++ honestExtras_kg addr pq⟩

private theorem trWireBytes_honestVar_kg (addr pq : HwBytes) (f : WireFields) :
    trWireBytes addr canonicalVariation f pq = encodeWith (honestVar_kg addr pq) f := by
  rw [trWireBytes_canonical]
  by_cases hpq : pq = [] <;> by_cases ha : addr = [] <;>
    simp [encodeWith, honestVar_kg, honestExtras_kg, canonicalVariation,
      DY.TrWire.FieldItem.encode, DY.Libsignal.Refinement.knownValue?, hpq, ha]

private theorem honestWF_honestVar_kg (addr pq : HwBytes) (f : WireFields) (hv : f.version = 4)
    (hrk : f.ratchetKey.length = 32) (hc : f.counter < 2 ^ 32) (hpc : f.previousCounter < 2 ^ 32)
    (hct : f.ciphertext.length < 2 ^ 64) (hpq : pq.length < 2 ^ 64) (ha : addr.length < 2 ^ 64) :
    HonestWF (honestVar_kg addr pq) f where
  version := by omega
  ratchetKey := hrk
  counter := hc
  previousCounter := hpc
  items := by
    intro it hit
    have hk : ∀ it ∈ honestExtras_kg addr pq, it = .extra 5 (.bytes pq) 0 0 ∨ it = .extra 6 (.bytes addr) 0 0 := by
      intro it h; unfold honestExtras_kg at h; split at h <;> split at h <;> simp_all
    simp only [honestVar_kg, List.cons_append, List.mem_cons, List.nil_append] at hit
    rcases hit with rfl | rfl | rfl | rfl | hit
    · refine ⟨_, rfl, fieldWF_bytes_kg 1 _ (by omega) (by decide) (by omega) ?_⟩
      simp [honestVar_kg, hrk]
    · refine ⟨_, rfl, fieldWF_varint_kg 2 _ (by omega) ?_⟩
      simp only [honestVar_kg, Nat.reducePow, Nat.mul_zero, Nat.add_zero] at hc ⊢; omega
    · refine ⟨_, rfl, fieldWF_varint_kg 3 _ (by omega) ?_⟩
      simp only [honestVar_kg, Nat.reducePow, Nat.mul_zero, Nat.add_zero] at hpc ⊢; omega
    · exact ⟨_, rfl, fieldWF_bytes_kg 4 _ (by omega) (by decide) (by omega) hct⟩
    · rcases hk it hit with rfl | rfl
      · exact fieldWF_bytes_kg 5 _ (by omega) (by decide) (by omega) hpq
      · exact fieldWF_bytes_kg 6 _ (by decide) (by decide) (by omega) ha
  lastRatchetKey := ⟨0, 0, by
    by_cases h1 : pq = [] <;> by_cases h2 : addr = [] <;>
      simp [lastWithTag, honestVar_kg, honestExtras_kg, DY.TrWire.FieldItem.tag, h1, h2]⟩
  lastCounter := ⟨0, 0, by
    by_cases h1 : pq = [] <;> by_cases h2 : addr = [] <;>
      simp [lastWithTag, honestVar_kg, honestExtras_kg, DY.TrWire.FieldItem.tag, h1, h2]⟩
  lastPreviousCounter := .inl ⟨0, 0, by
    by_cases h1 : pq = [] <;> by_cases h2 : addr = [] <;>
      simp [lastWithTag, honestVar_kg, honestExtras_kg, DY.TrWire.FieldItem.tag, h1, h2]⟩
  lastCiphertext := ⟨0, 0, by
    by_cases h1 : pq = [] <;> by_cases h2 : addr = [] <;>
      simp [lastWithTag, honestVar_kg, honestExtras_kg, DY.TrWire.FieldItem.tag, h1, h2]⟩

/-- General `sentBodyKg` extraction for an address-parametric pending `PreKeySignalMessage` wire. -/
theorem sentBodyKg_pending_wire_for (F : ShaCompress) (regId : BitVec 32)
    (preKeyId : Option (BitVec 32)) (spkId kpkId : BitVec 32) (ct addr : HwBytes)
    (baseKey : PublicKey) (localId remote : IdentityKey) (macKey : BitVec 256)
    (rk : PublicKey) (counter prevCounter : BitVec 32) (ctext pqMsgBytes : HwBytes) (haddr : addr.length = 36)
    (hw_lt : (wirePrekeyTag :: (PreKeySignalMessage.new 4#8 regId preKeyId spkId
      (some ⟨kpkId, kyberKey ct⟩) baseKey localId
      (SignalMessage.new F protoSignalCodec 4#8 macKey (some addr)
        rk counter prevCounter ctext localId remote pqMsgBytes)).serialized).length < 2 ^ 64) :
    sentBodyKg (wirePrekeyTag :: (PreKeySignalMessage.new 4#8 regId preKeyId spkId
      (some ⟨kpkId, kyberKey ct⟩) baseKey localId
      (SignalMessage.new F protoSignalCodec 4#8 macKey (some addr)
        rk counter prevCounter ctext localId remote pqMsgBytes)).serialized) =
      some (SignalMessage.new F protoSignalCodec 4#8 macKey (some addr)
        rk counter prevCounter ctext localId remote pqMsgBytes).serialized := by
  set innerMsg := SignalMessage.new F protoSignalCodec 4#8 macKey (some addr)
    rk counter prevCounter ctext localId remote pqMsgBytes
  obtain ⟨hct_lt, hinner_lt⟩ := psm_field_lengths_lt_of_wire_lt regId preKeyId spkId kpkId
    (kyberKey ct) baseKey localId innerMsg hw_lt
  obtain ⟨hctext_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt_for F macKey rk counter prevCounter
    ctext pqMsgBytes localId remote (some addr) hinner_lt
  have hwire_eq := preKeySignalMessage_serialized_eq_preKeyWire regId preKeyId spkId kpkId
    baseKey.bytes.toList ct baseKey localId (ecKey localId.publicKey.bytes.toList)
    innerMsg rfl rfl hct_lt hinner_lt
  have hcontent_eq : serializeContent protoSignalCodec 4#8 rk counter prevCounter ctext pqMsgBytes (some addr) =
      encodeWith (honestVar_kg addr pqMsgBytes) ⟨4, rk.bytes.toList, counter.toNat, prevCounter.toNat, ctext⟩ := by
    rw [serializeContent_pendingFor_eq_trWireBytes rk counter prevCounter ctext pqMsgBytes addr
        haddr hctext_lt hpq_lt, trWireBytes_honestVar_kg]
  let mac := computeMac F localId remote macKey (serializeContent protoSignalCodec 4#8 rk counter prevCounter
      ctext pqMsgBytes (some addr))
  have hser_eq : innerMsg.serialized = encodeWith (honestVar_kg addr pqMsgBytes)
        ⟨4, rk.bytes.toList, counter.toNat, prevCounter.toNat, ctext⟩ ++ mac :=
    congrArg (· ++ mac) hcontent_eq
  have hmac_len : mac.length = macLength := by
    unfold mac computeMac CryptoGames.HMAC.hmacSha256Trunc8 macLength
    simp [CryptoGames.HMAC.hmacWith]
  obtain ⟨m_in, htry, -⟩ := tryFrom_encodeWith (honestVar_kg addr pqMsgBytes)
    ⟨4, rk.bytes.toList, counter.toNat, prevCounter.toNat, ctext⟩ _ hmac_len
    (honestWF_honestVar_kg addr pqMsgBytes _ rfl rk.bytes.toList_length
      counter.isLt prevCounter.isLt hctext_lt hpq_lt (by omega))
  rw [← hser_eq] at htry
  have hik_parses : DY.Libsignal.PQXDH.Refinement.ecKeyParses (ecKey localId.publicKey.bytes.toList) = true :=
    Symbolic.Swarm.CREF.TR.SrHonestVer.ecKeyParses_ecKey_of_32 localId.publicKey.bytes.toList_length
  have hik_len : (ecKey localId.publicKey.bytes.toList).length = 33 := by
    simp [ecKey, localId.publicKey.bytes.toList_length]
  have hbk_len : baseKey.bytes.toList.length = 32 := baseKey.bytes.toList_length
  have hct_len : ct.length + 1 < 2 ^ 64 := by
    simpa [kyberKey] using hct_lt
  have hsb := Symbolic.Swarm.CREF.TR.SrHonestVer.sentBody_preKeyWire (preKeyId := preKeyId)
    (spkId := spkId) (kpkId := kpkId) (regId := regId) (ik := ecKey localId.publicKey.bytes.toList)
    (ek := baseKey.bytes.toList) (ct := ct) (by omega) (by omega) hik_parses (by omega) hct_len hinner_lt htry
  rw [hwire_eq]
  exact hsb

theorem sentBodyKg_whisper_wire (body : HwBytes) : sentBodyKg (wireWhisperTag :: body) = some body := rfl

/-! ## 3. `Step.messageEncrypt` Trace, `stepView`, `ModelRunWFN`, Ghost Invariance, & `RunMatchesKeygen` -/

private abbrev stepIn_preCond_of_ss := @Symbolic.Proofs.Keygen.SlotEnv.stepIn_preCond_of
private abbrev stepIn_next_ss := @Symbolic.Proofs.Keygen.SlotEnv.stepIn_next
private abbrev stepIn_ok_ss := @Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok

private theorem stepIn_next_enc (me : Participant) (stateIdx coinsLen pqIdx : Nat) (tr : ExecTrace) :
    (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val := by
  have h := stepIn_next_ss DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make] at h
  exact h

private theorem stepIn_ok_enc (me : Participant) (stateIdx coinsLen pqIdx : Nat) (tr : ExecTrace) :
    (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr).1.isSome := by
  have h := stepIn_ok_ss DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make] at h
  exact h

theorem step_messageEncrypt_preCond (me : Participant) (stateIdx coinsLen pqIdx : Nat)
    (tr : ExecTrace) (hcur : isCurrentSnapshot tr stateIdx = true) :
    (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr :=
  stepIn_preCond_of_ss DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr hcur

theorem step_messageEncrypt_localOk (me : Participant) (stateIdx coinsLen : Nat) (tr : ExecTrace)
    (hc : coinsLen = 0 ∨ coinsLen = 32 ∨ coinsLen = 64) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).LocalOk tr :=
  ⟨hc, Or.inl rfl⟩

theorem step_messageEncrypt_next_eq_encTr {me : Participant} {stateIdx coinsLen : Nat} {tr : ExecTrace} {st : TRState}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st) (hns : st.ns ≠ u32Max) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).next tr = encTr tr me stateIdx coinsLen st := by
  rw [stepIn_next_enc, ← Symbolic.Swarm.CREF.SendWire.run_bind_pure_val]
  exact Symbolic.Swarm.CREF.SendWire.encrypt_next_of_some hst hns

private theorem runs_getLocalState_ss {me : Participant} {stH : Nat} {tr : ExecTrace} {st : TRState}
    (h : ((getLocalState me stH : Traceful TRState).run tr).1 = some st) :
    Runs (getLocalState me stH : Traceful TRState) tr st tr :=
  ⟨h, Symbolic.Swarm.CREF.SendWire.getLocalState_run_eq_self me stH tr⟩

private theorem runs_receiveMessage_ss {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some ⟨b⟩) :
    Runs (DY.Network.receiveMessage i : Traceful DY.Bytes) tr b tr := by
  unfold Runs
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1]
  rw [DY.Traceful.run_bind, DY.Traceful.run_mk, h]; dsimp only
  rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩

private theorem runs_logEventTR_ss (tr : ExecTrace) (ev : TREvent) :
    Runs (DY.ProtocolEvent.logEvent ev : Traceful Unit) tr () (tr.append (⟨ev⟩ : TREntry)) := by
  unfold Runs
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk]
  dsimp only
  rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩

private theorem runs_storeLocalStateTR_ss (tr : ExecTrace) (me : Participant) (st : TRState) :
    Runs (DY.PersistentLocalState.storeLocalState me st : Traceful Nat) tr tr.length
      (tr.append (⟨⟨me, st⟩⟩ : Symbolic.Swarm.CREF.SendWire.StEntry)) := by
  unfold Runs
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact ⟨rfl, rfl⟩

theorem step_messageEncrypt_ok {me : Participant} {stateIdx coinsLen : Nat} {tr : ExecTrace} {st : TRState}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st) (hns : st.ns ≠ u32Max) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).ok tr = true := by
  rw [stepIn_ok_enc]
  have hkey : ((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
      (⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ : DY.Network.ExecEntryT)).at?
      (tr.length + 2) : Option DY.Network.ExecEntryT) =
      some ⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :=
    at?_append_eq_some _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  have hlen1 : (tr.append (⟨32⟩ : DY.Random.ExecEntryT)).length = tr.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hruns : Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr
      (tr.length + 6) (encTr tr me stateIdx coinsLen st) := by
    unfold DY.Libsignal.TripleRatchet.messageEncrypt encTr encSt encMsg encMac encWire; dsimp only
    refine Symbolic.Swarm.CREF.TR.Runs.bind (runs_getLocalState_ss hst) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (Symbolic.Swarm.CREF.TR.Runs.guard _ hns) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (Symbolic.Swarm.CREF.TR.Runs.genRand _ _) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind
      (by simpa only [hlen1, DY.Trace.append_eq_1] using
        Symbolic.Swarm.CREF.TR.Runs.genRand (tr.append (⟨32⟩ : DY.Random.ExecEntryT)) coinsLen) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (sendMessage _ _) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind
      (by simpa only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] using runs_receiveMessage_ss hkey) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (runs_logEventTR_ss _ _) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (Symbolic.Swarm.CREF.TR.Runs.bind (runs_logEventTR_ss _ _)
        (runs_storeLocalStateTR_ss _ _ _)) ?_
    have hlast := sendMessage
      ((((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
        (⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ : DY.Network.ExecEntryT)).append
        (⟨DY.Libsignal.TripleRatchet.TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
          (randTerm tr.length 32)⟩ : TREntry)).append
        (⟨DY.Libsignal.TripleRatchet.TREvent.MessageKey (st.sessionInfo me) .sender
          (kdfCk st.cks).2 (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1
          st.ns st.rIdx stateIdx⟩ : TREntry)).append
        (⟨⟨me, encSt st coinsLen tr.length⟩⟩ : Symbolic.Swarm.CREF.SendWire.StEntry))
      (encMsg st coinsLen tr.length)
    unfold encSt encMsg encMac encWire at hlast
    simpa only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] using hlast
  rw [hruns.1]; rfl

theorem lastSent_encTr (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat) (st : TRState) :
    lastSent tr (encTr tr me stateIdx coinsLen st) = some (encMsg st coinsLen tr.length) := by
  have hlt : tr.length < (encTr tr me stateIdx coinsLen st).length := by
    rw [encTr_length]; omega
  have hsub : (encTr tr me stateIdx coinsLen st).length - 1 = tr.length + 6 := by
    rw [encTr_length]; omega
  have hm : ((encTr tr me stateIdx coinsLen st).at? (tr.length + 6) : Option DY.Network.ExecEntryT) =
      some ⟨encMsg st coinsLen tr.length⟩ := by
    unfold encTr
    exact at?_append_eq_some _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  unfold lastSent
  simp only [hlt, ↓reduceIte, hsub, DY.Trace.getMessageSentAt_eq_1, hm]

theorem encDraws_newRandoms_encTr_zero (tr : ExecTrace) (me : Participant) (stateIdx : Nat) (st : TRState) :
    encDraws (newRandoms tr (encTr tr me stateIdx 0 st)) = [⟨.pt, [randTerm tr.length 32], .single, none⟩] := by
  rw [newRandoms_encTr]; rfl

theorem encDraws_newRandoms_encTr_ne_zero (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) (hc : coinsLen ≠ 0) :
    encDraws (newRandoms tr (encTr tr me stateIdx coinsLen st)) = [⟨.pt, [randTerm tr.length 32], .single, none⟩,
       ⟨.rng, [randTerm (tr.length + 1) coinsLen], .single, none⟩] := by
  rw [newRandoms_encTr]
  simp [encDraws, hc, DY.Libsignal.Composed.Refinement.rngEntry]

theorem stepView_messageEncrypt_whisper {me : Participant} {stateIdx coinsLen : Nat} {tr : ExecTrace} {st : TRState}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st) (hns : st.ns ≠ u32Max)
    (hpend : pendingPreKey tr stateIdx = none) :
    stepView (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr false =
      ⟨.pt, [randTerm tr.length 32], .single, none⟩ :: ((if coinsLen = 0 then []
          else [⟨.rng, [randTerm (tr.length + 1) coinsLen], .single, none⟩]) ++
         [⟨.send, [encMsg st coinsLen tr.length], .whisper, none⟩]) := by
  unfold stepView
  rw [step_messageEncrypt_next_eq_encTr hst hns, step_messageEncrypt_ok hst hns]
  dsimp only
  rw [exposures_encTr]
  simp only [↓reduceIte, List.append_nil]
  have hsend : encSendEntry tr (encTr tr me stateIdx coinsLen st) stateIdx false =
      [⟨.send, [encMsg st coinsLen tr.length], .whisper, none⟩] := by
    unfold encSendEntry
    rw [lastSent_encTr, hpend]
  rw [hsend]
  by_cases hc : coinsLen = 0
  · subst hc
    rw [encDraws_newRandoms_encTr_zero]
    simp
  · rw [encDraws_newRandoms_encTr_ne_zero _ _ _ _ _ hc]
    simp [hc]

theorem stepView_messageEncrypt_pending {me : Participant} {stateIdx coinsLen : Nat}
    {tr : ExecTrace} {st : TRState} {ek ct : DY.Bytes}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st) (hns : st.ns ≠ u32Max)
    (hpend : pendingPreKey tr stateIdx = some (ek, ct)) :
    stepView (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr true =
      ⟨.pt, [randTerm tr.length 32], .single, none⟩ :: ((if coinsLen = 0 then []
          else [⟨.rng, [randTerm (tr.length + 1) coinsLen], .single, none⟩]) ++
         [⟨.send, [ek, ct, encMsg st coinsLen tr.length], .preKeySend, none⟩]) := by
  unfold stepView
  rw [step_messageEncrypt_next_eq_encTr hst hns, step_messageEncrypt_ok hst hns]
  dsimp only
  rw [exposures_encTr]
  simp only [↓reduceIte, List.append_nil]
  have hsend : encSendEntry tr (encTr tr me stateIdx coinsLen st) stateIdx true =
      [⟨.send, [ek, ct, encMsg st coinsLen tr.length], .preKeySend, none⟩] := by
    unfold encSendEntry
    rw [lastSent_encTr, hpend]
  rw [hsend]
  by_cases hc : coinsLen = 0
  · subst hc
    rw [encDraws_newRandoms_encTr_zero]
    simp
  · rw [encDraws_newRandoms_encTr_ne_zero _ _ _ _ _ hc]
    simp [hc]

/-! ### `StepsStateFaithfulN` and `ModelRunWFN` preservation for state-loading steps -/

private abbrev stepsWF_append_iff_ss := @Symbolic.Proofs.Keygen.SlotEnv.stepsWF_append_iff

theorem stepsStateFaithfulN_snoc_of_isCurrentSnapshot {ks : KeygenSetup} {ss : List Step} {s : Step}
    (hsf : StepsStateFaithfulN ks ss) (hcur : ∀ p k b, s.stateLoad? = some (p, k, b) →
      isCurrentSnapshot (runTraceN ks ss) k = true) :
    StepsStateFaithfulN ks (ss ++ [s]) := by
  intro i j si sj p k b hij hi hj hli hok hlj
  by_cases hjlt : j < ss.length
  · have hilt : i < ss.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    exact hsf i j si sj p k b hij hi hj hli hok hlj
  · have hjeq : j = ss.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simp only [List.length_append, List.length_singleton] at this; omega
    subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hj
    injection hj with hsj; subst hsj
    have hilt : i < ss.length := hij
    rw [List.getElem?_append_left hilt] at hi; rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    have hsplit : ss = ss.take i ++ si :: ss.drop (i + 1) := by
      have hdrop : ss.drop i = si :: ss.drop (i + 1) :=
        (List.getElem?_eq_some_iff.mp hi).2 ▸ List.drop_eq_getElem_cons hilt
      rw [← hdrop, List.take_append_drop]
    have hle : si.next (runTraceN ks (ss.take i)) ≤ runTraceN ks ss := by
      have htr : runTraceN ks ss = runSteps (ss.drop (i + 1)) (si.next (runTraceN ks (ss.take i))) := by
        conv_lhs => rw [hsplit]
        unfold runTraceN; rw [runSteps_append]; rfl
      rw [htr]; exact runSteps_le _ _
    have hfalse := Symbolic.Proofs.DyWP.StepWP.not_isCurrentSnapshot_of_step_stateLoad_true hli hok hle
    rw [hcur p k b hlj] at hfalse; cases hfalse

theorem modelRunWFN_snoc_messageEncrypt {ks : KeygenSetup} {ss : List Step}
    {me : Participant} {stateIdx coinsLen : Nat} (hm : ModelRunWFN ks ss)
    (hc : coinsLen = 0 ∨ coinsLen = 32 ∨ coinsLen = 64) (hcur : isCurrentSnapshot (runTraceN ks ss) stateIdx = true) :
    ModelRunWFN ks (ss ++ [.messageEncrypt me stateIdx coinsLen ((runTraceN ks ss).length + 2)]) :=
  ⟨hm.1, hm.2.1, (stepsWF_append_iff_ss ss [_] (setupTraceN ks)).mpr
     ⟨hm.2.2.1, step_messageEncrypt_preCond me stateIdx coinsLen _ _ hcur,
       step_messageEncrypt_localOk me stateIdx coinsLen _ hc, trivial⟩,
   stepsStateFaithfulN_snoc_of_isCurrentSnapshot hm.2.2.2 fun p k b hl => by
     simp only [Step.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hl
     rw [← hl.2.1]; exact hcur⟩

/-! ### Shared `DyWP` bridges (`TraceWP`, `FsBootEnv`, `GhostFrame`) -/

private abbrev GammaAgreeLt := Symbolic.Proofs.DyWP.GhostFrame.GammaAgreeLt
private abbrev matchesEventsAtKeygen_snoc_run1 := @Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_snoc_run1
private abbrev matchesEventsAtKeygen_congr_of_stampsLt := @Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_congr_of_stampsLt
private abbrev readCollisionKeygen_congr_of_gammaAgree := @Symbolic.Proofs.DyWP.GhostFrame.readCollisionKeygen_congr_of_gammaAgree
private theorem visStampsLt_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hReach : tr.Reachable reachability) (hwf : DY.Libsignal.Composed.Refinement.StepsWF ss tr)
    {ts : Nat} (hlen : (runSteps ss tr).length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps ss tr)) :
    ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v :=
  Symbolic.Proofs.DyWP.GhostFrame.visStampsLt_of_matchesEventsAtKeygen hlen htr hReach hwf (DY.Trace.le_refl _) hm
private abbrev stepsWF_append_iff_kg := @stepsWF_append_iff_ss
private abbrev lt_of_stampsLt_randTerm_kg := @Symbolic.Proofs.DyWP.GhostFrame.lt_of_stampsLt_randTerm
private abbrev reachablePqxdhSessionWithAddrs_of_for_snd := @Symbolic.Proofs.DyWP.FsBootEnv.reachablePqxdhSessionWithAddrs_of_for
private abbrev textBytes_validCliAddress_length_le_fileCapBytes_snd := @Symbolic.Proofs.DyWP.FsBootEnv.textBytes_validCliAddress_le_fileCap
private abbrev addrOfParty_eq_addrOfPair_snd := @Symbolic.Proofs.DyWP.FsBootEnv.addrOfParty_eq_addrOfPair
private abbrev peerId_eq_of_trusts_snd := @Symbolic.Proofs.DyWP.FsBootEnv.peerId_eq_of_trusts
private abbrev mem_availableStatesKeygen_of_getLocalState_snd := @Symbolic.Proofs.DyWP.TraceWP.mem_availableStatesKeygen_of_getLocalState
private abbrev runSteps_reachable_snd := @Symbolic.Proofs.DyWP.TraceWP.runSteps_reachable

private theorem not_readCollisionKeygen_snoc_messageEncrypt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g' : Ghost} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    {me : Participant} {stateIdx coinsLen pqIdx : Nat} {ev : RunEvent}
    (hm : MatchesEventsKeygen interp kemKeyGen ks S g' (setupTraceN ks) ss evs vis)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g'
      (ss ++ [.messageEncrypt me stateIdx coinsLen pqIdx]) (evs ++ [.run ev]) := by
  simpa using Symbolic.Proofs.DyWP.GhostFrame.not_readCollisionKeygen_snoc_run1
    (pre := []) (m := .messageEncrypt me stateIdx coinsLen pqIdx)
    hm hnrc (fun _ h => nomatch h) (by intro h; cases h) (fun h => h)

private theorem gamma'_sendGhostCore_of_stampsLt (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins addrBytes : HwBytes)
    (b : DY.Bytes) (h : StampsLt interp S g ts b) :
    gamma' interp S (sendGhostCore g ts pt coins addrBytes) b = gamma' interp S g b := by
  let g₁ : Ghost := { g with σ := updateFreshAt g.σ ts 32 pt }
  let g₂ : Ghost := { g₁ with σ := updateFreshAt g₁.σ (ts + 1) coins.length coins }
  have h1 : gamma' interp S g₁ b = gamma' interp S g b := gamma'_updateFreshAt_of_stampsLt interp S g ts 32 pt b h
  have h2 : gamma' interp S g₂ b = gamma' interp S g₁ b :=
    gamma'_updateFreshAt_of_stampsLt interp S g₁ (ts + 1) coins.length coins b fun sub sh v r hm hv => by
      have := h sub sh v r (h1 ▸ hm) hv; omega
  have h3 : gamma' interp S (setSendAddr g₂ ts addrBytes) b = gamma' interp S g₂ b :=
    gamma'_setSendAddr_of_stampsLt interp S g₂ ts addrBytes b fun sub sh v r hm hv =>
      h sub sh v r (h1 ▸ h2 ▸ hm) hv
  exact h3.trans (h2.trans h1)

private theorem gamma_sendGhostCore_of_stampsLt (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins addrBytes : HwBytes)
    (b : DY.Bytes) (h : StampsLt interp S g ts b) :
    gamma interp S (sendGhostCore g ts pt coins addrBytes) b = gamma interp S g b :=
  congrArg _ (gamma'_sendGhostCore_of_stampsLt interp S g ts pt coins addrBytes b h)

private theorem ghostAndSemMatchKeygenSetup_sendGhostCore {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {pt coins addrBytes : HwBytes} (h : GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g)
    (hts : ∀ p ∈ setupRandomsAtN ks, p.1 < ts) :
    GhostAndSemMatchKeygenSetup interp kemKeyGen ks S (sendGhostCore g ts pt coins addrBytes) := by
  refine ⟨fun p hp => ?_, h.2⟩
  have hlt := hts p hp
  simpa [sendGhostCore, setSendAddr, updateFreshAt, show p.1 ≠ ts by omega, show p.1 ≠ ts + 1 by omega] using h.1 p hp

private theorem ghostWFKeygen_sendGhostCore {ks : KeygenSetup} {g : Ghost} {vis : List VisEntry}
    {ts : Nat} {pt coins addrBytes : HwBytes} {st : TRState}
    {sendTerms : List DY.Bytes} {sendLayout : DY.Libsignal.Composed.Refinement.VisByteLayout}
    (hg : GhostWFKeygen ks g vis) (hvis_lt : ∀ v ∈ vis, ∀ i n, n ≠ 0 → randTerm i n ∈ v.terms → i < ts)
    (hvis_nf : ∀ v ∈ vis, v.kind = .send → (v.layout = .preKeySend → ∀ ek ct msg pm, v.terms = [ek, ct, msg] →
        parseTrSignalMsg msg = some pm → isFreshSendWire ts pm.wire = false) ∧
      (v.layout = .whisper → ∀ msg pm, v.terms = [msg] →
        parseTrSignalMsg msg = some pm → isFreshSendWire ts pm.wire = false))
    (hparse_enc : ∀ pm, parseTrSignalMsg (encMsg st coins.length ts) = some pm → pm.wire = encWire st coins.length ts)
    (haddr_ok : addrBytes = [] ∨ addrBytes = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr)
    (hsend_ok : (sendLayout = .preKeySend → ∀ ek ct msg, sendTerms = [ek, ct, msg] →
        msg = encMsg st coins.length ts ∧ addrBytes = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr) ∧
      (sendLayout = .whisper → ∀ msg, sendTerms = [msg] → msg = encMsg st coins.length ts ∧ addrBytes = [])) :
    let v_new : List VisEntry :=
      ⟨.pt, [randTerm ts 32], .single, none⟩ :: ((if coins.length = 0 then []
          else [⟨.rng, [randTerm (ts + 1) coins.length], .single, none⟩]) ++
         [⟨.send, sendTerms, sendLayout, none⟩])
    GhostWFKeygen ks (sendGhostCore g ts pt coins addrBytes) (vis ++ v_new) := by
  intro v_new
  refine ⟨?_, ?_, ?_⟩
  · intro v hv hvk i n hn hmem
    rcases List.mem_append.mp hv with hv_old | hv_new
    · have hilt := hvis_lt v hv_old i n hn hmem
      simpa [sendGhostCore, setSendAddr, updateFreshAt, show i ≠ ts by omega, show i ≠ ts + 1 by omega] using
        hg.1 v hv_old hvk i n hn hmem
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_rng | hv_snd
        · split_ifs at hv_rng with hc
          · cases hv_rng
          · rcases List.mem_singleton.mp hv_rng with rfl
            simp only [List.mem_singleton] at hmem
            have hv' := congrArg (fun b => b.view? DY.Random.Random) hmem
            unfold randTerm at hv'
            rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv'
            injection hv' with hv''
            have h1 : i = ts + 1 := congrArg DY.Random.Random.timestamp hv''
            have h2 : n = coins.length := congrArg DY.Random.Random.size hv''
            subst h1; subst h2; simp [sendGhostCore, setSendAddr, updateFreshAt]
        · rcases List.mem_singleton.mp hv_snd with rfl; cases hvk
  · intro t; dsimp only [sendGhostCore, setSendAddr]; split_ifs
    · exact haddr_ok
    · exact hg.2.1 t
  · intro v hv hvk
    rcases List.mem_append.mp hv with hv_old | hv_new
    · refine ⟨fun hlay ek ct msg pm ht hpm => ?_, fun hlay msg pm ht hpm => ?_⟩
      · have hnf := (hvis_nf v hv_old hvk).1 hlay ek ct msg pm ht hpm
        dsimp only [sendGhostCore, setSendAddr]; rw [hnf]; exact (hg.2.2 v hv_old hvk).1 hlay ek ct msg pm ht hpm
      · have hnf := (hvis_nf v hv_old hvk).2 hlay msg pm ht hpm
        dsimp only [sendGhostCore, setSendAddr]; rw [hnf]; exact (hg.2.2 v hv_old hvk).2 hlay msg pm ht hpm
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_rng | hv_snd
        · split_ifs at hv_rng with hc
          · cases hv_rng
          · rcases List.mem_singleton.mp hv_rng with rfl; cases hvk
        · rcases List.mem_singleton.mp hv_snd with rfl
          refine ⟨fun hlay ek ct msg pm ht hpm => ?_, fun hlay msg pm ht hpm => ?_⟩
          · obtain ⟨rfl, had⟩ := hsend_ok.1 hlay ek ct msg ht
            rw [hparse_enc pm hpm, sendGhostCore_addr_encWire]; exact had
          · obtain ⟨rfl, had⟩ := hsend_ok.2 hlay msg ht
            rw [hparse_enc pm hpm, sendGhostCore_addr_encWire]; exact had

private theorem parseTrSignalMsg_encMsg_wire (st : TRState) (coinsLen ts : Nat)
    {pm : DY.Libsignal.TripleRatchet.TRSignalMsg} (h : parseTrSignalMsg (encMsg st coinsLen ts) = some pm) :
    pm.wire = encWire st coinsLen ts := by
  unfold parseTrSignalMsg encMsg at h
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
  rcases h with ⟨⟨wire, mac⟩, hsplit, x, _, rfl⟩
  dsimp only
  have hlen_mac : (encMac st coinsLen ts).length = DY.Trunc.trunc8Length :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.length_computeMac_tr _ _ _ _
  have hconcat_len : (DY.Concat.concat (encWire st coinsLen ts) (encMac st coinsLen ts)).length =
      (encWire st coinsLen ts).length + DY.Trunc.trunc8Length := by
    rw [DY.Concat.length_concat, hlen_mac]
  rw [hconcat_len, Nat.add_sub_cancel,
      DY.Concat.split_concat (encWire st coinsLen ts) (encMac st coinsLen ts)] at hsplit
  exact (Prod.mk.inj (Option.some.inj hsplit)).1.symm

private theorem runMatchesKeygen_messageEncrypt_core
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g' : Ghost}
    {tr : ExecTrace} {me : Participant} {stateIdx : Nat} {st : TRState}
    {ev : RunEvent} {peer : Address} {coins out : HwBytes} {sendEntry : VisEntry} {initIds : Option BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} (hparty : ev.party = me) (hcmd : ev.cmd = .send peer) (hexit : ev.exit = some (0, out))
    (hpt : gamma interp S g' (randTerm tr.length 32) = ev.input) (hcoins_pref : coins <+: ev.coins)
    (hcoins_gam : coins.length ≠ 0 → gamma interp S g' (randTerm (tr.length + 1) coins.length) = coins)
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st) (hns : st.ns ≠ u32Max)
    (hview : stepView (.messageEncrypt me stateIdx coins.length (tr.length + 2)) tr (runWrappedKg ev) =
      ⟨.pt, [randTerm tr.length 32], .single, none⟩ :: ((if coins.length = 0 then []
          else [⟨.rng, [randTerm (tr.length + 1) coins.length], .single, none⟩]) ++ [sendEntry]))
    (hout_m : BytesMatchEntryKeygen interp kemKeyGen ks S g' .send out sendEntry initIds) :
    RunMatchesKeygen interp kemKeyGen ks S g' tr (.messageEncrypt me stateIdx coins.length (tr.length + 2)) ev
      (⟨.pt, [randTerm tr.length 32], .single, none⟩ :: ((if coins.length = 0 then []
          else [⟨.rng, [randTerm (tr.length + 1) coins.length], .single, none⟩]) ++ [sendEntry]))
      initIds bobBk := by
  refine ⟨rfl, by simp [Step.party?, hparty], by simp [DY.Libsignal.Composed.Refinement.Keygen.FitsCmdKg, hcmd],
    trivial, step_messageEncrypt_ok hst hns, ⟨out, hexit⟩, hview.symm,
    ⟨.pt, [randTerm tr.length 32], .single, none⟩,
    (if coins.length = 0 then [] else [⟨.rng, [randTerm (tr.length + 1) coins.length], .single, none⟩]),
    [sendEntry], rfl, ⟨by simp [inputKindKg, hcmd], by simp [hpt]⟩, ?_,
    by unfold OutputsMatchKeygen; rw [hexit, hcmd]; exact ⟨_, rfl, hout_m⟩, trivial, fun _ _ => trivial⟩
  by_cases hc : coins.length = 0
  · simp only [hc, ↓reduceIte]; exact ⟨[], (fun _ hx => nomatch hx), List.nil_prefix, .nil⟩
  · simp only [hc, ↓reduceIte]
    have hne : coins ≠ [] := fun h => hc (by simp [h])
    refine ⟨[coins], (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hne),
      by simpa using hcoins_pref, .cons ⟨rfl, by simp [hcoins_gam hc]⟩ .nil⟩

/-! ## 3e. SPQR Draw-Size Lower Bound, `pqSendModelFor` Extraction, `encTr` Coupling, and `VisStampsLt` -/

/-! ### 3e-i. `realSpqrModel` Draw-Size Lower Bound and Prefix Invariance -/

private theorem except_bind_eq_ok_kg {ε α β : Type} {u : Except ε α} {f : α → Except ε β} {b : β}
    (h : (u >>= f) = Except.ok b) : ∃ a, u = Except.ok a ∧ f a = Except.ok b := by
  cases u with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem realSpqrModel_send_eq_none_of_lt_drawSize (pq tape : HwBytes) (hlt : tape.length < realSendDrawSize pq) :
    realSpqrModel.send pq tape = none := by
  let F := realCrypto.F
  let K := realPqxdhPrims.K
  let mac := hmacFnOfSha F
  let D := spqrDepsWithMac F K mac
  have hdeps : D = spqrDeps F K := spqrDepsWithMac_hmacFnOfSha F K
  change tape.length < trSendDrawSize F K mac pq at hlt
  unfold trSendDrawSize at hlt
  have hgen (t : HwBytes) (hne : ¬ (t.take 64).length = 64) : generate K t = .error (.rngExhausted 64 t.length) := by
    have hrfl : generate K t =
        match (if h : (t.take 64).length = 64 then (some ⟨t.take 64, h⟩ : Option (List.Vector (BitVec 8) 64)) else none) with
        | none => Except.error (CryptoVerification.LibsignalSpqrV1.StatesPanic.rngExhausted 64 t.length)
        | some seed =>
          let (hdr, ek, dk) := K.fromSeed seed
          Except.ok ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList }, t.drop 64) := rfl
    rw [hrfl, dite_eq_right hne]
  have henc (hdr : Header) (t : HwBytes) (hne : ¬ (t.take 32).length = 32) :
      encaps1 K hdr t = .error (.rngExhausted 32 t.length) := by
    have hrfl : encaps1 K hdr t =
        match (if h1 : (t.take 32).length = 32 then (some ⟨t.take 32, h1⟩ : Option (List.Vector (BitVec 8) 32)) else none) with
        | none => Except.error (CryptoVerification.LibsignalSpqrV1.StatesPanic.rngExhausted 32 t.length)
        | some rand => match K.encaps1 hdr rand with
          | none => Except.error CryptoVerification.LibsignalSpqrV1.StatesPanic.encaps1Failed
          | some (ct1, es, ss) => Except.ok ((ct1.toList, es.toList, ss.toList), t.drop 32) := rfl
    rw [hrfl, dite_eq_right hne]
  have hnone : (toSpqrModel D (spqrHkdfWith F)).send pq tape = none := by
    unfold toSpqrModel CryptoVerification.LibsignalSpqrV1.send; dsimp only
    rcases hdec : decodeState D pq with _ | pb
    · rfl
    · rw [hdec] at hlt; dsimp only at hlt ⊢
      rcases hin : pb.inner with _ | v1
      · rw [hin] at hlt; simp at hlt
      · rw [hin] at hlt; dsimp only at hlt ⊢
        rcases hfr : D.statesFromPb v1 with _ | st0
        · rfl
        · rw [hfr] at hlt; dsimp only [D, spqrDepsWithMac] at hlt ⊢
          cases st0 with
          | keysUnsampled s =>
            simp only [statesDrawSize] at hlt
            have hne64 : ¬ (tape.take 64).length = 64 := by rw [List.length_take]; omega
            simp [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header,
              hgen tape hne64]
            rfl
          | headerReceived s =>
            simp only [statesDrawSize] at hlt
            have hne32 : ¬ (tape.take 32).length = 32 := by rw [List.length_take]; omega
            simp [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1,
              henc s.uc.hdr tape hne32]
            rfl
          | _ => simp [statesDrawSize] at hlt
  rw [hdeps] at hnone
  exact hnone

theorem realSpqrSendMsgKg_eq_nil_of_lt_drawSize (pq tape : HwBytes) (hlt : tape.length < realSendDrawSize pq) :
    realSpqrSendMsgKg pq tape = [] := by
  unfold realSpqrSendMsgKg
  change (match realSpqrModel.send pq tape with | some (_, _, msg) => msg | none => []) = []
  rw [realSpqrModel_send_eq_none_of_lt_drawSize pq tape hlt]

theorem realSpqrModel_send_msg_ne_nil_of_draw_pos {pq r_coins pq' pm : HwBytes} {salt : Salt}
    (hpos : 0 < realSendDrawSize pq) (hsend : realSpqrModel.send pq r_coins = some (pq', salt, pm)) :
    pm ≠ [] := by
  let F := realCrypto.F; let K := realPqxdhPrims.K; let mac := hmacFnOfSha F; let D := spqrDepsWithMac F K mac
  have hdeps : D = spqrDeps F K := spqrDepsWithMac_hmacFnOfSha F K
  change 0 < trSendDrawSize F K mac pq at hpos; unfold trSendDrawSize at hpos
  have hsendD : (toSpqrModel D (spqrHkdfWith F)).send pq r_coins = some (pq', salt, pm) := hdeps ▸ hsend
  unfold toSpqrModel at hsendD; dsimp only at hsendD
  rcases htop : (CryptoVerification.LibsignalSpqrV1.send D (spqrHkdfWith F) pq r_coins).1 with _ | out
  · rw [htop] at hsendD; cases hsendD
  · rw [htop] at hsendD; dsimp only at hsendD
    rcases hsalt : CryptoVerification.LibsignalSpqrV1.messageKeyToSalt? out.key with _ | s
    · rw [hsalt] at hsendD; cases hsendD
    · rw [hsalt] at hsendD; injection hsendD with ht; rcases Prod.mk.inj ht with ⟨_, hr⟩; rcases Prod.mk.inj hr with ⟨_, rfl⟩
      unfold CryptoVerification.LibsignalSpqrV1.send at htop
      rcases hdec : decodeState D pq with _ | pb; · simp [D, hdec] at hpos
      rcases hin : pb.inner with _ | v1; · simp [D, hdec, hin] at hpos
      rcases hfr : D.statesFromPb v1 with _ | st0; · simp [D, hdec, hin, hfr] at hpos
      simp only [hdec, hin, hfr] at htop
      rcases hst : (D.8 st0 r_coins).1 with _ | ⟨msg, key, st1⟩
      · rw [hst] at htop; cases htop
      · rw [hst] at htop; unfold sendAfterStates at htop
        simp only [bind, Except.bind, pure, Except.pure] at htop
        repeat (any_goals (split at htop <;> try (cases htop; done)))
        all_goals (injection htop with h; subst h; simp_all)

theorem realSpqr_send_take_of_ge_drawSize (pq tape : HwBytes) {n : Nat}
    (hd : realSendDrawSize pq ≤ n) (hn : n ≤ tape.length) :
    realSpqrModel.send pq (tape.take n) = realSpqrModel.send pq tape := by
  have h1 := (realSpqr_send_take_drawSize pq (tape.take n) (by rw [List.length_take]; omega)).1
  have h2 := (realSpqr_send_take_drawSize pq tape (Nat.le_trans hd hn)).1
  rw [List.take_take, Nat.min_eq_left hd] at h1
  exact h1.symm.trans h2

private theorem aesCbcEncrypt_length_eq_kg (E : AesKey → Block → Block)
    (k₁ k₂ : AesKey) (iv₁ iv₂ : Block) (pt : HwBytes) :
    (aesCbcEncrypt E k₁ iv₁ pt).length = (aesCbcEncrypt E k₂ iv₂ pt).length := by
  have hblk : ∀ l : List (BitVec 128), (l.flatMap blockToBytesLE).length = 16 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b t ih =>
      have hb : (blockToBytesLE b).length = 16 := by simp [blockToBytesLE]
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, hb]; omega
  unfold aesCbcEncrypt
  rw [hblk, hblk, List.Vector.toList_length, List.Vector.toList_length]

private theorem computeMac_length_eq_8_kg (F : ShaCompress)
    (localId remote : IdentityKey) (macKey : AesKey) (content : HwBytes) :
    (computeMac F localId remote macKey content).length = 8 := by
  unfold computeMac CryptoGames.HMAC.hmacSha256Trunc8
  simp [CryptoGames.HMAC.hmacWith]

private theorem encodeWith_canonical_length_eq_kg {f₁ f₂ : WireFields}
    (hv : f₁.version = f₂.version) (hrk : f₁.ratchetKey = f₂.ratchetKey)
    (hc : f₁.counter = f₂.counter) (hpc : f₁.previousCounter = f₂.previousCounter)
    (hct : f₁.ciphertext.length = f₂.ciphertext.length) :
    (encodeWith canonicalVariation f₁).length = (encodeWith canonicalVariation f₂).length := by
  simp [encodeWith, canonicalVariation, DY.TrWire.FieldItem.encode,
    DY.Libsignal.Refinement.knownValue?, encodeField, hv, hrk, hc, hpc, hct]

private theorem pq_not_nil_vs_nil_absurd_kg {p₁ p₂ pq₁ a₁ a₂ mac₁ mac₂ : HwBytes}
    (heq : p₁ ++ (encodeField 5 0 0 (.bytes pq₁) ++ a₁ ++ mac₁) = p₂ ++ (a₂ ++ mac₂))
    (hlen_p : p₁.length = p₂.length) (hmac₁ : mac₁.length = 8) (hmac₂ : mac₂.length = 8) (hpq₁ : pq₁ ≠ [])
    (ha₂ : a₂ = [] ∨ ∃ b₂, a₂ = encodeField 6 0 0 (.bytes b₂)) : False := by
  have hd := congrArg (List.drop p₁.length) heq
  rw [List.drop_left' rfl, List.drop_left' hlen_p.symm] at hd
  have h42 : paddedVarint 42 0 = [42#8] := by rw [paddedVarint]; decide
  rcases ha₂ with rfl | ⟨b₂, rfl⟩
  · have hlhs := congrArg List.length hd
    have hvn := List.length_pos_of_ne_nil (DY.Libsignal.Refinement.paddedVarint_ne_nil pq₁.length 0)
    have hpq_pos := List.length_pos_of_ne_nil hpq₁
    simp only [encodeField, h42, List.nil_append,
      List.length_append, List.length_cons, List.length_nil, hmac₁, hmac₂] at hlhs
    omega
  · have h50 : paddedVarint 50 0 = [50#8] := by rw [paddedVarint]; decide
    have hh := congrArg List.head? hd
    simp only [encodeField, h42, h50, List.cons_append, List.head?_cons] at hh
    exact absurd hh (by decide)

private theorem gamma_encMsg_nil_pq_eq_real {interp : ExternInterpretation} {g : Ghost}
    {st : TRState} {cLen ts : Nat} {pt coins : HwBytes} (hmatch : RealPrimsMatchKg interp)
    (hpt_gam : gamma interp (realOpaqueSem interp) g (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (realOpaqueSem interp) g (randTerm (ts + 1) cLen) = coins)
    (hlt : coins.length < realSendDrawSize (gamma interp (realOpaqueSem interp) g st.spqr)) :
    ∃ (ct_mod a_mod mac_mod : HwBytes) (k_mod : AesKey) (iv_mod : Block),
      gamma interp (realOpaqueSem interp) g (encMsg st cLen ts) = encodeWith canonicalVariation
          ⟨4, gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st.dhs),
            st.ns.toNat, st.pn.toNat, ct_mod⟩ ++ (a_mod ++ mac_mod) ∧
      ct_mod = aesCbcEncrypt realCrypto.E k_mod iv_mod pt ∧
      (a_mod = [] ∨ ∃ b₂, a_mod = encodeField 6 0 0 (.bytes b₂)) ∧
      mac_mod.length = 8 := by
  let S := realOpaqueSem interp
  let coinsTerm := randTerm (ts + 1) cLen
  let pqTerm := (DY.Spqr.spqrSend st.spqr coinsTerm).2.2
  let keys := trMsgKeys (DY.Spqr.spqrSend st.spqr coinsTerm).2.1 (kdfCk st.cks).2
  let ctTerm := DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32)
  let wireTerm := encWire st cLen ts
  let macTerm := encMac st cLen ts
  have hpq_gam : gamma interp S g pqTerm = [] := by
    have h1 := gamma_spqrSendMsg interp S g st.spqr coinsTerm
    change gamma interp S g pqTerm = realSpqrSendMsgKg (gamma interp S g st.spqr) (gamma interp S g coinsTerm) at h1
    rw [h1, hcoins_gam]
    exact realSpqrSendMsgKg_eq_nil_of_lt_drawSize _ coins hlt
  have hlen_ck : (gamma interp S g keys.cipherKey).length = 32 := by
    dsimp only [keys, trMsgKeys]
    rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hkdfBlock1_tr]
    exact length_hmacWith _ _ _
  have hlen_iv : ((gamma interp S g keys.iv).take 16).length = 16 := by
    have hiv32 : (gamma interp S g keys.iv).length = 32 := by
      dsimp only [keys, trMsgKeys]
      rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hkdfBlock3_tr]
      exact length_hmacWith _ _ _
    rw [List.length_take]; omega
  have hct_eq : gamma interp S g ctTerm = aesCbcEncrypt realCrypto.E (bytesToKey32 (gamma interp S g keys.cipherKey))
        (bytesToBlock ((gamma interp S g keys.iv).take 16)) pt := by
    dsimp only [ctTerm]
    rw [gamma_symEnc_tr, hpt_gam, realCrypto_aesCbcEncrypt_eq interp hmatch,
      LibsignalBinary.Proofs.Protocol.TripleRatchet4.keyToBytes32_bytesToKey32 hlen_ck]
    have hiv_eq : blockToBytesLE (bytesToBlock ((gamma interp S g keys.iv).take 16)) =
        (gamma interp S g keys.iv).take 16 :=
      ByteSpecs.blockToBytesLE_bytesToBlock _ hlen_iv
    rw [hiv_eq]
  have hwire_def : wireTerm = trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ctTerm pqTerm := rfl
  let a_mod : HwBytes := if g.addr wireTerm = [] then [] else encodeField 6 0 0 (.bytes (g.addr wireTerm))
  have hwire_eq : gamma interp S g wireTerm = encodeWith canonicalVariation
        ⟨4, gamma interp S g (DY.DiffieHellman.dhPk st.dhs),
          st.ns.toNat, st.pn.toNat, gamma interp S g ctTerm⟩ ++ a_mod := by
    dsimp only [a_mod]
    rw [hwire_def, gamma_trHonestWireMsg_ss, trWireBytes_canonical, hpq_gam]
    simp only [↓reduceIte, List.append_nil]
  have ha_mod : a_mod = [] ∨ ∃ b₂, a_mod = encodeField 6 0 0 (.bytes b₂) := by
    dsimp only [a_mod]; split_ifs with h <;> [exact Or.inl rfl; exact Or.inr ⟨_, rfl⟩]
  have hmac_len : (gamma interp S g macTerm).length = 8 := by
    change (gamma interp S g (DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract keys.macKey
      (DY.Concat.concat st.myIk (DY.Concat.concat st.peerIk wireTerm))))).length = 8
    rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_trunc8_tr,
      Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_kdfExtract_tr,
      List.length_take, length_hmacWith]
    decide
  refine ⟨gamma interp S g ctTerm, a_mod, gamma interp S g macTerm, _, _, ?_, hct_eq, ha_mod, hmac_len⟩
  change gamma interp S g (DY.Concat.concat wireTerm macTerm) = _
  rw [gamma_concat_ss, hwire_eq, List.append_assoc]

/-- Any symbolic `Step.messageEncrypt` draw length `cLen` whose concretized `encMsg` equals the
real `SignalMessage.serialized` from a successful `realSpqrModel.send` must satisfy
`realSendDrawSize (gamma ... st.spqr) ≤ cLen`. -/
theorem realSendDrawSize_le_of_encMsg_eq {interp : ExternInterpretation} {g : Ghost}
    {st : TRState} {cLen ts : Nat} {pt coins fullCoins newPq pqMsg : HwBytes} {salt? : Salt}
    {sc : SenderChain} {localId remote : IdentityKey} {previousCounter : BitVec 32} {addrs : Option HwBytes}
    (hmatch : RealPrimsMatchKg interp) (hrk : sc.ratchetKey.publicKey.bytes.toList =
      gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st.dhs))
    (hidx : sc.chainKey.index = st.ns.toBitVec) (hpctr : previousCounter = st.pn.toBitVec)
    (hpt_gam : gamma interp (realOpaqueSem interp) g (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (realOpaqueSem interp) g (randTerm (ts + 1) cLen) = coins)
    (hcoins_len : coins.length = cLen)
    (hsend : realSpqrModel.send (gamma interp (realOpaqueSem interp) g st.spqr) fullCoins =
      some (newPq, salt?, pqMsg))
    (haddr_len : ∀ a, addrs = some a → a.length = 36) (hinner_eq :
      let mk := (sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?
      let ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv pt
      let innerMsg := SignalMessage.new realCrypto.F protoSignalCodec 4#8 mk.macKey addrs
        sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId remote pqMsg
      innerMsg.serialized.length < 2 ^ 64 ∧
      gamma interp (realOpaqueSem interp) g (encMsg st cLen ts) = innerMsg.serialized) :
    realSendDrawSize (gamma interp (realOpaqueSem interp) g st.spqr) ≤ cLen := by
  by_contra hlt_not
  have hlt_cLen : cLen < realSendDrawSize (gamma interp (realOpaqueSem interp) g st.spqr) := by omega
  have hlt_coins : coins.length < realSendDrawSize (gamma interp (realOpaqueSem interp) g st.spqr) :=
    hcoins_len ▸ hlt_cLen
  have hpos : 0 < realSendDrawSize (gamma interp (realOpaqueSem interp) g st.spqr) := by omega
  have hpq_ne : pqMsg ≠ [] := realSpqrModel_send_msg_ne_nil_of_draw_pos hpos hsend
  obtain ⟨ct_mod, a_mod, mac_mod, k_mod, iv_mod, hmod_eq, hct_mod, ha_mod, hmac_mod⟩ :=
    gamma_encMsg_nil_pq_eq_real hmatch hpt_gam hcoins_gam hlt_coins
  dsimp only at hinner_eq
  obtain ⟨hinner_lt, hser_eq⟩ := hinner_eq
  set mk := (sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?
  set ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv pt
  obtain ⟨hct_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt_for realCrypto.F mk.macKey
    sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg localId remote addrs hinner_lt
  set fReal : WireFields :=
    ⟨4, sc.ratchetKey.publicKey.bytes.toList, sc.chainKey.index.toNat, previousCounter.toNat, ctext⟩
  set fMod : WireFields :=
    ⟨4, gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st.dhs), st.ns.toNat, st.pn.toNat, ct_mod⟩
  have hlen_p : (encodeWith canonicalVariation fReal).length = (encodeWith canonicalVariation fMod).length := by
    refine encodeWith_canonical_length_eq_kg rfl hrk ?_ ?_ ?_
    · dsimp only [fReal, fMod]; rw [hidx]; rfl
    · dsimp only [fReal, fMod]; rw [hpctr]; rfl
    · dsimp only [fReal, fMod]; rw [hct_mod]; exact aesCbcEncrypt_length_eq_kg realCrypto.E _ _ _ _ pt
  have hreal_form : ∃ a₁ : HwBytes, (SignalMessage.new realCrypto.F protoSignalCodec 4#8 mk.macKey addrs
          sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId remote pqMsg).serialized =
        encodeWith canonicalVariation fReal ++ (encodeField 5 0 0 (.bytes pqMsg) ++ a₁ ++
            computeMac realCrypto.F localId remote mk.macKey (serializeContent protoSignalCodec 4#8
                sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg addrs)) := by
    cases addrs with
    | none =>
      refine ⟨[], ?_⟩
      change serializeContent protoSignalCodec 4#8
          sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg none ++ _ = _
      rw [serializeContent_tr_eq_encodeWith _ _ _ _ _ hct_lt hpq_lt]
      simp [fReal, hpq_ne, List.append_assoc]
    | some a =>
      have ha36 := haddr_len a rfl
      have hane : a ≠ [] := by intro h; rw [h] at ha36; cases ha36
      refine ⟨encodeField 6 0 0 (.bytes a), ?_⟩
      change serializeContent protoSignalCodec 4#8
          sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg (some a) ++ _ = _
      rw [serializeContent_pendingFor_eq_trWireBytes _ _ _ _ _ a ha36 hct_lt hpq_lt]
      simp [fReal, trWireBytes_canonical, hpq_ne, hane, List.append_assoc]
  obtain ⟨a₁, hreal_eq⟩ := hreal_form
  have heq : encodeWith canonicalVariation fReal ++ (encodeField 5 0 0 (.bytes pqMsg) ++ a₁ ++
          computeMac realCrypto.F localId remote mk.macKey (serializeContent protoSignalCodec 4#8
              sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg addrs)) =
      encodeWith canonicalVariation fMod ++ (a_mod ++ mac_mod) := by
    rw [← hreal_eq, ← hser_eq, hmod_eq]
  exact pq_not_nil_vs_nil_absurd_kg heq hlen_p (computeMac_length_eq_8_kg realCrypto.F _ _ _ _) hmac_mod hpq_ne ha_mod

/-! ### 3e-ii. `pqSendModelFor` Extraction and Address-Parametric Canonical Records -/

private theorem mut_exec_encrypt_ok_inv_kg {C : Crypto} {spqr : CryptoGames.LibsignalSession.Spqr HwBytes HwBytes}
    {ptext : HwBytes} {ad : Option HwBytes} {coins : HwBytes}
    {o o' : OutgoingTripleRatchet HwBytes} {sm : SignalMessage} (h : exec
      (OutgoingTripleRatchet.encrypt C protoSignalCodec spqr ptext ad coins) o = (.ok sm, o')) :
    ¬ spqr.sendPanics o.pqrState coins ∧
    ∃ (newPq : HwBytes) (salt? : Salt) (pqMsg : HwBytes) (nextCk : ChainKey),
      spqr.send o.pqrState coins = some (newPq, salt?, pqMsg) ∧
      o.senderChainKey.nextChainKey C.F = .ok nextCk ∧
      sm = SignalMessage.new C.F protoSignalCodec o.sessionVersion
        ((o.senderChainKey.messageKeys C.F).generateKeys C.F salt?).macKey ad
        o.senderRatchetKey.publicKey o.senderChainKey.index o.previousCounter
        (aesCbcEncrypt C.E ((o.senderChainKey.messageKeys C.F).generateKeys C.F salt?).cipherKey
          ((o.senderChainKey.messageKeys C.F).generateKeys C.F salt?).iv ptext)
        o.localIdentityKey o.remoteIdentityKey pqMsg ∧
      o' = { o with senderChainKey := nextCk, pqrState := newPq } := by
  unfold OutgoingTripleRatchet.encrypt at h
  by_cases hpan : spqr.sendPanics o.pqrState coins = true
  · simp [hpan] at h
  · simp only [mut_exec_bind, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_get,
      hpan, Bool.false_eq_true, ↓reduceIte] at h
    rcases hsend : spqr.send o.pqrState coins with _ | ⟨newPq, salt?, pqMsg⟩
    · simp [hsend] at h
    · simp only [hsend] at h
      rcases hnck : o.senderChainKey.nextChainKey C.F with e | nextCk
      · simp [hnck] at h
      · simp only [hnck, mut_exec_bind, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_liftE,
          Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_set,
          Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_pure,
          Prod.mk.injEq, Except.ok.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hpan, newPq, salt?, pqMsg, nextCk, rfl, rfl, rfl, rfl⟩

/-- Unpacks a successful `pqSendModelFor realPEParams aA aB st pt coins = some (some (st', out))`
into the exact sender chain, SPQR transition, `SignalMessage`, updated session state, and wire. -/
theorem pqSendModelFor_some_some_inv {aA aB : Address} {st st' : PqParty} {pt coins out : HwBytes}
    (hsend_mod : pqSendModelFor realPEParams aA aB st pt coins = some (some (st', out))) :
    ∃ (x : RecordExtras) (g : CryptoGames.LibsignalSession.GhostState HwBytes)
      (sc : SenderChain) (remote : IdentityKey) (newPq : HwBytes) (salt? : Salt)
      (pqMsg : HwBytes) (nextCk : ChainKey) (innerMsg : SignalMessage) (s' : SessionState HwBytes),
      st.session = some (x, g) ∧
      g.session.senderChain = some sc ∧
      g.session.remoteIdentity = some remote ∧
      st.trusts remote = true ∧
      ¬ realSpqrModel.sendPanics g.session.pqRatchetState coins ∧
      realSpqrModel.send g.session.pqRatchetState coins = some (newPq, salt?, pqMsg) ∧
      sc.chainKey.nextChainKey realCrypto.F = .ok nextCk ∧
      innerMsg = SignalMessage.new realCrypto.F protoSignalCodec (BitVec.ofNat 8 g.session.version.toNat)
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
        (g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party))
        sc.ratchetKey.publicKey sc.chainKey.index g.session.previousCounter
        (aesCbcEncrypt realCrypto.E ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv pt)
        g.session.localIdentity remote pqMsg ∧
      s' = { g.session with senderChain := some ({ sc with chainKey := nextCk }), pqRatchetState := newPq } ∧
      SessionState.messageEncrypt realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party) pt coins g.session =
        (.ok innerMsg, s') ∧
      st' = { st with peerId := some remote, session := some (x, { g with session := s' }) } ∧
      out = (if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session innerMsg
        else wireWhisper :: innerMsg.serialized) := by
  unfold pqSendModelFor at hsend_mod
  rcases hsess : st.session with _ | ⟨x, g⟩
  · rw [hsess] at hsend_mod; cases hsend_mod
  · rw [hsess] at hsend_mod; dsimp only at hsend_mod
    rcases hme : SessionState.messageEncrypt realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party) pt coins g.session with
        ⟨e | innerMsg, s'⟩
    · cases e <;> rw [hme] at hsend_mod <;> cases hsend_mod
    · rw [hme] at hsend_mod; dsimp only at hsend_mod
      rcases hrem : g.session.remoteIdentity with _ | remote
      · rw [hrem] at hsend_mod; cases hsend_mod
      · rw [hrem] at hsend_mod; dsimp only at hsend_mod
        by_cases htr : st.trusts remote = true
        · simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hsend_mod
          rcases hsend_mod with ⟨hst'_eq, hout_eq⟩
          have hme' : SessionState.messageEncrypt realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party) pt coins g.session =
              (.ok innerMsg, s') := hme
          have hme_u := hme'
          unfold SessionState.messageEncrypt at hme_u
          rcases hfrom : exec OutgoingTripleRatchet.fromSessionState g.session with ⟨e | otr, taken⟩
          · rw [hfrom] at hme_u; cases hme_u
          · rw [hfrom] at hme_u; dsimp only at hme_u
            rcases henc : exec
                (OutgoingTripleRatchet.encrypt realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams)
                  pt (g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party)) coins)
                otr with ⟨e | sm, otr'⟩
            · rw [henc] at hme_u; cases hme_u
            · rw [henc] at hme_u
              simp only [Prod.mk.injEq, Except.ok.injEq] at hme_u
              rcases hme_u with ⟨hsm_eq, hs'_raw⟩
              have hfrom_u := hfrom
              unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hfrom_u
              rcases hsc : g.session.senderChain with _ | sc
              · simp [hsc] at hfrom_u
              · simp only [hsc, mut_exec_bind, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_get,
                  Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_modifyGet] at hfrom_u
                split_ifs at hfrom_u
                · simp at hfrom_u
                · simp only [hrem, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_pure,
                    Prod.mk.injEq, Except.ok.injEq] at hfrom_u
                  rcases hfrom_u with ⟨hotr_eq, htaken_eq⟩
                  obtain ⟨hnp, newPq, salt?, pqMsg, nextCk, hspqr, hnck, hsm_def, hotr'_def⟩ :=
                    mut_exec_encrypt_ok_inv_kg henc
                  have hotr_eq' : otr = ⟨sc.ratchetKey, sc.chainKey, g.session.previousCounter,
                      g.session.pqRatchetState, BitVec.ofNat 8 g.session.version.toNat,
                      g.session.localIdentity, remote⟩ := by
                    rw [← hotr_eq]; rfl
                  rw [hotr_eq'] at hnp hspqr hnck hsm_def hotr'_def
                  let sc' : SenderChain := { sc with chainKey := nextCk }
                  have hs'_eq : s' = { g.session with senderChain := some sc', pqRatchetState := newPq } := by
                    rw [← hs'_raw, hotr'_def, ← htaken_eq]
                    cases hgs : g.session
                    simp only [hgs] at hsc hrem
                    subst hsc; subst hrem
                    rfl
                  have hinner_eq : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec
                      (BitVec.ofNat 8 g.session.version.toNat)
                      ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
                      (g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party))
                      sc.ratchetKey.publicKey sc.chainKey.index g.session.previousCounter
                      (aesCbcEncrypt realCrypto.E
                        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
                        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv pt)
                      g.session.localIdentity remote pqMsg := hsm_eq.symm.trans hsm_def
                  refine ⟨x, g, sc, remote, newPq, salt?, pqMsg, nextCk, innerMsg, s',
                    rfl, hsc, hrem, htr, hnp, hspqr, hnck, hinner_eq, hs'_eq, hme',
                    hst'_eq.symm, hout_eq.symm⟩
        · simp [htr] at hsend_mod

/-- Address-parametric `slots_RecordScopeP` for `pqSession x g` under `PqxdhPartyInSpecDomainFor`. -/
private theorem recordScopeP_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP slots_NonEmptyV1Q ⟨some (pqSession x g)⟩ :=
  Symbolic.Swarm.CREF.Cli.recordScopeP_of_encodeRecordX_length x g
    (by have := (reachPqInvPure_of_wfPqFor hwf hsess).2.2; omega)

/-- Address-parametric `slots_RecordInScopeP` for `pqSession x g` under `PqxdhPartyInSpecDomainFor`. -/
private theorem recordInScopeP_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP ⟨some (pqSession x g)⟩ := by
  obtain ⟨⟨_, hseeds, hrcLe, _, _, _, _, _, _, _, hkyb⟩, _, _⟩ := reachPqInvPure_of_wfPqFor hwf hsess
  intro s hs; injection hs with hs'; subst hs'
  refine ⟨hseeds, by dsimp [pqSession]; unfold CryptoGames.LibsignalSession.maxReceiverChains at hrcLe; omega, fun k hk => ?_⟩
  simp only [Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey] at hk
  split at hk
  · have := hkyb k hk; omega
  · cases hk

/-- Address-parametric `slots_DeserializeScopeP_Q` under `PqxdhPartyInSpecDomainFor`. -/
private theorem deserializeScopeP_Q_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some (pqSession x g)⟩ := by
  obtain ⟨⟨_, _, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩, _, _⟩ := reachPqInvPure_of_wfPqFor hwf hsess
  let sx := pqSession x g
  have hrecRepr : Symbolic.Swarm.CREF.TR.Pure.PureRecordRepr ⟨some sx⟩ := by
    intro s hs; injection hs with hs'; subst hs'
    refine ⟨hrep.1, hrep.2, ?_, by simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey]; omega⟩
    dsimp [CryptoGames.LibsignalSessionApi.Session.Wf, sx, pqSession]
    cases g.session.pendingPreKey <;> rfl
  have hsessScopeP : Symbolic.Swarm.CREF.TR.Pure.slots_SessionScopeP sx := by
    refine ⟨hrcLe, fun p hp => ?_, fun k hk => ?_,
      Or.inr (by simpa only [sx, Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey] using habk)⟩
    · simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_pendingPreKey] at hp
      split at hp
      · injection hp with hp'; subst hp'; exact hts
      · cases hp
    · simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey] at hk
      split at hk
      · exact hkyb k hk
      · cases hk
  exact ⟨⟨recordInScopeP_of_wfPqFor hwf hsess, recordScopeP_of_wfPqFor hwf hsess, hrecRepr⟩, sx, rfl, hsessScopeP⟩

/-- Address-parametric `slots_RecordCanonical_Q` under `PqxdhPartyInSpecDomainFor`. -/
private theorem recordCanonical_Q_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g) (pqSession x g) := by
  have hdeser := deserializeScopeP_Q_of_wfPqFor hwf hsess
  have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g
  exact ⟨henc, hdeser, Symbolic.Swarm.CREF.Cli.pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩

/-- Address-parametric `encodeRecordUnderExtras = recordBytes (sessionToRecordRecPending (pqSession x g))`. -/
private theorem encodeRecordX_eq_recordBytesPending_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    encodeRecordUnderExtras (fun _ => x) g = DY.Libsignal.Composed.Refinement.recordBytes
        (sessionToRecordRecPending (pqSession x g)) := by
  have hlen31 := (reachPqInvPure_of_wfPqFor hwf hsess).2.2
  have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g
  have hlen63 : (encodeRecord ⟨some (pqSession x g)⟩).length < 2 ^ 63 := by
    rw [← henc]; omega
  rw [henc, recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _ hlen63]

/-- Uniqueness of the current snapshot for a participant under `RoleSnapshotsKg`. -/
theorem isCurrentSnapshot_unique_of_role_kg {ks : KeygenSetup} {tr : ExecTrace} {p : Participant}
    {st₁ st₂ : TRState} {i₁ i₂ : Nat} (hrole : ∀ (q : Participant) (st : TRState) (i : Nat),
      (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))) =
        some ⟨⟨q, st⟩⟩ → st.initiator = decide (q = ks.alice))
    (hst₁ : ((getLocalState p i₁ : Traceful TRState).run tr).1 = some st₁)
    (hst₂ : ((getLocalState p i₂ : Traceful TRState).run tr).1 = some st₂) (hcur₁ : isCurrentSnapshot tr i₁ = true)
    (hcur₂ : isCurrentSnapshot tr i₂ = true) :
    i₁ = i₂ ∧ st₁ = st₂ := by
  have ht₁ := at?_eq_some_of_getLocalState_some hst₁
  have ht₂ := at?_eq_some_of_getLocalState_some hst₂
  have hinit : st₁.initiator = st₂.initiator := (hrole p st₁ i₁ ht₁).trans (hrole p st₂ i₂ ht₂).symm
  have hi : i₁ = i₂ := by
    rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exact False.elim (Symbolic.Swarm.CREF.CliPure.SndPure.isCurrentSnapshot_lt_false hlt ht₁ ht₂ hcur₁ hinit)
    · exact heq
    · exact False.elim (Symbolic.Swarm.CREF.CliPure.SndPure.isCurrentSnapshot_lt_false hgt ht₂ ht₁ hcur₂ hinit.symm)
  subst hi; rw [hst₁, Option.some.injEq] at hst₂; exact ⟨rfl, hst₂⟩

/-- `StateRel` transport across one `send` step into `encSt` and `sessionToRecordRecPending`. -/
private theorem stateRel_encSt_of_send_step {interp : ExternInterpretation} {g : Ghost}
    {st : TRState} {s : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {sc : SenderChain} {nextCk : ChainKey} {newPq pqMsg : HwBytes} {salt? : Salt} {cLen ts : Nat}
    (hmatch : RealPrimsMatchKg interp) (hrel : StateRel interp (realOpaqueSem interp) g st
      (sessionToRecordRecPending s))
    (hsc : s.state.senderChain = some sc) (hnck : sc.chainKey.nextChainKey realCrypto.F = .ok nextCk)
    (hinit : SpqrInitA2BKdf st.spqr) (hsend : realSpqrModel.send (gamma interp (realOpaqueSem interp) g st.spqr)
      (gamma interp (realOpaqueSem interp) g (randTerm (ts + 1) cLen)) = some (newPq, salt?, pqMsg)) :
    StateRel interp (realOpaqueSem interp) g (encSt st cLen ts) (sessionToRecordRecPending
        { s with state := { s.state with
          senderChain := some ({ sc with chainKey := nextCk }), pqRatchetState := newPq } }) := by
  let S := realOpaqueSem interp
  have hrel0 : StateRel interp S g st (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s) :=
    (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRecPending_iff interp S g st s).mp hrel
  have hex := Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRec_extract_TR interp S g st s hrel0
  obtain ⟨sc', hsc', _, _, hidx_sc, hck_sc⟩ := hex.2.2.2.2.2
  rw [hsc, Option.some.injEq] at hsc'; subst hsc'
  have hnext_u : sc.chainKey.index ≠ BitVec.allOnes 32 ∧ nextCk = ⟨bytesToKey32
          (chainHmac realCrypto.F sc.chainKey.key chainKeySeed),
        sc.chainKey.index + 1#32⟩ := by
    unfold CryptoGames.LibsignalSession.ChainKey.nextChainKey at hnck
    by_cases hmax : sc.chainKey.index = BitVec.allOnes 32
    · rw [ite_eq_left hmax] at hnck; cases hnck
    · rw [ite_eq_right hmax] at hnck; injection hnck with hnck; exact ⟨hmax, hnck.symm⟩
  have hidx_eq : nextCk.index = (st.ns + 1).toBitVec := by
    rw [hnext_u.2, hidx_sc]; exact UInt32.toBitVec_add.symm
  have hF : realCrypto.F = sha256CompressFunction interp := hmatch.1
  have hkey_eq : keyToBytes32 nextCk.key = gamma interp S g (kdfCk st.cks).1 := by
    rw [hnext_u.2, gamma_kdfCk_fst_tr, ← hck_sc, hF]
    exact LibsignalBinary.Proofs.Protocol.TripleRatchet4.keyToBytes32_bytesToKey32 (length_hmacWith _ _ _)
  have hpq_eq : newPq = gamma interp S g (DY.Spqr.spqrSend st.spqr (randTerm (ts + 1) cLen)).1 :=
    ((gamma_spqrSend_realOpaqueSem interp g st.spqr (randTerm (ts + 1) cLen)
      (spqrInitA2B32Kg_of_kdf interp S g hinit) hsend).1).symm
  have hadv := Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRec_advance_TR
    interp S g st s sc nextCk (kdfCk st.cks).1
    (DY.Spqr.spqrSend st.spqr (randTerm (ts + 1) cLen)).1 newPq
    hrel0 hsc hidx_eq hkey_eq hpq_eq
  exact (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRecPending_iff interp S g _ _).mpr hadv

private theorem getEventAt_append_non_pq_kg {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none)
    (j : Nat) :
    (tr.append e).getEventAt PQXDHEvent j = tr.getEventAt PQXDHEvent j := by
  simp only [DY.Trace.getEventAt_eq_1]
  rw [at?_append_non_entry tr e hnone]

private theorem getEventAt_append_non_comp_kg {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = none)
    (j : Nat) :
    (tr.append e).getEventAt ComposedEvent j = tr.getEventAt ComposedEvent j := by
  simp only [DY.Trace.getEventAt_eq_1]
  rw [at?_append_non_entry tr e hnone]

theorem getEventAt_encTr_pq (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat) (st : TRState) (j : Nat) :
    (encTr tr me stateIdx cLen st).getEventAt PQXDHEvent j = tr.getEventAt PQXDHEvent j := by
  unfold encTr; dsimp only
  rw [getEventAt_append_non_pq_kg _ _ rfl, getEventAt_append_non_pq_kg _ _ rfl,
      getEventAt_append_non_pq_kg _ _ rfl, getEventAt_append_non_pq_kg _ _ rfl,
      getEventAt_append_non_pq_kg _ _ rfl, getEventAt_append_non_pq_kg _ _ rfl,
      getEventAt_append_non_pq_kg _ _ rfl]

theorem getEventAt_encTr_comp (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat) (st : TRState) (j : Nat) :
    (encTr tr me stateIdx cLen st).getEventAt ComposedEvent j = tr.getEventAt ComposedEvent j := by
  unfold encTr; dsimp only
  rw [getEventAt_append_non_comp_kg _ _ rfl, getEventAt_append_non_comp_kg _ _ rfl,
      getEventAt_append_non_comp_kg _ _ rfl, getEventAt_append_non_comp_kg _ _ rfl,
      getEventAt_append_non_comp_kg _ _ rfl, getEventAt_append_non_comp_kg _ _ rfl,
      getEventAt_append_non_comp_kg _ _ rfl]

private theorem getEventAt_eq_none_of_not_lt_kg {Ev : Type} [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) {j : Nat} (hj : ¬ j < tr.length) :
    tr.getEventAt Ev j = none := by
  simp [DY.Trace.getEventAt_eq_1, at?_eq_none_of_not_lt tr hj]

private theorem list_range_add_kg (n k : Nat) : List.range (n + k) = List.range n ++ List.range' n k := by
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_append_1, Nat.zero_add]

theorem sessionHandshakeEvents_encTr (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) (s0 : DY.Libsignal.TripleRatchet.SessionInfo) :
    sessionHandshakeEvents (encTr tr me stateIdx cLen st) s0 = sessionHandshakeEvents tr s0 := by
  unfold sessionHandshakeEvents
  rw [encTr_length, list_range_add_kg, List.filterMap_append]
  have htail_eq : (List.range' tr.length 7).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt ComposedEvent i with
        | some (.HandshakeSession s d) =>
          if s = s0 then (encTr tr me stateIdx cLen st).getEventAt PQXDHEvent d else none
        | none => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi; rw [List.mem_range'_1] at hi
    rw [getEventAt_encTr_comp, getEventAt_eq_none_of_not_lt_kg tr (by omega)]
  have hhead_eq : (List.range tr.length).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt ComposedEvent i with
        | some (.HandshakeSession s d) =>
          if s = s0 then (encTr tr me stateIdx cLen st).getEventAt PQXDHEvent d else none
        | none => none) =
      (List.range tr.length).filterMap (fun i =>
        match tr.getEventAt ComposedEvent i with
        | some (.HandshakeSession s d) =>
          if s = s0 then tr.getEventAt PQXDHEvent d else none
        | none => none) := by
    refine List.filterMap_congr fun i _ => ?_
    rw [getEventAt_encTr_comp]
    cases tr.getEventAt ComposedEvent i with
    | none => rfl
    | some ev => cases ev with
      | HandshakeSession s d => simp only [getEventAt_encTr_pq]
  exact (congrArg₂ (· ++ ·) hhead_eq htail_eq).trans (List.append_nil _)

theorem sessionBaseKeys_encTr_of_lt (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) {i : Nat} (hi : i < tr.length) :
    sessionBaseKeys (encTr tr me stateIdx cLen st) i = sessionBaseKeys tr i := by
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt
  rw [at?_encTr_of_lt tr me stateIdx cLen st hi]
  cases (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))) with
  | none => rfl
  | some ls => simp only [Option.map_some, sessionHandshakeEvents_encTr]

theorem sessionBaseKeys_encTr_new (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat) (st : TRState)
    (hat : (tr.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))) =
      some ⟨⟨me, st⟩⟩) :
    sessionBaseKeys (encTr tr me stateIdx cLen st) (tr.length + 5) = sessionBaseKeys tr stateIdx := by
  have hat_new : ((encTr tr me stateIdx cLen st).at? (tr.length + 5) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))) =
      some ⟨⟨me, encSt st cLen tr.length⟩⟩ :=
    at?_eq_some_of_getLocalState_some (getLocalState_fst_encTr_new tr me stateIdx cLen st)
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt
  rw [hat_new, hat, Option.map_some, Option.map_some]
  dsimp only
  rw [sessionHandshakeEvents_encTr]
  rfl

theorem bobDoneLrBaseKeysKg_encTr (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat) (st : TRState) :
    bobDoneLrBaseKeysKg (encTr tr me stateIdx cLen st) = bobDoneLrBaseKeysKg tr := by
  unfold bobDoneLrBaseKeysKg
  rw [encTr_length, list_range_add_kg, List.filterMap_append]
  have htail_eq : (List.range' tr.length 7).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi; rw [List.mem_range'_1] at hi
    rw [getEventAt_encTr_pq, getEventAt_eq_none_of_not_lt_kg tr (by omega)]
  have hhead_eq : (List.range tr.length).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none) =
      (List.range tr.length).filterMap (fun i =>
        match tr.getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none) :=
    List.filterMap_congr fun i _ => by rw [getEventAt_encTr_pq]
  exact (congrArg₂ (· ++ ·) hhead_eq htail_eq).trans (List.append_nil _)

theorem bobDonePqPksKg_encTr (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat) (st : TRState) :
    bobDonePqPksKg (encTr tr me stateIdx cLen st) = bobDonePqPksKg tr := by
  unfold bobDonePqPksKg
  rw [encTr_length, list_range_add_kg, List.filterMap_append]
  have htail_eq : (List.range' tr.length 7).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
        | _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi; rw [List.mem_range'_1] at hi
    rw [getEventAt_encTr_pq, getEventAt_eq_none_of_not_lt_kg tr (by omega)]
  have hhead_eq : (List.range tr.length).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
        | _ => none) =
      (List.range tr.length).filterMap (fun i =>
        match tr.getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
        | _ => none) :=
    List.filterMap_congr fun i _ => by rw [getEventAt_encTr_pq]
  exact (congrArg₂ (· ++ ·) hhead_eq htail_eq).trans (List.append_nil _)

theorem opkUsedB_encTr (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) (b : Participant) (opkPk : DY.Bytes) :
    opkUsedB (encTr tr me stateIdx cLen st) b opkPk = opkUsedB tr b opkPk := by
  unfold opkUsedB
  apply Bool.eq_iff_iff.mpr
  change ((List.range (encTr tr me stateIdx cLen st).length).any _ = true) ↔ ((List.range tr.length).any _ = true)
  simp only [List.any_eq_true, List.mem_range, getEventAt_encTr_pq]
  constructor
  · rintro ⟨i, hi, hmatch⟩
    by_cases hilt : i < tr.length
    · exact ⟨i, hilt, hmatch⟩
    · rw [getEventAt_eq_none_of_not_lt_kg tr hilt] at hmatch; cases hmatch
  · rintro ⟨i, hi, hmatch⟩
    exact ⟨i, by rw [encTr_length]; omega, hmatch⟩

private theorem encTr_le_self (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) : tr ≤ encTr tr me stateIdx cLen st := by
  unfold encTr; dsimp only
  exact DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
          (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
            (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))))))

private theorem getEventAt_encTr_tr_ge_cases (tr : ExecTrace) (me : Participant)
    (stateIdx cLen : Nat) (st : TRState) {m : Nat} (hm_ge : tr.length ≤ m) {ev : TREvent}
    (hev : (encTr tr me stateIdx cLen st).getEventAt TREvent m = some ev) :
    ev = DY.Libsignal.TripleRatchet.TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
        (randTerm tr.length 32) ∨
      ev = DY.Libsignal.TripleRatchet.TREvent.MessageKey (st.sessionInfo me) .sender
        (kdfCk st.cks).2 (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cLen)).2.1
        st.ns st.rIdx stateIdx := by
  unfold encTr at hev; dsimp only at hev
  rw [DY.Trace.getEventAt_eq_1] at hev
  rw [at?_append_non_entry _ _ rfl] at hev
  rw [at?_append_non_entry _ _ rfl] at hev
  by_cases hm4 : m = tr.length + 4
  · rw [at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hm4])] at hev
    simp only [Option.some.injEq] at hev
    exact Or.inr hev.symm
  · by_cases hm4_lt : m < tr.length + 4
    · rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
      by_cases hm3 : m = tr.length + 3
      · rw [at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hm3])] at hev
        simp only [Option.some.injEq] at hev
        exact Or.inl hev.symm
      · rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
        rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
            at?_eq_none_of_not_lt tr (by omega)] at hev
        cases hev
    · rw [at?_eq_none_of_not_lt _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
      cases hev

private theorem noNewRecvMKFrom_encTr (tr : ExecTrace) (me q : Participant) (stateIdx cLen : Nat) (st : TRState) :
    Symbolic.Proofs.Swarm.UA.PendingPreKey.NoNewRecvMKFrom q tr.length (encTr tr me stateIdx cLen st) := by
  refine ⟨by rw [encTr_length]; omega, fun m hm_ge _ s seed salt n rIdx par hev => ?_⟩
  rcases getEventAt_encTr_tr_ge_cases tr me stateIdx cLen st hm_ge hev with h | h <;> cases h

private theorem noNewHsFrom_encTr (tr : ExecTrace) (me q : Participant) (stateIdx cLen : Nat) (st : TRState) :
    Symbolic.Proofs.Swarm.UA.PendingPreKey.NoNewHsFrom q tr.length (encTr tr me stateIdx cLen st) := by
  refine ⟨by rw [encTr_length]; omega, fun m hm_ge _ s d hev => ?_⟩
  rw [getEventAt_encTr_comp, getEventAt_eq_none_of_not_lt_kg tr (by omega)] at hev
  cases hev

theorem pendingPreKey_encTr_some {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {me : Participant} {stateIdx cLen : Nat} {st : TRState} {val : DY.Bytes × DY.Bytes}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) (hppk : pendingPreKey tr stateIdx = some val) :
    pendingPreKey (encTr tr me stateIdx cLen st) (tr.length + 5) = some val := by
  have hat := at?_eq_some_of_getLocalState_some hst
  have hat_new := at?_eq_some_of_getLocalState_some (getLocalState_fst_encTr_new tr me stateIdx cLen st)
  exact Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_of_sinfo (handshakeSessionValid_reachable hReach)
    (encTr_le_self tr me stateIdx cLen st)
    hat hcur hat_new rfl (noNewRecvMKFrom_encTr tr me me stateIdx cLen st) hppk

theorem pendingPreKey_encTr_none {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {me : Participant} {stateIdx cLen : Nat} {st : TRState}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hppk : pendingPreKey tr stateIdx = none) :
    pendingPreKey (encTr tr me stateIdx cLen st) (tr.length + 5) = none := by
  have hat := at?_eq_some_of_getLocalState_some hst
  have hi_lt : stateIdx < tr.length := by
    have h := DY.Trace.at?_eq_some_implies_length_le
      (EntryT := DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))
      tr stateIdx
    rw [hat] at h; exact h
  have hat_new := at?_eq_some_of_getLocalState_some (getLocalState_fst_encTr_new tr me stateIdx cLen st)
  have hv := handshakeSessionValid_reachable hReach
  have hle := encTr_le_self tr me stateIdx cLen st
  rw [pendingPreKey_eq_ppkOf hat] at hppk
  rw [pendingPreKey_eq_ppkOf hat_new]
  change (if sessionHasDecrypted (encTr tr me stateIdx cLen st) (st.sessionInfo me) (tr.length + 5) then none
    else Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf (encTr tr me stateIdx cLen st) (st.sessionInfo me)) = none
  cases hdec : sessionHasDecrypted tr (st.sessionInfo me) stateIdx
  · rw [hdec] at hppk; simp only [Bool.false_eq_true, ↓reduceIte] at hppk
    rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf_eq_of_noHs hv hle (noNewHsFrom_encTr tr me me stateIdx cLen st) rfl, hppk]
    simp
  · have hdec' := Symbolic.Proofs.Swarm.UA.PendingPreKey.sessionHasDecrypted_mono_true hle (Nat.le_of_lt hi_lt)
      (by omega : stateIdx ≤ tr.length + 5) hdec
    rw [hdec']; rfl

theorem pendingPreKey_encTr_of_lt_none {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {me q : Participant} {stateIdx cLen idx : Nat} {st st_q : TRState}
    (hq : ((getLocalState q idx : Traceful TRState).run tr).1 = some st_q) (hppk : pendingPreKey tr idx = none) :
    pendingPreKey (encTr tr me stateIdx cLen st) idx = none := by
  have hat := at?_eq_some_of_getLocalState_some hq
  have hi_lt : idx < tr.length := by
    have h := DY.Trace.at?_eq_some_implies_length_le
      (EntryT := DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))
      tr idx
    rw [hat] at h; exact h
  have hat' : ((encTr tr me stateIdx cLen st).at? idx :
        Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))) =
      some ⟨⟨q, st_q⟩⟩ := by
    rw [at?_encTr_of_lt tr me stateIdx cLen st hi_lt]; exact hat
  have hv := handshakeSessionValid_reachable hReach
  have hle := encTr_le_self tr me stateIdx cLen st
  rw [pendingPreKey_eq_ppkOf hat] at hppk
  rw [pendingPreKey_eq_ppkOf hat',
      Symbolic.Proofs.Swarm.UA.PendingPreKey.sessionHasDecrypted_of_le hle (Nat.le_of_lt hi_lt)]
  cases hdec : sessionHasDecrypted tr (st_q.sessionInfo q) idx
  · rw [hdec] at hppk; simp only [Bool.false_eq_true, ↓reduceIte] at hppk ⊢
    rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf_eq_of_noHs hv hle (noNewHsFrom_encTr tr me q stateIdx cLen st) rfl, hppk]
  · simp

theorem pendingPreKey_encTr_of_lt_some {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {me : Participant} {stateIdx cLen idx : Nat} {st : TRState} {val : DY.Bytes × DY.Bytes}
    (hppk : pendingPreKey tr idx = some val) :
    pendingPreKey (encTr tr me stateIdx cLen st) idx = some val :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_mono (handshakeSessionValid_reachable hReach)
    (encTr_le_self tr me stateIdx cLen st) hppk

theorem availableStatesKeygen_encTr_mem {ks : KeygenSetup} {tr : ExecTrace}
    (hle : (setupTraceN ks).length ≤ tr.length) {me : Participant} {stateIdx cLen : Nat} {st st_q : TRState}
    (hmem : st_q ∈ availableStatesKeygen ks (encTr tr me stateIdx cLen st)) :
    st_q ∈ availableStatesKeygen ks tr ∨ st_q = encSt st cLen tr.length := by
  unfold availableStatesKeygen DY.Libsignal.Composed.Refinement.Keygen.storedStatesN at hmem ⊢
  rw [List.mem_map] at hmem
  obtain ⟨ls, hls_mem, rfl⟩ := hmem
  rw [List.mem_filterMap] at hls_mem
  obtain ⟨i, hi_mem, hi_at⟩ := hls_mem
  unfold newIndices at hi_mem
  rw [List.mem_range'_1] at hi_mem
  unfold DY.ExecTrace.getLocalStateAt at hi_at
  rcases hat : ((encTr tr me stateIdx cLen st).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))) with _ | e
  · rw [hat] at hi_at; cases hi_at
  · rw [hat, Option.map_some, Option.some.injEq] at hi_at; subst hi_at
    by_cases hilt : i < tr.length
    · rw [at?_encTr_of_lt tr me stateIdx cLen st hilt] at hat
      refine Or.inl (List.mem_map.mpr ⟨e.st, List.mem_filterMap.mpr ⟨i, ?_, ?_⟩, rfl⟩)
      · unfold newIndices; rw [List.mem_range'_1]; omega
      · unfold DY.ExecTrace.getLocalStateAt; rw [hat]; rfl
    · have hget : ((getLocalState e.st.participant i : Traceful TRState).run
          (encTr tr me stateIdx cLen st)).1 = some e.st.state := by
        rw [Symbolic.Swarm.CREF.SendWire.getLocalState_fst, hat]; simp
      rcases Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_cases tr me e.st.participant
          stateIdx cLen st e.st.state i hget with htr_get | heq
      · have hlt' : i < tr.length := by
          have hat' := at?_eq_some_of_getLocalState_some htr_get
          have h := DY.Trace.at?_eq_some_implies_length_le
            (EntryT := DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))
            tr i
          rw [hat'] at h; exact h
        exact False.elim (hilt hlt')
      · exact Or.inr heq

theorem eventLoggedAt_encTr_skipped_iff (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat) (st : TRState)
    {s : DY.Libsignal.TripleRatchet.SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx src i : Nat} :
    (encTr tr me stateIdx cLen st).EventLoggedAt (SkippedKeyStored s pk n seed rIdx src) i ↔ tr.EventLoggedAt
        (SkippedKeyStored s pk n seed rIdx src) i := by
  constructor
  · intro h
    by_cases hilt : i < tr.length
    · exact (Symbolic.Swarm.CREF.SendWire.eventLoggedAt_encTr_of_lt tr me stateIdx cLen st hilt).mp h
    · have hge : tr.length ≤ i := Nat.le_of_not_lt hilt
      have hget : (encTr tr me stateIdx cLen st).getEventAt TREvent i =
          some (SkippedKeyStored s pk n seed rIdx src) := by
        rw [DY.Trace.getEventAt_eq_1]; rw [DY.Trace.EventLoggedAt_eq_1] at h; rw [h]
      rcases getEventAt_encTr_tr_ge_cases tr me stateIdx cLen st hge hget with h1 | h1 <;> cases h1
  · intro h
    have hilt : i < tr.length := by
      have h1 := DY.Trace.at?_eq_some_implies_length_le (EntryT := DY.ProtocolEvent.ExecEntryT TREvent) tr i
      rw [DY.Trace.EventLoggedAt_eq_1] at h; rw [h] at h1; exact h1
    exact (Symbolic.Swarm.CREF.SendWire.eventLoggedAt_encTr_of_lt tr me stateIdx cLen st hilt).mpr h

theorem roleSnapshots_encTr_kg {ks : KeygenSetup} {tr : ExecTrace} {me : Participant}
    {stateIdx cLen : Nat} {st : TRState} (hrole : ∀ (q : Participant) (st_q : TRState) (i : Nat),
      (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))) =
        some ⟨⟨q, st_q⟩⟩ → st_q.initiator = decide (q = ks.alice))
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st) :
    ∀ (q : Participant) (st_q : TRState) (i : Nat), ((encTr tr me stateIdx cLen st).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))) =
        some ⟨⟨q, st_q⟩⟩ → st_q.initiator = decide (q = ks.alice) := by
  intro q st_q i hat
  have hme_init : st.initiator = decide (me = ks.alice) :=
    hrole me st stateIdx (at?_eq_some_of_getLocalState_some hst)
  by_cases hilt : i < tr.length
  · rw [at?_encTr_of_lt tr me stateIdx cLen st hilt] at hat
    exact hrole q st_q i hat
  · unfold encTr at hat; dsimp only at hat
    rw [at?_append_non_entry _ _ rfl] at hat
    by_cases hi5 : i = tr.length + 5
    · rw [at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hi5])] at hat
      injection hat with h1; injection h1 with h2; injection h2 with hq hst_eq
      subst hq; subst hst_eq; exact hme_init
    · by_cases hi5_lt : i < tr.length + 5
      · rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
        rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
            at?_append_non_entry _ _ rfl,
            at?_append_non_entry _ _ rfl,
            at?_eq_none_of_not_lt tr (by omega)] at hat
        cases hat
      · rw [at?_eq_none_of_not_lt _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
        cases hat

theorem trNsBound_encTr_kg {tr : ExecTrace} {sent : List HwBytes} {me : Participant}
    {stateIdx cLen : Nat} {st : TRState} {body : HwBytes} (hbnd : ∀ (p : Participant) (idx : Nat) (st' : TRState),
      ((getLocalState p idx : Traceful TRState).run tr).1 = some st' →
      st'.ns.toNat ≤ sent.length)
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st) (hns : st.ns ≠ u32Max) :
    ∀ (p : Participant) (idx : Nat) (st' : TRState), ((getLocalState p idx : Traceful TRState).run
        (encTr tr me stateIdx cLen st)).1 = some st' →
      st'.ns.toNat ≤ (sent ++ [body]).length := by
  intro p idx st' hget
  rw [List.length_append, List.length_singleton]
  rcases Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_cases tr me p stateIdx cLen st st' idx hget with
    htr | rfl
  · exact Nat.le_trans (hbnd p idx st' htr) (Nat.le_succ _)
  · have hst_le := hbnd me stateIdx st hst
    have hlt : st.ns.toNat < 4294967295 := by
      have hbd : st.ns.toNat < 4294967296 := st.ns.toBitVec.isLt
      have hne : st.ns.toNat ≠ 4294967295 := fun heq =>
        hns (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
      omega
    have hadd : (st.ns + 1).toNat = st.ns.toNat + 1 :=
      Nat.mod_eq_of_lt (show st.ns.toNat + 1 < 4294967296 by omega)
    dsimp only [encSt]
    omega

private theorem sessionFile_ne_baseKeysFile_snd {a : Address} (hv : ValidCliAddress a) (i : BitVec 32) :
    sessionFile a ≠ baseKeysFile i := by
  intro heq
  have hcon := congrArg Arm64.normalizePath heq
  rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hv,
      Symbolic.Proofs.DyWP.FsBootEnv.norm_baseKeysFile] at hcon
  simp at hcon

private theorem wfPqFor_of_send_step {aA aB : Address}
    (hv : ValidAddressPair aA aB) {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {m coins : HwBytes} {s' : SessionState HwBytes} {msg : SignalMessage}
    (hwf : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hsess : st.session = some (x, g))
    (henc : SessionState.messageEncrypt realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party) m coins g.session = (.ok msg, s')) :
    PqxdhPartyInSpecDomainFor realPEParams aA aB { st with session := some (x, { g with session := s' }) } := by
  let st' : PqParty := { st with session := some (x, { g with session := s' }) }
  obtain ⟨⟨g₁, hR₁, hp₁, hs₁⟩, hgp⟩ := Symbolic.Proofs.DyWP.StepWP.reachablePqxdhSessionFor_of_send hwf hsess henc
  have hmy_valid : ValidCliAddress (addrOfParty aA aB st'.party) := by
    cases st.party <;> [exact hv.1; exact hv.2.1]
  have hpeer_valid : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hv.2.1; exact hv.1]
  have hcap' :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      realPEParams (addrOfParty aA aB st'.party)
      (addrOfParty aA aB st'.party.other)
      (textBytes_validCliAddress_length_le_fileCapBytes_snd hmy_valid)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st'
      (fun x₁ g₁' hs₁' => by
        simp only [st', Option.some.injEq, Prod.mk.injEq] at hs₁'; rcases hs₁' with ⟨rfl, rfl⟩
        exact ⟨g₁, reachablePqxdhSessionWithAddrs_of_for_snd hR₁, hs₁⟩)
  have hfiles' : ∀ f ∈ encodeDirFor realPEParams aA aB st', f.2.length < 2 ^ 31 ∧ ((∀ i, f.1 ≠ baseKeysFile i) →
        f.2.length ≤ fileCapBytes) := fun f hf => by
    have hnbk_le := hcap' f hf
    refine ⟨?_, hnbk_le⟩
    by_cases hbk : ∀ i, f.1 ≠ baseKeysFile i
    · have := hnbk_le hbk; unfold fileCapBytes at this; omega
    · refine (hwf.2.1 f ?_).1
      unfold encodeDirFor at hf ⊢
      simp only [st', hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hf ⊢
      rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact False.elim (hbk fun i => h ▸ sessionFile_ne_baseKeysFile_snd hpeer_valid i)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  refine ⟨fun x₁ g₁' hs₁' => ?_, hfiles', hwf.2.2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hs₁'; rcases hs₁' with ⟨rfl, rfl⟩
  have hmem_s : (sessionFile (addrOfParty aA aB st'.party.other),
      encodeRecordUnderExtras (fun _ => x) { g with session := s' }) ∈
      encodeDirFor realPEParams aA aB st' := by
    unfold encodeDirFor; simp [st']
  exact ⟨⟨g₁, hR₁, hp₁, hs₁⟩, hgp, (hfiles' _ hmem_s).1⟩

private theorem isFreshSendWire_false_of_stampsLt_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {w : DY.Bytes}
    (h : StampsLt interp S g ts w) : isFreshSendWire ts w = false := by
  cases htrue : isFreshSendWire ts w with
  | false => rfl
  | true =>
    unfold isFreshSendWire at htrue
    cases hx : w.view? DY.TrWire.TrWireMsg.SubF with
    | none => rw [hx] at htrue; cases htrue
    | some x =>
      rw [hx] at htrue; dsimp only at htrue
      cases he : x.ciphertext.view? DY.SymEnc.Enc.SubF with
      | none => rw [he] at htrue; cases htrue
      | some e =>
        rw [he] at htrue; dsimp only at htrue
        cases hr : e.msg.view? DY.Random.Random with
        | none => rw [hr] at htrue; cases htrue
        | some r =>
          rw [hr] at htrue; dsimp only at htrue
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htrue
          obtain ⟨hts_eq, hsz_eq⟩ := htrue
          have hpv_x := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF w
          rw [hx] at hpv_x
          unfold StampsLt gamma' at h
          rw [← hpv_x, DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)] at h
          rcases x with ⟨v, rk, c, pc, ct, pq, ev⟩
          dsimp only [concretizeTrWire] at he h
          have hct : Symbolic.Swarm.CREF.TR.FreshSigma.MemoStampsLt ts (DY.Bytes.rec (concretizeAll interp S g) ct) :=
            memoStampsLt_of_mem h (by simp)
          have hpv_e := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
          rw [he] at hpv_e
          rw [← hpv_e, DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym interp)
              (concretizeAll interp S g)] at hct
          rcases e with ⟨k, iv, msg⟩
          dsimp only [DY.Libsignal.Composed.Refinement.concretizeSym] at hr hct
          have hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.MemoStampsLt ts
              (DY.Bytes.rec (concretizeAll interp S g) msg) :=
            memoStampsLt_of_mem hct (by simp)
          have hpv_r := DY.Bytes.pack_view? DY.Random.Random msg
          rw [hr] at hpv_r
          rw [← hpv_r, DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)] at hmsg
          dsimp only [concretizeRandom] at hmsg
          have hsz0 : r.size ≠ 0 := by omega
          simp only [hsz0, ↓reduceIte] at hmsg
          have hlt : r.timestamp < ts :=
            hmsg r.pack r.pack (g.σ r.timestamp r.size) r (List.mem_cons_self ..) (DY.BytesView.view_pack r)
          omega

private theorem vis_nf_of_visStampsLt_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {vis : List VisEntry}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    ∀ v ∈ vis, v.kind = .send → (v.layout = .preKeySend → ∀ ek ct msg pm, v.terms = [ek, ct, msg] →
        parseTrSignalMsg msg = some pm → isFreshSendWire ts pm.wire = false) ∧
      (v.layout = .whisper → ∀ msg pm, v.terms = [msg] →
        parseTrSignalMsg msg = some pm → isFreshSendWire ts pm.wire = false) := by
  intro v hv _
  refine ⟨fun _ ek ct msg pm hterms hpm => ?_, fun _ msg pm hterms hpm => ?_⟩
  · have hmsg_lt : StampsLt interp S g ts msg := (hvis v hv).1 msg (by rw [hterms]; simp)
    have hw_lt : StampsLt interp S g ts pm.wire :=
      (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hmsg_lt hpm).1
    exact isFreshSendWire_false_of_stampsLt_kg hw_lt
  · have hmsg_lt : StampsLt interp S g ts msg := (hvis v hv).1 msg (by rw [hterms]; simp)
    have hw_lt : StampsLt interp S g ts pm.wire :=
      (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hmsg_lt hpm).1
    exact isFreshSendWire_false_of_stampsLt_kg hw_lt

/-! ## 4. Full Shared `send` Slot (`send_step_explained`, `0 ≤ nA, nB ≤ 100`) -/

private theorem step_messageEncryptAbort_ok_false (me : Participant) (stateIdx : Nat) (tr : ExecTrace) :
    (Step.messageEncryptAbort me stateIdx).ok tr = false := by
  have h := stepIn_ok_ss DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stateIdx) tr
  have h1 : (Step.messageEncryptAbort me stateIdx).ok tr =
      ((DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx).run tr).1.isSome := by
    dsimp only [Step.ok, Step.toInput]
    rw [h]
    rfl
  rw [h1]
  unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
  rw [DY.Traceful.run_bind]
  cases hr1 : ((getLocalState me stateIdx : Traceful TRState).run tr) with
  | mk o1 tr1 =>
    cases o1 with
    | none => rfl
    | some _ =>
      dsimp only
      rw [DY.Traceful.run_bind]
      cases hr2 : ((DY.Random.genRand 32 : Traceful DY.Bytes).run tr1) with
      | mk o2 tr2 =>
        cases o2 with
        | none => rfl
        | some _ =>
          dsimp only
          rw [DY.Traceful.run_failure]
          rfl

private theorem step_messageEncrypt_preCond_inv (me : Participant) (stateIdx coinsLen pqIdx : Nat)
    (tr : ExecTrace) (hpre : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr) :
    isCurrentSnapshot tr stateIdx = true :=
  (DY.ReachabilityConfig.HasStep.pf_pre
    (config1 := DY.Libsignal.TripleRatchet.messageEncrypt.reachability) (config2 := reachability)
    (me, stateIdx, coinsLen, pqIdx) tr).mpr hpre

private theorem run_bind_none_snd {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} (h : (x.run tr).1 = none) :
    ((x >>= f).run tr).1 = none := by
  rw [DY.Traceful.run_bind]
  cases hr : x.run tr with
  | mk o t1 =>
    rw [hr] at h; dsimp only at h; subst h; rfl

private theorem run_bind_some_snd {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr₁ : ExecTrace} {a : α} (h : Runs x tr a tr₁) :
    ((x >>= f).run tr).1 = ((f a).run tr₁).1 := by
  rw [DY.Traceful.run_bind]
  rcases h with ⟨h1, h2⟩
  cases hr : x.run tr with
  | mk o t1 =>
    rw [hr] at h1 h2; dsimp only at h1 h2; subst h1; subst h2; rfl

private theorem step_messageEncrypt_ok_inv {me : Participant} {stateIdx coinsLen pqIdx : Nat} {tr : ExecTrace}
    (hpre : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr)
    (hloc : (Step.messageEncrypt me stateIdx coinsLen pqIdx).LocalOk tr)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr = true) :
    pqIdx = tr.length + 2 ∧
    isCurrentSnapshot tr stateIdx = true ∧
    ∃ st : TRState, ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧ st.ns ≠ u32Max ∧
      (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr = encTr tr me stateIdx coinsLen st := by
  have hcur := step_messageEncrypt_preCond_inv me stateIdx coinsLen pqIdx tr hpre
  rw [stepIn_ok_enc] at hok
  have hget_some : ∃ st : TRState, ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st := by
    rcases hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 with
      _ | st
    · exfalso
      unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok
      rw [run_bind_none_snd hst] at hok; cases hok
    · exact ⟨st, rfl⟩
  obtain ⟨st, hst⟩ := hget_some
  have hns : st.ns ≠ u32Max := by
    intro hmax
    unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok
    rw [run_bind_some_snd (runs_getLocalState_ss hst)] at hok
    have hg_none : ((guard (st.ns ≠ u32Max) : Traceful Unit).run tr).1 = none := by
      simp [guard, hmax, DY.Traceful.run_failure]
    rw [run_bind_none_snd hg_none] at hok; cases hok
  rcases hloc.2 with hpq_ok | hpq_abort
  · have hpq_eq : pqIdx = tr.length + 2 := hpq_ok
    subst hpq_eq
    exact ⟨rfl, hcur, st, hst, hns, step_messageEncrypt_next_eq_encTr hst hns⟩
  · exfalso
    have hpq_eq : pqIdx = tr.length + 3 := hpq_abort
    subst hpq_eq
    let tr1 := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
    let tr2 := tr1.append (⟨coinsLen⟩ : DY.Random.ExecEntryT)
    let tr3 := tr2.append
      (⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ : DY.Network.ExecEntryT)
    have hlen1 : tr1.length = tr.length + 1 := by simp only [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hlen3 : tr3.length = tr.length + 3 := by
      simp only [tr3, tr2, tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hnone3 : (tr3.at? (tr.length + 3) : Option DY.Network.ExecEntryT) = none :=
      at?_eq_none_of_not_lt tr3 (by omega)
    have hrecv_none : ((DY.Network.receiveMessage (tr.length + 3) : Traceful DY.Bytes).run tr3).1 = none := by
      simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1]
      rw [DY.Traceful.run_bind, DY.Traceful.run_mk, hnone3]
    unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok
    rw [run_bind_some_snd (runs_getLocalState_ss hst), run_bind_some_snd (Symbolic.Swarm.CREF.TR.Runs.guard _ hns),
        run_bind_some_snd (Symbolic.Swarm.CREF.TR.Runs.genRand tr 32),
        run_bind_some_snd (by simpa only [hlen1] using Symbolic.Swarm.CREF.TR.Runs.genRand tr1 coinsLen),
        run_bind_some_snd (sendMessage tr2 _),
        run_bind_none_snd hrecv_none] at hok
    cases hok

private theorem sessionToRecordRecPending_aliceBaseKey (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (sessionToRecordRecPending s).current.aliceBaseKey = s.aliceBaseKey := rfl

private theorem sessionToRecordRecPending_pqRatchetState (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (sessionToRecordRecPending s).current.pqRatchetState = s.state.pqRatchetState := rfl

private theorem sessionToRecordRecPending_pendingKyberPreKey (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (sessionToRecordRecPending s).current.pendingKyberPreKey =
      s.pendingKyberPreKey.map fun k => (encPendingKyber k, []) := rfl

private theorem sessionToRecordRecPending_previous (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (sessionToRecordRecPending s).previous = [] := rfl

private theorem sessionToRecordRecPending_pendingPreKey (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (sessionToRecordRecPending s).current.pendingPreKey = s.pendingPreKey.map fun p => (encPendingPreKey p, []) := rfl

private theorem pqSession_aliceBaseKey_eq (x : RecordExtras) (g : GhostState HwBytes) :
    (pqSession x g).aliceBaseKey = x.aliceBaseKey := rfl

private theorem pqSession_pqRatchetState_eq (x : RecordExtras) (g : GhostState HwBytes) :
    (pqSession x g).state.pqRatchetState = g.session.pqRatchetState := rfl

private theorem pqSession_pendingPreKey_eq (x : RecordExtras) (g : GhostState HwBytes) :
    (pqSession x g).pendingPreKey = if g.session.pendingPreKey then some x.pending else none := rfl

private theorem pqSession_pendingKyberPreKey_eq (x : RecordExtras) (g : GhostState HwBytes) :
    (pqSession x g).pendingKyberPreKey = if g.session.pendingPreKey then x.kyber else none := rfl

private theorem sessionToRecordRecPending_receiverChains_eq (s₁ s₂ : CryptoGames.LibsignalSessionApi.Session HwBytes)
    (h : s₁.state.receiverChains = s₂.state.receiverChains) :
    (sessionToRecordRecPending s₁).current.receiverChains =
      (sessionToRecordRecPending s₂).current.receiverChains := by
  unfold sessionToRecordRecPending sessionToSessionRec
  dsimp only
  rw [h]

private theorem normPending_sessionToRecordRecPending (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    normPending (sessionToRecordRecPending s) = sessionToRecordRecPending s := by
  unfold normPending Symbolic.Swarm.CREF.TR.normPendingS sessionToRecordRecPending
  cases s.pendingPreKey <;> cases s.pendingKyberPreKey <;> simp

private theorem normPending_previous_snd (r : RecordRec) : (normPending r).previous = r.previous := rfl

private theorem normPending_aliceBaseKey_snd (r : RecordRec) :
    (normPending r).current.aliceBaseKey = r.current.aliceBaseKey := rfl

private theorem normPending_receiverChains_snd (r : RecordRec) :
    (normPending r).current.receiverChains = r.current.receiverChains := rfl

private theorem normPending_pendingKyberPreKey_none_iff_snd (r : RecordRec) :
    (normPending r).current.pendingKyberPreKey = none ↔ r.current.pendingKyberPreKey = none := by
  unfold normPending Symbolic.Swarm.CREF.TR.normPendingS
  cases r.current.pendingKyberPreKey <;> simp

private theorem stateRel_normPending_iff_snd {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {st : TRState} {r : RecordRec} :
    StateRel interp S g st (normPending r) ↔ StateRel interp S g st r := Iff.rfl

private theorem stateRel_extract_rr_snd {interp : ExternInterpretation} {g : Ghost}
    {st_m : TRState} {x : RecordExtras} {g_st : GhostState HwBytes} {sc : SenderChain} {remote : IdentityKey}
    (hrel : StateRel interp (realOpaqueSem interp) g st_m (sessionToRecordRecPending (pqSession x g_st)))
    (hks : TRKeyShape interp (realOpaqueSem interp) g st_m) (hsc : g_st.session.senderChain = some sc)
    (hrem : g_st.session.remoteIdentity = some remote) :
    gamma interp (realOpaqueSem interp) g st_m.spqr = g_st.session.pqRatchetState ∧
    sc.chainKey.index = st_m.ns.toBitVec ∧
    keyToBytes32 sc.chainKey.key = gamma interp (realOpaqueSem interp) g st_m.cks ∧
    sc.ratchetKey.publicKey.bytes.toList = gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st_m.dhs) ∧
    g_st.session.previousCounter = st_m.pn.toBitVec ∧
    g_st.session.localIdentity.serialize = gamma interp (realOpaqueSem interp) g st_m.myIk ∧
    remote.serialize = gamma interp (realOpaqueSem interp) g st_m.peerIk := by
  have h2 := hrel.2
  have hpq : gamma interp (realOpaqueSem interp) g st_m.spqr = g_st.session.pqRatchetState := by
    have h := congrArg DY.Libsignal.Rust.SessionRec.pqRatchetState h2
    exact h.symm
  have hpctr : g_st.session.previousCounter = st_m.pn.toBitVec :=
    congrArg DY.Libsignal.Rust.SessionRec.previousCounter h2
  have hloc : g_st.session.localIdentity.serialize = gamma interp (realOpaqueSem interp) g st_m.myIk := by
    have h := congrArg DY.Libsignal.Rust.SessionRec.localIdentityPublic h2
    dsimp only [eraseSkipped, eraseUnmodelled, sessionOf, sessionToRecordRecPending,
      sessionToSessionRec, pqSession] at h
    exact h.trans hks.myIk_ser
  have hrem_ser : remote.serialize = gamma interp (realOpaqueSem interp) g st_m.peerIk := by
    have h := congrArg DY.Libsignal.Rust.SessionRec.remoteIdentityPublic h2
    dsimp only [eraseSkipped, eraseUnmodelled, sessionOf, sessionToRecordRecPending,
      sessionToSessionRec, pqSession] at h
    rw [hrem] at h
    exact h.trans hks.peerIk_ser
  have hsc_eq := congrArg DY.Libsignal.Rust.SessionRec.senderChain h2
  dsimp only [eraseSkipped, eraseUnmodelled, sessionOf, sessionToRecordRecPending,
    sessionToSessionRec, pqSession] at hsc_eq
  rw [hsc] at hsc_eq
  simp only [Option.map_some, Option.some.injEq] at hsc_eq
  have hck := congrArg DY.Libsignal.Rust.ChainRec.chainKey hsc_eq
  dsimp only [Swarm.Phase0WholeFunctionBridge.senderChainToChainRec] at hck
  simp only [Option.some.injEq, Prod.mk.injEq] at hck
  have hrk := congrArg DY.Libsignal.Rust.ChainRec.senderRatchetKey hsc_eq
  dsimp only [Swarm.Phase0WholeFunctionBridge.senderChainToChainRec,
    PublicKey.serialize, Symbolic.Swarm.CREF.TR.serializedKey] at hrk
  have hrk_tl := (List.cons.inj hrk).2
  have hdh : gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st_m.dhs) =
      (interp DY.Libsignal.Refinement.x25519PublicKeySymbol
        [clamp (gamma interp (realOpaqueSem interp) g st_m.dhs)]).getD [] := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_dhPk_kg]
    rfl
  exact ⟨hpq, hck.1, hck.2, hrk_tl.trans hdh.symm, hpctr, hloc, hrem_ser⟩

private theorem recordCanonical_Q_unique_session {bs : HwBytes}
    {s₁ s₂ : CryptoGames.LibsignalSessionApi.Session HwBytes} (hlen : bs.length < 2 ^ 63)
    (h1 : slots_RecordCanonical_Q slots_NonEmptyV1Q bs s₁) (h2 : slots_RecordCanonical_Q slots_NonEmptyV1Q bs s₂) :
    sessionToRecordRecPending s₁ = sessionToRecordRecPending s₂ := by
  have hlt1 : (encodeRecord ⟨some s₁⟩).length < 2 ^ 63 := by
    rw [← h1.1]; exact hlen
  have hlt2 : (encodeRecord ⟨some s₂⟩).length < 2 ^ 63 := by
    rw [← h2.1]; exact hlen
  have hr1 : bs = DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending s₁) :=
    h1.1.trans (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s₁ hlt1).symm
  have hr2 : bs = DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending s₂) :=
    h2.1.trans (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s₂ hlt2).symm
  have hnp := recordBytes_injective (hr1.symm.trans hr2)
  rwa [normPending_sessionToRecordRecPending, normPending_sessionToRecordRecPending] at hnp

private theorem encPendingKyber_inj_snd {k₁ k₂ : CryptoGames.LibsignalSessionApi.PendingKyberPreKey}
    (h : encPendingKyber k₁ = encPendingKyber k₂) :
    k₁ = k₂ := by
  unfold encPendingKyber at h
  have hbytes_head : ∀ bs : HwBytes, (bytesField 2 bs).head? ≠ some 0x08#8 := fun bs => by
    unfold bytesField lenField
    split
    · simp
    · change (0x12#8 :: _).head? ≠ some 0x08#8; simp
  have h1 : k₁.preKeyId = k₂.preKeyId ∧ bytesField 2 k₁.ciphertext = bytesField 2 k₂.ciphertext := by
    unfold CryptoVerification.E2E.Record.uint32Field at h
    by_cases hz1 : k₁.preKeyId = 0 <;> by_cases hz2 : k₂.preKeyId = 0
    · simp only [hz1, hz2, ↓reduceIte, List.nil_append] at h
      exact ⟨hz1.trans hz2.symm, h⟩
    · simp only [hz1, hz2, ↓reduceIte, List.nil_append] at h
      exfalso
      have hh := congrArg List.head? h
      change (bytesField 2 k₁.ciphertext).head? = some 0x08#8 at hh
      exact hbytes_head k₁.ciphertext hh
    · simp only [hz1, hz2, ↓reduceIte, List.nil_append] at h
      exfalso
      have hh := congrArg List.head? h
      change some 0x08#8 = (bytesField 2 k₂.ciphertext).head? at hh
      exact hbytes_head k₂.ciphertext hh.symm
    · simp only [hz1, hz2, ↓reduceIte, List.append_assoc] at h
      have hk := encodeKey_append_inj h
      obtain ⟨hv, hrest⟩ := encodeVarint_append_inj hk
      exact ⟨CryptoVerification.SignalSession.SM.RecordInj.uint32_setWidth64_inj hv, hrest⟩
  obtain ⟨hid, hrest⟩ := h1
  have hct : k₁.ciphertext = k₂.ciphertext := by
    unfold bytesField lenField at hrest
    by_cases he1 : k₁.ciphertext = [] <;> by_cases he2 : k₂.ciphertext = []
    · exact he1.trans he2.symm
    · simp only [he1, he2, ↓reduceIte] at hrest
      have hh := congrArg List.head? hrest
      change none = some 0x12#8 at hh; cases hh
    · simp only [he1, he2, ↓reduceIte] at hrest
      have hh := congrArg List.head? hrest
      change some 0x12#8 = none at hh; cases hh
    · simp only [he1, he2, ↓reduceIte, List.append_assoc] at hrest
      have hk := encodeKey_append_inj hrest
      exact (encodeVarint_append_inj hk).2
  cases k₁; cases k₂; cases hid; cases hct; rfl

private theorem signExtend32_64_inj_snd {a b : BitVec 32} (h : a.signExtend 64 = b.signExtend 64) : a = b := by
  ext i hi
  have h1 := congrArg (fun x : BitVec 64 => x[i]'(by omega)) h
  simpa [BitVec.getElem_signExtend, hi] using h1

private theorem encPendingPreKey_inj_ts0_snd {p₁ p₂ : PendingPreKey}
    (ht1 : p₁.timestamp = 0#64) (ht2 : p₂.timestamp = 0#64) (h : encPendingPreKey p₁ = encPendingPreKey p₂) :
    p₁ = p₂ := by
  unfold encPendingPreKey at h
  have hu0 : CryptoVerification.E2E.Record.uint64Field 4 0#64 = [] := rfl
  rw [ht1, ht2, hu0, List.append_nil, List.append_nil] at h
  have hbk1_len : p₁.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hbk2_len : p₂.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hbf : ∀ p : PendingPreKey, bytesField 2 p.baseKey.serialize =
        [0x12#8, 0x21#8] ++ p.baseKey.serialize := fun p => by
    have hl : p.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
    have hne : p.baseKey.serialize ≠ [] := by intro he; rw [he] at hl; cases hl
    unfold bytesField lenField
    simp only [hne, ↓reduceIte, hl]
    change (encodeKey 2 .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 33)) ++ p.baseKey.serialize = _
    rfl
  rw [hbf p₁, hbf p₂] at h
  have hpk_and_rest : p₁.preKeyId = p₂.preKeyId ∧ ([0x12#8, 0x21#8] ++ p₁.baseKey.serialize) ++
        int32Field 3 p₁.signedPreKeyId =
      ([0x12#8, 0x21#8] ++ p₂.baseKey.serialize) ++ int32Field 3 p₂.signedPreKeyId := by
    cases ho1 : p₁.preKeyId <;> cases ho2 : p₂.preKeyId
    · rw [ho1, ho2] at h
      exact ⟨rfl, by simpa [optUint32Field] using h⟩
    · exfalso
      rw [ho1, ho2] at h
      simp only [optUint32Field, List.nil_append, List.append_assoc, List.cons_append] at h
      have hhead := congrArg List.head? h
      change some 0x12#8 = some 0x08#8 at hhead
      cases hhead
    · exfalso
      rw [ho1, ho2] at h
      simp only [optUint32Field, List.nil_append, List.append_assoc, List.cons_append] at h
      have hhead := congrArg List.head? h
      change some 0x08#8 = some 0x12#8 at hhead
      cases hhead
    · rename_i v1 v2
      rw [ho1, ho2] at h
      simp only [optUint32Field, List.append_assoc] at h
      have h1 := encodeKey_append_inj h
      obtain ⟨hv, hrest⟩ := encodeVarint_append_inj h1
      have hv_eq := CryptoVerification.SignalSession.SM.RecordInj.uint32_setWidth64_inj hv
      subst hv_eq
      exact ⟨rfl, by simpa [List.append_assoc] using hrest⟩
  obtain ⟨hpre_eq, hrest⟩ := hpk_and_rest
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hrest
  obtain ⟨hbk_ser, hint_eq⟩ := List.append_inj hrest (by rw [hbk1_len, hbk2_len])
  have hbk_eq := CryptoVerification.SignalSession.SM.RecordInj.publicKey_serialize_inj hbk_ser
  have hspk_eq : p₁.signedPreKeyId = p₂.signedPreKeyId := by
    unfold int32Field at hint_eq
    by_cases hz1 : p₁.signedPreKeyId = 0 <;> by_cases hz2 : p₂.signedPreKeyId = 0
    · exact hz1.trans hz2.symm
    · simp only [hz1, ↓reduceIte, hz2] at hint_eq
      have hne : encodeKey 3 .varint ++ encodeVarint (p₂.signedPreKeyId.signExtend 64) ≠ [] := by
        change (0x18#8 :: _) ≠ []; simp
      exact False.elim (hne hint_eq.symm)
    · simp only [hz1, ↓reduceIte, hz2] at hint_eq
      have hne : encodeKey 3 .varint ++ encodeVarint (p₁.signedPreKeyId.signExtend 64) ≠ [] := by
        change (0x18#8 :: _) ≠ []; simp
      exact False.elim (hne hint_eq)
    · simp only [hz1, hz2, ↓reduceIte] at hint_eq
      have h1 := encodeKey_append_inj hint_eq
      have h2 := (encodeVarint_append_inj (r₁ := []) (r₂ := []) (by simpa using h1)).1
      exact signExtend32_64_inj_snd h2
  cases p₁; cases p₂
  simp only at ht1 ht2 hpre_eq hbk_eq hspk_eq
  subst ht1; subst ht2; subst hpre_eq; subst hbk_eq; subst hspk_eq; rfl

private theorem preKeyWire_msg_inj_snd {preKeyId : Option (BitVec 32)} {spkId kpkId regId : BitVec 32}
    {ik ek ct m₁ m₂ : HwBytes} (h : preKeyWire preKeyId spkId kpkId regId ik ek ct m₁ =
      preKeyWire preKeyId spkId kpkId regId ik ek ct m₂) :
    m₁ = m₂ := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode at h
  injection h with _ h1
  injection h1 with _ h2
  have h3 := List.append_cancel_left (by simpa [List.append_assoc] using h2 : (encodeUint32Field 1 preKeyId ++
      encodeBytesField 2 (some (0x05#8 :: ek)) ++
      encodeBytesField 3 (some ik)) ++
      (encodeBytesField 4 (some m₁) ++ (encodeUint32Field 5 (some regId) ++ encodeUint32Field 6 (some spkId) ++
          encodeUint32Field 7 (some kpkId) ++
          encodeBytesField 8 (some (0x08#8 :: ct)))) =
    (encodeUint32Field 1 preKeyId ++ encodeBytesField 2 (some (0x05#8 :: ek)) ++ encodeBytesField 3 (some ik)) ++
      (encodeBytesField 4 (some m₂) ++ (encodeUint32Field 5 (some regId) ++ encodeUint32Field 6 (some spkId) ++
          encodeUint32Field 7 (some kpkId) ++
          encodeBytesField 8 (some (0x08#8 :: ct)))))
  have h4 := List.append_cancel_right h3
  unfold encodeBytesField at h4
  have h5 := List.append_cancel_left (by simpa [List.append_assoc] using h4 :
    encodeKey 4 .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 m₁.length) ++ m₁) =
    encodeKey 4 .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 m₂.length) ++ m₂))
  exact (encodeVarint_append_inj h5).2

private theorem toByteVec_toList_32_snd {bs : HwBytes} (hlen : bs.length = 32) : (toByteVec 32 bs).toList = bs := by
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi32 : i < 32 := by simpa using hi
  simp [toByteVec, List.getElem?_eq_getElem (by omega : i < bs.length)]

private theorem keyPairOf_pubKey_clamp_eq_pubBytes_snd {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {bs : HwBytes} (hlen : bs.length = 32) :
    (CryptoVerification.E2E.keyPairOf realPEParams.C (toByteVec 32 (clamp bs))).publicKey.bytes.toList =
      pubBytes interp (clamp bs) := by
  have hcl_len : (clamp bs).length = 32 := by
    unfold clamp
    simp [hlen]
  have hcl_cl : clamp (clamp bs) = clamp bs := by
    have hcb0 : ∀ b : BitVec 8, (b &&& 248#8) &&& 248#8 = b &&& 248#8 := by decide
    have hcb31 : ∀ b : BitVec 8, ((b &&& 127#8 ||| 64#8) &&& 127#8) ||| 64#8 = b &&& 127#8 ||| 64#8 := by decide
    unfold clamp
    simp only [hlen, ↓reduceIte, List.length_mapIdx]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_mapIdx]
    unfold clampByte
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte]; exact hcb0 _
    · by_cases h31 : i = 31
      · simp only [h31, ↓reduceIte]; exact hcb31 _
      · simp [h0, h31]
  have hcs : ∀ v : List.Vector (BitVec 8) 32, (clampScalar v).toList = clamp v.toList := fun v => by
    rcases v with ⟨l, hl⟩
    unfold clampScalar clamp
    simp only [List.Vector.toList, hl, ↓reduceIte]
    refine List.ext_getElem (by simp [hl]) fun i hi _ => ?_
    have hi32 : i < 32 := by simpa [hl] using hi
    simp only [List.Vector.set, List.Vector.get, List.getElem_mapIdx]
    by_cases h31 : i = 31
    · subst h31
      simp only [clampByte, OfNat.ofNat_ne_zero, ↓reduceIte]
      change ((l.set 0 (l.get (Fin.cast hl.symm 0) &&& 248#8)).set 31
        (l.get (Fin.cast hl.symm 31) &&& 127#8 ||| 64#8))[31]'(by simp [hl]) =
        l[31]'(by omega) &&& 127#8 ||| 64#8
      simp [List.getElem_set_self, List.get_eq_getElem]
    · rw [List.getElem_set_ne (by omega)]
      by_cases h0 : i = 0
      · subst h0
        simp only [clampByte, ↓reduceIte]
        change (l.set 0 (l.get (Fin.cast hl.symm 0) &&& 248#8))[0]'(by simp [hl]) = l[0]'(by omega) &&& 248#8
        simp [List.getElem_set_self, List.get_eq_getElem]
      · rw [List.getElem_set_ne (by omega)]
        simp [clampByte, h0, h31]
  have hcl_idem : clampScalar (toByteVec 32 (clamp bs)) = toByteVec 32 (clamp bs) := by
    apply List.Vector.eq
    rw [hcs, toByteVec_toList_32_snd hcl_len, hcl_cl]
  have hpk := hmatch.2.2.2.2.1 (toByteVec 32 (clamp bs))
  unfold CryptoVerification.E2E.keyPairOf pubBytes
  simp only [hcl_idem, hcl_cl]
  rw [← toByteVec_toList_32_snd hcl_len, hpk]
  rfl

private theorem gamma_randTerm_zero_snd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) :
    gamma interp S g (randTerm ts 0) = [] := by
  unfold gamma gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  rfl

private theorem isCurrentSnapshot_of_le_encTr_snd {tr : ExecTrace} {me : Participant}
    {stateIdx cLen idx : Nat} {st : TRState} (hlt : idx < tr.length)
    (hcur : isCurrentSnapshot (encTr tr me stateIdx cLen st) idx = true) :
    isCurrentSnapshot tr idx = true := by
  unfold isCurrentSnapshot at hcur ⊢
  have hat_eq : ∀ k, k < tr.length → getStoredLocalStateAt? TRState (encTr tr me stateIdx cLen st) k =
        getStoredLocalStateAt? TRState tr k := fun k hk => by
    unfold getStoredLocalStateAt?
    rw [at?_encTr_of_lt tr me stateIdx cLen st hk]
  rw [hat_eq idx hlt] at hcur
  cases hst : getStoredLocalStateAt? TRState tr idx with
  | none => rw [hst] at hcur; cases hcur
  | some s =>
    rw [hst] at hcur; dsimp only at hcur ⊢
    rw [List.all_eq_true] at hcur ⊢
    intro j hj
    rw [List.mem_range'_1] at hj
    have hj_lt : j < tr.length := by omega
    have hj_in : j ∈ List.range' (idx + 1) ((encTr tr me stateIdx cLen st).length - (idx + 1)) := by
      rw [List.mem_range'_1, encTr_length]; omega
    have h1 := hcur j hj_in
    rwa [hat_eq j hj_lt] at h1

private theorem getMessageSentAt_of_le_snd {t t' : ExecTrace} (hle : t ≤ t') {i : Nat} {m : DY.Bytes}
    (h : t.getMessageSentAt i = some m) : t'.getMessageSentAt i = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1] at h ⊢
  cases hat : (t.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h
    rw [Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hat]
    exact h

private theorem lt_of_getLocalState_encTr_ne_snd {tr : ExecTrace} {me q : Participant}
    {stateIdx cLen idx : Nat} {st st_q : TRState} (hq : q ≠ me) (h : ((getLocalState q idx : Traceful TRState).run
      (encTr tr me stateIdx cLen st)).1 = some st_q) :
    idx < tr.length := by
  have hat := at?_eq_some_of_getLocalState_some h
  by_contra hge
  unfold encTr at hat; dsimp only at hat
  rw [at?_append_non_entry _ _ rfl] at hat
  by_cases hi5 : idx = tr.length + 5
  · rw [at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hi5])] at hat
    injection hat with h1; injection h1 with h2; injection h2 with hq_eq _
    exact hq hq_eq.symm
  · by_cases hi5_lt : idx < tr.length + 5
    · rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
      rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
          at?_append_non_entry _ _ rfl,
          at?_append_non_entry _ _ rfl,
          at?_eq_none_of_not_lt tr (by omega)] at hat
      cases hat
    · rw [at?_eq_none_of_not_lt _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
      cases hat

private theorem normPending_and_stateRel_of_recInv_snd {interp : ExternInterpretation}
    {g : Ghost} {st_m : TRState} {rec_w : RecordRec} {x : RecordExtras} {g_st : GhostState HwBytes}
    (hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_st = DY.Libsignal.Composed.Refinement.recordBytes
        (sessionToRecordRecPending (pqSession x g_st)))
    (hdisj : encodeRecordUnderExtras (fun _ => x) g_st = DY.Libsignal.Composed.Refinement.recordBytes rec_w ∨
      ∃ rr', encodeRecordUnderExtras (fun _ => x) g_st =
        DY.Libsignal.Composed.Refinement.recordBytes rr' ∧ rec_w = { rr' with previous := [] })
    (hrel_w : StateRel interp (realOpaqueSem interp) g st_m rec_w) :
    let rr₀ := sessionToRecordRecPending (pqSession x g_st)
    normPending rec_w = rr₀ ∧
    StateRel interp (realOpaqueSem interp) g st_m rr₀ ∧
    rec_w.current.receiverChains = rr₀.current.receiverChains := by
  intro rr₀
  have hnp_rec_w : normPending rec_w = rr₀ := by
    rcases hdisj with hrb | ⟨rr', hrb', rfl⟩
    · rw [hrec₀_rb] at hrb
      have hnp := recordBytes_injective hrb
      rw [show normPending rr₀ = rr₀ from normPending_sessionToRecordRecPending _] at hnp
      exact hnp.symm
    · rw [hrec₀_rb] at hrb'
      have hnp := recordBytes_injective hrb'
      rw [show normPending rr₀ = rr₀ from normPending_sessionToRecordRecPending _] at hnp
      have hprev' : rr'.previous = [] := by
        have := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
        rw [normPending_previous_snd, sessionToRecordRecPending_previous] at this; exact this.symm
      have hrr'_eq : ({ rr' with previous := [] } : RecordRec) = rr' := by
        cases rr'; simp only at hprev'; subst hprev'; rfl
      rw [hrr'_eq]; exact hnp.symm
  exact ⟨hnp_rec_w, hnp_rec_w ▸ stateRel_normPending_iff_snd.mpr hrel_w,
    by rw [← normPending_receiverChains_snd rec_w, hnp_rec_w]⟩

private theorem pendingPreKey_none_of_recCanon_false_snd {interp : ExternInterpretation}
    {ks : KeygenSetup} {g : Ghost} {tr : ExecTrace} {initIds : Option BundlePreKeyIdsKg}
    {p : Participant} {x : RecordExtras} {g_st : GhostState HwBytes} {st_m : TRState} {stateIdx : Nat}
    (hrc : Symbolic.Proofs.Keygen.SlotEnv.RecordCanonOrPendingKg interp ks (realOpaqueSem interp)
      g tr initIds p (encodeRecordUnderExtras (fun _ => x) g_st))
    (hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_st = DY.Libsignal.Composed.Refinement.recordBytes
        (sessionToRecordRecPending (pqSession x g_st)))
    (hrec₀_lt63 : (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 63) (hcanon₀ : slots_RecordCanonical_Q
      slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g_st)
      (pqSession x g_st))
    (hst_m : ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st_m)
    (hcur_m : isCurrentSnapshot tr stateIdx = true) (hpp : g_st.session.pendingPreKey = false) :
    pendingPreKey tr stateIdx = none := by
  rcases hrc with ⟨_, hpp_tr⟩ | ⟨_, halice⟩ | ⟨rr', hrb', hprev', _⟩
  · exact hpp_tr st_m stateIdx hst_m hcur_m
  · exfalso
    obtain ⟨sess₀, _, _, _, _, _, _, _, _, _, _, hcan_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpp_s, _⟩ := halice
    have hpp_eq := congrArg (fun r => r.current.pendingPreKey) (recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s)
    rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
        pqSession_pendingPreKey_eq, hpp, hpp_s] at hpp_eq; simp at hpp_eq
  · exfalso
    rw [hrec₀_rb] at hrb'
    have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous (recordBytes_injective hrb')
    rw [normPending_previous_snd, normPending_previous_snd, sessionToRecordRecPending_previous] at hprev_eq
    exact hprev' hprev_eq.symm

private theorem aliceInitPending_of_recCanon_true_snd {interp : ExternInterpretation}
    {ks : KeygenSetup} {g : Ghost} {tr : ExecTrace} {initIds : Option BundlePreKeyIdsKg}
    {p : Participant} {x : RecordExtras} {g_st : GhostState HwBytes}
    (hrc : Symbolic.Proofs.Keygen.SlotEnv.RecordCanonOrPendingKg interp ks (realOpaqueSem interp)
      g tr initIds p (encodeRecordUnderExtras (fun _ => x) g_st))
    (hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_st = DY.Libsignal.Composed.Refinement.recordBytes
        (sessionToRecordRecPending (pqSession x g_st)))
    (hrec₀_lt32 : (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20)
    (hcanon₀ : slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g_st)
      (pqSession x g_st))
    (hpp : g_st.session.pendingPreKey = true) :
    p = ks.alice ∧
    Symbolic.Proofs.Keygen.SlotEnv.AliceInitPendingKg interp ks (realOpaqueSem interp) g tr initIds
      (encodeRecordUnderExtras (fun _ => x) g_st) := by
  rcases hrc with ⟨hsteady, _⟩ | ⟨hca, halice⟩ | ⟨rr', hrb', hprev', _⟩
  · exfalso
    obtain ⟨sess₀, hcan_s, _, _, _, _, hpp_none, _, _⟩ := hsteady hrec₀_lt32
    have hpp_eq := congrArg (fun r => r.current.pendingPreKey) (recordCanonical_Q_unique_session (by omega) hcanon₀ hcan_s)
    rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
        pqSession_pendingPreKey_eq, hpp, hpp_none] at hpp_eq; simp at hpp_eq
  · exact ⟨hca, halice⟩
  · exfalso
    rw [hrec₀_rb] at hrb'
    have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous (recordBytes_injective hrb')
    rw [normPending_previous_snd, normPending_previous_snd, sessionToRecordRecPending_previous] at hprev_eq
    exact hprev' hprev_eq.symm

private theorem aliceInitPending_extract_extras_snd {ks : KeygenSetup} {x : RecordExtras} {g_st : GhostState HwBytes}
    {sess₀ : CryptoGames.LibsignalSessionApi.Session HwBytes} {items₀ : PendingPreKey}
    {kpk₀ : CryptoGames.LibsignalSessionApi.PendingKyberPreKey}
    (hrec₀_lt63 : (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 63) (hcanon₀ : slots_RecordCanonical_Q
      slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g_st)
      (pqSession x g_st))
    (hcan_s : slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g_st) sess₀)
    (hpp : g_st.session.pendingPreKey = true) (hts0_x : x.pending.timestamp = 0#64)
    (hreg_s : sess₀.localRegistrationId = keygenRegId ks.coinsA) (hpp_s : sess₀.pendingPreKey = some items₀)
    (hts0_s : items₀.timestamp = 0#64) (hkpk_s : sess₀.pendingKyberPreKey = some kpk₀) :
    x.pending = items₀ ∧ x.kyber = some kpk₀ ∧ x.localRegistrationId = keygenRegId ks.coinsA := by
  have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
  have hpp_eq : x.pending = items₀ := by
    have h := congrArg (fun r => r.current.pendingPreKey) heq_rr
    rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
        pqSession_pendingPreKey_eq, hpp, hpp_s] at h
    simp only [↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact encPendingPreKey_inj_ts0_snd hts0_x hts0_s h.1
  have hxk_eq : x.kyber = some kpk₀ := by
    have h := congrArg (fun r => r.current.pendingKyberPreKey) heq_rr
    rw [sessionToRecordRecPending_pendingKyberPreKey, sessionToRecordRecPending_pendingKyberPreKey,
        pqSession_pendingKyberPreKey_eq, hpp, hkpk_s] at h
    simp only [↓reduceIte] at h
    cases hxk : x.kyber with
    | none => rw [hxk] at h; cases h
    | some kpk =>
      rw [hxk] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [encPendingKyber_inj_snd h.1]
  have hreg_eq : x.localRegistrationId = keygenRegId ks.coinsA :=
    (congrArg (fun r => r.current.localRegistrationId) heq_rr).trans hreg_s
  exact ⟨hpp_eq, hxk_eq, hreg_eq⟩

private theorem encryptAddresses_and_innerMsg_snd {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {p : Participant} {st : PqParty} {d : DirectorySnapshot}
    {x : RecordExtras} {g_st : GhostState HwBytes} {sc : SenderChain} {remote : IdentityKey}
    {salt? : Salt} {pqMsg pt : HwBytes} {innerMsg : SignalMessage}
    (hP : PartyInvFor interp realPEParams ks accepted p st d) (hsess : st.session = some (x, g_st))
    (h_ver4 : g_st.session.sessionVersion = 4#32)
    (hinner_eq : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec
      (BitVec.ofNat 8 g_st.session.version.toNat)
      ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
      (g_st.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party))
      sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
      (aesCbcEncrypt realCrypto.E ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv pt)
      g_st.session.localIdentity remote pqMsg)
    (hca_if : g_st.session.pendingPreKey = true → p = ks.alice) :
    let addrs : Option HwBytes := if g_st.session.pendingPreKey then some (serializeAddresses ks.aliceAddr ks.bobAddr) else none
    innerMsg = SignalMessage.new realCrypto.F protoSignalCodec 4#8
      ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey addrs
      sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
      (aesCbcEncrypt realCrypto.E ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv pt)
      g_st.session.localIdentity remote pqMsg ∧
    (∀ a, addrs = some a → a.length = 36) := by
  intro addrs
  have haddr_eq : g_st.session.encryptAddresses
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party) = addrs := by
    unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses
    cases hpp : g_st.session.pendingPreKey with
    | false => simp [addrs, hpp]
    | true =>
      have hgp : g_st.party = .A := by
        rw [(hP.session_reach x g_st hsess).2, hP.party_eq, hca_if hpp]
        simp [Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf]
      simp only [addrs, hpp, ↓reduceIte, hgp, pqxdhSessionParamsFor]
      exact LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
        hwf.2.1.1 hwf.2.1.2.1
  have hv : g_st.session.version = 4#32 := by simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
  refine ⟨by rw [hinner_eq, haddr_eq, hv]; rfl, fun a ha => ?_⟩
  dsimp only [addrs] at ha; split_ifs at ha
  injection ha with ha'; rw [← ha']; exact serializeAddresses_length_for hwf.2.1

private theorem sessionRecord_len_lt32_snd {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g_st : GhostState HwBytes} (hpeer_valid : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hsess : st.session = some (x, g_st)) :
    (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20 := by
  have hmem : (sessionFile (addrOfParty aA aB st.party.other), encodeRecordUnderExtras (fun _ => x) g_st) ∈
      encodeDirFor realPEParams aA aB st := by
    unfold encodeDirFor; simp [hsess]
  have hle := (hwf_st.2.1 _ hmem).2 fun idx => sessionFile_ne_baseKeysFile_snd hpeer_valid idx
  dsimp only at hle
  unfold fileCapBytes at hle; omega

private structure SendStepCtx (interp : ExternInterpretation) (ks : KeygenSetup) (t : CliTurnKg)
    (evs : List CliEventKg) (accepted : List HwBytes) (c : CliCallKg) (peer : Address) (wire : HwBytes)
    (files : DirectorySnapshot) (st : PqParty) (x : RecordExtras) (g_st : GhostState HwBytes)
    (sc : SenderChain) (remote : IdentityKey) (newPq pqMsg : HwBytes) (salt? : Salt)
    (nextCk : ChainKey) (innerMsg : SignalMessage) (s' : SessionState HwBytes) : Prop where
  hagree : RealPrimsMatchKg interp
  hwf : KeygenSetupWF ks
  hcmd : c.cmd = .send peer
  hcoins_len : c.coins.length = 64
  hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c
  hP : PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party)
  hsess : st.session = some (x, g_st)
  hdeq'_pair : CryptoVerification.SignalSession.DirReadEquiv (scrubDir files) (filesOf
      (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
        (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
        (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
        { st with session := some (x, { g_st with session := s' }) }))
  hsc_eq : g_st.session.senderChain = some sc
  hrem_eq : g_st.session.remoteIdentity = some remote
  hspqr_send : realSpqrModel.send g_st.session.pqRatchetState c.coins = some (newPq, salt?, pqMsg)
  hnextCk : sc.chainKey.nextChainKey realCrypto.F = .ok nextCk
  hinner_eq : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec (BitVec.ofNat 8 g_st.session.version.toNat)
    ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
    (g_st.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party))
    sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
    (aesCbcEncrypt realCrypto.E ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
      ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
    g_st.session.localIdentity remote pqMsg
  hs'_eq : s' = { g_st.session with
    senderChain := some ({ sc with chainKey := nextCk }), pqRatchetState := newPq }
  hwire_eq : wire = (if g_st.session.pendingPreKey then wirePrekey :: firstMessageBody x g_st.session innerMsg
    else wireWhisper :: innerMsg.serialized)
  hrec₀ : t.records ks c.party = some (encodeRecordUnderExtras (fun _ => x) g_st)
  hrec₁ : (t.after ks c 0 wire files).records ks c.party =
    some (encodeRecordUnderExtras (fun _ => x) { g_st with session := s' })
  hrec_ne : ∀ q, q ≠ c.party → (t.after ks c 0 wire files).records ks q = t.records ks q
  hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_st = DY.Libsignal.Composed.Refinement.recordBytes
      (sessionToRecordRecPending (pqSession x g_st))
  hrec₁_rb : encodeRecordUnderExtras (fun _ => x) { g_st with session := s' } =
    DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending (pqSession x { g_st with session := s' }))
  hrec₀_lt32 : (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20
  hrec₁_lt32 : (encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }).length < 2 ^ 32 - 2 ^ 20
  hcanon₀ : slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g_st) (pqSession x g_st)
  hcanon₁ : slots_RecordCanonical_Q slots_NonEmptyV1Q
    (encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }) (pqSession x { g_st with session := s' })
  hinScope₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP ⟨some (pqSession x { g_st with session := s' })⟩
  hscope₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP slots_NonEmptyV1Q
    ⟨some (pqSession x { g_st with session := s' })⟩
  hooo₁_pq : SpqrOooBounded newPq
  hinner_lt : innerMsg.serialized.length < 2 ^ 64
  h_ver4 : g_st.session.sessionVersion = 4#32
  hts0_x : x.pending.timestamp = 0#64
  hkyb_len : ∀ k, x.kyber = some k → k.ciphertext.length = 1569
  h_pending_case : g_st.session.pendingPreKey = true → c.party = ks.alice ∧ ∃ kpk, x.kyber = some kpk
  hloc_ik_of_alice : c.party = ks.alice →
    g_st.session.localIdentity.serialize = ecKey (pubBytes interp (keygenIkSec ks.coinsA))
  hsent_after : (t.after ks c 0 wire files).sent = t.sent ++ [innerMsg.serialized]
  hids_snoc : finalInitIdsKg (evs ++ [.run (runEventOfKg c (some (0, wire)))]) = finalInitIdsKg evs

private theorem stepInvAtKg_of_send_encTr {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {ss₁_pre : List Step} {s : Step} {t : CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg} {peer : Address}
    {wire : HwBytes} {files : DirectorySnapshot} {st : PqParty} {x : RecordExtras} {g_st : GhostState HwBytes}
    {sc : SenderChain} {remote : IdentityKey} {newPq pqMsg : HwBytes} {salt? : Salt}
    {nextCk : ChainKey} {innerMsg : SignalMessage} {s' : SessionState HwBytes} {stateIdx cLen : Nat} {st_m : TRState}
    (ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg salt? nextCk innerMsg s')
    (hi₁ : StepInvAtKg interp ks (realOpaqueSem interp) g ss₁_pre t evs accepted)
    (hReach₁ : (runTraceN ks ss₁_pre).Reachable reachability)
    (hnc₁ : ∀ s ∈ ss₁_pre, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hs_eq : runTraceN ks (ss₁_pre ++ [s]) = encTr (runTraceN ks ss₁_pre) c.party stateIdx cLen st_m)
    (hst_m : ((getLocalState c.party stateIdx : Traceful TRState).run (runTraceN ks ss₁_pre)).1 = some st_m)
    (hcur_m : isCurrentSnapshot (runTraceN ks ss₁_pre) stateIdx = true) (hns_m : st_m.ns ≠ u32Max)
    (hspqr_send_cLen : realSpqrModel.send (gamma interp (realOpaqueSem interp) g st_m.spqr)
      (gamma interp (realOpaqueSem interp) g (randTerm ((runTraceN ks ss₁_pre).length + 1) cLen)) =
      some (newPq, salt?, pqMsg)) :
    StepInvAtKg interp ks (realOpaqueSem interp) g (ss₁_pre ++ [s]) (t.after ks c 0 wire files)
      (evs ++ [.run (runEventOfKg c (some (0, wire)))])
      accepted := by
  set tr₁ := runTraceN ks ss₁_pre
  let g_st' : GhostState HwBytes := { g_st with session := s' }
  let rec₀ := encodeRecordUnderExtras (fun _ => x) g_st
  let rec₁ := encodeRecordUnderExtras (fun _ => x) g_st'
  let rr₀ := sessionToRecordRecPending (pqSession x g_st)
  let rr₁ := sessionToRecordRecPending (pqSession x g_st')
  have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by dsimp only [rec₀]; have := ctx.hrec₀_lt32; omega
  have hrec₁_lt62 : rec₁.length < 2 ^ 62 := by dsimp only [rec₁, g_st']; have := ctx.hrec₁_lt32; omega
  have hinit_kdf := Symbolic.Proofs.DyWP.TraceWP.spqrInitA2BKdf_of_getLocalState_runTraceN hnc₁ hst_m
  have hrc_eq_rr : rr₁.current.receiverChains = rr₀.current.receiverChains :=
    sessionToRecordRecPending_receiverChains_eq _ _ (by simp only [pqSession, g_st', ctx.hs'_eq])
  have hroles' := roleSnapshots_encTr_kg (cLen := cLen) hi₁.roles hst_m
  obtain ⟨hparty_ab, rec_w, st_w, stateIdx_w, hdisj_w, hst_w, hcur_w, hrel_w, hsk_w, hks_w, hrc_w⟩ :=
    hi₁.recInv c.party rec₀ ctx.hrec₀
  obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles hst_m hst_w hcur_m hcur_w
  obtain ⟨_, hrel_rr₀, hrc_w_eq⟩ := normPending_and_stateRel_of_recInv_snd ctx.hrec₀_rb hdisj_w hrel_w
  have hrel₁ : StateRel interp (realOpaqueSem interp) g (encSt st_m cLen tr₁.length) rr₁ := by
    have h := stateRel_encSt_of_send_step ctx.hagree hrel_rr₀ ctx.hsc_eq ctx.hnextCk hinit_kdf hspqr_send_cLen
    have hsess_eq : pqSession x g_st' = { pqSession x g_st with
          state := { (pqSession x g_st).state with
            senderChain := some { sc with chainKey := nextCk }, pqRatchetState := newPq } } := by
      unfold pqSession; simp only [g_st', ctx.hs'_eq]
    simpa only [rr₁, hsess_eq] using h
  have hks₁ := Symbolic.Swarm.CREF.SendWire.trKeyShape_encSt hks_w cLen tr₁.length
  have hnot_nm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c := fun hnm => by
    rcases hnm with ⟨_, ⟨_, hcr⟩, _⟩; rw [ctx.hcmd] at hcr; cases hcr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs_eq.symm ▸ hroles'⟩
  · rw [hs_eq]; intro p b hb
    by_cases hpc : p = c.party
    · subst hpc; rw [ctx.hrec₁] at hb; injection hb with hb'; subst hb'
      refine ⟨hparty_ab, rr₁, encSt st_m cLen tr₁.length, tr₁.length + 5, Or.inl ctx.hrec₁_rb,
        getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m,
        isCurrentSnapshot_encTr_new tr₁ c.party stateIdx cLen st_m, hrel₁,
        fun ch hch k hk => by
          obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hnsu, hnru, hgam, hrk, hfind⟩ := hsk_w ch (hrc_w_eq.symm ▸ hrc_eq_rr ▸ hch) k hk
          exact ⟨pk, rIdx, srcIdx, skIdx, seed, (eventLoggedAt_encTr_skipped_iff tr₁ c.party stateIdx cLen st_m).mpr hlog,
            by rw [Symbolic.Swarm.CREF.SendWire.skippedKeyUsedB_encTr]; exact hnsu,
            by rw [Symbolic.Swarm.CREF.SendWire.receiverKeyUsedB_encTr]; exact hnru, hgam, hrk, hfind⟩,
        hks₁, by rwa [hrc_eq_rr, ← hrc_w_eq]⟩
    · rw [ctx.hrec_ne p hpc] at hb
      obtain ⟨hp_ab, rec_p, st_p, idx_p, hdisj_p, hst_p, hcur_p, hrel_p, hsk_p, hks_p, hrc_p⟩ := hi₁.recInv p b hb
      have hat_p := at?_eq_some_of_getLocalState_some hst_p
      have hidx_p_lt := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat_p
      refine ⟨hp_ab, rec_p, st_p, idx_p, hdisj_p,
        by rw [getLocalState_fst_encTr_of_lt tr₁ c.party p stateIdx cLen st_m hidx_p_lt]; exact hst_p,
        Symbolic.Swarm.CREF.SendWire.isCurrentSnapshot_encTr_of_ne tr₁ c.party p stateIdx cLen st_m st_p idx_p hpc hat_p hcur_p,
        hrel_p, fun ch hch k hk => by
          obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hnsu, hnru, hgam, hrk, hfind⟩ := hsk_p ch hch k hk
          exact ⟨pk, rIdx, srcIdx, skIdx, seed, (eventLoggedAt_encTr_skipped_iff tr₁ c.party stateIdx cLen st_m).mpr hlog,
            by rw [Symbolic.Swarm.CREF.SendWire.skippedKeyUsedB_encTr]; exact hnsu,
            by rw [Symbolic.Swarm.CREF.SendWire.receiverKeyUsedB_encTr]; exact hnru, hgam, hrk, hfind⟩,
        hks_p, hrc_p⟩
  · rw [hs_eq, ctx.hids_snoc]; intro p b hb
    by_cases hpc : p = c.party
    · subst hpc; rw [ctx.hrec₁] at hb; injection hb with hb'; subst hb'
      have hrc₀ := hi₁.recCanon c.party rec₀ ctx.hrec₀
      cases hpp : g_st.session.pendingPreKey with
      | false =>
        have hpend_none := pendingPreKey_none_of_recCanon_false_snd hrc₀ ctx.hrec₀_rb hrec₀_lt63 ctx.hcanon₀ hst_m hcur_m hpp
        refine Or.inl ⟨fun _ => ⟨pqSession x g_st', ctx.hcanon₁, ctx.hinScope₁, ctx.hscope₁,
            by simp only [pqSession, g_st', ctx.hs'_eq, ctx.hrem_eq, Option.isSome_some],
            hrec₁_lt62, by simp only [pqSession_pendingPreKey_eq, g_st', ctx.hs'_eq, hpp, Bool.false_eq_true, ↓reduceIte],
            ctx.hrec₁_lt32, by simpa only [pqSession_pqRatchetState_eq, g_st', ctx.hs'_eq] using ctx.hooo₁_pq⟩,
          fun st_q idx_q hst_q hcur_q => by
            obtain ⟨rfl, _⟩ := isCurrentSnapshot_unique_of_role_kg hroles' hst_q
              (getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m)
              hcur_q (isCurrentSnapshot_encTr_new tr₁ c.party stateIdx cLen st_m)
            exact pendingPreKey_encTr_none hReach₁ hst_m hpend_none⟩
      | true =>
        obtain ⟨hca, halice⟩ := aliceInitPending_of_recCanon_true_snd hrc₀ ctx.hrec₀_rb ctx.hrec₀_lt32 ctx.hcanon₀ hpp
        obtain ⟨sess₀, _, _, items₀, kpk₀, st_a, stateIdx_a, ekIdx, ctIdx, ek, ct,
          hcan_s, _, _, hst_a, hcur_a, hinit_a, hpeer_a, hek_sent, hct_sent, hppk_a, hids_eq,
          hreg_s, _, _, _, _, _, _, _, _, _, hpp_s, hts0_s, hbk_s, hkpk_s, hct_s, _,
          recR₀, hrecR₀_rb, _, _, hmk_nil₀, hnd_rc₀⟩ := halice
        obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles (hca ▸ hst_m) hst_a hcur_m hcur_a
        obtain ⟨hpp_eq, hxk_eq, hreg_eq⟩ := aliceInitPending_extract_extras_snd hrec₀_lt63 ctx.hcanon₀ hcan_s hpp ctx.hts0_x hreg_s hpp_s hts0_s hkpk_s
        have hrc_recR₀ : rr₁.current.receiverChains = recR₀.current.receiverChains := by
          rw [hrc_eq_rr]
          have hnp := recordBytes_injective (ctx.hrec₀_rb.symm.trans hrecR₀_rb)
          rw [show normPending rr₀ = rr₀ from normPending_sessionToRecordRecPending _] at hnp
          have hrc := congrArg (fun r => r.current.receiverChains) hnp; rwa [normPending_receiverChains_snd] at hrc
        obtain ⟨hpq_1, hidx_1, hck_1, hrk_1, hpctr_1, hloc_1, hrem_1⟩ :=
          stateRel_extract_rr_snd (sc := { sc with chainKey := nextCk }) hrel₁ hks₁
            (by simp only [g_st', ctx.hs'_eq]) (by simp only [g_st', ctx.hs'_eq]; exact ctx.hrem_eq)
        exact Or.inr (Or.inl ⟨hca, pqSession x g_st', { sc with chainKey := nextCk }, remote,
          items₀, kpk₀, encSt st_m cLen tr₁.length, tr₁.length + 5, ekIdx, ctIdx, ek, ct,
          ctx.hcanon₁, ctx.hinScope₁, ctx.hscope₁,
          by rw [← hca]; exact getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m,
          isCurrentSnapshot_encTr_new tr₁ c.party stateIdx cLen st_m,
          hinit_a, hpeer_a, getMessageSentAt_of_le_snd (encTr_le_self tr₁ c.party stateIdx cLen st_m) hek_sent,
          getMessageSentAt_of_le_snd (encTr_le_self tr₁ c.party stateIdx cLen st_m) hct_sent,
          pendingPreKey_encTr_some hReach₁ hst_m hcur_m hppk_a, hids_eq, hreg_eq,
          by simpa only [pqSession, g_st', ctx.hs'_eq] using ctx.h_ver4,
          hpctr_1, hloc_1, by simpa only [pqSession, g_st', ctx.hs'_eq] using ctx.hrem_eq,
          hrem_1, by simp only [pqSession, g_st', ctx.hs'_eq], hrk_1, hck_1, hidx_1,
          by simp only [pqSession_pendingPreKey_eq, g_st', ctx.hs'_eq, hpp, ↓reduceIte, hpp_eq],
          hts0_s, hbk_s, by simp only [pqSession_pendingKyberPreKey_eq, g_st', ctx.hs'_eq, hpp, ↓reduceIte, hxk_eq],
          hct_s, hpq_1.symm, rr₁, ctx.hrec₁_rb, hrel₁, hks₁, hrc_recR₀ ▸ hmk_nil₀, hrc_recR₀ ▸ hnd_rc₀⟩)
    · rw [ctx.hrec_ne p hpc] at hb
      rcases hi₁.recCanon p b hb with ⟨hsteady, hpp_tr⟩ | ⟨hpa, halice⟩ | hquar
      · refine Or.inl ⟨hsteady, fun st_q idx_q hst_q hcur_q => ?_⟩
        have hlt_q := lt_of_getLocalState_encTr_ne_snd hpc hst_q
        rw [getLocalState_fst_encTr_of_lt tr₁ c.party p stateIdx cLen st_m hlt_q] at hst_q
        exact pendingPreKey_encTr_of_lt_none hReach₁ hst_q (hpp_tr st_q idx_q hst_q (isCurrentSnapshot_of_le_encTr_snd hlt_q hcur_q))
      · obtain ⟨sess₀, sc₀, remote₀, items₀, kpk₀, st_a, idx_a, ekIdx, ctIdx, ek, ct,
          h1, h2, h3, hst_a, hcur_a, hinit_a, hpeer_a, hek_sent, hct_sent, hppk_a, rest⟩ := halice
        have hat_a := at?_eq_some_of_getLocalState_some hst_a
        have hlt_a := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat_a
        exact Or.inr (Or.inl ⟨hpa, sess₀, sc₀, remote₀, items₀, kpk₀, st_a, idx_a, ekIdx, ctIdx, ek, ct, h1, h2, h3,
          by rw [getLocalState_fst_encTr_of_lt tr₁ c.party ks.alice stateIdx cLen st_m hlt_a]; exact hst_a,
          Symbolic.Swarm.CREF.SendWire.isCurrentSnapshot_encTr_of_ne tr₁ c.party ks.alice stateIdx cLen st_m st_a idx_a (hpa ▸ hpc) hat_a hcur_a,
          hinit_a, hpeer_a, getMessageSentAt_of_le_snd (encTr_le_self tr₁ c.party stateIdx cLen st_m) hek_sent,
          getMessageSentAt_of_le_snd (encTr_le_self tr₁ c.party stateIdx cLen st_m) hct_sent,
          pendingPreKey_encTr_of_lt_some hReach₁ hppk_a, rest⟩)
      · exact Or.inr (Or.inr hquar)
  · rw [hs_eq]
    exact
      { lr_baseKeys_iff := fun bk => by rw [bobDoneLrBaseKeysKg_encTr]; exact hi₁.pkTrack.lr_baseKeys_iff bk
        ot_kyber_fresh_of_unused := fun stB hB' kidx hkidx hky => by
          rw [bobDonePqPksKg_encTr]
          obtain ⟨stB₀, hB₀, hky₀⟩ := (Symbolic.Proofs.DyWP.FsBootEnv.bobDir_of_step_same_keys ctx.hwf ctx.hbo hnot_nm
            (fun hcb => hcb ▸ ctx.hP) (fun hcb => by simpa [g_st'] using hcb ▸ ctx.hdeq'_pair) hB').1 kidx hkidx hky
          exact hi₁.pkTrack.ot_kyber_fresh_of_unused stB₀ hB₀ kidx hkidx hky₀
        bob_opk_unused_of_present := fun stB hB' oidx hoidx hsk => by
          rw [opkUsedB_encTr]
          obtain ⟨stB₀, hB₀, hsk₀⟩ := (Symbolic.Proofs.DyWP.FsBootEnv.bobDir_of_step_same_keys ctx.hwf ctx.hbo hnot_nm
            (fun hcb => hcb ▸ ctx.hP) (fun hcb => by simpa [g_st'] using hcb ▸ ctx.hdeq'_pair) hB').2 oidx hoidx hsk
          exact hi₁.pkTrack.bob_opk_unused_of_present stB₀ hB₀ oidx hoidx hsk₀
        alice_opk_unused := fun opk => by rw [opkUsedB_encTr]; exact hi₁.pkTrack.alice_opk_unused opk }
  · rw [hs_eq]; intro rr hrr idx_b st_b hst_b hcur_b
    by_cases hcb : c.party = ks.bob
    · rw [← hcb, ctx.hrec₁, ctx.hrec₁_rb] at hrr
      have habk : rr.current.aliceBaseKey = rr₀.current.aliceBaseKey := by
        have h := congrArg (fun r => r.current.aliceBaseKey) (recordBytes_injective (Option.some.inj hrr))
        rw [normPending_aliceBaseKey_snd, normPending_aliceBaseKey_snd] at h
        rw [← h]; simp only [rr₀, sessionToRecordRecPending_aliceBaseKey, pqSession_aliceBaseKey_eq]
      obtain ⟨rfl, _⟩ := isCurrentSnapshot_unique_of_role_kg hroles' (by rw [← hcb] at hst_b; exact hst_b)
        (getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m)
        hcur_b (isCurrentSnapshot_encTr_new tr₁ c.party stateIdx cLen st_m)
      rw [sessionBaseKeys_encTr_new tr₁ c.party stateIdx cLen st_m (at?_eq_some_of_getLocalState_some hst_m), habk]
      exact hi₁.bobBaseKey rr₀ (by rw [← hcb, ctx.hrec₀, ctx.hrec₀_rb]) stateIdx st_m (hcb ▸ hst_m) hcur_m
    · rw [ctx.hrec_ne ks.bob (Ne.symm hcb)] at hrr
      have hlt_b := lt_of_getLocalState_encTr_ne_snd (Ne.symm hcb) hst_b
      rw [getLocalState_fst_encTr_of_lt tr₁ c.party ks.bob stateIdx cLen st_m hlt_b] at hst_b
      rw [sessionBaseKeys_encTr_of_lt tr₁ c.party stateIdx cLen st_m hlt_b]
      exact hi₁.bobBaseKey rr hrr idx_b st_b hst_b (isCurrentSnapshot_of_le_encTr_snd hlt_b hcur_b)
  · rw [hs_eq, ctx.hsent_after]; exact trNsBound_encTr_kg hi₁.nsBound hst_m hns_m
  · rw [hs_eq]
    have hle_setup := DY.Trace.length_le _ _ (runSteps_le ss₁_pre (setupTraceN ks))
    have hmem_stm := mem_availableStatesKeygen_of_getLocalState_snd hst_m
    refine ⟨fun st_q hmem ch hch => by rcases availableStatesKeygen_encTr_mem hle_setup hmem with h1 | rfl; exact hi₁.chist.1 st_q h1 ch hch; exact hi₁.chist.1 st_m hmem_stm ch hch,
      fun st_q hmem ch hch => by rcases availableStatesKeygen_encTr_mem hle_setup hmem with h1 | rfl; exact hi₁.chist.2.1 st_q h1 ch hch; exact hi₁.chist.2.1 st_m hmem_stm ch hch,
      fun s0 pk n seed rIdx src i p₀ st₀ c₀ hlog hat hrc ch hch => by
        have hlog0 := (eventLoggedAt_encTr_skipped_iff tr₁ c.party stateIdx cLen st_m).mp hlog
        rw [at?_encTr_of_lt tr₁ c.party stateIdx cLen st_m
          (Symbolic.Proofs.DyWP.TraceWP.skippedKeySrcLt_runTraceN ks ss₁_pre s0 pk n seed rIdx src i hlog0)] at hat
        exact hi₁.chist.2.2.1 s0 pk n seed rIdx src i p₀ st₀ c₀ hlog0 hat hrc ch hch,
      fun st_q hmem => by rcases availableStatesKeygen_encTr_mem hle_setup hmem with h1 | rfl; exact hi₁.chist.2.2.2 st_q h1; exact hi₁.chist.2.2.2 st_m hmem_stm⟩

section GammaAgreeRev

unseal DY.Bytes

private theorem gTrWire0_agree_snd (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g₁ g₂ : Ghost) (ts : Nat) (haddr : ∀ w, isFreshSendWire ts w = false → g₂.addr w = g₁.addr w)
    (rec2 : DY.Bytes → DY.Libsignal.Composed.Refinement.ConcretizedTerm) :
    DY.Bytes.PartialProof2 (DY.Libsignal.Composed.Refinement.concretizeTrWire g₁)
      (DY.Libsignal.Composed.Refinement.concretizeTrWire g₂)
      (DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁)) rec2
      (MemoRel ts) := by
  intro x ih h
  have hfalse : isFreshSendWire ts x.pack = false :=
    isFreshSendWire_false_of_stampsLt_kg (interp := i) (S := S) (g := g₁) (ts := ts) (w := x.pack) (by
      unfold StampsLt gamma'
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeTrWire g₁)
        (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁)]
      exact h)
  rcases x with ⟨v, rk, c, pc, ct, pq, ev⟩
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeTrWire, MemoRel] at h hfalse ⊢
  have hrk : rec2 rk = DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁) rk :=
    ih rk (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
  have hct : rec2 ct = DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁) ct :=
    ih ct (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
  have hpq : rec2 pq = DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁) pq :=
    ih pq (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
  rw [hrk, hct, hpq, haddr _ hfalse]

private theorem allFuns_agree_snd (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g₁ g₂ : Ghost) (ts : Nat) (hσ : ∀ j n, j < ts → g₂.σ j n = g₁.σ j n)
    (haddr : ∀ w, isFreshSendWire ts w = false → g₂.addr w = g₁.addr w)
    (rec2 : DY.Bytes → DY.Libsignal.Composed.Refinement.ConcretizedTerm) (id : Fin 12) :
    DY.Bytes.PartialProof2 (DY.Libsignal.Composed.Refinement.allFuns i S g₁ id)
      (DY.Libsignal.Composed.Refinement.allFuns i S g₂ id)
      (DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁)) rec2
      (MemoRel ts) := by
  let rec1 := DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁)
  match id with
  | ⟨0, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns, DY.Libsignal.Composed.SubF.internal]
    intro x _ h; dsimp only [DY.Libsignal.Composed.Refinement.concretizeRandom, MemoRel] at h ⊢
    split
    · rfl
    · next hsz =>
      simp only [hsz, ↓reduceIte] at h
      rw [hσ x.timestamp x.size (h x.pack x.pack (g₁.σ x.timestamp x.size) x (List.mem_cons_self ..) (DY.BytesView.view_pack x))]
  | ⟨1, _⟩ => exact combine fun ⟨0, _⟩ _ _ _ => rfl
  | ⟨2, _⟩ => exact combine fun ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gConcat0_pp2 ts rec1 rec2
  | ⟨3, _⟩ => exact combine fun | ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gDhPk_pp2 i ts rec1 rec2 | ⟨1, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gDh_pp2 i ts rec1 rec2
  | ⟨4, _⟩ => exact combine fun ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gKdf0_pp2 i ts rec1 rec2
  | ⟨5, _⟩ => exact combine fun ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSym0_pp2 i ts rec1 rec2
  | ⟨6, _⟩ => exact combine fun ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gTrunc0_pp2 ts rec1 rec2
  | ⟨7, _⟩ => exact combine fun ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gVariant0_pp2 ts rec1 rec2
  | ⟨8, _⟩ => exact combine fun | ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gKemPk_pp2 S ts rec1 rec2 | ⟨1, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gKemEncap_pp2 i ts rec1 rec2 | ⟨2, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gKemSS_pp2 i S ts rec1 rec2 | ⟨3, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gKemRej_pp2 S ts rec1 rec2
  | ⟨9, _⟩ => exact combine fun | ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gVk_pp2 S ts rec1 rec2 | ⟨1, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSign_pp2 S ts rec1 rec2
  | ⟨10, _⟩ => exact combine fun | ⟨0, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrInit_pp2 S ts rec1 rec2 | ⟨1, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendState_pp2 S ts rec1 rec2 | ⟨2, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendKey_pp2 S ts rec1 rec2 | ⟨3, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendMsg_pp2 S ts rec1 rec2 | ⟨4, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrRecvState_pp2 S ts rec1 rec2 | ⟨5, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrRecvKey_pp2 S ts rec1 rec2 | ⟨6, _⟩ => Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrChainKey_pp2 S ts rec1 rec2
  | ⟨11, _⟩ => exact combine fun ⟨0, _⟩ => gTrWire0_agree_snd i S g₁ g₂ ts haddr rec2

private theorem gammaAgreeLt_of_agree_snd (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g₁ g₂ : Ghost) (ts : Nat) (hσ : ∀ j n, j < ts → g₂.σ j n = g₁.σ j n)
    (haddr : ∀ w, isFreshSendWire ts w = false → g₂.addr w = g₁.addr w) :
    Symbolic.Proofs.DyWP.GhostFrame.GammaAgreeLt i S g₁ g₂ ts := by
  have hpf : DY.Bytes.Proof2 (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁)
      (DY.Libsignal.Composed.Refinement.concretizeAll i S g₂) (MemoRel ts) :=
    combine (allFuns_agree_snd i S g₁ g₂ ts hσ haddr _)
  exact hpf.prove

end GammaAgreeRev

private theorem send_step_witness {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} (hInv : StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {wire : HwBytes} {files : DirectorySnapshot}
    {st : PqParty} {x : RecordExtras} {g_st : GhostState HwBytes}
    {sc : SenderChain} {remote : IdentityKey} {newPq pqMsg : HwBytes} {salt? : Salt}
    {nextCk : ChainKey} {innerMsg : SignalMessage} {s' : SessionState HwBytes}
    (ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg salt? nextCk innerMsg s')
    (hsent_lt : t.sent.length < 2 ^ 32 - 1) :
    let ev := runEventOfKg c (some (0, wire))
    ∃ g ss vis, DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp kyber1024KeyPair
        ks kb (realOpaqueSem interp) g ss vis (evs ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss (evs ++ [.run ev]) := by
  dsimp only
  set ev : RunEvent := runEventOfKg c (some (0, wire))
  have hev_party : ev.party = c.party := rfl
  have hev_cmd : ev.cmd = .send peer := ctx.hcmd
  have hev_exit : ev.exit = some (0, wire) := rfl
  have hev_input : ev.input = c.stdin := by
    unfold ev runEventOfKg DY.Libsignal.Composed.Refinement.Keygen.runInputKg
    rw [ctx.hcmd]
  let rec₀ := encodeRecordUnderExtras (fun _ => x) g_st
  have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by dsimp only [rec₀]; have := ctx.hrec₀_lt32; omega
  obtain ⟨g₀, ss₀, vis₀, hE₀, hnrc₀⟩ := hInv.witness
  have hi₀ := hInv.clean g₀ ss₀ vis₀ hE₀ hnrc₀
  set tr₀ := runTraceN ks ss₀
  have hReach₀ := Symbolic.Proofs.Keygen.SlotEnv.modelRunWFN_reachable hE₀.2.2.2.1
  have htr₀_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp (realOpaqueSem interp) g₀ tr₀.length hReach₀ (Nat.le_refl _)
  have hvis₀_lt := visStampsLt_of_matchesEventsAtKeygen hE₀.2.2.2.2 hE₀.2.2.2.1.2.1 hE₀.2.2.2.1.2.2.1 (Nat.le_refl _) htr₀_lt
  have hsetup_lt : ∀ p ∈ setupRandomsAtN ks, p.1 < tr₀.length := fun p hp => by
    obtain ⟨idx, hidx_mem, hidx_eq⟩ := List.mem_filterMap.mp hp
    unfold newIndices at hidx_mem; rw [List.mem_range'_1] at hidx_mem
    cases h : ((setupTraceN ks).at? idx : Option DY.Random.ExecEntryT) with
    | none => rw [h] at hidx_eq; cases hidx_eq
    | some e =>
      rw [h] at hidx_eq
      have hle_len : (setupTraceN ks).length ≤ tr₀.length := DY.Trace.length_le _ _ (runSteps_le ss₀ (setupTraceN ks))
      have hp1 : p.1 = idx := congrArg Prod.fst (Option.some.inj hidx_eq).symm
      have hidx_lt : idx < (setupTraceN ks).length := by have := hidx_mem.2; omega
      omega
  obtain ⟨_, rec_w, st_m, stateIdx, hrec_disj, hst_m, hcur_m, hrel_w, _, hks_m, _⟩ := hi₀.recInv c.party rec₀ ctx.hrec₀
  obtain ⟨_, hrel_m, _⟩ := normPending_and_stateRel_of_recInv_snd ctx.hrec₀_rb hrec_disj hrel_w
  have hns_ne : st_m.ns ≠ u32Max := fun hmax => by
    have hle := hi₀.nsBound c.party stateIdx st_m hst_m
    have h1 : st_m.ns.toNat = 4294967295 := by rw [hmax]; rfl
    omega
  have hinit_kdf := Symbolic.Proofs.DyWP.TraceWP.spqrInitA2BKdf_of_getLocalState_runTraceN
    (Symbolic.Proofs.DyWP.TraceWP.noCorruptReg_of_matchesEventsAtKeygen hE₀.2.2.2.2) hst_m
  have hst_m_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr₀_lt
    (at?_eq_some_of_getLocalState_some hst_m)
  obtain ⟨hspqr_gam₀, hidx_eq, hck_eq₀, hrk_eq₀, hpctr_eq, hloc_eq₀, hrem_ser₀⟩ :=
    stateRel_extract_rr_snd hrel_m hks_m ctx.hsc_eq ctx.hrem_eq
  let drawSz := realSendDrawSize g_st.session.pqRatchetState
  let usedCoins := realSendCoins g_st.session.pqRatchetState c.coins
  have hused_len : usedCoins.length = drawSz := by unfold usedCoins realSendCoins drawSz; rw [List.length_take]; have := realSendDrawSize_le_64 g_st.session.pqRatchetState; have := ctx.hcoins_len; omega
  have hused_pref : usedCoins <+: c.coins := List.take_prefix _ _
  have hdraw_cases : usedCoins.length = 0 ∨ usedCoins.length = 32 ∨ usedCoins.length = 64 :=
    hused_len ▸ realSendDrawSize_cases g_st.session.pqRatchetState
  have hspqr_used : realSpqrModel.send g_st.session.pqRatchetState usedCoins = some (newPq, salt?, pqMsg) := by
    unfold usedCoins realSendCoins; rw [realSpqr_send_take_of_ge_drawSize _ c.coins (Nat.le_refl _) (by have := ctx.hcoins_len; omega)]; exact ctx.hspqr_send
  let s_step : Step := .messageEncrypt c.party stateIdx usedCoins.length (tr₀.length + 2)
  obtain ⟨hinner_std, haddrs_36⟩ := encryptAddresses_and_innerMsg_snd ctx.hwf ctx.hP ctx.hsess ctx.h_ver4 ctx.hinner_eq
    (fun hpp => (ctx.h_pending_case hpp).1)
  have hfinish : ∀ (addrBytes : HwBytes) (sendTerms : List DY.Bytes)
      (sendLayout : DY.Libsignal.Composed.Refinement.VisByteLayout),
      let g' := sendGhostCore g₀ tr₀.length c.stdin usedCoins addrBytes
      let sendEntry : VisEntry := ⟨.send, sendTerms, sendLayout, none⟩
      (addrBytes = [] ∨ addrBytes = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr) →
      ((sendLayout = .preKeySend → ∀ ek ct msg, sendTerms = [ek, ct, msg] →
          msg = encMsg st_m usedCoins.length tr₀.length ∧ addrBytes = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr) ∧
       (sendLayout = .whisper → ∀ msg, sendTerms = [msg] →
          msg = encMsg st_m usedCoins.length tr₀.length ∧ addrBytes = [])) →
      stepView s_step tr₀ (runWrappedKg ev) = ⟨.pt, [randTerm tr₀.length 32], .single, none⟩ ::
          ((if usedCoins.length = 0 then [] else [⟨.rng, [randTerm (tr₀.length + 1) usedCoins.length], .single, none⟩]) ++ [sendEntry]) →
      BytesMatchEntryKeygen interp kyber1024KeyPair ks (realOpaqueSem interp)
        g' .send wire sendEntry (finalInitIdsKg evs) →
      ∃ g ss vis, DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp kyber1024KeyPair
          ks kb (realOpaqueSem interp) g ss vis (evs ++ [.run ev]) ∧
        ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss (evs ++ [.run ev]) := by
    intro addrBytes sendTerms sendLayout g' sendEntry haddr_ok hsend_ok hview hout_m
    let v_new := ⟨.pt, [randTerm tr₀.length 32], .single, none⟩ ::
      ((if usedCoins.length = 0 then [] else [⟨.rng, [randTerm (tr₀.length + 1) usedCoins.length], .single, none⟩]) ++ [sendEntry])
    have hga : Symbolic.Proofs.DyWP.GhostFrame.GammaAgreeLt interp (realOpaqueSem interp) g₀ g' tr₀.length :=
      fun b hb => gamma'_sendGhostCore_of_stampsLt interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins addrBytes b hb
    have hme_g' := matchesEventsAtKeygen_congr_of_stampsLt hga htr₀_lt hvis₀_lt hE₀.2.2.2.2
    have hrm_new := runMatchesKeygen_messageEncrypt_core (bobBk := activeBobBaseKeyKg ks evs)
      hev_party hev_cmd hev_exit (by rw [hev_input]; exact gamma_sendGhostCore_pt interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins addrBytes)
      hused_pref (fun _ => gamma_sendGhostCore_coins_all interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins addrBytes)
      hst_m hns_ne (by simpa only [s_step] using hview) hout_m
    have hme_ext : MatchesEventsKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g'
        (setupTraceN ks) (ss₀ ++ [s_step]) (evs ++ [.run ev]) (vis₀ ++ v_new) := by
      simpa only [List.nil_append, s_step, v_new] using
        Symbolic.Proofs.Keygen.SlotEnv.matchesEventsAtKeygen_snoc_run1 (pre := []) (fun _ h => nomatch h) hme_g' hrm_new
    have hga_rev : Symbolic.Proofs.DyWP.GhostFrame.GammaAgreeLt interp (realOpaqueSem interp) g' g₀ tr₀.length :=
      gammaAgreeLt_of_agree_snd interp (realOpaqueSem interp) g' g₀ tr₀.length
        (fun j n hj => by dsimp only [g', sendGhostCore, setSendAddr, updateFreshAt]; simp [show j ≠ tr₀.length by omega, show j ≠ tr₀.length + 1 by omega])
        (fun w hw => by dsimp only [g', sendGhostCore, setSendAddr]; simp [hw])
    have hnrc_g' := readCollisionKeygen_congr_of_gammaAgree hga hga_rev hE₀.2.2.2.1 (Nat.le_refl _) htr₀_lt hnrc₀
    exact ⟨g', ss₀ ++ [s_step], vis₀ ++ v_new, ⟨hE₀.1, ghostAndSemMatchKeygenSetup_sendGhostCore hE₀.2.1 hsetup_lt,
        ghostWFKeygen_sendGhostCore hE₀.2.2.1
          (fun v hv i n hn hmem => lt_of_stampsLt_randTerm_kg hn ((hvis₀_lt v hv).1 _ hmem))
          (vis_nf_of_visStampsLt_kg hvis₀_lt) (fun pm hpm => parseTrSignalMsg_encMsg_wire st_m usedCoins.length tr₀.length hpm)
          haddr_ok hsend_ok,
        modelRunWFN_snoc_messageEncrypt hE₀.2.2.2.1 hdraw_cases hcur_m, hme_ext⟩,
      not_readCollisionKeygen_snoc_messageEncrypt hme_g' hnrc_g'⟩
  have hinner_gam_of : ∀ (addrBytes : HwBytes) (addrs : Option HwBytes),
      let g' := sendGhostCore g₀ tr₀.length c.stdin usedCoins addrBytes
      addrBytes = addrs.getD [] → (∀ a, addrs = some a → a.length = 36) →
      innerMsg = SignalMessage.new realCrypto.F protoSignalCodec 4#8
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey addrs
        sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
        (aesCbcEncrypt realCrypto.E ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
        g_st.session.localIdentity remote pqMsg →
      innerMsg.serialized = gamma interp (realOpaqueSem interp) g' (encMsg st_m usedCoins.length tr₀.length) := by
    intro addrBytes addrs g' hab hlen hin'
    have hrew := fun {b} (hb : StampsLt interp (realOpaqueSem interp) g₀ tr₀.length b) =>
      gamma_sendGhostCore_of_stampsLt interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins addrBytes b hb
    have h := innerMsg_serialized_eq_gamma_encMsg_real interp ctx.hagree g' tr₀.length c.stdin usedCoins
      st_m sc g_st.session.localIdentity remote g_st.session.previousCounter addrs newPq pqMsg salt?
      hinit_kdf (gamma_sendGhostCore_pt ..) (gamma_sendGhostCore_coins_all ..)
      (by rw [sendGhostCore_addr_encWire, hab]) hlen
      (by rw [hrew hst_m_lt.2.2.2.2.2.1, hspqr_gam₀]; exact hspqr_used)
      hidx_eq hpctr_eq (by rw [hrew hst_m_lt.2.2.2.2.1, hck_eq₀])
      (by rw [hrew (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_dhPk hst_m_lt.2.2.2.1), hrk_eq₀])
      (by rw [hrew hst_m_lt.1, hloc_eq₀]) (by rw [hrew hst_m_lt.2.1, hrem_ser₀]) (by dsimp only; rw [← hin']; exact ctx.hinner_lt)
    simpa only [← hin'] using h.2.2
  have hrc₀ := hi₀.recCanon c.party rec₀ ctx.hrec₀
  cases hpp : g_st.session.pendingPreKey with
  | false =>
    have hpend_none := pendingPreKey_none_of_recCanon_false_snd hrc₀ ctx.hrec₀_rb hrec₀_lt63 ctx.hcanon₀ hst_m hcur_m hpp
    have hw_eq : wire = wireWhisperTag :: innerMsg.serialized := by rw [ctx.hwire_eq]; simp [hpp]; rfl
    have hwrap : runWrappedKg ev = false := by
      unfold runWrappedKg; rw [hev_cmd, hev_exit, hw_eq]; simp only [List.head?_cons]; decide
    have hmsg_eq := hinner_gam_of [] none rfl (fun _ h => nomatch h) (by simpa [hpp] using hinner_std)
    have hout_bm : BytesMatchEntryKeygen interp kyber1024KeyPair ks (realOpaqueSem interp)
        (sendGhostCore g₀ tr₀.length c.stdin usedCoins []) .send wire
        ⟨.send, [encMsg st_m usedCoins.length tr₀.length], .whisper, none⟩
        (finalInitIdsKg evs) :=
      ⟨rfl, _, rfl, by rw [hw_eq, hmsg_eq]⟩
    exact hfinish [] [encMsg st_m usedCoins.length tr₀.length] .whisper (Or.inl rfl)
      ⟨(fun h => nomatch h), (fun _ msg hm => ⟨(List.cons.inj hm).1.symm, rfl⟩)⟩
      (hwrap ▸ stepView_messageEncrypt_whisper hst_m hns_ne hpend_none) hout_bm
  | true =>
    obtain ⟨hca, kpk, hxk⟩ := ctx.h_pending_case hpp
    obtain ⟨_, halice⟩ := aliceInitPending_of_recCanon_true_snd hrc₀ ctx.hrec₀_rb ctx.hrec₀_lt32 ctx.hcanon₀ hpp
    obtain ⟨sess₀, _, _, items₀, kpk₀, st_a, stateIdx_a, ekIdx, ctIdx, ek, ct,
      hcan_s, _, _, hst_a, hcur_a, _, _, hek_sent, hct_sent, hppk_a, hids_eq,
      hreg_s, _, _, _, _, _, _, _, _, _, hpp_s, hts0_s, hbk_s, hkpk_s, hct_s, _⟩ := halice
    obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₀.roles (hca ▸ hst_m) hst_a hcur_m hcur_a
    obtain ⟨hpp_eq, hxk_eq, hreg_eq⟩ := aliceInitPending_extract_extras_snd hrec₀_lt63 ctx.hcanon₀ hcan_s hpp ctx.hts0_x hreg_s hpp_s hts0_s hkpk_s
    have hkpk_eq : kpk = kpk₀ := Option.some.inj (hxk.symm.trans hxk_eq)
    let ab := DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr
    have hab_eq : ab = serializeAddresses ks.aliceAddr ks.bobAddr := (serializeAddresses_eq_cli ks.aliceAddr ks.bobAddr).symm
    have hmsg_eq := hinner_gam_of ab (some (serializeAddresses ks.aliceAddr ks.bobAddr)) hab_eq (by simpa [hpp] using haddrs_36) (by simpa [hpp] using hinner_std)
    have hg_ek := gamma_sendGhostCore_of_stampsLt interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins ab ek
      (Symbolic.Swarm.CREF.CliPure.SndPure.stampsLt_of_getMessageSentAt htr₀_lt hek_sent)
    have hg_ct := gamma_sendGhostCore_of_stampsLt interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins ab ct
      (Symbolic.Swarm.CREF.CliPure.SndPure.stampsLt_of_getMessageSentAt htr₀_lt hct_sent)
    have hct_len_lt : (kyberKey (gamma interp (realOpaqueSem interp) (sendGhostCore g₀ tr₀.length c.stdin usedCoins ab) ct)).length < 2 ^ 64 := by
      rw [hg_ct, ← hct_s, ← hkpk_eq, ctx.hkyb_len kpk hxk]; omega
    have hout_p : wire = preKeyWire items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId
        (keygenRegId ks.coinsA) (ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
        (gamma interp (realOpaqueSem interp) (sendGhostCore g₀ tr₀.length c.stdin usedCoins ab) ek)
        (gamma interp (realOpaqueSem interp) (sendGhostCore g₀ tr₀.length c.stdin usedCoins ab) ct)
        (gamma interp (realOpaqueSem interp) (sendGhostCore g₀ tr₀.length c.stdin usedCoins ab) (encMsg st_m usedCoins.length tr₀.length)) := by
      rw [← hmsg_eq]
      have hpw := Symbolic.Swarm.CREF.CliPure.SndPure.preKeySignalMessage_serialized_eq_preKeyWire
        (keygenRegId ks.coinsA) items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId
        (gamma interp (realOpaqueSem interp) (sendGhostCore g₀ tr₀.length c.stdin usedCoins ab) ek)
        (gamma interp (realOpaqueSem interp) (sendGhostCore g₀ tr₀.length c.stdin usedCoins ab) ct)
        items₀.baseKey g_st.session.localIdentity (ecKey (pubBytes interp (keygenIkSec ks.coinsA))) innerMsg
        (by rw [hg_ek]; exact hbk_s) (ctx.hloc_ik_of_alice hca) hct_len_lt ctx.hinner_lt
      rw [← hpw, ctx.hwire_eq]; simp only [hpp, ↓reduceIte]; unfold firstMessageBody
      rw [hxk, hreg_eq, hpp_eq, hkpk_eq]
      have hv : g_st.session.version = 4#32 := by simp [CryptoGames.LibsignalSession.SessionState.version, ctx.h_ver4]
      simp only [Option.map_some, hv, hct_s, hg_ct]; rfl
    have hwrap : runWrappedKg ev = true := by
      unfold runWrappedKg; rw [hev_cmd, hev_exit, ctx.hwire_eq]; simp only [hpp, ↓reduceIte]; rfl
    have hout_bm : BytesMatchEntryKeygen interp kyber1024KeyPair ks (realOpaqueSem interp)
        (sendGhostCore g₀ tr₀.length c.stdin usedCoins ab) .send wire
        ⟨.send, [ek, ct, encMsg st_m usedCoins.length tr₀.length], .preKeySend, none⟩
        (finalInitIdsKg evs) := by
      rw [hids_eq]; exact ⟨rfl, items₀.preKeyId, items₀.signedPreKeyId, kpk₀.preKeyId, rfl, hout_p⟩
    exact hfinish ab [ek, ct, encMsg st_m usedCoins.length tr₀.length] .preKeySend (Or.inr rfl)
      ⟨(fun _ ek' ct' msg hm => by rcases List.cons.inj hm with ⟨_, hm1⟩; rcases List.cons.inj hm1 with ⟨_, hm2⟩; exact ⟨(List.cons.inj hm2).1.symm, rfl⟩),
       (fun h => nomatch h)⟩
      (hwrap ▸ stepView_messageEncrypt_pending hst_m hns_ne hppk_a) hout_bm

private theorem append_singleton_inj_snd {α : Type} {l₁ l₂ : List α} {x y : α}
    (h : l₁ ++ [x] = l₂ ++ [y]) : l₁ = l₂ ∧ x = y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq] at hr
  exact ⟨List.reverse_injective hr.2, hr.1⟩

private theorem send_step_clean {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} (hInv : StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {wire : HwBytes} {files : DirectorySnapshot}
    {st : PqParty} {x : RecordExtras} {g_st : GhostState HwBytes}
    {sc : SenderChain} {remote : IdentityKey} {newPq pqMsg : HwBytes} {salt? : Salt}
    {nextCk : ChainKey} {innerMsg : SignalMessage} {s' : SessionState HwBytes}
    (ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg salt? nextCk innerMsg s') :
    let ev := runEventOfKg c (some (0, wire))
    ∀ g' ss vis, DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp kyber1024KeyPair
        ks kb (realOpaqueSem interp) g' ss vis (evs ++ [.run ev]) →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss (evs ++ [.run ev]) →
      StepInvAtKg interp ks (realOpaqueSem interp) g' ss (t.after ks c 0 wire files) (evs ++ [.run ev]) accepted := by
  dsimp only
  set ev : RunEvent := runEventOfKg c (some (0, wire))
  have hev_party : ev.party = c.party := rfl
  have hev_cmd : ev.cmd = .send peer := ctx.hcmd
  have hev_exit : ev.exit = some (0, wire) := rfl
  have hev_input : ev.input = c.stdin := by
    unfold ev runEventOfKg DY.Libsignal.Composed.Refinement.Keygen.runInputKg
    rw [ctx.hcmd]
  let rec₀ := encodeRecordUnderExtras (fun _ => x) g_st
  have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by dsimp only [rec₀]; have := ctx.hrec₀_lt32; omega
  intro g' ss vis hE hnrc
  obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, hss_eq, hvis_eq, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
    Symbolic.Proofs.Keygen.SlotEnv.matchesEventsKeygen_snoc_run1_split rfl hE hnrc
  have hi₁ := Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv
    (by unfold runTraceN; rw [runSteps_append]; exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible pre _ hpre)
    rfl (hInv.clean g' ss₁ vis₁ hE₁ hnrc₁)
  set tr₁ := runTraceN ks (ss₁ ++ pre)
  have hss_reassoc : ss = (ss₁ ++ pre) ++ s :: tail := by simpa [List.append_assoc] using hss_eq
  obtain ⟨hwf_pre, hwf_stail⟩ := (stepsWF_append_iff_kg (ss₁ ++ pre) (s :: tail) (setupTraceN ks)).mp (hss_reassoc ▸ hE.2.2.2.1.2.2.1)
  change DY.Libsignal.Composed.Refinement.StepsWF (s :: tail) tr₁ at hwf_stail
  have hReach₁ : tr₁.Reachable reachability := runSteps_reachable_snd (ss₁ ++ pre) hE.2.2.2.1.2.1 hwf_pre
  have hs_ok : s.ok tr₁ = true := hrm.2.2.2.2.1
  have hfits := hrm.2.2.1; rw [hev_cmd] at hfits
  have hs_enc_ex : ∃ stateIdx cLen pqIdx, s = .messageEncrypt c.party stateIdx cLen pqIdx := by
    cases s with
    | messageEncrypt me stateIdx cLen pqIdx =>
      have hp := hrm.2.1; simp only [Step.party?, Option.some.injEq, hev_party] at hp; exact ⟨stateIdx, cLen, pqIdx, by rw [hp]⟩
    | messageEncryptAbort _ _ => rw [step_messageEncryptAbort_ok_false] at hs_ok; cases hs_ok
    | _ => cases hfits
  obtain ⟨stateIdx, cLen, pqIdx, rfl⟩ := hs_enc_ex
  obtain ⟨rfl, hcur_m, st_m, hst_m, hns_m, hnext_eq⟩ := step_messageEncrypt_ok_inv hwf_stail.1 hwf_stail.2.1 hs_ok
  have hcLen_le_64 : cLen ≤ 64 := by rcases hwf_stail.2.1.1 with rfl | rfl | rfl <;> omega
  have hs_tr_eq : runTraceN ks ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]) = encTr tr₁ c.party stateIdx cLen st_m := by
    unfold runTraceN; rw [runSteps_append]; exact hnext_eq
  obtain ⟨_, rec_w, st_w, stateIdx_w, hdisj_w, hst_w, hcur_w, hrel_w, _, hks_w, _⟩ := hi₁.recInv c.party rec₀ ctx.hrec₀
  obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles hst_m hst_w hcur_m hcur_w
  obtain ⟨_, hrel_rr₀, _⟩ := normPending_and_stateRel_of_recInv_snd ctx.hrec₀_rb hdisj_w hrel_w
  obtain ⟨hspqr_gam, hidx_eq, _, hrk_eq, hpctr_eq, _, _⟩ := stateRel_extract_rr_snd hrel_rr₀ hks_w ctx.hsc_eq ctx.hrem_eq
  have hvis₂_sv := hrm.2.2.2.2.2.2.1
  obtain ⟨inp, drs, outs, hvis₂_split, hinp_m, hdrs_m, houts_m, _, _⟩ := hrm.2.2.2.2.2.2.2
  obtain ⟨v_out, rfl, hout_m⟩ : ∃ v_out, outs = [v_out] ∧
      BytesMatchEntryKeygen interp kyber1024KeyPair ks (realOpaqueSem interp)
        g' .send wire v_out (finalInitIdsKg evs) := by
    unfold OutputsMatchKeygen at houts_m; rw [hev_cmd] at houts_m; exact houts_m
  obtain ⟨hinner_std, haddrs_36⟩ := encryptAddresses_and_innerMsg_snd ctx.hwf ctx.hP ctx.hsess ctx.h_ver4 ctx.hinner_eq
    (fun hpp => (ctx.h_pending_case hpp).1)
  have hspqr_of_encMsg : ∀ (sendEntry : VisEntry),
      stepView (.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)) tr₁ (runWrappedKg ev) =
        ⟨.pt, [randTerm tr₁.length 32], .single, none⟩ ::
          ((if cLen = 0 then [] else [⟨.rng, [randTerm (tr₁.length + 1) cLen], .single, none⟩]) ++ [sendEntry]) →
      (v_out = sendEntry → gamma interp (realOpaqueSem interp) g' (encMsg st_m cLen tr₁.length) = innerMsg.serialized) →
      realSpqrModel.send (gamma interp (realOpaqueSem interp) g' st_m.spqr)
        (gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen)) =
        some (newPq, salt?, pqMsg) := by
    intro sendEntry hsv hgam_fn
    rw [hsv] at hvis₂_sv; rw [hvis₂_sv] at hvis₂_split
    injection hvis₂_split with hinp_eq htail_eq
    obtain ⟨hdrs_eq, hvout_eq⟩ := append_singleton_inj_snd htail_eq
    have hgam_enc := hgam_fn hvout_eq.symm
    have hpt_g : gamma interp (realOpaqueSem interp) g' (randTerm tr₁.length 32) = c.stdin := by
      rw [← hinp_eq] at hinp_m
      have hik : inputKindKg ev = .pt := by
        unfold inputKindKg; rw [hev_cmd]
      rw [hik, hev_input] at hinp_m; exact (List.cons.inj hinp_m.2).1
    have hcoins_g : gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen) = c.coins.take cLen := by
      by_cases hc0 : cLen = 0
      · subst hc0; rw [gamma_randTerm_zero_snd]; rfl
      · rw [← hdrs_eq] at hdrs_m; simp only [hc0, ↓reduceIte] at hdrs_m
        obtain ⟨pieces, _, hpref, hf2⟩ := hdrs_m
        cases pieces with
        | nil => cases hf2
        | cons piece rest =>
          cases hf2 with
          | cons hbm hnil =>
            cases hnil
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hpref
            have hev_coins : ev.coins = c.coins := rfl
            rw [hev_coins] at hpref
            have hp_eq : piece = gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen) := (List.cons.inj hbm.2).1.symm
            have hv_mem : (⟨.rng, [randTerm (tr₁.length + 1) cLen], .single, none⟩ : VisEntry) ∈ vis := by
              rw [hvis_eq, hvis₂_sv]; simp [hc0]
            have hp_len : piece.length = cLen := by
              rw [hp_eq, Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos interp (realOpaqueSem interp) g' (tr₁.length + 1) cLen hc0,
                hE.2.2.1.1 _ hv_mem rfl (tr₁.length + 1) cLen hc0 (List.mem_singleton_self _)]
            obtain ⟨_, hrest⟩ := hpref; rw [← hp_eq, ← hrest, List.take_left' hp_len]
    have hdraw_le := realSendDrawSize_le_of_encMsg_eq (interp := interp) (g := g')
      (st := st_m) (cLen := cLen) (ts := tr₁.length) (pt := c.stdin) (coins := c.coins.take cLen)
      (fullCoins := c.coins) (newPq := newPq) (pqMsg := pqMsg) (salt? := salt?)
      (sc := sc) (localId := g_st.session.localIdentity) (remote := remote)
      (previousCounter := g_st.session.previousCounter)
      (addrs := if g_st.session.pendingPreKey then some (serializeAddresses ks.aliceAddr ks.bobAddr) else none)
      ctx.hagree hrk_eq hidx_eq hpctr_eq hpt_g hcoins_g (by rw [List.length_take]; have := ctx.hcoins_len; omega)
      (by rw [hspqr_gam]; exact ctx.hspqr_send) haddrs_36 ⟨by rw [← hinner_std]; exact ctx.hinner_lt, by rwa [← hinner_std]⟩
    rw [hspqr_gam] at hdraw_le ⊢
    rw [hcoins_g, realSpqr_send_take_of_ge_drawSize g_st.session.pqRatchetState c.coins hdraw_le (by have := ctx.hcoins_len; omega)]
    exact ctx.hspqr_send
  have hspqr_send_cLen : realSpqrModel.send (gamma interp (realOpaqueSem interp) g' st_m.spqr)
      (gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen)) = some (newPq, salt?, pqMsg) := by
    have hrc₁ := hi₁.recCanon c.party rec₀ ctx.hrec₀
    cases hpp : g_st.session.pendingPreKey with
    | false =>
      have hpend_none := pendingPreKey_none_of_recCanon_false_snd hrc₁ ctx.hrec₀_rb hrec₀_lt63 ctx.hcanon₀ hst_m hcur_m hpp
      have hw_eq : wire = wireWhisperTag :: innerMsg.serialized := by rw [ctx.hwire_eq]; simp [hpp]; rfl
      have hwrap : runWrappedKg ev = false := by
        unfold runWrappedKg; rw [hev_cmd, hev_exit, hw_eq]; simp only [List.head?_cons]; decide
      refine hspqr_of_encMsg _ (hwrap ▸ stepView_messageEncrypt_whisper hst_m hns_m hpend_none) fun hvout => ?_
      rw [hvout] at hout_m; obtain ⟨_, ht_w, hwire_gam⟩ := hout_m.2; injection ht_w with ht_w; subst ht_w
      exact (List.cons.inj (hwire_gam.symm.trans hw_eq)).2
    | true =>
      obtain ⟨hca, kpk, hxk⟩ := ctx.h_pending_case hpp
      obtain ⟨_, halice⟩ := aliceInitPending_of_recCanon_true_snd hrc₁ ctx.hrec₀_rb ctx.hrec₀_lt32 ctx.hcanon₀ hpp
      obtain ⟨sess₀, _, _, items₀, kpk₀, st_a, stateIdx_a, _, _, ek, ct,
        hcan_s, _, _, hst_a, hcur_a, _, _, _, _, hppk_a, hids_eq,
        hreg_s, _, _, _, _, _, _, _, _, _, hpp_s, hts0_s, hbk_s, hkpk_s, hct_s, _⟩ := halice
      obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles (hca ▸ hst_m) hst_a hcur_m hcur_a
      obtain ⟨hpp_eq, hxk_eq, hreg_eq⟩ := aliceInitPending_extract_extras_snd hrec₀_lt63 ctx.hcanon₀ hcan_s hpp ctx.hts0_x hreg_s hpp_s hts0_s hkpk_s
      have hkpk_eq : kpk = kpk₀ := Option.some.inj (hxk.symm.trans hxk_eq)
      have hct_len_lt : (kyberKey (gamma interp (realOpaqueSem interp) g' ct)).length < 2 ^ 64 := by
        rw [← hct_s, ← hkpk_eq, ctx.hkyb_len kpk hxk]; omega
      have hwire_pw : wire = preKeyWire items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId
          (keygenRegId ks.coinsA) (ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
          (gamma interp (realOpaqueSem interp) g' ek) (gamma interp (realOpaqueSem interp) g' ct) innerMsg.serialized := by
        have hpw := Symbolic.Swarm.CREF.CliPure.SndPure.preKeySignalMessage_serialized_eq_preKeyWire
          (keygenRegId ks.coinsA) items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId _ _
          items₀.baseKey g_st.session.localIdentity (ecKey (pubBytes interp (keygenIkSec ks.coinsA))) innerMsg
          hbk_s (ctx.hloc_ik_of_alice hca) hct_len_lt ctx.hinner_lt
        rw [← hpw, ctx.hwire_eq]; simp only [hpp, ↓reduceIte]; unfold firstMessageBody
        rw [hxk, hreg_eq, hpp_eq, hkpk_eq]
        have hv : g_st.session.version = 4#32 := by simp [CryptoGames.LibsignalSession.SessionState.version, ctx.h_ver4]
        simp only [Option.map_some, hv, hct_s]; rfl
      have hwrap : runWrappedKg ev = true := by
        unfold runWrappedKg; rw [hev_cmd, hev_exit, ctx.hwire_eq]; simp only [hpp, ↓reduceIte]; rfl
      refine hspqr_of_encMsg _ (hwrap ▸ stepView_messageEncrypt_pending hst_m hns_m hppk_a) fun hvout => ?_
      rw [hvout, hids_eq] at hout_m; obtain ⟨_, _, _, hids_inj, hwire_gam⟩ := hout_m.2
      simp only [Option.some.injEq, Prod.mk.injEq] at hids_inj; obtain ⟨rfl, rfl, rfl⟩ := hids_inj
      exact preKeyWire_msg_inj_snd (hwire_gam.symm.trans hwire_pw)
  have hnc_pre : ∀ s ∈ ss₁ ++ pre, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx := fun x hx =>
    Symbolic.Proofs.DyWP.TraceWP.noCorruptReg_of_matchesEventsAtKeygen hE.2.2.2.2 x (by rw [hss_eq]; exact List.mem_append_left _ hx)
  have hi_step := stepInvAtKg_of_send_encTr ctx hi₁ hReach₁ hnc_pre hs_tr_eq hst_m hcur_m hns_m hspqr_send_cLen
  have happ_tail : Symbolic.Proofs.Keygen.SlotEnv.AppendsOnlyEnv
      (runTraceN ks ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)])) (runTraceN ks ss) := by
    have hss_tail : ss = ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]) ++ tail := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hss_eq
    rw [hss_tail]; unfold runTraceN
    conv_rhs => rw [runSteps_append _ tail (setupTraceN ks)]
    exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible tail _ htail
  exact Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv happ_tail rfl hi_step

/-- Shared direct-`ExplainsKeygen` `send` slot (`SlotSend`), matching
`MilestoneN0.CliKeygenSlotContracts.send` for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr` (`nsb-syn-26`). -/
theorem send_step_explained {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (_hext : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hagree : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks) (hpost : Symbolic.Proofs.Keygen.SlotEnv.PostBootCliCorrectFor Rel) {t : CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes} (hInv : StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {i : Inputs} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hvalid : DY.Libsignal.Composed.Refinement.Keygen.ValidCallKeygen ks kb.rawDirB t c) (hcmd : c.cmd = .send peer)
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c (t.dirs c.party) i)
    (hrel : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files) (evs ++ [.run (runEventOfKg c (some (code, out)))])
      accepted := by
  obtain ⟨hcoins_len_raw, hstdin_raw, hbnd, hbo, hcmd_body⟩ := hvalid
  unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hstdin_raw
  rw [hcmd] at hcoins_len_raw hstdin_raw hcmd_body
  have hcoins_len : c.coins.length = 64 := hcoins_len_raw
  have hstdin_lt : c.stdin.length < 2 ^ 32 := hstdin_raw
  obtain ⟨hparty, hpeer_eq, hbundle, hsent_lt, _⟩ := hcmd_body
  have hi_valid := Symbolic.Proofs.Keygen.SlotEnv.inputsFsValid_of_inputsForKg hin (fun _ _ h => by rw [hcmd] at h; cases h)
  obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨k_lr, seen_lr, hklr⟩, hdeq_d⟩ :=
    Symbolic.Proofs.DyWP.StepWP.caller_ctx_of_pqDirInvFor hwf hInv.dirInv hbnd hbo hparty
  let coinsVec : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins_len⟩
  have hfs := (Symbolic.Proofs.DyWP.FsBootEnv.fsReadEquiv_pqSendInputsFor_of_inputsForKg realPEParams ks.aliceAddr ks.bobAddr
    (pt := c.stdin) (sc := coinsVec) hpeer_valid hklr hdeq_d hin (by rw [hcmd, hpeer_eq, ← hpr_eq]) hbundle rfl rfl).2
  have hodeq := hpost.send ks.aliceAddr ks.bobAddr hwf.2.1 st c.stdin coinsVec i code out files
    hwf_st hstdin_lt hi_valid (by rw [hin.1, hcmd, hpeer_eq, ← hpr_eq]; rfl) hin.2.2.1 hfs hrel
  have hrej_fn : ∀ {c₁}, c₁ ≠ 0 → CryptoVerification.SignalSession.OutcomeDirReadEquiv
        (filesOf (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec).files)
        (filesOf i.files)
        (.exited c₁ [] (filesOf (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec).files))
        (.exited code out files) →
      StepInvKg interp ks kb (t.after ks c code out files)
        (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted := by
    intro c₁ hc₁ hodeq_r
    obtain ⟨hcode, hdeq_r, hpub_r⟩ := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_reject realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin (fun _ h => by cases h) (fun _ h => by cases h)
      (by rw [hbundle]; exact fun _ h => by cases h) (by rw [hbundle]; exact fun _ h => by cases h) hodeq_r
    exact Symbolic.Proofs.Keygen.SlotEnv.stepInvKg_rejected_run hwf (hcode ▸ hc₁) hparty hbo hdeq_r hpub_r hInv
  by_cases hcap : c.stdin.length > CryptoVerification.SignalSession.stdinCapBytes
  · simp only [hcap, ↓reduceIte] at hodeq; exact hrej_fn (by omega) hodeq
  · simp only [hcap, ↓reduceIte] at hodeq
    by_cases hmax : c.stdin.length > CryptoVerification.SignalSession.maxPlaintextBytes
    · simp only [hmax, ↓reduceIte] at hodeq; exact hrej_fn (by omega) hodeq
    · simp only [hmax, ↓reduceIte] at hodeq
      rcases hmod : pqSendModelFor realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec.toList with _ | _ | ⟨st_out, wire⟩
      · rw [hmod] at hodeq; cases hodeq
      · rw [hmod] at hodeq; exact hrej_fn (by omega) hodeq
      · rw [hmod] at hodeq
        obtain ⟨x, g_st, sc, remote, newPq, salt?, pqMsg, nextCk, innerMsg, s',
          hsess, hsc_eq, hrem_eq, htrust, _, hspqr_send, hnextCk, hinner_eq, hs'_eq,
          henc, hst_out_eq, hwire_eq⟩ := pqSendModelFor_some_some_inv hmod
        let g_st' : GhostState HwBytes := { g_st with session := s' }
        let st' : PqParty := { st with session := some (x, g_st') }
        have hst'_eq : st_out = st' := by
          rw [hst_out_eq, peerId_eq_of_trusts_snd hP.peerId_eq htrust]
          have hpid := hP.peerId_eq; cases st; simp only at hpid; subst hpid; rfl
        rw [hst'_eq] at hodeq
        simp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor, Option.map_some, CryptoVerification.SignalSession.observe] at hodeq
        obtain ⟨hcode_eq, hout_eq, hdeq_st', hpub'⟩ := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_ok realPEParams ks.aliceAddr ks.bobAddr
          (st := st) (st' := st') (cmd := .send (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
          (refExtra := []) (coins := coinsVec.toList) (stdin := c.stdin) (expOut := wire)
          hpeer_valid rfl hklr (Symbolic.Proofs.DyWP.FsBootEnv.same_paths_of_session_update realPEParams ks.aliceAddr ks.bobAddr st st' rfl rfl (Or.inr rfl) rfl rfl rfl rfl)
          hin (fun _ h => by cases h) (fun _ h => by cases h)
          (by rw [hbundle]; exact fun _ h => by cases h) (by rw [hbundle]; exact fun _ h => by cases h) hodeq
        subst hcode_eq; subst out
        have hdeq'_pair : CryptoVerification.SignalSession.DirReadEquiv (scrubDir files)
            (filesOf (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
              (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
              (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party) st')) := by
          simpa only [st', hmy_eq, hpr_eq] using hdeq_st'
        have hP' : PartyInvFor interp realPEParams ks accepted c.party st' (scrubDir files) := by
          have hst_pid : ({ st with peerId := some remote, session := some (x, g_st') } : PqParty) = st' := by
            rw [peerId_eq_of_trusts_snd hP.peerId_eq htrust]; have hpid := hP.peerId_eq; cases st; simp only at hpid; subst hpid; rfl
          have hreach' := Symbolic.Proofs.DyWP.StepWP.reachablePqxdhSessionFor_of_send hwf_st hsess henc
          have hP0 := Symbolic.Proofs.DyWP.FsBootEnv.partyInvFor_update_session (k := remote) (x := x) (g' := g_st')
            hP htrust hreach' (hst_pid.symm ▸ hdeq'_pair) hpub'
          exact hst_pid ▸ hP0
        have hwf_st' := wfPqFor_of_send_step hwf.2.1 hwf_st hsess henc
        have hdirInv' := Symbolic.Proofs.DyWP.StepWP.pqDirInvFor_update_party (code := 0) (out := wire) hwf hInv.dirInv hbo hparty
          (by unfold after
              have hnm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c := fun h => by
                rcases h with ⟨_, ⟨_, hr⟩, _⟩; rw [hcmd] at hr; cases hr
              simp [hnm]) hP' (fun _ => rfl)
        let rec₀ := encodeRecordUnderExtras (fun _ => x) g_st
        let rec₁ := encodeRecordUnderExtras (fun _ => x) g_st'
        let rr₀ := sessionToRecordRecPending (pqSession x g_st)
        let rr₁ := sessionToRecordRecPending (pqSession x g_st')
        have hrec₀ : t.records ks c.party = some rec₀ := by rw [Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hP, hsess]; rfl
        have hrec₁ : (t.after ks c 0 wire files).records ks c.party = some rec₁ := by
          rw [Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf (by simpa [after] using hP')]; rfl
        have hrec_ne : ∀ q, q ≠ c.party → (t.after ks c 0 wire files).records ks q = t.records ks q := fun q hq => by
          unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.records after; simp [hq]
        have hrec₀_rb : rec₀ = DY.Libsignal.Rust.recordBytes rr₀ := encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf_st hsess
        have hrec₁_rb : rec₁ = DY.Libsignal.Rust.recordBytes rr₁ := encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf_st' rfl
        have hcanon₀ := recordCanonical_Q_of_wfPqFor hwf_st hsess
        have hcanon₁ := recordCanonical_Q_of_wfPqFor hwf_st' rfl
        have hrec₀_lt32 := sessionRecord_len_lt32_snd hpeer_valid hwf_st hsess
        have hrec₁_lt32 := sessionRecord_len_lt32_snd (st := st') hpeer_valid hwf_st' rfl
        have hooo₀ : SpqrOooBounded g_st.session.pqRatchetState := by
          have h0 := hInv.oooAll c.party rec₀ hrec₀
          rw [hrec₀_rb, Symbolic.Swarm.CREF.CliPure.SndPure.pqStateOf_recordBytes_pure] at h0
          simpa only [rr₀, sessionToRecordRecPending_pqRatchetState, pqSession_pqRatchetState_eq] using h0
        have hooo₁_pq : SpqrOooBounded newPq :=
          (realSpqr_send_growth g_st.session.pqRatchetState c.coins newPq salt? pqMsg hooo₀ ((recordScopeP_of_wfPqFor hwf_st hsess) _ rfl) hspqr_send).1
        have hoooAll' : Symbolic.Swarm.CREF.COooAll ((t.after ks c 0 wire files).records ks) := fun q rec hq => by
          by_cases hqc : q = c.party
          · subst hqc; rw [hrec₁] at hq; injection hq with hq'; subst hq'
            rw [hrec₁_rb, Symbolic.Swarm.CREF.CliPure.SndPure.pqStateOf_recordBytes_pure]
            simpa only [rr₁, sessionToRecordRecPending_pqRatchetState, pqSession_pqRatchetState_eq, g_st', hs'_eq] using hooo₁_pq
          · rw [hrec_ne q hqc] at hq; exact hInv.oooAll q rec hq
        have hbobKyberNone' : Symbolic.Proofs.Keygen.SlotEnv.BobRecordKyberNoneKg ks (t.after ks c 0 wire files) := fun rr hrr => by
          by_cases hcb : c.party = ks.bob
          · rw [← hcb, hrec₁, hrec₁_rb] at hrr
            have hnp := recordBytes_injective (Option.some.inj hrr).symm
            rw [normPending_sessionToRecordRecPending] at hnp
            rw [← normPending_pendingKyberPreKey_none_iff_snd rr, hnp]
            have hprev := hInv.bobKyberNone rr₀ (by rw [← hcb, hrec₀, hrec₀_rb])
            rw [sessionToRecordRecPending_pendingKyberPreKey, pqSession_pendingKyberPreKey_eq] at hprev ⊢
            simpa only [g_st', hs'_eq] using hprev
          · rw [hrec_ne ks.bob (Ne.symm hcb)] at hrr; exact hInv.bobKyberNone rr hrr
        let ev := runEventOfKg c (some (0, wire))
        have hev_cmd : ev.cmd = .send peer := hcmd
        have hev_exit : ev.exit = some (0, wire) := rfl
        have hids_snoc : finalInitIdsKg (evs ++ [.run ev]) = finalInitIdsKg evs := by
          rw [Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg_snoc_run]; unfold Symbolic.Proofs.Keygen.SlotEnv.nextBundleIdsOfEventKg DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg; simp [hev_exit, hev_cmd]
        have hbobActiveBk' : ((t.after ks c 0 wire files).records ks ks.bob = none →
              activeBobBaseKeyKg ks (evs ++ [.run ev]) = none) ∧
            (∀ rr : RecordRec, (t.after ks c 0 wire files).records ks ks.bob = some (DY.Libsignal.Composed.Refinement.recordBytes rr) →
              activeBobBaseKeyKg ks (evs ++ [.run ev]) = some rr.current.aliceBaseKey) := by
          rw [Symbolic.Proofs.Keygen.SlotEnv.activeBobBaseKeyKg_snoc_run]; unfold nextBobBaseKeyKg; simp only [hev_cmd]
          by_cases hcb : c.party = ks.bob
          · refine ⟨(fun hnone => by rw [← hcb, hrec₁] at hnone; cases hnone), fun rr hrr => ?_⟩
            rw [← hcb, hrec₁, hrec₁_rb] at hrr
            have habk := congrArg (fun r => r.current.aliceBaseKey) (recordBytes_injective (Option.some.inj hrr).symm)
            rw [normPending_sessionToRecordRecPending, normPending_aliceBaseKey_snd] at habk
            rw [hInv.bobActiveBk.2 rr₀ (by rw [← hcb, hrec₀, hrec₀_rb]), habk]; rfl
          · rw [hrec_ne ks.bob (Ne.symm hcb)]; exact hInv.bobActiveBk
        have hwire_lt := Symbolic.Swarm.CREF.Cli.Slots.pqSendModelFor_wire_lt_2_64 hwf_st hsess hstdin_lt hmod
        have hinner_lt : innerMsg.serialized.length < 2 ^ 64 := by
          have := Symbolic.Swarm.CREF.Cli.Slots.messageEncrypt_pq_serialized_lt_for hstdin_lt henc; omega
        have hreach_pure := reachPqInvPure_of_wfPqFor hwf_st hsess
        have h_ver4 : g_st.session.sessionVersion = 4#32 := hreach_pure.1.1
        have hts0_x : x.pending.timestamp = 0#64 := hreach_pure.1.2.2.2.2.2.2.2.1
        have h_sent_body_and_case :
            (g_st.session.pendingPreKey = false → sentBodyKg wire = some innerMsg.serialized) ∧
            (g_st.session.pendingPreKey = true → c.party = ks.alice ∧ ∃ kpk, x.kyber = some kpk ∧ sentBodyKg wire = some innerMsg.serialized) := by
          refine ⟨(fun hppF => by rw [show wire = wireWhisperTag :: innerMsg.serialized by rw [hwire_eq]; simp [hppF]; rfl]; exact sentBodyKg_whisper_wire _), fun hppT => ?_⟩
          obtain ⟨g₀, ss₀, vis₀, hE₀, hnrc₀⟩ := hInv.witness
          obtain ⟨hca, halice⟩ := aliceInitPending_of_recCanon_true_snd ((hInv.clean g₀ ss₀ vis₀ hE₀ hnrc₀).recCanon c.party rec₀ hrec₀) hrec₀_rb hrec₀_lt32 hcanon₀ hppT
          obtain ⟨sess₀, _, _, items₀, kpk₀, _, _, _, _, _, ct₀, hcan_s, _, _, _, _, _, _, _, _, _, _, hreg_s, _, _, _, _, _, _, _, _, _, hpp_s, hts0_s, _, hkpk_s, hct_s, _⟩ := halice
          obtain ⟨_, hxk_eq, _⟩ := aliceInitPending_extract_extras_snd (by omega) hcanon₀ hcan_s hppT hts0_x hreg_s hpp_s hts0_s hkpk_s
          obtain ⟨hinner_std, _⟩ := encryptAddresses_and_innerMsg_snd hwf hP hsess h_ver4 hinner_eq (fun _ => hca)
          have hinner_p := by simpa [hppT] using hinner_std
          have hw_eq : wire = wirePrekeyTag :: (PreKeySignalMessage.new 4#8 x.localRegistrationId x.pending.preKeyId
              x.pending.signedPreKeyId (some ⟨kpk₀.preKeyId, kyberKey (gamma interp (realOpaqueSem interp) g₀ ct₀)⟩)
              x.pending.baseKey g_st.session.localIdentity innerMsg).serialized := by
            rw [hwire_eq]; simp only [hppT, ↓reduceIte]; unfold firstMessageBody
            have hv : g_st.session.version = 4#32 := by simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
            rw [hxk_eq]; simp only [Option.map_some, hv, hct_s]; rfl
          refine ⟨hca, kpk₀, hxk_eq, ?_⟩
          rw [hw_eq, hinner_p] at hwire_lt ⊢
          exact sentBodyKg_pending_wire_for realCrypto.F x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
            kpk₀.preKeyId (gamma interp (realOpaqueSem interp) g₀ ct₀) (serializeAddresses ks.aliceAddr ks.bobAddr)
            x.pending.baseKey g_st.session.localIdentity remote _ sc.ratchetKey.publicKey sc.chainKey.index
            g_st.session.previousCounter _ pqMsg (serializeAddresses_length_for hwf.2.1) hwire_lt
        have hsent_body : sentBodyKg wire = some innerMsg.serialized := by
          cases hpp : g_st.session.pendingPreKey with
          | false => exact h_sent_body_and_case.1 hpp
          | true => exact (h_sent_body_and_case.2 hpp).2.choose_spec.2
        have hsent_after : (t.after ks c 0 wire files).sent = t.sent ++ [innerMsg.serialized] := by
          unfold after; simp [hcmd, hsent_body]
        have hloc_ik_of_alice : c.party = ks.alice → g_st.session.localIdentity.serialize = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) := fun hca => by
          have hmeA := hP.me_eq; rw [hca] at hmeA; simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, ↓reduceIte] at hmeA
          have hsl_len : (DY.Libsignal.Composed.Refinement.slice ks.coinsA 0 32).length = 32 := by
            unfold DY.Libsignal.Composed.Refinement.slice; rw [List.length_take, List.length_drop, hwf.2.2.2.2.1]; unfold DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen; omega
          have h_id_eq : g_st.session.localIdentity.publicKey.bytes.toList = pubBytes interp (keygenIkSec ks.coinsA) := by
            rw [hreach_pure.1.2.2.2.1, hmeA]; exact keyPairOf_pubKey_clamp_eq_pubBytes_snd hagree hsl_len
          unfold IdentityKey.serialize PublicKey.serialize ecKey; rw [h_id_eq]; rfl
        have ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg salt? nextCk innerMsg s' :=
          ⟨hagree, hwf, hcmd, hcoins_len, hbo, hP, hsess, hdeq'_pair, hsc_eq, hrem_eq, hspqr_send, hnextCk, hinner_eq, hs'_eq, hwire_eq,
           hrec₀, hrec₁, hrec_ne, hrec₀_rb, hrec₁_rb, hrec₀_lt32, hrec₁_lt32, hcanon₀, hcanon₁, recordInScopeP_of_wfPqFor hwf_st' rfl,
           recordScopeP_of_wfPqFor hwf_st' rfl, hooo₁_pq, hinner_lt, h_ver4, hts0_x, hreach_pure.1.2.2.2.2.2.2.2.2.2.2,
           fun hpp => let ⟨hca, kpk, hxk, _⟩ := h_sent_body_and_case.2 hpp; ⟨hca, kpk, hxk⟩, hloc_ik_of_alice, hsent_after, hids_snoc⟩
        exact
          { dirInv := hdirInv'
            oooAll := hoooAll'
            bobKyberNone := hbobKyberNone'
            bobActiveBk := hbobActiveBk'
            sendsFit := Symbolic.Proofs.Keygen.SlotEnv.sendsFitKg_snoc_run hInv.sendsFit fun _ out' _ hex => by
              have hout' : wire = out' := congrArg Prod.snd (Option.some.inj hex)
              exact hout' ▸ hwire_lt
            sentMatch := by
              rw [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg_append, ← hInv.sentMatch]
              unfold after
              simp only [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg, runEventOfKg, hcmd, List.append_nil]
            witness := send_step_witness hInv ctx hsent_lt
            clean := send_step_clean hInv ctx }

end Symbolic.Proofs.Keygen.SlotSend
