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

/-! ## 1. Closed `realOpaqueSem` ↔ `realPEParams` SPQR Send & Draw-Size Bridge -/

/-- Closed SPQR V1 send model used directly by both `realPEParams` and `realOpaqueSem`. -/
@[expose] noncomputable def realSpqrModel : SpqrModel :=
  spqrV1 realCrypto.F realPqxdhPrims.K

/-- State-only SPQR `send` draw size (`0`, `32`, or `64` bytes) for `realPEParams`. -/
noncomputable def realSendDrawSize (st : HwBytes) : Nat :=
  trSendDrawSize realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st

/-- Exact prefix (`0`, `32`, or `64` bytes) of `r_coins` drawn by `realSpqrModel.send`. -/
noncomputable def realSendCoins (pq r_coins : HwBytes) : HwBytes :=
  r_coins.take (realSendDrawSize pq)

private theorem generate_eq_match_kg (K : MlKem) (tape : HwBytes) :
    generate K tape =
      match (if h : (tape.take KEY_GENERATION_SEED_SIZE).length = KEY_GENERATION_SEED_SIZE
             then some ⟨tape.take KEY_GENERATION_SEED_SIZE, h⟩ else none) with
      | none => .error (.rngExhausted KEY_GENERATION_SEED_SIZE tape.length)
      | some seed =>
        let (hdr, ek, dk) := K.fromSeed seed
        .ok ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList },
          tape.drop KEY_GENERATION_SEED_SIZE) := rfl

private theorem encaps1_eq_match_kg (K : MlKem) (hdr : Header) (tape : HwBytes) :
    encaps1 K hdr tape =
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

private def encaps1Out_kg (K : MlKem) (hdr : Header) (rand : List.Vector (BitVec 8) 32)
    (rest : HwBytes) :
    Except StatesPanic ((Ciphertext1 × EncapsulationState × Secret) × HwBytes) :=
  match K.encaps1 hdr rand with
  | none => .error .encaps1Failed
  | some (ct1, es, ss) => .ok ((ct1.toList, es.toList, ss.toList), rest)

private theorem length_take_of_le_kg {n : Nat} {tape : HwBytes} (h : n ≤ tape.length) :
    (tape.take n).length = n := by rw [List.length_take]; omega

private theorem generate_of_le_kg (K : MlKem) {tape : HwBytes} (h : 64 ≤ tape.length) :
    generate K tape = .ok (keysOf_kg K ⟨tape.take 64, length_take_of_le_kg h⟩, tape.drop 64) := by
  rw [generate_eq_match_kg]
  have hlen : (tape.take KEY_GENERATION_SEED_SIZE).length = KEY_GENERATION_SEED_SIZE :=
    length_take_of_le_kg h
  rw [dite_eq_left hlen]; rfl

private theorem generate_take_kg (K : MlKem) {tape : HwBytes} (h : 64 ≤ tape.length) :
    generate K (tape.take 64) = .ok (keysOf_kg K ⟨tape.take 64, length_take_of_le_kg h⟩, []) := by
  have h' : 64 ≤ (tape.take 64).length := by rw [length_take_of_le_kg h]
  rw [generate_of_le_kg K h']; simp only [List.drop_take, Nat.sub_self, List.take_zero]
  have hv : (⟨(tape.take 64).take 64, length_take_of_le_kg h'⟩ : List.Vector (BitVec 8) 64) =
      ⟨tape.take 64, length_take_of_le_kg h⟩ := Subtype.ext (by simp)
  rw [hv]

private theorem encaps1_of_le_kg (K : MlKem) (hdr : Header) {tape : HwBytes}
    (h : 32 ≤ tape.length) :
    encaps1 K hdr tape =
      encaps1Out_kg K hdr ⟨tape.take 32, length_take_of_le_kg h⟩ (tape.drop 32) := by
  rw [encaps1_eq_match_kg]
  have hlen : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE := length_take_of_le_kg h
  rw [dite_eq_left hlen]; rfl

private theorem encaps1_take_kg (K : MlKem) (hdr : Header) {tape : HwBytes}
    (h : 32 ≤ tape.length) :
    encaps1 K hdr (tape.take 32) =
      encaps1Out_kg K hdr ⟨tape.take 32, length_take_of_le_kg h⟩ [] := by
  have h' : 32 ≤ (tape.take 32).length := by rw [length_take_of_le_kg h]
  rw [encaps1_of_le_kg K hdr h']; simp only [List.drop_take, Nat.sub_self, List.take_zero]
  have hv : (⟨(tape.take 32).take 32, length_take_of_le_kg h'⟩ : List.Vector (BitVec 8) 32) =
      ⟨tape.take 32, length_take_of_le_kg h⟩ := Subtype.ext (by simp)
  rw [hv]

private theorem ok_bind_kg {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x : Except ε α) >>= f = f x := rfl

private theorem liftM_spqr_ok_kg {α : Type} (v : α) :
    (liftM (Except.ok v : Except CryptoVerification.LibsignalSpqrV1.SpqrPanic α) :
      Except StatesPanic α) = .ok v := rfl

private def statesSendCore_kg {P : PolyApi} {Au : AuthApi} (K : MlKem) (s : States P Au)
    (pre : HwBytes) : StatesResult (V1Send P Au) := (s.send K pre).map Prod.fst

private theorem states_send_eq_kg {P : PolyApi} {Au : AuthApi} (K : MlKem) (s : States P Au)
    (tape : HwBytes) (h : statesDrawSize s ≤ tape.length) :
    s.send K tape =
      (statesSendCore_kg K s (tape.take (statesDrawSize s))).map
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

private def sendPost_kg (D : SpqrApiDeps) (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn)
    (statePb : PqRatchetStatePB D.V1StatePB)
    (q : SpqrApiResult (D.MessageV1 × Option CryptoVerification.LibsignalSpqrV1.EpochSecret ×
      D.States) × HwBytes) :
    SpqrApiResult Send × HwBytes :=
  let (sendRes, tape') := q
  match sendRes with
  | .error e => (.error e, tape')
  | .ok (msg, key, st1) => (sendAfterStates D hkdf statePb msg key st1, tape')

private theorem sendPost_eq_kg (D : SpqrApiDeps) (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn)
    (statePb : PqRatchetStatePB D.V1StatePB)
    (q : SpqrApiResult (D.MessageV1 × Option CryptoVerification.LibsignalSpqrV1.EpochSecret ×
      D.States) × HwBytes) :
    sendPost_kg D hkdf statePb q =
      ((match q.1 with
        | .error e => .error e
        | .ok (msg, key, st1) => sendAfterStates D hkdf statePb msg key st1), q.2) := by
  rcases q with ⟨r, t⟩; rcases r with _ | ⟨_, _, _⟩ <;> rfl

private theorem send_eq_preSend_kg (D : SpqrApiDeps)
    (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn) (state tape : HwBytes) :
    CryptoVerification.LibsignalSpqrV1.send D hkdf state tape =
      match preSend_kg D state with
      | .error r => (r, tape)
      | .ok (statePb, st0) => sendPost_kg D hkdf statePb (D.statesSend st0 tape) := by
  unfold CryptoVerification.LibsignalSpqrV1.send preSend_kg sendPost_kg
  rcases decodeState D state with _ | statePb; · rfl
  dsimp only; rcases statePb.inner with _ | pb; · rfl
  dsimp only; rcases D.statesFromPb pb with _ | st0 <;> rfl

private theorem send_of_preSend_ok_kg (D : SpqrApiDeps)
    (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn) {st : HwBytes}
    {statePb : PqRatchetStatePB D.V1StatePB} {st0 : D.States}
    (hp : preSend_kg D st = .ok (statePb, st0)) (tape : HwBytes) :
    CryptoVerification.LibsignalSpqrV1.send D hkdf st tape =
      ((match (D.statesSend st0 tape).1 with
        | .error e => .error e
        | .ok (msg, key, st1) => sendAfterStates D hkdf statePb msg key st1),
       (D.statesSend st0 tape).2) := by
  have h1 := send_eq_preSend_kg D hkdf st tape
  rw [hp] at h1
  exact h1.trans (sendPost_eq_kg D hkdf statePb (D.statesSend st0 tape))

private theorem trSendDrawSize_eq_kg (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st : HwBytes) :
    trSendDrawSize F K mac st =
      match preSend_kg (spqrDepsWithMac F K mac) st with
      | .error _ => 0
      | .ok (_, st0) => statesDrawSize st0 := by
  unfold trSendDrawSize preSend_kg
  rcases decodeState (spqrDepsWithMac F K mac) st with _ | statePb; · rfl
  dsimp only; rcases statePb.inner with _ | pb; · rfl
  dsimp only; rcases (spqrDepsWithMac F K mac).statesFromPb pb with _ | st0 <;> rfl

private def statesSendBody_kg (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st0 : States spqrPolyApi (Symbolic.Swarm.TRREF.SpqrSemOf.spqrAuthApiWithMac F mac))
    (t : HwBytes) :
    SpqrApiResult (CryptoVerification.LibsignalSpqrV1.Message spqrPolyApi ×
      Option CryptoVerification.LibsignalSpqrV1.EpochSecret ×
      States spqrPolyApi (Symbolic.Swarm.TRREF.SpqrSemOf.spqrAuthApiWithMac F mac)) × HwBytes :=
  match st0.send K t with
  | .ok (sOut, tape') => (.ok (sOut.msg, sOut.key, sOut.state), tape')
  | .error (.err e) => (.error (.err e), t)
  | .error (.panic _) => (.error (.panic .v1), t)

private theorem statesSend_fst_take_kg (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st0 : States spqrPolyApi (Symbolic.Swarm.TRREF.SpqrSemOf.spqrAuthApiWithMac F mac))
    (tape : HwBytes) (h : statesDrawSize st0 ≤ tape.length) :
    ((spqrDepsWithMac F K mac).statesSend st0 (tape.take (statesDrawSize st0))).1 =
      ((spqrDepsWithMac F K mac).statesSend st0 tape).1 := by
  have h' : statesDrawSize st0 ≤ (tape.take (statesDrawSize st0)).length := by
    rw [length_take_of_le_kg h]
  change (statesSendBody_kg F K mac st0 (tape.take (statesDrawSize st0))).1 =
    (statesSendBody_kg F K mac st0 tape).1
  unfold statesSendBody_kg
  rw [states_send_eq_kg K st0 (tape.take _) h', List.take_take, Nat.min_self,
      states_send_eq_kg K st0 tape h]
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

theorem realSendCoins_prefix (pq r_coins : HwBytes) : realSendCoins pq r_coins <+: r_coins :=
  List.take_prefix _ _

theorem realSendCoins_length_cases (pq : HwBytes) {r_coins : HwBytes} (hr : r_coins.length = 64) :
    (realSendCoins pq r_coins).length = 0 ∨
    (realSendCoins pq r_coins).length = 32 ∨
    (realSendCoins pq r_coins).length = 64 := by
  have hle := realSendDrawSize_le_64 pq
  have hlen : (realSendCoins pq r_coins).length = realSendDrawSize pq := by
    unfold realSendCoins; rw [List.length_take]; omega
  rw [hlen]
  exact realSendDrawSize_cases pq

theorem realSpqr_send_take_drawSize (st tape : HwBytes) (hlen : realSendDrawSize st ≤ tape.length) :
    realSpqrModel.send st (tape.take (realSendDrawSize st)) = realSpqrModel.send st tape ∧
      (realSpqrModel.sendPanics st (tape.take (realSendDrawSize st)) ↔
        realSpqrModel.sendPanics st tape) := by
  let F := realCrypto.F
  let K := realPqxdhPrims.K
  let mac := hmacFnOfSha F
  have hdeps : spqrDepsWithMac F K mac = spqrDeps F K := spqrDepsWithMac_hmacFnOfSha F K
  have hfst :
      (CryptoVerification.LibsignalSpqrV1.send (spqrDepsWithMac F K mac) (spqrHkdfWith F)
        st (tape.take (trSendDrawSize F K mac st))).1 =
      (CryptoVerification.LibsignalSpqrV1.send (spqrDepsWithMac F K mac) (spqrHkdfWith F)
        st tape).1 := by
    change trSendDrawSize F K mac st ≤ tape.length at hlen
    rw [trSendDrawSize_eq_kg] at hlen ⊢
    rcases hp : preSend_kg (spqrDepsWithMac F K mac) st with r | ⟨statePb, st0⟩
    · rw [send_eq_preSend_kg, send_eq_preSend_kg, hp]
    · rw [hp] at hlen; dsimp only at hlen ⊢
      rw [send_of_preSend_ok_kg _ _ hp, send_of_preSend_ok_kg _ _ hp]
      dsimp only; rw [statesSend_fst_take_kg F K mac st0 tape hlen]
  rw [hdeps] at hfst
  have hfst' :
      (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F)
        st (tape.take (realSendDrawSize st))).1 =
      (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F) st tape).1 := hfst
  refine ⟨?_, ?_⟩
  · change (toSpqrModel (spqrDeps F K) (spqrHkdfWith F)).send st (tape.take (realSendDrawSize st)) =
      (toSpqrModel (spqrDeps F K) (spqrHkdfWith F)).send st tape
    unfold toSpqrModel; dsimp only; rw [hfst']
  · change (toSpqrModel (spqrDeps F K) (spqrHkdfWith F)).sendPanics st (tape.take (realSendDrawSize st)) ↔
      (toSpqrModel (spqrDeps F K) (spqrHkdfWith F)).sendPanics st tape
    unfold toSpqrModel CryptoVerification.LibsignalSpqrV1.sendPanicsPureB; dsimp only; rw [hfst']

theorem realSpqr_send_sendCoins (pq : HwBytes) {r_coins : HwBytes} (hr : r_coins.length = 64) :
    realSpqrModel.send pq (realSendCoins pq r_coins) = realSpqrModel.send pq r_coins ∧
      (realSpqrModel.sendPanics pq (realSendCoins pq r_coins) ↔
        realSpqrModel.sendPanics pq r_coins) :=
  realSpqr_send_take_drawSize pq r_coins (by rw [hr]; exact realSendDrawSize_le_64 pq)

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
    (hb : SpqrOooBounded pq) (hlen : pq.length < 2 ^ 32)
    (h : realSpqrModel.send pq rest = some (pq', salt, msgPq)) :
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
  ∀ authKey params,
    b.view? DY.Spqr.InitState.SubF = some ⟨authKey, params⟩ →
    (gamma interp S g authKey).length = 32 ∧ gamma interp S g params = [0#8]

theorem spqrInitA2B32Kg_of_kdf (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {b : DY.Bytes} (h : SpqrInitA2BKdf b) :
    SpqrInitA2B32Kg interp S g b := by
  intro authKey params hx
  obtain ⟨rfl, s, m, rfl⟩ := h authKey params hx
  exact ⟨by rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_kdfExtract_tr]
            exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _,
    Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b interp S g⟩

/-- Direct SPQR `send` concretization bridge for the closed zero-existential `realOpaqueSem interp`
against `realSpqrModel = spqrV1 realCrypto.F realPqxdhPrims.K` (zero `mlkemOf` or `compSemOf`). -/
theorem gamma_spqrSend_realOpaqueSem (interp : ExternInterpretation)
    (g : Ghost) (stSpqr coinsTerm : DY.Bytes)
    {newPqState pqMsgBytes : HwBytes} {salt? : Salt}
    (hinit : SpqrInitA2B32Kg interp (realOpaqueSem interp) g stSpqr)
    (hsend : realSpqrModel.send
      (gamma interp (realOpaqueSem interp) g stSpqr)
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
        (spqrInitB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F)
          (gamma interp S g authKey) [0#8])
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
    change spqrKeyBytes (realSpqrChainKeyKg (gamma interp S g authKey) [0#8]
      (spqrLeBytes4 1#32)) = _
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
  have hk_rt : CryptoGames.HKDF.bytesToKey32 (keyToBytes32 key) = key :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.bytesToKey32_keyToBytes32 key
  have hiv_rt : CryptoGames.CBC.bytesToBlock (blockToBytesLE iv) = iv :=
    ByteSpecs.bytesToBlock_blockToBytesLE iv
  dsimp only [realCliHooksKg] at henc
  rw [hk_rt, hiv_rt] at henc
  rw [henc]
  rfl

/-! ## 2. Address-Parametric `sendPendingGhostFor` & Inner-Message Wire Bridge -/

/-- Address-parametric pending-prekey `send` ghost update for arbitrary `(aA, aB)`. -/
@[expose] def sendPendingGhostFor (g : Ghost) (ts : Nat) (pt coins : HwBytes)
    (aA aB : Address) : Ghost :=
  setSendAddr
    { g with σ := updateFreshAt (updateFreshAt g.σ ts 32 pt) (ts + 1) coins.length coins }
    ts (serializeAddresses aA aB)

theorem sendPendingGhostFor_addr_encWire (g : Ghost) (st : TRState) (coinsLen ts : Nat)
    (pt coins : HwBytes) (aA aB : Address) :
    (sendPendingGhostFor g ts pt coins aA aB).addr (encWire st coinsLen ts) =
      serializeAddresses aA aB := by
  simp [sendPendingGhostFor, setSendAddr, isFreshSendWire_encWire]

theorem gamma_sendPendingGhostFor_pt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (pt coins : HwBytes) (aA aB : Address) :
    gamma interp S (sendPendingGhostFor g ts pt coins aA aB) (randTerm ts 32) = pt := by
  rw [gamma_randTerm_ne_zero _ _ _ ts 32 (by decide)]
  simp [sendPendingGhostFor, setSendAddr, updateFreshAt]

unseal DY.Bytes in
private instance subRandomSS (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    DY.Bytes.SubFunction (DY.Libsignal.Composed.Refinement.concretizeRandom g)
      (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

unseal DY.Bytes in
private instance subConcatSS (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    DY.Bytes.SubFunction concretizeConcat (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, concatFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

unseal DY.Bytes in
private instance subTrWireSS (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    DY.Bytes.SubFunction (concretizeTrWire g) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, trWireFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

theorem gamma_sendPendingGhostFor_coins_all (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins : HwBytes) (aA aB : Address) :
    gamma interp S (sendPendingGhostFor g ts pt coins aA aB)
      (randTerm (ts + 1) coins.length) = coins := by
  by_cases h : coins.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h
    subst hnil
    unfold gamma gamma' randTerm
    rw [DY.Bytes.rec_eq (concretizeRandom (sendPendingGhostFor g ts pt [] aA aB))
      (concretizeAll interp S (sendPendingGhostFor g ts pt [] aA aB))]
    rfl
  · rw [gamma_randTerm_ne_zero _ _ _ (ts + 1) coins.length h]
    simp [sendPendingGhostFor, setSendAddr, updateFreshAt]

theorem gamma_sendGhost_coins_all_kg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins : HwBytes) :
    gamma interp S (sendGhost g ts pt coins) (randTerm (ts + 1) coins.length) = coins := by
  by_cases h : coins.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h
    subst hnil
    unfold gamma gamma' randTerm
    rw [DY.Bytes.rec_eq (concretizeRandom (sendGhost g ts pt []))
      (concretizeAll interp S (sendGhost g ts pt []))]
    rfl
  · exact gamma_sendGhost_coins interp S g ts pt coins h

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

private theorem parseUuidBytes_eq_cli (s : String) :
    LibsignalBinary.Proofs.Cli.AddressParamDefs.parseUuidBytes s =
      DY.Libsignal.Composed.Refinement.Cli.parseUuidBytes s :=
  parseUuidPairs_eq_cli (s.toList.filter (· != '-'))

theorem serializeAddresses_eq_cli (a b : Address) :
    serializeAddresses a b = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses a b := by
  unfold serializeAddresses DY.Libsignal.Composed.Refinement.Cli.serializeAddresses
    serializeAddress DY.Libsignal.Composed.Refinement.Cli.serializeAddress
  rw [parseUuidBytes_eq_cli, parseUuidBytes_eq_cli]

theorem serializeAddress_length_for {a : Address} (ha : ValidCliAddress a) :
    (serializeAddress a).length = 18 := by
  unfold serializeAddress
  simp [parseUuidBytes_length ha.1]

theorem serializeAddresses_length_for {aA aB : Address} (hpair : ValidAddressPair aA aB) :
    (serializeAddresses aA aB).length = 36 := by
  unfold serializeAddresses
  rw [List.length_append, serializeAddress_length_for hpair.1, serializeAddress_length_for hpair.2.1]

theorem encodeBytesField6_of_length_36 {addr : HwBytes} (hlen : addr.length = 36) :
    encodeBytesField 6 (some addr) =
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
    CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8 rk counter previousCounter
        ctext pqMsgBytes (some addr) =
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
    have h1 : ctext.length ≤
        (CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8 rk counter
          previousCounter ctext [] none).length := by
      dsimp [CryptoGames.LibsignalSession.serializeContent, protoSignalCodec,
        CryptoVerification.LibsignalProtoCodec.encode, encodeBytesField]
      simp only [List.length_append]; omega
    have h2 : pqMsgBytes.length ≤ (CryptoVerification.E2E.Record.bytesField 5 pqMsgBytes).length := by
      unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField
      split_ifs with h <;> simp [h]; omega
    omega
  | some a =>
    rw [List.length_append, serializeContent_some_addr_eq, List.length_append,
        serializeContent_eq_append_bytesField5, List.length_append] at hmsg
    have h1 : ctext.length ≤
        (CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8 rk counter
          previousCounter ctext [] none).length := by
      dsimp [CryptoGames.LibsignalSession.serializeContent, protoSignalCodec,
        CryptoVerification.LibsignalProtoCodec.encode, encodeBytesField]
      simp only [List.length_append]; omega
    have h2 : pqMsgBytes.length ≤ (CryptoVerification.E2E.Record.bytesField 5 pqMsgBytes).length := by
      unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField
      split_ifs with h <;> simp [h]; omega
    omega

private theorem gamma_concat_ss (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (a b : DY.Bytes) :
    gamma interp S g (DY.Concat.concat a b) = gamma interp S g a ++ gamma interp S g b := by
  unfold gamma gamma'
  show ((({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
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
theorem innerMsg_serialized_eq_gamma_encMsg_real
    (interp : ExternInterpretation) (hmatch : RealPrimsMatchKg interp)
    (g' : Ghost) (ts : Nat) (pt coins : HwBytes) (st : TRState)
    (sc : SenderChain) (localId remote : IdentityKey) (previousCounter : BitVec 32)
    (addrs : Option HwBytes) (newPqState pqMsgBytes : HwBytes) (salt? : Salt)
    (hinit : SpqrInitA2BKdf st.spqr)
    (hpt_gam : gamma interp (realOpaqueSem interp) g' (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (realOpaqueSem interp) g' (randTerm (ts + 1) coins.length) = coins)
    (haddr_gam : g'.addr (encWire st coins.length ts) = addrs.getD [])
    (haddr_len : ∀ a, addrs = some a → a.length = 36)
    (hsend : realSpqrModel.send (gamma interp (realOpaqueSem interp) g' st.spqr) coins =
      some (newPqState, salt?, pqMsgBytes))
    (hidx : sc.chainKey.index = st.ns.toBitVec)
    (hpctr : previousCounter = st.pn.toBitVec)
    (hck : keyToBytes32 sc.chainKey.key = gamma interp (realOpaqueSem interp) g' st.cks)
    (hrk : sc.ratchetKey.publicKey.bytes.toList =
      gamma interp (realOpaqueSem interp) g' (DY.DiffieHellman.dhPk st.dhs))
    (hloc : localId.serialize = gamma interp (realOpaqueSem interp) g' st.myIk)
    (hrem : remote.serialize = gamma interp (realOpaqueSem interp) g' st.peerIk)
    (hinner_lt :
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
    gamma interp S g' (kdfCk st.cks).1 =
      CryptoGames.Ratchet.chainHmac F sc.chainKey.key CryptoGames.Ratchet.chainKeySeed ∧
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
  have hstep : gamma interp S g' (kdfCk st.cks).1 =
      CryptoGames.Ratchet.chainHmac F sc.chainKey.key CryptoGames.Ratchet.chainKeySeed := by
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
  have hct_gam : ctext =
      gamma interp S g' (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32)) := by
    dsimp only [ctext]
    rw [realCrypto_aesCbcEncrypt_eq interp hmatch, ← hpt_gam, hmk_c, hmk_iv, gamma_symEnc_tr]
  have hwire_def : encWire st coins.length ts =
      trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
        (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32)) pqTerm := rfl
  have hwire_gam : CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8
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

private theorem paddedVarint_zero_len_aux_kg :
    ∀ (k n : Nat), n < 128 ^ (k + 1) → (paddedVarint n 0).length ≤ k + 1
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

private theorem paddedVarint_zero_len_le_kg (n : Nat) (h : n < 2 ^ 64) :
    (paddedVarint n 0).length ≤ 10 :=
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
  key_len := paddedVarint_zero_len_le_kg _
    (by show t * 8 + 0 < 2 ^ 64; rcases ht with rfl | rfl <;> decide)
  head_lt := hn
  head_len := paddedVarint_zero_len_le_kg _ hn
  wireType := by simp only [DY.Libsignal.Refinement.WireTypeOk]; omega

private def honestExtras_kg (addr pq : HwBytes) : List FieldItem :=
  (if pq = [] then [] else [.extra 5 (.bytes pq) 0 0]) ++
    (if addr = [] then [] else [.extra 6 (.bytes addr) 0 0])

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
    have hk : ∀ it ∈ honestExtras_kg addr pq,
        it = .extra 5 (.bytes pq) 0 0 ∨ it = .extra 6 (.bytes addr) 0 0 := by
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
      simp [DY.Libsignal.Refinement.lastWithTag, honestVar_kg, honestExtras_kg,
        DY.TrWire.FieldItem.tag, h1, h2]⟩
  lastCounter := ⟨0, 0, by
    by_cases h1 : pq = [] <;> by_cases h2 : addr = [] <;>
      simp [DY.Libsignal.Refinement.lastWithTag, honestVar_kg, honestExtras_kg,
        DY.TrWire.FieldItem.tag, h1, h2]⟩
  lastPreviousCounter := .inl ⟨0, 0, by
    by_cases h1 : pq = [] <;> by_cases h2 : addr = [] <;>
      simp [DY.Libsignal.Refinement.lastWithTag, honestVar_kg, honestExtras_kg,
        DY.TrWire.FieldItem.tag, h1, h2]⟩
  lastCiphertext := ⟨0, 0, by
    by_cases h1 : pq = [] <;> by_cases h2 : addr = [] <;>
      simp [DY.Libsignal.Refinement.lastWithTag, honestVar_kg, honestExtras_kg,
        DY.TrWire.FieldItem.tag, h1, h2]⟩

/-- General `sentBodyKg` extraction for an address-parametric pending `PreKeySignalMessage` wire. -/
theorem sentBodyKg_pending_wire_for (F : ShaCompress) (regId : BitVec 32)
    (preKeyId : Option (BitVec 32)) (spkId kpkId : BitVec 32) (ct addr : HwBytes)
    (baseKey : PublicKey) (localId remote : IdentityKey) (macKey : BitVec 256)
    (rk : PublicKey) (counter prevCounter : BitVec 32) (ctext pqMsgBytes : HwBytes)
    (haddr : addr.length = 36)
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
  have hcontent_eq : CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8 rk counter
      prevCounter ctext pqMsgBytes (some addr) =
      encodeWith (honestVar_kg addr pqMsgBytes)
        ⟨4, rk.bytes.toList, counter.toNat, prevCounter.toNat, ctext⟩ := by
    rw [serializeContent_pendingFor_eq_trWireBytes rk counter prevCounter ctext pqMsgBytes addr
        haddr hctext_lt hpq_lt, trWireBytes_honestVar_kg]
  let mac := computeMac F localId remote macKey
    (CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8 rk counter prevCounter
      ctext pqMsgBytes (some addr))
  have hser_eq : innerMsg.serialized =
      encodeWith (honestVar_kg addr pqMsgBytes)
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
  have hik_parses : DY.Libsignal.PQXDH.Refinement.ecKeyParses
      (ecKey localId.publicKey.bytes.toList) = true :=
    Symbolic.Swarm.CREF.TR.SrHonestVer.ecKeyParses_ecKey_of_32 localId.publicKey.bytes.toList_length
  have hik_len : (ecKey localId.publicKey.bytes.toList).length = 33 := by
    simp [ecKey, localId.publicKey.bytes.toList_length]
  have hbk_len : baseKey.bytes.toList.length = 32 := baseKey.bytes.toList_length
  have hct_len : ct.length + 1 < 2 ^ 64 := by
    simpa [kyberKey] using hct_lt
  have hsb := Symbolic.Swarm.CREF.TR.SrHonestVer.sentBody_preKeyWire (preKeyId := preKeyId)
    (spkId := spkId) (kpkId := kpkId) (regId := regId) (ik := ecKey localId.publicKey.bytes.toList)
    (ek := baseKey.bytes.toList) (ct := ct)
    (by omega) (by omega) hik_parses (by omega) hct_len hinner_lt htry
  rw [hwire_eq]
  exact hsb

theorem sentBodyKg_whisper_wire (body : HwBytes) :
    sentBodyKg (wireWhisperTag :: body) = some body := rfl

/-! ## 3. `Step.messageEncrypt` Trace, `stepView`, `ModelRunWFN`, Ghost Invariance, & `RunMatchesKeygen` -/

private theorem stepIn_preCond_of_ss (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) (h : c.PreCond x tr) :
    reachability.PreCond (DY.Libsignal.Composed.Refinement.stepIn c x) tr :=
  (inst.pf_pre x tr).mp h

private theorem stepIn_next_ss (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (DY.Libsignal.Composed.Refinement.stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_ss (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (DY.Libsignal.Composed.Refinement.stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem run_bind_pure_isSome_ss {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => pure ()).run tr).1.isSome = (x.run tr).1.isSome := by
  rw [DY.Traceful.run_bind]
  cases h : x.run tr with
  | mk o tr' =>
    cases o with
    | none => rfl
    | some _ => dsimp only; rw [DY.Traceful.run_pure]; rfl

private theorem stepIn_next_enc (me : Participant) (stateIdx coinsLen pqIdx : Nat)
    (tr : ExecTrace) :
    (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val := by
  have h := stepIn_next_ss DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    (me, stateIdx, coinsLen, pqIdx) tr
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make] at h
  exact h

private theorem stepIn_ok_enc (me : Participant) (stateIdx coinsLen pqIdx : Nat)
    (tr : ExecTrace) :
    (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr).1.isSome := by
  have h := stepIn_ok_ss DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    (me, stateIdx, coinsLen, pqIdx) tr
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make] at h
  exact h

theorem step_messageEncrypt_preCond (me : Participant) (stateIdx coinsLen pqIdx : Nat)
    (tr : ExecTrace) (hcur : DY.Libsignal.TripleRatchet.isCurrentSnapshot tr stateIdx = true) :
    (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr :=
  stepIn_preCond_of_ss DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    (me, stateIdx, coinsLen, pqIdx) tr hcur

theorem step_messageEncrypt_localOk (me : Participant) (stateIdx coinsLen : Nat) (tr : ExecTrace)
    (hc : coinsLen = 0 ∨ coinsLen = 32 ∨ coinsLen = 64) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).LocalOk tr :=
  ⟨hc, Or.inl rfl⟩

theorem step_messageEncrypt_next_eq_encTr {me : Participant} {stateIdx coinsLen : Nat}
    {tr : ExecTrace} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ u32Max) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).next tr =
      encTr tr me stateIdx coinsLen st := by
  rw [stepIn_next_enc, ← Symbolic.Swarm.CREF.SendWire.run_bind_pure_val]
  exact Symbolic.Swarm.CREF.SendWire.encrypt_next_of_some hst hns

private theorem runs_getLocalState_ss {me : Participant} {stH : Nat} {tr : ExecTrace} {st : TRState}
    (h : ((DY.PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 = some st) :
    Symbolic.Swarm.CREF.TR.Runs (DY.PersistentLocalState.getLocalState me stH : Traceful TRState) tr st tr :=
  ⟨h, Symbolic.Swarm.CREF.SendWire.getLocalState_run_eq_self me stH tr⟩

private theorem runs_receiveMessage_ss {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some ⟨b⟩) :
    Symbolic.Swarm.CREF.TR.Runs (DY.Network.receiveMessage i : Traceful DY.Bytes) tr b tr := by
  unfold Symbolic.Swarm.CREF.TR.Runs
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1]
  rw [DY.Traceful.run_bind, DY.Traceful.run_mk, h]; dsimp only
  rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩

private theorem runs_logEventTR_ss (tr : ExecTrace) (ev : DY.Libsignal.TripleRatchet.TREvent) :
    Symbolic.Swarm.CREF.TR.Runs (DY.ProtocolEvent.logEvent ev : Traceful Unit) tr ()
      (tr.append (⟨ev⟩ : Symbolic.Swarm.CREF.SendWire.TREntry)) := by
  unfold Symbolic.Swarm.CREF.TR.Runs
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk]
  dsimp only
  rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩

private theorem runs_storeLocalStateTR_ss (tr : ExecTrace) (me : Participant) (st : TRState) :
    Symbolic.Swarm.CREF.TR.Runs (DY.PersistentLocalState.storeLocalState me st : Traceful Nat) tr tr.length
      (tr.append (⟨⟨me, st⟩⟩ : Symbolic.Swarm.CREF.SendWire.StEntry)) := by
  unfold Symbolic.Swarm.CREF.TR.Runs
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact ⟨rfl, rfl⟩

theorem step_messageEncrypt_ok {me : Participant} {stateIdx coinsLen : Nat}
    {tr : ExecTrace} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ u32Max) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).ok tr = true := by
  rw [stepIn_ok_enc]
  have hkey : ((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
      (⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ : DY.Network.ExecEntryT)).at?
      (tr.length + 2) : Option DY.Network.ExecEntryT) =
      some ⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :=
    Symbolic.Swarm.CREF.SendWire.at?_append_eq_some _ _
      (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  have hlen1 : (tr.append (⟨32⟩ : DY.Random.ExecEntryT)).length = tr.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hruns : Symbolic.Swarm.CREF.TR.Runs
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr
      (tr.length + 6) (encTr tr me stateIdx coinsLen st) := by
    unfold DY.Libsignal.TripleRatchet.messageEncrypt encTr encSt encMsg encMac encWire; dsimp only
    refine Symbolic.Swarm.CREF.TR.Runs.bind (runs_getLocalState_ss hst) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (Symbolic.Swarm.CREF.TR.Runs.guard _ hns) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (Symbolic.Swarm.CREF.TR.Runs.genRand _ _) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind
      (by simpa only [hlen1, DY.Trace.append_eq_1] using
        Symbolic.Swarm.CREF.TR.Runs.genRand (tr.append (⟨32⟩ : DY.Random.ExecEntryT)) coinsLen) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (Symbolic.Swarm.CREF.TR.Runs.sendMessage _ _) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind
      (by simpa only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] using runs_receiveMessage_ss hkey) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind (runs_logEventTR_ss _ _) ?_
    refine Symbolic.Swarm.CREF.TR.Runs.bind
      (Symbolic.Swarm.CREF.TR.Runs.bind (runs_logEventTR_ss _ _)
        (runs_storeLocalStateTR_ss _ _ _)) ?_
    have hlast := Symbolic.Swarm.CREF.TR.Runs.sendMessage
      ((((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
        (⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ : DY.Network.ExecEntryT)).append
        (⟨DY.Libsignal.TripleRatchet.TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
          (randTerm tr.length 32)⟩ : Symbolic.Swarm.CREF.SendWire.TREntry)).append
        (⟨DY.Libsignal.TripleRatchet.TREvent.MessageKey (st.sessionInfo me) .sender
          (kdfCk st.cks).2 (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1
          st.ns st.rIdx stateIdx⟩ : Symbolic.Swarm.CREF.SendWire.TREntry)).append
        (⟨⟨me, encSt st coinsLen tr.length⟩⟩ : Symbolic.Swarm.CREF.SendWire.StEntry))
      (encMsg st coinsLen tr.length)
    unfold encSt encMsg encMac encWire at hlast
    simpa only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] using hlast
  rw [hruns.1]; rfl

theorem lastSent_encTr (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) :
    lastSent tr (encTr tr me stateIdx coinsLen st) = some (encMsg st coinsLen tr.length) := by
  have hlt : tr.length < (encTr tr me stateIdx coinsLen st).length := by
    rw [encTr_length]; omega
  have hsub : (encTr tr me stateIdx coinsLen st).length - 1 = tr.length + 6 := by
    rw [encTr_length]; omega
  have hm : ((encTr tr me stateIdx coinsLen st).at? (tr.length + 6) : Option DY.Network.ExecEntryT) =
      some ⟨encMsg st coinsLen tr.length⟩ := by
    unfold encTr
    exact Symbolic.Swarm.CREF.SendWire.at?_append_eq_some _ _
      (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  unfold lastSent
  simp only [hlt, ↓reduceIte, hsub, DY.Trace.getMessageSentAt_eq_1, hm]

theorem encDraws_newRandoms_encTr_zero (tr : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st : TRState) :
    encDraws (newRandoms tr (encTr tr me stateIdx 0 st)) =
      [⟨.pt, [randTerm tr.length 32], .single, none⟩] := by
  rw [newRandoms_encTr]; rfl

theorem encDraws_newRandoms_encTr_ne_zero (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) (hc : coinsLen ≠ 0) :
    encDraws (newRandoms tr (encTr tr me stateIdx coinsLen st)) =
      [⟨.pt, [randTerm tr.length 32], .single, none⟩,
       ⟨.rng, [randTerm (tr.length + 1) coinsLen], .single, none⟩] := by
  rw [newRandoms_encTr]
  simp [encDraws, hc, DY.Libsignal.Composed.Refinement.rngEntry]

theorem stepView_messageEncrypt_whisper {me : Participant} {stateIdx coinsLen : Nat}
    {tr : ExecTrace} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ u32Max)
    (hpend : pendingPreKey tr stateIdx = none) :
    stepView (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr false =
      ⟨.pt, [randTerm tr.length 32], .single, none⟩ ::
        ((if coinsLen = 0 then []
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
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ u32Max)
    (hpend : pendingPreKey tr stateIdx = some (ek, ct)) :
    stepView (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr true =
      ⟨.pt, [randTerm tr.length 32], .single, none⟩ ::
        ((if coinsLen = 0 then []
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

private def loadMoveKg : Step → DY.Libsignal.Composed.Refinement.Move
  | .messageEncrypt me si cl pq => .encrypt me si cl pq none
  | .messageDecrypt me si mi pq sp => .decrypt me si mi pq sp false
  | .messageDecryptSkipped me si mi sk pq sp => .decryptSkipped me si mi sk pq sp false
  | _ => .reject []

private theorem loadMoveKg_spec {s : Step} {p : Participant} {k : Nat}
    (h : s.stateLoad? = some (p, k, true)) (tr : ExecTrace) :
    (loadMoveKg s).stateLoad? = some (p, k, true) ∧
    (loadMoveKg s).next tr = s.next tr ∧
    ((loadMoveKg s).act.run tr).1.isSome = s.ok tr := by
  cases s with
  | messageEncrypt me si cl pq =>
    simp only [Step.stateLoad?, Option.some.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_, ?_⟩
    · rw [stepIn_next_enc]; exact Symbolic.Swarm.CREF.SendWire.run_bind_pure_val _ _
    · rw [stepIn_ok_enc]; exact run_bind_pure_isSome_ss _ _
  | messageDecrypt me si mi pq sp =>
    simp only [Step.stateLoad?, Option.some.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn := stepIn_next_ss DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, si, mi, pq, sp) tr
    have ho := stepIn_ok_ss DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, si, mi, pq, sp) tr
    dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, DY.ReachabilityConfig.make] at hn ho
    refine ⟨rfl, ?_, ?_⟩
    · change ((DY.Libsignal.TripleRatchet.messageDecrypt me si mi pq sp >>= fun _ => pure ()).run tr).2.val = _
      rw [Symbolic.Swarm.CREF.SendWire.run_bind_pure_val]; exact hn.symm
    · change ((DY.Libsignal.TripleRatchet.messageDecrypt me si mi pq sp >>= fun _ => pure ()).run tr).1.isSome = _
      rw [run_bind_pure_isSome_ss]; exact ho.symm
  | messageDecryptSkipped me si mi sk pq sp =>
    simp only [Step.stateLoad?, Option.some.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn := stepIn_next_ss DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, si, mi, sk, pq, sp) tr
    have ho := stepIn_ok_ss DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, si, mi, sk, pq, sp) tr
    dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, DY.ReachabilityConfig.make] at hn ho
    refine ⟨rfl, ?_, ?_⟩
    · change ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me si mi sk pq sp >>= fun _ => pure ()).run tr).2.val = _
      rw [Symbolic.Swarm.CREF.SendWire.run_bind_pure_val]; exact hn.symm
    · change ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me si mi sk pq sp >>= fun _ => pure ()).run tr).1.isSome = _
      rw [run_bind_pure_isSome_ss]; exact ho.symm
  | _ =>
    simp [Step.stateLoad?] at h

private theorem runSteps_append_ss : ∀ (a b : List Step) (tr : ExecTrace),
    runSteps (a ++ b) tr = runSteps b (runSteps a tr)
  | [], _, _ => rfl
  | s :: a, b, tr => runSteps_append_ss a b (s.next tr)

private theorem runSteps_le_ss : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => DY.Trace.le_refl tr
  | s :: ss, tr =>
    DY.Trace.le_trans tr (s.next tr) (runSteps ss (s.next tr))
      ((reachability.step s.toInput).2.run tr).2.property (runSteps_le_ss ss (s.next tr))

/-- Universal `StepsStateFaithfulN` snoc theorem: appending any step `s` whose loaded snapshot
(if any) is current on `runTraceN ks ss` preserves `StepsStateFaithfulN` (usable by `SlotSend`,
`SlotRecvW`, and `SlotRecvProm`). -/
theorem stepsStateFaithfulN_snoc_of_isCurrentSnapshot {ks : KeygenSetup} {ss : List Step} {s : Step}
    (hsf : StepsStateFaithfulN ks ss)
    (hcur : ∀ p k b, s.stateLoad? = some (p, k, b) →
      DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceN ks ss) k = true) :
    StepsStateFaithfulN ks (ss ++ [s]) := by
  intro i j si sj p k b hij hi hj hli hok hlj
  by_cases hjlt : j < ss.length
  · have hilt : i < ss.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi
    rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    exact hsf i j si sj p k b hij hi hj hli hok hlj
  · have hj' := hj
    have hjeq : j = ss.length := by
      have := (List.getElem?_eq_some_iff.mp hj').1
      simp only [List.length_append, List.length_singleton] at this
      omega
    subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hj
    injection hj with hsj
    subst hsj
    have hilt : i < ss.length := hij
    rw [List.getElem?_append_left hilt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    have hsplit : ss = ss.take i ++ si :: ss.drop (i + 1) := by
      have h1 := (List.take_append_drop i ss).symm
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hi
      have hdrop : ss.drop i = si :: ss.drop (i + 1) := by
        rw [← hget]
        exact List.drop_eq_getElem_cons hilt
      rw [hdrop] at h1
      exact h1
    obtain ⟨hml, hmn, hmo⟩ := loadMoveKg_spec hli (runTraceN ks (ss.take i))
    have hle : (loadMoveKg si).next (runTraceN ks (ss.take i)) ≤ runTraceN ks ss := by
      have htr : runTraceN ks ss =
          runSteps (ss.drop (i + 1)) (si.next (runTraceN ks (ss.take i))) := by
        conv_lhs => rw [hsplit]
        unfold runTraceN
        rw [runSteps_append_ss]
        rfl
      rw [hmn, htr]
      exact runSteps_le_ss _ _
    have hfalse := Symbolic.Swarm.CREF.not_isCurrentSnapshot_of_stateLoad_true_ok hml
      (by rw [hmo]; exact hok) hle
    rw [hcur p k b hlj] at hfalse
    cases hfalse

private theorem stepsWF_append_iff_ss : ∀ (xs ys : List Step) (tr : ExecTrace),
    DY.Libsignal.Composed.Refinement.StepsWF (xs ++ ys) tr ↔
      DY.Libsignal.Composed.Refinement.StepsWF xs tr ∧
      DY.Libsignal.Composed.Refinement.StepsWF ys (runSteps xs tr)
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | _ :: xs, ys, tr => by
    constructor
    · rintro ⟨hpre, hloc, hrest⟩
      obtain ⟨h1, h2⟩ := (stepsWF_append_iff_ss xs ys _).mp hrest
      exact ⟨⟨hpre, hloc, h1⟩, h2⟩
    · rintro ⟨⟨hpre, hloc, h1⟩, h2⟩
      exact ⟨hpre, hloc, (stepsWF_append_iff_ss xs ys _).mpr ⟨h1, h2⟩⟩

theorem modelRunWFN_snoc_messageEncrypt {ks : KeygenSetup} {ss : List Step}
    {me : Participant} {stateIdx coinsLen : Nat}
    (hm : ModelRunWFN ks ss)
    (hc : coinsLen = 0 ∨ coinsLen = 32 ∨ coinsLen = 64)
    (hcur : DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceN ks ss) stateIdx = true) :
    ModelRunWFN ks (ss ++ [.messageEncrypt me stateIdx coinsLen ((runTraceN ks ss).length + 2)]) :=
  ⟨hm.1, hm.2.1,
   (stepsWF_append_iff_ss ss [_] (setupTraceN ks)).mpr
     ⟨hm.2.2.1, step_messageEncrypt_preCond me stateIdx coinsLen _ _ hcur,
       step_messageEncrypt_localOk me stateIdx coinsLen _ hc, trivial⟩,
   stepsStateFaithfulN_snoc_of_isCurrentSnapshot hm.2.2.2 fun p k b hl => by
     simp only [Step.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hl
     rw [← hl.2.1]; exact hcur⟩

/-! ### `finalInitIdsKg` & `MatchesEventsAtKeygen` `snoc_run1` -/

@[expose] def nextBundleIdsOfEventKgSS
    (initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg) (ev : RunEvent) :
    Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg :=
  match ev.exit with
  | some (0, _) => DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg initIds ev
  | _ => initIds

/-- Final `BundlePreKeyIdsKg` threaded by `MatchesEventsAtKeygen` across an event list `evs`. -/
@[expose] def finalInitIdsKg (initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg) :
    List CliEventKg → Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg
  | [] => initIds
  | .run ev :: evs => finalInitIdsKg (nextBundleIdsOfEventKgSS initIds ev) evs
  | .env _ :: evs => finalInitIdsKg initIds evs
  | .clear _ :: evs => finalInitIdsKg initIds evs

theorem matchesEventsAtKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pre : List Step} {s : Step} {ev : RunEvent} {v : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible) :
    ∀ {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
      {bobBk : Option HwBytes}
      {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      RunMatchesKeygen interp kemKeyGen ks S g (runSteps pre (runSteps ss tr)) s ev v
        (finalInitIdsKg initIds evs) (evs.foldl (nextBobBaseKeyKg ks) bobBk) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ (pre ++ [s]))
        (evs ++ [.run ev]) (vis ++ v)
  | initIds, bobBk, tr, ss, _, _, .nil hinv, hrm => by
    have hpre' : ∀ x ∈ ss ++ pre, x.cls = .invisible := fun x hx =>
      (List.mem_append.mp hx).elim (hinv x) (hpre x)
    have h0 : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ((ss ++ pre) ++ s :: [])
        [.run ev] (v ++ []) :=
      .run1 hpre' (by simpa only [runSteps_append_ss, finalInitIdsKg, List.foldl_nil] using hrm)
        (.nil (fun _ hx => nomatch hx))
    simpa only [List.append_assoc, List.append_nil, List.nil_append] using h0
  | initIds, bobBk, _, _, _, _, @MatchesEventsAtKeygen.run1 _ _ _ _ _ _ _ _ _ _ _ ev₀ _ _ _ hp hrm₀ hrest, hrm => by
    obtain ⟨out₀, hex₀⟩ := hrm₀.2.2.2.2.2.1
    have hnext : nextBundleIdsOfEventKgSS initIds ev₀ =
        DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg initIds ev₀ := by
      simp [nextBundleIdsOfEventKgSS, hex₀]
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append_ss, runSteps, finalInitIdsKg, hnext, List.foldl_cons] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run1 hp hrm₀ ih
  | initIds, bobBk, _, _, _, _, @MatchesEventsAtKeygen.run0 _ _ _ _ _ _ _ _ _ _ ev₀ _ _ hp hrej₀ hrest, hrm => by
    have hnext : nextBundleIdsOfEventKgSS initIds ev₀ = initIds := by
      unfold nextBundleIdsOfEventKgSS
      cases hex : ev₀.exit with
      | none => rfl
      | some p =>
        rcases p with ⟨code, out⟩
        cases code with
        | zero => exact False.elim (hrej₀ out hex)
        | succ _ => rfl
    have hbob : nextBobBaseKeyKg ks bobBk (.run ev₀) = bobBk := by
      unfold nextBobBaseKeyKg
      cases hex : ev₀.exit with
      | none => simp [hex]
      | some p =>
        rcases p with ⟨code, out⟩
        cases code with
        | zero => exact False.elim (hrej₀ out hex)
        | succ _ => simp [hex]
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append_ss, finalInitIdsKg, hnext, List.foldl_cons, hbob] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run0 hp hrej₀ ih
  | initIds, bobBk, _, _, _, _, @MatchesEventsAtKeygen.env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hem₀ hrest, hrm => by
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append_ss, runSteps, finalInitIdsKg, List.foldl_cons, nextBobBaseKeyKg] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.env hp hem₀ ih
  | initIds, bobBk, _, _, _, _, @MatchesEventsAtKeygen.clear _ _ _ _ _ _ _ _ _ _ _ _ hrest, hrm => by
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [finalInitIdsKg, List.foldl_cons] using hrm)
    simpa only [List.cons_append] using MatchesEventsAtKeygen.clear ih

/-! ### `sendGhost` / `sendPendingGhostFor` Prefix Invariance & `GhostWFKeygen` -/

/-- Combined `gamma'` invariance under `sendGhost g ts pt coins` and
`sendPendingGhostFor g ts pt coins aA aB` on every term with `StampsLt interp S g ts t`. -/
theorem gamma'_sendGhost_of_stampsLt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (pt coins : HwBytes) (b : DY.Bytes) (h : StampsLt interp S g ts b) :
    gamma' interp S (sendGhost g ts pt coins) b = gamma' interp S g b := by
  let g₁ : Ghost := { g with σ := updateFreshAt g.σ ts 32 pt }
  let g₂ : Ghost := { g₁ with σ := updateFreshAt g₁.σ (ts + 1) coins.length coins }
  have h1 : gamma' interp S g₁ b = gamma' interp S g b :=
    gamma'_updateFreshAt_of_stampsLt interp S g ts 32 pt b h
  have hst1 : StampsLt interp S g₁ (ts + 1) b := by
    intro sub sh v r hm hv
    have hlt := h sub sh v r (h1 ▸ hm) hv
    omega
  have h2 : gamma' interp S g₂ b = gamma' interp S g₁ b :=
    gamma'_updateFreshAt_of_stampsLt interp S g₁ (ts + 1) coins.length coins b hst1
  have hst2 : StampsLt interp S g₂ ts b := by
    intro sub sh v r hm hv
    exact h sub sh v r (h1 ▸ h2 ▸ hm) hv
  have h3 : gamma' interp S (setSendAddr g₂ ts []) b = gamma' interp S g₂ b :=
    gamma'_setSendAddr_of_stampsLt interp S g₂ ts [] b hst2
  exact h3.trans (h2.trans h1)

theorem gamma_sendGhost_of_stampsLt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (pt coins : HwBytes) (b : DY.Bytes) (h : StampsLt interp S g ts b) :
    gamma interp S (sendGhost g ts pt coins) b = gamma interp S g b :=
  congrArg _ (gamma'_sendGhost_of_stampsLt interp S g ts pt coins b h)

theorem gamma'_sendPendingGhostFor_of_stampsLt (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins : HwBytes) (aA aB : Address)
    (b : DY.Bytes) (h : StampsLt interp S g ts b) :
    gamma' interp S (sendPendingGhostFor g ts pt coins aA aB) b = gamma' interp S g b := by
  let g₁ : Ghost := { g with σ := updateFreshAt g.σ ts 32 pt }
  let g₂ : Ghost := { g₁ with σ := updateFreshAt g₁.σ (ts + 1) coins.length coins }
  have h1 : gamma' interp S g₁ b = gamma' interp S g b :=
    gamma'_updateFreshAt_of_stampsLt interp S g ts 32 pt b h
  have hst1 : StampsLt interp S g₁ (ts + 1) b := by
    intro sub sh v r hm hv
    have hlt := h sub sh v r (h1 ▸ hm) hv
    omega
  have h2 : gamma' interp S g₂ b = gamma' interp S g₁ b :=
    gamma'_updateFreshAt_of_stampsLt interp S g₁ (ts + 1) coins.length coins b hst1
  have hst2 : StampsLt interp S g₂ ts b := by
    intro sub sh v r hm hv
    exact h sub sh v r (h1 ▸ h2 ▸ hm) hv
  have h3 : gamma' interp S (setSendAddr g₂ ts (serializeAddresses aA aB)) b = gamma' interp S g₂ b :=
    gamma'_setSendAddr_of_stampsLt interp S g₂ ts (serializeAddresses aA aB) b hst2
  exact h3.trans (h2.trans h1)

theorem gamma_sendPendingGhostFor_of_stampsLt (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins : HwBytes) (aA aB : Address)
    (b : DY.Bytes) (h : StampsLt interp S g ts b) :
    gamma interp S (sendPendingGhostFor g ts pt coins aA aB) b = gamma interp S g b :=
  congrArg _ (gamma'_sendPendingGhostFor_of_stampsLt interp S g ts pt coins aA aB b h)

/-- `GhostAndSemMatchKeygenSetup` is preserved by `sendGhost` whenever `ts` is past `setupRandomsAtN ks`. -/
theorem ghostAndSemMatchKeygenSetup_sendGhost {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {pt coins : HwBytes}
    (h : GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g)
    (hts : ∀ p ∈ setupRandomsAtN ks, p.1 < ts) :
    GhostAndSemMatchKeygenSetup interp kemKeyGen ks S (sendGhost g ts pt coins) := by
  refine ⟨fun p hp => ?_, h.2⟩
  have hlt := hts p hp
  have hne1 : p.1 ≠ ts := by omega
  have hne2 : p.1 ≠ ts + 1 := by omega
  simpa [sendGhost, clearSendAddr, updateFreshAt, hne1, hne2] using h.1 p hp

theorem ghostAndSemMatchKeygenSetup_sendPendingGhostFor {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {pt coins : HwBytes} {aA aB : Address}
    (h : GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g)
    (hts : ∀ p ∈ setupRandomsAtN ks, p.1 < ts) :
    GhostAndSemMatchKeygenSetup interp kemKeyGen ks S (sendPendingGhostFor g ts pt coins aA aB) := by
  refine ⟨fun p hp => ?_, h.2⟩
  have hlt := hts p hp
  have hne1 : p.1 ≠ ts := by omega
  have hne2 : p.1 ≠ ts + 1 := by omega
  simpa [sendPendingGhostFor, setSendAddr, updateFreshAt, hne1, hne2] using h.1 p hp

/-- `GhostWFKeygen` preservation across a whisper `send` step under `sendGhost`. -/
theorem ghostWFKeygen_sendGhost {ks : KeygenSetup} {g : Ghost} {vis : List VisEntry}
    {ts : Nat} {pt coins : HwBytes} {st : TRState}
    (hg : GhostWFKeygen ks g vis)
    (hvis_lt : ∀ v ∈ vis, ∀ i n, n ≠ 0 → randTerm i n ∈ v.terms → i < ts)
    (hvis_nf : ∀ v ∈ vis, v.kind = .send →
      (v.layout = .preKeySend → ∀ ek ct msg pm, v.terms = [ek, ct, msg] →
        parseTrSignalMsg msg = some pm → isFreshSendWire ts pm.wire = false) ∧
      (v.layout = .whisper → ∀ msg pm, v.terms = [msg] →
        parseTrSignalMsg msg = some pm → isFreshSendWire ts pm.wire = false))
    (hparse_enc : ∀ pm, parseTrSignalMsg (encMsg st coins.length ts) = some pm →
      pm.wire = encWire st coins.length ts) :
    let v_new : List VisEntry :=
      ⟨.pt, [randTerm ts 32], .single, none⟩ ::
        ((if coins.length = 0 then []
          else [⟨.rng, [randTerm (ts + 1) coins.length], .single, none⟩]) ++
         [⟨.send, [encMsg st coins.length ts], .whisper, none⟩])
    GhostWFKeygen ks (sendGhost g ts pt coins) (vis ++ v_new) := by
  intro v_new
  refine ⟨?_, ?_, ?_⟩
  · intro v hv hvk i n hn hmem
    rcases List.mem_append.mp hv with hv_old | hv_new
    · have hilt := hvis_lt v hv_old i n hn hmem
      have hne1 : i ≠ ts := by omega
      have hne2 : i ≠ ts + 1 := by omega
      simpa [sendGhost, clearSendAddr, updateFreshAt, hne1, hne2] using
        hg.1 v hv_old hvk i n hn hmem
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_rng | hv_snd
        · split_ifs at hv_rng with hc
          · cases hv_rng
          · rcases List.mem_singleton.mp hv_rng with rfl
            simp only [List.mem_singleton] at hmem
            have hpair : i = ts + 1 ∧ n = coins.length := by
              unfold randTerm at hmem
              have hv' := congrArg (fun b => b.view? DY.Random.Random) hmem
              rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv'
              injection hv' with hv''
              exact ⟨congrArg DY.Random.Random.timestamp hv'', congrArg DY.Random.Random.size hv''⟩
            rcases hpair with ⟨rfl, rfl⟩
            simp [sendGhost, clearSendAddr, updateFreshAt]
        · rcases List.mem_singleton.mp hv_snd with rfl; cases hvk
  · intro t
    dsimp only [sendGhost, clearSendAddr]
    split_ifs
    · exact Or.inl rfl
    · exact hg.2.1 t
  · intro v hv hvk
    rcases List.mem_append.mp hv with hv_old | hv_new
    · constructor
      · intro hlay ek ct msg pm hterms hpm
        have hnf := (hvis_nf v hv_old hvk).1 hlay ek ct msg pm hterms hpm
        dsimp only [sendGhost, clearSendAddr]
        rw [hnf]
        exact (hg.2.2 v hv_old hvk).1 hlay ek ct msg pm hterms hpm
      · intro hlay msg pm hterms hpm
        have hnf := (hvis_nf v hv_old hvk).2 hlay msg pm hterms hpm
        dsimp only [sendGhost, clearSendAddr]
        rw [hnf]
        exact (hg.2.2 v hv_old hvk).2 hlay msg pm hterms hpm
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_rng | hv_snd
        · split_ifs at hv_rng with hc
          · cases hv_rng
          · rcases List.mem_singleton.mp hv_rng with rfl; cases hvk
        · rcases List.mem_singleton.mp hv_snd with rfl
          refine ⟨(fun h => by cases h), (fun _ msg pm hterms hpm => ?_)⟩
          simp only [List.cons.injEq, and_true] at hterms
          subst hterms
          rw [hparse_enc pm hpm]
          exact sendGhost_addr_encWire g st coins.length ts pt coins

/-- `GhostWFKeygen` preservation across a pending-prekey `send` step under `sendPendingGhostFor`. -/
theorem ghostWFKeygen_sendPendingGhostFor {ks : KeygenSetup} {g : Ghost} {vis : List VisEntry}
    {ts : Nat} {pt coins : HwBytes} {st : TRState} {ek ct : DY.Bytes}
    (hg : GhostWFKeygen ks g vis)
    (hvis_lt : ∀ v ∈ vis, ∀ i n, n ≠ 0 → randTerm i n ∈ v.terms → i < ts)
    (hvis_nf : ∀ v ∈ vis, v.kind = .send →
      (v.layout = .preKeySend → ∀ ek' ct' msg pm, v.terms = [ek', ct', msg] →
        parseTrSignalMsg msg = some pm → isFreshSendWire ts pm.wire = false) ∧
      (v.layout = .whisper → ∀ msg pm, v.terms = [msg] →
        parseTrSignalMsg msg = some pm → isFreshSendWire ts pm.wire = false))
    (hparse_enc : ∀ pm, parseTrSignalMsg (encMsg st coins.length ts) = some pm →
      pm.wire = encWire st coins.length ts) :
    let v_new : List VisEntry :=
      ⟨.pt, [randTerm ts 32], .single, none⟩ ::
        ((if coins.length = 0 then []
          else [⟨.rng, [randTerm (ts + 1) coins.length], .single, none⟩]) ++
         [⟨.send, [ek, ct, encMsg st coins.length ts], .preKeySend, none⟩])
    GhostWFKeygen ks (sendPendingGhostFor g ts pt coins ks.aliceAddr ks.bobAddr) (vis ++ v_new) := by
  intro v_new
  refine ⟨?_, ?_, ?_⟩
  · intro v hv hvk i n hn hmem
    rcases List.mem_append.mp hv with hv_old | hv_new
    · have hilt := hvis_lt v hv_old i n hn hmem
      have hne1 : i ≠ ts := by omega
      have hne2 : i ≠ ts + 1 := by omega
      simpa [sendPendingGhostFor, setSendAddr, updateFreshAt, hne1, hne2] using
        hg.1 v hv_old hvk i n hn hmem
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_rng | hv_snd
        · split_ifs at hv_rng with hc
          · cases hv_rng
          · rcases List.mem_singleton.mp hv_rng with rfl
            simp only [List.mem_singleton] at hmem
            have hpair : i = ts + 1 ∧ n = coins.length := by
              unfold randTerm at hmem
              have hv' := congrArg (fun b => b.view? DY.Random.Random) hmem
              rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv'
              injection hv' with hv''
              exact ⟨congrArg DY.Random.Random.timestamp hv'', congrArg DY.Random.Random.size hv''⟩
            rcases hpair with ⟨rfl, rfl⟩
            simp [sendPendingGhostFor, setSendAddr, updateFreshAt]
        · rcases List.mem_singleton.mp hv_snd with rfl; cases hvk
  · intro t
    dsimp only [sendPendingGhostFor, setSendAddr]
    split_ifs
    · exact Or.inr (serializeAddresses_eq_cli ks.aliceAddr ks.bobAddr)
    · exact hg.2.1 t
  · intro v hv hvk
    rcases List.mem_append.mp hv with hv_old | hv_new
    · constructor
      · intro hlay ek' ct' msg pm hterms hpm
        have hnf := (hvis_nf v hv_old hvk).1 hlay ek' ct' msg pm hterms hpm
        dsimp only [sendPendingGhostFor, setSendAddr]
        rw [hnf]
        exact (hg.2.2 v hv_old hvk).1 hlay ek' ct' msg pm hterms hpm
      · intro hlay msg pm hterms hpm
        have hnf := (hvis_nf v hv_old hvk).2 hlay msg pm hterms hpm
        dsimp only [sendPendingGhostFor, setSendAddr]
        rw [hnf]
        exact (hg.2.2 v hv_old hvk).2 hlay msg pm hterms hpm
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_rng | hv_snd
        · split_ifs at hv_rng with hc
          · cases hv_rng
          · rcases List.mem_singleton.mp hv_rng with rfl; cases hvk
        · rcases List.mem_singleton.mp hv_snd with rfl
          refine ⟨(fun _ ek' ct' msg pm hterms hpm => ?_), (fun h => by cases h)⟩
          simp only [List.cons.injEq, and_true] at hterms
          rcases hterms with ⟨_, _, rfl⟩
          rw [hparse_enc pm hpm]
          exact (sendPendingGhostFor_addr_encWire g st coins.length ts pt coins ks.aliceAddr ks.bobAddr).trans
            (serializeAddresses_eq_cli ks.aliceAddr ks.bobAddr)

/-- `parseTrSignalMsg (encMsg st coinsLen ts) = some pm → pm.wire = encWire st coinsLen ts`. -/
theorem parseTrSignalMsg_encMsg_wire (st : TRState) (coinsLen ts : Nat)
    {pm : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (h : parseTrSignalMsg (encMsg st coinsLen ts) = some pm) :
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

/-- `¬ ReadCollisionKeygen` is preserved when appending a `.send` event and a `.messageEncrypt`
step (after proving `¬ ReadCollisionKeygen` on the prefix at the updated ghost `g'`). -/
theorem not_readCollisionKeygen_snoc_messageEncrypt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g' : Ghost} {ss : List Step} {evs : List CliEventKg}
    {me : Participant} {stateIdx coinsLen pqIdx : Nat} {ev : RunEvent} {peer : Address}
    (hcmd_send : ev.cmd = .send peer)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g'
      (ss ++ [.messageEncrypt me stateIdx coinsLen pqIdx]) (evs ++ [.run ev]) := by
  rintro ⟨evs₁, ev₀, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩
  have hne_ev : ev₀ ≠ ev := by
    intro h; subst h; rcases hcmd with ⟨p', hp'⟩; rw [hcmd_send] at hp'; cases hp'
  cases hrev : evs₂.reverse with
  | nil =>
    have hnil : evs₂ = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil
    have hlast := List.append_inj_right' hevs rfl
    injection hlast with hr; injection hr with he
    exact hne_ev he.symm
  | cons last init_rev =>
    have hevs2_eq : evs₂ = init_rev.reverse ++ [last] := by
      have := congrArg List.reverse hrev; simpa using this
    rw [hevs2_eq] at hevs
    have hevs' : evs ++ [.run ev] = (evs₁ ++ .run ev₀ :: init_rev.reverse) ++ [last] := by
      simpa [List.append_assoc] using hevs
    have hevs_pre := List.append_inj_left' hevs' rfl
    have hne_m : m ≠ .messageEncrypt me stateIdx coinsLen pqIdx := by
      intro hm; subst hm; exact hcol
    cases hsrev : ss₂.reverse with
    | nil =>
      have hnil : ss₂ = [] := List.reverse_eq_nil_iff.mp hsrev
      subst hnil
      have hlast := List.append_inj_right' hss rfl
      injection hlast with hm
      exact hne_m hm.symm
    | cons slast sinit_rev =>
      have hss2_eq : ss₂ = sinit_rev.reverse ++ [slast] := by
        have := congrArg List.reverse hsrev; simpa using this
      rw [hss2_eq] at hss
      have hss' : ss ++ [.messageEncrypt me stateIdx coinsLen pqIdx] =
          (ss₁ ++ m :: sinit_rev.reverse) ++ [slast] := by
        simpa [List.append_assoc] using hss
      have hss_pre := List.append_inj_left' hss' rfl
      exact hnrc ⟨evs₁, ev₀, init_rev.reverse, ss₁, sinit_rev.reverse, m, vis₁, out,
        hevs_pre, hss_pre, hcmd, hexit, hm₁, hcol⟩

/-- Direct `RunMatchesKeygen` witness for a whisper `send` step (`pendingPreKey tr stateIdx = none`). -/
theorem runMatchesKeygen_messageEncrypt_whisper
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g' : Ghost}
    {tr : ExecTrace} {me : Participant} {stateIdx : Nat} {st : TRState}
    {ev : RunEvent} {peer : Address} {coins out : HwBytes}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    (hparty : ev.party = me)
    (hcmd : ev.cmd = .send peer)
    (hexit : ev.exit = some (0, out))
    (hout_whisper : out = wireWhisperTag :: gamma interp S g' (encMsg st coins.length tr.length))
    (hpt : gamma interp S g' (randTerm tr.length 32) = ev.input)
    (hcoins_pref : coins <+: ev.coins)
    (hcoins_gam : coins.length ≠ 0 → gamma interp S g' (randTerm (tr.length + 1) coins.length) = coins)
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ u32Max)
    (hpend : pendingPreKey tr stateIdx = none) :
    RunMatchesKeygen interp kemKeyGen ks S g' tr
      (.messageEncrypt me stateIdx coins.length (tr.length + 2)) ev
      (⟨.pt, [randTerm tr.length 32], .single, none⟩ ::
        ((if coins.length = 0 then []
          else [⟨.rng, [randTerm (tr.length + 1) coins.length], .single, none⟩]) ++
         [⟨.send, [encMsg st coins.length tr.length], .whisper, none⟩]))
      initIds bobBk := by
  have hwrap : DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev = false := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg
    rw [hcmd, hexit, hout_whisper]
    rfl
  refine ⟨rfl, by simp [Step.party?, hparty], by simp [DY.Libsignal.Composed.Refinement.Keygen.FitsCmdKg, hcmd],
    trivial, step_messageEncrypt_ok hst hns, ⟨out, hexit⟩, ?_,
    ⟨.pt, [randTerm tr.length 32], .single, none⟩,
    (if coins.length = 0 then [] else [⟨.rng, [randTerm (tr.length + 1) coins.length], .single, none⟩]),
    [⟨.send, [encMsg st coins.length tr.length], .whisper, none⟩], rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwrap]
    exact (stepView_messageEncrypt_whisper hst hns hpend).symm
  · refine ⟨by simp [DY.Libsignal.Composed.Refinement.Keygen.inputKindKg, hcmd], ?_⟩
    simp [hpt]
  · by_cases hc : coins.length = 0
    · simp only [hc, ↓reduceIte]
      exact ⟨[], (fun _ hx => nomatch hx), List.nil_prefix, .nil⟩
    · simp only [hc, ↓reduceIte]
      have hne : coins ≠ [] := fun h => hc (by simp [h])
      refine ⟨[coins], (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hne),
        by simpa using hcoins_pref, .cons ⟨rfl, by simp [hcoins_gam hc]⟩ .nil⟩
  · unfold OutputsMatchKeygen
    rw [hexit, hcmd]
    exact ⟨_, rfl, rfl, _, rfl, hout_whisper⟩
  · trivial
  · intro _ _; trivial

/-- Direct `RunMatchesKeygen` witness for a pending-prekey `send` step
(`pendingPreKey tr stateIdx = some (ek, ct)`). -/
theorem runMatchesKeygen_messageEncrypt_pending
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g' : Ghost}
    {tr : ExecTrace} {me : Participant} {stateIdx : Nat} {st : TRState}
    {ek ct : DY.Bytes} {ev : RunEvent} {peer : Address} {coins out : HwBytes}
    {preKeyId : Option (BitVec 32)} {spkId kpkId : BitVec 32} {bobBk : Option HwBytes}
    (hparty : ev.party = me)
    (hcmd : ev.cmd = .send peer)
    (hexit : ev.exit = some (0, out))
    (hout_prekey : out = preKeyWire preKeyId spkId kpkId (keygenRegId ks.coinsA)
      (ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
      (gamma interp S g' ek) (gamma interp S g' ct)
      (gamma interp S g' (encMsg st coins.length tr.length)))
    (hpt : gamma interp S g' (randTerm tr.length 32) = ev.input)
    (hcoins_pref : coins <+: ev.coins)
    (hcoins_gam : coins.length ≠ 0 → gamma interp S g' (randTerm (tr.length + 1) coins.length) = coins)
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ u32Max)
    (hpend : pendingPreKey tr stateIdx = some (ek, ct)) :
    RunMatchesKeygen interp kemKeyGen ks S g' tr
      (.messageEncrypt me stateIdx coins.length (tr.length + 2)) ev
      (⟨.pt, [randTerm tr.length 32], .single, none⟩ ::
        ((if coins.length = 0 then []
          else [⟨.rng, [randTerm (tr.length + 1) coins.length], .single, none⟩]) ++
         [⟨.send, [ek, ct, encMsg st coins.length tr.length], .preKeySend, none⟩]))
      (some (preKeyId, spkId, kpkId)) bobBk := by
  have hwrap : DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev = true := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg
    rw [hcmd, hexit, hout_prekey]
    rfl
  refine ⟨rfl, by simp [Step.party?, hparty], by simp [DY.Libsignal.Composed.Refinement.Keygen.FitsCmdKg, hcmd],
    trivial, step_messageEncrypt_ok hst hns, ⟨out, hexit⟩, ?_,
    ⟨.pt, [randTerm tr.length 32], .single, none⟩,
    (if coins.length = 0 then [] else [⟨.rng, [randTerm (tr.length + 1) coins.length], .single, none⟩]),
    [⟨.send, [ek, ct, encMsg st coins.length tr.length], .preKeySend, none⟩], rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwrap]
    exact (stepView_messageEncrypt_pending hst hns hpend).symm
  · refine ⟨by simp [DY.Libsignal.Composed.Refinement.Keygen.inputKindKg, hcmd], ?_⟩
    simp [hpt]
  · by_cases hc : coins.length = 0
    · simp only [hc, ↓reduceIte]
      exact ⟨[], (fun _ hx => nomatch hx), List.nil_prefix, .nil⟩
    · simp only [hc, ↓reduceIte]
      have hne : coins ≠ [] := fun h => hc (by simp [h])
      refine ⟨[coins], (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hne),
        by simpa using hcoins_pref, .cons ⟨rfl, by simp [hcoins_gam hc]⟩ .nil⟩
  · unfold OutputsMatchKeygen
    rw [hexit, hcmd]
    exact ⟨_, rfl, rfl, preKeyId, spkId, kpkId, rfl, hout_prekey⟩
  · trivial
  · intro _ _; trivial

/-! ### Parametric Ghost-Update Prefix Invariance (`MatchesEventsAtKeygen`, `ReadCollisionKeygen`, `StateRel`) -/

/-- Ghosts `g` and `g'` agree on `gamma'` for every term stamped below `ts`. -/
@[expose] def GammaAgreeLt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g g' : Ghost) (ts : Nat) : Prop :=
  ∀ t : DY.Bytes, StampsLt interp S g ts t → gamma' interp S g' t = gamma' interp S g t

theorem gammaAgreeLt_gamma {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {t : DY.Bytes}
    (ht : StampsLt interp S g ts t) :
    gamma interp S g' t = gamma interp S g t :=
  congrArg _ (hga t ht)

theorem gammaAgreeLt_sendGhost (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (pt coins : HwBytes) :
    GammaAgreeLt interp S g (sendGhost g ts pt coins) ts :=
  fun t ht => gamma'_sendGhost_of_stampsLt interp S g ts pt coins t ht

theorem gammaAgreeLt_sendPendingGhostFor (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins : HwBytes) (aA aB : Address) :
    GammaAgreeLt interp S g (sendPendingGhostFor g ts pt coins aA aB) ts :=
  fun t ht => gamma'_sendPendingGhostFor_of_stampsLt interp S g ts pt coins aA aB t ht

private theorem preKeyBundleLayoutMatchesKg_congr {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes} (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    PreKeyBundleLayoutMatchesKg interp S g' b terms ↔
      PreKeyBundleLayoutMatchesKg interp S g b terms := by
  match terms with
  | [spk, spkSig, pqpk, pqpkSig] =>
    simp only [PreKeyBundleLayoutMatchesKg,
      DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg,
      gammaAgreeLt_gamma hga (hv spk (by simp)),
      gammaAgreeLt_gamma hga (hv spkSig (by simp)),
      gammaAgreeLt_gamma hga (hv pqpk (by simp)),
      gammaAgreeLt_gamma hga (hv pqpkSig (by simp))]
  | [spk, spkSig, pqpk, pqpkSig, opk] =>
    simp only [PreKeyBundleLayoutMatchesKg,
      DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg,
      gammaAgreeLt_gamma hga (hv spk (by simp)),
      gammaAgreeLt_gamma hga (hv spkSig (by simp)),
      gammaAgreeLt_gamma hga (hv pqpk (by simp)),
      gammaAgreeLt_gamma hga (hv pqpkSig (by simp)),
      gammaAgreeLt_gamma hga (hv opk (by simp))]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem sendMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {b : HwBytes} {terms : List DY.Bytes} (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    SendMatchesKeygen interp ks S g' initIds b terms ↔
      SendMatchesKeygen interp ks S g initIds b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [SendMatchesKeygen,
      gammaAgreeLt_gamma hga (hv ek (by simp)),
      gammaAgreeLt_gamma hga (hv ct (by simp)),
      gammaAgreeLt_gamma hga (hv msg (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private theorem preKeyRecvMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes} (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    PreKeyRecvMatchesKeygen interp ks S g' b terms ↔
      PreKeyRecvMatchesKeygen interp ks S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [PreKeyRecvMatchesKeygen,
      gammaAgreeLt_gamma hga (hv ek (by simp)),
      gammaAgreeLt_gamma hga (hv ct (by simp)),
      gammaAgreeLt_gamma hga (hv msg (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private theorem preKeyRecvOpkMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes} (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    PreKeyRecvOpkMatchesKeygen interp ks S g' b terms ↔
      PreKeyRecvOpkMatchesKeygen interp ks S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    exact and_congr_left fun _ => preKeyRecvMatchesKeygen_congr hga hv
  | [ek, ct, msg, opk] =>
    refine and_congr
      (preKeyRecvMatchesKeygen_congr hga fun t ht =>
        hv t (by simp at ht; rcases ht with rfl | rfl | rfl <;> simp)) ?_
    simp only [gammaAgreeLt_gamma hga (hv opk (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem bytesMatchEntryKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {k : VisEventKind} {b : HwBytes} {v : VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    (hv : VisStampsLt interp S g ts v) :
    BytesMatchEntryKeygen interp kemKeyGen ks S g' k b v initIds ↔
      BytesMatchEntryKeygen interp kemKeyGen ks S g k b v initIds := by
  have hmap : v.terms.map (gamma interp S g') = v.terms.map (gamma interp S g) :=
    List.map_congr_left fun t ht => gammaAgreeLt_gamma hga (hv.1 t ht)
  have hkeys := hv.2
  have hv1 := hv.1
  unfold BytesMatchEntryKeygen
  apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => rw [hmap]
  | whisper =>
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | bundle => exact preKeyBundleLayoutMatchesKg_congr hga hv1
  | preKeySend => exact sendMatchesKeygen_congr hga hv1
  | preKeyRecv => exact preKeyRecvOpkMatchesKeygen_congr hga hv1
  | preKeyInner eks =>
    rw [hl] at hkeys
    refine exists_congr fun t => exists_congr fun p => and_congr_right fun ht =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
    refine and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (hkeys ek hek)]
  | fresh _ => rfl
  | kyberCoin j =>
    apply and_congr_right; intro _
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | unconstrained => rfl
  | leakPq pq =>
    cases pq with
    | true =>
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
    | false =>
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | leakRecord =>
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]

theorem recvRepresentationsOnKg_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {b : HwBytes} {t : DY.Bytes} :
    t ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g' tr b ↔
      t ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr b := by
  constructor <;> intro ht
  · have ht_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr ht.1
    refine ⟨ht.1, by rw [← gammaAgreeLt_gamma hga ht_lt]; exact ht.2.1, ht.2.2.1, fun msg hparse => ?_⟩
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hparse
    have hmsg := ht.2.2.2 msg hparse
    refine ⟨by rw [← gammaAgreeLt_gamma hga hw_lt]; exact hmsg.1,
      by rw [← gammaAgreeLt_gamma hga hm_lt]; exact hmsg.2.1, hmsg.2.2.1, fun sm hsm => ?_⟩
    have hsm' := hmsg.2.2.2 sm hsm
    exact ⟨by rw [← gammaAgreeLt_gamma hga hct_lt]; exact hsm'.1,
      by rw [← gammaAgreeLt_gamma hga hrk_lt]; exact hsm'.2.1,
      by rw [← gammaAgreeLt_gamma hga hpq_lt]; exact hsm'.2.2.1, hsm'.2.2.2⟩
  · have ht_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr ht.1
    refine ⟨ht.1, by rw [gammaAgreeLt_gamma hga ht_lt]; exact ht.2.1, ht.2.2.1, fun msg hparse => ?_⟩
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hparse
    have hmsg := ht.2.2.2 msg hparse
    refine ⟨by rw [gammaAgreeLt_gamma hga hw_lt]; exact hmsg.1,
      by rw [gammaAgreeLt_gamma hga hm_lt]; exact hmsg.2.1, hmsg.2.2.1, fun sm hsm => ?_⟩
    have hsm' := hmsg.2.2.2 sm hsm
    exact ⟨by rw [gammaAgreeLt_gamma hga hct_lt]; exact hsm'.1,
      by rw [gammaAgreeLt_gamma hga hrk_lt]; exact hsm'.2.1,
      by rw [gammaAgreeLt_gamma hga hpq_lt]; exact hsm'.2.2.1, hsm'.2.2.2⟩

theorem preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {b : HwBytes} {x : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg} :
    x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g' tr b ↔
      x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g tr b := by
  constructor <;> intro hx
  · have hek_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.1
    have hct_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.1
    have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.2.1
    have hv_list : ∀ u ∈ [x.ek, x.ct, x.msg], StampsLt interp S g ts u := by
      intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    refine ⟨hx.1, hx.2.1, hx.2.2.1, (preKeyRecvMatchesKeygen_congr hga hv_list).mp hx.2.2.2.1, ?_⟩
    obtain ⟨p, hpw, msg, hparse, hw, hmac, hspqr, hct, hrk, hpq, hcnt, hver⟩ := hx.2.2.2.2
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt', hpq_lt⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hmsg_lt hparse
    exact ⟨p, hpw, msg, hparse,
      by rwa [← gammaAgreeLt_gamma hga hw_lt],
      by rwa [← gammaAgreeLt_gamma hga hm_lt], hspqr,
      by rwa [← gammaAgreeLt_gamma hga hct_lt'],
      by rwa [← gammaAgreeLt_gamma hga hrk_lt],
      by rwa [← gammaAgreeLt_gamma hga hpq_lt], hcnt, hver⟩
  · have hek_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.1
    have hct_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.1
    have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.2.1
    have hv_list : ∀ u ∈ [x.ek, x.ct, x.msg], StampsLt interp S g ts u := by
      intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    refine ⟨hx.1, hx.2.1, hx.2.2.1, (preKeyRecvMatchesKeygen_congr hga hv_list).mpr hx.2.2.2.1, ?_⟩
    obtain ⟨p, hpw, msg, hparse, hw, hmac, hspqr, hct, hrk, hpq, hcnt, hver⟩ := hx.2.2.2.2
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt', hpq_lt⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hmsg_lt hparse
    exact ⟨p, hpw, msg, hparse,
      by rwa [gammaAgreeLt_gamma hga hw_lt],
      by rwa [gammaAgreeLt_gamma hga hm_lt], hspqr,
      by rwa [gammaAgreeLt_gamma hga hct_lt'],
      by rwa [gammaAgreeLt_gamma hga hrk_lt],
      by rwa [gammaAgreeLt_gamma hga hpq_lt], hcnt, hver⟩

private theorem stampsLt_bobDoneBaseKeysKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {ek : DY.Bytes} (hek : ek ∈ DY.Libsignal.Composed.Refinement.Keygen.bobDoneBaseKeysKg tr) :
    StampsLt interp S g ts ek := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.bobDoneBaseKeysKg at hek
  obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hek
  simp only [DY.Trace.getEventAt_eq_1] at hfm
  rcases hat : (tr.at? j : Option Symbolic.Swarm.CREF.TR.FreshSigma.PQEvEntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat] at hfm; cases hfm
  · rw [hat] at hfm
    cases ev <;> simp at hfm
    subst hfm
    exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqev htr hat

private theorem stampsLt_bobDoneLrBaseKeysKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {ek : DY.Bytes} (hek : ek ∈ DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr) :
    StampsLt interp S g ts ek := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg at hek
  obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hek
  simp only [DY.Trace.getEventAt_eq_1] at hfm
  rcases hat : (tr.at? j : Option Symbolic.Swarm.CREF.TR.FreshSigma.PQEvEntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat] at hfm; cases hfm
  · rw [hat] at hfm
    cases ev <;> simp at hfm
    rcases hfm with ⟨_, rfl⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqev htr hat

theorem readsFaithfullyKeygen_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {v : VisEntry} {b : HwBytes} :
    ReadsFaithfullyKeygen interp ks S g' tr v b ↔ ReadsFaithfullyKeygen interp ks S g tr v b := by
  unfold ReadsFaithfullyKeygen
  cases v.layout with
  | whisper =>
    cases v.terms with
    | cons t ts' =>
      cases ts' with
      | nil =>
        cases b with
        | cons _ _ => exact recvRepresentationsOnKg_congr_of_traceEntriesLt hga htr
        | nil => exact Iff.rfl
      | cons _ _ => exact Iff.rfl
    | nil => exact Iff.rfl
  | preKeyInner eks =>
    cases v.terms with
    | cons t ts' =>
      cases ts' with
      | nil =>
        exact forall_congr' fun p => imp_congr_right fun _ =>
          recvRepresentationsOnKg_congr_of_traceEntriesLt hga htr
      | cons _ _ => exact Iff.rfl
    | nil => exact Iff.rfl
  | preKeyRecv =>
    cases v.terms with
    | cons ek ts1 =>
      cases ts1 with
      | cons ct ts2 =>
        cases ts2 with
        | cons msg _ => exact preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt hga htr
        | nil => exact Iff.rfl
      | nil => exact Iff.rfl
    | nil => exact Iff.rfl
  | _ => exact Iff.rfl

theorem pathFaithfulAtKg_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {bobBk : Option HwBytes} {s : Step} {b : HwBytes} :
    PathFaithfulAtKg interp ks S g' tr bobBk s b ↔ PathFaithfulAtKg interp ks S g tr bobBk s b := by
  unfold PathFaithfulAtKg
  refine forall_congr' fun p => imp_congr_right fun _ => ?_
  cases s <;> dsimp only <;> try exact Iff.rfl
  · refine and_congr_right fun _ => and_congr_left fun _ => ?_
    unfold DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg
    cases p.kyberPreKeyId with
    | none => exact Iff.rfl
    | some kid =>
      dsimp only
      split_ifs
      · refine forall_congr' fun ek => imp_congr_right fun hek => ?_
        rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneLrBaseKeysKg htr hek)]
      · exact Iff.rfl
  · refine and_congr_right fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneBaseKeysKg htr hek)]
  · refine and_congr_right fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneBaseKeysKg htr hek)]

theorem drawsMatchKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {drs : List VisEntry} {coins : HwBytes}
    (hv : ∀ v ∈ drs, VisStampsLt interp S g ts v) :
    DrawsMatchKeygen interp kemKeyGen ks S g' drs coins ↔
      DrawsMatchKeygen interp kemKeyGen ks S g drs coins := by
  have hfa : ∀ (ps : List HwBytes) (vs : List VisEntry),
      (∀ v ∈ vs, VisStampsLt interp S g ts v) →
      (List.Forall₂ (fun p v => BytesMatchEntryKeygen interp kemKeyGen ks S g' .rng p v) ps vs ↔
        List.Forall₂ (fun p v => BytesMatchEntryKeygen interp kemKeyGen ks S g .rng p v) ps vs) := by
    intro ps
    induction ps with
    | nil =>
      intro vs _; cases vs <;> simp
    | cons p ps ih =>
      intro vs hvs
      cases vs with
      | nil => simp
      | cons v vs =>
        simp only [List.forall₂_cons]
        exact and_congr
          (bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvs v List.mem_cons_self))
          (ih vs fun u hu => hvs u (List.mem_cons_of_mem _ hu))
  unfold DrawsMatchKeygen
  exact exists_congr fun pieces => and_congr_right fun _ => and_congr_right fun _ => hfa pieces drs hv

theorem outputsMatchKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {ev : RunEvent} {outs : List VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    (hv : ∀ v ∈ outs, VisStampsLt interp S g ts v) :
    OutputsMatchKeygen interp kemKeyGen ks S g' ev outs initIds ↔
      OutputsMatchKeygen interp kemKeyGen ks S g ev outs initIds := by
  unfold OutputsMatchKeygen
  cases ev.exit with
  | none => exact Iff.rfl
  | some p =>
    cases p with
    | mk code out =>
      cases code with
      | succ _ => exact Iff.rfl
      | zero =>
        cases ev.cmd <;> try exact Iff.rfl
        · refine exists_congr fun v => and_congr_right fun h => ?_
          exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hv v (by simp [h]))
        · refine exists_congr fun v => and_congr_right fun h => ?_
          exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hv v (by simp [h]))

theorem runMatchesKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {s : Step} {ev : RunEvent} {vis : List VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    RunMatchesKeygen interp kemKeyGen ks S g' tr s ev vis initIds bobBk ↔
      RunMatchesKeygen interp kemKeyGen ks S g tr s ev vis initIds bobBk := by
  unfold RunMatchesKeygen
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ =>
    exists_congr fun inp => exists_congr fun drs => exists_congr fun outs =>
    and_congr_right fun hveq => ?_
  have hinp : VisStampsLt interp S g ts inp := hvis inp (by simp [hveq])
  have hdrs : ∀ v ∈ drs, VisStampsLt interp S g ts v := fun v hv => hvis v (by simp [hveq, hv])
  have houts : ∀ v ∈ outs, VisStampsLt interp S g ts v := fun v hv => hvis v (by simp [hveq, hv])
  exact and_congr (bytesMatchEntryKeygen_congr_of_visStampsLt hga hinp)
    (and_congr (drawsMatchKeygen_congr_of_visStampsLt hga hdrs)
      (and_congr (outputsMatchKeygen_congr_of_visStampsLt hga houts)
        (and_congr (readsFaithfullyKeygen_congr_of_traceEntriesLt hga htr)
          (pathFaithfulAtKg_congr_of_traceEntriesLt hga htr))))

theorem envMatchesKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {s : Step} {ev : DY.Libsignal.HwEvents.EnvEvent} {vis : List VisEntry}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen interp kemKeyGen ks S g' tr s ev vis ↔
      DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen interp kemKeyGen ks S g tr s ev vis := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen
  cases ev with
  | leak p k =>
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun v => and_congr_right fun h => ?_
    exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [h]))
  | breakDH | breakKEM | registerCorrupt _ _ => exact Iff.rfl
  | invertDH pk sk =>
    refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hmap : (tr.getMessageSentAt h).map (gamma interp S g') =
        (tr.getMessageSentAt h).map (gamma interp S g) := by
      cases hg_at : tr.getMessageSentAt h with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.some.injEq]
        exact gammaAgreeLt_gamma hga
          (Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hg_at)
    rw [hmap]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun v =>
      and_congr_right fun hv => ?_
    exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [hv]))
  | invertKEM pk sk =>
    refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hmap : (tr.getMessageSentAt h).map (gamma interp S g') =
        (tr.getMessageSentAt h).map (gamma interp S g) := by
      cases hg_at : tr.getMessageSentAt h with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.some.injEq]
        exact gammaAgreeLt_gamma hga
          (Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hg_at)
    rw [hmap]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun v =>
      and_congr_right fun hv => ?_
    exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [hv]))

private theorem traceEntriesLt_of_le_ss {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr tr' : ExecTrace}
    (hle : tr ≤ tr') (htr' : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr') :
    Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr :=
  Symbolic.Swarm.CREF.g2s_tel_of_le hle htr'

theorem matchesEventsAtKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) :
    ∀ {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
      {bobBk : Option HwBytes}
      {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps ss tr) →
      (∀ v ∈ vis, VisStampsLt interp S g ts v) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g' initIds bobBk tr ss evs vis
  | _, _, _, _, _, _, _, _, .nil hinv => .nil hinv
  | _, _, tr, _, _, _, htr_end, hvis, .run1 hpre hrm hrest => by
    rename_i pre s ss' ev evs' v vs
    have htr_pre : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps pre tr) :=
      traceEntriesLt_of_le_ss (by
        rw [runSteps_append_ss]
        exact DY.Trace.le_trans _ _ _ ((reachability.step s.toInput).2.run _).2.property
          (runSteps_le_ss ss' _)) htr_end
    have htr_rest : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts
        (runSteps ss' (s.next (runSteps pre tr))) := by
      simpa only [runSteps_append_ss, runSteps] using htr_end
    refine .run1 hpre
      ((runMatchesKeygen_congr_of_stampsLt hga htr_pre fun x hx =>
        hvis x (List.mem_append_left _ hx)).mpr hrm)
      (matchesEventsAtKeygen_congr_of_stampsLt hga htr_rest
        (fun x hx => hvis x (List.mem_append_right _ hx)) hrest)
  | _, _, tr, _, _, _, htr_end, hvis, .run0 hpre hrej hrest => by
    rename_i pre ss' ev evs'
    have htr_rest : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts
        (runSteps ss' (runSteps pre tr)) := by
      simpa only [runSteps_append_ss] using htr_end
    exact .run0 hpre hrej (matchesEventsAtKeygen_congr_of_stampsLt hga htr_rest hvis hrest)
  | _, _, tr, _, _, _, htr_end, hvis, .env hpre hem hrest => by
    rename_i pre s ss' ev evs' v vs
    have htr_pre : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps pre tr) :=
      traceEntriesLt_of_le_ss (by
        rw [runSteps_append_ss]
        exact DY.Trace.le_trans _ _ _ ((reachability.step s.toInput).2.run _).2.property
          (runSteps_le_ss ss' _)) htr_end
    have htr_rest : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts
        (runSteps ss' (s.next (runSteps pre tr))) := by
      simpa only [runSteps_append_ss, runSteps] using htr_end
    refine .env hpre
      ((envMatchesKeygen_congr_of_stampsLt hga htr_pre fun x hx =>
        hvis x (List.mem_append_left _ hx)).mpr hem)
      (matchesEventsAtKeygen_congr_of_stampsLt hga htr_rest
        (fun x hx => hvis x (List.mem_append_right _ hx)) hrest)
  | _, _, _, _, _, _, htr_end, hvis, .clear hrest =>
    .clear (matchesEventsAtKeygen_congr_of_stampsLt hga htr_end hvis hrest)

/-- `StateRel` invariance under `GammaAgreeLt` whenever `st` is stamped below `ts`. -/
theorem stateRel_congr_of_gammaAgree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {st : TRState} {rec : DY.Libsignal.Rust.RecordRec}
    (hst : Symbolic.Swarm.CREF.TR.FreshSigma.StateStampsLt interp S g ts st)
    (hrel : StateRel interp S g st rec) :
    StateRel interp S g' st rec := by
  refine ⟨hrel.1, hrel.2.trans ?_⟩
  unfold Symbolic.Swarm.CREF.TR.sessionOf
  have h1 := gammaAgreeLt_gamma hga hst.1
  have h2 := gammaAgreeLt_gamma hga hst.2.1
  have h3 := gammaAgreeLt_gamma hga hst.2.2.1
  have h4 := gammaAgreeLt_gamma hga hst.2.2.2.1
  have h5 := gammaAgreeLt_gamma hga hst.2.2.2.2.1
  have h6 := gammaAgreeLt_gamma hga hst.2.2.2.2.2.1
  have hrc : st.recv.map (fun c =>
      ({ senderRatchetKey := Symbolic.Swarm.CREF.TR.serializedKey (gamma interp S g c.ratchetKey)
         senderRatchetKeyPrivate := []
         chainKey := some (c.index.toBitVec, gamma interp S g c.chainKey)
         messageKeys := [] } : DY.Libsignal.Rust.ChainRec)) =
      st.recv.map (fun c =>
      ({ senderRatchetKey := Symbolic.Swarm.CREF.TR.serializedKey (gamma interp S g' c.ratchetKey)
         senderRatchetKeyPrivate := []
         chainKey := some (c.index.toBitVec, gamma interp S g' c.chainKey)
         messageKeys := [] } : DY.Libsignal.Rust.ChainRec)) := by
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨hrk, hck⟩ := hst.2.2.2.2.2.2 c hc
    rw [gammaAgreeLt_gamma hga hrk, gammaAgreeLt_gamma hga hck]
  simp only [h1, h2, h3, h4, h5, h6, hrc]

theorem trKeyShape_congr_of_gammaAgree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {st : TRState}
    (hst : Symbolic.Swarm.CREF.TR.FreshSigma.StateStampsLt interp S g ts st)
    (hks : TRKeyShape interp S g st) :
    TRKeyShape interp S g' st where
  dhs_len := by rw [gammaAgreeLt_gamma hga hst.2.2.2.1]; exact hks.dhs_len
  cks_len := by rw [gammaAgreeLt_gamma hga hst.2.2.2.2.1]; exact hks.cks_len
  myIk_ser := by rw [gammaAgreeLt_gamma hga hst.1]; exact hks.myIk_ser
  peerIk_ser := by rw [gammaAgreeLt_gamma hga hst.2.1]; exact hks.peerIk_ser

/-! ### `ReadCollisionKeygen` Ghost Invariance under `GammaAgreeLt` -/

private theorem stampsLt_honestKeysOfKg : ∀ (ss : List Step) (tr : ExecTrace) (u : DY.Bytes),
    u ∈ DY.Libsignal.Composed.Refinement.Keygen.honestKeysOfKg tr ss →
      ∃ k, (runSteps ss tr).getMessageSentAt k = some u
  | [], _, _, hu => by simp [DY.Libsignal.Composed.Refinement.Keygen.honestKeysOfKg] at hu
  | s :: ss, tr, u, hu => by
    unfold DY.Libsignal.Composed.Refinement.Keygen.honestKeysOfKg at hu
    rcases List.mem_append.mp hu with hu | hu
    · cases s with
      | messageEncrypt me si cl pq =>
        unfold DY.Libsignal.Composed.Refinement.Step.publishedSpqrKey? at hu
        dsimp only at hu
        split_ifs at hu
        · cases hu
        · exact ⟨encryptOwnSpqrKeyIdx tr,
            Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le (runSteps_le_ss ss _)
              (Option.mem_toList.mp hu)⟩
      | _ => simp [DY.Libsignal.Composed.Refinement.Step.publishedSpqrKey?] at hu
    · exact stampsLt_honestKeysOfKg ss (s.next tr) u hu

private theorem stampsLt_honestSaltsOfKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {ss : List Step}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runTraceN ks ss)) :
    ∀ s ∈ DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss,
      StampsLt interp S g ts s := by
  intro s hs
  unfold DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_zeroKey interp S g ts
  · obtain ⟨k, hk⟩ := stampsLt_honestKeysOfKg ss (setupTraceN ks) s hs
    exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hk

private theorem stateStampsLt_availableStatesKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr) {st : TRState}
    (hst : st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks tr) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StateStampsLt interp S g ts st := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  unfold DY.Libsignal.Composed.Refinement.Keygen.storedStatesN DY.ExecTrace.getLocalStateAt at hls
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨e, hat, rfl⟩ := he
  exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr hat

private theorem stampsLt_ownKeysKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (st : TRState) {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    ∀ k ∈ DY.Libsignal.Composed.Refinement.Keygen.ownKeysKeygen ks tr st msg,
      StampsLt interp S g ts k := by
  intro k hk
  unfold DY.Libsignal.Composed.Refinement.Keygen.ownKeysKeygen at hk
  obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hk
  have hst'' := stateStampsLt_availableStatesKeygen htr (List.mem_filter.mp hst').1
  exact (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_spqrRecvKey_pack interp S g ts _).mpr
    ⟨hst''.2.2.2.2.2.1, hmsg.2.2.2.2⟩

private theorem stampsLt_whisperTrialsKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    ∀ ctx ∈ DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g tr msg,
      StampsLt interp S g ts ctx.peerIk ∧
      StampsLt interp S g ts ctx.myIk ∧
      (∀ u ∈ ctx.extra, StampsLt interp S g ts u) ∧
      (∀ k ∈ ctx.ownSalts, StampsLt interp S g ts k) ∧
      (∀ seed, ctx.seed? = some seed → StampsLt interp S g ts seed) := by
  intro ctx hctx
  unfold DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen at hctx
  split_ifs at hctx with hver
  · obtain ⟨st, hst_mem, hctx_st⟩ := List.mem_flatMap.mp hctx
    have hst := stateStampsLt_availableStatesKeygen htr hst_mem
    have hown := stampsLt_ownKeysKeygen (ks := ks) htr st hmsg
    rcases List.mem_append.mp hctx_st with hchain | hskip
    · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hchain
      have hc_lt : Symbolic.Swarm.CREF.TR.FreshSigma.ChainStampsLt interp S g ts c := by
        rcases List.mem_append.mp hc_mem with hc1 | hc2
        · exact hst.2.2.2.2.2.2 c (List.mem_filter.mp hc1).1
        · cases hfr : DY.Libsignal.TripleRatchet.findRecvChain st.recv msg.ratchetKey with
          | some _ => rw [hfr] at hc2; simp at hc2
          | none =>
            rw [hfr] at hc2
            cases hhs : DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState msg.ratchetKey with
            | none => rw [hhs] at hc2; simp at hc2
            | some p =>
              rw [hhs] at hc2
              have rfl_c : c = p.2 := List.mem_singleton.mp hc2
              subst rfl_c
              unfold DY.Libsignal.TripleRatchet.recvHalfStep at hhs
              split at hhs
              · cases hhs
              · injection hhs with hp; subst hp
                dsimp only
                exact ⟨hmsg.2.2.1,
                  (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_createChain hst.2.2.1 hmsg.2.2.1
                    hst.2.2.2.1).2⟩
      cases hcm : DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter with
      | none =>
        refine ⟨hst.2.1, hst.1, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        intro u hu; simp at hu; subst hu; exact hc_lt.2
      | some sc =>
        rcases sc with ⟨seed, c'⟩
        obtain ⟨hseed, hc'⟩ :=
          Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_consumeMessageKey hc_lt hcm
        refine ⟨hst.2.1, hst.1, ?_, hown, (fun s hs => by injection hs with hs'; exact hs' ▸ hseed)⟩
        intro u hu
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with (rfl | rfl) | hsk
        · exact hc_lt.2
        · exact hc'.2
        · exact Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedSeeds hc_lt u hsk
    · obtain ⟨i, hi_mem, hfm⟩ := List.mem_filterMap.mp hskip
      cases hge : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rw [hge] at hfm; cases hfm
      | some ev =>
        rw [hge] at hfm
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          dsimp only at hfm
          split_ifs at hfm with hcond hsi
          · injection hfm with hctx_eq; subst hctx_eq
            have hsk := Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n
              seed rIdx src (List.mem_range.mp hi_mem) hge
            exact ⟨hst.2.1, hst.1, (fun _ h => nomatch h), hown,
              (fun s' hs' => by injection hs' with hs''; exact hs'' ▸ hsk.1)⟩
          · injection hfm with hctx_eq; subst hctx_eq
            have hsk := Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n
              seed rIdx src (List.mem_range.mp hi_mem) hge
            exact ⟨hst.2.1, hst.1, (fun _ h => nomatch h), (fun _ h => nomatch h),
              (fun s' hs' => by injection hs' with hs''; exact hs'' ▸ hsk.1)⟩
        | _ => cases hfm
  · cases hctx

private theorem whisperTrialsKeygen_eq_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g' tr msg =
      DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g tr msg := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen
  split_ifs
  · refine List.flatMap_congr fun st hst_mem => ?_
    have hst := stateStampsLt_availableStatesKeygen htr hst_mem
    refine congrArg₂ (· ++ ·) (congrArg (List.map _) (congrArg (· ++ _) ?_)) ?_
    · refine List.filter_congr fun c hc => ?_
      have hcrk := (hst.2.2.2.2.2.2 c hc).1
      simp only [gammaAgreeLt_gamma hga hcrk, gammaAgreeLt_gamma hga hmsg.2.2.1]
    · refine List.filterMap_congr fun i hi => ?_
      cases hge : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rfl
      | some ev =>
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          have hpk := (Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n
            seed rIdx src (List.mem_range.mp hi) hge).2
          simp only [gammaAgreeLt_gamma hga hpk, gammaAgreeLt_gamma hga hmsg.2.2.1]
        | _ => rfl
  · rfl

private theorem stampsLt_prefixTermsKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    {vis : List VisEntry}
    (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    ∀ t ∈ DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen ks tr vis,
      StampsLt interp S g ts t := by
  have hhs := Symbolic.Swarm.CREF.g2s_inv_of_reachable interp S g hreach ts hlen htr
  have horig := Symbolic.Swarm.COMPOSED.CompRatchet.compSessionOriginInv_reachable hreach
  intro t ht
  unfold DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen
    DY.Libsignal.Composed.Refinement.Keygen.principalTermsKeygen
    DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg at ht
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map] at ht
  rcases ht with ((⟨v, ⟨hv, _⟩, ht⟩ | ⟨ls, hls, rfl⟩) | hsec) | ⟨v, ⟨hv, _⟩, ht⟩
  · exact (hvis v hv).1 t ht
  · unfold DY.Libsignal.Composed.Refinement.Keygen.storedStatesN DY.ExecTrace.getLocalStateAt at hls
    obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hls
    simp only [Option.map_eq_some_iff] at hfm
    obtain ⟨e, hat, rfl⟩ := hfm
    have hst := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr hat
    obtain ⟨_, _, ⟨doneIdx, _, hev, _⟩, _⟩ := horig.storedOK e.st.participant e.st.state j hat
    exact Symbolic.Swarm.CREF.g2s_stampsLt_serialize_tr interp S g e.st hst (hhs _ doneIdx hev)
  · unfold DY.Libsignal.Composed.Refinement.Keygen.storedSecretsKg DY.ExecTrace.getLocalStateAt at hsec
    obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hsec
    simp only [Option.map_eq_some_iff] at hfm
    obtain ⟨ls, ⟨e, hat, rfl⟩, rfl⟩ := hfm
    exact Symbolic.Swarm.CREF.g2s_stampsLt_serialize_pq interp S g e.st
      (Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqst htr hat)
  · exact (hvis v hv).1 t ht

theorem memoCollisionOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List DY.Bytes}
    (hpre : ∀ t ∈ DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen ks tr vis,
      StampsLt interp S g ts t)
    (hnew : ∀ t ∈ newTerms, StampsLt interp S g ts t) :
    DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g' known tr vis
        newTerms newPts ↔
      DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g known tr vis
        newTerms newPts := by
  have hm : ∀ L : List DY.Bytes, (∀ t ∈ L, StampsLt interp S g ts t) →
      L.flatMap (fun t => (gamma' interp S g' t).memo) =
        L.flatMap (fun t => (gamma' interp S g t).memo) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.flatMap_cons, hga a (hL a List.mem_cons_self),
        ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
  unfold DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen
  simp only [hm _ hnew, hm _ hpre]

private theorem stampsLt_trialTermsKg {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    {salts : List DY.Bytes} {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (hsalts : ∀ s ∈ salts, StampsLt interp S g ts s)
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg)
    {ctx : DY.Libsignal.Composed.Refinement.Keygen.TrialCtxKg}
    (hctx : ctx ∈ DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g tr msg) :
    ∀ u ∈ DY.Libsignal.Composed.Refinement.Keygen.trialTermsKg salts msg ctx,
      StampsLt interp S g ts u := by
  obtain ⟨hpeer, hmy, hextra, _, hseed⟩ := stampsLt_whisperTrialsKeygen htr hmsg ctx hctx
  intro u hu
  unfold DY.Libsignal.Composed.Refinement.Keygen.trialTermsKg at hu
  rcases List.mem_append.mp hu with he | hs
  · exact hextra u he
  · cases hsd : ctx.seed? with
    | none => rw [hsd] at hs; cases hs
    | some seed =>
      rw [hsd] at hs
      obtain ⟨salt, hsalt, hu_salt⟩ := List.mem_flatMap.mp hs
      exact Symbolic.Swarm.CREF.cbadG2_stampsLt_saltTerms hpeer hmy hmsg
        (hseed seed hsd) (hsalts salt hsalt) u hu_salt

private theorem macTagForgeryOrCollisionKg_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} {salts : List DY.Bytes}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (hsalts : ∀ s ∈ salts, StampsLt interp S g ts s)
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg interp S g'
        (fun u => u.AttackerKnows tr) salts msg
        (DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g' tr msg) ↔
      DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg interp S g
        (fun u => u.AttackerKnows tr) salts msg
        (DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g tr msg) := by
  rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr hmsg]
  have hwt := stampsLt_whisperTrialsKeygen (ks := ks) htr hmsg
  have hmac_eq := gammaAgreeLt_gamma hga hmsg.2.1
  have hwire_eq := gammaAgreeLt_gamma hga hmsg.1
  have hmk_eq : ∀ ctx ∈ DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g tr msg,
      ∀ seed, ctx.seed? = some seed → ∀ s ∈ ctx.ownSalts ++ salts,
        let mk := trMsgKeys s seed
        gamma interp S g' mk.cipherKey = gamma interp S g mk.cipherKey ∧
        gamma interp S g' mk.macKey = gamma interp S g mk.macKey ∧
        gamma interp S g' mk.iv = gamma interp S g mk.iv ∧
        gamma interp S g' (DY.Libsignal.TripleRatchet.computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) =
          gamma interp S g (DY.Libsignal.TripleRatchet.computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) := by
    intro ctx hctx seed hseed s hs
    have htr_c := hwt ctx hctx
    have hs_lt : StampsLt interp S g ts s :=
      (List.mem_append.mp hs).elim (htr_c.2.2.2.1 s) (hsalts s)
    obtain ⟨hc, hm, hi⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_trMsgKeys hs_lt
      (htr_c.2.2.2.2 seed hseed)
    exact ⟨gammaAgreeLt_gamma hga hc, gammaAgreeLt_gamma hga hm, gammaAgreeLt_gamma hga hi,
      gammaAgreeLt_gamma hga
        (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_computeMac hm htr_c.1 htr_c.2.1 hmsg.1)⟩
  unfold DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg
    DY.Libsignal.Composed.Refinement.Keygen.UnknownSeedMacGuessKg
    DY.Libsignal.Composed.Refinement.Keygen.TruncatedMacSeedCollisionKg
  apply or_congr
  · refine exists_congr fun ctx => and_congr_right fun hctx => exists_congr fun seed =>
      and_congr_right fun hseed => exists_congr fun k => and_congr_right fun hk => ?_
    have hk_eq := hmk_eq ctx hctx seed hseed k (List.mem_append_left _ hk)
    dsimp only
    rw [hk_eq.2.2.2, hmac_eq, hk_eq.1, hk_eq.2.1, hk_eq.2.2.1]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun salt =>
      imp_congr_right fun hsalt => ?_
    have hs_eq := hmk_eq ctx hctx seed hseed salt (List.mem_append_right _ hsalt)
    rw [hs_eq.1, hs_eq.2.1, hs_eq.2.2.1]
  · refine exists_congr fun ctx => and_congr_right fun hctx => exists_congr fun seed =>
      and_congr_right fun hseed => exists_congr fun k => and_congr_right fun hk => ?_
    have hk_eq := hmk_eq ctx hctx seed hseed k (List.mem_append_left _ hk)
    dsimp only
    rw [hk_eq.2.2.2, hmac_eq]
    refine and_congr_right fun _ => exists_congr fun ctx₀ => and_congr_right fun hctx₀ =>
      exists_congr fun seed₀ => and_congr_right fun hseed₀ => ?_
    rw [gammaAgreeLt_gamma hga ((hwt ctx hctx).2.2.2.2 seed hseed),
        gammaAgreeLt_gamma hga ((hwt ctx₀ hctx₀).2.2.2.2 seed₀ hseed₀)]
    refine and_congr_right fun _ => or_congr ?_ ?_
    · refine exists_congr fun salt₀ => and_congr_right fun hsalt₀ => ?_
      rw [(hmk_eq ctx₀ hctx₀ seed₀ hseed₀ salt₀ hsalt₀).2.2.2]
    · refine exists_congr fun peerIk₀ => exists_congr fun myIk₀ => exists_congr fun salt₀ =>
        exists_congr fun w => and_congr_right fun hterm => ?_
      have hw_lt : StampsLt interp S g ts w := by
        have hm_lt := hmsg.2.1
        rw [hterm] at hm_lt
        exact Symbolic.Swarm.CREF.stampsLt_wire_of_computeMac hm_lt
      rw [gammaAgreeLt_gamma hga hw_lt, hwire_eq]

private theorem stampsLt_eTerm_of_kemEncap {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {pk eTerm : DY.Bytes}
    (h : StampsLt interp S g ts (DY.PQKem.kemEncap pk eTerm).1) :
    StampsLt interp S g ts eTerm :=
  ((Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_kemEncap_pack interp S g ts ⟨pk, eTerm⟩).mp h).2

theorem kyberMismatchOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {p : DY.Libsignal.PQXDH.Refinement.PreKeyFields}
    {x : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg}
    (hct_lt : StampsLt interp S g ts x.ct) :
    DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp kemKeyGen ks S g' p x ↔
      DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp kemKeyGen ks S g p x := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen
  refine exists_congr fun kid => exists_congr fun pqskTerm => exists_congr fun seed =>
    exists_congr fun eTerm => exists_congr fun ct => exists_congr fun ss =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hct_eq => ?_
  have he_lt : StampsLt interp S g ts eTerm := stampsLt_eTerm_of_kemEncap (hct_eq ▸ hct_lt)
  rw [gammaAgreeLt_gamma hga he_lt]

theorem readCollisionKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {ss : List Step} {evs : List CliEventKg}
    (hreach_all : ∀ i ≤ ss.length, (runTraceN ks (ss.take i)).Reachable reachability)
    (hlen : (runTraceN ks ss).length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runTraceN ks ss))
    (hga_rev : GammaAgreeLt interp S g' g ts)
    (hvis_sub' : ∀ ss₁ evs₁ vis₁, ss₁ <+: ss →
      MatchesEventsKeygen interp kemKeyGen ks S g' (setupTraceN ks) ss₁ evs₁ vis₁ →
      ∀ v ∈ vis₁, VisStampsLt interp S g ts v)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss evs := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁', hcol'⟩
  have hpref : ss₁ <+: ss := ⟨m :: ss₂, hss.symm⟩
  have hle_tr1 : runTraceN ks ss₁ ≤ runTraceN ks ss := by
    rw [hss]; unfold runTraceN; rw [runSteps_append_ss]; exact runSteps_le_ss _ _
  have hlen1 : (runTraceN ks ss₁).length ≤ ts :=
    Nat.le_trans (DY.Trace.length_le _ _ hle_tr1) hlen
  have hreach1 : (runTraceN ks ss₁).Reachable reachability := by
    have htake : ss.take ss₁.length = ss₁ := by rw [hss]; simp
    have hlen_le : ss₁.length ≤ ss.length := by rw [hss]; simp
    simpa [htake] using hreach_all ss₁.length hlen_le
  have htr1 : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runTraceN ks ss₁) :=
    traceEntriesLt_of_le_ss hle_tr1 htr
  have hvis1 : ∀ v ∈ vis₁, VisStampsLt interp S g ts v := hvis_sub' ss₁ evs₁ vis₁ hpref hm₁'
  have htr1' : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g' ts (runTraceN ks ss₁) :=
    Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp S g' ts hreach1 hlen1
  have hvis1' : ∀ v ∈ vis₁, VisStampsLt interp S g' ts v := by
    intro v hv
    have hvg := hvis1 v hv
    refine ⟨fun t ht => ?_, fun ek hek => ?_⟩
    · intro sub sh val r hmem hview
      rw [hga t (hvg.1 t ht)] at hmem
      exact hvg.1 t ht sub sh val r hmem hview
    · intro sub sh val r hmem hview
      rw [hga ek (hvg.2 ek hek)] at hmem
      exact hvg.2 ek hek sub sh val r hmem hview
  have hm₁ : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss₁ evs₁ vis₁ :=
    matchesEventsAtKeygen_congr_of_stampsLt hga_rev htr1' hvis1' hm₁'
  have hcol : StepReadsCollisionOnKeygen interp kemKeyGen ks S g (runTraceN ks ss₁) vis₁
      (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss₁) ev.input m := by
    cases m with
    | bobStart _ _ _ _ mh _ _ =>
      obtain ⟨p, ek, ct, msg, hpw, hek, hct, hmsg, hkm⟩ := hcol'
      have hct_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hct
      exact ⟨p, ek, ct, msg, hpw, hek, hct, hmsg,
        (kyberMismatchOnKeygen_congr_of_gammaAgree hga hct_lt).mp hkm⟩
    | messageDecrypt _ _ msgIdx _ _ =>
      obtain ⟨b, t, hrb, hsent, hrc'⟩ := hcol'
      have ht_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hsent
      have hpre_lt := stampsLt_prefixTermsKeygen (ks := ks) hreach1 hlen1 htr1 hvis1
      have hsalts_lt := stampsLt_honestSaltsOfKeygen htr1
      refine ⟨b, t, hrb, hsent, ?_⟩
      unfold DY.Libsignal.Composed.Refinement.Keygen.RecvCollisionOnKeygen at hrc' ⊢
      cases hp : parseTrSignalMsg t with
      | none =>
        rw [hp] at hrc'
        exact (memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt
          (fun u hu => by simp at hu; subst hu; exact ht_lt)).mp hrc'
      | some msg =>
        rw [hp] at hrc'
        have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hp
        rcases hrc' with hmemo | hmac
        · rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr1 hmsg_lt] at hmemo
          refine Or.inl ((memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt fun u hu => ?_).mp hmemo)
          rcases List.mem_cons.mp hu with rfl | hu_flat
          · exact ht_lt
          · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu_flat
            exact stampsLt_trialTermsKg htr1 hsalts_lt hmsg_lt hctx u hu_ctx
        · exact Or.inr ((macTagForgeryOrCollisionKg_congr_of_gammaAgree hga htr1 hsalts_lt hmsg_lt).mp hmac)
    | messageDecryptSkipped _ _ msgIdx _ _ _ =>
      obtain ⟨b, t, hrb, hsent, hrc'⟩ := hcol'
      have ht_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hsent
      have hpre_lt := stampsLt_prefixTermsKeygen (ks := ks) hreach1 hlen1 htr1 hvis1
      have hsalts_lt := stampsLt_honestSaltsOfKeygen htr1
      refine ⟨b, t, hrb, hsent, ?_⟩
      unfold DY.Libsignal.Composed.Refinement.Keygen.RecvCollisionOnKeygen at hrc' ⊢
      cases hp : parseTrSignalMsg t with
      | none =>
        rw [hp] at hrc'
        exact (memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt
          (fun u hu => by simp at hu; subst hu; exact ht_lt)).mp hrc'
      | some msg =>
        rw [hp] at hrc'
        have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hp
        rcases hrc' with hmemo | hmac
        · rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr1 hmsg_lt] at hmemo
          refine Or.inl ((memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt fun u hu => ?_).mp hmemo)
          rcases List.mem_cons.mp hu with rfl | hu_flat
          · exact ht_lt
          · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu_flat
            exact stampsLt_trialTermsKg htr1 hsalts_lt hmsg_lt hctx u hu_ctx
        · exact Or.inr ((macTagForgeryOrCollisionKg_congr_of_gammaAgree hga htr1 hsalts_lt hmsg_lt).mp hmac)
    | _ => exact False.elim hcol'
  exact hnrc ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩

/-! ## 3e. SPQR Draw-Size Lower Bound, `pqSendModelFor` Extraction, `encTr` Coupling, and `VisStampsLt` -/

/-! ### 3e-i. `realSpqrModel` Draw-Size Lower Bound and Prefix Invariance -/

private theorem except_bind_eq_ok_kg {ε α β : Type} {u : Except ε α} {f : α → Except ε β} {b : β}
    (h : (u >>= f) = Except.ok b) : ∃ a, u = Except.ok a ∧ f a = Except.ok b := by
  cases u with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem realSpqrModel_send_eq_none_of_lt_drawSize (pq tape : HwBytes)
    (hlt : tape.length < realSendDrawSize pq) :
    realSpqrModel.send pq tape = none := by
  let F := realCrypto.F
  let K := realPqxdhPrims.K
  let mac := hmacFnOfSha F
  let D := spqrDepsWithMac F K mac
  have hdeps : D = spqrDeps F K := spqrDepsWithMac_hmacFnOfSha F K
  change tape.length < trSendDrawSize F K mac pq at hlt
  unfold trSendDrawSize at hlt
  have hgen (t : HwBytes) (hne : ¬ (t.take 64).length = 64) :
      generate K t = .error (.rngExhausted 64 t.length) := by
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
            simp [States.send,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header,
              hgen tape hne64]
            rfl
          | headerReceived s =>
            simp only [statesDrawSize] at hlt
            have hne32 : ¬ (tape.take 32).length = 32 := by rw [List.length_take]; omega
            simp [States.send,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1,
              henc s.uc.hdr tape hne32]
            rfl
          | _ => simp [statesDrawSize] at hlt
  rw [hdeps] at hnone
  exact hnone

theorem realSpqrSendMsgKg_eq_nil_of_lt_drawSize (pq tape : HwBytes)
    (hlt : tape.length < realSendDrawSize pq) :
    realSpqrSendMsgKg pq tape = [] := by
  unfold realSpqrSendMsgKg
  change (match realSpqrModel.send pq tape with | some (_, _, msg) => msg | none => []) = []
  rw [realSpqrModel_send_eq_none_of_lt_drawSize pq tape hlt]

theorem realSpqrModel_send_msg_ne_nil_of_draw_pos {pq r_coins pq' pm : HwBytes} {salt : Salt}
    (hpos : 0 < realSendDrawSize pq)
    (hsend : realSpqrModel.send pq r_coins = some (pq', salt, pm)) :
    pm ≠ [] := by
  let F := realCrypto.F
  let K := realPqxdhPrims.K
  let mac := hmacFnOfSha F
  let D := spqrDepsWithMac F K mac
  have hdeps : D = spqrDeps F K := spqrDepsWithMac_hmacFnOfSha F K
  change 0 < trSendDrawSize F K mac pq at hpos
  unfold trSendDrawSize at hpos
  have hsendD : (toSpqrModel D (spqrHkdfWith F)).send pq r_coins = some (pq', salt, pm) := by
    rw [hdeps]; exact hsend
  unfold toSpqrModel at hsendD; dsimp only at hsendD
  rcases htop : (CryptoVerification.LibsignalSpqrV1.send D (spqrHkdfWith F) pq r_coins).1 with _ | out
  · rw [htop] at hsendD; cases hsendD
  · rw [htop] at hsendD; dsimp only at hsendD
    rcases hsalt : CryptoVerification.LibsignalSpqrV1.messageKeyToSalt? out.key with _ | s
    · rw [hsalt] at hsendD; cases hsendD
    · rw [hsalt] at hsendD; injection hsendD with htuple
      rcases Prod.mk.inj htuple with ⟨_, hrest⟩; rcases Prod.mk.inj hrest with ⟨_, rfl⟩
      unfold CryptoVerification.LibsignalSpqrV1.send at htop
      rcases hdec : decodeState D pq with _ | pb
      · simp [D, hdec] at hpos
      · rcases hin : pb.inner with _ | v1
        · simp [D, hdec, hin] at hpos
        · rcases hfr : D.statesFromPb v1 with _ | st0
          · simp [D, hdec, hin, hfr] at hpos
          · simp only [hdec, hin, hfr] at htop
            rcases hst : (D.8 st0 r_coins).1 with _ | ⟨msg, key, st1⟩
            · rw [hst] at htop; cases htop
            · rw [hst] at htop; dsimp only at htop
              let hkdf := spqrHkdfWith F
              have finish (vnOpt : Option CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB)
                  (index : BitVec 32) (msgKey : HwBytes)
                  (chainPb : Option CryptoVerification.LibsignalSpqrV1.ChainPB)
                  (htail : (match D.msgSerialize msg index with
                    | [] => Except.error (CryptoVerification.LibsignalSpqrV1.SpqrApiError.panic .sendMsgEmpty)
                    | b0 :: _ =>
                      if b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8 then
                        Except.error (CryptoVerification.LibsignalSpqrV1.SpqrApiError.panic .sendMsgBadVersion)
                      else Except.ok {
                        state := D.encodeState { inner := some (D.statesIntoPb st1), versionNegotiation := vnOpt, chain := chainPb }
                        msg := D.msgSerialize msg index, key := if msgKey.isEmpty then none else some msgKey
                      }) = Except.ok out) : out.msg ≠ [] := by
                cases hser : D.msgSerialize msg index <;> rw [hser] at htail <;> dsimp only at htail
                · nomatch htail
                · rename_i b0 rest
                  by_cases hb0 : (b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = true
                  · rw [ite_eq_left hb0] at htail; nomatch htail
                  · rw [ite_eq_right hb0] at htail; injection htail with htail; subst htail
                    exact List.cons_ne_nil _ _
              have someChain (vnOpt : Option CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB)
                  (chain0 : CryptoVerification.LibsignalSpqrV1.Chain)
                  (hchain : (do
                    let chain1 ← match key with
                      | some es => CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic (chain0.addEpoch hkdf es)
                      | none => pure chain0
                    let epoch := D.msgEpoch msg
                    if epoch == 0#64 then Except.error (.panic .sendEpochUnderflow)
                    else do
                      let (chain2, (idx, mk)) ← CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult (chain1.sendKey hkdf (epoch - 1#64))
                      let (index, msgKey, chainPb) ← pure (idx, mk, some chain2.intoPb)
                      let msgBytes := D.msgSerialize msg index
                      match msgBytes with
                      | [] => Except.error (.panic .sendMsgEmpty)
                      | b0 :: _ =>
                        if b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8 then
                          Except.error (.panic .sendMsgBadVersion)
                        else Except.ok {
                          state := D.encodeState { inner := some (D.statesIntoPb st1), versionNegotiation := vnOpt, chain := chainPb }
                          msg := msgBytes, key := if msgKey.isEmpty then none else some msgKey
                        }) = Except.ok out) : out.msg ≠ [] := by
                cases key <;> (
                  dsimp only at hchain; obtain ⟨chain1, _, hchain⟩ := except_bind_eq_ok_kg hchain
                  by_cases hep : (D.msgEpoch msg == 0#64) = true
                  · rw [ite_eq_left hep] at hchain; nomatch hchain
                  · rw [ite_eq_right hep] at hchain
                    obtain ⟨⟨chain2, idx, mk⟩, _, hchain⟩ := except_bind_eq_ok_kg hchain
                    obtain ⟨⟨idx', mk', cpb⟩, hp2, hchain⟩ := except_bind_eq_ok_kg hchain
                    injection hp2 with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
                    rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
                    exact finish vnOpt idx mk (some chain2.intoPb) hchain)
              unfold sendAfterStates at htop
              cases hc : pb.chain <;> rw [hc] at htop <;> dsimp only at htop
              · cases hvn : pb.versionNegotiation <;> rw [hvn] at htop <;> dsimp only at htop
                · nomatch htop
                · rename_i vn
                  by_cases hslt : BitVec.slt CryptoVerification.LibsignalSpqrV1.Version.v0.toI32 vn.minVersion = true
                  · rw [ite_eq_left hslt] at htop; obtain ⟨c, _, htop⟩ := except_bind_eq_ok_kg htop
                    obtain ⟨_, hp, htop⟩ := except_bind_eq_ok_kg htop; injection hp with hp; subst hp
                    exact someChain (some vn) c htop
                  · rw [ite_eq_right hslt] at htop; obtain ⟨_, hp, htop⟩ := except_bind_eq_ok_kg htop
                    injection hp with hp; subst hp; dsimp only at htop
                    by_cases hk : key.isNone = true
                    · rw [ite_eq_left hk] at htop
                      obtain ⟨⟨idx, mk, cpb⟩, hp2, htop⟩ := except_bind_eq_ok_kg htop
                      injection hp2 with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
                      rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
                      exact finish (some vn) 0#32 [] none htop
                    · rw [ite_eq_right hk] at htop; nomatch htop
              · obtain ⟨c, _, htop⟩ := except_bind_eq_ok_kg htop
                obtain ⟨_, hp, htop⟩ := except_bind_eq_ok_kg htop
                injection hp with hp; subst hp; exact someChain pb.versionNegotiation c htop

theorem realSpqr_send_take_of_ge_drawSize (pq tape : HwBytes) {n : Nat}
    (hd : realSendDrawSize pq ≤ n) (hn : n ≤ tape.length) :
    realSpqrModel.send pq (tape.take n) = realSpqrModel.send pq tape := by
  have h1 := (realSpqr_send_take_drawSize pq (tape.take n)
    (by rw [List.length_take]; omega)).1
  have h2 := (realSpqr_send_take_drawSize pq tape (Nat.le_trans hd hn)).1
  rw [List.take_take, Nat.min_eq_left hd] at h1
  exact h1.symm.trans h2

private theorem aesCbcEncrypt_length_eq_kg
    (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k₁ k₂ : CryptoGames.CBC.AesKey) (iv₁ iv₂ : CryptoGames.CBC.Block) (pt : HwBytes) :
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
    (localId remote : IdentityKey) (macKey : CryptoGames.CBC.AesKey) (content : HwBytes) :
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
    (hlen_p : p₁.length = p₂.length) (hmac₁ : mac₁.length = 8) (hmac₂ : mac₂.length = 8)
    (hpq₁ : pq₁ ≠ [])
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
    {st : TRState} {cLen ts : Nat} {pt coins : HwBytes}
    (hmatch : RealPrimsMatchKg interp)
    (hpt_gam : gamma interp (realOpaqueSem interp) g (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (realOpaqueSem interp) g (randTerm (ts + 1) cLen) = coins)
    (hlt : coins.length < realSendDrawSize (gamma interp (realOpaqueSem interp) g st.spqr)) :
    ∃ (ct_mod a_mod mac_mod : HwBytes) (k_mod : CryptoGames.CBC.AesKey) (iv_mod : CryptoGames.CBC.Block),
      gamma interp (realOpaqueSem interp) g (encMsg st cLen ts) =
        encodeWith canonicalVariation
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
    exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  have hlen_iv : ((gamma interp S g keys.iv).take 16).length = 16 := by
    have hiv32 : (gamma interp S g keys.iv).length = 32 := by
      dsimp only [keys, trMsgKeys]
      rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hkdfBlock3_tr]
      exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
    rw [List.length_take]; omega
  have hct_eq : gamma interp S g ctTerm =
      aesCbcEncrypt realCrypto.E
        (CryptoGames.HKDF.bytesToKey32 (gamma interp S g keys.cipherKey))
        (CryptoGames.CBC.bytesToBlock ((gamma interp S g keys.iv).take 16)) pt := by
    dsimp only [ctTerm]
    rw [gamma_symEnc_tr, hpt_gam,
      realCrypto_aesCbcEncrypt_eq interp hmatch,
      LibsignalBinary.Proofs.Protocol.TripleRatchet4.keyToBytes32_bytesToKey32 hlen_ck]
    have hiv_eq : blockToBytesLE (CryptoGames.CBC.bytesToBlock ((gamma interp S g keys.iv).take 16)) =
        (gamma interp S g keys.iv).take 16 :=
      ByteSpecs.blockToBytesLE_bytesToBlock _ hlen_iv
    rw [hiv_eq]
  have hwire_def : wireTerm =
      trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ctTerm pqTerm := rfl
  let a_mod : HwBytes :=
    if g.addr wireTerm = [] then [] else encodeField 6 0 0 (.bytes (g.addr wireTerm))
  have hwire_eq : gamma interp S g wireTerm =
      encodeWith canonicalVariation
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
      List.length_take, Symbolic.Swarm.CREF.TR.length_hmacWith]
    decide
  refine ⟨gamma interp S g ctTerm, a_mod, gamma interp S g macTerm, _, _, ?_, hct_eq, ha_mod, hmac_len⟩
  change gamma interp S g (DY.Concat.concat wireTerm macTerm) = _
  rw [gamma_concat_ss, hwire_eq, List.append_assoc]

/-- Any symbolic `Step.messageEncrypt` draw length `cLen` whose concretized `encMsg` equals the
real `SignalMessage.serialized` from a successful `realSpqrModel.send` must satisfy
`realSendDrawSize (gamma ... st.spqr) ≤ cLen`. -/
theorem realSendDrawSize_le_of_encMsg_eq {interp : ExternInterpretation} {g : Ghost}
    {st : TRState} {cLen ts : Nat} {pt coins fullCoins newPq pqMsg : HwBytes} {salt? : Salt}
    {sc : SenderChain} {localId remote : IdentityKey} {previousCounter : BitVec 32}
    {addrs : Option HwBytes}
    (hmatch : RealPrimsMatchKg interp)
    (hrk : sc.ratchetKey.publicKey.bytes.toList =
      gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st.dhs))
    (hidx : sc.chainKey.index = st.ns.toBitVec)
    (hpctr : previousCounter = st.pn.toBitVec)
    (hpt_gam : gamma interp (realOpaqueSem interp) g (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (realOpaqueSem interp) g (randTerm (ts + 1) cLen) = coins)
    (hcoins_len : coins.length = cLen)
    (hsend : realSpqrModel.send (gamma interp (realOpaqueSem interp) g st.spqr) fullCoins =
      some (newPq, salt?, pqMsg))
    (haddr_len : ∀ a, addrs = some a → a.length = 36)
    (hinner_eq :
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
    ⟨4, gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st.dhs),
      st.ns.toNat, st.pn.toNat, ct_mod⟩
  have hlen_p : (encodeWith canonicalVariation fReal).length = (encodeWith canonicalVariation fMod).length := by
    refine encodeWith_canonical_length_eq_kg rfl hrk ?_ ?_ ?_
    · dsimp only [fReal, fMod]; rw [hidx]; rfl
    · dsimp only [fReal, fMod]; rw [hpctr]; rfl
    · dsimp only [fReal, fMod]; rw [hct_mod]; exact aesCbcEncrypt_length_eq_kg realCrypto.E _ _ _ _ pt
  have hreal_form :
      ∃ a₁ : HwBytes,
        (SignalMessage.new realCrypto.F protoSignalCodec 4#8 mk.macKey addrs
          sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId remote pqMsg).serialized =
        encodeWith canonicalVariation fReal ++
          (encodeField 5 0 0 (.bytes pqMsg) ++ a₁ ++
            computeMac realCrypto.F localId remote mk.macKey
              (CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8
                sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg addrs)) := by
    cases addrs with
    | none =>
      refine ⟨[], ?_⟩
      change CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8
          sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg none ++ _ = _
      rw [serializeContent_tr_eq_encodeWith _ _ _ _ _ hct_lt hpq_lt]
      simp [fReal, hpq_ne, List.append_assoc]
    | some a =>
      have ha36 := haddr_len a rfl
      have hane : a ≠ [] := by intro h; rw [h] at ha36; cases ha36
      refine ⟨encodeField 6 0 0 (.bytes a), ?_⟩
      change CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8
          sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg (some a) ++ _ = _
      rw [serializeContent_pendingFor_eq_trWireBytes _ _ _ _ _ a ha36 hct_lt hpq_lt]
      simp [fReal, trWireBytes_canonical, hpq_ne, hane, List.append_assoc]
  obtain ⟨a₁, hreal_eq⟩ := hreal_form
  have heq :
      encodeWith canonicalVariation fReal ++
        (encodeField 5 0 0 (.bytes pqMsg) ++ a₁ ++
          computeMac realCrypto.F localId remote mk.macKey
            (CryptoGames.LibsignalSession.serializeContent protoSignalCodec 4#8
              sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg addrs)) =
      encodeWith canonicalVariation fMod ++ (a_mod ++ mac_mod) := by
    rw [← hreal_eq, ← hser_eq, hmod_eq]
  exact pq_not_nil_vs_nil_absurd_kg heq hlen_p
    (computeMac_length_eq_8_kg realCrypto.F _ _ _ _) hmac_mod hpq_ne ha_mod

/-! ### 3e-ii. `pqSendModelFor` Extraction and Address-Parametric Canonical Records -/

private theorem mut_exec_encrypt_ok_inv_kg {C : Crypto}
    {spqr : CryptoGames.LibsignalSession.Spqr HwBytes HwBytes}
    {ptext : HwBytes} {ad : Option HwBytes} {coins : HwBytes}
    {o o' : OutgoingTripleRatchet HwBytes} {sm : SignalMessage}
    (h : CryptoGames.LibsignalSession.Mut.exec
      (OutgoingTripleRatchet.encrypt C protoSignalCodec spqr ptext ad coins) o = (.ok sm, o')) :
    ¬ spqr.sendPanics o.pqrState coins ∧
    ∃ (newPq : HwBytes) (salt? : Salt) (pqMsg : HwBytes) (nextCk : ChainKey),
      spqr.send o.pqrState coins = some (newPq, salt?, pqMsg) ∧
      o.senderChainKey.nextChainKey C.F = .ok nextCk ∧
      sm = SignalMessage.new C.F protoSignalCodec o.sessionVersion
        ((o.senderChainKey.messageKeys C.F).generateKeys C.F salt?).macKey ad
        o.senderRatchetKey.publicKey o.senderChainKey.index o.previousCounter
        (aesCbcEncrypt C.E
          ((o.senderChainKey.messageKeys C.F).generateKeys C.F salt?).cipherKey
          ((o.senderChainKey.messageKeys C.F).generateKeys C.F salt?).iv ptext)
        o.localIdentityKey o.remoteIdentityKey pqMsg ∧
      o' = { o with senderChainKey := nextCk, pqrState := newPq } := by
  unfold OutgoingTripleRatchet.encrypt at h
  by_cases hpan : spqr.sendPanics o.pqrState coins = true
  · simp [hpan] at h
  · simp only [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_bind,
      Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_get,
      hpan, Bool.false_eq_true, ↓reduceIte] at h
    rcases hsend : spqr.send o.pqrState coins with _ | ⟨newPq, salt?, pqMsg⟩
    · simp [hsend] at h
    · simp only [hsend] at h
      rcases hnck : o.senderChainKey.nextChainKey C.F with e | nextCk
      · simp [hnck] at h
      · simp only [hnck, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_bind,
          Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_liftE,
          Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_set,
          Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_pure,
          Prod.mk.injEq, Except.ok.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hpan, newPq, salt?, pqMsg, nextCk, rfl, rfl, rfl, rfl⟩

/-- Unpacks a successful `pqSendModelFor realPEParams aA aB st pt coins = some (some (st', out))`
into the exact sender chain, SPQR transition, `SignalMessage`, updated session state, and wire. -/
theorem pqSendModelFor_some_some_inv {aA aB : Address} {st st' : PqParty}
    {pt coins out : HwBytes}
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
      innerMsg = SignalMessage.new realCrypto.F protoSignalCodec
        (BitVec.ofNat 8 g.session.version.toNat)
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
        (g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party))
        sc.ratchetKey.publicKey sc.chainKey.index g.session.previousCounter
        (aesCbcEncrypt realCrypto.E
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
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
          rcases hfrom : CryptoGames.LibsignalSession.Mut.exec
              OutgoingTripleRatchet.fromSessionState g.session with ⟨e | otr, taken⟩
          · rw [hfrom] at hme_u; cases hme_u
          · rw [hfrom] at hme_u; dsimp only at hme_u
            rcases henc : CryptoGames.LibsignalSession.Mut.exec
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
              · simp only [hsc, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_bind,
                  Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_get,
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
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩ :=
  Symbolic.Swarm.CREF.Cli.recordScopeP_of_encodeRecordX_length x g
    (by have := (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess).2.2; omega)

/-- Address-parametric `slots_RecordInScopeP` for `pqSession x g` under `PqxdhPartyInSpecDomainFor`. -/
private theorem recordInScopeP_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩ := by
  obtain ⟨⟨_, hseeds, hrcLe, _, _, _, _, _, _, _, hkyb⟩, _, _⟩ :=
    Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess
  intro s hs; injection hs with hs'; subst hs'
  refine ⟨hseeds, by dsimp [Symbolic.Swarm.CREF.Cli.pqSession]; unfold CryptoGames.LibsignalSession.maxReceiverChains at hrcLe; omega, fun k hk => ?_⟩
  simp only [Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey] at hk
  split at hk
  · have := hkyb k hk; omega
  · cases hk

/-- Address-parametric `slots_DeserializeScopeP_Q` under `PqxdhPartyInSpecDomainFor`. -/
private theorem deserializeScopeP_Q_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_DeserializeScopeP_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩ := by
  obtain ⟨⟨_, _, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩, _, _⟩ :=
    Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess
  let sx := Symbolic.Swarm.CREF.Cli.pqSession x g
  have hrecRepr : Symbolic.Swarm.CREF.TR.Pure.PureRecordRepr ⟨some sx⟩ := by
    intro s hs; injection hs with hs'; subst hs'
    refine ⟨hrep.1, hrep.2, ?_, by simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey]; omega⟩
    dsimp [CryptoGames.LibsignalSessionApi.Session.Wf, sx, Symbolic.Swarm.CREF.Cli.pqSession]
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
  exact ⟨⟨recordInScopeP_of_wfPqFor hwf hsess, recordScopeP_of_wfPqFor hwf hsess, hrecRepr⟩,
    sx, rfl, hsessScopeP⟩

/-- Address-parametric `slots_RecordCanonical_Q` under `PqxdhPartyInSpecDomainFor`. -/
private theorem recordCanonical_Q_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g)
      (Symbolic.Swarm.CREF.Cli.pqSession x g) := by
  have hdeser := deserializeScopeP_Q_of_wfPqFor hwf hsess
  have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g
  exact ⟨henc, hdeser, Symbolic.Swarm.CREF.Cli.pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩

/-- Address-parametric `encodeRecordUnderExtras = recordBytes (sessionToRecordRecPending (pqSession x g))`. -/
private theorem encodeRecordX_eq_recordBytesPending_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g)) := by
  have hlen31 := (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess).2.2
  have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g
  have hlen63 :
      (CryptoVerification.E2E.Record.encodeRecord ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩).length < 2 ^ 63 := by
    rw [← henc]; omega
  rw [henc, Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _ hlen63]

/-- Address-parametric `encodeRecordUnderExtras = recordBytes (sessionToRecordRec (pqSession x g))`
when `g.session.pendingPreKey = false`. -/
private theorem encodeRecordX_eq_recordBytes_of_wfPqFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (hppk : g.session.pendingPreKey = false) :
    CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec (Symbolic.Swarm.CREF.Cli.pqSession x g)) := by
  rw [encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf hsess,
      Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending_eq_sessionToRecordRec _
        (Symbolic.Swarm.CREF.Cli.pqSession_pendingPreKey_of_false x g hppk)
        (Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey_of_false x g hppk)]

/-! ### 3e-iii. Reachability of `SpqrInitA2BKdf` and Post-Send `encTr` Coupling -/

private abbrev PKdfKg (st : TRState) : Prop := SpqrInitA2BKdf st.spqr

private theorem spqrInitA2BKdf_spqrInit_a2b_kg {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (ho : ∃ s m, o.keys.pqr = DY.KdfExtract.kdfExtract s m) :
    SpqrInitA2BKdf (DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B) := by
  intro a p hview
  unfold DY.Spqr.spqrInit at hview
  rw [DY.BytesView.view_pack] at hview
  injection hview with hview; cases hview
  exact ⟨rfl, ho⟩

private theorem spqrInitA2BKdf_spqrSend_fst_kg (st coins : DY.Bytes) :
    SpqrInitA2BKdf (DY.Spqr.spqrSend st coins).1 := by
  intro _ _ hview
  unfold DY.Spqr.spqrSend at hview; dsimp only at hview
  rw [DY.BytesView.view?_pack_eq_none _ _] at hview; cases hview

private theorem spqrInitA2BKdf_of_spqrRecv_kg {st msg spqr' key : DY.Bytes} {idx : UInt32}
    (h : DY.Spqr.spqrRecv st msg idx = some (spqr', key)) :
    SpqrInitA2BKdf spqr' := by
  have hst' := DY.Spqr.spqrRecv_state st msg idx (spqr', key) h
  dsimp only at hst'; subst hst'
  intro _ _ hview
  rw [DY.BytesView.view?_pack_eq_none _ _] at hview; cases hview

private theorem tracefulP_logEventC_kg : ∀ (ev : DY.Libsignal.Composed.ComposedEvent),
    Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
      (DY.ProtocolEvent.logEvent ev) := fun ev tr htr => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_mk]
  exact ⟨Symbolic.Swarm.CREF.TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) htr,
    fun _ _ => trivial⟩

private theorem tracefulP_lookupIdentity_kg (p : Participant) (j : Nat) :
    Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
      (DY.Libsignal.PQXDH.lookupIdentity p j) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
    (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getEntry_any j) fun _ _ => ?_
  split
  · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
      (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ =>
      Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure trivial
  · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure

private theorem tracefulP_logSkippedKeys_kg (s : DY.Libsignal.TripleRatchet.SessionInfo)
    (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat),
      Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0 => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure trivial
  | ck, n, k + 1 => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
      (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
      tracefulP_logSkippedKeys_kg s pk rIdx src (kdfCk ck).1 (n + 1) k

private theorem tracefulP_verifyMacAndDecrypt_kg (st : TRState) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg)
    (pqSalt seed : DY.Bytes) :
    Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
      (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
    (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ => ?_
  intro tr htr
  dsimp only [liftM, monadLift, MonadLift.monadLift]
  rw [DY.Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem tracefulP_receiveSignalMsg_kg (msgIdx : Nat) :
    Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
      (DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
    (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage msgIdx) fun _ _ => ?_
  split
  · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
      (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ =>
      Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure trivial
  · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure

private theorem tracefulP_ensureReceiverChain_kg (st : TRState) (pk : DY.Bytes) :
    Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure trivial
  · refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind (Q₁ := fun _ => True) ?_ fun _ _ =>
      Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure trivial
    sym_zeta_simp [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
      (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ =>
      Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.genRand 32) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure trivial
  · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure

private theorem preserves_of_tracefulP_kg {α : Type} {Q : α → Prop} {x : Traceful α}
    (h : Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg Q x) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves
      (Symbolic.Swarm.CREF.TR.RecvHistStep2.TraceStatesP PKdfKg) x :=
  fun tr htr => (h tr htr).1

private theorem tracefulP_guardTrace_kg (p : ExecTrace → Bool) :
    Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
      (DY.Libsignal.TripleRatchet.guardTrace p) := fun tr htr => by
  unfold DY.Libsignal.TripleRatchet.guardTrace
  rw [DY.Traceful.run_mk]
  split <;> exact ⟨htr, fun _ _ => trivial⟩

/-- Every `TRState` stored on any reachable composed trace satisfies `SpqrInitA2BKdf st.spqr`. -/
private theorem spqrInitA2BKdf_of_reachable {tr : ExecTrace} (hReach : tr.Reachable reachability) :
    Symbolic.Swarm.CREF.TR.RecvHistStep2.TraceStatesP PKdfKg tr := by
  have hnil : Symbolic.Swarm.CREF.TR.RecvHistStep2.TraceStatesP PKdfKg DY.Trace.nil := fun j hj => by
    simp [DY.Trace.length_eq_1] at hj
  refine Symbolic.Swarm.COMPOSED.CompTrace.composed_reachable_induction hnil
    (fun msg _ _ h => Symbolic.Swarm.CREF.TR.RecvHistStep2.traceStatesP_append
      (fun _ hm => by cases hm) h)
    (fun p => preserves_of_tracefulP_kg (Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_registerIdentity p))
    (fun p skIdx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.PQXDH.registerCorruptIdentity
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.requireTracePredicate _) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage skIdx) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _))
    (fun b idx => preserves_of_tracefulP_kg (Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_genSignedPrekey b idx))
    (fun b idx => preserves_of_tracefulP_kg (Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_genPQPrekey b idx))
    (fun b => preserves_of_tracefulP_kg (Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_genOneTimePrekey b))
    (fun a b idStateIdx regIdxB h => preserves_of_tracefulP_kg (by
      have hhs : Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg
          (fun o => ∃ s m, o.keys.pqr = DY.KdfExtract.kdfExtract s m)
          (DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h) := by
        unfold DY.Libsignal.PQXDH.aliceHandshake
        refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey a idStateIdx .identity) fun ikA _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (tracefulP_lookupIdentity_kg b regIdxB) fun ikv _ => ?_
        rcases ikv with ⟨ikB, _⟩; dsimp only
        refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage h.spk) fun spk _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage h.spkSig) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage h.pqpk) fun pqpk _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage h.pqpkSig) fun _ _ =>
                Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                  (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ =>
                  Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                    (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ => ?_
        split
        all_goals try
          refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage _) fun _ _ => ?_
        all_goals
          refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure (Q := fun _ => True) trivial) fun opk _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.genRand 32) fun ek _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ =>
                Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                  (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ =>
                  Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                    (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.genRand 32) fun entropy _ => ?_
          rcases hag : DY.Libsignal.PQXDH.aliceAgreement ikA ek ikB spk pqpk opk entropy with ⟨ct, keys⟩
          try dsimp only
          refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure ?_
          unfold DY.Libsignal.PQXDH.aliceAgreement at hag
          rcases hke : DY.PQKem.kemEncap pqpk entropy with ⟨ct', ss⟩
          simp only [hke, Prod.mk.injEq] at hag
          dsimp only; rw [← hag.2]; exact ⟨_, _, rfl⟩
      sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
      refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind hhs fun o ho =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.genRand 32) fun dhsA _ => ?_
      rcases DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA with ⟨rkA, cksA⟩
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_traceLength fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _) fun _ _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
                Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                  (tracefulP_logEventC_kg _) fun _ _ =>
                  Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.storeLocalState (P := PKdfKg) a
                    (spqrInitA2BKdf_spqrInit_a2b_kg ho)))
    (fun b a kh regIdxA mh pqIdx spqrMsgIdx => preserves_of_tracefulP_kg (by
      have hbh : Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
          (DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA mh.ek mh.ct) := by
        unfold DY.Libsignal.PQXDH.bobHandshake
        refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey b kh.ik _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey b kh.spk _) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey b kh.pqspk _) fun _ _ => ?_
        dsimp only; split
        all_goals try
          refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey b _ _) fun _ _ => ?_
        all_goals
          refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure (Q := fun _ => True) trivial) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (tracefulP_lookupIdentity_kg a regIdxA) fun ikv _ => ?_
          rcases ikv with ⟨_, _⟩; dsimp only
          refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage mh.ek) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage mh.ct) fun _ _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ => ?_
          split
          · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.pure trivial
          · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure
      sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
      refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind hbh fun o _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (tracefulP_receiveSignalMsg_kg mh.msg) fun msg _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (tracefulP_ensureReceiverChain_kg _ msg.ratchetKey) fun x _ => ?_
      rcases x with ⟨st, c, ratcheted⟩; dsimp only
      split
      · next seed c' _ =>
        split
        · next spqr' key hspqr =>
          have hspqr' : PKdfKg { st with recv := DY.Libsignal.TripleRatchet.setRecvChain st.recv c', spqr := spqr' } :=
            spqrInitA2BKdf_of_spqrRecv_kg hspqr
          refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage key) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage pqIdx) fun pqSalt _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (tracefulP_verifyMacAndDecrypt_kg st msg pqSalt seed) fun m _ => ?_
          split
          all_goals try
            refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.requireTracePredicate _) fun _ _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _) fun _ _ => ?_
          all_goals
            refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_traceLength fun _ _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _) fun _ _ => ?_
          all_goals split
          all_goals try
            refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ => ?_
          all_goals
            exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (tracefulP_logEventC_kg _) fun _ _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_traceLength fun _ _ =>
                Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                  (tracefulP_logSkippedKeys_kg _ _ _ _ _ _ _) fun _ _ =>
                  Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                    (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
                    Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_logMessageKeyAndStore
                      (P := PKdfKg) b _ .receiver _ _ _ _ _ hspqr'
        · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure
      · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure))
    (fun me stateIdx coinsLen pqIdx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getLocalState me stateIdx) fun st _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.genRand 32) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.genRand coinsLen) fun coins _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _) fun _ _ =>
                Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                  (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage pqIdx) fun _ _ =>
                  Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                    (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
                    Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                      (Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_logMessageKeyAndStore
                        (P := PKdfKg) me _ .sender _ _ _ _ _ (spqrInitA2BKdf_spqrSend_fst_kg st.spqr coins))
                      fun _ _ => Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _))
    (fun me stateIdx => preserves_of_tracefulP_kg
      (Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_messageEncryptAbort me stateIdx))
    (fun me stateIdx msgIdx pqIdx spqrMsgIdx => preserves_of_tracefulP_kg (by
      sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
      refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getLocalState me stateIdx) fun st₀ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (tracefulP_receiveSignalMsg_kg msgIdx) fun msg _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (tracefulP_ensureReceiverChain_kg st₀ msg.ratchetKey) fun x _ => ?_
      rcases x with ⟨st, c, ratcheted⟩; dsimp only
      split
      · next seed c' _ =>
        split
        · next spqr' key hspqr =>
          have hspqr' : PKdfKg { st with recv := DY.Libsignal.TripleRatchet.setRecvChain st.recv c', spqr := spqr' } :=
            spqrInitA2BKdf_of_spqrRecv_kg hspqr
          refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage key) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage pqIdx) fun pqSalt _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (tracefulP_verifyMacAndDecrypt_kg st msg pqSalt seed) fun m _ => ?_
          have hrest : Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP PKdfKg (fun _ => True)
              (do DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx stateIdx
                    c.chainKey c.index (msg.counter.toNat - c.index.toNat)
                  DY.ProtocolEvent.logEvent (DY.Libsignal.TripleRatchet.TREvent.Received me st.peer msg.ratchetKey msg.counter m)
                  DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (st.sessionInfo me) .receiver seed pqSalt
                    msg.counter c.rIdx stateIdx
                    { st with recv := DY.Libsignal.TripleRatchet.setRecvChain st.recv c', spqr := spqr' }) :=
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (tracefulP_logSkippedKeys_kg _ _ _ _ _ _ _) fun _ _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
                Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_logMessageKeyAndStore
                  (P := PKdfKg) me _ .receiver _ _ _ _ _ hspqr'
          split
          · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ => hrest
          · exact hrest
        · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure
      · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure))
    (fun me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
      refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getLocalState me stateIdx) fun st _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (tracefulP_receiveSignalMsg_kg msgIdx) fun msg _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getEntry_any skippedKeyEventIdx) fun _ _ => ?_
      split
      · refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.guardP _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind (tracefulP_guardTrace_kg _) fun _ _ => ?_
        split
        · next spqr' key hspqr =>
          have hspqr' : PKdfKg { st with spqr := spqr' } := spqrInitA2BKdf_of_spqrRecv_kg hspqr
          exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage key) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
              (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage pqIdx) fun pqSalt _ =>
              Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                (tracefulP_verifyMacAndDecrypt_kg st msg pqSalt _) fun _ _ =>
                Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                  (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
                  Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
                    (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
                    Symbolic.Swarm.CREF.TR.RecvHistStep2.tracefulP_logMessageKeyAndStore
                      (P := PKdfKg) me _ .receiver _ _ _ _ _ hspqr'
        · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure
      · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure))
    (fun me stateIdx k => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.TripleRatchet.exposeKey
      refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getLocalState me stateIdx) fun _ _ => ?_
      cases k with
      | rk | dhs | cks =>
        exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _
      | ckr pk =>
        dsimp only; split
        · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _
        · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure))
    (fun me stateIdx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.TripleRatchet.exposeSpqr
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getLocalState me stateIdx) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _))
    (fun evH => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.TripleRatchet.exposeSkipped
      refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getEntry_any evH) fun _ _ => ?_
      split
      · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind (tracefulP_guardTrace_kg _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEvent _) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _
      · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure))
    (fun p idx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.PQXDH.compromiseIK
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey p idx .identity) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _))
    (fun b idx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.PQXDH.compromiseSPK
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey b idx .signedPrekey) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _))
    (fun b idx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.PQXDH.compromisePQSPK
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey b idx .pqPrekey) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _))
    (fun b idx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.PQXDH.compromiseOPK
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getKey b idx .oneTimePrekey) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.requireTracePredicate _) fun _ _ =>
          Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
            (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _) fun _ _ =>
            Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _))
    (preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.PQXDH.breakDH
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _))
    (preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.PQXDH.breakKEM
      exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.logEventPQ _))
    (fun pkIdx => preserves_of_tracefulP_kg (by
      unfold DY.Libsignal.PQXDH.invertDH
      refine Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
        (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.requireTracePredicate _) fun _ _ =>
        Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.bind
          (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.receiveMessage pkIdx) fun _ _ => ?_
      split
      · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _
      · exact Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.failure))
    (fun pkIdx => by
      unfold DY.Libsignal.PQXDH.invertKEM
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate _) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage pkIdx) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.monadLiftErr _) fun _ =>
            preserves_of_tracefulP_kg (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.sendMessage _))
    hReach

theorem spqrInitA2BKdf_of_getLocalState_reachable {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st) :
    SpqrInitA2BKdf st.spqr :=
  (Symbolic.Swarm.CREF.TR.RecvHistStep2.TracefulP.getLocalState (P := PKdfKg) p stateIdx tr
    (spqrInitA2BKdf_of_reachable hReach)).2 st hst

/-- Uniqueness of the current snapshot for a participant under `RoleSnapshotsKg`. -/
theorem isCurrentSnapshot_unique_of_role_kg {ks : KeygenSetup} {tr : ExecTrace} {p : Participant}
    {st₁ st₂ : TRState} {i₁ i₂ : Nat}
    (hrole : ∀ (q : Participant) (st : TRState) (i : Nat),
      (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) =
        some ⟨⟨q, st⟩⟩ → st.initiator = decide (q = ks.alice))
    (hst₁ : ((DY.PersistentLocalState.getLocalState p i₁ : Traceful TRState).run tr).1 = some st₁)
    (hst₂ : ((DY.PersistentLocalState.getLocalState p i₂ : Traceful TRState).run tr).1 = some st₂)
    (hcur₁ : DY.Libsignal.TripleRatchet.isCurrentSnapshot tr i₁ = true)
    (hcur₂ : DY.Libsignal.TripleRatchet.isCurrentSnapshot tr i₂ = true) :
    i₁ = i₂ ∧ st₁ = st₂ := by
  have ht₁ := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst₁
  have ht₂ := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst₂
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
    {sc : SenderChain} {nextCk : ChainKey} {newPq pqMsg : HwBytes} {salt? : Salt}
    {cLen ts : Nat}
    (hmatch : RealPrimsMatchKg interp)
    (hrel : StateRel interp (realOpaqueSem interp) g st
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s))
    (hsc : s.state.senderChain = some sc)
    (hnck : sc.chainKey.nextChainKey realCrypto.F = .ok nextCk)
    (hinit : SpqrInitA2BKdf st.spqr)
    (hsend : realSpqrModel.send
      (gamma interp (realOpaqueSem interp) g st.spqr)
      (gamma interp (realOpaqueSem interp) g (randTerm (ts + 1) cLen)) = some (newPq, salt?, pqMsg)) :
    StateRel interp (realOpaqueSem interp) g (encSt st cLen ts)
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
        { s with state := { s.state with
          senderChain := some ({ sc with chainKey := nextCk }), pqRatchetState := newPq } }) := by
  let S := realOpaqueSem interp
  have hrel0 : StateRel interp S g st (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s) :=
    (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRecPending_iff interp S g st s).mp hrel
  have hex := Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRec_extract_TR interp S g st s hrel0
  obtain ⟨sc', hsc', _, _, hidx_sc, hck_sc⟩ := hex.2.2.2.2.2
  rw [hsc, Option.some.injEq] at hsc'; subst hsc'
  have hnext_u : sc.chainKey.index ≠ BitVec.allOnes 32 ∧
      nextCk = ⟨CryptoGames.HKDF.bytesToKey32
          (CryptoGames.Ratchet.chainHmac realCrypto.F sc.chainKey.key CryptoGames.Ratchet.chainKeySeed),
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
    exact LibsignalBinary.Proofs.Protocol.TripleRatchet4.keyToBytes32_bytesToKey32
      (Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _)
  have hpq_eq : newPq = gamma interp S g (DY.Spqr.spqrSend st.spqr (randTerm (ts + 1) cLen)).1 :=
    ((gamma_spqrSend_realOpaqueSem interp g st.spqr (randTerm (ts + 1) cLen)
      (spqrInitA2B32Kg_of_kdf interp S g hinit) hsend).1).symm
  have hadv := Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRec_advance_TR
    interp S g st s sc nextCk (kdfCk st.cks).1
    (DY.Spqr.spqrSend st.spqr (randTerm (ts + 1) cLen)).1 newPq
    hrel0 hsc hidx_eq hkey_eq hpq_eq
  exact (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRecPending_iff interp S g _ _).mpr hadv

private theorem getEventAt_append_non_pq_kg {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none)
    (j : Nat) :
    (tr.append e).getEventAt DY.Libsignal.PQXDH.PQXDHEvent j =
      tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent j := by
  simp only [DY.Trace.getEventAt_eq_1]
  rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry tr e hnone]

private theorem getEventAt_append_non_comp_kg {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.Composed.ComposedEvent)) = none)
    (j : Nat) :
    (tr.append e).getEventAt DY.Libsignal.Composed.ComposedEvent j =
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent j := by
  simp only [DY.Trace.getEventAt_eq_1]
  rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry tr e hnone]

theorem getEventAt_encTr_pq (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) (j : Nat) :
    (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.PQXDH.PQXDHEvent j =
      tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent j := by
  unfold encTr; dsimp only
  rw [getEventAt_append_non_pq_kg _ _ rfl, getEventAt_append_non_pq_kg _ _ rfl,
      getEventAt_append_non_pq_kg _ _ rfl, getEventAt_append_non_pq_kg _ _ rfl,
      getEventAt_append_non_pq_kg _ _ rfl, getEventAt_append_non_pq_kg _ _ rfl,
      getEventAt_append_non_pq_kg _ _ rfl]

theorem getEventAt_encTr_comp (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) (j : Nat) :
    (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.Composed.ComposedEvent j =
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent j := by
  unfold encTr; dsimp only
  rw [getEventAt_append_non_comp_kg _ _ rfl, getEventAt_append_non_comp_kg _ _ rfl,
      getEventAt_append_non_comp_kg _ _ rfl, getEventAt_append_non_comp_kg _ _ rfl,
      getEventAt_append_non_comp_kg _ _ rfl, getEventAt_append_non_comp_kg _ _ rfl,
      getEventAt_append_non_comp_kg _ _ rfl]

private theorem getEventAt_eq_none_of_not_lt_kg {Ev : Type}
    [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) {j : Nat} (hj : ¬ j < tr.length) :
    tr.getEventAt Ev j = none := by
  simp [DY.Trace.getEventAt_eq_1, Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt tr hj]

private theorem list_range_add_kg (n k : Nat) :
    List.range (n + k) = List.range n ++ List.range' n k := by
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_append_1, Nat.zero_add]

theorem sessionHandshakeEvents_encTr (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) (s0 : DY.Libsignal.TripleRatchet.SessionInfo) :
    DY.Libsignal.Composed.Refinement.sessionHandshakeEvents (encTr tr me stateIdx cLen st) s0 =
      DY.Libsignal.Composed.Refinement.sessionHandshakeEvents tr s0 := by
  unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents
  rw [encTr_length, list_range_add_kg, List.filterMap_append]
  have htail_eq :
      (List.range' tr.length 7).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.Composed.ComposedEvent i with
        | some (.HandshakeSession s d) =>
          if s = s0 then (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.PQXDH.PQXDHEvent d else none
        | none => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi; rw [List.mem_range'_1] at hi
    rw [getEventAt_encTr_comp, getEventAt_eq_none_of_not_lt_kg tr (by omega)]
  have hhead_eq :
      (List.range tr.length).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.Composed.ComposedEvent i with
        | some (.HandshakeSession s d) =>
          if s = s0 then (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.PQXDH.PQXDHEvent d else none
        | none => none) =
      (List.range tr.length).filterMap (fun i =>
        match tr.getEventAt DY.Libsignal.Composed.ComposedEvent i with
        | some (.HandshakeSession s d) =>
          if s = s0 then tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent d else none
        | none => none) := by
    refine List.filterMap_congr fun i _ => ?_
    rw [getEventAt_encTr_comp]
    cases tr.getEventAt DY.Libsignal.Composed.ComposedEvent i with
    | none => rfl
    | some ev => cases ev with
      | HandshakeSession s d => simp only [getEventAt_encTr_pq]
  exact (congrArg₂ (· ++ ·) hhead_eq htail_eq).trans (List.append_nil _)

theorem sessionBaseKeys_encTr_of_lt (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) {i : Nat} (hi : i < tr.length) :
    DY.Libsignal.Composed.Refinement.sessionBaseKeys (encTr tr me stateIdx cLen st) i =
      DY.Libsignal.Composed.Refinement.sessionBaseKeys tr i := by
  unfold DY.Libsignal.Composed.Refinement.sessionBaseKeys DY.ExecTrace.getLocalStateAt
  rw [Symbolic.Swarm.CREF.SendWire.at?_encTr_of_lt tr me stateIdx cLen st hi]
  cases (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) with
  | none => rfl
  | some ls => simp only [Option.map_some, sessionHandshakeEvents_encTr]

theorem sessionBaseKeys_encTr_new (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState)
    (hat : (tr.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) =
      some ⟨⟨me, st⟩⟩) :
    DY.Libsignal.Composed.Refinement.sessionBaseKeys (encTr tr me stateIdx cLen st) (tr.length + 5) =
      DY.Libsignal.Composed.Refinement.sessionBaseKeys tr stateIdx := by
  have hat_new :
      ((encTr tr me stateIdx cLen st).at? (tr.length + 5) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) =
      some ⟨⟨me, encSt st cLen tr.length⟩⟩ :=
    Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some
      (Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_new tr me stateIdx cLen st)
  unfold DY.Libsignal.Composed.Refinement.sessionBaseKeys DY.ExecTrace.getLocalStateAt
  rw [hat_new, hat, Option.map_some, Option.map_some]
  dsimp only
  rw [sessionHandshakeEvents_encTr]
  rfl

theorem bobDoneLrBaseKeysKg_encTr (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) :
    DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg (encTr tr me stateIdx cLen st) =
      DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg
  rw [encTr_length, list_range_add_kg, List.filterMap_append]
  have htail_eq :
      (List.range' tr.length 7).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.PQXDH.PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi; rw [List.mem_range'_1] at hi
    rw [getEventAt_encTr_pq, getEventAt_eq_none_of_not_lt_kg tr (by omega)]
  have hhead_eq :
      (List.range tr.length).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.PQXDH.PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none) =
      (List.range tr.length).filterMap (fun i =>
        match tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none) :=
    List.filterMap_congr fun i _ => by rw [getEventAt_encTr_pq]
  exact (congrArg₂ (· ++ ·) hhead_eq htail_eq).trans (List.append_nil _)

theorem bobDonePqPksKg_encTr (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) :
    DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg (encTr tr me stateIdx cLen st) =
      DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg tr := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg
  rw [encTr_length, list_range_add_kg, List.filterMap_append]
  have htail_eq :
      (List.range' tr.length 7).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.PQXDH.PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
        | _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi; rw [List.mem_range'_1] at hi
    rw [getEventAt_encTr_pq, getEventAt_eq_none_of_not_lt_kg tr (by omega)]
  have hhead_eq :
      (List.range tr.length).filterMap (fun i =>
        match (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.PQXDH.PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
        | _ => none) =
      (List.range tr.length).filterMap (fun i =>
        match tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
        | _ => none) :=
    List.filterMap_congr fun i _ => by rw [getEventAt_encTr_pq]
  exact (congrArg₂ (· ++ ·) hhead_eq htail_eq).trans (List.append_nil _)

theorem opkUsedB_encTr (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) (b : Participant) (opkPk : DY.Bytes) :
    DY.Libsignal.PQXDH.opkUsedB (encTr tr me stateIdx cLen st) b opkPk =
      DY.Libsignal.PQXDH.opkUsedB tr b opkPk := by
  unfold DY.Libsignal.PQXDH.opkUsedB
  apply Bool.eq_iff_iff.mpr
  change ((List.range (encTr tr me stateIdx cLen st).length).any _ = true) ↔
    ((List.range tr.length).any _ = true)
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
  exact DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
    (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
          (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
            (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))))))

private theorem getEventAt_encTr_tr_ge_cases (tr : ExecTrace) (me : Participant)
    (stateIdx cLen : Nat) (st : TRState) {m : Nat} (hm_ge : tr.length ≤ m)
    {ev : DY.Libsignal.TripleRatchet.TREvent}
    (hev : (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.TripleRatchet.TREvent m = some ev) :
    ev = DY.Libsignal.TripleRatchet.TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
        (randTerm tr.length 32) ∨
      ev = DY.Libsignal.TripleRatchet.TREvent.MessageKey (st.sessionInfo me) .sender
        (kdfCk st.cks).2 (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cLen)).2.1
        st.ns st.rIdx stateIdx := by
  unfold encTr at hev; dsimp only at hev
  rw [DY.Trace.getEventAt_eq_1] at hev
  rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl] at hev
  rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl] at hev
  by_cases hm4 : m = tr.length + 4
  · rw [Symbolic.Swarm.CREF.SendWire.at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hm4])] at hev
    simp only [Option.some.injEq] at hev
    exact Or.inr hev.symm
  · by_cases hm4_lt : m < tr.length + 4
    · rw [Symbolic.Swarm.CREF.SendWire.at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
      by_cases hm3 : m = tr.length + 3
      · rw [Symbolic.Swarm.CREF.SendWire.at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hm3])] at hev
        simp only [Option.some.injEq] at hev
        exact Or.inl hev.symm
      · rw [Symbolic.Swarm.CREF.SendWire.at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
        rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
            Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
            Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
            Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt tr (by omega)] at hev
        cases hev
    · rw [Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
      cases hev

private theorem noNewRecvMKFrom_encTr (tr : ExecTrace) (me q : Participant) (stateIdx cLen : Nat)
    (st : TRState) :
    Symbolic.Proofs.Swarm.UA.PendingPreKey.NoNewRecvMKFrom q tr.length (encTr tr me stateIdx cLen st) := by
  refine ⟨by rw [encTr_length]; omega, fun m hm_ge _ s seed salt n rIdx par hev => ?_⟩
  rcases getEventAt_encTr_tr_ge_cases tr me stateIdx cLen st hm_ge hev with h | h <;> cases h

private theorem noNewHsFrom_encTr (tr : ExecTrace) (me q : Participant) (stateIdx cLen : Nat)
    (st : TRState) :
    Symbolic.Proofs.Swarm.UA.PendingPreKey.NoNewHsFrom q tr.length (encTr tr me stateIdx cLen st) := by
  refine ⟨by rw [encTr_length]; omega, fun m hm_ge _ s d hev => ?_⟩
  rw [getEventAt_encTr_comp, getEventAt_eq_none_of_not_lt_kg tr (by omega)] at hev
  cases hev

theorem pendingPreKey_encTr_some {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {me : Participant} {stateIdx cLen : Nat} {st : TRState} {val : DY.Bytes × DY.Bytes}
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hcur : DY.Libsignal.TripleRatchet.isCurrentSnapshot tr stateIdx = true)
    (hppk : pendingPreKey tr stateIdx = some val) :
    pendingPreKey (encTr tr me stateIdx cLen st) (tr.length + 5) = some val := by
  have hat := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst
  have hat_new := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some
    (Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_new tr me stateIdx cLen st)
  exact Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_of_sinfo
    (Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hReach)
    (encTr_le_self tr me stateIdx cLen st)
    hat hcur hat_new rfl (noNewRecvMKFrom_encTr tr me me stateIdx cLen st) hppk

theorem pendingPreKey_encTr_none {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {me : Participant} {stateIdx cLen : Nat} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hppk : pendingPreKey tr stateIdx = none) :
    pendingPreKey (encTr tr me stateIdx cLen st) (tr.length + 5) = none := by
  have hat := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst
  have hi_lt : stateIdx < tr.length := by
    have h := DY.Trace.at?_eq_some_implies_length_le
      (EntryT := DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))
      tr stateIdx
    rw [hat] at h; exact h
  have hat_new := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some
    (Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_new tr me stateIdx cLen st)
  have hv := Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hReach
  have hle := encTr_le_self tr me stateIdx cLen st
  rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_ppkOf hat] at hppk
  rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_ppkOf hat_new]
  change (if DY.Libsignal.Composed.Refinement.sessionHasDecrypted (encTr tr me stateIdx cLen st)
      (st.sessionInfo me) (tr.length + 5) then none
    else Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf (encTr tr me stateIdx cLen st) (st.sessionInfo me)) = none
  cases hdec : DY.Libsignal.Composed.Refinement.sessionHasDecrypted tr (st.sessionInfo me) stateIdx
  · rw [hdec] at hppk; simp only [Bool.false_eq_true, ↓reduceIte] at hppk
    rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf_eq_of_noHs hv hle (noNewHsFrom_encTr tr me me stateIdx cLen st) rfl, hppk]
    simp
  · have hdec' := Symbolic.Proofs.Swarm.UA.PendingPreKey.sessionHasDecrypted_mono_true hle (Nat.le_of_lt hi_lt)
      (by omega : stateIdx ≤ tr.length + 5) hdec
    rw [hdec']; rfl

theorem pendingPreKey_encTr_of_lt_none {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {me q : Participant} {stateIdx cLen idx : Nat} {st st_q : TRState}
    (hq : ((DY.PersistentLocalState.getLocalState q idx : Traceful TRState).run tr).1 = some st_q)
    (hppk : pendingPreKey tr idx = none) :
    pendingPreKey (encTr tr me stateIdx cLen st) idx = none := by
  have hat := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hq
  have hi_lt : idx < tr.length := by
    have h := DY.Trace.at?_eq_some_implies_length_le
      (EntryT := DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))
      tr idx
    rw [hat] at h; exact h
  have hat' :
      ((encTr tr me stateIdx cLen st).at? idx :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) =
      some ⟨⟨q, st_q⟩⟩ := by
    rw [Symbolic.Swarm.CREF.SendWire.at?_encTr_of_lt tr me stateIdx cLen st hi_lt]; exact hat
  have hv := Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hReach
  have hle := encTr_le_self tr me stateIdx cLen st
  rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_ppkOf hat] at hppk
  rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_ppkOf hat',
      Symbolic.Proofs.Swarm.UA.PendingPreKey.sessionHasDecrypted_of_le hle (Nat.le_of_lt hi_lt)]
  cases hdec : DY.Libsignal.Composed.Refinement.sessionHasDecrypted tr (st_q.sessionInfo q) idx
  · rw [hdec] at hppk; simp only [Bool.false_eq_true, ↓reduceIte] at hppk ⊢
    rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf_eq_of_noHs hv hle (noNewHsFrom_encTr tr me q stateIdx cLen st) rfl, hppk]
  · simp

theorem pendingPreKey_encTr_of_lt_some {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {me : Participant} {stateIdx cLen idx : Nat} {st : TRState} {val : DY.Bytes × DY.Bytes}
    (hppk : pendingPreKey tr idx = some val) :
    pendingPreKey (encTr tr me stateIdx cLen st) idx = some val :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_mono
    (Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hReach)
    (encTr_le_self tr me stateIdx cLen st) hppk

theorem availableStatesKeygen_encTr_mem {ks : KeygenSetup} {tr : ExecTrace}
    (hle : (setupTraceN ks).length ≤ tr.length)
    {me : Participant} {stateIdx cLen : Nat} {st st_q : TRState}
    (hmem : st_q ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks
      (encTr tr me stateIdx cLen st)) :
    st_q ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks tr ∨
      st_q = encSt st cLen tr.length := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen
    DY.Libsignal.Composed.Refinement.Keygen.storedStatesN at hmem ⊢
  rw [List.mem_map] at hmem
  obtain ⟨ls, hls_mem, rfl⟩ := hmem
  rw [List.mem_filterMap] at hls_mem
  obtain ⟨i, hi_mem, hi_at⟩ := hls_mem
  unfold DY.Libsignal.Composed.Refinement.newIndices at hi_mem
  rw [List.mem_range'_1] at hi_mem
  unfold DY.ExecTrace.getLocalStateAt at hi_at
  rcases hat : ((encTr tr me stateIdx cLen st).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) with _ | e
  · rw [hat] at hi_at; cases hi_at
  · rw [hat, Option.map_some, Option.some.injEq] at hi_at; subst hi_at
    by_cases hilt : i < tr.length
    · rw [Symbolic.Swarm.CREF.SendWire.at?_encTr_of_lt tr me stateIdx cLen st hilt] at hat
      refine Or.inl (List.mem_map.mpr ⟨e.st, List.mem_filterMap.mpr ⟨i, ?_, ?_⟩, rfl⟩)
      · unfold DY.Libsignal.Composed.Refinement.newIndices; rw [List.mem_range'_1]; omega
      · unfold DY.ExecTrace.getLocalStateAt; rw [hat]; rfl
    · have hget : ((DY.PersistentLocalState.getLocalState e.st.participant i : Traceful TRState).run
          (encTr tr me stateIdx cLen st)).1 = some e.st.state := by
        rw [Symbolic.Swarm.CREF.SendWire.getLocalState_fst, hat]; simp
      rcases Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_cases tr me e.st.participant
          stateIdx cLen st e.st.state i hget with htr_get | heq
      · have hlt' : i < tr.length := by
          have hat' := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some htr_get
          have h := DY.Trace.at?_eq_some_implies_length_le
            (EntryT := DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))
            tr i
          rw [hat'] at h; exact h
        exact False.elim (hilt hlt')
      · exact Or.inr heq

theorem eventLoggedAt_encTr_skipped_iff (tr : ExecTrace) (me : Participant)
    (stateIdx cLen : Nat) (st : TRState)
    {s : DY.Libsignal.TripleRatchet.SessionInfo} {pk seed : DY.Bytes} {n : UInt32}
    {rIdx src i : Nat} :
    (encTr tr me stateIdx cLen st).EventLoggedAt
        (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) i ↔
      tr.EventLoggedAt
        (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) i := by
  constructor
  · intro h
    by_cases hilt : i < tr.length
    · exact (Symbolic.Swarm.CREF.SendWire.eventLoggedAt_encTr_of_lt tr me stateIdx cLen st hilt).mp h
    · have hge : tr.length ≤ i := Nat.le_of_not_lt hilt
      have hget : (encTr tr me stateIdx cLen st).getEventAt DY.Libsignal.TripleRatchet.TREvent i =
          some (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) := by
        rw [DY.Trace.getEventAt_eq_1]; rw [DY.Trace.EventLoggedAt_eq_1] at h; rw [h]
      rcases getEventAt_encTr_tr_ge_cases tr me stateIdx cLen st hge hget with h1 | h1 <;> cases h1
  · intro h
    have hilt : i < tr.length := by
      have h1 := DY.Trace.at?_eq_some_implies_length_le
        (EntryT := DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent) tr i
      rw [DY.Trace.EventLoggedAt_eq_1] at h; rw [h] at h1; exact h1
    exact (Symbolic.Swarm.CREF.SendWire.eventLoggedAt_encTr_of_lt tr me stateIdx cLen st hilt).mpr h

theorem roleSnapshots_encTr_kg {ks : KeygenSetup} {tr : ExecTrace} {me : Participant}
    {stateIdx cLen : Nat} {st : TRState}
    (hrole : ∀ (q : Participant) (st_q : TRState) (i : Nat),
      (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) =
        some ⟨⟨q, st_q⟩⟩ → st_q.initiator = decide (q = ks.alice))
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st) :
    ∀ (q : Participant) (st_q : TRState) (i : Nat),
      ((encTr tr me stateIdx cLen st).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) =
        some ⟨⟨q, st_q⟩⟩ → st_q.initiator = decide (q = ks.alice) := by
  intro q st_q i hat
  have hme_init : st.initiator = decide (me = ks.alice) :=
    hrole me st stateIdx (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
  by_cases hilt : i < tr.length
  · rw [Symbolic.Swarm.CREF.SendWire.at?_encTr_of_lt tr me stateIdx cLen st hilt] at hat
    exact hrole q st_q i hat
  · unfold encTr at hat; dsimp only at hat
    rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl] at hat
    by_cases hi5 : i = tr.length + 5
    · rw [Symbolic.Swarm.CREF.SendWire.at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hi5])] at hat
      injection hat with h1; injection h1 with h2; injection h2 with hq hst_eq
      subst hq; subst hst_eq; exact hme_init
    · by_cases hi5_lt : i < tr.length + 5
      · rw [Symbolic.Swarm.CREF.SendWire.at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
        rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
            Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
            Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
            Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
            Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
            Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt tr (by omega)] at hat
        cases hat
      · rw [Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
        cases hat

theorem trNsBound_encTr_kg {tr : ExecTrace} {sent : List HwBytes} {me : Participant}
    {stateIdx cLen : Nat} {st : TRState} {body : HwBytes}
    (hbnd : ∀ (p : Participant) (idx : Nat) (st' : TRState),
      ((DY.PersistentLocalState.getLocalState p idx : Traceful TRState).run tr).1 = some st' →
      st'.ns.toNat ≤ sent.length)
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hns : st.ns ≠ u32Max) :
    ∀ (p : Participant) (idx : Nat) (st' : TRState),
      ((DY.PersistentLocalState.getLocalState p idx : Traceful TRState).run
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

/-! ### 3e-iv. `VisStampsLt` for `MatchesEventsAtKeygen` -/

private theorem stepsWF_append_iff_kg : ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
    DY.Libsignal.Composed.Refinement.StepsWF (ss₁ ++ ss₂) tr ↔
      DY.Libsignal.Composed.Refinement.StepsWF ss₁ tr ∧
        DY.Libsignal.Composed.Refinement.StepsWF ss₂ (runSteps ss₁ tr)
  | [], _, _ => by simp [DY.Libsignal.Composed.Refinement.StepsWF, runSteps]
  | s :: ss₁, ss₂, tr => by
    simp only [List.cons_append, DY.Libsignal.Composed.Refinement.StepsWF, runSteps,
      stepsWF_append_iff_kg ss₁ ss₂ (s.next tr), and_assoc]

/-- Every visible entry emitted by `MatchesEventsAtKeygen` over a well-formed reachable run has
`VisStampsLt interp S g ts`. -/
theorem visStampsLt_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIds} {bobBk : Option HwBytes} {ts : Nat}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hReach : tr.Reachable reachability)
    (hwf : DY.Libsignal.Composed.Refinement.StepsWF ss tr)
    (hlen : (runSteps ss tr).length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps ss tr)) :
    ∀ v ∈ vis, VisStampsLt interp S g ts v := by
  induction hme with
  | nil _ => intro _ hv; cases hv
  | @run1 _ _ tr₀ pre s ss' ev _ v vs _ hrm _ ih =>
    obtain ⟨hwf_pre, hpre_s, _, hwf_ss⟩ := (stepsWF_append_iff_kg pre (s :: ss') tr₀).mp hwf
    have hReach₁ := Symbolic.Proofs.Swarm.UA.PendingPreKey.stepsWF_reachable pre hReach hwf_pre
    have hReach₂ : (s.next (runSteps pre tr₀)).Reachable reachability :=
      DY.Trace.Reachable.Step s.toInput hpre_s hReach₁
    have hrun_eq : runSteps (pre ++ s :: ss') tr₀ = runSteps ss' (s.next (runSteps pre tr₀)) := by
      rw [runSteps_append_ss]; rfl
    rw [hrun_eq] at hlen htr
    have hle_next : s.next (runSteps pre tr₀) ≤ runSteps ss' (s.next (runSteps pre tr₀)) :=
      runSteps_le_ss ss' _
    have hv_eq : v = stepView s (runSteps pre tr₀) (DY.Libsignal.Composed.Refinement.runWrapped ev) :=
      hrm.2.2.2.2.2.2.1
    intro u hu
    rcases List.mem_append.mp hu with huv | huvs
    · rw [hv_eq] at huv
      exact Symbolic.Proofs.Swarm.UA.SlotInitTransfer.visStampsLt_of_stepView hReach₁ hle_next hlen htr huv
    · exact ih hReach₂ hwf_ss hlen htr u huvs
  | @run0 _ _ tr₀ pre ss' _ _ _ _ _ _ ih =>
    obtain ⟨hwf_pre, hwf_ss⟩ := (stepsWF_append_iff_kg pre ss' tr₀).mp hwf
    have hReach₁ := Symbolic.Proofs.Swarm.UA.PendingPreKey.stepsWF_reachable pre hReach hwf_pre
    rw [runSteps_append_ss] at hlen htr
    exact ih hReach₁ hwf_ss hlen htr
  | @env _ _ tr₀ pre s ss' ev _ v vs _ hem _ ih =>
    obtain ⟨hwf_pre, hpre_s, _, hwf_ss⟩ := (stepsWF_append_iff_kg pre (s :: ss') tr₀).mp hwf
    have hReach₁ := Symbolic.Proofs.Swarm.UA.PendingPreKey.stepsWF_reachable pre hReach hwf_pre
    have hReach₂ : (s.next (runSteps pre tr₀)).Reachable reachability :=
      DY.Trace.Reachable.Step s.toInput hpre_s hReach₁
    have hrun_eq : runSteps (pre ++ s :: ss') tr₀ = runSteps ss' (s.next (runSteps pre tr₀)) := by
      rw [runSteps_append_ss]; rfl
    rw [hrun_eq] at hlen htr
    have hle_next : s.next (runSteps pre tr₀) ≤ runSteps ss' (s.next (runSteps pre tr₀)) :=
      runSteps_le_ss ss' _
    cases ev with
    | leak p k =>
      have hv_eq : v = stepView s (runSteps pre tr₀) false := hem.2.2.2.1
      intro u hu
      rcases List.mem_append.mp hu with huv | huvs
      · rw [hv_eq] at huv
        exact Symbolic.Proofs.Swarm.UA.SlotInitTransfer.visStampsLt_of_stepView hReach₁ hle_next hlen htr huv
      · exact ih hReach₂ hwf_ss hlen htr u huvs
    | breakDH =>
      obtain ⟨_, rfl⟩ := hem
      intro u hu; rw [List.nil_append] at hu
      exact ih hReach₂ hwf_ss hlen htr u hu
    | breakKEM =>
      obtain ⟨_, rfl⟩ := hem
      intro u hu; rw [List.nil_append] at hu
      exact ih hReach₂ hwf_ss hlen htr u hu
    | invertDH pk sk =>
      obtain ⟨_, _, _, _, hv_eq, _⟩ := hem
      intro u hu
      rcases List.mem_append.mp hu with huv | huvs
      · rw [hv_eq] at huv
        exact Symbolic.Proofs.Swarm.UA.SlotInitTransfer.visStampsLt_of_invertEntry hle_next htr (Or.inl rfl) huv
      · exact ih hReach₂ hwf_ss hlen htr u huvs
    | invertKEM pk sk =>
      obtain ⟨_, _, _, _, hv_eq, _⟩ := hem
      intro u hu
      rcases List.mem_append.mp hu with huv | huvs
      · rw [hv_eq] at huv
        exact Symbolic.Proofs.Swarm.UA.SlotInitTransfer.visStampsLt_of_invertEntry hle_next htr (Or.inr rfl) huv
      · exact ih hReach₂ hwf_ss hlen htr u huvs
    | registerCorrupt _ _ => cases hem
  | @clear _ _ _ _ _ _ _ _ ih =>
    exact ih hReach hwf hlen htr

/-! ### 3f. `FsReadEquiv`, `scrubDir`, and `PqxdhPartyInSpecDomainFor` Send Bridges -/

private def dirsFold_snd (dirs : List String) (a : Arm64.FsState) : Arm64.FsState :=
  dirs.foldl (fun fs d => (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs) a

private def filesFold_snd (files : List (String × HwBytes)) (a : Arm64.FsState) : Arm64.FsState :=
  files.foldl (fun fs (p, bs) =>
    (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))) a

private theorem dirsFold_snd_cons (d : String) (ds : List String) (a : Arm64.FsState) :
    dirsFold_snd (d :: ds) a =
      dirsFold_snd ds ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a) := rfl

private theorem filesFold_snd_cons (p : String) (bs : HwBytes) (rest : List (String × HwBytes))
    (a : Arm64.FsState) :
    filesFold_snd ((p, bs) :: rest) a =
      filesFold_snd rest
        ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))) := rfl

private theorem initFsState_cliProcessInputs_files_snd
    (i : CryptoVerification.SignalSession.Inputs) (p : String) :
    (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs i)).files p =
      if (Arm64.normalizePath p).isEmpty then some .dir
      else (filesFold_snd i.files (dirsFold_snd i.dirs {})).entries (Arm64.normalizePath p) :=
  rfl

private theorem dropLast_map_snd {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (by simp : y :: rest ≠ [])]
    rw [List.dropLast_cons_of_ne_nil (by simp : (f y :: List.map f rest) ≠ [])]
    exact congrArg (f x :: ·) (dropLast_map_snd f (y :: rest))

private theorem nonEmptyPrefixes_dropLast_props_snd : ∀ (p q : Arm64.FsPath),
    q ∈ (Arm64.FsPath.nonEmptyPrefixes p).dropLast → q ≠ [] ∧ q <+: p ∧ q.length < p.length
  | [], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | [_], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | s :: t :: rest, q, h => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes at h
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map_snd] at h
    simp only [List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q', hq', rfl⟩
    · exact ⟨by simp, ⟨t :: rest, rfl⟩, by simp⟩
    · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props_snd (t :: rest) q' hq'
      rcases hpre with ⟨suf, hsuf⟩
      exact ⟨by simp, ⟨suf, by simp [← hsuf]⟩, by simp only [List.length_cons] at hlt ⊢; omega⟩

private theorem mem_nonEmptyPrefixes_dropLast_of_prefix_snd : ∀ (p q : Arm64.FsPath),
    q ≠ [] → q <+: p → q.length < p.length →
    q ∈ (Arm64.FsPath.nonEmptyPrefixes p).dropLast
  | [], _, _, _, hlt => by simp at hlt
  | [_], q, hq, _, hlt => by
    rcases q with _ | ⟨_, _⟩
    · exact absurd rfl hq
    · simp at hlt
  | s :: t :: rest, q, hq, hpre, hlt => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map_snd]
    simp only [List.mem_cons, List.mem_map]
    rcases q with _ | ⟨x, xs⟩
    · exact absurd rfl hq
    · rcases hpre with ⟨suf, hsuf⟩
      simp only [List.cons_append, List.cons.injEq] at hsuf
      rcases hsuf with ⟨rfl, hsuf'⟩
      cases xs with
      | nil => exact Or.inl rfl
      | cons y ys =>
        refine Or.inr ⟨y :: ys, mem_nonEmptyPrefixes_dropLast_of_prefix_snd (t :: rest) (y :: ys)
          (by simp) ⟨suf, hsuf'⟩ (by simp at hlt ⊢; omega), rfl⟩

private theorem setEntry_dir_foldl_eq_snd (ps : List Arm64.FsPath) (a : Arm64.FsState)
    (q : Arm64.FsPath) :
    (ps.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries q =
      if q ∈ ps then some .dir else a.entries q := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    by_cases hmem : q ∈ ps
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false, Arm64.FsState.setEntry]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]

private theorem filesFold_snd_step_entries (p : String) (bs : HwBytes) (a : Arm64.FsState)
    (q : Arm64.FsPath) :
    ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))).entries q =
      if q = Arm64.normalizePath p then some (.file bs)
      else if q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast then some .dir
      else a.entries q := by
  change (if q == Arm64.normalizePath p then some (.file bs)
    else (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).entries q) = _
  rw [setEntry_dir_foldl_eq_snd]
  by_cases hq : q = Arm64.normalizePath p
  · simp [hq]
  · simp [hq]

private theorem empty_fs_entries_ne_nil_snd (q : Arm64.FsPath) (hq : q ≠ []) :
    ({} : Arm64.FsState).entries q = none := by
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) = none
  have : q.isEmpty = false := List.isEmpty_eq_false_iff.mpr hq
  simp [this]

private theorem filesFold_snd_entries_vs_empty (files : List (String × HwBytes)) (q : Arm64.FsPath)
    (hq : q ≠ []) :
    ∀ a : Arm64.FsState,
      (filesFold_snd files a).entries q =
        match (filesFold_snd files {}).entries q with
        | some e => some e
        | none => a.entries q := by
  induction files with
  | nil =>
    intro a
    simp only [filesFold_snd, List.foldl_nil, empty_fs_entries_ne_nil_snd q hq]
  | cons kv rest ih =>
    rcases kv with ⟨p, bs⟩
    intro a
    rw [filesFold_snd_cons, filesFold_snd_cons]
    have ih1 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs)))
    have ih0 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ({} : Arm64.FsState)).setFile p (some (.file bs)))
    rw [ih1, ih0]
    cases hrest : (filesFold_snd rest {}).entries q with
    | some e => rfl
    | none =>
      rw [filesFold_snd_step_entries, filesFold_snd_step_entries, empty_fs_entries_ne_nil_snd q hq]
      split_ifs <;> rfl

private theorem filesFold_snd_dir_exists_strict_ext (files : List (String × HwBytes))
    {q : Arm64.FsPath} (hq : q ≠ [])
    (hdir : (filesFold_snd files {}).entries q = some .dir) :
    ∃ f ∈ files, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      a.entries q ≠ some .dir →
      (filesFold_snd l a).entries q = some .dir →
      ∃ f ∈ l, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
    intro l
    induction l with
    | nil =>
      intro a ha h
      exact absurd h ha
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro a ha h
      rw [filesFold_snd_cons] at h
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      by_cases hstep : step.entries q = some .dir
      · rw [filesFold_snd_step_entries] at hstep
        split_ifs at hstep with h1 h2
        · cases hstep
        · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props_snd (Arm64.normalizePath p) q h2
          exact ⟨(p, bs), List.mem_cons_self .., hpre, hlt⟩
        · exact absurd hstep ha
      · obtain ⟨f, hf, hpre, hlt⟩ := ih step hstep h
        exact ⟨f, List.mem_cons_of_mem _ hf, hpre, hlt⟩
  exact hgen files {} (by rw [empty_fs_entries_ne_nil_snd q hq]; simp) hdir

private theorem filesFold_snd_maximal_is_file (files : List (String × HwBytes))
    {q : Arm64.FsPath}
    (hmem : ∃ f ∈ files, Arm64.normalizePath f.1 = q)
    (hnoext : ∀ g ∈ files, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) :
    ∃ bs, (filesFold_snd files {}).entries q = some (.file bs) := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      ((∃ bs, a.entries q = some (.file bs)) ∨ ∃ f ∈ l, Arm64.normalizePath f.1 = q) →
      (∀ g ∈ l, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) →
      ∃ bs, (filesFold_snd l a).entries q = some (.file bs) := by
    intro l
    induction l with
    | nil =>
      intro a ha _
      rcases ha with h | ⟨f, hf, _⟩
      · exact h
      · cases hf
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro a ha hno
      rw [filesFold_snd_cons]
      have hnp : q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast :=
        hno (p, bs) (List.mem_cons_self ..)
      have hno_rest : ∀ g ∈ rest,
          q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast :=
        fun g hg => hno g (List.mem_cons_of_mem _ hg)
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      have hstep_e : step.entries q =
          if q = Arm64.normalizePath p then some (.file bs) else a.entries q := by
        rw [filesFold_snd_step_entries]
        simp [hnp]
      by_cases hqp : q = Arm64.normalizePath p
      · exact ih step (Or.inl ⟨bs, by rw [hstep_e]; simp [hqp]⟩) hno_rest
      · apply ih step _ hno_rest
        rcases ha with ⟨bs0, hbs0⟩ | ⟨f, hf, hfq⟩
        · exact Or.inl ⟨bs0, by rw [hstep_e]; simp [hqp, hbs0]⟩
        · rcases List.mem_cons.mp hf with rfl | hf'
          · exact absurd hfq.symm hqp
          · exact Or.inr ⟨f, hf', hfq⟩
  exact hgen files {} (Or.inr hmem) hnoext

private theorem exists_filesOf_below_of_entries_dir_snd {files : List (String × HwBytes)}
    (hvis : DY.Libsignal.Composed.Refinement.Keygen.FilesVisibleKg files) {q : Arm64.FsPath}
    (hq : q ≠ []) (hdir : (filesFold_snd files {}).entries q = some .dir) :
    ∃ p' bs, q <+: Arm64.normalizePath p' ∧ q.length < (Arm64.normalizePath p').length ∧
      CryptoVerification.SignalSession.filesOf files p' = some bs := by
  obtain ⟨f0, hf0, hpre0, hlt0⟩ := filesFold_snd_dir_exists_strict_ext files hq hdir
  have hmax : ∀ (S : List (String × HwBytes)),
      (∃ f ∈ S, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length) →
      ∃ fm ∈ S, q <+: Arm64.normalizePath fm.1 ∧ q.length < (Arm64.normalizePath fm.1).length ∧
        ∀ g ∈ S, q <+: Arm64.normalizePath g.1 →
          (Arm64.normalizePath g.1).length ≤ (Arm64.normalizePath fm.1).length := by
    intro S
    induction S with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons x xs ih =>
      intro hex
      by_cases hxs : ∃ f ∈ xs, q <+: Arm64.normalizePath f.1 ∧
          q.length < (Arm64.normalizePath f.1).length
      · obtain ⟨fm, hfm_mem, hfm_pre, hfm_lt, hfm_max⟩ := ih hxs
        by_cases hx_ok : q <+: Arm64.normalizePath x.1 ∧
            (Arm64.normalizePath fm.1).length < (Arm64.normalizePath x.1).length
        · refine ⟨x, List.mem_cons_self .., hx_ok.1, by omega, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Nat.le_refl _
          · exact Nat.le_trans (hfm_max g hg' hgp) (Nat.le_of_lt hx_ok.2)
        · refine ⟨fm, List.mem_cons_of_mem _ hfm_mem, hfm_pre, hfm_lt, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · by_contra hgt
            exact hx_ok ⟨hgp, by omega⟩
          · exact hfm_max g hg' hgp
      · obtain ⟨f, hf, hpre, hlt⟩ := hex
        rcases List.mem_cons.mp hf with rfl | hf'
        · refine ⟨f, List.mem_cons_self .., hpre, hlt, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Nat.le_refl _
          · by_cases hltg : q.length < (Arm64.normalizePath g.1).length
            · exact absurd ⟨g, hg', hgp, hltg⟩ hxs
            · omega
        · exact absurd ⟨f, hf', hpre, hlt⟩ hxs
  obtain ⟨fm, hfm_mem, hfm_pre, hfm_lt, hfm_max⟩ := hmax files ⟨f0, hf0, hpre0, hlt0⟩
  have hnoext : ∀ g ∈ files,
      Arm64.normalizePath fm.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast := by
    intro g hg hdrop
    obtain ⟨_, hpg, hltg⟩ := nonEmptyPrefixes_dropLast_props_snd (Arm64.normalizePath g.1) _ hdrop
    have hqg : q <+: Arm64.normalizePath g.1 := List.IsPrefix.trans hfm_pre hpg
    have hle := hfm_max g hg hqg
    omega
  obtain ⟨bs, hbs⟩ := filesFold_snd_maximal_is_file files ⟨fm, hfm_mem, rfl⟩ hnoext
  have hfm_vis := hvis fm hfm_mem
  refine ⟨fm.1, bs, hfm_pre, hfm_lt, ?_⟩
  unfold CryptoVerification.SignalSession.filesOf CryptoVerification.SignalSession.fsView
  simp only [hfm_vis.2.1, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  have hne : (Arm64.normalizePath fm.1).isEmpty = false := List.isEmpty_eq_false_iff.mpr hfm_vis.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  change (match (filesFold_snd files {}).entries (Arm64.normalizePath fm.1) with
    | some (.file bs) => some bs | _ => none) = some bs
  rw [hbs]

private theorem dirsFold_partyDirs_entries_snd (q : Arm64.FsPath) :
    (dirsFold_snd CryptoVerification.SignalSession.partyDirs {}).entries q =
      if q = [] ∨ q ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath then
        some .dir
      else none := by
  have hp : ∀ d ∈ CryptoVerification.SignalSession.partyDirs,
      ∀ pref ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d),
        pref ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by decide
  have hmem_self : ∀ d ∈ CryptoVerification.SignalSession.partyDirs,
      Arm64.normalizePath d ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) := by decide
  have hfold : ∀ (ds : List String) (a : Arm64.FsState),
      (dirsFold_snd ds a).entries q =
        if ∃ d ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then some .dir
        else a.entries q := by
    intro ds
    induction ds with
    | nil => intro a; simp [dirsFold_snd]
    | cons d ds ih =>
      intro a
      rw [dirsFold_snd_cons, ih, setEntry_dir_foldl_eq_snd]
      by_cases h1 : ∃ d' ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d')
      · simp [h1]
      · by_cases h0 : q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)
        · simp [h1, h0]
        · simp [h1, h0]
  rw [hfold]
  have hiff : (∃ d ∈ CryptoVerification.SignalSession.partyDirs,
        q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ↔
      q ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by
    constructor
    · rintro ⟨d, hd, hq'⟩; exact hp d hd q hq'
    · intro hq'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq'
      exact ⟨d, hd, hmem_self d hd⟩
  by_cases hm : q ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath
  · simp only [hiff.mpr hm, hm, or_true, ↓reduceIte]
  · have hnm : ¬ ∃ d ∈ CryptoVerification.SignalSession.partyDirs,
        q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) :=
      fun h => hm (hiff.mp h)
    simp only [hnm, hm, or_false, ↓reduceIte]
    show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) =
      if q = [] then some (Arm64.FsEntry.dir) else none
    cases q with
    | nil => rfl
    | cons _ _ => rfl

private theorem topFileDirs_ne_bundle_in_partyDirs_snd {d : String}
    (hd : d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs) (hnb : d ≠ "bundle") :
    [d] ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by
  have : d = "identities" ∨ d = "sessions" ∨ d = "signed-pre-keys" ∨ d = "one-time-pre-keys" ∨
      d = "one-time-kyber-pre-keys" ∨ d = "last-resort-kyber-pre-keys" := by
    simp only [Symbolic.Swarm.CREF.Cli.topFileDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact absurd rfl hnb
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem filesFold_snd_ref_entries_not_dir_outside_partyDirs
    {refFiles : List (String × HwBytes)}
    (hreg : Symbolic.Swarm.CREF.Cli.RegularFileList refFiles)
    (hnob : ∀ f ∈ refFiles, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ≠ ["bundle"])
    {q : Arm64.FsPath} (hq : q ≠ [])
    (hnd : q ∉ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath) :
    (filesFold_snd refFiles {}).entries q ≠ some .dir := by
  intro hdir
  obtain ⟨f, hf, hpre, hlt⟩ := filesFold_snd_dir_exists_strict_ext refFiles hq hdir
  have hmem_dl : q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast :=
    mem_nonEmptyPrefixes_dropLast_of_prefix_snd (Arm64.normalizePath f.1) q hq hpre hlt
  obtain ⟨d, hd, rfl⟩ := (hreg f hf).2.2.2 q hmem_dl
  have hnb : d ≠ "bundle" := fun heq => hnob f hf [d] hmem_dl (by rw [heq])
  exact hnd (topFileDirs_ne_bundle_in_partyDirs_snd hd hnb)

private theorem isBaseKeysPath_normalize_eq_snd {p : String}
    (h : CryptoVerification.SignalSession.isBaseKeysPath p) :
    ∃ id : BitVec 32, Arm64.normalizePath p =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  rcases h with ⟨id, heq⟩
  refine ⟨id, heq.trans ?_⟩
  unfold CryptoVerification.SignalSession.baseKeysFile
  exact Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
    (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
    (by decide) (by decide) (by decide) (by decide)

private theorem filesOf_eq_fileOfEntry_filesFold_snd (files : List (String × HwBytes)) (p : String)
    (hnstd : Arm64.normalizePath p ∉ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath)
    (hne : Arm64.normalizePath p ≠ []) :
    CryptoVerification.SignalSession.filesOf files p =
      match (filesFold_snd files {}).entries (Arm64.normalizePath p) with
      | some (.file bs) => some bs
      | _ => none := by
  unfold CryptoVerification.SignalSession.filesOf CryptoVerification.SignalSession.fsView
  simp only [hnstd, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  have hne' : (Arm64.normalizePath p).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [hne', Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem filesFold_snd_not_file_of_forall_ne (l : List (String × HwBytes)) (q : Arm64.FsPath)
    (hne_l : ∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) :
    ∀ bs, (filesFold_snd l {}).entries q ≠ some (.file bs) := by
  have hgen : ∀ l : List (String × HwBytes), (∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) →
      ∀ a : Arm64.FsState, (∀ bs0, a.entries q ≠ some (.file bs0)) →
        ∀ bs1, (filesFold_snd l a).entries q ≠ some (.file bs1) := by
    intro l
    induction l with
    | nil => intro _ a ha bs1; exact ha bs1
    | cons kv rest ih =>
      intro hne' a ha
      apply ih (fun x hx => hne' x (List.mem_cons_of_mem _ hx))
      intro bs0
      rw [filesFold_snd_step_entries]
      have hne_kv : q ≠ Arm64.normalizePath kv.1 := (hne' kv (List.mem_cons_self ..)).symm
      simp only [hne_kv, ↓reduceIte]
      split_ifs
      · intro hc; cases hc
      · exact ha bs0
  refine hgen l hne_l {} fun bs0 => ?_
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) ≠ some (Arm64.FsEntry.file bs0)
  split <;> simp

private theorem fsReadEquiv_of_dirReadEquiv_partyDirs_snd
    {ref i : CryptoVerification.SignalSession.Inputs}
    (href_dirs : ref.dirs = CryptoVerification.SignalSession.partyDirs)
    (hi_dirs : i.dirs = CryptoVerification.SignalSession.partyDirs)
    (hreg : Symbolic.Swarm.CREF.Cli.RegularFileList ref.files)
    (hnob : ∀ f ∈ ref.files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ≠ ["bundle"])
    (hvis : DY.Libsignal.Composed.Refinement.Keygen.FilesVisibleKg i.files)
    (hdeq : CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf ref.files)
      (CryptoVerification.SignalSession.filesOf i.files)) :
    CryptoVerification.SignalSession.FsReadEquiv
      (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs ref))
      (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs i)) := by
  have hno_extra_dir_i : ∀ q : Arm64.FsPath, q ≠ [] →
      q ∉ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath →
      q.head? ≠ some "public" →
      (filesFold_snd i.files {}).entries q ≠ some .dir := by
    intro q hq hnd hnpub hdir
    obtain ⟨p', bs', hpre', hlt', hfo_i⟩ := exists_filesOf_below_of_entries_dir_snd hvis hq hdir
    have hnpub' : CryptoVerification.SignalSession.isPublicPath p' = false := by
      unfold CryptoVerification.SignalSession.isPublicPath
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases hpre' with ⟨suf, hsuf⟩
        rw [← hsuf]
        have hq0 : q0 ≠ "public" := fun h => hnpub (by simp [h])
        simp [hq0]
    have hnbk' : ¬ CryptoVerification.SignalSession.isBaseKeysPath p' := by
      intro hbk
      obtain ⟨id, hnp⟩ := isBaseKeysPath_normalize_eq_snd hbk
      rw [hnp] at hpre' hlt'
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases qs with _ | ⟨q1, qs'⟩
        · rcases hpre' with ⟨suf, hsuf⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
          have hq0 : q0 = "last-resort-kyber-pre-keys" := hsuf.1
          subst hq0
          exact hnd (by decide)
        · simp at hlt'
    have hfo_ref : CryptoVerification.SignalSession.filesOf ref.files p' = some bs' := by
      rw [hdeq.1 p' hnpub' hnbk']; exact hfo_i
    obtain ⟨f, hf, hfp, _⟩ := Symbolic.Swarm.CREF.Cli.mem_of_filesOf_eq_some hreg hfo_ref
    have hq_dl : q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
      rw [hfp]
      exact mem_nonEmptyPrefixes_dropLast_of_prefix_snd (Arm64.normalizePath p') q hq hpre' hlt'
    obtain ⟨d, hd, rfl⟩ := (hreg f hf).2.2.2 q hq_dl
    have hnb : d ≠ "bundle" := fun heq => hnob f hf [d] hq_dl (by rw [heq])
    exact hnd (topFileDirs_ne_bundle_in_partyDirs_snd hd hnb)
  constructor
  · intro p hnpub hnbk
    rw [initFsState_cliProcessInputs_files_snd, initFsState_cliProcessInputs_files_snd,
        href_dirs, hi_dirs]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp [hemp]
    · have hne : Arm64.normalizePath p ≠ [] := fun h => hemp (by simp [h])
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [filesFold_snd_entries_vs_empty ref.files (Arm64.normalizePath p) hne,
          filesFold_snd_entries_vs_empty i.files (Arm64.normalizePath p) hne]
      have hnpub_hd : (Arm64.normalizePath p).head? ≠ some "public" := by
        unfold CryptoVerification.SignalSession.isPublicPath at hnpub
        cases hnp : Arm64.normalizePath p with
        | nil => simp
        | cons x xs =>
          rw [hnp] at hnpub
          simp only [List.head?_cons]
          intro hx; injection hx with hx'; subst hx'; simp at hnpub
      by_cases hstd : Arm64.normalizePath p ∈
          CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath
      · have hnotdir_party :
            Arm64.normalizePath p ∉ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by
          intro hpd
          have : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
              q ∉ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by decide
          exact this _ hstd hpd
        have hnone_ref : (filesFold_snd ref.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold_snd ref.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir =>
              exact absurd h (filesFold_snd_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnotdir_party)
            | file bs =>
              exact absurd h (filesFold_snd_not_file_of_forall_ne ref.files _
                (fun f hf he => (hreg f hf).2.1 (he ▸ hstd)) bs)
        have hnone_i : (filesFold_snd i.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold_snd i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd h (hno_extra_dir_i _ hne hnotdir_party hnpub_hd)
            | file bs =>
              exact absurd h (filesFold_snd_not_file_of_forall_ne i.files _
                (fun f hf he => (hvis f hf).2.1 (he ▸ hstd)) bs)
        rw [hnone_ref, hnone_i]
      · have hfo_eq : CryptoVerification.SignalSession.filesOf ref.files p =
            CryptoVerification.SignalSession.filesOf i.files p := hdeq.1 p hnpub hnbk
        rw [filesOf_eq_fileOfEntry_filesFold_snd ref.files p hstd hne,
            filesOf_eq_fileOfEntry_filesFold_snd i.files p hstd hne] at hfo_eq
        cases href_e : (filesFold_snd ref.files {}).entries (Arm64.normalizePath p) with
        | some e1 =>
          cases e1 with
          | file bs1 =>
            rw [href_e] at hfo_eq
            cases hi_e : (filesFold_snd i.files {}).entries (Arm64.normalizePath p) with
            | none => rw [hi_e] at hfo_eq; cases hfo_eq
            | some e2 =>
              cases e2 with
              | dir => rw [hi_e] at hfo_eq; cases hfo_eq
              | file bs2 =>
                rw [hi_e] at hfo_eq; injection hfo_eq with hbs; subst hbs; rfl
          | dir =>
            rw [href_e] at hfo_eq
            have hpd : Arm64.normalizePath p ∈
                CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by
              by_contra hnd
              exact filesFold_snd_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnd href_e
            cases hi_e : (filesFold_snd i.files {}).entries (Arm64.normalizePath p) with
            | none =>
              rw [dirsFold_partyDirs_entries_snd]
              simp [hpd]
            | some e2 =>
              cases e2 with
              | dir => rfl
              | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
        | none =>
          rw [href_e] at hfo_eq
          cases hi_e : (filesFold_snd i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e2 =>
            cases e2 with
            | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
            | dir =>
              have hpd : Arm64.normalizePath p ∈
                  CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by
                by_contra hnd
                exact hno_extra_dir_i _ hne hnd hnpub_hd hi_e
              rw [dirsFold_partyDirs_entries_snd]
              simp [hpd]
  · intro id
    have hbk_norm : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      unfold CryptoVerification.SignalSession.baseKeysFile
      exact Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
        (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
        (by decide) (by decide) (by decide) (by decide)
    have hne : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) ≠ [] := by
      rw [hbk_norm]; simp
    have hnd : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) ∉
        CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by
      rw [hbk_norm]
      intro hm
      have : ∀ q ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath,
          q.length = 1 ∨ q.head? = some "public" := by decide
      rcases this _ hm with h1 | h2
      · simp at h1
      · simp at h2
    have hnpub_hd :
        (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).head? ≠
          some "public" := by
      rw [hbk_norm]; simp
    have hstd : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) ∉
        CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath := by
      rw [hbk_norm]
      intro hm
      have : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
          q.length = 1 := by decide
      have h1 := this _ hm
      simp at h1
    rw [initFsState_cliProcessInputs_files_snd, initFsState_cliProcessInputs_files_snd,
        href_dirs, hi_dirs]
    have hemp : (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr hne
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [filesFold_snd_entries_vs_empty ref.files _ hne,
        filesFold_snd_entries_vs_empty i.files _ hne,
        dirsFold_partyDirs_entries_snd]
    simp only [hne, hnd, or_self, ↓reduceIte]
    have hget := hdeq.2 id
    rw [filesOf_eq_fileOfEntry_filesFold_snd ref.files _ hstd hne,
        filesOf_eq_fileOfEntry_filesFold_snd i.files _ hstd hne] at hget
    cases href_e : (filesFold_snd ref.files {}).entries
        (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)) with
    | none =>
      rw [href_e] at hget
      cases hi_e : (filesFold_snd i.files {}).entries
          (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)) with
      | none => exact Or.inl rfl
      | some e2 =>
        cases e2 with
        | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
        | file bs2 =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inl rfl, Or.inr (by rw [← hget])⟩
    | some e1 =>
      cases e1 with
      | dir =>
        exact absurd href_e (filesFold_snd_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnd)
      | file bs1 =>
        rw [href_e] at hget
        cases hi_e : (filesFold_snd i.files {}).entries
            (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)) with
        | none =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inr (by rw [hget]), Or.inl rfl⟩
        | some e2 =>
          cases e2 with
          | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
          | file bs2 =>
            rw [hi_e] at hget; dsimp only [Option.getD] at hget
            exact Or.inl (by rw [hget])

private theorem regularFileList_encodeDirFor_and_no_bundle_snd (W : PEParams) (aA aB : Address)
    (st : PqParty)
    (hpeer : ValidCliAddress (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other)) :
    Symbolic.Swarm.CREF.Cli.RegularFileList
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st) ∧
    ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
  have h1 : ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st,
      (Arm64.normalizePath f.1 ≠ [] ∧
       Arm64.normalizePath f.1 ∉ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath ∧
       (∀ d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs, Arm64.normalizePath f.1 ≠ [d]) ∧
       (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
         ∃ d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs, pref = [d])) ∧
      (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"]) := by
    intro f hf
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
    · refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by
          simp [CryptoVerification.SignalSession.addressFile, Arm64.normalizePath,
            Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by
          simp [CryptoVerification.SignalSession.identityKeyPairFile, Arm64.normalizePath,
            Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by
          simp [CryptoVerification.SignalSession.registrationIdFile, Arm64.normalizePath,
            Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · cases hp : st.peerId with
      | none => simp [hp] at h
      | some _ =>
        simp only [hp, List.mem_singleton] at h; subst h
        have hnp := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer
        refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
          (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · cases hs : st.session with
      | none => simp [hs] at h
      | some _ =>
        simp only [hs, List.mem_singleton] at h; subst h
        have hnp := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer
        refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
          (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
          ["signed-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
            i.toNat (by decide) (by decide) (by decide) (by decide)
      refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
          ["one-time-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
            i.toNat (by decide) (by decide) (by decide) (by decide)
      refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
          ["one-time-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat] := by
          simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
          (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
      · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
          (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
  exact ⟨fun f hf => (h1 f hf).1, fun f hf => (h1 f hf).2⟩

private theorem regularFileList_coins_and_no_bundle_snd (bs : HwBytes) :
    Symbolic.Swarm.CREF.Cli.RegularFileList [(CryptoVerification.SignalSession.coinsFile, bs)] ∧
    ∀ f ∈ [(CryptoVerification.SignalSession.coinsFile, bs)],
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
  refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro f hf pref hp
  rw [List.mem_singleton.mp hf] at hp
  simp [CryptoVerification.SignalSession.coinsFile, Arm64.normalizePath, Arm64.splitSlash,
    Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp

private theorem regularFileList_single_baseKeys_snd (i : BitVec 32) (bs : HwBytes) :
    Symbolic.Swarm.CREF.Cli.RegularFileList
      [(CryptoVerification.SignalSession.baseKeysFile i, bs)] := by
  have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
    simpa [CryptoVerification.SignalSession.baseKeysFile] using
      Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
        (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
        (by decide) (by decide) (by decide) (by decide)
  exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide)

private theorem regularFileList_encodeDirForAddrs_snd (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty) :
    Symbolic.Swarm.CREF.Cli.RegularFileList
      (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf
  unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · exact Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · exact Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · exact Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some _ =>
      simp only [hp, List.mem_singleton] at h; subst h
      exact Symbolic.Swarm.CREF.Cli.regularFile_two
        (Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      exact Symbolic.Swarm.CREF.Cli.regularFile_two
        (Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
        ["signed-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
        ["one-time-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        exact regularFileList_single_baseKeys_snd i _ _ (List.mem_singleton.mpr rfl)

private theorem dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_snd (W : PEParams)
    (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st))
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st)) := by
  have hreg2 := regularFileList_encodeDirForAddrs_snd W
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party) hpeer st
  cases hseen : seen with
  | cons hd tl =>
    have heq : LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st =
        Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st := by
      unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
        Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
      rw [hklr, hseen, Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
      rfl
    rw [heq]
    exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | nil =>
    have heq : LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st =
        Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st ++
          [(CryptoVerification.SignalSession.baseKeysFile 1#32, [])] := by
      unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
        Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
      rw [hklr, hseen, Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
      simp [CryptoVerification.SignalSession.baseKeysBytes, List.append_assoc]
      rfl
    have hreg_bk := regularFileList_single_baseKeys_snd 1#32 []
    rw [heq]
    constructor
    · intro p _ hnbk
      rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg2 hreg_bk p]
      have hnone : CryptoVerification.SignalSession.filesOf
          [(CryptoVerification.SignalSession.baseKeysFile 1#32, [])] p = none := by
        apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_bk
        intro f hf heq_p
        rw [List.mem_singleton.mp hf] at heq_p
        exact hnbk ⟨1#32, heq_p⟩
      rw [hnone, Option.none_or]
    · intro i
      rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg2 hreg_bk
            (CryptoVerification.SignalSession.baseKeysFile i)]
      have hnone2 : CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st)
          (CryptoVerification.SignalSession.baseKeysFile i) = none := by
        have hnp_i : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg2
        intro f hf heq_p
        rw [hnp_i] at heq_p
        unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs at hf
        rw [hklr, hseen] at hf
        simp only [List.isEmpty_nil, ↓reduceIte, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, or_assoc] at hf
        rcases hf with rfl | rfl | rfl | h | h | h | h | h | rfl
        · dsimp only at heq_p
          rw [show Arm64.normalizePath CryptoVerification.SignalSession.addressFile = ["address"] by decide] at heq_p
          simp at heq_p
        · dsimp only at heq_p
          rw [show Arm64.normalizePath CryptoVerification.SignalSession.identityKeyPairFile = ["identity-key-pair"] by decide] at heq_p
          simp at heq_p
        · dsimp only at heq_p
          rw [show Arm64.normalizePath CryptoVerification.SignalSession.registrationIdFile = ["registration-id"] by decide] at heq_p
          simp at heq_p
        · cases hp' : st.peerId with
          | none => simp [hp'] at h
          | some _ =>
            simp only [hp', List.mem_singleton] at h; subst h
            rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer] at heq_p
            simp at heq_p
        · cases hs : st.session with
          | none => simp [hs] at h
          | some _ =>
            simp only [hs, List.mem_singleton] at h; subst h
            rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer] at heq_p
            simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile j) =
              ["signed-pre-keys", toString j.toNat] := by
            simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
              Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
                j.toNat (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile j) =
              ["one-time-pre-keys", toString j.toNat] := by
            simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
              Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
                j.toNat (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile j) =
              ["one-time-kyber-pre-keys", toString j.toNat] := by
            simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
              Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
                (d := "one-time-kyber-pre-keys") (suf := "") j.toNat
                (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · have hne_lr := Symbolic.Swarm.CREF.Cli.baseKeysFile_norm_ne_lr 1#32 i
          rw [hnp_i] at hne_lr
          exact hne_lr heq_p.symm
      rw [hnone2]
      by_cases hi : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
          Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile 1#32)
      · rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_bk]
        simp [hi]
      · have hnone_bk : CryptoVerification.SignalSession.filesOf
            [(CryptoVerification.SignalSession.baseKeysFile 1#32, [])]
            (CryptoVerification.SignalSession.baseKeysFile i) = none := by
          apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_bk
          intro f hf heq_p
          rw [List.mem_singleton.mp hf] at heq_p
          exact hi heq_p
        rw [hnone_bk]; rfl

private theorem filesOf_encodeDirFor_coins_none_snd (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    {p : String}
    (hp : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = true) :
    CryptoVerification.SignalSession.filesOf
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor_and_no_bundle_snd W aA aB st hpeer).1
  have hpc : Arm64.normalizePath p = ["coins"] := by
    have := beq_iff_eq.mp hp
    exact this.trans (by decide)
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  rw [hpc] at heq
  unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · cases hp' : st.peerId with
    | none => simp [hp'] at h
    | some _ =>
      simp only [hp', List.mem_singleton] at h; subst h
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer] at heq
      simp at heq
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer] at heq
      simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
        ["signed-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
        ["one-time-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at heq; simp at heq
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at heq; simp at heq

private theorem filesOf_encodeDirFor_bundle_none_snd (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    {p : String} (hp : (Arm64.normalizePath p).head? = some CryptoVerification.SignalSession.bundleDir) :
    CryptoVerification.SignalSession.filesOf
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor_and_no_bundle_snd W aA aB st hpeer).1
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  have hhd : (Arm64.normalizePath f.1).head? = some "bundle" := heq ▸ hp
  unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · cases hp' : st.peerId with
    | none => simp [hp'] at h
    | some _ =>
      simp only [hp', List.mem_singleton] at h; subst h
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer] at hhd
      simp at hhd
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer] at hhd
      simp at hhd
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
        ["signed-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; simp at hhd
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
        ["one-time-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; simp at hhd
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; simp at hhd
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at hhd; simp at hhd
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at hhd; simp at hhd

private theorem filesOf_coins_eq_none_of_not_samePath_snd {bs : HwBytes} {p : String}
    (h : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = false) :
    CryptoVerification.SignalSession.filesOf
      [(CryptoVerification.SignalSession.coinsFile, bs)] p = none := by
  have hreg := (regularFileList_coins_and_no_bundle_snd bs).1
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  rw [List.mem_singleton.mp hf] at heq
  exact absurd (beq_iff_eq.mpr heq) (by simpa [DY.Libsignal.Composed.Refinement.Keygen.samePath] using h)

private theorem fsReadEquiv_pqSendInputsFor_of_inputsForKg (W : PEParams) (aA aB : Address)
    {st : PqParty} {d : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot} {c : CliCallKg}
    {i : CryptoVerification.SignalSession.Inputs}
    {m : HwBytes} {coins : List.Vector (BitVec 8) 64}
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : CryptoVerification.SignalSession.DirReadEquiv d
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st)))
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hdirs : i.dirs = CryptoVerification.SignalSession.partyDirs)
    (hbundle : c.bundle = []) (hcoins : coins.toList = c.coins) :
    let ref := LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor W aA aB st m coins
    CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf ref.files)
      (CryptoVerification.SignalSession.filesOf i.files) ∧
    CryptoVerification.SignalSession.FsReadEquiv
      (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs ref))
      (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs i)) := by
  intro ref
  have href_dirs : ref.dirs = CryptoVerification.SignalSession.partyDirs := by
    simp [ref, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor,
      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor]
  have href_files : ref.files =
      LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st ++
        [(CryptoVerification.SignalSession.coinsFile, c.coins)] := by
    simp [ref, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor,
      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor, hcoins]
  obtain ⟨hreg_ed, hnob_ed⟩ := regularFileList_encodeDirFor_and_no_bundle_snd W aA aB st hpeer
  obtain ⟨hreg_c, hnob_c⟩ := regularFileList_coins_and_no_bundle_snd c.coins
  have hreg_ref : Symbolic.Swarm.CREF.Cli.RegularFileList ref.files := by
    rw [href_files]; exact hreg_ed.append hreg_c
  have hnob_ref : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
    rw [href_files]
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hnob_ed f h1
    · exact hnob_c f h2
  have hdeq_ed : CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st)) d :=
    Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_snd W aA aB st hpeer hklr)
      (Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_symm hdeq_d)
  have hcext : c.extra = [(CryptoVerification.SignalSession.coinsFile, c.coins)] := by
    simp [CliCallKg.extra, hbundle]
  have hdeq_files : CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf ref.files)
      (CryptoVerification.SignalSession.filesOf i.files) := by
    constructor
    · intro p hnpub hnbk
      by_cases hstd : p ∈ CryptoVerification.SignalSession.stdioPaths
      · have hstd_m : Arm64.normalizePath p ∈
            CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath :=
          List.mem_map_of_mem hstd
        simp [CryptoVerification.SignalSession.filesOf, CryptoVerification.SignalSession.fsView, hstd_m]
      · rw [href_files, Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_c p,
            hin.2.2.2.1 p hstd, hcext, hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hstd : CryptoVerification.SignalSession.baseKeysFile id ∉
          CryptoVerification.SignalSession.stdioPaths := by
        intro hm
        have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
              (by decide) (by decide) (by decide) (by decide)
        have h1 : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
            q.length = 1 := by decide
        have := h1 _ (List.mem_map_of_mem hm)
        rw [hnp] at this; simp at this
      have hns : DY.Libsignal.Composed.Refinement.Keygen.samePath
          (CryptoVerification.SignalSession.baseKeysFile id)
          CryptoVerification.SignalSession.coinsFile = false := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
        have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
              (by decide) (by decide) (by decide) (by decide)
        rw [hnp, show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]; rfl
      rw [href_files,
          Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_c
            (CryptoVerification.SignalSession.baseKeysFile id),
          hin.2.2.2.1 (CryptoVerification.SignalSession.baseKeysFile id) hstd, hcext,
          filesOf_coins_eq_none_of_not_samePath_snd hns, Option.none_or, Option.none_or]
      exact hdeq_ed.2 id
  exact ⟨hdeq_files,
    fsReadEquiv_of_dirReadEquiv_partyDirs_snd href_dirs hdirs hreg_ref hnob_ref hin.2.2.2.2 hdeq_files⟩

private theorem scrubDir_after_send_reject (W : PEParams) (aA aB : Address)
    {st : PqParty} {d files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {c : CliCallKg} {i : CryptoVerification.SignalSession.Inputs}
    {m : HwBytes} {coins : List.Vector (BitVec 8) 64} {c₁ code : Nat} {out : HwBytes}
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : CryptoVerification.SignalSession.DirReadEquiv d
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st)))
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hbundle : c.bundle = []) (hcoins : coins.toList = c.coins)
    (hodeq : CryptoVerification.SignalSession.OutcomeDirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor W aA aB st m coins).files)
      (CryptoVerification.SignalSession.filesOf i.files)
      (.exited c₁ [] (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor W aA aB st m coins).files))
      (.exited code out files)) :
    code = c₁ ∧ out = [] ∧
    CryptoVerification.SignalSession.DirReadEquiv
      (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files) d ∧
    ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
      DY.Libsignal.Composed.Refinement.Keygen.scrubDir files path = d path := by
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have href_files :
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor W aA aB st m coins).files =
        LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st ++
          [(CryptoVerification.SignalSession.coinsFile, c.coins)] := by
    simp [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor,
      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor, hcoins]
  obtain ⟨hreg_ed, _⟩ := regularFileList_encodeDirFor_and_no_bundle_snd W aA aB st hpeer
  obtain ⟨hreg_c, _⟩ := regularFileList_coins_and_no_bundle_snd c.coins
  have hdeq_ed : CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st)) d :=
    Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_snd W aA aB st hpeer hklr)
      (Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_symm hdeq_d)
  refine ⟨hcode.symm, hout.symm, ?_, ?_⟩
  · constructor
    · intro p hnpub hnbk
      unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
      by_cases hsc :
          DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = true
      · simp only [hsc, Bool.true_or, ↓reduceIte]
        rw [← hdeq_ed.1 p hnpub hnbk, filesOf_encodeDirFor_coins_none_snd W aA aB st hpeer hsc]
      · by_cases hsb : (Arm64.normalizePath p).head? == some CryptoVerification.SignalSession.bundleDir
        · simp only [hsc, hsb, Bool.false_or, ↓reduceIte]
          rw [← hdeq_ed.1 p hnpub hnbk,
              filesOf_encodeDirFor_bundle_none_snd W aA aB st hpeer (beq_iff_eq.mp hsb)]
        · simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hnpub hnbk, href_files,
              Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_c p,
              filesOf_coins_eq_none_of_not_samePath_snd (Bool.eq_false_iff.mpr hsc), Option.none_or,
              hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
          ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
      have hsc : DY.Libsignal.Composed.Refinement.Keygen.samePath
          (CryptoVerification.SignalSession.baseKeysFile id)
          CryptoVerification.SignalSession.coinsFile = false := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
        rw [hnp, show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]; rfl
      have hsb : ((Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).head? ==
          some CryptoVerification.SignalSession.bundleDir) = false := by
        rw [hnp]; rfl
      unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
      simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.2 id, href_files,
          Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_c
            (CryptoVerification.SignalSession.baseKeysFile id),
          filesOf_coins_eq_none_of_not_samePath_snd hsc, Option.none_or, hdeq_ed.2 id]
  · intro path hpub
    have hhd : (Arm64.normalizePath path).head? = some "public" := by
      unfold CryptoVerification.SignalSession.isPublicPath at hpub
      split at hpub
      · rename_i heq; rw [heq]; rfl
      · cases hpub
    have hsc : DY.Libsignal.Composed.Refinement.Keygen.samePath path
        CryptoVerification.SignalSession.coinsFile = false := by
      unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
      rw [show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]
      cases h : Arm64.normalizePath path with
      | nil => rw [h] at hhd; cases hhd
      | cons x xs =>
        rw [h] at hhd; injection hhd with hx; subst hx; rfl
    have hsb : ((Arm64.normalizePath path).head? == some CryptoVerification.SignalSession.bundleDir) = false := by
      rw [hhd]; rfl
    have hstd : path ∉ CryptoVerification.SignalSession.stdioPaths := by
      intro hm
      have h1 : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
          q.head? ≠ some "public" := by decide
      exact h1 _ (List.mem_map_of_mem hm) hhd
    unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
    simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [(hpub_out path hpub).2, hin.2.2.2.1 path hstd]
    have hcext : c.extra = [(CryptoVerification.SignalSession.coinsFile, c.coins)] := by
      simp [CliCallKg.extra, hbundle]
    rw [hcext, filesOf_coins_eq_none_of_not_samePath_snd hsc, Option.none_or]

private theorem filesOf_eq_none_of_same_paths_snd {l₁ l₂ : List (String × HwBytes)}
    (hreg₁ : Symbolic.Swarm.CREF.Cli.RegularFileList l₁)
    (hreg₂ : Symbolic.Swarm.CREF.Cli.RegularFileList l₂)
    (hpaths : ∀ f ∈ l₁, ∃ g ∈ l₂, Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    {p : String} (hnone : CryptoVerification.SignalSession.filesOf l₂ p = none) :
    CryptoVerification.SignalSession.filesOf l₁ p = none := by
  by_cases hstd : Arm64.normalizePath p ∈
      CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath
  · simp [CryptoVerification.SignalSession.filesOf, CryptoVerification.SignalSession.fsView, hstd]
  · apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg₁
    intro f hf heq
    obtain ⟨g, hg, hfg⟩ := hpaths f hf
    have hmem_fold : ∀ (init : Option HwBytes) (l : List (String × HwBytes)),
        (∃ x ∈ l, Arm64.normalizePath p = Arm64.normalizePath x.1) →
        (l.foldl (fun acc x =>
          if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) init).isSome = true := by
      intro init l
      induction l generalizing init with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons hd tl ih =>
        rintro ⟨x, hx, hxp⟩
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hxt
        · simp only [beq_iff_eq.mpr hxp, ↓reduceIte]
          have hsome : ∀ (l' : List (String × HwBytes)) (v : HwBytes),
              (l'.foldl (fun acc x =>
                if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) (some v)).isSome = true := by
            intro l'
            induction l' with
            | nil => intro v; rfl
            | cons a tl' ih2 =>
              intro v; simp only [List.foldl_cons]
              split_ifs <;> [exact ih2 a.2; exact ih2 v]
          exact hsome tl x.2
        · exact ih _ ⟨x, hxt, hxp⟩
    have hsome := hmem_fold none l₂ ⟨g, hg, heq.trans hfg⟩
    rw [← Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg₂ p, hnone] at hsome
    cases hsome

private theorem scrubDir_after_send_ok (W : PEParams) (aA aB : Address)
    {st : PqParty} {x : RecordExtras} {g g' : GhostState HwBytes}
    {d files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {c : CliCallKg} {i : CryptoVerification.SignalSession.Inputs}
    {m wire : HwBytes} {coins : List.Vector (BitVec 8) 64} {code : Nat} {out : HwBytes}
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    (hsess : st.session = some (x, g))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hbundle : c.bundle = []) (hcoins : coins.toList = c.coins)
    (hodeq :
      let st' := { st with session := some (x, g') }
      CryptoVerification.SignalSession.OutcomeDirReadEquiv
        (CryptoVerification.SignalSession.filesOf
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor W aA aB st m coins).files)
        (CryptoVerification.SignalSession.filesOf i.files)
        (.exited 0 wire (CryptoVerification.SignalSession.filesOf
          ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor W aA aB st m coins).files ++
            LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st')))
        (.exited code out files)) :
    let st' := { st with session := some (x, g') }
    code = 0 ∧ out = wire ∧
    CryptoVerification.SignalSession.DirReadEquiv
      (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
      DY.Libsignal.Composed.Refinement.Keygen.scrubDir files path = d path := by
  intro st'
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have href_files :
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor W aA aB st m coins).files =
        LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st ++
          [(CryptoVerification.SignalSession.coinsFile, c.coins)] := by
    simp [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor,
      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor, hcoins]
  obtain ⟨hreg_ed, _⟩ := regularFileList_encodeDirFor_and_no_bundle_snd W aA aB st hpeer
  obtain ⟨hreg_ed', _⟩ := regularFileList_encodeDirFor_and_no_bundle_snd W aA aB st' hpeer
  obtain ⟨hreg_c, _⟩ := regularFileList_coins_and_no_bundle_snd c.coins
  have hsame_paths : ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st,
      ∃ f' ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st',
        Arm64.normalizePath f.1 = Arm64.normalizePath f'.1 := by
    intro f hf
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf ⊢
    simp only [hsess, st', List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      or_assoc] at hf ⊢
    rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inl h))), rfl⟩
    · rw [h]
      exact ⟨(CryptoVerification.SignalSession.sessionFile
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other),
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g'),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))), rfl⟩
  have hmerge_noncoins : ∀ p,
      DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = false →
      CryptoVerification.SignalSession.filesOf
        ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor W aA aB st m coins).files ++
          LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p =
        CryptoVerification.SignalSession.filesOf
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p := by
    intro p hsc
    rw [href_files,
        Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular (hreg_ed.append hreg_c) hreg_ed' p,
        Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_c p,
        filesOf_coins_eq_none_of_not_samePath_snd hsc, Option.none_or]
    cases h' : CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p with
    | some v => rfl
    | none =>
      rw [filesOf_eq_none_of_same_paths_snd hreg_ed hreg_ed' hsame_paths h']
      rfl
  have hdeq_scrub_ed' : CryptoVerification.SignalSession.DirReadEquiv
      (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st')) := by
    constructor
    · intro p hnpub hnbk
      unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
      by_cases hsc :
          DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = true
      · simp only [hsc, Bool.true_or, ↓reduceIte]
        rw [filesOf_encodeDirFor_coins_none_snd W aA aB st' hpeer hsc]
      · by_cases hsb : (Arm64.normalizePath p).head? == some CryptoVerification.SignalSession.bundleDir
        · simp only [hsc, hsb, Bool.false_or, ↓reduceIte]
          rw [filesOf_encodeDirFor_bundle_none_snd W aA aB st' hpeer (beq_iff_eq.mp hsb)]
        · simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hnpub hnbk, hmerge_noncoins p (Bool.eq_false_iff.mpr hsc)]
    · intro id
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
          ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
      have hsc : DY.Libsignal.Composed.Refinement.Keygen.samePath
          (CryptoVerification.SignalSession.baseKeysFile id)
          CryptoVerification.SignalSession.coinsFile = false := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
        rw [hnp, show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]; rfl
      have hsb : ((Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).head? ==
          some CryptoVerification.SignalSession.bundleDir) = false := by
        rw [hnp]; rfl
      unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
      simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.2 id, hmerge_noncoins (CryptoVerification.SignalSession.baseKeysFile id) hsc]
  refine ⟨hcode.symm, hout.symm,
    Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans hdeq_scrub_ed'
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_snd W aA aB st' hpeer hklr),
    fun path hpub => ?_⟩
  have hhd : (Arm64.normalizePath path).head? = some "public" := by
    unfold CryptoVerification.SignalSession.isPublicPath at hpub
    split at hpub
    · rename_i heq; rw [heq]; rfl
    · cases hpub
  have hsc : DY.Libsignal.Composed.Refinement.Keygen.samePath path
      CryptoVerification.SignalSession.coinsFile = false := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
    rw [show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]
    cases h : Arm64.normalizePath path with
    | nil => rw [h] at hhd; cases hhd
    | cons x xs =>
      rw [h] at hhd; injection hhd with hx; subst hx; rfl
  have hsb : ((Arm64.normalizePath path).head? == some CryptoVerification.SignalSession.bundleDir) = false := by
    rw [hhd]; rfl
  have hstd : path ∉ CryptoVerification.SignalSession.stdioPaths := by
    intro hm
    have h1 : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
        q.head? ≠ some "public" := by decide
    exact h1 _ (List.mem_map_of_mem hm) hhd
  unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
  simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [(hpub_out path hpub).2, hin.2.2.2.1 path hstd]
  have hcext : c.extra = [(CryptoVerification.SignalSession.coinsFile, c.coins)] := by
    simp [CliCallKg.extra, hbundle]
  rw [hcext, filesOf_coins_eq_none_of_not_samePath_snd hsc, Option.none_or]

private theorem reachablePqxdhSessionWithAddrs_of_for_snd {W : PEParams} {aA aB : Address}
    {me : CryptoVerification.E2E.LocalIdentity} {x : RecordExtras} {g : GhostState HwBytes}
    (h : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB me x g) :
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.ReachablePqxdhSessionWithAddrs W
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA)
      me x g := by
  induction h with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen hrec

private theorem textBytes_validCliAddress_length_le_fileCapBytes_snd {a : Address}
    (ha : ValidCliAddress a) :
    (CryptoVerification.SignalSession.textBytes a.text).length ≤
      CryptoVerification.SignalSession.fileCapBytes := by
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress ha]
  have hlen : (Arm64.Process.bytesOfString a.text).length = a.text.length := by
    simp [Arm64.Process.bytesOfString, String.length_toList]
  have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length ha).2
  unfold CryptoVerification.SignalSession.fileCapBytes; omega

private theorem encodeDirForAddrs_nonBaseKeys_le_fileCapBytes_snd (W : PEParams) {aA aB : Address}
    (hv : ValidAddressPair aA aB) (st : PqParty)
    (hreach : ∀ x g, st.session = some (x, g) →
      ∃ g₀, LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB st.me x g₀ ∧
        g₀.session = g.session) :
    ∀ f ∈ Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st,
      (∀ i, f.1 ≠ CryptoVerification.SignalSession.baseKeysFile i) →
      f.2.length ≤ CryptoVerification.SignalSession.fileCapBytes := by
  have hmy_valid : ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party) := by
    cases st.party
    · exact hv.1
    · exact hv.2.1
  have hcap :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      W (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other)
      (textBytes_validCliAddress_length_le_fileCapBytes_snd hmy_valid)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st
      (fun x g hsess => by
        obtain ⟨g₀, hR₀, hs₀⟩ := hreach x g hsess
        exact ⟨g₀, reachablePqxdhSessionWithAddrs_of_for_snd hR₀, hs₀⟩)
  intro f hf hnbk
  apply hcap f _ hnbk
  unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs at hf
  unfold LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf ⊢
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · left
    rw [Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; left; exact h
  · right; right; right; right; left; exact h
  · right; right; right; right; right; left; exact h
  · right; right; right; right; right; right; left; exact h
  · right; right; right; right; right; right; right; left; exact h
  · right; right; right; right; right; right; right; right
    rcases h with ⟨l, ⟨⟨i, k, seen⟩, hmem, rfl⟩, hl⟩
    refine ⟨_, ⟨(i, k, seen), hmem, rfl⟩, ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact List.mem_cons_self ..
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

private theorem wfPqFor_of_send_step {W : PEParams} {aA aB : Address}
    (hv : ValidAddressPair aA aB) {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {m coins : HwBytes} {s' : SessionState HwBytes} {msg : SignalMessage}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st)
    (hsess : st.session = some (x, g))
    (henc : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).sendAddrs g.party) m coins g.session = (.ok msg, s')) :
    PqxdhPartyInSpecDomainFor W aA aB { st with session := some (x, { g with session := s' }) } := by
  let st' : PqParty := { st with session := some (x, { g with session := s' }) }
  obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen_g⟩ := hwf.1 x g hsess
  have hlen₀ : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
    unfold CryptoVerification.E2E.encodeRecordUnderExtras at hlen_g ⊢
    rwa [hs₀]
  have hR₁ : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB st.me x
      ((pqxdhSessionParamsFor W aA aB).send g₀ m coins).1 :=
    .send m coins hR₀ hlen₀
  have hsend_eq :
      ((pqxdhSessionParamsFor W aA aB).send g₀ m coins).1.party = g.party ∧
      ((pqxdhSessionParamsFor W aA aB).send g₀ m coins).1.session = s' := by
    unfold CryptoGames.LibsignalSession.Params.send
    rw [show (pqxdhSessionParamsFor W aA aB).C = W.C from rfl,
        show (pqxdhSessionParamsFor W aA aB).codec = protoSignalCodec from rfl,
        show (pqxdhSessionParamsFor W aA aB).spqr = pqxdhSpqrSession W from rfl, hp₀, hs₀, henc]
    exact ⟨rfl, rfl⟩
  have hmy_valid : ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party) := by
    cases st.party
    · exact hv.1
    · exact hv.2.1
  have hcap' :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      W (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party.other)
      (textBytes_validCliAddress_length_le_fileCapBytes_snd hmy_valid)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st'
      (fun x₁ g₁ hs₁ => by
        simp only [st', Option.some.injEq, Prod.mk.injEq] at hs₁
        rcases hs₁ with ⟨rfl, rfl⟩
        exact ⟨((pqxdhSessionParamsFor W aA aB).send g₀ m coins).1,
          reachablePqxdhSessionWithAddrs_of_for_snd hR₁, hsend_eq.2⟩)
  have hfiles' : ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st',
      f.2.length < 2 ^ 31 ∧
      ((∀ i, f.1 ≠ CryptoVerification.SignalSession.baseKeysFile i) →
        f.2.length ≤ CryptoVerification.SignalSession.fileCapBytes) := by
    intro f hf
    have hnbk_le : (∀ i, f.1 ≠ CryptoVerification.SignalSession.baseKeysFile i) →
        f.2.length ≤ CryptoVerification.SignalSession.fileCapBytes := hcap' f hf
    refine ⟨?_, hnbk_le⟩
    by_cases hbk : ∀ i, f.1 ≠ CryptoVerification.SignalSession.baseKeysFile i
    · have hle := hnbk_le hbk
      unfold CryptoVerification.SignalSession.fileCapBytes at hle
      omega
    · have hmem_st : f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st := by
        unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf ⊢
        simp only [st', hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          or_assoc] at hf ⊢
        rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rw [h] at hbk
          exfalso
          apply hbk
          intro i heq
          have hpeer : ValidCliAddress
              (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) := by
            cases st.party
            · exact hv.2.1
            · exact hv.1
          have hnp1 := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer
          have hnp2 : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
              ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
            simpa [CryptoVerification.SignalSession.baseKeysFile] using
              Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
                (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
                (by decide) (by decide) (by decide) (by decide)
          have hcon := congrArg Arm64.normalizePath heq
          rw [hnp1, hnp2] at hcon
          simp at hcon
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      exact (hwf.2.1 f hmem_st).1
  refine ⟨fun x₁ g₁ hs₁ => ?_, hfiles', hwf.2.2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hs₁
  rcases hs₁ with ⟨rfl, rfl⟩
  have hmem_s : (CryptoVerification.SignalSession.sessionFile
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party.other),
      CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g with session := s' }) ∈
      LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st' := by
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
    simp [st']
  exact ⟨⟨((pqxdhSessionParamsFor W aA aB).send g₀ m coins).1, hR₁, hsend_eq.1, hsend_eq.2⟩,
    hgp, (hfiles' _ hmem_s).1⟩

private theorem lt_of_stampsLt_randTerm_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts i n : Nat}
    (hn : n ≠ 0) (h : StampsLt interp S g ts (randTerm i n)) : i < ts := by
  unfold StampsLt gamma' randTerm at h
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)] at h
  dsimp only [concretizeRandom] at h
  simp only [hn, ↓reduceIte] at h
  exact h (DY.Random.Random.mk i n).pack (DY.Random.Random.mk i n).pack (g.σ i n)
    (DY.Random.Random.mk i n) (List.mem_cons_self ..) (DY.BytesView.view_pack (DY.Random.Random.mk i n))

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
          have hct : Symbolic.Swarm.CREF.TR.FreshSigma.MemoStampsLt ts
              (DY.Bytes.rec (concretizeAll interp S g) ct) :=
            Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem h (by simp)
          have hpv_e := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
          rw [he] at hpv_e
          rw [← hpv_e, DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym interp)
              (concretizeAll interp S g)] at hct
          rcases e with ⟨k, iv, msg⟩
          dsimp only [DY.Libsignal.Composed.Refinement.concretizeSym] at hr hct
          have hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.MemoStampsLt ts
              (DY.Bytes.rec (concretizeAll interp S g) msg) :=
            Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem hct (by simp)
          have hpv_r := DY.Bytes.pack_view? DY.Random.Random msg
          rw [hr] at hpv_r
          rw [← hpv_r, DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)] at hmsg
          dsimp only [concretizeRandom] at hmsg
          have hsz0 : r.size ≠ 0 := by omega
          simp only [hsz0, ↓reduceIte] at hmsg
          have hlt : r.timestamp < ts :=
            hmsg r.pack r.pack (g.σ r.timestamp r.size) r (List.mem_cons_self ..)
              (DY.BytesView.view_pack r)
          omega

private theorem vis_nf_of_visStampsLt_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {vis : List VisEntry}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    ∀ v ∈ vis, v.kind = .send →
      (v.layout = .preKeySend → ∀ ek ct msg pm, v.terms = [ek, ct, msg] →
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

private theorem addrOfParty_eq_addrOfPair_snd {ks : KeygenSetup} {p : Participant}
    {st : PqParty} (hpty : st.party = Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf ks p) :
    LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party =
      DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr p ∧
    LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other =
      DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr p := by
  by_cases hpa : p = ks.alice
  · subst hpa
    simp [hpty, Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf,
      LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty,
      DY.Libsignal.Composed.Refinement.Cli.addrOfPair,
      DY.Libsignal.Composed.Refinement.Cli.peerOfPair, Party.other]
  · simp [hpty, Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf,
      LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty,
      DY.Libsignal.Composed.Refinement.Cli.addrOfPair,
      DY.Libsignal.Composed.Refinement.Cli.peerOfPair, Party.other, hpa]

private theorem peerId_eq_of_trusts_snd {st : PqParty} {pk remote : IdentityKey}
    (hp : st.peerId = some pk) (ht : st.trusts remote = true) :
    remote = pk := by
  unfold PqParty.trusts at ht
  rw [hp] at ht
  exact (beq_iff_eq.mp (by simpa using ht)).symm

private theorem step_messageEncryptAbort_ok_false (me : Participant) (stateIdx : Nat)
    (tr : ExecTrace) :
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
  cases hr1 : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr) with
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
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr stateIdx = true :=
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
    {tr tr₁ : ExecTrace} {a : α} (h : Symbolic.Swarm.CREF.TR.Runs x tr a tr₁) :
    ((x >>= f).run tr).1 = ((f a).run tr₁).1 := by
  rw [DY.Traceful.run_bind]
  rcases h with ⟨h1, h2⟩
  cases hr : x.run tr with
  | mk o t1 =>
    rw [hr] at h1 h2; dsimp only at h1 h2; subst h1; subst h2; rfl

private theorem step_messageEncrypt_ok_inv {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    {tr : ExecTrace}
    (hpre : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr)
    (hloc : (Step.messageEncrypt me stateIdx coinsLen pqIdx).LocalOk tr)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr = true) :
    pqIdx = tr.length + 2 ∧
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr stateIdx = true ∧
    ∃ st : TRState,
      ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      st.ns ≠ u32Max ∧
      (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr = encTr tr me stateIdx coinsLen st := by
  have hcur := step_messageEncrypt_preCond_inv me stateIdx coinsLen pqIdx tr hpre
  rw [stepIn_ok_enc] at hok
  have hget_some : ∃ st : TRState,
      ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st := by
    rcases hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with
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
      Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt tr3 (by omega)
    have hrecv_none : ((DY.Network.receiveMessage (tr.length + 3) : Traceful DY.Bytes).run tr3).1 = none := by
      simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1]
      rw [DY.Traceful.run_bind, DY.Traceful.run_mk, hnone3]
    unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok
    rw [run_bind_some_snd (runs_getLocalState_ss hst),
        run_bind_some_snd (Symbolic.Swarm.CREF.TR.Runs.guard _ hns),
        run_bind_some_snd (Symbolic.Swarm.CREF.TR.Runs.genRand tr 32),
        run_bind_some_snd (by simpa only [hlen1] using Symbolic.Swarm.CREF.TR.Runs.genRand tr1 coinsLen),
        run_bind_some_snd (Symbolic.Swarm.CREF.TR.Runs.sendMessage tr2 _),
        run_bind_none_snd hrecv_none] at hok
    cases hok

private theorem partyInvFor_of_send_step {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {d d' : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {m coins : HwBytes} {s' : SessionState HwBytes} {msg : SignalMessage}
    (hP : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted p st d)
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st)
    (hsess : st.session = some (x, g))
    (henc : SessionState.messageEncrypt realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g.party) m coins g.session =
      (.ok msg, s'))
    (hdeq' : CryptoVerification.SignalSession.DirReadEquiv d'
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
          (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
          (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr p)
          { st with session := some (x, { g with session := s' }) })))
    (hpub' : ∀ path, CryptoVerification.SignalSession.isPublicPath path = true → d' path = d path) :
    Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted p
      { st with session := some (x, { g with session := s' }) } d' := by
  have hwf_st' := wfPqFor_of_send_step hwf.2.1 hwf_st hsess henc
  refine
    { party_eq := hP.party_eq
      me_eq := hP.me_eq
      peerId_eq := hP.peerId_eq
      signed_eq := hP.signed_eq
      oneTime_len := hP.oneTime_len
      oneTime_entries := hP.oneTime_entries
      kyberOneTime_len := hP.kyberOneTime_len
      kyberOneTime_entries := hP.kyberOneTime_entries
      kyberLastResort_inv := hP.kyberLastResort_inv
      session_reach := fun x₁ g₁ hs₁ => by
        obtain ⟨hR, hgp, _⟩ := hwf_st'.1 x₁ g₁ hs₁
        exact ⟨hR, hgp⟩
      dir_read_equiv := hdeq'
      public_matches := by
        rcases hc : Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks p with ⟨coinsP, nP⟩
        have hpm := hP.public_matches
        rw [hc] at hpm
        exact (Symbolic.Proofs.Keygen.PqPartyInvN.partyPublicMatches_of_agree_public hpub').mpr hpm }

private theorem pqDirInvFor_of_send_step {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg}
    {c : CliCallKg} {peer : Address} {out : HwBytes}
    {files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {st' : PqParty}
    (hcmd : c.cmd = .send peer)
    (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c)
    (hdirInv : Symbolic.Proofs.Keygen.SlotEnv.PqDirInvFor interp realPEParams ks t accepted)
    (hP' : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted c.party st'
      (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)) :
    Symbolic.Proofs.Keygen.SlotEnv.PqDirInvFor interp realPEParams ks (t.after ks c 0 out files) accepted := by
  have hbo_after : (t.after ks c 0 out files).bobOff = t.bobOff := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
    have hnm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c := by
      rintro ⟨_, ⟨p', hp'⟩, _, _⟩
      rw [hcmd] at hp'; cases hp'
    simp [hnm]
  rcases hparty with hca | hcb
  · refine ⟨⟨st', by simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hca] using hP'⟩, ?_, ?_⟩
    · obtain ⟨stB, hB⟩ := hdirInv.2.1
      refine ⟨stB, ?_⟩
      rw [hbo_after]
      simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hca, Ne.symm hwf.1] using hB
    · intro q hqa hqb
      have hqc : q ≠ c.party := by rw [hca]; exact hqa
      simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hqc] using hdirInv.2.2 q hqa hqb
  · have hboF : t.bobOff = false := by
      cases hb : t.bobOff
      · rfl
      · exact absurd hcb (hbo hb)
    refine ⟨?_, ⟨st', ?_⟩, ?_⟩
    · obtain ⟨stA, hA⟩ := hdirInv.1
      exact ⟨stA, by simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb, hwf.1] using hA⟩
    · rw [hbo_after, hboF]
      unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor
      simp only [Bool.false_eq_true, ↓reduceIte]
      simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb] using hP'
    · intro q hqa hqb
      have hqc : q ≠ c.party := by rw [hcb]; exact hqb
      simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hqc] using hdirInv.2.2 q hqa hqb

private theorem sessionToRecordRecPending_aliceBaseKey (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s).current.aliceBaseKey = s.aliceBaseKey := rfl

private theorem sessionToRecordRecPending_pqRatchetState (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s).current.pqRatchetState = s.state.pqRatchetState := rfl

private theorem sessionToRecordRecPending_pendingKyberPreKey
    (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s).current.pendingKyberPreKey =
      s.pendingKyberPreKey.map fun k => (CryptoVerification.E2E.Record.encPendingKyber k, []) := rfl

private theorem sessionToRecordRecPending_previous
    (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s).previous = [] := rfl

private theorem sessionToRecordRecPending_pendingPreKey
    (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s).current.pendingPreKey =
      s.pendingPreKey.map fun p => (CryptoVerification.E2E.Record.encPendingPreKey p, []) := rfl

private theorem pqSession_aliceBaseKey_eq (x : RecordExtras) (g : GhostState HwBytes) :
    (Symbolic.Swarm.CREF.Cli.pqSession x g).aliceBaseKey = x.aliceBaseKey := rfl

private theorem pqSession_pqRatchetState_eq (x : RecordExtras) (g : GhostState HwBytes) :
    (Symbolic.Swarm.CREF.Cli.pqSession x g).state.pqRatchetState = g.session.pqRatchetState := rfl

private theorem pqSession_pendingPreKey_eq (x : RecordExtras) (g : GhostState HwBytes) :
    (Symbolic.Swarm.CREF.Cli.pqSession x g).pendingPreKey =
      if g.session.pendingPreKey then some x.pending else none := rfl

private theorem pqSession_pendingKyberPreKey_eq (x : RecordExtras) (g : GhostState HwBytes) :
    (Symbolic.Swarm.CREF.Cli.pqSession x g).pendingKyberPreKey =
      if g.session.pendingPreKey then x.kyber else none := rfl

private theorem sessionToRecordRecPending_receiverChains_eq
    (s₁ s₂ : CryptoGames.LibsignalSessionApi.Session HwBytes)
    (h : s₁.state.receiverChains = s₂.state.receiverChains) :
    (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s₁).current.receiverChains =
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s₂).current.receiverChains := by
  unfold Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
    Swarm.Phase0WholeFunctionBridge.sessionToSessionRec
  dsimp only
  rw [h]

private theorem normPending_sessionToRecordRecPending
    (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    Symbolic.Swarm.CREF.TR.normPending (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s) =
      Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s := by
  unfold Symbolic.Swarm.CREF.TR.normPending Symbolic.Swarm.CREF.TR.normPendingS
    Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
  cases s.pendingPreKey <;> cases s.pendingKyberPreKey <;> simp

private theorem normPending_previous_snd (r : DY.Libsignal.Rust.RecordRec) :
    (Symbolic.Swarm.CREF.TR.normPending r).previous = r.previous := rfl

private theorem normPending_aliceBaseKey_snd (r : DY.Libsignal.Rust.RecordRec) :
    (Symbolic.Swarm.CREF.TR.normPending r).current.aliceBaseKey = r.current.aliceBaseKey := rfl

private theorem normPending_receiverChains_snd (r : DY.Libsignal.Rust.RecordRec) :
    (Symbolic.Swarm.CREF.TR.normPending r).current.receiverChains = r.current.receiverChains := rfl

private theorem normPending_pendingKyberPreKey_none_iff_snd (r : DY.Libsignal.Rust.RecordRec) :
    (Symbolic.Swarm.CREF.TR.normPending r).current.pendingKyberPreKey = none ↔
      r.current.pendingKyberPreKey = none := by
  unfold Symbolic.Swarm.CREF.TR.normPending Symbolic.Swarm.CREF.TR.normPendingS
  cases r.current.pendingKyberPreKey <;> simp

private theorem stateRel_normPending_iff_snd {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {st : TRState} {r : DY.Libsignal.Rust.RecordRec} :
    StateRel interp S g st (Symbolic.Swarm.CREF.TR.normPending r) ↔
      StateRel interp S g st r := Iff.rfl

private theorem stateRel_extract_rr_snd {interp : ExternInterpretation} {g : Ghost}
    {st_m : TRState} {x : RecordExtras} {g_st : GhostState HwBytes}
    {sc : SenderChain} {remote : IdentityKey}
    (hrel : StateRel interp (realOpaqueSem interp) g st_m
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st)))
    (hks : TRKeyShape interp (realOpaqueSem interp) g st_m)
    (hsc : g_st.session.senderChain = some sc)
    (hrem : g_st.session.remoteIdentity = some remote) :
    gamma interp (realOpaqueSem interp) g st_m.spqr = g_st.session.pqRatchetState ∧
    sc.chainKey.index = st_m.ns.toBitVec ∧
    keyToBytes32 sc.chainKey.key = gamma interp (realOpaqueSem interp) g st_m.cks ∧
    sc.ratchetKey.publicKey.bytes.toList =
      gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st_m.dhs) ∧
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
    dsimp only [Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled,
      Symbolic.Swarm.CREF.TR.sessionOf, Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending,
      Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, Symbolic.Swarm.CREF.Cli.pqSession] at h
    exact h.trans hks.myIk_ser
  have hrem_ser : remote.serialize = gamma interp (realOpaqueSem interp) g st_m.peerIk := by
    have h := congrArg DY.Libsignal.Rust.SessionRec.remoteIdentityPublic h2
    dsimp only [Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled,
      Symbolic.Swarm.CREF.TR.sessionOf, Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending,
      Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, Symbolic.Swarm.CREF.Cli.pqSession] at h
    rw [hrem] at h
    exact h.trans hks.peerIk_ser
  have hsc_eq := congrArg DY.Libsignal.Rust.SessionRec.senderChain h2
  dsimp only [Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled,
    Symbolic.Swarm.CREF.TR.sessionOf, Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending,
    Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, Symbolic.Swarm.CREF.Cli.pqSession] at hsc_eq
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
        [DY.Libsignal.Composed.Refinement.clamp (gamma interp (realOpaqueSem interp) g st_m.dhs)]).getD [] := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_dhPk_kg]
    rfl
  exact ⟨hpq, hck.1, hck.2, hrk_tl.trans hdh.symm, hpctr, hloc, hrem_ser⟩

private theorem recordCanonical_Q_unique_session {bs : HwBytes}
    {s₁ s₂ : CryptoGames.LibsignalSessionApi.Session HwBytes}
    (hlen : bs.length < 2 ^ 63)
    (h1 : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q bs s₁)
    (h2 : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q bs s₂) :
    Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s₁ =
      Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s₂ := by
  have hlt1 : (CryptoVerification.E2E.Record.encodeRecord ⟨some s₁⟩).length < 2 ^ 63 := by
    rw [← h1.1]; exact hlen
  have hlt2 : (CryptoVerification.E2E.Record.encodeRecord ⟨some s₂⟩).length < 2 ^ 63 := by
    rw [← h2.1]; exact hlen
  have hr1 : bs = DY.Libsignal.Composed.Refinement.recordBytes
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s₁) :=
    h1.1.trans (Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s₁ hlt1).symm
  have hr2 : bs = DY.Libsignal.Composed.Refinement.recordBytes
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s₂) :=
    h2.1.trans (Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s₂ hlt2).symm
  have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective (hr1.symm.trans hr2)
  rwa [normPending_sessionToRecordRecPending, normPending_sessionToRecordRecPending] at hnp

private theorem encPendingKyber_inj_snd
    {k₁ k₂ : CryptoGames.LibsignalSessionApi.PendingKyberPreKey}
    (h : CryptoVerification.E2E.Record.encPendingKyber k₁ =
      CryptoVerification.E2E.Record.encPendingKyber k₂) :
    k₁ = k₂ := by
  unfold CryptoVerification.E2E.Record.encPendingKyber at h
  have hbytes_head : ∀ bs : HwBytes,
      (CryptoVerification.E2E.Record.bytesField 2 bs).head? ≠ some 0x08#8 := fun bs => by
    unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField
    split
    · simp
    · change (0x12#8 :: _).head? ≠ some 0x08#8; simp
  have h1 : k₁.preKeyId = k₂.preKeyId ∧
      CryptoVerification.E2E.Record.bytesField 2 k₁.ciphertext =
      CryptoVerification.E2E.Record.bytesField 2 k₂.ciphertext := by
    unfold CryptoVerification.E2E.Record.uint32Field at h
    by_cases hz1 : k₁.preKeyId = 0 <;> by_cases hz2 : k₂.preKeyId = 0
    · simp only [hz1, hz2, ↓reduceIte, List.nil_append] at h
      exact ⟨hz1.trans hz2.symm, h⟩
    · simp only [hz1, hz2, ↓reduceIte, List.nil_append] at h
      exfalso
      have hh := congrArg List.head? h
      change (CryptoVerification.E2E.Record.bytesField 2 k₁.ciphertext).head? = some 0x08#8 at hh
      exact hbytes_head k₁.ciphertext hh
    · simp only [hz1, hz2, ↓reduceIte, List.nil_append] at h
      exfalso
      have hh := congrArg List.head? h
      change some 0x08#8 = (CryptoVerification.E2E.Record.bytesField 2 k₂.ciphertext).head? at hh
      exact hbytes_head k₂.ciphertext hh.symm
    · simp only [hz1, hz2, ↓reduceIte, List.append_assoc] at h
      have hk := CryptoVerification.SignalSession.SM.RecordInj.encodeKey_append_inj h
      obtain ⟨hv, hrest⟩ := CryptoVerification.SignalSession.SM.RecordInj.encodeVarint_append_inj hk
      exact ⟨CryptoVerification.SignalSession.SM.RecordInj.uint32_setWidth64_inj hv, hrest⟩
  obtain ⟨hid, hrest⟩ := h1
  have hct : k₁.ciphertext = k₂.ciphertext := by
    unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField at hrest
    by_cases he1 : k₁.ciphertext = [] <;> by_cases he2 : k₂.ciphertext = []
    · exact he1.trans he2.symm
    · simp only [he1, he2, ↓reduceIte] at hrest
      have hh := congrArg List.head? hrest
      change none = some 0x12#8 at hh; cases hh
    · simp only [he1, he2, ↓reduceIte] at hrest
      have hh := congrArg List.head? hrest
      change some 0x12#8 = none at hh; cases hh
    · simp only [he1, he2, ↓reduceIte, List.append_assoc] at hrest
      have hk := CryptoVerification.SignalSession.SM.RecordInj.encodeKey_append_inj hrest
      exact (CryptoVerification.SignalSession.SM.RecordInj.encodeVarint_append_inj hk).2
  cases k₁; cases k₂; cases hid; cases hct; rfl

private theorem signExtend32_64_inj_snd {a b : BitVec 32}
    (h : a.signExtend 64 = b.signExtend 64) : a = b := by
  ext i hi
  have h1 := congrArg (fun x : BitVec 64 => x[i]'(by omega)) h
  simpa [BitVec.getElem_signExtend, hi] using h1

private theorem encPendingPreKey_inj_ts0_snd
    {p₁ p₂ : CryptoGames.LibsignalSessionApi.PendingPreKey}
    (ht1 : p₁.timestamp = 0#64) (ht2 : p₂.timestamp = 0#64)
    (h : CryptoVerification.E2E.Record.encPendingPreKey p₁ =
      CryptoVerification.E2E.Record.encPendingPreKey p₂) :
    p₁ = p₂ := by
  unfold CryptoVerification.E2E.Record.encPendingPreKey at h
  have hu0 : CryptoVerification.E2E.Record.uint64Field 4 0#64 = [] := rfl
  rw [ht1, ht2, hu0, List.append_nil, List.append_nil] at h
  have hbk1_len : p₁.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hbk2_len : p₂.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hbf : ∀ p : CryptoGames.LibsignalSessionApi.PendingPreKey,
      CryptoVerification.E2E.Record.bytesField 2 p.baseKey.serialize =
        [0x12#8, 0x21#8] ++ p.baseKey.serialize := fun p => by
    have hl : p.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
    have hne : p.baseKey.serialize ≠ [] := by intro he; rw [he] at hl; cases hl
    unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField
    simp only [hne, ↓reduceIte, hl]
    change (encodeKey 2 .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 33)) ++ p.baseKey.serialize = _
    rfl
  rw [hbf p₁, hbf p₂] at h
  have hpk_and_rest : p₁.preKeyId = p₂.preKeyId ∧
      ([0x12#8, 0x21#8] ++ p₁.baseKey.serialize) ++
        CryptoVerification.E2E.Record.int32Field 3 p₁.signedPreKeyId =
      ([0x12#8, 0x21#8] ++ p₂.baseKey.serialize) ++
        CryptoVerification.E2E.Record.int32Field 3 p₂.signedPreKeyId := by
    cases ho1 : p₁.preKeyId <;> cases ho2 : p₂.preKeyId
    · rw [ho1, ho2] at h
      exact ⟨rfl, by simpa [CryptoVerification.E2E.Record.optUint32Field] using h⟩
    · exfalso
      rw [ho1, ho2] at h
      simp only [CryptoVerification.E2E.Record.optUint32Field, List.nil_append,
        List.append_assoc, List.cons_append] at h
      have hhead := congrArg List.head? h
      change some 0x12#8 = some 0x08#8 at hhead
      cases hhead
    · exfalso
      rw [ho1, ho2] at h
      simp only [CryptoVerification.E2E.Record.optUint32Field, List.nil_append,
        List.append_assoc, List.cons_append] at h
      have hhead := congrArg List.head? h
      change some 0x08#8 = some 0x12#8 at hhead
      cases hhead
    · rename_i v1 v2
      rw [ho1, ho2] at h
      simp only [CryptoVerification.E2E.Record.optUint32Field, List.append_assoc] at h
      have h1 := CryptoVerification.SignalSession.SM.RecordInj.encodeKey_append_inj h
      obtain ⟨hv, hrest⟩ := CryptoVerification.SignalSession.SM.RecordInj.encodeVarint_append_inj h1
      have hv_eq := CryptoVerification.SignalSession.SM.RecordInj.uint32_setWidth64_inj hv
      subst hv_eq
      exact ⟨rfl, by simpa [List.append_assoc] using hrest⟩
  obtain ⟨hpre_eq, hrest⟩ := hpk_and_rest
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hrest
  obtain ⟨hbk_ser, hint_eq⟩ := List.append_inj hrest (by rw [hbk1_len, hbk2_len])
  have hbk_eq := CryptoVerification.SignalSession.SM.RecordInj.publicKey_serialize_inj hbk_ser
  have hspk_eq : p₁.signedPreKeyId = p₂.signedPreKeyId := by
    unfold CryptoVerification.E2E.Record.int32Field at hint_eq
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
      have h1 := CryptoVerification.SignalSession.SM.RecordInj.encodeKey_append_inj hint_eq
      have h2 := (CryptoVerification.SignalSession.SM.RecordInj.encodeVarint_append_inj
        (r₁ := []) (r₂ := []) (by simpa using h1)).1
      exact signExtend32_64_inj_snd h2
  cases p₁; cases p₂
  simp only at ht1 ht2 hpre_eq hbk_eq hspk_eq
  subst ht1; subst ht2; subst hpre_eq; subst hbk_eq; subst hspk_eq; rfl

private theorem preKeyWire_msg_inj_snd {preKeyId : Option (BitVec 32)} {spkId kpkId regId : BitVec 32}
    {ik ek ct m₁ m₂ : HwBytes}
    (h : preKeyWire preKeyId spkId kpkId regId ik ek ct m₁ =
      preKeyWire preKeyId spkId kpkId regId ik ek ct m₂) :
    m₁ = m₂ := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode at h
  injection h with _ h1
  injection h1 with _ h2
  have h3 := List.append_cancel_left (by simpa [List.append_assoc] using h2 :
    (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 1 preKeyId ++
      encodeBytesField 2 (some (0x05#8 :: ek)) ++
      encodeBytesField 3 (some ik)) ++
      (encodeBytesField 4 (some m₁) ++
        (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 5 (some regId) ++
          CryptoVerification.LibsignalProtoCodec.encodeUint32Field 6 (some spkId) ++
          CryptoVerification.LibsignalProtoCodec.encodeUint32Field 7 (some kpkId) ++
          encodeBytesField 8 (some (0x08#8 :: ct)))) =
    (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 1 preKeyId ++
      encodeBytesField 2 (some (0x05#8 :: ek)) ++
      encodeBytesField 3 (some ik)) ++
      (encodeBytesField 4 (some m₂) ++
        (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 5 (some regId) ++
          CryptoVerification.LibsignalProtoCodec.encodeUint32Field 6 (some spkId) ++
          CryptoVerification.LibsignalProtoCodec.encodeUint32Field 7 (some kpkId) ++
          encodeBytesField 8 (some (0x08#8 :: ct)))))
  have h4 := List.append_cancel_right h3
  unfold encodeBytesField at h4
  have h5 := List.append_cancel_left (by simpa [List.append_assoc] using h4 :
    encodeKey 4 .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 m₁.length) ++ m₁) =
    encodeKey 4 .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 m₂.length) ++ m₂))
  exact (CryptoVerification.SignalSession.SM.RecordInj.encodeVarint_append_inj h5).2

private theorem toByteVec_toList_32_snd {bs : HwBytes} (hlen : bs.length = 32) :
    (CryptoGames.MLKEM.toByteVec 32 bs).toList = bs := by
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi32 : i < 32 := by simpa using hi
  simp [CryptoGames.MLKEM.toByteVec, List.getElem?_eq_getElem (by omega : i < bs.length)]

private theorem keyPairOf_pubKey_clamp_eq_pubBytes_snd {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {bs : HwBytes} (hlen : bs.length = 32) :
    (CryptoVerification.E2E.keyPairOf realPEParams.C
      (CryptoGames.MLKEM.toByteVec 32 (DY.Libsignal.Composed.Refinement.clamp bs))).publicKey.bytes.toList =
      pubBytes interp (DY.Libsignal.Composed.Refinement.clamp bs) := by
  have hcl_len : (DY.Libsignal.Composed.Refinement.clamp bs).length = 32 := by
    unfold DY.Libsignal.Composed.Refinement.clamp
    simp [hlen]
  have hcl_cl : DY.Libsignal.Composed.Refinement.clamp (DY.Libsignal.Composed.Refinement.clamp bs) =
      DY.Libsignal.Composed.Refinement.clamp bs := by
    have hcb0 : ∀ b : BitVec 8, (b &&& 248#8) &&& 248#8 = b &&& 248#8 := by decide
    have hcb31 : ∀ b : BitVec 8, ((b &&& 127#8 ||| 64#8) &&& 127#8) ||| 64#8 = b &&& 127#8 ||| 64#8 := by decide
    unfold DY.Libsignal.Composed.Refinement.clamp
    simp only [hlen, ↓reduceIte, List.length_mapIdx]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_mapIdx]
    unfold DY.Libsignal.Composed.Refinement.clampByte
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte]; exact hcb0 _
    · by_cases h31 : i = 31
      · simp only [h31, ↓reduceIte]; exact hcb31 _
      · simp [h0, h31]
  have hcs : ∀ v : List.Vector (BitVec 8) 32,
      (CryptoGames.Ratchet.clampScalar v).toList =
        DY.Libsignal.Composed.Refinement.clamp v.toList := fun v => by
    rcases v with ⟨l, hl⟩
    unfold CryptoGames.Ratchet.clampScalar DY.Libsignal.Composed.Refinement.clamp
    simp only [List.Vector.toList, hl, ↓reduceIte]
    refine List.ext_getElem (by simp [hl]) fun i hi _ => ?_
    have hi32 : i < 32 := by simpa [hl] using hi
    simp only [List.Vector.set, List.Vector.get, List.getElem_mapIdx]
    by_cases h31 : i = 31
    · subst h31
      simp only [DY.Libsignal.Composed.Refinement.clampByte, OfNat.ofNat_ne_zero, ↓reduceIte]
      change ((l.set 0 (l.get (Fin.cast hl.symm 0) &&& 248#8)).set 31
        (l.get (Fin.cast hl.symm 31) &&& 127#8 ||| 64#8))[31]'(by simp [hl]) =
        l[31]'(by omega) &&& 127#8 ||| 64#8
      simp [List.getElem_set_self, List.get_eq_getElem]
    · rw [List.getElem_set_ne (by omega)]
      by_cases h0 : i = 0
      · subst h0
        simp only [DY.Libsignal.Composed.Refinement.clampByte, ↓reduceIte]
        change (l.set 0 (l.get (Fin.cast hl.symm 0) &&& 248#8))[0]'(by simp [hl]) =
          l[0]'(by omega) &&& 248#8
        simp [List.getElem_set_self, List.get_eq_getElem]
      · rw [List.getElem_set_ne (by omega)]
        simp [DY.Libsignal.Composed.Refinement.clampByte, h0, h31]
  have hcl_idem : CryptoGames.Ratchet.clampScalar
      (CryptoGames.MLKEM.toByteVec 32 (DY.Libsignal.Composed.Refinement.clamp bs)) =
      CryptoGames.MLKEM.toByteVec 32 (DY.Libsignal.Composed.Refinement.clamp bs) := by
    apply List.Vector.eq
    rw [hcs, toByteVec_toList_32_snd hcl_len, hcl_cl]
  have hpk := hmatch.2.2.2.2.1 (CryptoGames.MLKEM.toByteVec 32 (DY.Libsignal.Composed.Refinement.clamp bs))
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
    {stateIdx cLen idx : Nat} {st : TRState}
    (hlt : idx < tr.length)
    (hcur : DY.Libsignal.TripleRatchet.isCurrentSnapshot (encTr tr me stateIdx cLen st) idx = true) :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr idx = true := by
  unfold DY.Libsignal.TripleRatchet.isCurrentSnapshot at hcur ⊢
  have hat_eq : ∀ k, k < tr.length →
      DY.Libsignal.TripleRatchet.getStoredLocalStateAt? TRState (encTr tr me stateIdx cLen st) k =
        DY.Libsignal.TripleRatchet.getStoredLocalStateAt? TRState tr k := fun k hk => by
    unfold DY.Libsignal.TripleRatchet.getStoredLocalStateAt?
    rw [Symbolic.Swarm.CREF.SendWire.at?_encTr_of_lt tr me stateIdx cLen st hk]
  rw [hat_eq idx hlt] at hcur
  cases hst : DY.Libsignal.TripleRatchet.getStoredLocalStateAt? TRState tr idx with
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

private theorem at?_of_le_lt_snd {E : Type} [DY.ExecTraceTypes.Has E] {t t' : ExecTrace}
    (hle : t ≤ t') {i : Nat} (hlt : i < t.length) :
    (t'.at? i : Option E) = (t.at? i : Option E) := by
  have hlt' : i < t'.length := Nat.lt_of_lt_of_le hlt (DY.Trace.length_le t t' hle)
  simp only [DY.Trace.at?, hlt, hlt', ↓reduceDIte]
  rw [(DY.Trace.at_le t t' i hlt hle).symm]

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
    {stateIdx cLen idx : Nat} {st st_q : TRState} (hq : q ≠ me)
    (h : ((DY.PersistentLocalState.getLocalState q idx : Traceful TRState).run
      (encTr tr me stateIdx cLen st)).1 = some st_q) :
    idx < tr.length := by
  have hat := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some h
  by_contra hge
  unfold encTr at hat; dsimp only at hat
  rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl] at hat
  by_cases hi5 : idx = tr.length + 5
  · rw [Symbolic.Swarm.CREF.SendWire.at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hi5])] at hat
    injection hat with h1; injection h1 with h2; injection h2 with hq_eq _
    exact hq hq_eq.symm
  · by_cases hi5_lt : idx < tr.length + 5
    · rw [Symbolic.Swarm.CREF.SendWire.at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
      rw [Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
          Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
          Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
          Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
          Symbolic.Swarm.CREF.SendWire.at?_append_non_entry _ _ rfl,
          Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt tr (by omega)] at hat
      cases hat
    · rw [Symbolic.Swarm.CREF.SendWire.at?_eq_none_of_not_lt _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
      cases hat

private abbrev TrStE_snd :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)

private abbrev TrEvE_snd :=
  DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent

private abbrev PqEvE_snd :=
  DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent

private abbrev PqStE_snd :=
  DY.PersistentGlobalState.State.ExecEntryT
    (DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)

private def AppendsNoTrOrSk (t t' : ExecTrace) : Prop :=
  t ≤ t' ∧ ∀ i (h : i < t'.length), t.length ≤ i →
    (DY.TraceEntryHas.proj (t'.at i h) : Option TrStE_snd) = none ∧
    (DY.TraceEntryHas.proj (t'.at i h) : Option TrEvE_snd) = none

private theorem AppendsNoTrOrSk.refl (t : ExecTrace) : AppendsNoTrOrSk t t :=
  ⟨DY.Trace.le_refl t, fun _ h hi => by omega⟩

private theorem AppendsNoTrOrSk.trans {t₁ t₂ t₃ : ExecTrace}
    (h₁ : AppendsNoTrOrSk t₁ t₂) (h₂ : AppendsNoTrOrSk t₂ t₃) : AppendsNoTrOrSk t₁ t₃ := by
  refine ⟨DY.Trace.le_trans _ _ _ h₁.1 h₂.1, fun i hi hge => ?_⟩
  by_cases hlt : i < t₂.length
  · rw [(DY.Trace.at_le _ _ i hlt h₂.1).symm]
    exact h₁.2 i hlt hge
  · exact h₂.2 i hi (Nat.le_of_not_lt hlt)

private theorem trace_le_append_snd {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    tr ≤ tr.append e := by
  have h := ((DY.appendEntry e : Traceful Nat).run tr).2.property
  simpa only [DY.appendEntry_eq_1, DY.Traceful.run_mk] using h

private theorem appendsNoTrOrSk_append {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E)
    (h1 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option TrStE_snd) = none)
    (h2 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option TrEvE_snd) = none) :
    AppendsNoTrOrSk tr (tr.append e) := by
  refine ⟨trace_le_append_snd tr e, fun i hi hge => ?_⟩
  have hlen : (tr.append e).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hieq : i = tr.length := by omega
  subst hieq
  have hat : (tr.append e).at tr.length hi = DY.TraceEntryHas.inj e := by
    simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2]
  rw [hat]; exact ⟨h1, h2⟩

private theorem appendsNoTrOrSk_bind {α β : Type} (x : Traceful α) (f : α → Traceful β)
    (tr : ExecTrace) (hx : AppendsNoTrOrSk tr (x.run tr).2.val)
    (hf : ∀ a tr₁, AppendsNoTrOrSk tr₁ ((f a).run tr₁).2.val) :
    AppendsNoTrOrSk tr ((x >>= f).run tr).2.val := by
  rw [DY.Traceful.run_bind]
  cases hr : x.run tr with
  | mk o t1 =>
    rw [hr] at hx; dsimp only at hx ⊢
    cases o with
    | none => exact hx
    | some a => exact hx.trans (hf a t1.val)

private theorem appendsNoTrOrSk_pure {α : Type} (a : α) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((pure a : Traceful α).run tr).2.val := by
  rw [DY.Traceful.run_pure]; exact AppendsNoTrOrSk.refl tr

private theorem appendsNoTrOrSk_failure {α : Type} (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((failure : Traceful α).run tr).2.val := by
  rw [DY.Traceful.run_failure]; exact AppendsNoTrOrSk.refl tr

private theorem appendsNoTrOrSk_guard (p : Prop) [Decidable p] (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((guard p : Traceful Unit).run tr).2.val := by
  unfold _root_.guard
  split
  · exact appendsNoTrOrSk_pure () tr
  · exact appendsNoTrOrSk_failure tr

private theorem appendsNoTrOrSk_guardTrace (p : ExecTrace → Bool) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.guardTrace
  rw [DY.Traceful.run_mk]
  split <;> exact AppendsNoTrOrSk.refl tr

private theorem appendsNoTrOrSk_getEntry {E : Type} [DY.ExecTraceTypes.Has E]
    (i : Nat) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.getEntry i : Traceful E).run tr).2.val := by
  rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
  exact AppendsNoTrOrSk.refl tr

private theorem appendsNoTrOrSk_receiveMessage (i : Nat) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Network.receiveMessage i : Traceful DY.Bytes).run tr).2.val := by
  rw [DY.Network.receiveMessage_eq_1]
  exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_getEntry i tr) fun _ _ => appendsNoTrOrSk_pure _ _

private theorem appendsNoTrOrSk_genRand (n : Nat) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Random.genRand n : Traceful DY.Bytes).run tr).2.val := by
  rw [(Symbolic.Swarm.CREF.TR.Runs.genRand tr n).2]
  exact appendsNoTrOrSk_append tr (⟨n⟩ : DY.Random.ExecEntryT) rfl rfl

private theorem appendsNoTrOrSk_sendMessage (m : DY.Bytes) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Network.sendMessage m : Traceful Nat).run tr).2.val := by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact appendsNoTrOrSk_append tr (⟨m⟩ : DY.Network.ExecEntryT) rfl rfl

private theorem appendsNoTrOrSk_logPQEv (ev : DY.Libsignal.PQXDH.PQXDHEvent) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val := by
  rw [DY.ProtocolEvent.logEvent_eq_1]
  refine appendsNoTrOrSk_bind _ _ _ ?_ fun _ _ => appendsNoTrOrSk_pure _ _
  rw [DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact appendsNoTrOrSk_append tr (⟨ev⟩ : PqEvE_snd) rfl rfl

private theorem appendsNoTrOrSk_storePqState (p : Participant)
    (st : DY.Libsignal.PQXDH.PQXDHState) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.PersistentLocalState.storeLocalState p st : Traceful Nat).run tr).2.val := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact appendsNoTrOrSk_append tr (⟨⟨p, st⟩⟩ : PqStE_snd) rfl rfl

private theorem appendsNoTrOrSk_getLocalState {S : Type}
    [DY.ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (i : Nat) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.PersistentLocalState.getLocalState p i : Traceful S).run tr).2.val := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact appendsNoTrOrSk_bind _ _ _
    (appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_getEntry i tr) fun _ _ => appendsNoTrOrSk_pure _ _)
    fun _ _ => appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_guard _ _) fun _ _ => appendsNoTrOrSk_pure _ _

private theorem appendsNoTrOrSk_getKey (p : Participant) (h : Nat)
    (k : DY.Libsignal.PQXDH.KeyKind) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Libsignal.PQXDH.getKey p h k : Traceful DY.Bytes).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.getKey
  exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_getLocalState p h tr)
    fun _ _ => appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_guard _ _) fun _ _ => appendsNoTrOrSk_pure _ _

private theorem appendsNoTrOrSk_liftErr {α : Type} (e : DY.Err α) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((monadLift e : Traceful α).run tr).2.val := by
  cases e <;> simp only [monadLift, MonadLift.monadLift, DY.Traceful.run_mk] <;>
    exact AppendsNoTrOrSk.refl tr

private theorem appendsNoTrOrSk_registerIdentity (p : Participant) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Libsignal.PQXDH.registerIdentity p).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_guardTrace _ tr) fun _ tr1 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genRand 32 tr1) fun ik tr2 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_logPQEv _ tr2) fun _ tr3 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_sendMessage _ tr3) fun _ tr4 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_sendMessage _ tr4) fun _ tr5 =>
    appendsNoTrOrSk_storePqState p { kind := .identity, sk := ik } tr5

private theorem appendsNoTrOrSk_genSignedPrekey (p : Participant) (hId : Nat) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Libsignal.PQXDH.genSignedPrekey p hId).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_getKey p hId .identity tr) fun _ tr1 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genRand 32 tr1) fun spk tr2 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genRand 64 tr2) fun _ tr3 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_logPQEv _ tr3) fun _ tr4 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_storePqState p { kind := .signedPrekey, sk := spk } tr4) fun h tr5 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_sendMessage _ tr5) fun _ tr6 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_sendMessage _ tr6) fun _ tr7 =>
    appendsNoTrOrSk_pure h tr7

private theorem appendsNoTrOrSk_genPQPrekey (p : Participant) (hId : Nat) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Libsignal.PQXDH.genPQPrekey p hId).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_getKey p hId .identity tr) fun _ tr1 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genRand 64 tr1) fun pqsk tr2 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genRand 64 tr2) fun _ tr3 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_logPQEv _ tr3) fun _ tr4 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_storePqState p { kind := .pqPrekey, sk := pqsk } tr4) fun h tr5 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_sendMessage _ tr5) fun _ tr6 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_sendMessage _ tr6) fun _ tr7 =>
    appendsNoTrOrSk_pure h tr7

private theorem appendsNoTrOrSk_genOneTimePrekey (p : Participant) (tr : ExecTrace) :
    AppendsNoTrOrSk tr ((DY.Libsignal.PQXDH.genOneTimePrekey p).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genRand 32 tr) fun opk tr1 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_logPQEv _ tr1) fun _ tr2 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_storePqState p { kind := .oneTimePrekey, sk := opk } tr2) fun h tr3 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_sendMessage _ tr3) fun _ tr4 =>
    appendsNoTrOrSk_pure h tr4

private theorem appendsNoTrOrSk_setupTraceN (ks : KeygenSetup) :
    AppendsNoTrOrSk (DY.Trace.nil : ExecTrace) (setupTraceN ks) := by
  have hpairs : ∀ p hId (n : Nat) (tr : ExecTrace),
      AppendsNoTrOrSk tr ((DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs p hId n).run tr).2.val :=
    fun p hId n => by
      induction n with
      | zero => intro tr; exact appendsNoTrOrSk_pure () tr
      | succ n ih =>
        intro tr
        unfold DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs
        exact appendsNoTrOrSk_bind _ _ _ (ih tr) fun _ tr1 =>
          appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genOneTimePrekey p tr1) fun _ tr2 =>
          appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genPQPrekey p hId tr2) fun _ tr3 =>
          appendsNoTrOrSk_pure () tr3
  unfold setupTraceN DY.Libsignal.Composed.Refinement.Keygen.setupActN
  exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_registerIdentity _ _) fun hA tr1 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_registerIdentity _ tr1) fun hB tr2 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genSignedPrekey _ hB tr2) fun _ tr3 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genPQPrekey _ hB tr3) fun _ tr4 =>
    appendsNoTrOrSk_bind _ _ _ (hpairs _ hB _ tr4) fun _ tr5 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genSignedPrekey _ hA tr5) fun _ tr6 =>
    appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_genPQPrekey _ hA tr6) fun _ tr7 =>
    hpairs _ hA _ tr7

private theorem skippedKeySrcLt_of_appendsNoTrOrSk {t t' : ExecTrace}
    (h : AppendsNoTrOrSk t t') (hsrc : Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt t) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt t' := by
  intro s pk n seed rIdx src i hev
  rw [DY.Trace.EventLoggedAt_eq_1] at hev
  have hi' : i < t'.length := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hev
  by_cases hi : i < t.length
  · rw [at?_of_le_lt_snd (E := TrEvE_snd) h.1 hi] at hev
    exact Nat.lt_of_lt_of_le (hsrc s pk n seed rIdx src i (by rwa [DY.Trace.EventLoggedAt_eq_1]))
      (DY.Trace.length_le t t' h.1)
  · have hnone := (h.2 i hi' (Nat.le_of_not_lt hi)).2
    simp only [DY.Trace.at?, hi', ↓reduceDIte, hnone] at hev
    cases hev

private theorem run_bind_pure_snd {α β : Type} (x : Traceful α) (b : β) (tr : ExecTrace) :
    ((x >>= fun _ => pure b).run tr).2.val = (x.run tr).2.val := by
  rw [DY.Traceful.run_bind]
  cases x.run tr with
  | mk o t1 => cases o <;> simp [DY.Traceful.run_pure]

private theorem skippedKeySrcLt_of_reachable_snd {tr : ExecTrace}
    (hReach : tr.Reachable reachability) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr := by
  refine Symbolic.Swarm.COMPOSED.CompTrace.composed_reachable_induction
    (Inv := Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hReach
  · intro _ _ _ _ _ _ i hev
    have h1 := DY.Trace.at?_eq_some_implies_length_le
      (EntryT := TrEvE_snd) (DY.Trace.nil : ExecTrace) i
    rw [DY.Trace.EventLoggedAt_eq_1] at hev; rw [hev, DY.Trace.length_eq_1] at h1; omega
  · intro msg tr _ ih
    exact skippedKeySrcLt_of_appendsNoTrOrSk
      (appendsNoTrOrSk_append tr (⟨msg⟩ : DY.Network.ExecEntryT) rfl rfl) ih
  · intro p tr ih
    exact skippedKeySrcLt_of_appendsNoTrOrSk (appendsNoTrOrSk_registerIdentity p tr) ih
  · intro p skIdx tr ih
    refine skippedKeySrcLt_of_appendsNoTrOrSk ?_ ih
    unfold DY.Libsignal.PQXDH.registerCorruptIdentity
    exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_guardTrace _ tr) fun _ tr1 =>
      appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_receiveMessage _ tr1) fun _ tr2 =>
      appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_logPQEv _ tr2) fun _ tr3 =>
      appendsNoTrOrSk_logPQEv _ tr3
  · intro b idIdx tr ih
    exact skippedKeySrcLt_of_appendsNoTrOrSk (appendsNoTrOrSk_genSignedPrekey b idIdx tr) ih
  · intro b idIdx tr ih
    exact skippedKeySrcLt_of_appendsNoTrOrSk (appendsNoTrOrSk_genPQPrekey b idIdx tr) ih
  · intro b tr ih
    exact skippedKeySrcLt_of_appendsNoTrOrSk (appendsNoTrOrSk_genOneTimePrekey b tr) ih
  · intro a b idS regB h tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.aliceStart a b idS regB h 0) ih
  · intro b a kh regA mh pqIdx spqrIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.bobStart b a kh regA mh pqIdx spqrIdx 0) ih
  · intro me stIdx cLen pqIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.encrypt me stIdx cLen pqIdx none) ih
  · intro me stIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.encryptAbort me stIdx) ih
  · intro me stIdx msgIdx pqIdx spqrIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.decrypt me stIdx msgIdx pqIdx spqrIdx false) ih
  · intro me stIdx msgIdx skIdx pqIdx spqrIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.decryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx false) ih
  · intro me stIdx k tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.exposeKey me stIdx k) ih
  · intro me stIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.exposeSpqr me stIdx) ih
  · intro skIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.exposeSkipped skIdx) ih
  · intro p stIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.compromiseIK p stIdx) ih
  · intro b stIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.compromiseSPK b stIdx) ih
  · intro b stIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.compromisePQSPK b stIdx) ih
  · intro b stIdx tr ih
    rw [← run_bind_pure_snd _ () tr]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next
      (.compromiseOPK b stIdx) ih
  · intro tr ih
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next .brkDH ih
  · intro tr ih
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next .brkKEM ih
  · intro pkIdx tr ih
    refine skippedKeySrcLt_of_appendsNoTrOrSk ?_ ih
    unfold DY.Libsignal.PQXDH.invertDH
    refine appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_guardTrace _ tr) fun _ tr1 =>
      appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_receiveMessage pkIdx tr1) fun pk tr2 => ?_
    cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
    | none => exact appendsNoTrOrSk_failure tr2
    | some sk => exact appendsNoTrOrSk_sendMessage sk tr2
  · intro pkIdx tr ih
    refine skippedKeySrcLt_of_appendsNoTrOrSk ?_ ih
    unfold DY.Libsignal.PQXDH.invertKEM
    exact appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_guardTrace _ tr) fun _ tr1 =>
      appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_receiveMessage pkIdx tr1) fun pk tr2 =>
      appendsNoTrOrSk_bind _ _ _ (appendsNoTrOrSk_liftErr (DY.PQKem.invertKemPublicKey pk) tr2) fun sk tr3 =>
      appendsNoTrOrSk_sendMessage sk tr3

private theorem mem_availableStatesKeygen_of_getLocalState_snd {ks : KeygenSetup} {ss : List Step}
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceN ks ss)).1 = some st) :
    st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks (runTraceN ks ss) := by
  have hat := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst
  have hlt : stateIdx < (runTraceN ks ss).length :=
    Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat
  have hge : (setupTraceN ks).length ≤ stateIdx := by
    by_contra hlt_s
    have hlt_s' : stateIdx < (setupTraceN ks).length := Nat.lt_of_not_ge hlt_s
    have hle := Symbolic.Proofs.Keygen.SlotEnv.runSteps_le ss (setupTraceN ks)
    have hat0 : ((setupTraceN ks).at? stateIdx : Option TrStE_snd) = some ⟨⟨p, st⟩⟩ := by
      rwa [← at?_of_le_lt_snd (E := TrStE_snd) hle hlt_s']
    have hnone := ((appendsNoTrOrSk_setupTraceN ks).2 stateIdx hlt_s' (by simp [DY.Trace.length_eq_1])).1
    simp only [DY.Trace.at?, hlt_s', ↓reduceDIte, hnone] at hat0
    cases hat0
  unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen
    DY.Libsignal.Composed.Refinement.Keygen.storedStatesN
  refine List.mem_map.mpr ⟨⟨p, st⟩, List.mem_filterMap.mpr ⟨stateIdx, ?_, ?_⟩, rfl⟩
  · unfold DY.Libsignal.Composed.Refinement.newIndices
    rw [List.mem_range'_1]; omega
  · unfold DY.ExecTrace.getLocalStateAt; rw [hat]; rfl

private theorem bobDir_of_send_step_same_keys {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg}
    {c : CliCallKg} {peer : Address} {out : HwBytes}
    {files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {st : PqParty} {x : RecordExtras} {g g' : GhostState HwBytes}
    (hcmd : c.cmd = .send peer)
    (hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c)
    (hP_bob : c.party = ks.bob →
      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob st (t.dirs ks.bob))
    (_hsess : st.session = some (x, g))
    (hdeq' : c.party = ks.bob →
      CryptoVerification.SignalSession.DirReadEquiv
        (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
            (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
            (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
            { st with session := some (x, g') })))
    (_hpub' : c.party = ks.bob →
      ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
        DY.Libsignal.Composed.Refinement.Keygen.scrubDir files path = t.dirs ks.bob path)
    {stB : PqParty}
    (hB' : Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted
      (t.after ks c 0 out files).bobOff stB ((t.after ks c 0 out files).dirs ks.bob)) :
    (∀ kidx, kidx < ks.nB →
      (∃ ky, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      ∃ stB₀, Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted t.bobOff
          stB₀ (t.dirs ks.bob) ∧
        ∃ ky₀, stB₀.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
    (∀ oidx, oidx < ks.nB →
      (∃ sk, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      ∃ stB₀, Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted t.bobOff
          stB₀ (t.dirs ks.bob) ∧
        ∃ sk₀, stB₀.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) := by
  have hbo_after : (t.after ks c 0 out files).bobOff = t.bobOff := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
    have hnm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c := by
      rintro ⟨_, ⟨p', hp'⟩, _, _⟩; rw [hcmd] at hp'; cases hp'
    simp [hnm]
  by_cases hcb : c.party = ks.bob
  · have hboF : t.bobOff = false := by
      cases hb : t.bobOff
      · rfl
      · exact absurd hcb (hbo hb)
    have hP₀ := hP_bob hcb
    have hdeq₀ := hdeq' hcb
    rw [hbo_after, hboF] at hB'
    unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor at hB'
    simp only [Bool.false_eq_true, ↓reduceIte,
      DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb] at hB'
    have hB₀ : Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted t.bobOff
        st (t.dirs ks.bob) := by
      rw [hboF]; unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor
      simp only [Bool.false_eq_true, ↓reduceIte]; exact hP₀
    have hpeer := Symbolic.Proofs.Keygen.PqPartyInvN.validCliAddress_of_peerOfPair hwf ks.bob
    let myB := DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob
    let peerB := DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob
    let st' : PqParty := { st with session := some (x, g') }
    have hdeq_stB_st' : CryptoVerification.SignalSession.DirReadEquiv
        (CryptoVerification.SignalSession.filesOf (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
          realPEParams myB peerB stB))
        (CryptoVerification.SignalSession.filesOf (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
          realPEParams myB peerB st')) :=
      Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans
        (Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_symm hB'.dir_read_equiv) hdeq₀
    obtain ⟨hsigB, hotB, hkotB, hklrB⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hB'
    obtain ⟨hsig0, hot0, hkot0, hklr0⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hP₀
    have hndB := Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs_norm_nodup realPEParams myB hpeer stB
      hsigB hotB hkotB hklrB
    have hnd' := Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs_norm_nodup realPEParams myB hpeer st'
      hsig0 hot0 hkot0 hklr0
    have hregB := regularFileList_encodeDirForAddrs_snd realPEParams myB hpeer stB
    have hreg' := regularFileList_encodeDirForAddrs_snd realPEParams myB hpeer st'
    constructor
    · intro kidx hkidx ⟨ky, hky⟩
      refine ⟨st, hB₀, ?_⟩
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile
          (BitVec.ofNat 32 (kidx + 2))) = ["one-time-kyber-pre-keys", toString (BitVec.ofNat 32 (kidx + 2)).toNat] := by
        simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-kyber-pre-keys") (suf := "")
            (BitVec.ofNat 32 (kidx + 2)).toNat (by decide) (by decide) (by decide) (by decide)
      have hhd : (Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile
          (BitVec.ofNat 32 (kidx + 2)))).head? = some "one-time-kyber-pre-keys" := by rw [hnp]; rfl
      have hmemB : (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)),
          CryptoVerification.SignalSession.kyberRecordBytes (BitVec.ofNat 32 (kidx + 2)) ky) ∈
          Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams myB peerB stB := by
        have hmem_l : (BitVec.ofNat 32 (kidx + 2), some ky) ∈ stB.kyberOneTime :=
          List.mem_of_getElem? hky
        unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨(BitVec.ofNat 32 (kidx + 2), some ky), hmem_l, rfl⟩)
      have hfoB := Symbolic.Swarm.CREF.Cli.filesOf_eq_some_of_mem_nodup hregB hndB hmemB rfl
      have hfo_eq := hdeq_stB_st'.1 _
        (Symbolic.Proofs.Keygen.PqPartyInvN.isPublicPath_false_of_head_ne hhd (by decide))
        (Symbolic.Proofs.Keygen.PqPartyInvN.not_isBaseKeysPath_of_head_ne hhd (by decide))
      have hkot0_e := hP₀.kyberOneTime_entries
      simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, Ne.symm hwf.1, ↓reduceIte] at hkot0_e
      rcases hkot0_e kidx hkidx with hsome0 | hnone0
      · exact ⟨_, hsome0⟩
      · exfalso
        have hmem' : (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)),
            []) ∈ Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams myB peerB st' := by
          have hmem_l : (BitVec.ofNat 32 (kidx + 2), none) ∈ st'.kyberOneTime :=
            List.mem_of_getElem? hnone0
          unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
          simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨(BitVec.ofNat 32 (kidx + 2), none), hmem_l, rfl⟩)
        have hfo' := Symbolic.Swarm.CREF.Cli.filesOf_eq_some_of_mem_nodup hreg' hnd' hmem' rfl
        rw [hfoB, hfo'] at hfo_eq
        exact Symbolic.Proofs.Keygen.PqPartyInvN.kyberRecordBytes_ne_nil _ _ (Option.some.inj hfo_eq)
    · intro oidx hoidx ⟨sk, hsk⟩
      refine ⟨st, hB₀, ?_⟩
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile
          (BitVec.ofNat 32 (oidx + 1))) = ["one-time-pre-keys", toString (BitVec.ofNat 32 (oidx + 1)).toNat] := by
        simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
            (BitVec.ofNat 32 (oidx + 1)).toNat (by decide) (by decide) (by decide) (by decide)
      have hhd : (Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile
          (BitVec.ofNat 32 (oidx + 1)))).head? = some "one-time-pre-keys" := by rw [hnp]; rfl
      have hmemB : (CryptoVerification.SignalSession.oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)),
          CryptoVerification.SignalSession.oneTimeRecordBytes realPEParams.C (BitVec.ofNat 32 (oidx + 1)) sk) ∈
          Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams myB peerB stB := by
        have hmem_l : (BitVec.ofNat 32 (oidx + 1), some sk) ∈ stB.oneTime :=
          List.mem_of_getElem? hsk
        unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨(BitVec.ofNat 32 (oidx + 1), some sk), hmem_l, rfl⟩))
      have hfoB := Symbolic.Swarm.CREF.Cli.filesOf_eq_some_of_mem_nodup hregB hndB hmemB rfl
      have hfo_eq := hdeq_stB_st'.1 _
        (Symbolic.Proofs.Keygen.PqPartyInvN.isPublicPath_false_of_head_ne hhd (by decide))
        (Symbolic.Proofs.Keygen.PqPartyInvN.not_isBaseKeysPath_of_head_ne hhd (by decide))
      have hot0_e := hP₀.oneTime_entries
      simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, Ne.symm hwf.1, ↓reduceIte] at hot0_e
      rcases hot0_e oidx hoidx with hsome0 | hnone0
      · exact ⟨_, hsome0⟩
      · exfalso
        have hmem' : (CryptoVerification.SignalSession.oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)),
            []) ∈ Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams myB peerB st' := by
          have hmem_l : (BitVec.ofNat 32 (oidx + 1), none) ∈ st'.oneTime :=
            List.mem_of_getElem? hnone0
          unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
          simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inr ⟨(BitVec.ofNat 32 (oidx + 1), none), hmem_l, rfl⟩))
        have hfo' := Symbolic.Swarm.CREF.Cli.filesOf_eq_some_of_mem_nodup hreg' hnd' hmem' rfl
        rw [hfoB, hfo'] at hfo_eq
        exact DY.Libsignal.Composed.Refinement.Cli.SDet.oneTimeRecordBytes_ne_nil realPEParams.C
          (BitVec.ofNat 32 (oidx + 1)) sk (Option.some.inj hfo_eq)
  · have hB₀ : Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted t.bobOff
        stB (t.dirs ks.bob) := by
      rw [hbo_after] at hB'
      simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, Ne.symm hcb] using hB'
    exact ⟨fun kidx hkidx h => ⟨stB, hB₀, h⟩, fun oidx hoidx h => ⟨stB, hB₀, h⟩⟩

private theorem stepInvAtKg_of_send_encTr
    {interp : ExternInterpretation} {ks : KeygenSetup}
    (hagree : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks)
    {g : Ghost} {ss₁_pre : List Step} {s : Step}
    {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {wire : HwBytes}
    {files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {st : PqParty} {x : RecordExtras} {g_st : GhostState HwBytes}
    {sc : SenderChain} {remote : IdentityKey} {newPq pqMsg : HwBytes} {salt? : Salt}
    {nextCk : ChainKey} {innerMsg : SignalMessage} {s' : SessionState HwBytes}
    {stateIdx cLen : Nat} {st_m : TRState}
    (hi₁ : Symbolic.Proofs.Keygen.SlotEnv.StepInvAtKg interp ks (realOpaqueSem interp)
      g ss₁_pre t evs accepted)
    (hReach₁ : (runTraceN ks ss₁_pre).Reachable reachability)
    (hs_eq : runTraceN ks (ss₁_pre ++ [s]) = encTr (runTraceN ks ss₁_pre) c.party stateIdx cLen st_m)
    (hcmd : c.cmd = .send peer)
    (hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c)
    (hP_bob : c.party = ks.bob →
      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob st (t.dirs ks.bob))
    (hsess : st.session = some (x, g_st))
    (hdeq_bob : c.party = ks.bob →
      CryptoVerification.SignalSession.DirReadEquiv
        (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
            (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
            (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
            { st with session := some (x, { g_st with session := s' }) })))
    (hpub_bob : c.party = ks.bob →
      ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
        DY.Libsignal.Composed.Refinement.Keygen.scrubDir files path = t.dirs ks.bob path)
    (hsc_eq : g_st.session.senderChain = some sc)
    (hrem_eq : g_st.session.remoteIdentity = some remote)
    (hnextCk : sc.chainKey.nextChainKey realCrypto.F = .ok nextCk)
    (hs'_eq : s' = { g_st.session with
      senderChain := some ({ sc with chainKey := nextCk }), pqRatchetState := newPq })
    (h_ver4 : g_st.session.sessionVersion = 4#32)
    (hts0_x : x.pending.timestamp = 0#64)
    (hrec₀ : t.records ks c.party =
      some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st))
    (hrec₁ : (t.after ks c 0 wire files).records ks c.party =
      some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }))
    (hrec_ne : ∀ q, q ≠ c.party → (t.after ks c 0 wire files).records ks q = t.records ks q)
    (hrec₀_rb : CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st)))
    (hrec₁_rb : CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' } =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
          (Symbolic.Swarm.CREF.Cli.pqSession x { g_st with session := s' })))
    (hrec₀_lt32 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20)
    (hrec₁_lt32 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }).length < 2 ^ 32 - 2 ^ 20)
    (hrec₁_lt62 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }).length < 2 ^ 62)
    (hcanon₀ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st)
      (Symbolic.Swarm.CREF.Cli.pqSession x g_st))
    (hcanon₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' })
      (Symbolic.Swarm.CREF.Cli.pqSession x { g_st with session := s' }))
    (hinScope₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x { g_st with session := s' })⟩)
    (hscope₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x { g_st with session := s' })⟩)
    (hooo₁_pq : SpqrOooBounded newPq)
    (hsent_after : (t.after ks c 0 wire files).sent = t.sent ++ [innerMsg.serialized])
    (hev_ids : Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg
        (evs ++ [.run (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (0, wire)))]) =
      Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs)
    (hst_m : ((DY.PersistentLocalState.getLocalState c.party stateIdx : Traceful TRState).run
      (runTraceN ks ss₁_pre)).1 = some st_m)
    (hcur_m : DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceN ks ss₁_pre) stateIdx = true)
    (hns_m : st_m.ns ≠ u32Max)
    (hspqr_send_cLen : realSpqrModel.send
      (gamma interp (realOpaqueSem interp) g st_m.spqr)
      (gamma interp (realOpaqueSem interp) g (randTerm ((runTraceN ks ss₁_pre).length + 1) cLen)) =
      some (newPq, salt?, pqMsg)) :
    Symbolic.Proofs.Keygen.SlotEnv.StepInvAtKg interp ks (realOpaqueSem interp) g (ss₁_pre ++ [s])
      (t.after ks c 0 wire files)
      (evs ++ [.run (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (0, wire)))])
      accepted := by
  set tr₁ := runTraceN ks ss₁_pre
  set g_st' : GhostState HwBytes := { g_st with session := s' }
  set rec₀ := CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st
  set rec₁ := CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st'
  set rr₀ := Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st)
  set rr₁ := Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st')
  have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by omega
  have hinit_kdf : SpqrInitA2BKdf st_m.spqr :=
    spqrInitA2BKdf_of_getLocalState_reachable hReach₁ hst_m
  have hrc_eq_rr : rr₁.current.receiverChains = rr₀.current.receiverChains := by
    apply sessionToRecordRecPending_receiverChains_eq
    simp only [Symbolic.Swarm.CREF.Cli.pqSession, g_st', hs'_eq]
  have h_rr₀_prev : rr₀.previous = [] := sessionToRecordRecPending_previous _
  have hroles' : Symbolic.Proofs.Keygen.SlotEnv.RoleSnapshotsKg ks (encTr tr₁ c.party stateIdx cLen st_m) :=
    roleSnapshots_encTr_kg hi₁.roles hst_m
  -- Unpack current party's pre-step RecordEntryInvKg
  obtain ⟨hparty_ab, rec_w, st_w, stateIdx_w, hdisj_w, hst_w, hcur_w, hrel_w, hsk_w, hks_w, hrc_w⟩ :=
    hi₁.recInv c.party rec₀ hrec₀
  obtain ⟨hidx_w_eq, hst_w_eq⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles hst_m hst_w hcur_m hcur_w
  subst hidx_w_eq; subst hst_w_eq
  have hnp_rec_w : Symbolic.Swarm.CREF.TR.normPending rec_w = rr₀ := by
    rcases hdisj_w with hrb | ⟨rr', hrb', rfl⟩
    · rw [hrec₀_rb] at hrb
      have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb
      rw [normPending_sessionToRecordRecPending] at hnp
      exact hnp.symm
    · rw [hrec₀_rb] at hrb'
      have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
      rw [normPending_sessionToRecordRecPending] at hnp
      have hprev' : rr'.previous = [] := by
        have := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
        rw [normPending_previous_snd, h_rr₀_prev] at this
        exact this.symm
      have hrr'_eq : ({ rr' with previous := [] } : DY.Libsignal.Rust.RecordRec) = rr' := by
        cases rr'; simp only at hprev'; subst hprev'; rfl
      rw [hrr'_eq]; exact hnp.symm
  have hrel_rr₀ : StateRel interp (realOpaqueSem interp) g st_m rr₀ := by
    rw [← hnp_rec_w]
    exact stateRel_normPending_iff_snd.mpr hrel_w
  have hrc_w_eq : rec_w.current.receiverChains = rr₀.current.receiverChains := by
    rw [← normPending_receiverChains_snd rec_w, hnp_rec_w]
  have hrel₁ : StateRel interp (realOpaqueSem interp) g (encSt st_m cLen tr₁.length) rr₁ := by
    have h := stateRel_encSt_of_send_step hagree hrel_rr₀ hsc_eq hnextCk hinit_kdf hspqr_send_cLen
    have hsess_eq : Symbolic.Swarm.CREF.Cli.pqSession x g_st' =
        { Symbolic.Swarm.CREF.Cli.pqSession x g_st with
          state := { (Symbolic.Swarm.CREF.Cli.pqSession x g_st).state with
            senderChain := some { sc with chainKey := nextCk }
            pqRatchetState := newPq } } := by
      unfold Symbolic.Swarm.CREF.Cli.pqSession
      simp only [g_st', hs'_eq]
    simpa only [rr₁, hsess_eq] using h
  have hks₁ : TRKeyShape interp (realOpaqueSem interp) g (encSt st_m cLen tr₁.length) :=
    Symbolic.Swarm.CREF.SendWire.trKeyShape_encSt hks_w cLen tr₁.length
  refine
    { recInv := ?_
      recCanon := ?_
      pkTrack := ?_
      bobBaseKey := ?_
      nsBound := ?_
      chist := ?_
      roles := ?_ }
  · -- 1. recInv
    rw [hs_eq]
    intro p b hb
    by_cases hpc : p = c.party
    · subst hpc
      rw [hrec₁] at hb; injection hb with hb'; subst hb'
      refine ⟨hparty_ab, rr₁, encSt st_m cLen tr₁.length, tr₁.length + 5,
        Or.inl hrec₁_rb,
        Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m,
        Symbolic.Swarm.CREF.SendWire.isCurrentSnapshot_encTr_new tr₁ c.party stateIdx cLen st_m,
        hrel₁, ?_, hks₁, ?_⟩
      · intro ch hch k hk
        rw [hrc_eq_rr, ← hrc_w_eq] at hch
        obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hnsu, hnru, hgam, hrk, hfind⟩ :=
          hsk_w ch hch k hk
        exact ⟨pk, rIdx, srcIdx, skIdx, seed,
          (eventLoggedAt_encTr_skipped_iff tr₁ c.party stateIdx cLen st_m).mpr hlog,
          by rw [Symbolic.Swarm.CREF.SendWire.skippedKeyUsedB_encTr]; exact hnsu,
          by rw [Symbolic.Swarm.CREF.SendWire.receiverKeyUsedB_encTr]; exact hnru,
          hgam, hrk, hfind⟩
      · rwa [hrc_eq_rr, ← hrc_w_eq]
    · rw [hrec_ne p hpc] at hb
      obtain ⟨hp_ab, rec_p, st_p, idx_p, hdisj_p, hst_p, hcur_p, hrel_p, hsk_p, hks_p, hrc_p⟩ :=
        hi₁.recInv p b hb
      have hat_p := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst_p
      have hidx_p_lt : idx_p < tr₁.length := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat_p
      refine ⟨hp_ab, rec_p, st_p, idx_p, hdisj_p,
        by rw [Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_of_lt tr₁ c.party p stateIdx cLen st_m hidx_p_lt]; exact hst_p,
        Symbolic.Swarm.CREF.SendWire.isCurrentSnapshot_encTr_of_ne tr₁ c.party p stateIdx cLen st_m st_p idx_p hpc hat_p hcur_p,
        hrel_p, ?_, hks_p, hrc_p⟩
      intro ch hch k hk
      obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hnsu, hnru, hgam, hrk, hfind⟩ :=
        hsk_p ch hch k hk
      exact ⟨pk, rIdx, srcIdx, skIdx, seed,
        (eventLoggedAt_encTr_skipped_iff tr₁ c.party stateIdx cLen st_m).mpr hlog,
        by rw [Symbolic.Swarm.CREF.SendWire.skippedKeyUsedB_encTr]; exact hnsu,
        by rw [Symbolic.Swarm.CREF.SendWire.receiverKeyUsedB_encTr]; exact hnru,
        hgam, hrk, hfind⟩
  · -- 2. recCanon
    rw [hs_eq, hev_ids]
    intro p b hb
    by_cases hpc : p = c.party
    · subst hpc
      rw [hrec₁] at hb; injection hb with hb'; subst hb'
      have hrc₀ := hi₁.recCanon c.party rec₀ hrec₀
      cases hpp : g_st.session.pendingPreKey with
      | false =>
        have hpend_none : pendingPreKey tr₁ stateIdx = none := by
          rcases hrc₀ with ⟨_, hpp_tr⟩ | ⟨_, halice⟩ | ⟨rr', hrb', hprev', _⟩
          · exact hpp_tr st_m stateIdx hst_m hcur_m
          · exfalso
            obtain ⟨sess₀, _, _, _, _, _, _, _, _, _, _,
              hcan_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpp_s, _⟩ := halice
            have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
            have hpp_eq := congrArg (fun r => r.current.pendingPreKey) heq_rr
            rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
                pqSession_pendingPreKey_eq, hpp, hpp_s] at hpp_eq
            simp at hpp_eq
          · exfalso
            rw [hrec₀_rb] at hrb'
            have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
            have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
            rw [normPending_previous_snd, normPending_previous_snd, h_rr₀_prev] at hprev_eq
            exact hprev' hprev_eq.symm
        refine Or.inl ⟨fun _ => ?_, fun st_q idx_q hst_q hcur_q => ?_⟩
        · exact ⟨Symbolic.Swarm.CREF.Cli.pqSession x g_st', hcanon₁, hinScope₁, hscope₁,
            by simp only [Symbolic.Swarm.CREF.Cli.pqSession, g_st', hs'_eq, hrem_eq, Option.isSome_some],
            hrec₁_lt62,
            by simp only [pqSession_pendingPreKey_eq, g_st', hs'_eq, hpp, Bool.false_eq_true, ↓reduceIte],
            hrec₁_lt32,
            by simpa only [pqSession_pqRatchetState_eq, g_st', hs'_eq] using hooo₁_pq⟩
        · obtain ⟨hidx_eq, _⟩ := isCurrentSnapshot_unique_of_role_kg hroles' hst_q
            (Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m)
            hcur_q
            (Symbolic.Swarm.CREF.SendWire.isCurrentSnapshot_encTr_new tr₁ c.party stateIdx cLen st_m)
          subst hidx_eq
          exact pendingPreKey_encTr_none hReach₁ hst_m hpend_none
      | true =>
        have hca_and_alice : c.party = ks.alice ∧
            Symbolic.Proofs.Keygen.SlotEnv.AliceInitPendingKg interp ks (realOpaqueSem interp)
              g tr₁ (Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs) rec₀ := by
          rcases hrc₀ with ⟨hsteady, _⟩ | ⟨hca, halice⟩ | ⟨rr', hrb', hprev', _⟩
          · exfalso
            obtain ⟨sess₀, hcan_s, _, _, _, _, hpp_none, _, _⟩ := hsteady hrec₀_lt32
            have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
            have hpp_eq := congrArg (fun r => r.current.pendingPreKey) heq_rr
            rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
                pqSession_pendingPreKey_eq, hpp, hpp_none] at hpp_eq
            simp at hpp_eq
          · exact ⟨hca, halice⟩
          · exfalso
            rw [hrec₀_rb] at hrb'
            have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
            have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
            rw [normPending_previous_snd, normPending_previous_snd, h_rr₀_prev] at hprev_eq
            exact hprev' hprev_eq.symm
        obtain ⟨hca, halice⟩ := hca_and_alice
        obtain ⟨sess₀, _, _, items₀, kpk₀, st_a, stateIdx_a, ekIdx, ctIdx, ek, ct,
          hcan_s, _, _, hst_a, hcur_a, hinit_a, hpeer_a, hek_sent, hct_sent, hppk_a, hids_eq,
          hreg_s, _, _, _, _, _, _, _, _, _, hpp_s, hts0_s, hbk_s, hkpk_s, hct_s, _,
          recR₀, hrecR₀_rb, _, _, hmk_nil₀, hnd_rc₀⟩ := halice
        obtain ⟨hidx_a, hst_a_eq⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles
          (hca ▸ hst_m) hst_a hcur_m hcur_a
        subst hidx_a; subst hst_a_eq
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
            rw [hxk] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rw [encPendingKyber_inj_snd h.1]
        have hreg_eq : x.localRegistrationId = keygenRegId ks.coinsA := by
          have h := congrArg (fun r => r.current.localRegistrationId) heq_rr
          unfold rr₀ Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
            Symbolic.Swarm.CREF.Cli.pqSession at h
          exact h.trans hreg_s
        have hrc_recR₀ : rr₁.current.receiverChains = recR₀.current.receiverChains := by
          rw [hrc_eq_rr]
          have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective (hrec₀_rb.symm.trans hrecR₀_rb)
          have hnp0 : Symbolic.Swarm.CREF.TR.normPending rr₀ = rr₀ := normPending_sessionToRecordRecPending _
          rw [hnp0] at hnp
          have hrc := congrArg (fun r => r.current.receiverChains) hnp
          rwa [normPending_receiverChains_snd] at hrc
        obtain ⟨hpq_1, hidx_1, hck_1, hrk_1, hpctr_1, hloc_1, hrem_1⟩ :=
          stateRel_extract_rr_snd (sc := { sc with chainKey := nextCk }) hrel₁ hks₁
            (by simp only [g_st', hs'_eq])
            (by simp only [g_st', hs'_eq]; exact hrem_eq)
        refine Or.inr (Or.inl ⟨hca,
          Symbolic.Swarm.CREF.Cli.pqSession x g_st', { sc with chainKey := nextCk }, remote,
          items₀, kpk₀, encSt st_m cLen tr₁.length, tr₁.length + 5, ekIdx, ctIdx, ek, ct,
          hcanon₁, hinScope₁, hscope₁,
          by rw [← hca]; exact Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m,
          Symbolic.Swarm.CREF.SendWire.isCurrentSnapshot_encTr_new tr₁ c.party stateIdx cLen st_m,
          hinit_a, hpeer_a,
          getMessageSentAt_of_le_snd (encTr_le_self tr₁ c.party stateIdx cLen st_m) hek_sent,
          getMessageSentAt_of_le_snd (encTr_le_self tr₁ c.party stateIdx cLen st_m) hct_sent,
          pendingPreKey_encTr_some hReach₁ hst_m hcur_m hppk_a,
          hids_eq, hreg_eq,
          by simpa only [Symbolic.Swarm.CREF.Cli.pqSession, g_st', hs'_eq] using h_ver4,
          hpctr_1, hloc_1,
          by simpa only [Symbolic.Swarm.CREF.Cli.pqSession, g_st', hs'_eq] using hrem_eq,
          hrem_1,
          by simp only [Symbolic.Swarm.CREF.Cli.pqSession, g_st', hs'_eq],
          hrk_1, hck_1, hidx_1,
          by simp only [pqSession_pendingPreKey_eq, g_st', hs'_eq, hpp, ↓reduceIte, hpp_eq],
          hts0_s, hbk_s,
          by simp only [pqSession_pendingKyberPreKey_eq, g_st', hs'_eq, hpp, ↓reduceIte, hxk_eq],
          hct_s, hpq_1.symm,
          rr₁, hrec₁_rb, hrel₁, hks₁,
          by rw [hrc_recR₀]; exact hmk_nil₀,
          by rw [hrc_recR₀]; exact hnd_rc₀⟩)
    · rw [hrec_ne p hpc] at hb
      rcases hi₁.recCanon p b hb with ⟨hsteady, hpp_tr⟩ | ⟨hpa, halice⟩ | hquar
      · refine Or.inl ⟨hsteady, fun st_q idx_q hst_q hcur_q => ?_⟩
        have hlt_q := lt_of_getLocalState_encTr_ne_snd hpc hst_q
        rw [Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_of_lt tr₁ c.party p stateIdx cLen st_m hlt_q] at hst_q
        have hcur_q0 := isCurrentSnapshot_of_le_encTr_snd hlt_q hcur_q
        exact pendingPreKey_encTr_of_lt_none hReach₁ hst_q (hpp_tr st_q idx_q hst_q hcur_q0)
      · obtain ⟨sess₀, sc₀, remote₀, items₀, kpk₀, st_a, idx_a, ekIdx, ctIdx, ek, ct,
          h1, h2, h3, hst_a, hcur_a, hinit_a, hpeer_a, hek_sent, hct_sent, hppk_a, rest⟩ := halice
        have hat_a := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst_a
        have hlt_a : idx_a < tr₁.length := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat_a
        have hca_ne : ks.alice ≠ c.party := hpa ▸ hpc
        exact Or.inr (Or.inl ⟨hpa, sess₀, sc₀, remote₀, items₀, kpk₀, st_a, idx_a, ekIdx, ctIdx, ek, ct,
          h1, h2, h3,
          by rw [Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_of_lt tr₁ c.party ks.alice stateIdx cLen st_m hlt_a]; exact hst_a,
          Symbolic.Swarm.CREF.SendWire.isCurrentSnapshot_encTr_of_ne tr₁ c.party ks.alice stateIdx cLen st_m st_a idx_a hca_ne hat_a hcur_a,
          hinit_a, hpeer_a,
          getMessageSentAt_of_le_snd (encTr_le_self tr₁ c.party stateIdx cLen st_m) hek_sent,
          getMessageSentAt_of_le_snd (encTr_le_self tr₁ c.party stateIdx cLen st_m) hct_sent,
          pendingPreKey_encTr_of_lt_some hReach₁ hppk_a, rest⟩)
      · exact Or.inr (Or.inr hquar)
  · -- 3. pkTrack
    rw [hs_eq]
    refine
      { lr_baseKeys_iff := fun bk => by
          rw [bobDoneLrBaseKeysKg_encTr]
          exact hi₁.pkTrack.lr_baseKeys_iff bk
        ot_kyber_fresh_of_unused := fun stB hB' kidx hkidx hky => by
          rw [bobDonePqPksKg_encTr]
          obtain ⟨stB₀, hB₀, hky₀⟩ := (bobDir_of_send_step_same_keys hwf hcmd hbo hP_bob hsess
            hdeq_bob hpub_bob hB').1 kidx hkidx hky
          exact hi₁.pkTrack.ot_kyber_fresh_of_unused stB₀ hB₀ kidx hkidx hky₀
        bob_opk_unused_of_present := fun stB hB' oidx hoidx hsk => by
          rw [opkUsedB_encTr]
          obtain ⟨stB₀, hB₀, hsk₀⟩ := (bobDir_of_send_step_same_keys hwf hcmd hbo hP_bob hsess
            hdeq_bob hpub_bob hB').2 oidx hoidx hsk
          exact hi₁.pkTrack.bob_opk_unused_of_present stB₀ hB₀ oidx hoidx hsk₀
        alice_opk_unused := fun opk => by
          rw [opkUsedB_encTr]
          exact hi₁.pkTrack.alice_opk_unused opk }
  · -- 4. bobBaseKey
    rw [hs_eq]
    intro rr hrr idx_b st_b hst_b hcur_b
    by_cases hcb : c.party = ks.bob
    · rw [← hcb, hrec₁, hrec₁_rb] at hrr
      have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective (Option.some.inj hrr)
      have habk : rr.current.aliceBaseKey = rr₀.current.aliceBaseKey := by
        have h := congrArg (fun r => r.current.aliceBaseKey) hnp
        rw [normPending_aliceBaseKey_snd, normPending_aliceBaseKey_snd] at h
        rw [← h]
        simp only [rr₀, rr₁, sessionToRecordRecPending_aliceBaseKey, pqSession_aliceBaseKey_eq]
      have hst_b' : ((DY.PersistentLocalState.getLocalState c.party idx_b : Traceful TRState).run
          (encTr tr₁ c.party stateIdx cLen st_m)).1 = some st_b := by
        rw [← hcb] at hst_b; exact hst_b
      obtain ⟨hidx_eq, _⟩ := isCurrentSnapshot_unique_of_role_kg hroles'
        hst_b'
        (Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m)
        hcur_b
        (Symbolic.Swarm.CREF.SendWire.isCurrentSnapshot_encTr_new tr₁ c.party stateIdx cLen st_m)
      subst hidx_eq
      have hat_m := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst_m
      rw [sessionBaseKeys_encTr_new tr₁ c.party stateIdx cLen st_m hat_m, habk]
      exact hi₁.bobBaseKey rr₀ (by rw [← hcb, hrec₀, hrec₀_rb]) stateIdx st_m (hcb ▸ hst_m) hcur_m
    · rw [hrec_ne ks.bob (Ne.symm hcb)] at hrr
      have hlt_b := lt_of_getLocalState_encTr_ne_snd (Ne.symm hcb) hst_b
      rw [Symbolic.Swarm.CREF.SendWire.getLocalState_fst_encTr_of_lt tr₁ c.party ks.bob stateIdx cLen st_m hlt_b] at hst_b
      have hcur_b0 := isCurrentSnapshot_of_le_encTr_snd hlt_b hcur_b
      rw [sessionBaseKeys_encTr_of_lt tr₁ c.party stateIdx cLen st_m hlt_b]
      exact hi₁.bobBaseKey rr hrr idx_b st_b hst_b hcur_b0
  · -- 5. nsBound
    rw [hs_eq, hsent_after]
    exact trNsBound_encTr_kg hi₁.nsBound hst_m hns_m
  · -- 6. chist
    rw [hs_eq]
    have hle_setup : (setupTraceN ks).length ≤ tr₁.length :=
      DY.Trace.length_le _ _ (Symbolic.Proofs.Keygen.SlotEnv.runSteps_le ss₁_pre (setupTraceN ks))
    have hmem_stm : st_m ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks tr₁ :=
      mem_availableStatesKeygen_of_getLocalState_snd hst_m
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st_q hmem ch hch
      rcases availableStatesKeygen_encTr_mem hle_setup hmem with h1 | rfl
      · exact hi₁.chist.1 st_q h1 ch hch
      · exact hi₁.chist.1 st_m hmem_stm ch hch
    · intro st_q hmem ch hch
      rcases availableStatesKeygen_encTr_mem hle_setup hmem with h1 | rfl
      · exact hi₁.chist.2.1 st_q h1 ch hch
      · exact hi₁.chist.2.1 st_m hmem_stm ch hch
    · intro s0 pk n seed rIdx src i p₀ st₀ c₀ hlog hat hrc ch hch
      have hlog0 := (eventLoggedAt_encTr_skipped_iff tr₁ c.party stateIdx cLen st_m).mp hlog
      have hsrc_lt : src < tr₁.length :=
        skippedKeySrcLt_of_reachable_snd hReach₁ s0 pk n seed rIdx src i hlog0
      rw [Symbolic.Swarm.CREF.SendWire.at?_encTr_of_lt tr₁ c.party stateIdx cLen st_m hsrc_lt] at hat
      exact hi₁.chist.2.2.1 s0 pk n seed rIdx src i p₀ st₀ c₀ hlog0 hat hrc ch hch
    · intro st_q hmem
      rcases availableStatesKeygen_encTr_mem hle_setup hmem with h1 | rfl
      · exact hi₁.chist.2.2.2 st_q h1
      · exact hi₁.chist.2.2.2 st_m hmem_stm
  · -- 7. roles
    rw [hs_eq]
    exact hroles'

section GammaAgreeRev

unseal DY.Bytes

private theorem isFreshSendWire_eq_false_of_memoStampsLt_snd
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat)
    (x : DY.TrWire.TrWireMsg.SubF DY.Bytes)
    (h : Symbolic.Swarm.CREF.TR.FreshSigma.MemoStampsLt ts
      (DY.Libsignal.Composed.Refinement.concretizeTrWire g x
        (fun y _ => DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g) y))) :
    isFreshSendWire ts x.pack = false := by
  cases htrue' : isFreshSendWire ts x.pack with
  | false => rfl
  | true =>
    unfold isFreshSendWire at htrue'
    rw [DY.BytesView.view_pack] at htrue'
    dsimp only at htrue'
    split at htrue'
    · next e he =>
      split at htrue'
      · next r hr =>
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htrue'
        obtain ⟨hts_eq, hsz_eq⟩ := htrue'
        rcases x with ⟨v, rk, c, pc, ct, pq, ev⟩
        dsimp only [DY.Libsignal.Composed.Refinement.concretizeTrWire] at he h
        have hct : Symbolic.Swarm.CREF.TR.FreshSigma.MemoStampsLt ts
            (DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g) ct) :=
          Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem h (by simp)
        have hpv_e := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
        rw [he] at hpv_e
        rw [← hpv_e, DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym i)
          (DY.Libsignal.Composed.Refinement.concretizeAll i S g)] at hct
        rcases e with ⟨k, iv, msg⟩
        dsimp only [DY.Libsignal.Composed.Refinement.concretizeSym] at hr hct
        have hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.MemoStampsLt ts
            (DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g) msg) :=
          Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem hct (by simp)
        have hpv_r := DY.Bytes.pack_view? DY.Random.Random msg
        rw [hr] at hpv_r
        rw [← hpv_r, DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom g)
          (DY.Libsignal.Composed.Refinement.concretizeAll i S g)] at hmsg
        dsimp only [DY.Libsignal.Composed.Refinement.concretizeRandom] at hmsg
        have hsz0 : r.size ≠ 0 := by omega
        simp only [hsz0, ↓reduceIte] at hmsg
        have hlt : r.timestamp < ts :=
          hmsg r.pack r.pack (g.σ r.timestamp r.size) r (List.mem_cons_self ..)
            (DY.BytesView.view_pack r)
        omega
      · cases htrue'
    · cases htrue'

private theorem gTrWire0_agree_snd
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) (ts : Nat)
    (haddr : ∀ w, isFreshSendWire ts w = false → g₂.addr w = g₁.addr w)
    (rec2 : DY.Bytes → DY.Libsignal.Composed.Refinement.ConcretizedTerm) :
    DY.Bytes.PartialProof2
      (DY.Libsignal.Composed.Refinement.concretizeTrWire g₁)
      (DY.Libsignal.Composed.Refinement.concretizeTrWire g₂)
      (DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁))
      rec2 (Symbolic.Swarm.CREF.TR.FreshSigma.MemoRel ts) := by
  intro x ih h
  have hfalse := isFreshSendWire_eq_false_of_memoStampsLt_snd i S g₁ ts x h
  rcases x with ⟨v, rk, c, pc, ct, pq, ev⟩
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeTrWire,
    Symbolic.Swarm.CREF.TR.FreshSigma.MemoRel] at h hfalse ⊢
  have hrk : rec2 rk = DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁) rk :=
    ih rk (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
      (Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem h (by simp))
  have hct : rec2 ct = DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁) ct :=
    ih ct (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
      (Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem h (by simp))
  have hpq : rec2 pq = DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁) pq :=
    ih pq (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
      (Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem h (by simp))
  rw [hrk, hct, hpq, haddr _ hfalse]

private theorem allFuns_agree_snd
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) (ts : Nat)
    (hσ : ∀ j n, j < ts → g₂.σ j n = g₁.σ j n)
    (haddr : ∀ w, isFreshSendWire ts w = false → g₂.addr w = g₁.addr w)
    (rec2 : DY.Bytes → DY.Libsignal.Composed.Refinement.ConcretizedTerm) (id : Fin 12) :
    DY.Bytes.PartialProof2
      (DY.Libsignal.Composed.Refinement.allFuns i S g₁ id)
      (DY.Libsignal.Composed.Refinement.allFuns i S g₂ id)
      (DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁))
      rec2 (Symbolic.Swarm.CREF.TR.FreshSigma.MemoRel ts) := by
  let rec1 := DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁)
  match id with
  | ⟨0, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns, DY.Libsignal.Composed.SubF.internal]
    intro x _ h
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeRandom,
      Symbolic.Swarm.CREF.TR.FreshSigma.MemoRel] at h ⊢
    split
    · rfl
    · next hsz =>
      simp only [hsz, ↓reduceIte] at h
      have hlt := h x.pack x.pack (g₁.σ x.timestamp x.size) x (List.mem_cons_self ..)
        (DY.BytesView.view_pack x)
      rw [hσ x.timestamp x.size hlt]
  | ⟨1, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩ _ _ _; rfl
  | ⟨2, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gConcat0_pp2 ts rec1 rec2
  | ⟨3, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro id2
    match id2 with
    | ⟨0, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gDhPk_pp2 i ts rec1 rec2
    | ⟨1, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gDh_pp2 i ts rec1 rec2
  | ⟨4, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gKdf0_pp2 i ts rec1 rec2
  | ⟨5, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gSym0_pp2 i ts rec1 rec2
  | ⟨6, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gTrunc0_pp2 ts rec1 rec2
  | ⟨7, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gVariant0_pp2 ts rec1 rec2
  | ⟨8, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro id2
    match id2 with
    | ⟨0, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gKemPk_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gKemEncap_pp2 i ts rec1 rec2
    | ⟨2, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gKemSS_pp2 i S ts rec1 rec2
    | ⟨3, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gKemRej_pp2 S ts rec1 rec2
  | ⟨9, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro id2
    match id2 with
    | ⟨0, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gVk_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSign_pp2 S ts rec1 rec2
  | ⟨10, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro id2
    match id2 with
    | ⟨0, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrInit_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendState_pp2 S ts rec1 rec2
    | ⟨2, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendKey_pp2 S ts rec1 rec2
    | ⟨3, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendMsg_pp2 S ts rec1 rec2
    | ⟨4, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrRecvState_pp2 S ts rec1 rec2
    | ⟨5, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrRecvKey_pp2 S ts rec1 rec2
    | ⟨6, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrChainKey_pp2 S ts rec1 rec2
  | ⟨11, _⟩ =>
    dsimp only [DY.Libsignal.Composed.Refinement.allFuns]
    apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact gTrWire0_agree_snd i S g₁ g₂ ts haddr rec2

private theorem gammaAgreeLt_of_agree_snd
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) (ts : Nat)
    (hσ : ∀ j n, j < ts → g₂.σ j n = g₁.σ j n)
    (haddr : ∀ w, isFreshSendWire ts w = false → g₂.addr w = g₁.addr w) :
    GammaAgreeLt i S g₁ g₂ ts := by
  have hpf : DY.Bytes.Proof2
      (DY.Libsignal.Composed.Refinement.concretizeAll i S g₁)
      (DY.Libsignal.Composed.Refinement.concretizeAll i S g₂)
      (Symbolic.Swarm.CREF.TR.FreshSigma.MemoRel ts) :=
    DY.Bytes.PartialProof2.combine (allFuns_agree_snd i S g₁ g₂ ts hσ haddr _)
  exact hpf.prove

end GammaAgreeRev

private theorem runSteps_reachable_snd : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → DY.Libsignal.Composed.Refinement.StepsWF ss tr →
    (runSteps ss tr).Reachable reachability
  | [], _, htr, _ => htr
  | s :: ss, _, htr, ⟨hpre, _, hrest⟩ =>
    runSteps_reachable_snd ss (DY.Trace.Reachable.Step s.toInput hpre htr) hrest

private theorem send_step_witness
    {Rel : CryptoVerification.SignalSession.Inputs →
      Option CryptoVerification.SignalSession.Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hagree : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks)
    {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes}
    (hInv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {wire : HwBytes}
    {st : PqParty} {x : RecordExtras} {g_st : GhostState HwBytes}
    {sc : SenderChain} {remote : IdentityKey} {newPq pqMsg : HwBytes} {salt? : Salt}
    {innerMsg : SignalMessage}
    (hcmd : c.cmd = .send peer)
    (hcoins_len : c.coins.length = 64)
    (hsent_lt : t.sent.length < 2 ^ 32 - 1)
    (hP : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party))
    (hsess : st.session = some (x, g_st))
    (hsc_eq : g_st.session.senderChain = some sc)
    (hrem_eq : g_st.session.remoteIdentity = some remote)
    (hspqr_send : realSpqrModel.send g_st.session.pqRatchetState c.coins = some (newPq, salt?, pqMsg))
    (hinner_eq : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec
      (BitVec.ofNat 8 g_st.session.version.toNat)
      ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
      (g_st.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party))
      sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
      (aesCbcEncrypt realCrypto.E
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
      g_st.session.localIdentity remote pqMsg)
    (hwire_eq : wire = (if g_st.session.pendingPreKey then wirePrekey :: firstMessageBody x g_st.session innerMsg
      else wireWhisper :: innerMsg.serialized))
    (hrec₀ : t.records ks c.party =
      some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st))
    (hrec₀_rb : CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st)))
    (hcanon₀ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st)
      (Symbolic.Swarm.CREF.Cli.pqSession x g_st))
    (hrec₀_lt32 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20)
    (hinner_lt : innerMsg.serialized.length < 2 ^ 64)
    (h_ver4 : g_st.session.sessionVersion = 4#32)
    (hts0_x : x.pending.timestamp = 0#64)
    (hkyb_len : ∀ k, x.kyber = some k → k.ciphertext.length = 1569)
    (h_pending_case : g_st.session.pendingPreKey = true →
      c.party = ks.alice ∧ ∃ kpk, x.kyber = some kpk)
    (hloc_ik_of_alice : c.party = ks.alice →
      g_st.session.localIdentity.serialize = ecKey (pubBytes interp (keygenIkSec ks.coinsA))) :
    let ev := DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (0, wire))
    ∃ g ss vis,
      DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
        ks kb (realOpaqueSem interp) g ss vis (evs ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
        g ss (evs ++ [.run ev]) := by
  dsimp only
  set ev : RunEvent := DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (0, wire))
  have hev_party : ev.party = c.party := rfl
  have hev_cmd : ev.cmd = .send peer := hcmd
  have hev_input : ev.input = c.stdin := by
    unfold ev DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg
      DY.Libsignal.Composed.Refinement.Keygen.runInputKg
    rw [hcmd]
  have hev_coins : ev.coins = c.coins := rfl
  have hev_exit : ev.exit = some (0, wire) := rfl
  set rec₀ := CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st
  set rr₀ := Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st)
  have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by omega
  have h_rr₀_prev : rr₀.previous = [] := sessionToRecordRecPending_previous _
  obtain ⟨g₀, ss₀, vis₀, hE₀, hnrc₀⟩ := hInv.witness
  have hi₀ := hInv.clean g₀ ss₀ vis₀ hE₀ hnrc₀
  set tr₀ := runTraceN ks ss₀
  have hReach₀ : tr₀.Reachable reachability :=
    Symbolic.Proofs.Keygen.SlotEnv.modelRunWFN_reachable hE₀.2.2.2.1
  have htr₀_lt : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp
      (realOpaqueSem interp) g₀ tr₀.length tr₀ :=
    Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp
      (realOpaqueSem interp) g₀ tr₀.length hReach₀ (Nat.le_refl _)
  have hvis₀_lt : ∀ v ∈ vis₀, VisStampsLt interp (realOpaqueSem interp) g₀ tr₀.length v :=
    visStampsLt_of_matchesEventsAtKeygen hE₀.2.2.2.2 hE₀.2.2.2.1.2.1 hE₀.2.2.2.1.2.2.1
      (Nat.le_refl _) htr₀_lt
  have hsetup_lt : ∀ p ∈ setupRandomsAtN ks, p.1 < tr₀.length := by
    intro p hp
    unfold setupRandomsAtN at hp
    rw [List.mem_filterMap] at hp
    obtain ⟨idx, hidx_mem, hidx_eq⟩ := hp
    unfold DY.Libsignal.Composed.Refinement.newIndices at hidx_mem
    rw [List.mem_range'_1] at hidx_mem
    rcases h : ((setupTraceN ks).at? idx : Option DY.Random.ExecEntryT) with _ | e
    · rw [h] at hidx_eq; cases hidx_eq
    · rw [h] at hidx_eq
      have hpair := Option.some.inj hidx_eq
      have hle_len : (setupTraceN ks).length ≤ tr₀.length :=
        DY.Trace.length_le _ _ (Symbolic.Proofs.Keygen.SlotEnv.runSteps_le ss₀ (setupTraceN ks))
      have : p.1 = idx := congrArg Prod.fst hpair.symm
      omega
  obtain ⟨_, rec_w, st_m, stateIdx, hrec_disj, hst_m, hcur_m, hrel_w, _, hks_m, _⟩ :=
    hi₀.recInv c.party rec₀ hrec₀
  have hnp_rec_w : Symbolic.Swarm.CREF.TR.normPending rec_w = rr₀ := by
    rcases hrec_disj with hrb | ⟨rr', hrb', rfl⟩
    · rw [hrec₀_rb] at hrb
      have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb
      rw [show Symbolic.Swarm.CREF.TR.normPending rr₀ = rr₀ from normPending_sessionToRecordRecPending _] at hnp
      exact hnp.symm
    · rw [hrec₀_rb] at hrb'
      have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
      rw [show Symbolic.Swarm.CREF.TR.normPending rr₀ = rr₀ from normPending_sessionToRecordRecPending _] at hnp
      have hprev' : rr'.previous = [] := by
        have := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
        rw [normPending_previous_snd, h_rr₀_prev] at this
        exact this.symm
      have hrr'_eq : ({ rr' with previous := [] } : DY.Libsignal.Rust.RecordRec) = rr' := by
        cases rr'; simp only at hprev'; subst hprev'; rfl
      rw [hrr'_eq]; exact hnp.symm
  have hrel_m : StateRel interp (realOpaqueSem interp) g₀ st_m rr₀ := by
    rw [← hnp_rec_w]
    exact stateRel_normPending_iff_snd.mpr hrel_w
  have hns_ne : st_m.ns ≠ u32Max := by
    have hle := hi₀.nsBound c.party stateIdx st_m hst_m
    intro hmax
    have h1 : st_m.ns.toNat = 4294967295 := by rw [hmax]; rfl
    omega
  have hinit_kdf : SpqrInitA2BKdf st_m.spqr :=
    spqrInitA2BKdf_of_getLocalState_reachable hReach₀ hst_m
  have hst_m_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StateStampsLt interp
      (realOpaqueSem interp) g₀ tr₀.length st_m :=
    Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr₀_lt
      (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst_m)
  obtain ⟨hspqr_gam₀, hidx_eq, hck_eq₀, hrk_eq₀, hpctr_eq, hloc_eq₀, hrem_ser₀⟩ :=
    stateRel_extract_rr_snd hrel_m hks_m hsc_eq hrem_eq
  let drawSz := realSendDrawSize g_st.session.pqRatchetState
  let usedCoins := realSendCoins g_st.session.pqRatchetState c.coins
  have hdraw_le : drawSz ≤ 64 := realSendDrawSize_le_64 _
  have hused_len : usedCoins.length = drawSz := by
    unfold usedCoins realSendCoins drawSz
    rw [List.length_take]; omega
  have hused_pref : usedCoins <+: c.coins := List.take_prefix _ _
  have hdraw_cases : usedCoins.length = 0 ∨ usedCoins.length = 32 ∨ usedCoins.length = 64 := by
    rw [hused_len]
    exact realSendDrawSize_cases g_st.session.pqRatchetState
  have hspqr_used : realSpqrModel.send g_st.session.pqRatchetState usedCoins =
      some (newPq, salt?, pqMsg) := by
    unfold usedCoins realSendCoins
    rw [realSpqr_send_take_of_ge_drawSize g_st.session.pqRatchetState c.coins (Nat.le_refl _) (by omega)]
    exact hspqr_send
  have hrc₀ := hi₀.recCanon c.party rec₀ hrec₀
  cases hpp : g_st.session.pendingPreKey with
  | false =>
    have hpend_none : pendingPreKey tr₀ stateIdx = none := by
      rcases hrc₀ with ⟨_, hpp_tr⟩ | ⟨_, halice⟩ | ⟨rr', hrb', hprev', _⟩
      · exact hpp_tr st_m stateIdx hst_m hcur_m
      · exfalso
        obtain ⟨sess₀, _, _, _, _, _, _, _, _, _, _,
          hcan_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpp_s, _⟩ := halice
        have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
        have hpp_eq := congrArg (fun r => r.current.pendingPreKey) heq_rr
        rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
            pqSession_pendingPreKey_eq, hpp, hpp_s] at hpp_eq
        simp at hpp_eq
      · exfalso
        rw [hrec₀_rb] at hrb'
        have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
        have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
        rw [normPending_previous_snd, normPending_previous_snd, h_rr₀_prev] at hprev_eq
        exact hprev' hprev_eq.symm
    let g' := sendGhost g₀ tr₀.length c.stdin usedCoins
    let s_step : Step := .messageEncrypt c.party stateIdx usedCoins.length (tr₀.length + 2)
    let v_new : List VisEntry :=
      ⟨.pt, [randTerm tr₀.length 32], .single, none⟩ ::
        ((if usedCoins.length = 0 then []
          else [⟨.rng, [randTerm (tr₀.length + 1) usedCoins.length], .single, none⟩]) ++
         [⟨.send, [encMsg st_m usedCoins.length tr₀.length], .whisper, none⟩])
    have hga := gammaAgreeLt_sendGhost interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins
    have hg_spqr : gamma interp (realOpaqueSem interp) g' st_m.spqr = g_st.session.pqRatchetState := by
      rw [gamma_sendGhost_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins _ hst_m_lt.2.2.2.2.2.1, hspqr_gam₀]
    have hg_ck : keyToBytes32 sc.chainKey.key = gamma interp (realOpaqueSem interp) g' st_m.cks := by
      rw [gamma_sendGhost_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins _ hst_m_lt.2.2.2.2.1, hck_eq₀]
    have hg_rk : sc.ratchetKey.publicKey.bytes.toList =
        gamma interp (realOpaqueSem interp) g' (DY.DiffieHellman.dhPk st_m.dhs) := by
      rw [gamma_sendGhost_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins _
        (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_dhPk hst_m_lt.2.2.2.1), hrk_eq₀]
    have hg_loc : g_st.session.localIdentity.serialize = gamma interp (realOpaqueSem interp) g' st_m.myIk := by
      rw [gamma_sendGhost_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins _ hst_m_lt.1, hloc_eq₀]
    have hg_rem : remote.serialize = gamma interp (realOpaqueSem interp) g' st_m.peerIk := by
      rw [gamma_sendGhost_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins _ hst_m_lt.2.1, hrem_ser₀]
    have hsendAddrs_none : g_st.session.encryptAddresses
        ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party) = none := by
      unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses
      simp [hpp]
    have hinner_w : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec 4#8
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey none
        sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
        (aesCbcEncrypt realCrypto.E
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
        g_st.session.localIdentity remote pqMsg := by
      rw [hinner_eq, hsendAddrs_none]
      have hv : g_st.session.version = 4#32 := by
        simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
      rw [hv]; rfl
    have hmsg_eq : innerMsg.serialized =
        gamma interp (realOpaqueSem interp) g' (encMsg st_m usedCoins.length tr₀.length) := by
      have h := innerMsg_serialized_eq_gamma_encMsg_real interp hagree g' tr₀.length c.stdin usedCoins
        st_m sc g_st.session.localIdentity remote g_st.session.previousCounter none newPq pqMsg salt?
        hinit_kdf
        (gamma_sendGhost_pt interp _ g₀ tr₀.length c.stdin usedCoins)
        (gamma_sendGhost_coins_all_kg interp _ g₀ tr₀.length c.stdin usedCoins)
        (sendGhost_addr_encWire g₀ st_m usedCoins.length tr₀.length c.stdin usedCoins)
        (fun _ h => by cases h)
        (by rw [hg_spqr]; exact hspqr_used)
        hidx_eq hpctr_eq hg_ck hg_rk hg_loc hg_rem (by dsimp only; rwa [← hinner_w])
      simpa only [← hinner_w] using h.2.2
    have hout_w : wire = wireWhisperTag ::
        gamma interp (realOpaqueSem interp) g' (encMsg st_m usedCoins.length tr₀.length) := by
      rw [hwire_eq]; simp only [hpp, Bool.false_eq_true, ↓reduceIte]; rw [← hmsg_eq]; rfl
    have hrm_new : RunMatchesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' tr₀ s_step ev v_new
        (Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs)
        (DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg ks evs) :=
      runMatchesKeygen_messageEncrypt_whisper hev_party hev_cmd hev_exit hout_w
        (by rw [hev_input]; exact gamma_sendGhost_pt interp _ g₀ tr₀.length c.stdin usedCoins)
        (by rw [hev_coins]; exact hused_pref)
        (fun hc => gamma_sendGhost_coins interp _ g₀ tr₀.length c.stdin usedCoins hc)
        hst_m hns_ne hpend_none
    have hme_g' : MatchesEventsAtKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' none none (setupTraceN ks) ss₀ evs vis₀ :=
      matchesEventsAtKeygen_congr_of_stampsLt hga htr₀_lt hvis₀_lt hE₀.2.2.2.2
    have hme_ext : MatchesEventsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' (setupTraceN ks) (ss₀ ++ [s_step]) (evs ++ [.run ev]) (vis₀ ++ v_new) := by
      simpa [List.nil_append] using
        Symbolic.Proofs.Keygen.SlotEnv.matchesEventsAtKeygen_snoc_run1 (pre := [])
          (fun _ h => nomatch h) hme_g' hrm_new
    have hwf_ext : ModelRunWFN ks (ss₀ ++ [s_step]) :=
      modelRunWFN_snoc_messageEncrypt hE₀.2.2.2.1 hdraw_cases hcur_m
    have hgw_ext : GhostWFKeygen ks g' (vis₀ ++ v_new) :=
      ghostWFKeygen_sendGhost hE₀.2.2.1
        (fun v hv i n hn hmem => lt_of_stampsLt_randTerm_kg hn ((hvis₀_lt v hv).1 _ hmem))
        (vis_nf_of_visStampsLt_kg hvis₀_lt)
        (fun pm hpm => parseTrSignalMsg_encMsg_wire st_m usedCoins.length tr₀.length hpm)
    have hgs_ext : GhostAndSemMatchKeygenSetup interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' :=
      ghostAndSemMatchKeygenSetup_sendGhost hE₀.2.1 hsetup_lt
    have hga_rev : GammaAgreeLt interp (realOpaqueSem interp) g' g₀ tr₀.length :=
      gammaAgreeLt_of_agree_snd interp (realOpaqueSem interp) g' g₀ tr₀.length
        (fun j n hj => by
          dsimp only [g', sendGhost, clearSendAddr, setSendAddr, updateFreshAt]
          simp [show j ≠ tr₀.length by omega, show j ≠ tr₀.length + 1 by omega])
        (fun w hw => by dsimp only [g', sendGhost, clearSendAddr, setSendAddr]; simp [hw])
    have hnrc_g' : ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' ss₀ evs :=
      readCollisionKeygen_congr_of_gammaAgree hga
        (fun i _ => runSteps_reachable_snd (ss₀.take i) hE₀.2.2.2.1.2.1
          ((stepsWF_append_iff_kg (ss₀.take i) (ss₀.drop i) (setupTraceN ks)).mp
            (by simpa [List.take_append_drop] using hE₀.2.2.2.1.2.2.1)).1)
        (Nat.le_refl _) htr₀_lt hga_rev
        (fun ss₁ evs₁ vis₁ hpref hm₁' v hv => by
          obtain ⟨ss₂, rfl⟩ := hpref
          have hwf₁ := ((stepsWF_append_iff_kg ss₁ ss₂ (setupTraceN ks)).mp hE₀.2.2.2.1.2.2.1).1
          have hle₁ : runTraceN ks ss₁ ≤ tr₀ := by
            unfold tr₀ runTraceN; rw [Symbolic.Proofs.Keygen.SlotEnv.runSteps_append]
            exact runSteps_le_ss _ _
          have hlen₁ : (runTraceN ks ss₁).length ≤ tr₀.length := DY.Trace.length_le _ _ hle₁
          have hreach₁ := runSteps_reachable_snd ss₁ hE₀.2.2.2.1.2.1 hwf₁
          have htr₁' := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp
            (realOpaqueSem interp) g' tr₀.length hreach₁ hlen₁
          have hvg' := visStampsLt_of_matchesEventsAtKeygen hm₁' hE₀.2.2.2.1.2.1 hwf₁ hlen₁ htr₁' v hv
          refine ⟨fun u hu => ?_, fun ek hek => ?_⟩
          · intro sub sh val r hmem hview
            rw [hga_rev u (hvg'.1 u hu)] at hmem
            exact hvg'.1 u hu sub sh val r hmem hview
          · intro sub sh val r hmem hview
            rw [hga_rev ek (hvg'.2 ek hek)] at hmem
            exact hvg'.2 ek hek sub sh val r hmem hview)
        hnrc₀
    have hnrc_ext : ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' (ss₀ ++ [s_step]) (evs ++ [.run ev]) :=
      not_readCollisionKeygen_snoc_messageEncrypt hev_cmd hnrc_g'
    exact ⟨g', ss₀ ++ [s_step], vis₀ ++ v_new,
      ⟨hE₀.1, hgs_ext, hgw_ext, hwf_ext, hme_ext⟩, hnrc_ext⟩
  | true =>
    obtain ⟨hca, kpk, hxk⟩ := h_pending_case hpp
    have halice_ex : Symbolic.Proofs.Keygen.SlotEnv.AliceInitPendingKg interp ks
        (realOpaqueSem interp) g₀ tr₀ (Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs) rec₀ := by
      rcases hrc₀ with ⟨hsteady, _⟩ | ⟨_, halice⟩ | ⟨rr', hrb', hprev', _⟩
      · exfalso
        obtain ⟨sess₀, hcan_s, _, _, _, _, hpp_none, _, _⟩ := hsteady hrec₀_lt32
        have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
        have hpp_eq := congrArg (fun r => r.current.pendingPreKey) heq_rr
        rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
            pqSession_pendingPreKey_eq, hpp, hpp_none] at hpp_eq
        simp at hpp_eq
      · exact halice
      · exfalso
        rw [hrec₀_rb] at hrb'
        have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
        have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
        rw [normPending_previous_snd, normPending_previous_snd, h_rr₀_prev] at hprev_eq
        exact hprev' hprev_eq.symm
    obtain ⟨sess₀, _, _, items₀, kpk₀, st_a, stateIdx_a, ekIdx, ctIdx, ek, ct,
      hcan_s, _, _, hst_a, hcur_a, _, _, hek_sent, hct_sent, hppk_a, hids_eq,
      hreg_s, _, _, _, _, _, _, _, _, _, hpp_s, hts0_s, hbk_s, hkpk_s, hct_s, _⟩ := halice_ex
    obtain ⟨hidx_a, hst_a_eq⟩ := isCurrentSnapshot_unique_of_role_kg hi₀.roles
      (hca ▸ hst_m) hst_a hcur_m hcur_a
    subst hidx_a; subst hst_a_eq
    have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
    have hpp_eq : x.pending = items₀ := by
      have h := congrArg (fun r => r.current.pendingPreKey) heq_rr
      rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
          pqSession_pendingPreKey_eq, hpp, hpp_s] at h
      simp only [↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact encPendingPreKey_inj_ts0_snd hts0_x hts0_s h.1
    have hkpk_eq : kpk = kpk₀ := by
      have h := congrArg (fun r => r.current.pendingKyberPreKey) heq_rr
      rw [sessionToRecordRecPending_pendingKyberPreKey, sessionToRecordRecPending_pendingKyberPreKey,
          pqSession_pendingKyberPreKey_eq, hpp, hxk, hkpk_s] at h
      simp only [↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact encPendingKyber_inj_snd h.1
    have hreg_eq : x.localRegistrationId = keygenRegId ks.coinsA := by
      have h := congrArg (fun r => r.current.localRegistrationId) heq_rr
      unfold rr₀ Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
        Symbolic.Swarm.CREF.Cli.pqSession at h
      exact h.trans hreg_s
    have hloc_ik := hloc_ik_of_alice hca
    let g' := sendPendingGhostFor g₀ tr₀.length c.stdin usedCoins ks.aliceAddr ks.bobAddr
    let s_step : Step := .messageEncrypt c.party stateIdx usedCoins.length (tr₀.length + 2)
    let v_new : List VisEntry :=
      ⟨.pt, [randTerm tr₀.length 32], .single, none⟩ ::
        ((if usedCoins.length = 0 then []
          else [⟨.rng, [randTerm (tr₀.length + 1) usedCoins.length], .single, none⟩]) ++
         [⟨.send, [ek, ct, encMsg st_m usedCoins.length tr₀.length], .preKeySend, none⟩])
    have hga := gammaAgreeLt_sendPendingGhostFor interp (realOpaqueSem interp) g₀ tr₀.length
      c.stdin usedCoins ks.aliceAddr ks.bobAddr
    have hek_lt := Symbolic.Swarm.CREF.CliPure.SndPure.stampsLt_of_getMessageSentAt htr₀_lt hek_sent
    have hct_lt_st := Symbolic.Swarm.CREF.CliPure.SndPure.stampsLt_of_getMessageSentAt htr₀_lt hct_sent
    have hg_ek : gamma interp (realOpaqueSem interp) g' ek =
        gamma interp (realOpaqueSem interp) g₀ ek :=
      gamma_sendPendingGhostFor_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins
        ks.aliceAddr ks.bobAddr ek hek_lt
    have hg_ct : gamma interp (realOpaqueSem interp) g' ct =
        gamma interp (realOpaqueSem interp) g₀ ct :=
      gamma_sendPendingGhostFor_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins
        ks.aliceAddr ks.bobAddr ct hct_lt_st
    have hg_spqr : gamma interp (realOpaqueSem interp) g' st_m.spqr = g_st.session.pqRatchetState := by
      rw [gamma_sendPendingGhostFor_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins
        ks.aliceAddr ks.bobAddr _ hst_m_lt.2.2.2.2.2.1, hspqr_gam₀]
    have hg_ck : keyToBytes32 sc.chainKey.key = gamma interp (realOpaqueSem interp) g' st_m.cks := by
      rw [gamma_sendPendingGhostFor_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins
        ks.aliceAddr ks.bobAddr _ hst_m_lt.2.2.2.2.1, hck_eq₀]
    have hg_rk : sc.ratchetKey.publicKey.bytes.toList =
        gamma interp (realOpaqueSem interp) g' (DY.DiffieHellman.dhPk st_m.dhs) := by
      rw [gamma_sendPendingGhostFor_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins
        ks.aliceAddr ks.bobAddr _ (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_dhPk hst_m_lt.2.2.2.1), hrk_eq₀]
    have hg_loc : g_st.session.localIdentity.serialize = gamma interp (realOpaqueSem interp) g' st_m.myIk := by
      rw [gamma_sendPendingGhostFor_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins
        ks.aliceAddr ks.bobAddr _ hst_m_lt.1, hloc_eq₀]
    have hg_rem : remote.serialize = gamma interp (realOpaqueSem interp) g' st_m.peerIk := by
      rw [gamma_sendPendingGhostFor_of_stampsLt interp _ g₀ tr₀.length c.stdin usedCoins
        ks.aliceAddr ks.bobAddr _ hst_m_lt.2.1, hrem_ser₀]
    have hsendAddrs : g_st.session.encryptAddresses
        ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party) =
        some (serializeAddresses ks.aliceAddr ks.bobAddr) := by
      have hgp : g_st.party = .A := by
        have := (hP.session_reach x g_st hsess).2
        rw [this, hP.party_eq, hca]; simp [Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf]
      unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses
      simp only [hpp, ↓reduceIte, hgp, pqxdhSessionParamsFor]
      exact LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
        hwf.2.1.1 hwf.2.1.2.1
    have hinner_p : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec 4#8
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
        (some (serializeAddresses ks.aliceAddr ks.bobAddr))
        sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
        (aesCbcEncrypt realCrypto.E
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
        g_st.session.localIdentity remote pqMsg := by
      rw [hinner_eq, hsendAddrs]
      have hv : g_st.session.version = 4#32 := by
        simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
      rw [hv]; rfl
    have hmsg_eq : innerMsg.serialized =
        gamma interp (realOpaqueSem interp) g' (encMsg st_m usedCoins.length tr₀.length) := by
      have h := innerMsg_serialized_eq_gamma_encMsg_real interp hagree g' tr₀.length c.stdin usedCoins
        st_m sc g_st.session.localIdentity remote g_st.session.previousCounter
        (some (serializeAddresses ks.aliceAddr ks.bobAddr)) newPq pqMsg salt?
        hinit_kdf
        (gamma_sendPendingGhostFor_pt interp _ g₀ tr₀.length c.stdin usedCoins ks.aliceAddr ks.bobAddr)
        (gamma_sendPendingGhostFor_coins_all interp _ g₀ tr₀.length c.stdin usedCoins ks.aliceAddr ks.bobAddr)
        (sendPendingGhostFor_addr_encWire g₀ st_m usedCoins.length tr₀.length c.stdin usedCoins
          ks.aliceAddr ks.bobAddr)
        (fun a ha => by injection ha with ha'; rw [← ha']; exact serializeAddresses_length_for hwf.2.1)
        (by rw [hg_spqr]; exact hspqr_used)
        hidx_eq hpctr_eq hg_ck hg_rk hg_loc hg_rem (by dsimp only; rwa [← hinner_p])
      simpa only [← hinner_p] using h.2.2
    have hct_len_lt : (kyberKey (gamma interp (realOpaqueSem interp) g' ct)).length < 2 ^ 64 := by
      rw [hg_ct, ← hct_s, ← hkpk_eq, hkyb_len kpk hxk]; omega
    have hout_p : wire = preKeyWire items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId
        (keygenRegId ks.coinsA) (ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
        (gamma interp (realOpaqueSem interp) g' ek) (gamma interp (realOpaqueSem interp) g' ct)
        (gamma interp (realOpaqueSem interp) g' (encMsg st_m usedCoins.length tr₀.length)) := by
      rw [← hmsg_eq]
      have hpw := Symbolic.Swarm.CREF.CliPure.SndPure.preKeySignalMessage_serialized_eq_preKeyWire
        (keygenRegId ks.coinsA) items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId
        (gamma interp (realOpaqueSem interp) g' ek) (gamma interp (realOpaqueSem interp) g' ct)
        items₀.baseKey g_st.session.localIdentity
        (ecKey (pubBytes interp (keygenIkSec ks.coinsA))) innerMsg
        (by rw [hg_ek]; exact hbk_s) hloc_ik hct_len_lt hinner_lt
      rw [← hpw, hwire_eq]
      simp only [hpp, ↓reduceIte]
      unfold firstMessageBody
      rw [hxk, hreg_eq, hpp_eq, hkpk_eq]
      have hv : g_st.session.version = 4#32 := by
        simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
      simp only [Option.map_some, hv, hct_s, hg_ct]; rfl
    have hrm_new : RunMatchesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' tr₀ s_step ev v_new
        (Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs)
        (DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg ks evs) := by
      rw [hids_eq]
      exact runMatchesKeygen_messageEncrypt_pending hev_party hev_cmd hev_exit hout_p
        (by rw [hev_input]; exact gamma_sendPendingGhostFor_pt interp _ g₀ tr₀.length c.stdin usedCoins ks.aliceAddr ks.bobAddr)
        (by rw [hev_coins]; exact hused_pref)
        (fun _ => gamma_sendPendingGhostFor_coins_all interp _ g₀ tr₀.length c.stdin usedCoins ks.aliceAddr ks.bobAddr)
        hst_m hns_ne hppk_a
    have hme_g' : MatchesEventsAtKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' none none (setupTraceN ks) ss₀ evs vis₀ :=
      matchesEventsAtKeygen_congr_of_stampsLt hga htr₀_lt hvis₀_lt hE₀.2.2.2.2
    have hme_ext : MatchesEventsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' (setupTraceN ks) (ss₀ ++ [s_step]) (evs ++ [.run ev]) (vis₀ ++ v_new) := by
      simpa [List.nil_append] using
        Symbolic.Proofs.Keygen.SlotEnv.matchesEventsAtKeygen_snoc_run1 (pre := [])
          (fun _ h => nomatch h) hme_g' hrm_new
    have hwf_ext : ModelRunWFN ks (ss₀ ++ [s_step]) :=
      modelRunWFN_snoc_messageEncrypt hE₀.2.2.2.1 hdraw_cases hcur_m
    have hgw_ext : GhostWFKeygen ks g' (vis₀ ++ v_new) :=
      ghostWFKeygen_sendPendingGhostFor hE₀.2.2.1
        (fun v hv i n hn hmem => lt_of_stampsLt_randTerm_kg hn ((hvis₀_lt v hv).1 _ hmem))
        (vis_nf_of_visStampsLt_kg hvis₀_lt)
        (fun pm hpm => parseTrSignalMsg_encMsg_wire st_m usedCoins.length tr₀.length hpm)
    have hgs_ext : GhostAndSemMatchKeygenSetup interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' :=
      ghostAndSemMatchKeygenSetup_sendPendingGhostFor hE₀.2.1 hsetup_lt
    have hga_rev : GammaAgreeLt interp (realOpaqueSem interp) g' g₀ tr₀.length :=
      gammaAgreeLt_of_agree_snd interp (realOpaqueSem interp) g' g₀ tr₀.length
        (fun j n hj => by
          dsimp only [g', sendPendingGhostFor, setSendAddr, updateFreshAt]
          simp [show j ≠ tr₀.length by omega, show j ≠ tr₀.length + 1 by omega])
        (fun w hw => by dsimp only [g', sendPendingGhostFor, setSendAddr]; simp [hw])
    have hnrc_g' : ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' ss₀ evs :=
      readCollisionKeygen_congr_of_gammaAgree hga
        (fun i _ => runSteps_reachable_snd (ss₀.take i) hE₀.2.2.2.1.2.1
          ((stepsWF_append_iff_kg (ss₀.take i) (ss₀.drop i) (setupTraceN ks)).mp
            (by simpa [List.take_append_drop] using hE₀.2.2.2.1.2.2.1)).1)
        (Nat.le_refl _) htr₀_lt hga_rev
        (fun ss₁ evs₁ vis₁ hpref hm₁' v hv => by
          obtain ⟨ss₂, rfl⟩ := hpref
          have hwf₁ := ((stepsWF_append_iff_kg ss₁ ss₂ (setupTraceN ks)).mp hE₀.2.2.2.1.2.2.1).1
          have hle₁ : runTraceN ks ss₁ ≤ tr₀ := by
            unfold tr₀ runTraceN; rw [Symbolic.Proofs.Keygen.SlotEnv.runSteps_append]
            exact runSteps_le_ss _ _
          have hlen₁ : (runTraceN ks ss₁).length ≤ tr₀.length := DY.Trace.length_le _ _ hle₁
          have hreach₁ := runSteps_reachable_snd ss₁ hE₀.2.2.2.1.2.1 hwf₁
          have htr₁' := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp
            (realOpaqueSem interp) g' tr₀.length hreach₁ hlen₁
          have hvg' := visStampsLt_of_matchesEventsAtKeygen hm₁' hE₀.2.2.2.1.2.1 hwf₁ hlen₁ htr₁' v hv
          refine ⟨fun u hu => ?_, fun ek hek => ?_⟩
          · intro sub sh val r hmem hview
            rw [hga_rev u (hvg'.1 u hu)] at hmem
            exact hvg'.1 u hu sub sh val r hmem hview
          · intro sub sh val r hmem hview
            rw [hga_rev ek (hvg'.2 ek hek)] at hmem
            exact hvg'.2 ek hek sub sh val r hmem hview)
        hnrc₀
    have hnrc_ext : ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) g' (ss₀ ++ [s_step]) (evs ++ [.run ev]) :=
      not_readCollisionKeygen_snoc_messageEncrypt hev_cmd hnrc_g'
    exact ⟨g', ss₀ ++ [s_step], vis₀ ++ v_new,
      ⟨hE₀.1, hgs_ext, hgw_ext, hwf_ext, hme_ext⟩, hnrc_ext⟩

private theorem append_singleton_inj_snd {α : Type} {l₁ l₂ : List α} {x y : α}
    (h : l₁ ++ [x] = l₂ ++ [y]) : l₁ = l₂ ∧ x = y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq] at hr
  exact ⟨List.reverse_injective hr.2, hr.1⟩

private theorem send_step_clean
    {Rel : CryptoVerification.SignalSession.Inputs →
      Option CryptoVerification.SignalSession.Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hagree : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks)
    {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes}
    (hInv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {wire : HwBytes}
    {files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {st : PqParty} {x : RecordExtras} {g_st : GhostState HwBytes}
    {sc : SenderChain} {remote : IdentityKey} {newPq pqMsg : HwBytes} {salt? : Salt}
    {nextCk : ChainKey} {innerMsg : SignalMessage} {s' : SessionState HwBytes}
    (hcmd : c.cmd = .send peer)
    (hcoins_len : c.coins.length = 64)
    (hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c)
    (hP : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party))
    (hsess : st.session = some (x, g_st))
    (hdeq'_pair : CryptoVerification.SignalSession.DirReadEquiv
      (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
          (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
          (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
          { st with session := some (x, { g_st with session := s' }) })))
    (hpub' : ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
      DY.Libsignal.Composed.Refinement.Keygen.scrubDir files path = t.dirs c.party path)
    (hsc_eq : g_st.session.senderChain = some sc)
    (hrem_eq : g_st.session.remoteIdentity = some remote)
    (hspqr_send : realSpqrModel.send g_st.session.pqRatchetState c.coins = some (newPq, salt?, pqMsg))
    (hnextCk : sc.chainKey.nextChainKey realCrypto.F = .ok nextCk)
    (hinner_eq : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec
      (BitVec.ofNat 8 g_st.session.version.toNat)
      ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
      (g_st.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party))
      sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
      (aesCbcEncrypt realCrypto.E
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
        ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
      g_st.session.localIdentity remote pqMsg)
    (hs'_eq : s' = { g_st.session with
      senderChain := some ({ sc with chainKey := nextCk }), pqRatchetState := newPq })
    (hwire_eq : wire = (if g_st.session.pendingPreKey then wirePrekey :: firstMessageBody x g_st.session innerMsg
      else wireWhisper :: innerMsg.serialized))
    (hrec₀ : t.records ks c.party =
      some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st))
    (hrec₁ : (t.after ks c 0 wire files).records ks c.party =
      some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }))
    (hrec_ne : ∀ q, q ≠ c.party → (t.after ks c 0 wire files).records ks q = t.records ks q)
    (hrec₀_rb : CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st)))
    (hrec₁_rb : CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' } =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
          (Symbolic.Swarm.CREF.Cli.pqSession x { g_st with session := s' })))
    (hrec₀_lt32 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20)
    (hrec₁_lt32 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }).length < 2 ^ 32 - 2 ^ 20)
    (hrec₁_lt62 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }).length < 2 ^ 62)
    (hcanon₀ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st)
      (Symbolic.Swarm.CREF.Cli.pqSession x g_st))
    (hcanon₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g_st with session := s' })
      (Symbolic.Swarm.CREF.Cli.pqSession x { g_st with session := s' }))
    (hinScope₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x { g_st with session := s' })⟩)
    (hscope₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x { g_st with session := s' })⟩)
    (hooo₁_pq : SpqrOooBounded newPq)
    (hinner_lt : innerMsg.serialized.length < 2 ^ 64)
    (h_ver4 : g_st.session.sessionVersion = 4#32)
    (hts0_x : x.pending.timestamp = 0#64)
    (hkyb_len : ∀ k, x.kyber = some k → k.ciphertext.length = 1569)
    (h_pending_case : g_st.session.pendingPreKey = true →
      c.party = ks.alice ∧ ∃ kpk, x.kyber = some kpk)
    (hloc_ik_of_alice : c.party = ks.alice →
      g_st.session.localIdentity.serialize = ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
    (hsent_after : (t.after ks c 0 wire files).sent = t.sent ++ [innerMsg.serialized])
    (hids_snoc : Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg
        (evs ++ [.run (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (0, wire)))]) =
      Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs) :
    let ev := DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (0, wire))
    ∀ g' ss vis,
      DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
        ks kb (realOpaqueSem interp) g' ss vis (evs ++ [.run ev]) →
      ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
        g' ss (evs ++ [.run ev]) →
      Symbolic.Proofs.Keygen.SlotEnv.StepInvAtKg interp ks (realOpaqueSem interp) g' ss
        (t.after ks c 0 wire files) (evs ++ [.run ev]) accepted := by
  dsimp only
  set ev : RunEvent := DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (0, wire))
  have hev_party : ev.party = c.party := rfl
  have hev_cmd : ev.cmd = .send peer := hcmd
  have hev_input : ev.input = c.stdin := by
    unfold ev DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg
      DY.Libsignal.Composed.Refinement.Keygen.runInputKg
    rw [hcmd]
  have hev_coins : ev.coins = c.coins := rfl
  have hev_exit : ev.exit = some (0, wire) := rfl
  set rec₀ := CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st
  set rr₀ := Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st)
  have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by omega
  have h_rr₀_prev : rr₀.previous = [] := sessionToRecordRecPending_previous _
  intro g' ss vis hE hnrc
  obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, hss_eq, hvis_eq, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
    Symbolic.Proofs.Keygen.SlotEnv.matchesEventsKeygen_snoc_run1_split hev_exit hE hnrc
  have hi₁_0 := hInv.clean g' ss₁ vis₁ hE₁ hnrc₁
  have happ_pre : Symbolic.Proofs.Keygen.SlotEnv.AppendsOnlyEnv
      (runTraceN ks ss₁) (runTraceN ks (ss₁ ++ pre)) := by
    unfold runTraceN; rw [Symbolic.Proofs.Keygen.SlotEnv.runSteps_append]
    exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible pre _ hpre
  have hi₁ := Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv happ_pre rfl hi₁_0
  set tr₁ := runTraceN ks (ss₁ ++ pre)
  have hss_reassoc : ss = (ss₁ ++ pre) ++ s :: tail := by
    simpa [List.append_assoc] using hss_eq
  have hwf_full : DY.Libsignal.Composed.Refinement.StepsWF ((ss₁ ++ pre) ++ s :: tail) (setupTraceN ks) :=
    hss_reassoc ▸ hE.2.2.2.1.2.2.1
  obtain ⟨hwf_pre, hwf_stail⟩ := (stepsWF_append_iff_kg (ss₁ ++ pre) (s :: tail) (setupTraceN ks)).mp hwf_full
  have hReach₁ : tr₁.Reachable reachability :=
    runSteps_reachable_snd (ss₁ ++ pre) hE.2.2.2.1.2.1 hwf_pre
  have hs_pre : s.PreCond tr₁ := hwf_stail.1
  have hs_loc : s.LocalOk tr₁ := hwf_stail.2.1
  have hs_ok : s.ok tr₁ = true := hrm.2.2.2.2.1
  have hfits := hrm.2.2.1
  rw [hev_cmd] at hfits
  have hs_enc_ex : ∃ stateIdx cLen pqIdx, s = .messageEncrypt c.party stateIdx cLen pqIdx := by
    cases s with
    | messageEncrypt me stateIdx cLen pqIdx =>
      have hp := hrm.2.1
      simp only [Step.party?, Option.some.injEq, hev_party] at hp
      exact ⟨stateIdx, cLen, pqIdx, by rw [hp]⟩
    | messageEncryptAbort me stateIdx =>
      rw [step_messageEncryptAbort_ok_false] at hs_ok; cases hs_ok
    | _ => cases hfits
  obtain ⟨stateIdx, cLen, pqIdx, rfl⟩ := hs_enc_ex
  obtain ⟨hpq_eq, hcur_m, st_m, hst_m, hns_m, hnext_eq⟩ :=
    step_messageEncrypt_ok_inv hs_pre hs_loc hs_ok
  subst hpq_eq
  have hcLen_le_64 : cLen ≤ 64 := by
    rcases hs_loc.1 with rfl | rfl | rfl <;> omega
  have hs_tr_eq : runTraceN ks ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]) =
      encTr tr₁ c.party stateIdx cLen st_m := by
    unfold runTraceN; rw [Symbolic.Proofs.Keygen.SlotEnv.runSteps_append]
    exact hnext_eq
  obtain ⟨_, rec_w, st_w, stateIdx_w, hdisj_w, hst_w, hcur_w, hrel_w, _, hks_w, _⟩ :=
    hi₁.recInv c.party rec₀ hrec₀
  obtain ⟨hidx_w_eq, hst_w_eq⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles hst_m hst_w hcur_m hcur_w
  subst hidx_w_eq; subst hst_w_eq
  have hnp_rec_w : Symbolic.Swarm.CREF.TR.normPending rec_w = rr₀ := by
    rcases hdisj_w with hrb | ⟨rr', hrb', rfl⟩
    · rw [hrec₀_rb] at hrb
      have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb
      rw [show Symbolic.Swarm.CREF.TR.normPending rr₀ = rr₀ from normPending_sessionToRecordRecPending _] at hnp
      exact hnp.symm
    · rw [hrec₀_rb] at hrb'
      have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
      rw [show Symbolic.Swarm.CREF.TR.normPending rr₀ = rr₀ from normPending_sessionToRecordRecPending _] at hnp
      have hprev' : rr'.previous = [] := by
        have := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
        rw [normPending_previous_snd, h_rr₀_prev] at this
        exact this.symm
      have hrr'_eq : ({ rr' with previous := [] } : DY.Libsignal.Rust.RecordRec) = rr' := by
        cases rr'; simp only at hprev'; subst hprev'; rfl
      rw [hrr'_eq]; exact hnp.symm
  have hrel_rr₀ : StateRel interp (realOpaqueSem interp) g' st_m rr₀ := by
    rw [← hnp_rec_w]
    exact stateRel_normPending_iff_snd.mpr hrel_w
  obtain ⟨hspqr_gam, hidx_eq, hck_eq, hrk_eq, hpctr_eq, hloc_eq, hrem_ser⟩ :=
    stateRel_extract_rr_snd hrel_rr₀ hks_w hsc_eq hrem_eq
  have hvis₂_sv := hrm.2.2.2.2.2.2.1
  obtain ⟨inp, drs, outs, hvis₂_split, hinp_m, hdrs_m, houts_m, _, _⟩ := hrm.2.2.2.2.2.2.2
  have houts_ex : ∃ v_out, outs = [v_out] ∧
      BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
        g' .send wire v_out (Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs) := by
    unfold OutputsMatchKeygen at houts_m
    rw [hev_exit, hev_cmd] at houts_m
    exact houts_m
  obtain ⟨v_out, rfl, hout_m⟩ := houts_ex
  have hpt_and_coins_of :
      inp = ⟨.pt, [randTerm tr₁.length 32], .single, none⟩ →
      drs = (if cLen = 0 then []
        else [⟨.rng, [randTerm (tr₁.length + 1) cLen], .single, none⟩]) →
      gamma interp (realOpaqueSem interp) g' (randTerm tr₁.length 32) = c.stdin ∧
      gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen) = c.coins.take cLen := by
    intro hinp_eq hdrs_eq
    have hpt_g : gamma interp (realOpaqueSem interp) g' (randTerm tr₁.length 32) = c.stdin := by
      rw [hinp_eq] at hinp_m
      have hik : DY.Libsignal.Composed.Refinement.Keygen.inputKindKg ev = .pt := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.inputKindKg; rw [hev_cmd]
      rw [hik, hev_input] at hinp_m
      unfold BytesMatchEntryKeygen at hinp_m
      exact (List.cons.inj hinp_m.2).1
    have hcoins_g : gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen) =
        c.coins.take cLen := by
      by_cases hc0 : cLen = 0
      · subst hc0
        rw [gamma_randTerm_zero_snd]; rfl
      · rw [hdrs_eq] at hdrs_m
        simp only [hc0, ↓reduceIte] at hdrs_m
        obtain ⟨pieces, _, hpref, hf2⟩ := hdrs_m
        cases pieces with
        | nil => cases hf2
        | cons piece rest =>
          cases hf2 with
          | cons hbm hnil =>
            cases hnil
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hev_coins] at hpref
            unfold BytesMatchEntryKeygen at hbm
            have hp_eq : piece = gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen) :=
              (List.cons.inj hbm.2).1.symm
            have hv_mem : (⟨.rng, [randTerm (tr₁.length + 1) cLen], .single, none⟩ : VisEntry) ∈ vis := by
              rw [hvis_eq, hvis₂_split, hdrs_eq]
              simp [hc0]
            have hsig_len : (g'.σ (tr₁.length + 1) cLen).length = cLen :=
              hE.2.2.1.1 _ hv_mem rfl (tr₁.length + 1) cLen hc0 (List.mem_singleton_self _)
            have hgam_eq : gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen) =
                g'.σ (tr₁.length + 1) cLen :=
              Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos interp (realOpaqueSem interp) g'
                (tr₁.length + 1) cLen hc0
            have hp_len : piece.length = cLen := by rw [hp_eq, hgam_eq, hsig_len]
            obtain ⟨tail_c, hrest⟩ := hpref
            rw [← hp_eq, ← hrest, List.take_left' hp_len]
    exact ⟨hpt_g, hcoins_g⟩
  have hspqr_send_cLen : realSpqrModel.send
      (gamma interp (realOpaqueSem interp) g' st_m.spqr)
      (gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen)) =
      some (newPq, salt?, pqMsg) := by
    have hrc₁ := hi₁.recCanon c.party rec₀ hrec₀
    cases hpp : g_st.session.pendingPreKey with
    | false =>
      have hpend_none : pendingPreKey tr₁ stateIdx = none := by
        rcases hrc₁ with ⟨_, hpp_tr⟩ | ⟨_, halice⟩ | ⟨rr', hrb', hprev', _⟩
        · exact hpp_tr st_m stateIdx hst_m hcur_m
        · exfalso
          obtain ⟨sess₀, _, _, _, _, _, _, _, _, _, _,
            hcan_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpp_s, _⟩ := halice
          have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
          have hpp_eq := congrArg (fun r => r.current.pendingPreKey) heq_rr
          rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
              pqSession_pendingPreKey_eq, hpp, hpp_s] at hpp_eq
          simp at hpp_eq
        · exfalso
          rw [hrec₀_rb] at hrb'
          have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
          have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
          rw [normPending_previous_snd, normPending_previous_snd, h_rr₀_prev] at hprev_eq
          exact hprev' hprev_eq.symm
      have hw_eq : wire = wireWhisperTag :: innerMsg.serialized := by
        rw [hwire_eq]; simp [hpp]; rfl
      have hwrap : DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev = false := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg
        rw [hev_cmd, hev_exit, hw_eq]
        simp only [List.head?_cons]; decide
      rw [hwrap, stepView_messageEncrypt_whisper hst_m hns_m hpend_none] at hvis₂_sv
      rw [hvis₂_sv] at hvis₂_split
      injection hvis₂_split with hinp_eq htail_eq
      obtain ⟨hdrs_eq, hvout_eq⟩ := append_singleton_inj_snd htail_eq
      obtain ⟨hpt_g, hcoins_g⟩ := hpt_and_coins_of hinp_eq.symm hdrs_eq.symm
      rw [← hvout_eq] at hout_m
      unfold BytesMatchEntryKeygen at hout_m
      obtain ⟨t_w, ht_w, hwire_gam⟩ := hout_m.2
      injection ht_w with ht_w; subst ht_w
      have hgam_enc : gamma interp (realOpaqueSem interp) g' (encMsg st_m cLen tr₁.length) =
          innerMsg.serialized := by
        have h := hwire_gam.symm.trans hw_eq
        exact (List.cons.inj h).2
      have hsendAddrs_none : g_st.session.encryptAddresses
          ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party) = none := by
        unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses
        simp [hpp]
      have hinner_w : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec 4#8
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey none
          sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
          (aesCbcEncrypt realCrypto.E
            ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
            ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
          g_st.session.localIdentity remote pqMsg := by
        rw [hinner_eq, hsendAddrs_none]
        have hv : g_st.session.version = 4#32 := by
          simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
        rw [hv]; rfl
      have hdraw_le_cLen : realSendDrawSize g_st.session.pqRatchetState ≤ cLen := by
        have h := realSendDrawSize_le_of_encMsg_eq (interp := interp) (g := g')
          (st := st_m) (cLen := cLen) (ts := tr₁.length) (pt := c.stdin)
          (coins := c.coins.take cLen) (fullCoins := c.coins)
          (newPq := newPq) (pqMsg := pqMsg) (salt? := salt?)
          (sc := sc) (localId := g_st.session.localIdentity) (remote := remote)
          (previousCounter := g_st.session.previousCounter) (addrs := none)
          hagree hrk_eq hidx_eq hpctr_eq hpt_g hcoins_g
          (by rw [List.length_take]; omega)
          (by rw [hspqr_gam]; exact hspqr_send)
          (fun _ h => by cases h)
          ⟨by rwa [← hinner_w], by rwa [← hinner_w]⟩
        rwa [hspqr_gam] at h
      rw [hspqr_gam, hcoins_g, realSpqr_send_take_of_ge_drawSize g_st.session.pqRatchetState c.coins hdraw_le_cLen (by omega)]
      exact hspqr_send
    | true =>
      obtain ⟨hca, kpk, hxk⟩ := h_pending_case hpp
      have halice_ex : Symbolic.Proofs.Keygen.SlotEnv.AliceInitPendingKg interp ks
          (realOpaqueSem interp) g' tr₁ (Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs) rec₀ := by
        rcases hrc₁ with ⟨hsteady, _⟩ | ⟨_, halice⟩ | ⟨rr', hrb', hprev', _⟩
        · exfalso
          obtain ⟨sess₀, hcan_s, _, _, _, _, hpp_none, _, _⟩ := hsteady hrec₀_lt32
          have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
          have hpp_eq := congrArg (fun r => r.current.pendingPreKey) heq_rr
          rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
              pqSession_pendingPreKey_eq, hpp, hpp_none] at hpp_eq
          simp at hpp_eq
        · exact halice
        · exfalso
          rw [hrec₀_rb] at hrb'
          have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
          have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
          rw [normPending_previous_snd, normPending_previous_snd, h_rr₀_prev] at hprev_eq
          exact hprev' hprev_eq.symm
      obtain ⟨sess₀, _, _, items₀, kpk₀, st_a, stateIdx_a, _, _, ek, ct,
        hcan_s, _, _, hst_a, hcur_a, _, _, _, _, hppk_a, hids_eq,
        hreg_s, _, _, _, _, _, _, _, _, _, hpp_s, hts0_s, hbk_s, hkpk_s, hct_s, _⟩ := halice_ex
      obtain ⟨hidx_a, hst_a_eq⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles
        (hca ▸ hst_m) hst_a hcur_m hcur_a
      subst hidx_a; subst hst_a_eq
      have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
      have hpp_eq : x.pending = items₀ := by
        have h := congrArg (fun r => r.current.pendingPreKey) heq_rr
        rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
            pqSession_pendingPreKey_eq, hpp, hpp_s] at h
        simp only [↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact encPendingPreKey_inj_ts0_snd hts0_x hts0_s h.1
      have hkpk_eq : kpk = kpk₀ := by
        have h := congrArg (fun r => r.current.pendingKyberPreKey) heq_rr
        rw [sessionToRecordRecPending_pendingKyberPreKey, sessionToRecordRecPending_pendingKyberPreKey,
            pqSession_pendingKyberPreKey_eq, hpp, hxk, hkpk_s] at h
        simp only [↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact encPendingKyber_inj_snd h.1
      have hreg_eq : x.localRegistrationId = keygenRegId ks.coinsA := by
        have h := congrArg (fun r => r.current.localRegistrationId) heq_rr
        unfold rr₀ Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
          Symbolic.Swarm.CREF.Cli.pqSession at h
        exact h.trans hreg_s
      have hloc_ik := hloc_ik_of_alice hca
      have hct_len_lt : (kyberKey (gamma interp (realOpaqueSem interp) g' ct)).length < 2 ^ 64 := by
        rw [← hct_s, ← hkpk_eq, hkyb_len kpk hxk]; omega
      have hwire_pw : wire = preKeyWire items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId
          (keygenRegId ks.coinsA) (ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
          (gamma interp (realOpaqueSem interp) g' ek) (gamma interp (realOpaqueSem interp) g' ct)
          innerMsg.serialized := by
        have hpw := Symbolic.Swarm.CREF.CliPure.SndPure.preKeySignalMessage_serialized_eq_preKeyWire
          (keygenRegId ks.coinsA) items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId
          (gamma interp (realOpaqueSem interp) g' ek) (gamma interp (realOpaqueSem interp) g' ct)
          items₀.baseKey g_st.session.localIdentity
          (ecKey (pubBytes interp (keygenIkSec ks.coinsA))) innerMsg
          hbk_s hloc_ik hct_len_lt hinner_lt
        rw [← hpw, hwire_eq]
        simp only [hpp, ↓reduceIte]
        unfold firstMessageBody
        rw [hxk, hreg_eq, hpp_eq, hkpk_eq]
        have hv : g_st.session.version = 4#32 := by
          simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
        simp only [Option.map_some, hv, hct_s]; rfl
      have hwrap : DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev = true := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg
        rw [hev_cmd, hev_exit, hwire_eq]
        simp only [hpp, ↓reduceIte]; rfl
      rw [hwrap, stepView_messageEncrypt_pending hst_m hns_m hppk_a] at hvis₂_sv
      rw [hvis₂_sv] at hvis₂_split
      injection hvis₂_split with hinp_eq htail_eq
      obtain ⟨hdrs_eq, hvout_eq⟩ := append_singleton_inj_snd htail_eq
      obtain ⟨hpt_g, hcoins_g⟩ := hpt_and_coins_of hinp_eq.symm hdrs_eq.symm
      rw [← hvout_eq, hids_eq] at hout_m
      unfold BytesMatchEntryKeygen SendMatchesKeygen at hout_m
      obtain ⟨preKeyId', spkId', kpkId', hids_inj, hwire_gam⟩ := hout_m.2
      simp only [Option.some.injEq, Prod.mk.injEq] at hids_inj
      obtain ⟨rfl, rfl, rfl⟩ := hids_inj
      have hgam_enc : gamma interp (realOpaqueSem interp) g' (encMsg st_m cLen tr₁.length) =
          innerMsg.serialized :=
        preKeyWire_msg_inj_snd (hwire_gam.symm.trans hwire_pw)
      have hsendAddrs : g_st.session.encryptAddresses
          ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party) =
          some (serializeAddresses ks.aliceAddr ks.bobAddr) := by
        have hgp : g_st.party = .A := by
          have := (hP.session_reach x g_st hsess).2
          rw [this, hP.party_eq, hca]; simp [Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf]
        unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses
        simp only [hpp, ↓reduceIte, hgp, pqxdhSessionParamsFor]
        exact LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
          hwf.2.1.1 hwf.2.1.2.1
      have hinner_p : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec 4#8
          ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
          (some (serializeAddresses ks.aliceAddr ks.bobAddr))
          sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
          (aesCbcEncrypt realCrypto.E
            ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
            ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
          g_st.session.localIdentity remote pqMsg := by
        rw [hinner_eq, hsendAddrs]
        have hv : g_st.session.version = 4#32 := by
          simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
        rw [hv]; rfl
      have hdraw_le_cLen : realSendDrawSize g_st.session.pqRatchetState ≤ cLen := by
        have h := realSendDrawSize_le_of_encMsg_eq (interp := interp) (g := g')
          (st := st_m) (cLen := cLen) (ts := tr₁.length) (pt := c.stdin)
          (coins := c.coins.take cLen) (fullCoins := c.coins)
          (newPq := newPq) (pqMsg := pqMsg) (salt? := salt?)
          (sc := sc) (localId := g_st.session.localIdentity) (remote := remote)
          (previousCounter := g_st.session.previousCounter)
          (addrs := some (serializeAddresses ks.aliceAddr ks.bobAddr))
          hagree hrk_eq hidx_eq hpctr_eq hpt_g hcoins_g
          (by rw [List.length_take]; omega)
          (by rw [hspqr_gam]; exact hspqr_send)
          (fun a ha => by injection ha with ha'; rw [← ha']; exact serializeAddresses_length_for hwf.2.1)
          ⟨by rwa [← hinner_p], by rwa [← hinner_p]⟩
        rwa [hspqr_gam] at h
      rw [hspqr_gam, hcoins_g, realSpqr_send_take_of_ge_drawSize g_st.session.pqRatchetState c.coins hdraw_le_cLen (by omega)]
      exact hspqr_send
  have hi_step := stepInvAtKg_of_send_encTr hagree hwf hi₁ hReach₁ hs_tr_eq hcmd hbo
    (fun hcb => hcb ▸ hP) hsess (fun hcb => hcb ▸ hdeq'_pair) (fun hcb => hcb ▸ hpub')
    hsc_eq hrem_eq hnextCk hs'_eq h_ver4 hts0_x hrec₀ hrec₁ hrec_ne hrec₀_rb hrec₁_rb
    hrec₀_lt32 hrec₁_lt32 hrec₁_lt62 hcanon₀ hcanon₁ hinScope₁ hscope₁ hooo₁_pq
    hsent_after hids_snoc hst_m hcur_m hns_m hspqr_send_cLen
  have hss_tail : ss = ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]) ++ tail := by
    simpa [List.append_assoc] using hss_eq
  have happ_tail : Symbolic.Proofs.Keygen.SlotEnv.AppendsOnlyEnv
      (runTraceN ks ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]))
      (runTraceN ks ss) := by
    have h := Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible tail
      (runTraceN ks ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)])) htail
    rw [hss_tail]; unfold runTraceN at h ⊢
    rw [show runSteps (((ss₁ ++ pre) ++ [Step.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]) ++ tail) (setupTraceN ks) =
        runSteps tail (runSteps ((ss₁ ++ pre) ++ [Step.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]) (setupTraceN ks))
      from Symbolic.Proofs.Keygen.SlotEnv.runSteps_append _ _ _]
    exact h
  exact Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv happ_tail rfl hi_step

/-- Shared direct-`ExplainsKeygen` `send` slot (`SlotSend`), matching
`MilestoneN0.CliKeygenSlotContracts.send` for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr` (`nsb-syn-26`). -/
theorem send_step_explained {Rel : CryptoVerification.SignalSession.Inputs →
    Option CryptoVerification.SignalSession.Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (_hext : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hagree : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks) (hpost : Symbolic.Proofs.Keygen.SlotEnv.PostBootCliCorrectFor Rel)
    {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes}
    (hInv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address}
    {i : CryptoVerification.SignalSession.Inputs}
    {code : Nat} {out : HwBytes}
    {files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    (hvalid : DY.Libsignal.Composed.Refinement.Keygen.ValidCallKeygen ks kb.rawDirB t c)
    (hcmd : c.cmd = .send peer)
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c (t.dirs c.party) i)
    (hrel : Rel i (some (.exited code out files))) :
    Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (code, out)))])
      accepted := by
  -- 1. Unpack ValidCallKeygen, InputsForKg, caller PartyInvFor, and PqxdhPartyInSpecDomainFor
  obtain ⟨hcoins_len_raw, hstdin_raw, hbnd, hbo, hcmd_body⟩ := hvalid
  unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hstdin_raw
  rw [hcmd] at hcoins_len_raw hstdin_raw hcmd_body
  have hcoins_len : c.coins.length = 64 := hcoins_len_raw
  have hstdin_lt : c.stdin.length < 2 ^ 32 := hstdin_raw
  obtain ⟨hparty, hpeer_eq, hbundle, hsent_lt, _⟩ := hcmd_body
  have hi_dirs : i.dirs = CryptoVerification.SignalSession.partyDirs := by
    rw [hin.2.1, hcmd]; simp
  have hi_valid : CryptoVerification.SignalSession.InputsFsValid i :=
    Symbolic.Proofs.Keygen.SlotEnv.inputsFsValid_of_inputsForKg hin (fun _ _ h => by rw [hcmd] at h; cases h)
  have hcaller_ex : ∃ st : PqParty,
      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party) := by
    rcases hparty with hca | hcb
    · rw [hca]; exact hInv.dirInv.1
    · have hboF : t.bobOff = false := by
        cases hb : t.bobOff
        · rfl
        · exact absurd hcb (hbo hb)
      obtain ⟨stB, hB⟩ := hInv.dirInv.2.1
      rw [hboF] at hB
      unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor at hB
      simp only [Bool.false_eq_true, ↓reduceIte] at hB
      exact ⟨stB, hcb ▸ hB⟩
  obtain ⟨st, hP⟩ := hcaller_ex
  obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair_snd hP.party_eq
  have hpeer_valid : ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
    rw [hpr_eq]; exact Symbolic.Proofs.Keygen.PqPartyInvN.validCliAddress_of_peerOfPair hwf c.party
  have hwf_st : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st := by
    refine Symbolic.Proofs.Keygen.SlotEnv.wfPqFor_of_partyInvFor hwf hP hbnd ?_
    rw [← hmy_eq, ← hpr_eq]
    exact encodeDirForAddrs_nonBaseKeys_le_fileCapBytes_snd realPEParams hwf.2.1 st
      (fun x g hs => by obtain ⟨⟨g₀, hR₀, _, hs₀⟩, _⟩ := hP.session_reach x g hs; exact ⟨g₀, hR₀, hs₀⟩)
  let coinsVec : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins_len⟩
  have hcoins_toList : coinsVec.toList = c.coins := rfl
  have hi_argv : i.argv = (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor
      realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec).argv := by
    rw [hin.1, hcmd, hpeer_eq, ← hpr_eq]; rfl
  have hi_stdin : i.stdin = (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor
      realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec).stdin := hin.2.2.1
  have hklr_ex : ∃ (k : CryptoVerification.SignalSession.PqKyberKey)
      (seen : List (BitVec 32 × List.Vector (BitVec 8) 32)),
      st.kyberLastResort = [(1#32, k, seen)] := by
    have hklr := hP.kyberLastResort_inv
    rcases Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨coinsP, nP⟩
    obtain ⟨seen, hklr_eq, _⟩ := hklr
    exact ⟨_, seen, hklr_eq⟩
  obtain ⟨k_lr, seen_lr, hklr⟩ := hklr_ex
  have hdeq_d : CryptoVerification.SignalSession.DirReadEquiv (t.dirs c.party)
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other)
          st)) := by
    rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv
  have hfs := (fsReadEquiv_pqSendInputsFor_of_inputsForKg realPEParams ks.aliceAddr ks.bobAddr
    (m := c.stdin) hpeer_valid hklr hdeq_d hin hi_dirs hbundle hcoins_toList).2
  have hodeq := hpost.send ks.aliceAddr ks.bobAddr hwf.2.1 st c.stdin coinsVec i code out files
    hwf_st hstdin_lt hi_valid hi_argv hi_stdin hfs hrel
  -- 2. Dispatch rejected branches vs exit-0 model branch
  by_cases hcap : c.stdin.length > CryptoVerification.SignalSession.stdinCapBytes
  · simp only [hcap, ↓reduceIte] at hodeq
    obtain ⟨hcode, _, hdeq_r, hpub_r⟩ := scrubDir_after_send_reject realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin hbundle hcoins_toList hodeq
    exact Symbolic.Proofs.Keygen.SlotEnv.stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_r hpub_r hInv
  · simp only [hcap, ↓reduceIte] at hodeq
    by_cases hmax : c.stdin.length > CryptoVerification.SignalSession.maxPlaintextBytes
    · simp only [hmax, ↓reduceIte] at hodeq
      obtain ⟨hcode, _, hdeq_r, hpub_r⟩ := scrubDir_after_send_reject realPEParams ks.aliceAddr ks.bobAddr
        hpeer_valid hklr hdeq_d hin hbundle hcoins_toList hodeq
      exact Symbolic.Proofs.Keygen.SlotEnv.stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_r hpub_r hInv
    · simp only [hmax, ↓reduceIte] at hodeq
      rcases hmod : pqSendModelFor realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec.toList with
        _ | _ | ⟨st_out, wire⟩
      · rw [hmod] at hodeq
        simp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor,
          Option.map_none, CryptoVerification.SignalSession.observe] at hodeq
        cases hodeq
      · rw [hmod] at hodeq
        simp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor,
          Option.map_some, Option.map_none, CryptoVerification.SignalSession.observe] at hodeq
        obtain ⟨hcode, _, hdeq_r, hpub_r⟩ := scrubDir_after_send_reject realPEParams ks.aliceAddr ks.bobAddr
          hpeer_valid hklr hdeq_d hin hbundle hcoins_toList hodeq
        exact Symbolic.Proofs.Keygen.SlotEnv.stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_r hpub_r hInv
      · -- 3. Main exit-0 branch: unpack pqSendModelFor_some_some_inv
        rw [hmod] at hodeq
        rw [hcoins_toList] at hmod
        obtain ⟨x, g_st, sc, remote, newPq, salt?, pqMsg, nextCk, innerMsg, s',
          hsess, hsc_eq, hrem_eq, htrust, hnopanic, hspqr_send, hnextCk, hinner_eq, hs'_eq,
          henc, hst_out_eq, hwire_eq⟩ := pqSendModelFor_some_some_inv hmod
        have hrem_eq_peer : remote = ⟨⟨CryptoGames.MLKEM.toByteVec 32
            (pubBytes interp (Symbolic.Proofs.Keygen.PqPartyInvN.peerIkSecOf ks c.party))⟩⟩ :=
          peerId_eq_of_trusts_snd hP.peerId_eq htrust
        let g_st' : GhostState HwBytes := { g_st with session := s' }
        let st' : PqParty := { st with session := some (x, g_st') }
        have hst'_eq : st_out = st' := by
          rw [hst_out_eq, hrem_eq_peer]
          have hpid : st.peerId = some ⟨⟨CryptoGames.MLKEM.toByteVec 32
              (pubBytes interp (Symbolic.Proofs.Keygen.PqPartyInvN.peerIkSecOf ks c.party))⟩⟩ := hP.peerId_eq
          cases st; simp only at hpid; subst hpid; rfl
        rw [hst'_eq] at hodeq
        simp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor,
          Option.map_some, CryptoVerification.SignalSession.observe] at hodeq
        obtain ⟨hcode_eq, hout_eq, hdeq_st', hpub'⟩ := scrubDir_after_send_ok realPEParams
          ks.aliceAddr ks.bobAddr hpeer_valid hsess hklr hin hbundle hcoins_toList hodeq
        subst hcode_eq; subst out
        -- 4. Turn-level invariants: PartyInvFor, PqDirInvFor, PqxdhPartyInSpecDomainFor, records, COooAll, bobKyberNone, bobActiveBk, sendsFit, sentMatch
        have hdeq'_pair : CryptoVerification.SignalSession.DirReadEquiv
            (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
            (CryptoVerification.SignalSession.filesOf
              (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
                (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
                (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
                st')) := by
          simpa only [st', hmy_eq, hpr_eq] using hdeq_st'
        have hP' : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted c.party st'
            (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files) :=
          partyInvFor_of_send_step hwf hP hwf_st hsess henc hdeq'_pair hpub'
        have hwf_st' : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st' :=
          wfPqFor_of_send_step hwf.2.1 hwf_st hsess henc
        have hdirInv' : Symbolic.Proofs.Keygen.SlotEnv.PqDirInvFor interp realPEParams ks
            (t.after ks c 0 wire files) accepted :=
          pqDirInvFor_of_send_step hwf hcmd hparty hbo hInv.dirInv hP'
        let rec₀ : HwBytes := CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st
        let rec₁ : HwBytes := CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_st'
        have hrec₀ : t.records ks c.party = some rec₀ := by
          rw [Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hP, hsess]; rfl
        have hrec₁ : (t.after ks c 0 wire files).records ks c.party = some rec₁ := by
          have hP'_after : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted
              c.party st' ((t.after ks c 0 wire files).dirs c.party) := by
            simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after] using hP'
          rw [Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hP'_after]; rfl
        have hrec_ne : ∀ q, q ≠ c.party → (t.after ks c 0 wire files).records ks q = t.records ks q := by
          intro q hq
          unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.records
            DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
          simp [hq]
        let rr₀ : DY.Libsignal.Rust.RecordRec :=
          Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st)
        let rr₁ : DY.Libsignal.Rust.RecordRec :=
          Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending (Symbolic.Swarm.CREF.Cli.pqSession x g_st')
        have hrec₀_rb : rec₀ = DY.Libsignal.Composed.Refinement.recordBytes rr₀ :=
          encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf_st hsess
        have hrec₁_rb : rec₁ = DY.Libsignal.Composed.Refinement.recordBytes rr₁ :=
          encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf_st' rfl
        have hcanon₀ := recordCanonical_Q_of_wfPqFor hwf_st hsess
        have hcanon₁ := recordCanonical_Q_of_wfPqFor hwf_st' rfl
        have hinScope₁ := recordInScopeP_of_wfPqFor hwf_st' rfl
        have hscope₁ := recordScopeP_of_wfPqFor hwf_st' rfl
        have hrec₁_len_le : rec₁.length ≤ CryptoVerification.SignalSession.fileCapBytes := by
          have hmem : (CryptoVerification.SignalSession.sessionFile
              (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st'.party.other),
              rec₁) ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
                realPEParams ks.aliceAddr ks.bobAddr st' := by
            unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
            simp [st', rec₁]
          refine (hwf_st'.2.1 _ hmem).2 fun idx heq => ?_
          have hnp1 := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer_valid
          have hnp2 : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile idx) =
              ["last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys"] := by
            simpa [CryptoVerification.SignalSession.baseKeysFile] using
              Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
                (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") idx.toNat
                (by decide) (by decide) (by decide) (by decide)
          have hcon := congrArg Arm64.normalizePath heq
          rw [hnp1, hnp2] at hcon; simp at hcon
        have hrec₁_lt32 : rec₁.length < 2 ^ 32 - 2 ^ 20 := by
          unfold CryptoVerification.SignalSession.fileCapBytes at hrec₁_len_le; omega
        have hrec₁_lt62 : rec₁.length < 2 ^ 62 := by omega
        have hooo₀ : SpqrOooBounded g_st.session.pqRatchetState := by
          have h0 := hInv.oooAll c.party rec₀ hrec₀
          rw [hrec₀_rb, Symbolic.Swarm.CREF.CliPure.SndPure.pqStateOf_recordBytes_pure] at h0
          simpa only [rr₀, sessionToRecordRecPending_pqRatchetState,
            pqSession_pqRatchetState_eq] using h0
        have hpq₀_lt : g_st.session.pqRatchetState.length < 2 ^ 32 :=
          (recordScopeP_of_wfPqFor hwf_st hsess) _ rfl
        have hooo₁_pq : SpqrOooBounded newPq :=
          (realSpqr_send_growth g_st.session.pqRatchetState c.coins newPq salt? pqMsg
            hooo₀ hpq₀_lt hspqr_send).1
        have hoooAll' : Symbolic.Swarm.CREF.COooAll ((t.after ks c 0 wire files).records ks) := by
          intro q rec hq
          by_cases hqc : q = c.party
          · subst hqc
            rw [hrec₁] at hq; injection hq with hq'; subst hq'
            rw [hrec₁_rb, Symbolic.Swarm.CREF.CliPure.SndPure.pqStateOf_recordBytes_pure]
            simpa only [rr₁, sessionToRecordRecPending_pqRatchetState,
              pqSession_pqRatchetState_eq, g_st', hs'_eq] using hooo₁_pq
          · rw [hrec_ne q hqc] at hq
            exact hInv.oooAll q rec hq
        have hbobKyberNone' : Symbolic.Proofs.Keygen.SlotEnv.BobRecordKyberNoneKg ks
            (t.after ks c 0 wire files) := by
          intro rr hrr
          by_cases hcb : c.party = ks.bob
          · rw [← hcb, hrec₁, hrec₁_rb] at hrr
            have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective (Option.some.inj hrr).symm
            rw [normPending_sessionToRecordRecPending] at hnp
            rw [← normPending_pendingKyberPreKey_none_iff_snd rr, hnp]
            have hprev := hInv.bobKyberNone rr₀ (by rw [← hcb, hrec₀, hrec₀_rb])
            rw [sessionToRecordRecPending_pendingKyberPreKey, pqSession_pendingKyberPreKey_eq] at hprev ⊢
            simpa only [g_st', hs'_eq] using hprev
          · rw [hrec_ne ks.bob (Ne.symm hcb)] at hrr
            exact hInv.bobKyberNone rr hrr
        let ev : RunEvent := DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (0, wire))
        have hev_party : ev.party = c.party := rfl
        have hev_cmd : ev.cmd = .send peer := hcmd
        have hev_input : ev.input = c.stdin := by
          unfold ev DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg
            DY.Libsignal.Composed.Refinement.Keygen.runInputKg
          rw [hcmd]
        have hev_coins : ev.coins = c.coins := rfl
        have hev_exit : ev.exit = some (0, wire) := rfl
        have hbobBk_snoc : DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg ks (evs ++ [.run ev]) =
            DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg ks evs := by
          rw [Symbolic.Proofs.Keygen.SlotEnv.activeBobBaseKeyKg_snoc_run]
          unfold nextBobBaseKeyKg
          simp [hev_cmd]
        have hids_snoc : Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg (evs ++ [.run ev]) =
            Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs := by
          rw [Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg_snoc_run]
          unfold Symbolic.Proofs.Keygen.SlotEnv.nextBundleIdsOfEventKg
            DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg
          simp [hev_exit, hev_cmd]
        have hbobActiveBk' :
            ((t.after ks c 0 wire files).records ks ks.bob = none →
              DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg ks (evs ++ [.run ev]) = none) ∧
            (∀ rr : DY.Libsignal.Rust.RecordRec,
              (t.after ks c 0 wire files).records ks ks.bob = some (DY.Libsignal.Composed.Refinement.recordBytes rr) →
              DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg ks (evs ++ [.run ev]) =
                some rr.current.aliceBaseKey) := by
          rw [hbobBk_snoc]
          by_cases hcb : c.party = ks.bob
          · constructor
            · intro hnone; rw [← hcb, hrec₁] at hnone; cases hnone
            · intro rr hrr
              rw [← hcb, hrec₁, hrec₁_rb] at hrr
              have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective (Option.some.inj hrr).symm
              rw [normPending_sessionToRecordRecPending] at hnp
              have h0 := hInv.bobActiveBk.2 rr₀ (by rw [← hcb, hrec₀, hrec₀_rb])
              rw [h0]
              congr 1
              have habk := congrArg (fun r => r.current.aliceBaseKey) hnp
              rw [normPending_aliceBaseKey_snd] at habk
              rw [habk]
              simp only [rr₀, sessionToRecordRecPending_aliceBaseKey, pqSession_aliceBaseKey_eq]
          · rw [hrec_ne ks.bob (Ne.symm hcb)]
            exact hInv.bobActiveBk
        have hwire_lt : wire.length < 2 ^ 64 :=
          Symbolic.Swarm.CREF.Cli.Slots.pqSendModelFor_wire_lt_2_64 hwf_st hsess hstdin_lt hmod
        have hsendsFit' : Symbolic.Proofs.Keygen.SlotEnv.SendsFitKg (evs ++ [.run ev]) :=
          Symbolic.Proofs.Keygen.SlotEnv.sendsFitKg_snoc_run hInv.sendsFit fun _ out' _ hex => by
            rw [hev_exit] at hex
            have hout' : wire = out' := congrArg Prod.snd (Option.some.inj hex)
            exact hout' ▸ hwire_lt
        have hsentMatch' : (t.after ks c 0 wire files).sent =
            Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg (evs ++ [.run ev]) := by
          rw [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg_append, ← hInv.sentMatch]
          unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
          simp only [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg, hcmd, hev_cmd, hev_exit, List.append_nil]
        have hinner_lt : innerMsg.serialized.length < 2 ^ 64 := by
          have h := Symbolic.Swarm.CREF.Cli.Slots.messageEncrypt_pq_serialized_lt_for hstdin_lt henc
          omega
        -- 5. ReachPqInvPure facts, rec₀ length bound, and sentBodyKg extraction
        have hreach_pure := Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf_st hsess
        have h_rr₀_prev : rr₀.previous = [] := sessionToRecordRecPending_previous _
        have h_ver4 : g_st.session.sessionVersion = 4#32 := hreach_pure.1.1
        have hloc_me : g_st.session.localIdentity =
            ⟨(CryptoVerification.E2E.keyPairOf realPEParams.C st.me.idPriv).publicKey⟩ :=
          hreach_pure.1.2.2.2.1
        have hts0_x : x.pending.timestamp = 0#64 := hreach_pure.1.2.2.2.2.2.2.2.1
        have hkyb_len : ∀ k, x.kyber = some k → k.ciphertext.length = 1569 :=
          hreach_pure.1.2.2.2.2.2.2.2.2.2.2
        have hrec₀_lt32 : rec₀.length < 2 ^ 32 - 2 ^ 20 := by
          have hmem : (CryptoVerification.SignalSession.sessionFile
              (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other),
              rec₀) ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
                realPEParams ks.aliceAddr ks.bobAddr st := by
            unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
            simp [hsess, rec₀]
          have hle := (hwf_st.2.1 _ hmem).2 fun idx heq => by
            have hnp1 := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer_valid
            have hnp2 : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile idx) =
                ["last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys"] := by
              simpa [CryptoVerification.SignalSession.baseKeysFile] using
                Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
                  (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") idx.toNat
                  (by decide) (by decide) (by decide) (by decide)
            have hcon := congrArg Arm64.normalizePath heq
            rw [hnp1, hnp2] at hcon; simp at hcon
          dsimp only at hle
          unfold CryptoVerification.SignalSession.fileCapBytes at hle; omega
        have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by omega
        have h_sent_body_and_case :
            (g_st.session.pendingPreKey = false →
              sentBodyKg wire = some innerMsg.serialized) ∧
            (g_st.session.pendingPreKey = true →
              c.party = ks.alice ∧
              ∃ kpk, x.kyber = some kpk ∧
                sentBodyKg wire = some innerMsg.serialized) := by
          constructor
          · intro hppF
            have hw : wire = wireWhisperTag :: innerMsg.serialized := by
              rw [hwire_eq]; simp [hppF]; rfl
            rw [hw]; exact sentBodyKg_whisper_wire _
          · intro hppT
            obtain ⟨g₀, ss₀, vis₀, hE₀, hnrc₀⟩ := hInv.witness
            have hi₀ := hInv.clean g₀ ss₀ vis₀ hE₀ hnrc₀
            have hrc₀ := hi₀.recCanon c.party rec₀ hrec₀
            rcases hrc₀ with ⟨hsteady, _⟩ | ⟨hca, halice⟩ | ⟨rr', hrb', hprev', _⟩
            · exfalso
              obtain ⟨sess₀, hcan_s, _, _, _, _, hpp_none, _, _⟩ := hsteady hrec₀_lt32
              have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
              have hpp_eq := congrArg (fun r => r.current.pendingPreKey) heq_rr
              rw [sessionToRecordRecPending_pendingPreKey, sessionToRecordRecPending_pendingPreKey,
                  pqSession_pendingPreKey_eq, hppT, hpp_none] at hpp_eq
              simp at hpp_eq
            · obtain ⟨sess₀, _, _, _, kpk₀, _, _, _, _, _, ct₀,
                hcan_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                hkpk_s, hct_s, _⟩ := halice
              have heq_rr := recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s
              have hkyb_eq := congrArg (fun r => r.current.pendingKyberPreKey) heq_rr
              rw [sessionToRecordRecPending_pendingKyberPreKey, sessionToRecordRecPending_pendingKyberPreKey,
                  pqSession_pendingKyberPreKey_eq, hppT, hkpk_s] at hkyb_eq
              simp only [↓reduceIte] at hkyb_eq
              cases hxk : x.kyber with
              | none => rw [hxk] at hkyb_eq; cases hkyb_eq
              | some kpk =>
                rw [hxk] at hkyb_eq
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkyb_eq
                have hkpk_eq0 := encPendingKyber_inj_snd hkyb_eq.1
                refine ⟨hca, kpk, rfl, ?_⟩
                have hsendAddrs : g_st.session.encryptAddresses
                    ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party) =
                    some (serializeAddresses ks.aliceAddr ks.bobAddr) := by
                  have hgp : g_st.party = .A := by
                    have := (hP.session_reach x g_st hsess).2
                    rw [this, hP.party_eq, hca]; simp [Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf]
                  unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses
                  simp only [hppT, ↓reduceIte, hgp, pqxdhSessionParamsFor]
                  exact LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
                    hwf.2.1.1 hwf.2.1.2.1
                have hw_eq : wire = wirePrekeyTag ::
                    (PreKeySignalMessage.new 4#8 x.localRegistrationId x.pending.preKeyId
                      x.pending.signedPreKeyId (some ⟨kpk.preKeyId, kyberKey (gamma interp (realOpaqueSem interp) g₀ ct₀)⟩)
                      x.pending.baseKey g_st.session.localIdentity innerMsg).serialized := by
                  rw [hwire_eq]; simp only [hppT, ↓reduceIte]
                  unfold firstMessageBody
                  rw [hxk]
                  have hv : g_st.session.version = 4#32 := by
                    simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
                  rw [hkpk_eq0]; simp only [Option.map_some, hv, hct_s]; rfl
                have hinner_eq' : innerMsg = SignalMessage.new realCrypto.F protoSignalCodec 4#8
                    ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
                    (some (serializeAddresses ks.aliceAddr ks.bobAddr))
                    sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
                    (aesCbcEncrypt realCrypto.E
                      ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
                      ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
                    g_st.session.localIdentity remote pqMsg := by
                  rw [hinner_eq, hsendAddrs]
                  have hv : g_st.session.version = 4#32 := by
                    simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
                  rw [hv]; rfl
                rw [hw_eq, hinner_eq'] at hwire_lt ⊢
                exact sentBodyKg_pending_wire_for realCrypto.F x.localRegistrationId x.pending.preKeyId
                  x.pending.signedPreKeyId kpk.preKeyId (gamma interp (realOpaqueSem interp) g₀ ct₀)
                  (serializeAddresses ks.aliceAddr ks.bobAddr) x.pending.baseKey
                  g_st.session.localIdentity remote
                  ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).macKey
                  sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter
                  (aesCbcEncrypt realCrypto.E
                    ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).cipherKey
                    ((sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?).iv c.stdin)
                  pqMsg (serializeAddresses_length_for hwf.2.1) hwire_lt
            · exfalso
              rw [hrec₀_rb] at hrb'
              have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb'
              have hprev_eq := congrArg DY.Libsignal.Rust.RecordRec.previous hnp
              rw [normPending_previous_snd, normPending_previous_snd, h_rr₀_prev] at hprev_eq
              exact hprev' hprev_eq.symm
        have hsent_body : sentBodyKg wire = some innerMsg.serialized := by
          cases hpp : g_st.session.pendingPreKey
          · exact h_sent_body_and_case.1 hpp
          · obtain ⟨_, _, _, hsb⟩ := h_sent_body_and_case.2 hpp
            exact hsb
        have hsent_after : (t.after ks c 0 wire files).sent = t.sent ++ [innerMsg.serialized] := by
          unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
          simp [hcmd, hsent_body]
        have hloc_ik_of_alice : c.party = ks.alice →
            g_st.session.localIdentity.serialize =
              ecKey (pubBytes interp (keygenIkSec ks.coinsA)) := fun hca => by
          have hmeA := hP.me_eq
          rw [hca] at hmeA
          simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, ↓reduceIte] at hmeA
          have hsl_len : (DY.Libsignal.Composed.Refinement.slice ks.coinsA 0 32).length = 32 := by
            unfold DY.Libsignal.Composed.Refinement.slice
            rw [List.length_take, List.length_drop, hwf.2.2.2.2.1]
            unfold DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen; omega
          have h_id_eq : g_st.session.localIdentity.publicKey.bytes.toList =
              pubBytes interp (keygenIkSec ks.coinsA) := by
            rw [hloc_me, hmeA]
            exact keyPairOf_pubKey_clamp_eq_pubBytes_snd hagree hsl_len
          unfold IdentityKey.serialize PublicKey.serialize ecKey
          rw [h_id_eq]; rfl
        have h_pending_case : g_st.session.pendingPreKey = true →
            c.party = ks.alice ∧ ∃ kpk, x.kyber = some kpk := fun hppT => by
          obtain ⟨hca, kpk, hxk, _⟩ := h_sent_body_and_case.2 hppT
          exact ⟨hca, kpk, hxk⟩
        -- 6. Build the StepInvKg structure: witness + clean
        exact
          { dirInv := hdirInv'
            oooAll := hoooAll'
            bobKyberNone := hbobKyberNone'
            bobActiveBk := hbobActiveBk'
            sendsFit := hsendsFit'
            sentMatch := hsentMatch'
            witness := send_step_witness hagree hwf hInv hcmd hcoins_len hsent_lt hP hsess
              hsc_eq hrem_eq hspqr_send hinner_eq hwire_eq hrec₀ hrec₀_rb hcanon₀ hrec₀_lt32
              hinner_lt h_ver4 hts0_x hkyb_len h_pending_case hloc_ik_of_alice
            clean := send_step_clean hagree hwf hInv hcmd hcoins_len hbo hP hsess hdeq'_pair
              hpub' hsc_eq hrem_eq hspqr_send hnextCk hinner_eq hs'_eq hwire_eq hrec₀ hrec₁
              hrec_ne hrec₀_rb hrec₁_rb hrec₀_lt32 hrec₁_lt32 hrec₁_lt62 hcanon₀ hcanon₁
              hinScope₁ hscope₁ hooo₁_pq hinner_lt h_ver4 hts0_x hkyb_len h_pending_case
              hloc_ik_of_alice hsent_after hids_snoc }




end Symbolic.Proofs.Keygen.SlotSend
