/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# Image-Free Computational Witness for `Natural/Bug39` (`NatTail.Nat39Witness`)

Constructs a valid version-4 `SignalMessage` (`nat39MsgBytes`) whose version byte is `0x40`
(`hi nibble = 4 = currentVersion`, `lo nibble = 0 < 3`):
- The clean spec accepts `2 || nat39MsgBytes` on `natStA1` via `pqRecvWhisperModel`, returning
  `some (some (st', [0x42#8]))` (so `pqxdhExpectedOutcome` exits `0` with stdout `[0x42#8]`).
- Under `Natural/Bug39` (`value[0] & 0x0F` instead of `value[0] >> 4`), `SignalMessage::try_from`
  extracts version `0 < 3` (`LegacyCiphertextVersion(0)`) and rejects with exit code `1`.
- `binaryRefinementRefuted_of_recv_whisper_ne` lifts any exit-`1` execution of `cliRun elf` on
  `nat39RecvInp` to `BugInjection.Computational.BinaryRefinementRefuted`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.Nat39Witness

open Arm64.Process (ElfImage)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageType Mut ProtoSignalMessage PublicKey
  SessionState SignalMessage TripleRatchet aesCbcDecrypt aesCbcEncrypt
  computeMac currentVersion macLength preKyberVersion
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chain V1State pbToPqRatchetState spqrDeps spqrHkdfWith
  spqrV1 spqrV1_eq
)
open CryptoVerification.E2E (
  Bytes UnreachedPqxdhPrimitives keyPairOf pqxdhSpqrSession wireWhisper
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain cliRun
  partyAddress pqRecvInputs pqRecvWhisperModel pqxdhExpectedOutcome
  realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open CryptoVerification.LibsignalSession (
  publicKey_deserialize_serialize publicKey_serialize_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (
  aes256Dec_aes256Enc
)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  initPbA natBundleB natGA natMeA natStA1 natXA
  nat_init_spec nat_spqrDecodeState_initA nat_stA1_in_domain
)

/-! ## 1. Single-Call `recv` Whisper Refutation Carrier -/

/-- A single `recv` whisper (`2 || c`) execution on a domain-valid `PqParty` with
`(wireWhisper :: c).length ≤ stdinCapBytes` whose `cliRun elf` outcome differs from
`pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recv_whisper_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hcCap : (wireWhisper :: c).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
      scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hSpec := (hCorr dummyX).1
  have hcLt : c.length < 2 ^ 32 := by
    have hcap : stdinCapBytes < 2 ^ 32 := by decide
    simp only [List.length_cons] at hcCap
    omega
  have hRecv := (hSpec st hDom).2.2.1 c rc hcLt
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wireWhisper :: c).length > stdinCapBytes := Nat.not_lt.mpr hcCap
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

/-! ## 2. Concrete Version-`0x40` Whisper Message (`nat39MsgBytes`) -/

/-- Valid 4-byte V1 SPQR message (`version = 1, epoch = 1, index = 0, payload = .none`). -/
@[expose] def nat39PqMsg : List (BitVec 8) := [1#8, 1#8, 0#8, 0#8]

/-- Concrete 1-byte plaintext (`"B"`). -/
@[expose] def nat39Plaintext : List (BitVec 8) := [0x42#8]

private noncomputable def nat39Ck0 : BitVec 256 :=
  Classical.choose (Classical.choose_spec nat_init_spec)

private theorem nat39_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : CryptoGames.LibsignalSession.KeyPair),
      natGA.party = .A ∧
      natGA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩
            ⟨⟨natBundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨nat39Ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  have h := Classical.choose_spec (Classical.choose_spec nat_init_spec)
  obtain ⟨pqr0, ephA, _, hp, _, hs⟩ := h
  exact ⟨Classical.choose nat_init_spec, pqr0, ephA, hp, hs⟩

private noncomputable def nat39IdA : IdentityKey :=
  ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩

private noncomputable def nat39IdB : IdentityKey :=
  ⟨⟨natBundleB.idPub⟩⟩

private noncomputable def nat39Mk : CryptoGames.LibsignalSession.MessageKeys :=
  ((⟨nat39Ck0, 0#32⟩ : ChainKey).messageKeys realCrypto.F).generateKeys realCrypto.F none

private noncomputable def nat39Ct : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E nat39Mk.cipherKey nat39Mk.iv nat39Plaintext

private noncomputable def nat39Proto : ProtoSignalMessage :=
  { ratchetKey := some (⟨natBundleB.spkPub⟩ : PublicKey).serialize
    counter := some 0#32
    previousCounter := some 0#32
    ciphertext := some nat39Ct
    pqRatchet := some nat39PqMsg
    addresses := none }

/-- Pre-MAC bytes starting with version byte `0x40` (`0x40 >>> 4 = 4`, `0x40 &&& 0x0f = 0`). -/
private noncomputable def nat39Content : List (BitVec 8) :=
  0x40#8 :: protoSignalCodec.encode nat39Proto

private noncomputable def nat39Mac : List (BitVec 8) :=
  computeMac realCrypto.F nat39IdB nat39IdA nat39Mk.macKey nat39Content

/-- Concrete version-`0x40` `SignalMessage` wire bytes for `Natural/Bug39`. -/
noncomputable def nat39MsgBytes : List (BitVec 8) :=
  nat39Content ++ nat39Mac

/-- Concrete `recv` CLI input for `Natural/Bug39` (`2 || nat39MsgBytes`, coins `0`). -/
@[expose] noncomputable def nat39RecvInp : Inputs :=
  pqRecvInputs realPEParams natStA1 (wireWhisper :: nat39MsgBytes) 0#256

/-- `nat39RecvInp.argv` matches `Cmd.recv (partyAddress .B)`. -/
theorem nat39RecvInp_argv : nat39RecvInp.argv = (Cmd.recv (partyAddress .B)).argv := rfl

private theorem nat39Mac_length : nat39Mac.length = 8 := by
  unfold nat39Mac computeMac CryptoGames.HMAC.hmacSha256Trunc8
  have hfull : (CryptoGames.HMAC.hmacWith realCrypto.F (keyToBytes32 nat39Mk.macKey)
      ((CryptoGames.LibsignalSession.macIds nat39IdB nat39IdA).toList ++ nat39Content)).length =
      32 := by
    unfold CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
    have hmap : ∀ l : List (BitVec 32),
        (l.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have h4 : (CryptoGames.HMAC.toBEBytes 4 x).length = 4 := by
          simp [CryptoGames.HMAC.toBEBytes]
        omega
    rw [hmap, List.Vector.toList_length]
  rw [List.length_take, hfull]; decide

private theorem nat39Ct_length : nat39Ct.length = 16 := by
  unfold nat39Ct
  rw [CryptoVerification.E2E.aesCbcEncrypt_length]
  decide

private theorem encodeBytesField_length_le (tag : Nat) (bs : List (BitVec 8)) :
    (CryptoVerification.LibsignalProtoCodec.encodeBytesField tag (some bs)).length ≤
      bs.length + 20 := by
  unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
  unfold CryptoVerification.LibsignalProtoCodec.encodeKey
    CryptoVerification.LibsignalProtoCodec.WireType.toNat
  have h1 := CryptoVerification.E2E.encodeVarint_length_le
    (BitVec.ofNat 64 (tag * 8 + 2))
  have h2 := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 bs.length)
  simp only [List.length_append]
  omega

private theorem encodeUint32Field_length_le (tag : Nat) (v : BitVec 32) :
    (CryptoVerification.LibsignalProtoCodec.encodeUint32Field tag (some v)).length ≤ 20 := by
  unfold CryptoVerification.LibsignalProtoCodec.encodeUint32Field
  unfold CryptoVerification.LibsignalProtoCodec.encodeKey
    CryptoVerification.LibsignalProtoCodec.WireType.toNat
  have h1 := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 (tag * 8))
  have h2 := CryptoVerification.E2E.encodeVarint_length_le (v.zeroExtend 64)
  simp only [List.length_append, Nat.add_zero]
  omega

/-- Pure byte-length and version-nibble properties of `nat39MsgBytes`. -/
theorem nat39_msgBytes_props :
    9 ≤ nat39MsgBytes.length ∧
    (nat39MsgBytes.headD 0#8 &&& 0x0f#8) < 3#8 ∧
    nat39MsgBytes.length < 2 ^ 30 ∧
    (wireWhisper :: nat39MsgBytes).length ≤ stdinCapBytes := by
  have hhead : nat39MsgBytes.headD 0#8 = 0x40#8 := by
    simp [nat39MsgBytes, nat39Content]
  have hlen_ge : 9 ≤ nat39MsgBytes.length := by
    simp only [nat39MsgBytes, nat39Content, List.length_append, List.length_cons, nat39Mac_length]
    omega
  have hproto_le : (protoSignalCodec.encode nat39Proto).length ≤ 256 := by
    dsimp only [protoSignalCodec, CryptoVerification.LibsignalProtoCodec.encode, nat39Proto]
    have h1 := encodeBytesField_length_le 1 (⟨natBundleB.spkPub⟩ : PublicKey).serialize
    have h2 := encodeUint32Field_length_le 2 0#32
    have h3 := encodeUint32Field_length_le 3 0#32
    have h4 := encodeBytesField_length_le 4 nat39Ct
    have h5 := encodeBytesField_length_le 5 nat39PqMsg
    have h6 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 6 none).length = 0 := rfl
    have hrk : (⟨natBundleB.spkPub⟩ : PublicKey).serialize.length = 33 :=
      publicKey_serialize_length _
    have hct : nat39Ct.length = 16 := nat39Ct_length
    have hpq : nat39PqMsg.length = 4 := rfl
    simp only [List.length_append]
    omega
  have hlen_le : nat39MsgBytes.length ≤ 300 := by
    simp only [nat39MsgBytes, nat39Content, List.length_append, List.length_cons, nat39Mac_length]
    omega
  refine ⟨hlen_ge, ?_, by omega, ?_⟩
  · rw [hhead]; decide
  · have hcap : stdinCapBytes = 1048576 := by decide
    simp only [List.length_cons]; omega

/-! ## 3. Clean Model Acceptance (`pqRecvWhisperModel` returns `some (some (_, [0x42#8]))`) -/

private theorem nat39_spqr_recv_aux
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (ak rk mk stBytes : Bytes)
    (hne : stBytes.isEmpty = false)
    (hdec : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stBytes =
      .ok (pbToPqRatchetState (initPbA ak rk mk))) :
    ∃ st', CryptoVerification.LibsignalSpqrV1.recv
      (spqrDeps F K) (spqrHkdfWith F)
      stBytes nat39PqMsg =
      .ok { state := st', key := none } := by
  have hdec' : CryptoVerification.LibsignalSpqrV1.Proto.decodeState stBytes =
      .ok (pbToPqRatchetState (initPbA ak rk mk)) := by
    dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState] at hdec
    rw [hne] at hdec
    simp only [Bool.false_eq_true, ↓reduceIte] at hdec
    dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.decodeState]
    cases hd : CryptoVerification.LibsignalSpqrV1.PqRatchetState.decode stBytes with
    | ok st => rw [hd] at hdec; exact congrArg Except.ok (Except.ok.inj hdec)
    | error e => rw [hd] at hdec; cases hdec
  have hds : CryptoVerification.LibsignalSpqrV1.decodeState
      (spqrDeps F K) stBytes =
      .ok (initPbA ak rk mk) := by
    unfold CryptoVerification.LibsignalSpqrV1.decodeState
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, spqrDeps, hdec',
      CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb,
      pbToPqRatchetState, initPbA, Option.map]
  unfold CryptoVerification.LibsignalSpqrV1.recv
  have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble nat39PqMsg =
      .ok { version := 1#8, epoch := 1#64, index := 0#32, remaining := [0#8] } := rfl
  rw [hpre]
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hds]
  simp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
    CryptoVerification.LibsignalSpqrV1.stateVersion, initPbA,
    CryptoVerification.LibsignalSpqrV1.Version.toU8,
    CryptoVerification.LibsignalSpqrV1.spqrDeps,
    CryptoVerification.LibsignalSpqrV1.Message.deserialize,
    CryptoVerification.LibsignalSpqrV1.MessageType.tryFromU8,
    CryptoVerification.LibsignalSpqrV1.States.from_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
    CryptoVerification.LibsignalSpqrV1.States.recv,
    CryptoVerification.LibsignalSpqrV1.chainFrom,
    CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation,
    CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
    Chain.new, Chain.recvKey, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Functor.map, Except.map,
    show (1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8 ↔ False by decide,
    show ¬ ((1#8 : BitVec 8) > 1#8) by decide,
    show ((1#8 : BitVec 8) != 1#8) = false from rfl,
    show ((1#8 : BitVec 8) == 0#8) = false from rfl,
    show ((1#8 : BitVec 8) == 1#8) = true from rfl,
    show ((1#64 : BitVec 64) == 0#64) = false from rfl,
    show ((1#64 : BitVec 64) - 1#64 == 0#64) = true from rfl,
    show ((0#32 : BitVec 32) == 0#32) = true from rfl,
    show ((0#8 : BitVec 8) == 0#8) = true from rfl,
    Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte,
    List.isEmpty_nil]
  exact ⟨_, rfl⟩

private theorem nat39_spqr_recv_gen
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (ak rk mk stBytes : Bytes)
    (hne : stBytes.isEmpty = false)
    (hdec : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stBytes =
      .ok (pbToPqRatchetState (initPbA ak rk mk))) :
    (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recvPanics stBytes nat39PqMsg = false ∧
    ∃ st', (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recv stBytes nat39PqMsg =
      .ok (st', none) := by
  obtain ⟨st', hrecv'⟩ := nat39_spqr_recv_aux F K ak rk mk stBytes hne hdec
  dsimp only [CryptoVerification.LibsignalSpqrV1.spqrV1Session,
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
  rw [spqrV1_eq]
  dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel,
    CryptoVerification.LibsignalSpqrV1.recvPanicsSaltB,
    CryptoVerification.LibsignalSpqrV1.recvPanicsB]
  rw [hrecv']
  exact ⟨rfl, ⟨st', rfl⟩⟩

private theorem nat39_spqr_recv_ok (pqr0 : BitVec 256) :
    (pqxdhSpqrSession realPEParams).recvPanics
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat39PqMsg = false ∧
    ∃ st', (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat39PqMsg = .ok (st', none) := by
  have hdec := nat_spqrDecodeState_initA pqr0
  dsimp only [pqxdhSpqrSession] at hdec ⊢
  generalize (CryptoVerification.LibsignalSpqrV1.spqrV1Session realPEParams.C.F
    realPEParams.Q.K).init .a2b pqr0 = stBytes at hdec ⊢
  have hne : stBytes.isEmpty = false := by
    cases stBytes with
    | nil =>
      have hnil : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState [] = .ok default := rfl
      rw [hnil] at hdec
      have hvn := congrArg (fun r => match r with
        | .ok s => s.versionNegotiation.isSome | .error _ => false) hdec
      dsimp only [pbToPqRatchetState, initPbA] at hvn
      cases hvn
    | cons _ _ => rfl
  exact nat39_spqr_recv_gen realPEParams.C.F realPEParams.Q.K _ _ _ stBytes hne hdec

private theorem nat39_tryFrom_ok :
    SignalMessage.tryFrom protoSignalCodec nat39MsgBytes =
      .ok { messageVersion := currentVersion
            senderRatchetKey := ⟨natBundleB.spkPub⟩
            counter := 0#32
            previousCounter := 0#32
            ciphertext := nat39Ct
            pqRatchet := nat39PqMsg
            addresses := none
            serialized := nat39MsgBytes } := by
  have hlen : ¬ nat39MsgBytes.length < macLength + 1 := by
    have := nat39_msgBytes_props.1
    dsimp only [macLength]; omega
  have hhead : nat39MsgBytes.headD 0 >>> 4 = currentVersion := by
    have h0 : nat39MsgBytes.headD 0 = 0x40#8 := by simp [nat39MsgBytes, nat39Content]
    rw [h0]; decide
  have hdec : protoSignalCodec.decode
      ((nat39MsgBytes.take (nat39MsgBytes.length - macLength)).drop 1) = some nat39Proto := by
    have htake : (nat39MsgBytes.take (nat39MsgBytes.length - macLength)).drop 1 =
        protoSignalCodec.encode nat39Proto := by
      dsimp only [nat39MsgBytes, nat39Content, macLength]
      rw [List.length_append, nat39Mac_length, Nat.add_sub_cancel, List.take_left]
      rfl
    rw [htake]
    refine CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip nat39Proto ?_
    intro v hv
    rcases hv with hv | hv | hv | hv
    · simp only [nat39Proto, Option.some.injEq] at hv
      subst hv; rw [publicKey_serialize_length]; decide
    · simp only [nat39Proto, Option.some.injEq] at hv
      subst hv; rw [nat39Ct_length]; decide
    · simp only [nat39Proto, Option.some.injEq] at hv
      subst hv; decide
    · simp only [nat39Proto] at hv; cases hv
  have h34 : ¬ currentVersion < preKyberVersion := by decide
  have h44 : ¬ currentVersion < currentVersion := by decide
  unfold SignalMessage.tryFrom
  simp only [hlen, hhead, h34, h44, hdec, nat39Proto, publicKey_deserialize_serialize,
    ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.getD_some]

/-- Clean `pqRecvWhisperModel` accepts `nat39MsgBytes` on `natStA1` and outputs `[0x42#8]`. -/
theorem nat39_whisper_model_ok :
    ∃ st', pqRecvWhisperModel realPEParams natStA1 nat39MsgBytes 0#256 =
      some (some (st', nat39Plaintext)) := by
  obtain ⟨pA, pqr0, ephA, hparty, hsess⟩ := nat39_init_spec
  obtain ⟨hpan, stPq', hspqrRecv⟩ := nat39_spqr_recv_ok pqr0
  unfold pqRecvWhisperModel
  dsimp only [natStA1]
  rw [nat39_tryFrom_ok]
  unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel
  rw [hsess]
  unfold SessionState.tryDecryptFromRecord
  have hva : ((((SessionState.new currentVersion
      { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
      { publicKey := { bytes := natBundleB.idPub } } pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨natBundleB.spkPub⟩ ⟨nat39Ck0, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage).version.toNat =
      currentVersion.toNat := rfl
  rw [hva]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hmac :
      ({ messageVersion := currentVersion
         senderRatchetKey := ⟨natBundleB.spkPub⟩
         counter := 0#32
         previousCounter := 0#32
         ciphertext := nat39Ct
         pqRatchet := nat39PqMsg
         addresses := none
         serialized := nat39MsgBytes } : SignalMessage).verifyMacWithAddresses realPEParams.C.F
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        { publicKey := { bytes := natBundleB.idPub } }
        { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
        nat39Mk.macKey = true := by
    unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
    have haddr : CryptoGames.LibsignalAead.addressCheckPasses none
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs
          natGA.party) = true := rfl
    have hsplit : nat39MsgBytes.take (nat39MsgBytes.length - macLength) = nat39Content ∧
        nat39MsgBytes.drop (nat39MsgBytes.length - macLength) = nat39Mac := by
      dsimp only [nat39MsgBytes, macLength]
      rw [List.length_append, nat39Mac_length, Nat.add_sub_cancel]
      exact ⟨List.take_left, List.drop_left⟩
    rw [haddr, hsplit.1, hsplit.2]
    change ((nat39Mac == nat39Mac) && true) = true
    simp
  have hdec_ct : aesCbcDecrypt realPEParams.C.D nat39Mk.cipherKey nat39Mk.iv nat39Ct =
      some nat39Plaintext :=
    CryptoVerification.E2E.aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc
      nat39Mk.cipherKey nat39Mk.iv nat39Plaintext
  have hmk_eq :
      (({ key := nat39Ck0, index := 0#32 } : ChainKey).messageKeys realPEParams.C.F).generateKeys
        realPEParams.C.F none = nat39Mk := rfl
  have htry_dec :
      (Mut.exec (SessionState.tryDecryptWithState realPEParams.C (pqxdhSpqrSession realPEParams)
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        { messageVersion := currentVersion
          senderRatchetKey := ⟨natBundleB.spkPub⟩
          counter := 0#32
          previousCounter := 0#32
          ciphertext := nat39Ct
          pqRatchet := nat39PqMsg
          addresses := none
          serialized := nat39MsgBytes }
        .whisper 0#256)
        ((((SessionState.new currentVersion
          { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
          { publicKey := { bytes := natBundleB.idPub } } pA.1
          ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨nat39Ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage)).1 = .ok nat39Plaintext ∧
      (Mut.exec (SessionState.tryDecryptWithState realPEParams.C (pqxdhSpqrSession realPEParams)
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        { messageVersion := currentVersion
          senderRatchetKey := ⟨natBundleB.spkPub⟩
          counter := 0#32
          previousCounter := 0#32
          ciphertext := nat39Ct
          pqRatchet := nat39PqMsg
          addresses := none
          serialized := nat39MsgBytes }
        .whisper 0#256)
        ((((SessionState.new currentVersion
          { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
          { publicKey := { bytes := natBundleB.idPub } } pA.1
          ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨nat39Ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage)).2.remoteIdentity =
        some nat39IdB := by
    have hrc_len : ¬ (CryptoGames.LibsignalSession.maxReceiverChains < 1) := by decide
    have hspqr_pan : (pqxdhSpqrSession realPEParams).recvPanics
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat39PqMsg = false := hpan
    dsimp only [SessionState.tryDecryptWithState, TripleRatchet.fromSessionState,
      SessionState.takeRatchetState, SessionState.takePqRatchetState,
      SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
      SessionState.setUnacknowledgedPreKeyMessage, TripleRatchet.decrypt,
      TripleRatchet.onRatchet, CryptoGames.LibsignalSession.zoom,
      CryptoGames.LibsignalSession.RatchetState.ensureReceiverChain,
      CryptoGames.LibsignalSession.RatchetState.findReceiverChainKey,
      CryptoGames.LibsignalSession.RatchetState.consumeMessageKey,
      CryptoGames.LibsignalSession.RatchetState.advanceChain,
      CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey,
      CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex,
      CryptoGames.LibsignalSession.ChainKey.nextChainKey,
      CryptoGames.LibsignalSession.liftE,
      Mut.exec, ExceptT.run, StateT.run, Id.run, Bind.bind, ExceptT.bind, ExceptT.mk,
      ExceptT.bindCont, Pure.pure, ExceptT.pure, StateT.bind, StateT.pure,
      get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM, ExceptT.lift,
      Functor.map, StateT.map]
    simp only [List.nil_append, List.length_singleton, hrc_len, ↓reduceIte,
      List.findIdx?, List.findIdx?.go, beq_self_eq_true, List.getElem?_cons_zero,
      List.set, CryptoGames.LibsignalSession.RatchetState.advanceChain,
      StateT.pure, StateT.bind, StateT.map, StateT.set, StateT.get,
      StateT.modifyGet, ExceptT.pure, ExceptT.bindCont,
      ExceptT.mk, Pure.pure, Bind.bind,
      hspqr_pan, Bool.false_eq_true, hspqrRecv,
      show ¬ ((0#32 : BitVec 32) < 0#32) by decide,
      show (0#32 - 0#32 : BitVec 32).toNat = 0 from rfl,
      show ¬ (CryptoGames.LibsignalSession.maxForwardJumps < (0 : Nat)) by decide,
      show ¬ ((0#32 : BitVec 32) = BitVec.allOnes 32) by decide,
      hmk_eq, hmac, Bool.not_true, hdec_ct]
    exact ⟨trivial, rfl⟩
  cases hres : Mut.exec (SessionState.tryDecryptWithState realPEParams.C (pqxdhSpqrSession realPEParams)
      ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
      { messageVersion := currentVersion
        senderRatchetKey := ⟨natBundleB.spkPub⟩
        counter := 0#32
        previousCounter := 0#32
        ciphertext := nat39Ct
        pqRatchet := nat39PqMsg
        addresses := none
        serialized := nat39MsgBytes }
      .whisper 0#256)
      ((((SessionState.new currentVersion
        { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
        { publicKey := { bytes := natBundleB.idPub } } pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨natBundleB.spkPub⟩ ⟨nat39Ck0, 0#32⟩).setSenderChain
        ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage) with
  | mk r updated =>
    rw [hres] at htry_dec
    rcases htry_dec with ⟨hr, hrem⟩
    subst hr
    dsimp only at hrem ⊢
    rw [hrem]
    have htr : natStA1.trusts nat39IdB = true := by
      simp [PqParty.trusts, natStA1, nat39IdB]
    dsimp only [natStA1] at htr
    dsimp only
    rw [htr]
    exact ⟨_, rfl⟩

/-- Any exit-`1` execution with empty stdout differs from `pqxdhExpectedOutcome` on `nat39RecvInp`. -/
theorem nat39_expected_ne_exit1 (fs : String → Option (List (BitVec 8))) :
    Outcome.exited 1 [] fs ≠
      pqxdhExpectedOutcome realPEParams nat39RecvInp
        (pqRecvWhisperModel realPEParams natStA1 nat39MsgBytes 0#256) := by
  obtain ⟨st', hmod⟩ := nat39_whisper_model_ok
  rw [hmod]
  intro h
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe,
    Option.map] at h
  cases h

end BugInjection.Proofs.Computational.NatTail.Nat39Witness
