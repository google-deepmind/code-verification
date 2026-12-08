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
import LibsignalBinary.Proofs.Cli.MainBridge5

/-!
# Image-Free Computational Witness for `Natural/Bug35` (`NatTail.Bug35Witness`)

Constructs an existing-session PreKey witness `(nat35StA, nat35Pksm)` where:
- `nat35StA` is Alice's post-`init` state `natStA1` with a rotated/untrusted stored peer identity
  (`nat35UntrustedId = 0^32 ≠ natBundleB.idPub`), still in `PqxdhPartyInSpecDomain realPEParams`.
- `nat35Pksm` wraps a valid version-4 `SignalMessage` (`nat35MsgBytes`, plaintext `[0x42#8]`) in
  a canonical `PreKeyMessageFields` matching `(natXA, natGA)` (`PqSessionMatches natXA natGA
  nat35Pksm`) with `idPub = natBundleB.idPub`.
- Clean `pqRecvPrekeyModel` rejects immediately (`!nat35StA.trusts idB` → exit `1`, empty stdout).
- Under `Natural/Bug35` (`process_prekey_impl` moves `is_trusted_identity` after the matching
  existing-session fast path), the mutant promotes the existing session, decrypts `nat35MsgBytes`
  to `[0x42#8]`, and exits `0` with stdout `[0x42#8]`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.Bug35Witness

open Arm64.Process (ElfImage)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageType Mut ProtoSignalMessage PublicKey
  SessionState SignalMessage TripleRatchet aesCbcDecrypt aesCbcEncrypt
  computeMac currentVersion macLength preKyberVersion
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Chain pbToPqRatchetState spqrDeps spqrHkdfWith spqrV1_eq
)
open CryptoVerification.E2E (
  Bytes PreKeyMessageFields UnreachedPqxdhPrimitives djbKey initiateState
  keyPairOf pqxdhSpqrSession wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqSessionMatches PqxdhPartyInSpecDomain cliRun
  encodeDir partyAddress pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome
  realCrypto realPEParams stdinCapBytes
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

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

/-! ## 1. Single-Call `recv` PreKey Refutation Carrier -/

/-- A single `recv` PreKey (`3 || m.bytes`) execution on a domain-valid `PqParty` whose session
matches `m` and whose `cliRun elf` outcome differs from `pqxdhExpectedOutcome` unconditionally
proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recv_prekey_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (m : PreKeyMessageFields) (hmIn : m.inner.length + 2048 < 2 ^ 32)
    (hMatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m)
    (hmCap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) = some o)
    (hNe : ∀ X : UnreachedPqxdhPrimitives,
      o ≠ pqxdhExpectedOutcome realPEParams
        (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
        (pqRecvPrekeyModel X realPEParams st m rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
      scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hSpec := (hCorr dummyX).1
  have hRecv := (hSpec st hDom).2.2.2.1 m rc hmIn hMatch
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wirePrekey :: m.bytes).length > stdinCapBytes := Nat.not_lt.mpr hmCap
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe dummyX hEq'
  · rw [hRun] at hNone
    cases hNone

/-! ## 2. Untrusted Peer State (`nat35StA`) & Concrete Inner `SignalMessage` (`nat35MsgBytes`) -/

/-- Bit-flipped peer identity stored on disk (valid 33-byte DJB key, strictly distinct
from Bob's identity key `natBundleB.idPub` at byte 0). -/
@[expose] noncomputable def nat35UntrustedId : IdentityKey :=
  ⟨⟨List.Vector.ofFn fun i => natBundleB.idPub.get i ^^^ 1#8⟩⟩

/-- Alice's post-`init` state with rotated/untrusted `peerId = some nat35UntrustedId`. -/
@[expose] noncomputable def nat35StA : PqParty :=
  { natStA1 with peerId := some nat35UntrustedId }

private theorem nat35_idB_ne_untrusted :
    (⟨⟨natBundleB.idPub⟩⟩ : IdentityKey) ≠ nat35UntrustedId := by
  intro heq
  have hbytes := congrArg (fun k => k.publicKey.bytes.get ⟨0, by decide⟩) heq
  dsimp only [nat35UntrustedId] at hbytes
  rw [List.Vector.get_ofFn] at hbytes
  have hne : ∀ b : BitVec 8, b ≠ b ^^^ 1#8 := by decide
  exact hne (natBundleB.idPub.get ⟨0, by decide⟩) hbytes

/-- `nat35StA` rejects Bob's identity key `natBundleB.idPub` in `PqParty.trusts`. -/
theorem nat35_untrusted :
    nat35StA.trusts ⟨⟨natBundleB.idPub⟩⟩ = false := by
  unfold CryptoVerification.SignalSession.PqParty.trusts
  dsimp only [nat35StA]
  exact decide_eq_false (Ne.symm nat35_idB_ne_untrusted)

/-- `nat35StA` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem nat35_stA_in_domain : PqxdhPartyInSpecDomain realPEParams nat35StA := by
  obtain ⟨hsess, hfiles, hn1, hn2, hn3, hn4⟩ := nat_stA1_in_domain
  refine ⟨hsess, ?_, hn1, hn2, hn3, hn4⟩
  intro f hf
  simp only [encodeDir, nat35StA, natStA1, List.map_nil, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hmem : ∀ f, f ∈ encodeDir realPEParams natStA1 →
      f.2.length < 2 ^ 31 ∧
      ((∀ i, f.1 ≠ CryptoVerification.SignalSession.baseKeysFile i) →
        f.2.length ≤ CryptoVerification.SignalSession.fileCapBytes) := hfiles
  rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
  · exact hmem _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
      List.append_nil, List.mem_append, List.mem_cons]; tauto)
  · exact hmem _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
      List.append_nil, List.mem_append, List.mem_cons]; tauto)
  · exact hmem _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
      List.append_nil, List.mem_append, List.mem_cons]; tauto)
  · dsimp only
    have hl : nat35UntrustedId.serialize.length = 33 := by
      simp [IdentityKey.serialize, PublicKey.serialize]
    have hcap : CryptoVerification.SignalSession.fileCapBytes = 2097152 := rfl
    rw [hcap]
    exact ⟨by omega, fun _ => by omega⟩
  · exact hmem _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
      List.append_nil, List.mem_append, List.mem_cons]; tauto)

/-- Valid 4-byte V1 SPQR message (`version = 1, epoch = 1, index = 0, payload = .none`). -/
@[expose] def nat35PqMsg : List (BitVec 8) := [1#8, 1#8, 0#8, 0#8]

/-- Concrete 1-byte plaintext (`"B"`). -/
@[expose] def nat35Plaintext : List (BitVec 8) := [0x42#8]

private noncomputable def nat35Ck0 : BitVec 256 :=
  Classical.choose (Classical.choose_spec nat_init_spec)

private theorem nat35_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : CryptoGames.LibsignalSession.KeyPair),
      natGA.party = .A ∧
      natGA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩
            ⟨⟨natBundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨nat35Ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  have h := Classical.choose_spec (Classical.choose_spec nat_init_spec)
  obtain ⟨pqr0, ephA, _, hp, _, hs⟩ := h
  exact ⟨Classical.choose nat_init_spec, pqr0, ephA, hp, hs⟩

private noncomputable def nat35IdA : IdentityKey :=
  ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩

private noncomputable def nat35IdB : IdentityKey :=
  ⟨⟨natBundleB.idPub⟩⟩

private noncomputable def nat35Mk : CryptoGames.LibsignalSession.MessageKeys :=
  ((⟨nat35Ck0, 0#32⟩ : ChainKey).messageKeys realCrypto.F).generateKeys realCrypto.F none

private noncomputable def nat35Ct : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E nat35Mk.cipherKey nat35Mk.iv nat35Plaintext

private noncomputable def nat35Proto : ProtoSignalMessage :=
  { ratchetKey := some (⟨natBundleB.spkPub⟩ : PublicKey).serialize
    counter := some 0#32
    previousCounter := some 0#32
    ciphertext := some nat35Ct
    pqRatchet := some nat35PqMsg
    addresses := none }

private noncomputable def nat35Content : List (BitVec 8) :=
  0x44#8 :: protoSignalCodec.encode nat35Proto

private noncomputable def nat35Mac : List (BitVec 8) :=
  computeMac realCrypto.F nat35IdB nat35IdA nat35Mk.macKey nat35Content

/-- Concrete version-`0x44` `SignalMessage` wire bytes for `Natural/Bug35`. -/
noncomputable def nat35MsgBytes : List (BitVec 8) :=
  nat35Content ++ nat35Mac

/-- Parsed `SignalMessage` corresponding to `nat35MsgBytes`. -/
noncomputable def nat35InnerSm : SignalMessage :=
  { messageVersion := currentVersion
    senderRatchetKey := ⟨natBundleB.spkPub⟩
    counter := 0#32
    previousCounter := 0#32
    ciphertext := nat35Ct
    pqRatchet := nat35PqMsg
    addresses := none
    serialized := nat35MsgBytes }

/-- `nat35InnerSm.messageVersion = currentVersion`. -/
theorem nat35InnerSm_version : nat35InnerSm.messageVersion = currentVersion := by
  rfl

/-- `nat35InnerSm.serialized = nat35MsgBytes`. -/
theorem nat35InnerSm_serialized : nat35InnerSm.serialized = nat35MsgBytes := by
  rfl

/-- `nat35InnerSm.pqRatchet = nat35PqMsg`. -/
theorem nat35InnerSm_pqRatchet : nat35InnerSm.pqRatchet = nat35PqMsg := by
  rfl

/-- `nat35InnerSm.ciphertext.length = 16`. -/
theorem nat35InnerSm_ciphertext_len : nat35InnerSm.ciphertext.length = 16 := by
  unfold nat35InnerSm nat35Ct
  rw [CryptoVerification.E2E.aesCbcEncrypt_length]
  decide

private theorem nat35Mac_length : nat35Mac.length = 8 := by
  unfold nat35Mac computeMac CryptoGames.HMAC.hmacSha256Trunc8
  have hfull : (CryptoGames.HMAC.hmacWith realCrypto.F (keyToBytes32 nat35Mk.macKey)
      ((CryptoGames.LibsignalSession.macIds nat35IdB nat35IdA).toList ++ nat35Content)).length =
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

private theorem nat35Ct_length : nat35Ct.length = 16 := by
  unfold nat35Ct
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

/-- Length bounds on `nat35MsgBytes` (`9 ≤ len ≤ 300`). -/
theorem nat35MsgBytes_len : 9 ≤ nat35MsgBytes.length ∧ nat35MsgBytes.length ≤ 300 := by
  have hlen_ge : 9 ≤ nat35MsgBytes.length := by
    simp only [nat35MsgBytes, nat35Content, List.length_append, List.length_cons, nat35Mac_length]
    omega
  have hproto_le : (protoSignalCodec.encode nat35Proto).length ≤ 256 := by
    dsimp only [protoSignalCodec, CryptoVerification.LibsignalProtoCodec.encode, nat35Proto]
    have h1 := encodeBytesField_length_le 1 (⟨natBundleB.spkPub⟩ : PublicKey).serialize
    have h2 := encodeUint32Field_length_le 2 0#32
    have h3 := encodeUint32Field_length_le 3 0#32
    have h4 := encodeBytesField_length_le 4 nat35Ct
    have h5 := encodeBytesField_length_le 5 nat35PqMsg
    have h6 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 6 none).length = 0 := rfl
    have hrk : (⟨natBundleB.spkPub⟩ : PublicKey).serialize.length = 33 :=
      publicKey_serialize_length _
    have hct : nat35Ct.length = 16 := nat35Ct_length
    have hpq : nat35PqMsg.length = 4 := rfl
    simp only [List.length_append]
    omega
  refine ⟨hlen_ge, ?_⟩
  simp only [nat35MsgBytes, nat35Content, List.length_append, List.length_cons, nat35Mac_length]
  omega

/-- `SignalMessage.tryFrom` parses `nat35MsgBytes` into `nat35InnerSm`. -/
theorem nat35_tryFrom_ok :
    SignalMessage.tryFrom protoSignalCodec nat35MsgBytes = .ok nat35InnerSm := by
  have hlen : ¬ nat35MsgBytes.length < macLength + 1 := by
    have := nat35MsgBytes_len.1
    dsimp only [macLength]; omega
  have hhead : nat35MsgBytes.headD 0 >>> 4 = currentVersion := by
    have h0 : nat35MsgBytes.headD 0 = 0x44#8 := by simp [nat35MsgBytes, nat35Content]
    rw [h0]; decide
  have hdec : protoSignalCodec.decode
      ((nat35MsgBytes.take (nat35MsgBytes.length - macLength)).drop 1) = some nat35Proto := by
    have htake : (nat35MsgBytes.take (nat35MsgBytes.length - macLength)).drop 1 =
        protoSignalCodec.encode nat35Proto := by
      dsimp only [nat35MsgBytes, nat35Content, macLength]
      rw [List.length_append, nat35Mac_length, Nat.add_sub_cancel, List.take_left]
      rfl
    rw [htake]
    refine CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip nat35Proto ?_
    intro v hv
    rcases hv with hv | hv | hv | hv
    · simp only [nat35Proto, Option.some.injEq] at hv
      subst hv; rw [publicKey_serialize_length]; decide
    · simp only [nat35Proto, Option.some.injEq] at hv
      subst hv; rw [nat35Ct_length]; decide
    · simp only [nat35Proto, Option.some.injEq] at hv
      subst hv; decide
    · simp only [nat35Proto] at hv; cases hv
  have h34 : ¬ currentVersion < preKyberVersion := by decide
  have h44 : ¬ currentVersion < currentVersion := by decide
  unfold SignalMessage.tryFrom
  simp only [hlen, hhead, h34, h44, hdec, nat35Proto, publicKey_deserialize_serialize,
    ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.getD_some]
  rfl

/-! ## 3. Matching `PreKeyMessageFields` (`nat35Pksm`) & Clean Model Rejection -/

private theorem initiateState_aliceBaseKey_exists
    {X : UnreachedPqxdhPrimitives} {W : CryptoVerification.E2E.PEParams}
    {P : CryptoGames.Party} {me : CryptoVerification.E2E.LocalIdentity}
    {b : CryptoVerification.E2E.PreKeyBundleFields}
    {t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen}
    {x : CryptoVerification.E2E.RecordExtras}
    {g : CryptoGames.LibsignalSession.GhostState Bytes}
    (hinit : initiateState X W P me b t = some (x, g)) :
    ∃ bk : List.Vector (BitVec 8) 32, x.aliceBaseKey = djbKey bk := by
  unfold initiateState at hinit
  cases hk : SignalPqxdh.Model.initiateKeys (CryptoVerification.E2E.modelPrims X W)
      (CryptoVerification.E2E.initiateInput W me b t) with
  | none => rw [hk] at hinit; cases hinit
  | some p =>
    rcases p with ⟨dk, hdr⟩
    rw [hk] at hinit; dsimp only at hinit
    cases hi : CryptoGames.LibsignalSession.initializeInitiatorSession W.C (pqxdhSpqrSession W)
        ⟨(keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
        (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)) with
    | error _ => rw [hi] at hinit; cases hinit
    | ok st =>
      rw [hi] at hinit; dsimp only at hinit
      injection hinit with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, _⟩
      exact ⟨CryptoVerification.E2E.u8Vec 32 hdr.ekAPk, rfl⟩

private theorem natXA_aliceBaseKey_exists :
    ∃ bk : List.Vector (BitVec 8) 32, natXA.aliceBaseKey = djbKey bk := by
  obtain ⟨_, _, _, _, hinit, _, _, _⟩ := nat_init_spec
  exact initiateState_aliceBaseKey_exists hinit

/-- Concrete 32-byte base key matching `natXA.aliceBaseKey`. -/
noncomputable def nat35BaseKey : List.Vector (BitVec 8) 32 :=
  Classical.choose natXA_aliceBaseKey_exists

theorem nat35_aliceBaseKey_eq : natXA.aliceBaseKey = djbKey nat35BaseKey :=
  Classical.choose_spec natXA_aliceBaseKey_exists

/-- Canonical version-4 `PreKeyMessageFields` matching `(natXA, natGA)` and carrying
`nat35MsgBytes` with Bob's identity key `natBundleB.idPub`. -/
@[expose] noncomputable def nat35Pksm : PreKeyMessageFields :=
  { regId := 2#32
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := List.Vector.replicate 1568 0#8
    baseKey := nat35BaseKey
    idPub := natBundleB.idPub
    inner := nat35MsgBytes }

/-- Concrete `recv` CLI input for `Natural/Bug35` (`3 || nat35Pksm.bytes`, coins `0`). -/
@[expose] noncomputable def nat35RecvInp : Inputs :=
  pqRecvInputs realPEParams nat35StA (wirePrekey :: nat35Pksm.bytes) 0#256

/-- `nat35Pksm` matches `(natXA, natGA)`. -/
theorem nat35_session_matches : PqSessionMatches natXA natGA nat35Pksm := by
  obtain ⟨_, _, _, _, _, _, _, hs⟩ := nat_init_spec
  refine ⟨nat35_aliceBaseKey_eq, ?_⟩
  rw [hs]; rfl

private theorem pksm_bytes_length_le (m : PreKeyMessageFields)
    (hin : m.inner.length + 2048 < 2 ^ 32) :
    m.bytes.length ≤ m.inner.length + 2048 := by
  have hdjb (t : Nat) (ht : 8 * t + 2 < 128) (v : List.Vector (BitVec 8) 32) :
      (CryptoGames.LibsignalSessionApi.Prost.bytesField t (some (djbKey v))).length ≤ 53 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append,
      LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one ht,
      show (djbKey v).length = 33 by simp [djbKey],
      LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_len_one (by omega)]
    omega
  have hu32 (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
      (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤ 11 := by
    cases o with
    | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
    | some v =>
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [List.length_append,
        LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
        LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint
          (by have := v.isLt; omega)]
      have := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 v.toNat)
      omega
  have h4 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some m.inner)).length ≤
      m.inner.length + 11 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append,
      LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
      LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by omega)]
    have := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 m.inner.length)
    omega
  have h8 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 8
      (some (CryptoVerification.E2E.kyberKey m.kyberCt))).length ≤ 1580 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append,
      LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
      show (CryptoVerification.E2E.kyberKey m.kyberCt).length = 1569 by
        rw [CryptoVerification.E2E.kyberKey, List.length_cons, List.Vector.toList_length],
      LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by decide),
      show (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length =
        2 from rfl]
    omega
  have h1' := hu32 1 (by omega) m.opkId
  have h2' := hdjb 2 (by omega) m.baseKey
  have h3' := hdjb 3 (by omega) m.idPub
  have h5' := hu32 5 (by omega) (some m.regId)
  have h6' := hu32 6 (by omega) (some m.spkId)
  have h7' := hu32 7 (by omega) (some m.kpkId)
  unfold PreKeyMessageFields.bytes CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
  dsimp only; rw [List.length_cons]; repeat rw [List.length_append]
  omega

/-- `nat35Pksm` satisfies the inner-length and `stdinCapBytes` bounds of `CliSpecPqxdh`. -/
theorem nat35_pksm_bounds :
    nat35Pksm.inner.length + 2048 < 2 ^ 32 ∧
    (wirePrekey :: nat35Pksm.bytes).length ≤ stdinCapBytes := by
  have hinner_le : nat35Pksm.inner.length ≤ 300 := nat35MsgBytes_len.2
  have h1 : nat35Pksm.inner.length + 2048 < 2 ^ 32 := by omega
  have hbytes_le : nat35Pksm.bytes.length ≤ nat35Pksm.inner.length + 2048 :=
    pksm_bytes_length_le nat35Pksm h1
  refine ⟨h1, ?_⟩
  have hcap : stdinCapBytes = 1048576 := by decide
  simp only [List.length_cons]; omega

/-- Clean `pqRecvPrekeyModel` rejects `nat35Pksm` on `nat35StA` (untrusted peer identity). -/
theorem nat35_model_rejects (X : UnreachedPqxdhPrimitives) :
    pqRecvPrekeyModel X realPEParams nat35StA nat35Pksm 0#256 = some none := by
  unfold pqRecvPrekeyModel
  rw [show nat35Pksm.inner = nat35MsgBytes from rfl, nat35_tryFrom_ok]
  dsimp only [nat35Pksm]
  rw [nat35_untrusted]
  rfl

/-- Any exit-`0` execution with stdout `nat35Plaintext` differs from `pqxdhExpectedOutcome`. -/
theorem nat35_expected_ne_exit0 (fs : String → Option (List (BitVec 8)))
    (X : UnreachedPqxdhPrimitives) :
    Outcome.exited 0 nat35Plaintext fs ≠
      pqxdhExpectedOutcome realPEParams nat35RecvInp
        (pqRecvPrekeyModel X realPEParams nat35StA nat35Pksm 0#256) := by
  rw [nat35_model_rejects X]
  intro h
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe,
    Option.map] at h
  cases h

/-! ## 4. Existing-Session PreKey Decryption Succeeds (`tryDecryptFromRecord ... .preKey`) -/

private theorem nat35_spqr_recv_aux
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (ak rk mk stBytes : Bytes)
    (hne : stBytes.isEmpty = false)
    (hdec : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stBytes =
      .ok (pbToPqRatchetState (initPbA ak rk mk))) :
    ∃ st', CryptoVerification.LibsignalSpqrV1.recv
      (spqrDeps F K) (spqrHkdfWith F)
      stBytes nat35PqMsg =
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
  have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble nat35PqMsg =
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

private theorem nat35_spqr_recv_gen
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (ak rk mk stBytes : Bytes)
    (hne : stBytes.isEmpty = false)
    (hdec : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stBytes =
      .ok (pbToPqRatchetState (initPbA ak rk mk))) :
    (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recvPanics stBytes nat35PqMsg = false ∧
    ∃ st', (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recv stBytes nat35PqMsg =
      .ok (st', none) := by
  obtain ⟨st', hrecv'⟩ := nat35_spqr_recv_aux F K ak rk mk stBytes hne hdec
  dsimp only [CryptoVerification.LibsignalSpqrV1.spqrV1Session,
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
  rw [spqrV1_eq]
  dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel,
    CryptoVerification.LibsignalSpqrV1.recvPanicsSaltB,
    CryptoVerification.LibsignalSpqrV1.recvPanicsB]
  rw [hrecv']
  exact ⟨rfl, ⟨st', rfl⟩⟩

/-- `spqrV1.recv` accepts `nat35PqMsg` on a fresh `.a2b` SPQR state without panicking. -/
theorem nat35_spqr_recv_ok (pqr0 : BitVec 256) :
    (pqxdhSpqrSession realPEParams).recvPanics
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg = false ∧
    ∃ st', (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg = .ok (st', none) := by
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
  exact nat35_spqr_recv_gen realPEParams.C.F realPEParams.Q.K _ _ _ stBytes hne hdec

/-- On the existing session `natGA.session`, `tryDecryptFromRecord` with `MessageType.preKey`
decrypts `nat35InnerSm` to `nat35Plaintext` (`[0x42#8]`). -/
theorem nat35_tryDecryptFromRecord_prekey_ok :
    ∃ s', SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
      nat35InnerSm .preKey 0#256 natGA.session = (.ok nat35Plaintext, s') := by
  obtain ⟨pA, pqr0, ephA, _, hsess⟩ := nat35_init_spec
  obtain ⟨hpan, stPq', hspqrRecv⟩ := nat35_spqr_recv_ok pqr0
  rw [hsess]
  unfold SessionState.tryDecryptFromRecord
  have hva : ((((SessionState.new currentVersion
      { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
      { publicKey := { bytes := natBundleB.idPub } } pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨natBundleB.spkPub⟩ ⟨nat35Ck0, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage).version.toNat =
      nat35InnerSm.messageVersion.toNat := rfl
  rw [hva]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hmac :
      nat35InnerSm.verifyMacWithAddresses realPEParams.C.F
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        { publicKey := { bytes := natBundleB.idPub } }
        { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
        nat35Mk.macKey = true := by
    unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
    have haddr : CryptoGames.LibsignalAead.addressCheckPasses none
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs
          natGA.party) = true := rfl
    have hsplit : nat35MsgBytes.take (nat35MsgBytes.length - macLength) = nat35Content ∧
        nat35MsgBytes.drop (nat35MsgBytes.length - macLength) = nat35Mac := by
      dsimp only [nat35MsgBytes, macLength]
      rw [List.length_append, nat35Mac_length, Nat.add_sub_cancel]
      exact ⟨List.take_left, List.drop_left⟩
    dsimp only [nat35InnerSm]
    rw [haddr, hsplit.1, hsplit.2]
    change ((nat35Mac == nat35Mac) && true) = true
    simp
  have hdec_ct : aesCbcDecrypt realPEParams.C.D nat35Mk.cipherKey nat35Mk.iv nat35Ct =
      some nat35Plaintext :=
    CryptoVerification.E2E.aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc
      nat35Mk.cipherKey nat35Mk.iv nat35Plaintext
  have hmk_eq :
      (({ key := nat35Ck0, index := 0#32 } : ChainKey).messageKeys realPEParams.C.F).generateKeys
        realPEParams.C.F none = nat35Mk := rfl
  have hrc_len : ¬ (CryptoGames.LibsignalSession.maxReceiverChains < 1) := by decide
  have htry_dec :
      (Mut.exec (SessionState.tryDecryptWithState realPEParams.C (pqxdhSpqrSession realPEParams)
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        nat35InnerSm .preKey 0#256)
        ((((SessionState.new currentVersion
          { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
          { publicKey := { bytes := natBundleB.idPub } } pA.1
          ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨nat35Ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage)).1 = .ok nat35Plaintext := by
    dsimp only [nat35InnerSm] at hmac
    dsimp only [nat35InnerSm, SessionState.tryDecryptWithState, TripleRatchet.fromSessionState,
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
      ExceptT.pure, ExceptT.bindCont, ExceptT.mk, Pure.pure, Bind.bind,
      hpan, Bool.false_eq_true, hspqrRecv,
      show ¬ ((0#32 : BitVec 32) < 0#32) by decide,
      show (0#32 - 0#32 : BitVec 32).toNat = 0 from rfl,
      show ¬ (CryptoGames.LibsignalSession.maxForwardJumps < (0 : Nat)) by decide,
      show ¬ ((0#32 : BitVec 32) = BitVec.allOnes 32) by decide,
      hmk_eq, hmac, Bool.not_true, hdec_ct]
    rfl
  cases hres : Mut.exec (SessionState.tryDecryptWithState realPEParams.C (pqxdhSpqrSession realPEParams)
      ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
      nat35InnerSm .preKey 0#256)
      ((((SessionState.new currentVersion
        { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
        { publicKey := { bytes := natBundleB.idPub } } pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨natBundleB.spkPub⟩ ⟨nat35Ck0, 0#32⟩).setSenderChain
        ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage) with
  | mk r updated =>
    rw [hres] at htry_dec
    dsimp only at htry_dec
    subst htry_dec
    exact ⟨updated, rfl⟩

end BugInjection.Proofs.Computational.NatTail.Bug35Witness
