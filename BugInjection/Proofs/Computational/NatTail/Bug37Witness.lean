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
public import BugInjection.Proofs.Computational.NatTail.Bug35Witness
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.MainBridge3

/-!
# Image-Free Computational Witness for `Natural/Bug37` (`NatTail.Bug37Witness`)

Constructs a domain-valid `PqParty` state `nat37StA2` obtained by applying one valid
`ReachablePqxdhSession.recv` step (`nat35MsgBytes`, counter `0#32`, `MessageType.whisper`)
to Alice's post-`init` state `natStA1`. In `nat37StA2`:
- The receiver chain for `⟨natBundleB.spkPub⟩` has advanced to `chainKey.index = 1#32`
  with empty skipped-key cache.
- Replaying `nat35MsgBytes` (`counter = 0#32 < chain_index = 1#32`) under `Natural/Bug37`
  (`consume_message_key` evaluates `counter - chain_index` before checking
  `chain_index > counter`) triggers a checked-arithmetic `SIGABRT` panic with banner
  `double_ratchet.rs:213:20` / `"attempt to subtract with overflow"`.
- That banner is NOT in `cliAbortStderrBanners`, so `OutcomeMatchesProcess o out` fails
  for every `o : Outcome` (`cliRun elf nat37RecvInp = none`). Together with
  `¬ CliReachesSampleNttStuck elf nat37RecvInp`, this refutes `CliPqxdhBinaryCorrect`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.Bug37Witness

open Arm64.Process (ElfImage ProcessOutcome)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey MessageType Mut ProtoSignalMessage PublicKey SessionState
  SignalMessage TripleRatchet aesCbcDecrypt aesCbcEncrypt computeMac currentVersion macLength
)
open CryptoVerification.E2E (
  Bytes ReachablePqxdhSession UnreachedPqxdhPrimitives encodeRecordUnderExtras keyPairOf
  pqxdhSessionParams pqxdhSpqrSession wireWhisper
)
open CryptoVerification.SignalSession (
  CliReachesSampleNttStuck Inputs Outcome OutcomeMatchesProcess PqParty
  PqxdhPartyInSpecDomain cliAbortStderrBanners cliRun encodeDir partyAddress pqRecvInputs
  realCrypto realPEParams rustPanicBanner
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (
  aes256Dec_aes256Enc
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  reachablePqxdhSessionFor_partyAddress_iff
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  reachPqFor_encodeRecord_le_1209331_of_eq
)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  natBundleB natGA natMeA natStA1 natXA nat_init_spec nat_stA1_in_domain
)
open CryptoVerification.LibsignalSession (
  publicKey_deserialize_serialize publicKey_serialize_length
)
open BugInjection.Proofs.Computational.NatTail.Bug35Witness (
  nat35Plaintext nat35PqMsg nat35_spqr_recv_ok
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

/-! ## 1. Unmatched-Abort `recv` Whisper Refutation Carrier -/

/-- If `cliRun elf` produces `none` on a domain-valid whisper `recv` input AND the run
never reaches a stuck `SampleNTT` entry point, `BinaryRefinementRefuted bytes` holds. -/
theorem binaryRefinementRefuted_of_recv_whisper_unmatched {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hcLen : c.length < 2 ^ 32) (rc : BitVec 256)
    (hNone : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = none)
    (hNoStuck : ¬ CliReachesSampleNttStuck elf
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
      scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hSpec := (hCorr dummyX).1
  have hRecv := (hSpec st hDom).2.2.1 c rc hcLen
  rcases hRecv with ⟨o, hSome, _⟩ | ⟨_, hStuck⟩
  · rw [hNone] at hSome; cases hSome
  · exact hNoStuck hStuck

/-! ## 2. Step-1 Whisper Receive (`nat37GA2` / `nat37StA2`) -/

@[expose] noncomputable def nat37Ck0 : BitVec 256 :=
  Classical.choose (Classical.choose_spec nat_init_spec)

private theorem nat37_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : CryptoGames.LibsignalSession.KeyPair),
      natGA.party = .A ∧
      natGA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩
            ⟨⟨natBundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨nat37Ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  have h := Classical.choose_spec (Classical.choose_spec nat_init_spec)
  obtain ⟨pqr0, ephA, _, hp, _, hs⟩ := h
  exact ⟨Classical.choose nat_init_spec, pqr0, ephA, hp, hs⟩

@[expose] noncomputable def nat37IdA : IdentityKey :=
  ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩

@[expose] noncomputable def nat37IdB : IdentityKey :=
  ⟨⟨natBundleB.idPub⟩⟩

@[expose] noncomputable def nat37Mk : CryptoGames.LibsignalSession.MessageKeys :=
  ((⟨nat37Ck0, 0#32⟩ : ChainKey).messageKeys realCrypto.F).generateKeys realCrypto.F none

@[expose] noncomputable def nat37Ct : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E nat37Mk.cipherKey nat37Mk.iv nat35Plaintext

@[expose] noncomputable def nat37Proto : ProtoSignalMessage :=
  { ratchetKey := some (⟨natBundleB.spkPub⟩ : PublicKey).serialize
    counter := some 0#32
    previousCounter := some 0#32
    ciphertext := some nat37Ct
    pqRatchet := some nat35PqMsg
    addresses := none }

@[expose] noncomputable def nat37Content : List (BitVec 8) :=
  0x44#8 :: CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode nat37Proto

@[expose] noncomputable def nat37Mac : List (BitVec 8) :=
  computeMac realCrypto.F nat37IdB nat37IdA nat37Mk.macKey nat37Content

/-- Concrete version-`0x44` `SignalMessage` wire bytes for `Natural/Bug37`. -/
@[expose] noncomputable def nat37MsgBytes : List (BitVec 8) :=
  nat37Content ++ nat37Mac

/-- Parsed `SignalMessage` corresponding to `nat37MsgBytes`. -/
@[expose] noncomputable def nat37InnerSm : SignalMessage :=
  { messageVersion := currentVersion
    senderRatchetKey := ⟨natBundleB.spkPub⟩
    counter := 0#32
    previousCounter := 0#32
    ciphertext := nat37Ct
    pqRatchet := nat35PqMsg
    addresses := none
    serialized := nat37MsgBytes }

private theorem nat37Mac_length : nat37Mac.length = 8 := by
  unfold nat37Mac computeMac CryptoGames.HMAC.hmacSha256Trunc8
  have hfull : (CryptoGames.HMAC.hmacWith realCrypto.F
      (CryptoGames.HMAC.keyToBytes32 nat37Mk.macKey)
      ((CryptoGames.LibsignalSession.macIds nat37IdB nat37IdA).toList ++ nat37Content)).length = 32 := by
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

private theorem nat37Ct_length : nat37Ct.length = 16 := by
  unfold nat37Ct
  rw [CryptoVerification.E2E.aesCbcEncrypt_length]
  decide

private theorem nat37_encodeBytesField_length_le (tag : Nat) (bs : List (BitVec 8)) :
    (CryptoVerification.LibsignalProtoCodec.encodeBytesField tag (some bs)).length ≤
      bs.length + 20 := by
  unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
  unfold CryptoVerification.LibsignalProtoCodec.encodeKey
    CryptoVerification.LibsignalProtoCodec.WireType.toNat
  have h1 := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 (tag * 8 + 2))
  have h2 := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 bs.length)
  simp only [List.length_append]; omega

private theorem nat37_encodeUint32Field_length_le (tag : Nat) (v : BitVec 32) :
    (CryptoVerification.LibsignalProtoCodec.encodeUint32Field tag (some v)).length ≤ 20 := by
  unfold CryptoVerification.LibsignalProtoCodec.encodeUint32Field
  unfold CryptoVerification.LibsignalProtoCodec.encodeKey
    CryptoVerification.LibsignalProtoCodec.WireType.toNat
  have h1 := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 (tag * 8))
  have h2 := CryptoVerification.E2E.encodeVarint_length_le (v.zeroExtend 64)
  simp only [List.length_append, Nat.add_zero]; omega

theorem nat37MsgBytes_len : 9 ≤ nat37MsgBytes.length ∧ nat37MsgBytes.length ≤ 300 := by
  have hlen_ge : 9 ≤ nat37MsgBytes.length := by
    simp only [nat37MsgBytes, nat37Content, List.length_append, List.length_cons, nat37Mac_length]
    omega
  have hproto_le :
      (CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode nat37Proto).length ≤ 256 := by
    dsimp only [CryptoVerification.LibsignalProtoCodec.protoSignalCodec,
      CryptoVerification.LibsignalProtoCodec.encode, nat37Proto]
    have h1 := nat37_encodeBytesField_length_le 1 (⟨natBundleB.spkPub⟩ : PublicKey).serialize
    have h2 := nat37_encodeUint32Field_length_le 2 0#32
    have h3 := nat37_encodeUint32Field_length_le 3 0#32
    have h4 := nat37_encodeBytesField_length_le 4 nat37Ct
    have h5 := nat37_encodeBytesField_length_le 5 nat35PqMsg
    have h6 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 6 none).length = 0 := rfl
    have hrk : (⟨natBundleB.spkPub⟩ : PublicKey).serialize.length = 33 :=
      publicKey_serialize_length _
    have hct : nat37Ct.length = 16 := nat37Ct_length
    have hpq : nat35PqMsg.length = 4 := rfl
    simp only [List.length_append]
    omega
  refine ⟨hlen_ge, ?_⟩
  simp only [nat37MsgBytes, nat37Content, List.length_append, List.length_cons, nat37Mac_length]
  omega

theorem nat37_tryFrom_ok :
    SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec nat37MsgBytes =
      .ok nat37InnerSm := by
  have hlen : ¬ nat37MsgBytes.length < macLength + 1 := by
    have := nat37MsgBytes_len.1
    dsimp only [macLength]; omega
  have hhead : nat37MsgBytes.headD 0 >>> 4 = currentVersion := by
    have h0 : nat37MsgBytes.headD 0 = 0x44#8 := by simp [nat37MsgBytes, nat37Content]
    rw [h0]; decide
  have hdec : CryptoVerification.LibsignalProtoCodec.protoSignalCodec.decode
      ((nat37MsgBytes.take (nat37MsgBytes.length - macLength)).drop 1) = some nat37Proto := by
    have htake : (nat37MsgBytes.take (nat37MsgBytes.length - macLength)).drop 1 =
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode nat37Proto := by
      dsimp only [nat37MsgBytes, nat37Content, macLength]
      rw [List.length_append, nat37Mac_length, Nat.add_sub_cancel, List.take_left]
      rfl
    rw [htake]
    refine CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip nat37Proto ?_
    intro v hv
    rcases hv with hv | hv | hv | hv
    · simp only [nat37Proto, Option.some.injEq] at hv
      subst hv; rw [publicKey_serialize_length]; decide
    · simp only [nat37Proto, Option.some.injEq] at hv
      subst hv; rw [nat37Ct_length]; decide
    · simp only [nat37Proto, Option.some.injEq] at hv
      subst hv; decide
    · simp only [nat37Proto] at hv; cases hv
  have h34 : ¬ currentVersion < CryptoGames.LibsignalSession.preKyberVersion := by decide
  have h44 : ¬ currentVersion < currentVersion := by decide
  unfold SignalMessage.tryFrom
  simp only [hlen, hhead, h34, h44, hdec, nat37Proto, publicKey_deserialize_serialize,
    ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.getD_some]
  rfl

private theorem nat37_verifyMac_ok :
    nat37InnerSm.verifyMacWithAddresses realPEParams.C.F
      ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
      nat37IdB nat37IdA nat37Mk.macKey = true := by
  unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
  have haddr : CryptoGames.LibsignalAead.addressCheckPasses none
      ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party) = true := rfl
  have hsplit : nat37MsgBytes.take (nat37MsgBytes.length - macLength) = nat37Content ∧
      nat37MsgBytes.drop (nat37MsgBytes.length - macLength) = nat37Mac := by
    dsimp only [nat37MsgBytes, macLength]
    rw [List.length_append, nat37Mac_length, Nat.add_sub_cancel]
    exact ⟨List.take_left, List.drop_left⟩
  dsimp only [nat37InnerSm]
  rw [haddr, hsplit.1, hsplit.2]
  change ((nat37Mac == nat37Mac) && true) = true
  simp

/-- Step-1 whisper decryption of `nat37InnerSm` on `natGA.session` succeeds and advances
the receiver chain for `⟨natBundleB.spkPub⟩` to `index = 1#32` with empty skipped keys. -/
theorem nat37_step1_whisper_ok :
    ∃ s' ck1,
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        nat37InnerSm .whisper 0#256 natGA.session = (.ok nat35Plaintext, s') ∧
      s'.version = currentVersion.zeroExtend 32 ∧
      s'.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩
           chainKey := some { key := ck1, index := 1#32 }
           messageKeys := [] }] := by
  obtain ⟨pA, pqr0, ephA, _, hsess⟩ := nat37_init_spec
  obtain ⟨hpan, stPq', hspqrRecv⟩ := nat35_spqr_recv_ok pqr0
  have hmac := nat37_verifyMac_ok
  rw [hsess]
  unfold SessionState.tryDecryptFromRecord
  have hva : ((((SessionState.new currentVersion
      { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
      { publicKey := { bytes := natBundleB.idPub } } pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨natBundleB.spkPub⟩ ⟨nat37Ck0, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage).version.toNat =
      nat37InnerSm.messageVersion.toNat := rfl
  rw [hva]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hdec_ct : aesCbcDecrypt realPEParams.C.D nat37Mk.cipherKey nat37Mk.iv nat37Ct =
      some nat35Plaintext :=
    CryptoVerification.E2E.aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc
      nat37Mk.cipherKey nat37Mk.iv nat35Plaintext
  have hmk_eq :
      (({ key := nat37Ck0, index := 0#32 } : ChainKey).messageKeys realPEParams.C.F).generateKeys
        realPEParams.C.F none = nat37Mk := rfl
  have hrc_len : ¬ (CryptoGames.LibsignalSession.maxReceiverChains < 1) := by decide
  let ck1Key := CryptoGames.HKDF.bytesToKey32
    (CryptoGames.Ratchet.chainHmac realPEParams.C.F nat37Ck0 CryptoGames.Ratchet.chainKeySeed)
  let s0 := ((((SessionState.new currentVersion
      { publicKey := (keyPairOf realPEParams.C natMeA.idPriv).publicKey }
      { publicKey := { bytes := natBundleB.idPub } } pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨natBundleB.spkPub⟩ ⟨nat37Ck0, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage)
  let res := Mut.exec (SessionState.tryDecryptWithState realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
      nat37InnerSm .whisper 0#256) s0
  have hres_all :
      res.1 = .ok nat35Plaintext ∧
      res.2.version = currentVersion.zeroExtend 32 ∧
      res.2.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩
           chainKey := some { key := ck1Key, index := 1#32 }
           messageKeys := [] }] := by
    dsimp only [res, s0, ck1Key]
    dsimp only [nat37InnerSm, nat37IdA, nat37IdB] at hmac
    dsimp only [nat37InnerSm, SessionState.tryDecryptWithState, TripleRatchet.fromSessionState,
      SessionState.takeRatchetState, SessionState.takePqRatchetState,
      SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
      SessionState.setUnacknowledgedPreKeyMessage, SessionState.clearUnacknowledgedPreKeyMessage,
      TripleRatchet.decrypt, TripleRatchet.onRatchet, TripleRatchet.applyToSessionState,
      CryptoGames.LibsignalSession.zoom,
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
    exact ⟨rfl, rfl, rfl⟩
  cases hpair : res with
  | mk r updated =>
    rw [hpair] at hres_all
    dsimp only at hres_all
    rcases hres_all with ⟨hr, hv, hrc⟩
    subst hr
    dsimp only [res, s0] at hpair
    exact ⟨updated, ck1Key, by rw [hpair], hv, hrc⟩

/-- Step-1 post-receive session state (`chainKey.index = 1#32` on `⟨natBundleB.spkPub⟩`). -/
@[expose] noncomputable def nat37Sess2 : SessionState Bytes :=
  Classical.choose nat37_step1_whisper_ok

theorem nat37Sess2_spec :
    ∃ ck1,
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        nat37InnerSm .whisper 0#256 natGA.session = (.ok nat35Plaintext, nat37Sess2) ∧
      nat37Sess2.version = currentVersion.zeroExtend 32 ∧
      nat37Sess2.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩
           chainKey := some { key := ck1, index := 1#32 }
           messageKeys := [] }] :=
  Classical.choose_spec nat37_step1_whisper_ok

/-- Step-1 post-receive ghost state (`nat37GA2`). -/
@[expose] noncomputable def nat37GA2 : GhostState Bytes :=
  { natGA with
    session := nat37Sess2
    chainEpochs := natGA.chainEpochs.drop (natGA.chainEpochs.length - 1) }

theorem nat37_params_receive_ok :
    ∃ r, (pqxdhSessionParams realPEParams).receive natGA nat37MsgBytes 0#256 =
      some (nat37GA2, r) := by
  obtain ⟨_, _, _, _, hsess⟩ := nat37_init_spec
  obtain ⟨_, htry, _, hrcs⟩ := nat37Sess2_spec
  unfold CryptoGames.LibsignalSession.Params.receive
  change ∃ r, (match SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec
      nat37MsgBytes with | .error _ => none | .ok msg => _) = some (nat37GA2, r)
  rw [nat37_tryFrom_ok]
  dsimp only
  rw [show (pqxdhSessionParams realPEParams).C = realPEParams.C from rfl,
      show (pqxdhSessionParams realPEParams).spqr = pqxdhSpqrSession realPEParams from rfl, htry]
  dsimp only
  have hrc_nz : ¬ (CryptoGames.LibsignalSession.maxReceiverChains = 0) := by decide
  have hidx : natGA.session.receiverChains.findIdx?
      (·.senderRatchetKey == nat37InnerSm.senderRatchetKey) = some 0 := by
    rw [hsess]; dsimp only [nat37InnerSm, SessionState.new, SessionState.addReceiverChain,
      SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage]
    simp [List.findIdx?, List.findIdx?.go, hrc_nz]
  have hlen1 : nat37Sess2.receiverChains.length = 1 := by rw [hrcs]; rfl
  rw [hidx, hlen1]
  exact ⟨_, rfl⟩

/-- `nat37GA2` is reachable under `ReachablePqxdhSession realPEParams`. -/
theorem nat37_reach : ReachablePqxdhSession realPEParams natMeA natXA nat37GA2 := by
  obtain ⟨hsessA1, _, _⟩ := nat_stA1_in_domain
  obtain ⟨⟨g0, hr0, _, _⟩, _, hlen_lt⟩ := hsessA1 natXA natGA rfl
  have hreach1 : ReachablePqxdhSession realPEParams natMeA natXA natGA := by
    obtain ⟨_, _, _, _, hinitEq, _, _, _⟩ := nat_init_spec
    exact ReachablePqxdhSession.initiate _ .A natMeA natBundleB _ natXA natGA hinitEq
  obtain ⟨r, hrec⟩ := nat37_params_receive_ok
  exact ReachablePqxdhSession.recv hreach1 hlen_lt hrec

/-- Alice's post-receive `PqParty` state for `Natural/Bug37`. -/
@[expose] noncomputable def nat37StA2 : PqParty :=
  { natStA1 with session := some (natXA, nat37GA2) }

/-- `nat37StA2` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem nat37_stA2_in_domain : PqxdhPartyInSpecDomain realPEParams nat37StA2 := by
  obtain ⟨_, hfiles1, hn1, hn2, hn3, hn4⟩ := nat_stA1_in_domain
  obtain ⟨_, _, _, hparty, _⟩ := nat37_init_spec
  have hreachFor := reachablePqxdhSessionFor_partyAddress_iff.mpr nat37_reach
  have hle := reachPqFor_encodeRecord_le_1209331_of_eq hreachFor rfl
  refine ⟨?_, ?_, hn1, hn2, hn3, hn4⟩
  · intro x g hEq
    dsimp only [nat37StA2] at hEq
    injection hEq with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine ⟨⟨nat37GA2, nat37_reach, rfl, rfl⟩, hparty, ?_⟩
    omega
  · intro f hf
    simp only [encodeDir, nat37StA2, natStA1, List.map_nil, List.flatten_nil, List.append_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
    · exact hfiles1 _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
        List.append_nil, List.mem_append, List.mem_cons]; tauto)
    · exact hfiles1 _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
        List.append_nil, List.mem_append, List.mem_cons]; tauto)
    · exact hfiles1 _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
        List.append_nil, List.mem_append, List.mem_cons]; tauto)
    · exact hfiles1 _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
        List.append_nil, List.mem_append, List.mem_cons]; tauto)
    · dsimp only
      have hcap : CryptoVerification.SignalSession.fileCapBytes = 2097152 := rfl
      rw [hcap]
      exact ⟨by omega, fun _ => by omega⟩

/-- Concrete `recv` CLI input for `Natural/Bug37` (replaying `2 || nat37MsgBytes` on `nat37StA2`). -/
@[expose] noncomputable def nat37RecvInp : Inputs :=
  pqRecvInputs realPEParams nat37StA2 (wireWhisper :: nat37MsgBytes) 0#256

theorem nat37MsgBytes_lt_pow32 : nat37MsgBytes.length < 2 ^ 32 := by
  have := nat37MsgBytes_len.2; omega

/-! ## 3. Exact `Bug37` Panic Banner & Unmatched-Outcome Separation -/

/-- Exact stderr banner emitted by `Natural/Bug37`'s checked-underflow panic at
`vendor/libsignal/rust/protocol/src/double_ratchet.rs:213:20`. -/
@[expose] def nat37PanicBanner : List (BitVec 8) :=
  rustPanicBanner "vendor/libsignal/rust/protocol/src/double_ratchet.rs:213:20"
    "attempt to subtract with overflow"

private theorem rustPanicBanner_ne_of_loc {loc1 msg1 loc2 msg2 : String} (k : Nat)
    (hk1 : k < loc1.toList.length) (hk2 : k < loc2.toList.length)
    (h : ((loc1.toList.drop k).head?.map fun c => BitVec.ofNat 8 c.toNat) ≠
         ((loc2.toList.drop k).head?.map fun c => BitVec.ofNat 8 c.toNat)) :
    rustPanicBanner loc1 msg1 ≠ rustPanicBanner loc2 msg2 := by
  intro heq
  unfold rustPanicBanner at heq
  simp only [Arm64.Process.bytesOfString, String.toList_append, List.map_append,
    List.append_assoc] at heq
  have heq' := List.append_cancel_left heq
  have hdrop := congrArg (fun l => (l.drop k).head?) heq'
  rw [List.drop_append_of_le_length (by simp; omega),
      List.drop_append_of_le_length (by simp; omega),
      ← List.map_drop, ← List.map_drop,
      List.head?_append_of_ne_nil _ (by simp [List.drop_eq_nil_iff]; omega),
      List.head?_append_of_ne_nil _ (by simp [List.drop_eq_nil_iff]; omega),
      List.head?_map, List.head?_map] at hdrop
  exact h hdrop

/-- `nat37PanicBanner` is not in the trusted allowlist `cliAbortStderrBanners`. -/
theorem nat37PanicBanner_not_mem : nat37PanicBanner ∉ cliAbortStderrBanners := by
  intro h
  simp only [nat37PanicBanner, cliAbortStderrBanners,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact rustPanicBanner_ne_of_loc 53 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 53 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 35 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h

/-- A `SIGABRT` process outcome with stderr `nat37PanicBanner` matches NO `Outcome`. -/
theorem nat37_unmatched_outcome (o : Outcome) (out : ProcessOutcome)
    (hsig : out.signal = some 6) (herr : out.stderr = nat37PanicBanner) :
    ¬ OutcomeMatchesProcess o out := by
  cases o with
  | exited code stdout files =>
    intro h
    simp only [OutcomeMatchesProcess] at h
    rw [hsig] at h
    cases h.1
  | aborted =>
    intro h
    simp only [OutcomeMatchesProcess] at h
    rw [herr] at h
    exact nat37PanicBanner_not_mem h.2.2.2

end BugInjection.Proofs.Computational.NatTail.Bug37Witness
