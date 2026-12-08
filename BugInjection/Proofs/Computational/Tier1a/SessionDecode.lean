/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Specifications.SignalSession.PqDir
public import LibsignalBinary.Proofs.RecordCodecs.RoundTrip
public import LibsignalBinary.Proofs.ProtoCodecRoundTrip

/-!
# Sound Decoders for Encoded Session Records, Pre-Key Messages, and Key Records

Pure `LibsignalBinary`-only decoders with kernel-checked roundtrip lemmas over:
* `encodeRecordUnderExtras` (`SessionSummary`, `decodeSessionRecord`);
* `wirePrekey :: firstMessageBody` (`decodePreKeyInner`);
* `SignalMessage.new` (`signalMessage_new_verifyMac`, `decodeSignalProto`);
* `kyberRecordBytes` (`decodeKyberRecord`).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SessionDecode

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoVerification.RecordCodecs CryptoVerification.SignalSession

/-! ## 1. `LoopsTo` Combinators for `State.lean` / `StateXModel.lean` Field Encoders -/

private theorem loopsTo_bytesField {M : Type}
    (mf : M → ℕ → WireType → Bytes → Option (M × Bytes))
    (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (v : Bytes) (m m' r : M) (rest : Bytes)
    (hempty : v = [] → m = m')
    (hmerge : v ≠ [] →
      mf m t .lengthDelimited
        (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
        some (m', rest))
    (h : RecordCodecs.LoopsTo mf m' rest r) :
    RecordCodecs.LoopsTo mf m (bytesField t v ++ rest) r := by
  unfold bytesField
  by_cases hv : v = []
  · subst hv
    have hm := hempty rfl
    subst hm
    simpa using h
  · simp only [hv, ↓reduceIte, lenField]
    simpa only [List.append_assoc] using
      RecordCodecs.loopsTo_field mf t .lengthDelimited h1 h2 m m' r
        (encodeVarint (BitVec.ofNat 64 v.length) ++ v) rest
        (by simpa only [List.append_assoc] using hmerge hv) h

private theorem loopsTo_uint32Field {M : Type}
    (mf : M → ℕ → WireType → Bytes → Option (M × Bytes))
    (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (v : BitVec 32) (m m' r : M) (rest : Bytes)
    (hzero : v = 0 → m = m')
    (hmerge : v ≠ 0 →
      mf m t .varint (encodeVarint (v.setWidth 64) ++ rest) = some (m', rest))
    (h : RecordCodecs.LoopsTo mf m' rest r) :
    RecordCodecs.LoopsTo mf m (uint32Field t v ++ rest) r := by
  unfold uint32Field
  by_cases hv : v = 0
  · subst hv
    have hm := hzero rfl
    subst hm
    simpa using h
  · simp only [hv, ↓reduceIte, List.append_assoc]
    exact RecordCodecs.loopsTo_field mf t .varint h1 h2 m m' r
      (encodeVarint (v.setWidth 64)) rest (hmerge hv) h

private theorem loopsTo_msgField {M : Type}
    (mf : M → ℕ → WireType → Bytes → Option (M × Bytes))
    (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (opt : Option Bytes) (m m' r : M) (rest : Bytes)
    (hnone : opt = none → m = m')
    (hsome : ∀ body, opt = some body →
      mf m t .lengthDelimited
        (encodeVarint (BitVec.ofNat 64 body.length) ++ (body ++ rest)) =
        some (m', rest))
    (h : RecordCodecs.LoopsTo mf m' rest r) :
    RecordCodecs.LoopsTo mf m (msgField t opt ++ rest) r := by
  cases opt with
  | none =>
    have hm := hnone rfl
    subst hm
    simpa [msgField] using h
  | some body =>
    simp only [msgField, lenField]
    simpa only [List.append_assoc] using
      RecordCodecs.loopsTo_field mf t .lengthDelimited h1 h2 m m' r
        (encodeVarint (BitVec.ofNat 64 body.length) ++ body) rest
        (by simpa only [List.append_assoc] using hsome body rfl) h

/-! ## 2. Session-Record Summary Decoder (`encodeRecordUnderExtras`) -/

structure ChainKeySummary where
  index : BitVec 32
  key : Bytes
  deriving DecidableEq, Repr

structure MsgKeySummary where
  counter : BitVec 32
  seed : Bytes
  deriving DecidableEq, Repr

structure SenderChainSummary where
  pubKey : Bytes
  privKey : Bytes
  chainKey : Option ChainKeySummary
  deriving DecidableEq, Repr

structure ReceiverChainSummary where
  senderRatchetKey : Bytes
  chainKey : Option ChainKeySummary
  messageKeys : List MsgKeySummary
  deriving DecidableEq, Repr

structure SessionSummary where
  sessionVersion : BitVec 32
  localIdentity : Bytes
  remoteIdentity : Bytes
  rootKey : Bytes
  previousCounter : BitVec 32
  senderChain : Option SenderChainSummary
  receiverChains : List ReceiverChainSummary
  pendingPreKey : Bool
  pqRatchetState : Bytes
  deriving DecidableEq, Repr

def chainKeySummaryOf (ck : ChainKey) : ChainKeySummary :=
  ⟨ck.index, HMAC.keyToBytes32 ck.key⟩

def msgKeySummaryOf (mk : MessageKeyGenerator) : MsgKeySummary :=
  ⟨mk.counter, mk.seed⟩

def senderChainSummaryOf (sc : SenderChain) : SenderChainSummary :=
  ⟨sc.ratchetKey.publicKey.serialize, sc.ratchetKey.privateKey.bytes.toList,
   some (chainKeySummaryOf sc.chainKey)⟩

def receiverChainSummaryOf (rc : ReceiverChain) : ReceiverChainSummary :=
  ⟨rc.senderRatchetKey.serialize, rc.chainKey.map chainKeySummaryOf,
   rc.messageKeys.map msgKeySummaryOf⟩

def sessionSummaryOf (st : SessionState Bytes) : SessionSummary where
  sessionVersion := st.sessionVersion
  localIdentity := st.localIdentity.serialize
  remoteIdentity := (st.remoteIdentity.map IdentityKey.serialize).getD []
  rootKey := HMAC.keyToBytes32 st.rootKey
  previousCounter := st.previousCounter
  senderChain := st.senderChain.map senderChainSummaryOf
  receiverChains := st.receiverChains.map receiverChainSummaryOf
  pendingPreKey := st.pendingPreKey
  pqRatchetState := st.pqRatchetState

def mergeChainKey (m : ChainKeySummary) (tag : ℕ) (wt : WireType)
    (bs : Bytes) : Option (ChainKeySummary × Bytes) :=
  match tag with
  | 1 => (mergeUint32 wt bs).map fun (v, r) => ({ m with index := v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ m with key := v }, r)
  | _ => skipUnknown m tag wt bs

def decodeChainKey (bs : Bytes) : Option ChainKeySummary :=
  decodeFieldsLoop mergeChainKey bs.length ⟨0, []⟩ bs

private theorem decodeChainKey_encChainKey (ck : ChainKey) :
    decodeChainKey (encChainKey ck) = some (chainKeySummaryOf ck) := by
  unfold decodeChainKey
  suffices h : RecordCodecs.LoopsTo mergeChainKey ⟨0, []⟩ (encChainKey ck)
      (chainKeySummaryOf ck) from h _ (le_refl _)
  unfold encChainKey chainKeySummaryOf
  rw [← List.append_nil (bytesField 2 (HMAC.keyToBytes32 ck.key))]
  let s1 : ChainKeySummary := ⟨ck.index, []⟩
  refine loopsTo_uint32Field mergeChainKey 1 (by omega) (by omega) ck.index
    ⟨0, []⟩ s1 _ _ (fun hz => by simp [s1, hz]) (fun _ => ?_) ?_
  · unfold mergeChainKey
    have hze : ck.index.setWidth 64 = ck.index.zeroExtend 64 := rfl
    rw [hze, mergeUint32_encode]
    rfl
  · refine loopsTo_bytesField mergeChainKey 2 (by omega) (by omega)
      (HMAC.keyToBytes32 ck.key) s1 ⟨ck.index, HMAC.keyToBytes32 ck.key⟩ _ []
      (fun he => by simp [s1, he]) (fun _ => ?_) (RecordCodecs.loopsTo_nil _ _)
    unfold mergeChainKey
    have hlt : (HMAC.keyToBytes32 ck.key).length < 2 ^ 64 := by
      simp [HMAC.keyToBytes32]
    rw [mergeBytes_encode _ [] hlt]
    rfl

def mergeMsgKey (m : MsgKeySummary) (tag : ℕ) (wt : WireType)
    (bs : Bytes) : Option (MsgKeySummary × Bytes) :=
  match tag with
  | 1 => (mergeUint32 wt bs).map fun (v, r) => ({ m with counter := v }, r)
  | 5 => (mergeBytes wt bs).map fun (v, r) => ({ m with seed := v }, r)
  | _ => skipUnknown m tag wt bs

def decodeMsgKey (bs : Bytes) : Option MsgKeySummary :=
  decodeFieldsLoop mergeMsgKey bs.length ⟨0, []⟩ bs

private theorem decodeMsgKey_encMessageKey (mk : MessageKeyGenerator)
    (hseed : mk.seed.length < 2 ^ 64) :
    decodeMsgKey (encMessageKey mk) = some (msgKeySummaryOf mk) := by
  unfold decodeMsgKey
  suffices h : RecordCodecs.LoopsTo mergeMsgKey ⟨0, []⟩ (encMessageKey mk)
      (msgKeySummaryOf mk) from h _ (le_refl _)
  unfold encMessageKey msgKeySummaryOf
  rw [← List.append_nil (bytesField 5 mk.seed)]
  let s1 : MsgKeySummary := ⟨mk.counter, []⟩
  refine loopsTo_uint32Field mergeMsgKey 1 (by omega) (by omega) mk.counter
    ⟨0, []⟩ s1 _ _ (fun hz => by simp [s1, hz]) (fun _ => ?_) ?_
  · unfold mergeMsgKey
    have hze : mk.counter.setWidth 64 = mk.counter.zeroExtend 64 := rfl
    rw [hze, mergeUint32_encode]
    rfl
  · refine loopsTo_bytesField mergeMsgKey 5 (by omega) (by omega) mk.seed
      s1 ⟨mk.counter, mk.seed⟩ _ [] (fun he => by simp [s1, he]) (fun _ => ?_)
      (RecordCodecs.loopsTo_nil _ _)
    unfold mergeMsgKey
    rw [mergeBytes_encode _ [] hseed]
    rfl

def mergeSenderChain (m : SenderChainSummary) (tag : ℕ) (wt : WireType)
    (bs : Bytes) : Option (SenderChainSummary × Bytes) :=
  match tag with
  | 1 => (mergeBytes wt bs).map fun (v, r) => ({ m with pubKey := v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ m with privKey := v }, r)
  | 3 =>
    match mergeBytes wt bs with
    | none => none
    | some (v, r) =>
      (decodeChainKey v).map fun ck => ({ m with chainKey := some ck }, r)
  | _ => skipUnknown m tag wt bs

def decodeSenderChain (bs : Bytes) : Option SenderChainSummary :=
  decodeFieldsLoop mergeSenderChain bs.length ⟨[], [], none⟩ bs

private theorem decodeSenderChain_encSenderChain (sc : SenderChain)
    (hlen : (encSenderChain sc).length < 2 ^ 64) :
    decodeSenderChain (encSenderChain sc) = some (senderChainSummaryOf sc) := by
  unfold decodeSenderChain
  suffices h : RecordCodecs.LoopsTo mergeSenderChain ⟨[], [], none⟩
      (encSenderChain sc) (senderChainSummaryOf sc) from h _ (le_refl _)
  unfold encSenderChain senderChainSummaryOf
  simp only [List.append_assoc]
  rw [← List.append_nil (msgField 3 (some (encChainKey sc.chainKey)))]
  let s1 : SenderChainSummary := ⟨sc.ratchetKey.publicKey.serialize, [], none⟩
  let s2 : SenderChainSummary :=
    ⟨sc.ratchetKey.publicKey.serialize, sc.ratchetKey.privateKey.bytes.toList, none⟩
  have hpub : sc.ratchetKey.publicKey.serialize.length < 2 ^ 64 := by
    simp [PublicKey.serialize]
  have hpriv : sc.ratchetKey.privateKey.bytes.toList.length < 2 ^ 64 := by
    simp
  have hck : (encChainKey sc.chainKey).length < 2 ^ 64 := by
    unfold encSenderChain msgField lenField at hlen
    simp only [List.length_append] at hlen
    omega
  refine loopsTo_bytesField mergeSenderChain 1 (by omega) (by omega) _
    ⟨[], [], none⟩ s1 _ _ (fun he => by simp [s1, he]) (fun _ => ?_) ?_
  · unfold mergeSenderChain; dsimp only; rw [mergeBytes_encode _ _ hpub]; rfl
  refine loopsTo_bytesField mergeSenderChain 2 (by omega) (by omega) _
    s1 s2 _ _ (fun he => by simp [s1, s2, he]) (fun _ => ?_) ?_
  · unfold mergeSenderChain; dsimp only; rw [mergeBytes_encode _ _ hpriv]; rfl
  refine loopsTo_msgField mergeSenderChain 3 (by omega) (by omega)
    (some (encChainKey sc.chainKey)) s2 _ _ [] (fun h => nomatch h)
    (fun body hb => ?_) (RecordCodecs.loopsTo_nil _ _)
  cases hb
  simp only [mergeSenderChain]
  rw [mergeBytes_encode _ [] hck]; dsimp only
  rw [decodeChainKey_encChainKey]
  rfl

def mergeReceiverChain (m : ReceiverChainSummary) (tag : ℕ)
    (wt : WireType) (bs : Bytes) : Option (ReceiverChainSummary × Bytes) :=
  match tag with
  | 1 => (mergeBytes wt bs).map fun (v, r) => ({ m with senderRatchetKey := v }, r)
  | 3 =>
    match mergeBytes wt bs with
    | none => none
    | some (v, r) =>
      (decodeChainKey v).map fun ck => ({ m with chainKey := some ck }, r)
  | 4 =>
    match mergeBytes wt bs with
    | none => none
    | some (v, r) =>
      (decodeMsgKey v).map fun mk =>
        ({ m with messageKeys := m.messageKeys ++ [mk] }, r)
  | _ => skipUnknown m tag wt bs

def decodeReceiverChain (bs : Bytes) : Option ReceiverChainSummary :=
  decodeFieldsLoop mergeReceiverChain bs.length ⟨[], none, []⟩ bs

private theorem loopsTo_msgKeys (srk : Bytes) (ck : Option ChainKeySummary) :
    ∀ (mks : List MessageKeyGenerator) (acc : List MsgKeySummary) (rest : Bytes),
      (mks.map fun mk => lenField 4 (encMessageKey mk)).flatten.length < 2 ^ 64 →
      RecordCodecs.LoopsTo mergeReceiverChain
        ⟨srk, ck, acc ++ mks.map msgKeySummaryOf⟩ rest
        ⟨srk, ck, acc ++ mks.map msgKeySummaryOf⟩ →
      RecordCodecs.LoopsTo mergeReceiverChain ⟨srk, ck, acc⟩
        ((mks.map fun mk => lenField 4 (encMessageKey mk)).flatten ++ rest)
        ⟨srk, ck, acc ++ mks.map msgKeySummaryOf⟩
  | [], acc, rest, _, hrest => by simpa using hrest
  | mk :: mks, acc, rest, hlen, hrest => by
    simp only [List.map_cons, List.flatten_cons] at hlen ⊢
    rw [List.append_assoc]
    have hmk_len : (encMessageKey mk).length < 2 ^ 64 := by
      simp only [lenField, List.length_append] at hlen; omega
    have hseed_len : mk.seed.length < 2 ^ 64 := by
      unfold encMessageKey bytesField lenField at hmk_len
      by_cases hs : mk.seed = []
      · simp [hs]
      · simp only [hs, ↓reduceIte, List.length_append] at hmk_len; omega
    have htail_len :
        (mks.map fun m => lenField 4 (encMessageKey m)).flatten.length < 2 ^ 64 := by
      simp only [List.length_append] at hlen; omega
    rw [lenField]
    simpa only [List.append_assoc] using
      RecordCodecs.loopsTo_field mergeReceiverChain 4 .lengthDelimited
        (by omega) (by omega) ⟨srk, ck, acc⟩
        ⟨srk, ck, acc ++ [msgKeySummaryOf mk]⟩ _
        (encodeVarint (BitVec.ofNat 64 (encMessageKey mk).length) ++
          encMessageKey mk) _
        (by
          simp only [mergeReceiverChain]
          rw [List.append_assoc, mergeBytes_encode _ _ hmk_len]; dsimp only
          rw [decodeMsgKey_encMessageKey mk hseed_len]
          rfl)
        (by
          have ih := loopsTo_msgKeys srk ck mks (acc ++ [msgKeySummaryOf mk])
            rest htail_len (by simpa [List.append_assoc] using hrest)
          simpa only [List.map_cons, List.append_assoc, List.singleton_append] using ih)

private theorem decodeReceiverChain_encReceiverChain (rc : ReceiverChain)
    (hlen : (encReceiverChain rc).length < 2 ^ 64) :
    decodeReceiverChain (encReceiverChain rc) =
      some (receiverChainSummaryOf rc) := by
  unfold decodeReceiverChain
  suffices h : RecordCodecs.LoopsTo mergeReceiverChain ⟨[], none, []⟩
      (encReceiverChain rc) (receiverChainSummaryOf rc) from h _ (le_refl _)
  unfold encReceiverChain receiverChainSummaryOf
  simp only [List.append_assoc]
  have hpub : rc.senderRatchetKey.serialize.length < 2 ^ 64 := by
    simp [PublicKey.serialize]
  have hck_len : ∀ ck, rc.chainKey = some ck → (encChainKey ck).length < 2 ^ 64 := by
    intro ck hck
    unfold encReceiverChain at hlen
    rw [hck] at hlen
    simp only [Option.map_some, msgField, lenField, List.length_append] at hlen
    omega
  have hmks_len :
      (rc.messageKeys.map fun mk => lenField 4 (encMessageKey mk)).flatten.length <
        2 ^ 64 := by
    unfold encReceiverChain at hlen
    simp only [List.length_append] at hlen; omega
  let s1 : ReceiverChainSummary := ⟨rc.senderRatchetKey.serialize, none, []⟩
  let s2 : ReceiverChainSummary :=
    ⟨rc.senderRatchetKey.serialize, rc.chainKey.map chainKeySummaryOf, []⟩
  refine loopsTo_bytesField mergeReceiverChain 1 (by omega) (by omega) _
    ⟨[], none, []⟩ s1 _ _ (fun he => by simp [s1, he]) (fun _ => ?_) ?_
  · unfold mergeReceiverChain; dsimp only; rw [mergeBytes_encode _ _ hpub]; rfl
  refine loopsTo_msgField mergeReceiverChain 3 (by omega) (by omega)
    (rc.chainKey.map encChainKey) s1 s2 _ _
    (fun hn => by
      cases h : rc.chainKey with
      | none => simp [s1, s2, h]
      | some _ => simp [h] at hn)
    (fun body hb => ?_) ?_
  · cases h : rc.chainKey with
    | none => simp [h] at hb
    | some ck =>
      simp only [h, Option.map_some, Option.some.injEq] at hb
      subst hb
      simp only [mergeReceiverChain]
      rw [mergeBytes_encode _ _ (hck_len ck h)]; dsimp only
      rw [decodeChainKey_encChainKey]
      simp [s1, s2, h]
  · rw [← List.append_nil ((rc.messageKeys.map fun mk => lenField 4 (encMessageKey mk)).flatten)]
    simpa [s2] using loopsTo_msgKeys rc.senderRatchetKey.serialize
      (rc.chainKey.map chainKeySummaryOf) rc.messageKeys [] [] hmks_len
      (RecordCodecs.loopsTo_nil _ _)

def emptySessionSummary : SessionSummary :=
  ⟨0, [], [], [], 0, none, [], false, []⟩

def mergeSession (m : SessionSummary) (tag : ℕ) (wt : WireType)
    (bs : Bytes) : Option (SessionSummary × Bytes) :=
  match tag with
  | 1 => (mergeUint32 wt bs).map fun (v, r) => ({ m with sessionVersion := v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ m with localIdentity := v }, r)
  | 3 => (mergeBytes wt bs).map fun (v, r) => ({ m with remoteIdentity := v }, r)
  | 4 => (mergeBytes wt bs).map fun (v, r) => ({ m with rootKey := v }, r)
  | 5 => (mergeUint32 wt bs).map fun (v, r) => ({ m with previousCounter := v }, r)
  | 6 =>
    match mergeBytes wt bs with
    | none => none
    | some (v, r) =>
      (decodeSenderChain v).map fun sc => ({ m with senderChain := some sc }, r)
  | 7 =>
    match mergeBytes wt bs with
    | none => none
    | some (v, r) =>
      (decodeReceiverChain v).map fun rc =>
        ({ m with receiverChains := m.receiverChains ++ [rc] }, r)
  | 9 => (mergeBytes wt bs).map fun (_, r) => ({ m with pendingPreKey := true }, r)
  | 10 => (mergeUint32 wt bs).map fun (_, r) => (m, r)
  | 11 => (mergeUint32 wt bs).map fun (_, r) => (m, r)
  | 13 => (mergeBytes wt bs).map fun (_, r) => (m, r)
  | 14 => (mergeBytes wt bs).map fun (_, r) => (m, r)
  | 15 => (mergeBytes wt bs).map fun (v, r) => ({ m with pqRatchetState := v }, r)
  | _ => skipUnknown m tag wt bs

def decodeSessionStructure (bs : Bytes) : Option SessionSummary :=
  decodeFieldsLoop mergeSession bs.length emptySessionSummary bs

private theorem loopsTo_rcvChains (m0 : SessionSummary)
    (hm : m0.receiverChains = []) :
    ∀ (rcs : List ReceiverChain) (acc : List ReceiverChainSummary) (rest : Bytes)
      (r : SessionSummary),
      (rcs.map fun c => lenField 7 (encReceiverChain c)).flatten.length < 2 ^ 64 →
      RecordCodecs.LoopsTo mergeSession
        { m0 with receiverChains := acc ++ rcs.map receiverChainSummaryOf } rest r →
      RecordCodecs.LoopsTo mergeSession { m0 with receiverChains := acc }
        ((rcs.map fun c => lenField 7 (encReceiverChain c)).flatten ++ rest) r
  | [], acc, rest, r, _, hrest => by simpa using hrest
  | rc :: rcs, acc, rest, r, hlen, hrest => by
    simp only [List.map_cons, List.flatten_cons] at hlen ⊢
    rw [List.append_assoc]
    have hrc_len : (encReceiverChain rc).length < 2 ^ 64 := by
      simp only [lenField, List.length_append] at hlen; omega
    have htail_len :
        (rcs.map fun c => lenField 7 (encReceiverChain c)).flatten.length <
          2 ^ 64 := by
      simp only [List.length_append] at hlen; omega
    rw [lenField]
    simpa only [List.append_assoc] using
      RecordCodecs.loopsTo_field mergeSession 7 .lengthDelimited
        (by omega) (by omega)
        { m0 with receiverChains := acc }
        { m0 with receiverChains := acc ++ [receiverChainSummaryOf rc] } r
        (encodeVarint (BitVec.ofNat 64 (encReceiverChain rc).length) ++
          encReceiverChain rc) _
        (by
          simp only [mergeSession]
          rw [List.append_assoc, mergeBytes_encode _ _ hrc_len]; dsimp only
          rw [decodeReceiverChain_encReceiverChain rc hrc_len]
          rfl)
        (by
          have ih := loopsTo_rcvChains m0 hm rcs
            (acc ++ [receiverChainSummaryOf rc]) rest r htail_len
            (by simpa [List.append_assoc] using hrest)
          simpa only [List.map_cons, List.append_assoc, List.singleton_append] using ih)

private theorem decodeSessionStructure_encStateUnderExtras (x : RecordExtras)
    (st : SessionState Bytes) (hlen : (encStateUnderExtras x st).length < 2 ^ 64) :
    decodeSessionStructure (encStateUnderExtras x st) =
      some (sessionSummaryOf st) := by
  unfold decodeSessionStructure
  suffices h : RecordCodecs.LoopsTo mergeSession emptySessionSummary
      (encStateUnderExtras x st) (sessionSummaryOf st) from h _ (le_refl _)
  unfold encStateUnderExtras at hlen
  simp only [List.length_append] at hlen
  have hsc_len : ∀ sc, st.senderChain = some sc →
      (encSenderChain sc).length < 2 ^ 64 := by
    intro sc hsc; rw [hsc] at hlen
    simp only [Option.map_some, msgField, lenField, List.length_append] at hlen
    omega
  have hrc_len :
      (st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten.length <
        2 ^ 64 := by omega
  have hpend_len : st.pendingPreKey = true →
      (encPendingPreKeyX x.pending).length < 2 ^ 64 := by
    intro hp; rw [hp] at hlen
    simp only [↓reduceIte, msgField, lenField, List.length_append] at hlen; omega
  have habk_len : x.aliceBaseKey.length < 2 ^ 64 := by
    by_cases h0 : x.aliceBaseKey = []
    · simp [h0]
    · simp only [bytesField, h0, ↓reduceIte, lenField, List.length_append] at hlen
      omega
  have hkyb_len : ∀ pk, st.pendingPreKey = true → x.kyber = some pk →
      (encPendingKyberX pk).length < 2 ^ 64 := by
    intro pk hp hk; rw [hp, hk] at hlen
    simp only [↓reduceIte, Option.map_some, msgField, lenField,
      List.length_append] at hlen
    omega
  have hpqr_len : st.pqRatchetState.length < 2 ^ 64 := by
    by_cases h0 : st.pqRatchetState = []
    · simp [h0]
    · simp only [bytesField, h0, ↓reduceIte, lenField, List.length_append] at hlen
      omega
  have hrem_len :
      ((st.remoteIdentity.map IdentityKey.serialize).getD []).length < 2 ^ 64 := by
    cases st.remoteIdentity with
    | none => simp
    | some ik => simp [IdentityKey.serialize, PublicKey.serialize]
  unfold encStateUnderExtras sessionSummaryOf
  simp only [List.append_assoc]
  rw [← List.append_nil (bytesField 15 st.pqRatchetState)]
  let s1 := { emptySessionSummary with sessionVersion := st.sessionVersion }
  let s2 := { s1 with localIdentity := st.localIdentity.serialize }
  let s3 := { s2 with
    remoteIdentity := (st.remoteIdentity.map IdentityKey.serialize).getD [] }
  let s4 := { s3 with rootKey := HMAC.keyToBytes32 st.rootKey }
  let s5 := { s4 with previousCounter := st.previousCounter }
  let s6 := { s5 with senderChain := st.senderChain.map senderChainSummaryOf }
  let s7 := { s6 with receiverChains := st.receiverChains.map receiverChainSummaryOf }
  let s8 := { s7 with pendingPreKey := st.pendingPreKey }
  let s9 := { s8 with pqRatchetState := st.pqRatchetState }
  refine loopsTo_uint32Field mergeSession 1 (by omega) (by omega) _
    emptySessionSummary s1 s9 _ (fun hz => by simp [s1, emptySessionSummary, hz])
    (fun _ => ?_) ?_
  · unfold mergeSession; dsimp only
    have hze : st.sessionVersion.setWidth 64 = st.sessionVersion.zeroExtend 64 := rfl
    rw [hze, mergeUint32_encode]; rfl
  refine loopsTo_bytesField mergeSession 2 (by omega) (by omega) _ s1 s2 s9 _
    (fun he => by simp [s1, s2, emptySessionSummary, he]) (fun _ => ?_) ?_
  · unfold mergeSession; dsimp only
    have hl : st.localIdentity.serialize.length < 2 ^ 64 := by
      simp [IdentityKey.serialize, PublicKey.serialize]
    rw [mergeBytes_encode _ _ hl]; rfl
  refine loopsTo_bytesField mergeSession 3 (by omega) (by omega) _ s2 s3 s9 _
    (fun he => by simp [s1, s2, s3, emptySessionSummary, he]) (fun _ => ?_) ?_
  · unfold mergeSession; dsimp only; rw [mergeBytes_encode _ _ hrem_len]; rfl
  refine loopsTo_bytesField mergeSession 4 (by omega) (by omega) _ s3 s4 s9 _
    (fun he => by simp [s1, s2, s3, s4, emptySessionSummary, he]) (fun _ => ?_) ?_
  · unfold mergeSession; dsimp only
    have hrk : (HMAC.keyToBytes32 st.rootKey).length < 2 ^ 64 := by
      simp [HMAC.keyToBytes32]
    rw [mergeBytes_encode _ _ hrk]; rfl
  refine loopsTo_uint32Field mergeSession 5 (by omega) (by omega) _ s4 s5 s9 _
    (fun hz => by simp [s1, s2, s3, s4, s5, emptySessionSummary, hz])
    (fun _ => ?_) ?_
  · unfold mergeSession; dsimp only
    have hze : st.previousCounter.setWidth 64 =
      st.previousCounter.zeroExtend 64 := rfl
    rw [hze, mergeUint32_encode]; rfl
  refine loopsTo_msgField mergeSession 6 (by omega) (by omega)
    (st.senderChain.map encSenderChain) s5 s6 s9 _
    (fun hn => by
      cases h : st.senderChain <;> simp [h] at hn
      simp [s1, s2, s3, s4, s5, s6, emptySessionSummary, h])
    (fun body hb => ?_) ?_
  · cases h : st.senderChain with
    | none => simp [h] at hb
    | some sc =>
      simp only [h, Option.map_some, Option.some.injEq] at hb; subst hb
      simp only [mergeSession]
      rw [mergeBytes_encode _ _ (hsc_len sc h)]; dsimp only
      rw [decodeSenderChain_encSenderChain sc (hsc_len sc h)]
      simp [s6, h]
  refine loopsTo_rcvChains s6 rfl st.receiverChains [] _ s9 hrc_len ?_
  simp only [List.nil_append]
  refine loopsTo_msgField mergeSession 9 (by omega) (by omega)
    (if st.pendingPreKey then some (encPendingPreKeyX x.pending) else none)
    s7 s8 s9 _
    (fun hn => by
      cases hp : st.pendingPreKey <;> simp [hp] at hn
      simp [s1, s2, s3, s4, s5, s6, s7, s8, emptySessionSummary, hp])
    (fun body hb => ?_) ?_
  · cases hp : st.pendingPreKey with
    | false => simp [hp] at hb
    | true =>
      simp only [hp, ↓reduceIte, Option.some.injEq] at hb; subst hb
      unfold mergeSession; dsimp only
      rw [mergeBytes_encode _ _ (hpend_len hp)]
      simp [s8, hp]
  refine loopsTo_uint32Field mergeSession 10 (by omega) (by omega)
    x.remoteRegistrationId s8 s8 s9 _ (fun _ => rfl) (fun _ => ?_) ?_
  · unfold mergeSession; dsimp only
    have hze : x.remoteRegistrationId.setWidth 64 =
      x.remoteRegistrationId.zeroExtend 64 := rfl
    rw [hze, mergeUint32_encode]; rfl
  refine loopsTo_uint32Field mergeSession 11 (by omega) (by omega)
    x.localRegistrationId s8 s8 s9 _ (fun _ => rfl) (fun _ => ?_) ?_
  · unfold mergeSession; dsimp only
    have hze : x.localRegistrationId.setWidth 64 =
      x.localRegistrationId.zeroExtend 64 := rfl
    rw [hze, mergeUint32_encode]; rfl
  refine loopsTo_bytesField mergeSession 13 (by omega) (by omega)
    x.aliceBaseKey s8 s8 s9 _ (fun _ => rfl) (fun _ => ?_) ?_
  · unfold mergeSession; dsimp only; rw [mergeBytes_encode _ _ habk_len]; rfl
  refine loopsTo_msgField mergeSession 14 (by omega) (by omega)
    (if st.pendingPreKey then x.kyber.map encPendingKyberX else none)
    s8 s8 s9 _ (fun _ => rfl) (fun body hb => ?_) ?_
  · cases hp : st.pendingPreKey with
    | false => simp [hp] at hb
    | true =>
      simp only [hp, ↓reduceIte] at hb
      cases hk : x.kyber with
      | none => simp [hk] at hb
      | some pk =>
        simp only [hk, Option.map_some, Option.some.injEq] at hb; subst hb
        unfold mergeSession; dsimp only
        rw [mergeBytes_encode _ _ (hkyb_len pk hp hk)]; rfl
  refine loopsTo_bytesField mergeSession 15 (by omega) (by omega)
    st.pqRatchetState s8 s9 s9 []
    (fun he => by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, emptySessionSummary, he])
    (fun _ => ?_) (RecordCodecs.loopsTo_nil _ _)
  unfold mergeSession; dsimp only
  rw [mergeBytes_encode _ [] hpqr_len]
  rfl

def mergeRecord (m : Option SessionSummary) (tag : ℕ) (wt : WireType)
    (bs : Bytes) : Option (Option SessionSummary × Bytes) :=
  match tag with
  | 1 =>
    match mergeBytes wt bs with
    | none => none
    | some (v, r) => (decodeSessionStructure v).map fun s => (some s, r)
  | _ => skipUnknown m tag wt bs

/-- Decode `SessionRecord` (`encodeRecordUnderExtras`) into `SessionSummary`. -/
def decodeSessionRecord (bs : Bytes) : Option SessionSummary :=
  (decodeFieldsLoop mergeRecord bs.length none bs).join

/-- Soundness of `decodeSessionRecord` on `encodeRecordUnderExtras`. -/
theorem decodeSessionRecord_encodeRecordUnderExtras
    (x : RecordExtras) (g : GhostState Bytes)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31) :
    decodeSessionRecord (encodeRecordUnderExtras (fun _ => x) g) =
      some (sessionSummaryOf g.session) := by
  have hst_len : (encStateUnderExtras x g.session).length < 2 ^ 64 := by
    unfold encodeRecordUnderExtras msgField lenField at hlen
    simp only [List.length_append] at hlen; omega
  unfold decodeSessionRecord
  suffices h :
      RecordCodecs.LoopsTo mergeRecord none (encodeRecordUnderExtras (fun _ => x) g)
        (some (sessionSummaryOf g.session)) by
    rw [h _ (le_refl _)]; rfl
  unfold encodeRecordUnderExtras
  rw [← List.append_nil (msgField 1 (some (encStateUnderExtras x g.session)))]
  refine loopsTo_msgField mergeRecord 1 (by omega) (by omega)
    (some (encStateUnderExtras x g.session)) none
    (some (sessionSummaryOf g.session)) _ [] (fun h => nomatch h)
    (fun body hb => ?_) (RecordCodecs.loopsTo_nil _ _)
  cases hb
  simp only [mergeRecord]
  rw [mergeBytes_encode _ [] hst_len]; dsimp only
  rw [decodeSessionStructure_encStateUnderExtras x g.session hst_len]
  rfl

/-! ## 3. `PreKeySignalMessage` Inner `SignalMessage` Decoder (`firstMessageBody`) -/

private theorem prost_varint_eq_encodeVarint_aux :
    ∀ (k n : ℕ), n < 2 ^ (7 * k) → n < 2 ^ 64 → 1 ≤ k →
      Prost.varint n = encodeVarintAux k (BitVec.ofNat 64 n)
  | 0, _, _, _, hk => by omega
  | k + 1, n, hlt, hn64, _ => by
    unfold Prost.varint encodeVarintAux
    have hto : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn64
    by_cases h128 : n < 128
    · simp only [h128, ↓reduceDIte, hto, ↓reduceIte]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    · have hnot : ¬ ((BitVec.ofNat 64 n).toNat < 0x80) := by omega
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0; simp at hlt; omega
        · omega
      simp only [h128, ↓reduceDIte, hnot, ↓reduceIte]
      have hhead :
          BitVec.ofNat 8 (n % 128 + 128) =
            (((BitVec.ofNat 64 n &&& 0x7F) ||| 0x80).setWidth 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_or,
          BitVec.toNat_and, hto]
        have h7f : (0x7F : BitVec 64).toNat = 127 := rfl
        have h80 : (0x80 : BitVec 64).toNat = 128 := rfl
        rw [h7f, h80]
        have hland : n &&& 127 = n % 128 := Nat.and_two_pow_sub_one_eq_mod n 7
        rw [hland]
        have hlor : (n % 128) ||| 128 = n % 128 + 128 := by
          have hm : n % 128 < 2 ^ 7 := Nat.mod_lt n (by omega)
          rw [Nat.or_comm]
          simpa [Nat.add_comm] using (Nat.two_pow_add_eq_or_of_lt hm 1).symm
        rw [hlor]
      have hshift : BitVec.ofNat 64 n >>> 7 = BitVec.ofNat 64 (n / 128) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, hto, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow]
        have hdiv : n / 128 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hdiv]
      have hpow : 2 ^ (7 * (k + 1)) = 2 ^ (7 * k) * 128 := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [hhead, hshift]
      congr 1
      exact prost_varint_eq_encodeVarint_aux k (n / 128)
        (by rw [hpow] at hlt; omega) (by omega) hk1

theorem prost_varint_eq_encodeVarint {n : ℕ} (hn : n < 2 ^ 64) :
    Prost.varint n = encodeVarint (BitVec.ofNat 64 n) :=
  prost_varint_eq_encodeVarint_aux 10 n
    (Nat.lt_trans hn (by decide : 2 ^ 64 < 2 ^ (7 * 10))) hn (by omega)

def mergePreKeyInner (m : Option Bytes) (tag : ℕ) (wt : WireType)
    (bs : Bytes) : Option (Option Bytes × Bytes) :=
  match tag with
  | 1 | 5 | 6 | 7 => (mergeUint32 wt bs).map fun (_, r) => (m, r)
  | 2 | 3 | 8 => (mergeBytes wt bs).map fun (_, r) => (m, r)
  | 4 => (mergeBytes wt bs).map fun (v, r) => (some v, r)
  | _ => skipUnknown m tag wt bs

/-- Extract the serialized inner `SignalMessage` from `3 ‖ PreKeySignalMessage`. -/
def decodePreKeyInner (wire : Bytes) : Option Bytes :=
  match wire with
  | _ :: _ :: pb => (decodeFieldsLoop mergePreKeyInner pb.length none pb).join
  | _ => none

private theorem loopsTo_prost_u32 (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (opt : Option (BitVec 32)) (m r : Option Bytes) (rest : Bytes)
    (hm : ∀ x : BitVec 32, mergePreKeyInner m t .varint
      (encodeVarint (x.zeroExtend 64) ++ rest) = some (m, rest))
    (h : RecordCodecs.LoopsTo mergePreKeyInner m rest r) :
    RecordCodecs.LoopsTo mergePreKeyInner m (Prost.uint32Field t opt ++ rest) r := by
  cases opt with
  | none => simpa [Prost.uint32Field] using h
  | some x =>
    have hk : Prost.key t 0 = encodeKey t .varint := by
      unfold Prost.key encodeKey WireType.toNat
      rw [prost_varint_eq_encodeVarint (by omega), Nat.mul_comm 8 t]
    have hv : Prost.varint x.toNat = encodeVarint (x.zeroExtend 64) := by
      rw [prost_varint_eq_encodeVarint (Nat.lt_trans x.isLt (by decide))]
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]
    simp only [Prost.uint32Field, hk, hv, List.append_assoc]
    exact RecordCodecs.loopsTo_field mergePreKeyInner t .varint h1 h2 m m r
      (encodeVarint (x.zeroExtend 64)) rest (hm x) h

private theorem loopsTo_prost_bytes (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (opt : Option Bytes) (m m' r : Option Bytes) (rest : Bytes)
    (hnone : opt = none → m = m')
    (hlen : ∀ v, opt = some v → v.length < 2 ^ 64)
    (hm : ∀ v, opt = some v →
      mergePreKeyInner m t .lengthDelimited
        (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
        some (m', rest))
    (h : RecordCodecs.LoopsTo mergePreKeyInner m' rest r) :
    RecordCodecs.LoopsTo mergePreKeyInner m (Prost.bytesField t opt ++ rest) r := by
  cases opt with
  | none =>
    have he := hnone rfl; subst he; simpa [Prost.bytesField] using h
  | some v =>
    have hk : Prost.key t 2 = encodeKey t .lengthDelimited := by
      unfold Prost.key encodeKey WireType.toNat
      rw [prost_varint_eq_encodeVarint (by omega), Nat.mul_comm 8 t]
    have hv : Prost.varint v.length = encodeVarint (BitVec.ofNat 64 v.length) :=
      prost_varint_eq_encodeVarint (hlen v rfl)
    simp only [Prost.bytesField, hk, hv]
    simpa only [List.append_assoc] using
      RecordCodecs.loopsTo_field mergePreKeyInner t .lengthDelimited h1 h2 m m' r
        (encodeVarint (BitVec.ofNat 64 v.length) ++ v) rest
        (by simpa only [List.append_assoc] using hm v rfl) h

/-- `decodePreKeyInner` recovers `msg.serialized` from `3 ‖ firstMessageBody`. -/
theorem decodePreKeyInner_firstMessageBody
    (x : RecordExtras) (st : SessionState Bytes) (msg : SignalMessage)
    (hlen : (firstMessageBody x st msg).length < 2 ^ 64) :
    decodePreKeyInner (wirePrekey :: firstMessageBody x st msg) =
      some msg.serialized := by
  unfold firstMessageBody PreKeySignalMessage.new at hlen ⊢
  dsimp only at hlen ⊢
  unfold decodePreKeyInner
  suffices h :
      RecordCodecs.LoopsTo mergePreKeyInner none
        (ProtoPreKeySignalMessage.encode
          { registrationId := some x.localRegistrationId,
            preKeyId := x.pending.preKeyId,
            signedPreKeyId := some x.pending.signedPreKeyId,
            kyberPreKeyId := (x.kyber.map fun k => (⟨k.preKeyId, k.ciphertext⟩ : KyberPayload)).map (·.preKeyId),
            kyberCiphertext := (x.kyber.map fun k => (⟨k.preKeyId, k.ciphertext⟩ : KyberPayload)).map (·.ciphertext),
            baseKey := some x.pending.baseKey.serialize,
            identityKey := some st.localIdentity.serialize,
            message := some msg.serialized })
        (some msg.serialized) by
    dsimp only; rw [h _ (le_refl _)]; rfl
  unfold ProtoPreKeySignalMessage.encode at hlen ⊢
  simp only [List.length_cons, List.length_append] at hlen
  have hmsg_len : msg.serialized.length < 2 ^ 64 := by
    simp only [Prost.bytesField, List.length_append] at hlen; omega
  have hct_len : ∀ v,
      ((x.kyber.map fun k => (⟨k.preKeyId, k.ciphertext⟩ : KyberPayload)).map (·.ciphertext)) =
        some v → v.length < 2 ^ 64 := by
    intro v hv; rw [hv] at hlen
    simp only [Prost.bytesField, List.length_append] at hlen; omega
  simp only [List.append_assoc]
  rw [← List.append_nil (Prost.bytesField 8 _)]
  refine loopsTo_prost_u32 1 (by omega) (by omega) _ none _ _
    (fun _ => by unfold mergePreKeyInner; dsimp only; rw [mergeUint32_encode]; rfl) ?_
  refine loopsTo_prost_bytes 2 (by omega) (by omega) _ none none _ _
    (fun _ => rfl)
    (fun v hv => by cases hv; simp [PublicKey.serialize])
    (fun v hv => by
      cases hv; unfold mergePreKeyInner; dsimp only
      rw [mergeBytes_encode _ _ (by simp [PublicKey.serialize])]; rfl) ?_
  refine loopsTo_prost_bytes 3 (by omega) (by omega) _ none none _ _
    (fun _ => rfl)
    (fun v hv => by cases hv; simp [IdentityKey.serialize, PublicKey.serialize])
    (fun v hv => by
      cases hv; unfold mergePreKeyInner; dsimp only
      rw [mergeBytes_encode _ _ (by simp [IdentityKey.serialize, PublicKey.serialize])]; rfl) ?_
  refine loopsTo_prost_bytes 4 (by omega) (by omega) (some msg.serialized)
    none (some msg.serialized) _ _ (fun h => nomatch h)
    (fun v hv => by cases hv; exact hmsg_len)
    (fun v hv => by
      cases hv; unfold mergePreKeyInner; dsimp only
      rw [mergeBytes_encode _ _ hmsg_len]; rfl) ?_
  refine loopsTo_prost_u32 5 (by omega) (by omega) _ (some msg.serialized) _ _
    (fun _ => by unfold mergePreKeyInner; dsimp only; rw [mergeUint32_encode]; rfl) ?_
  refine loopsTo_prost_u32 6 (by omega) (by omega) _ (some msg.serialized) _ _
    (fun _ => by unfold mergePreKeyInner; dsimp only; rw [mergeUint32_encode]; rfl) ?_
  refine loopsTo_prost_u32 7 (by omega) (by omega) _ (some msg.serialized) _ _
    (fun _ => by unfold mergePreKeyInner; dsimp only; rw [mergeUint32_encode]; rfl) ?_
  refine loopsTo_prost_bytes 8 (by omega) (by omega) _
    (some msg.serialized) (some msg.serialized) _ [] (fun _ => rfl)
    hct_len
    (fun v hv => by
      unfold mergePreKeyInner; dsimp only
      rw [mergeBytes_encode _ [] (hct_len v hv)]; rfl)
    (RecordCodecs.loopsTo_nil _ _)

/-! ## 4. `SignalMessage.new` MAC & Protobuf Extraction -/

theorem computeMac_length (F : ShaCompress) (s r : IdentityKey)
    (macKey : BitVec 256) (msg : Bytes) :
    (computeMac F s r macKey msg).length = macLength := by
  unfold computeMac HMAC.hmacSha256Trunc8 macLength
  have hlen : (HMAC.hmacWith F (HMAC.keyToBytes32 macKey)
      ((macIds s r).toList ++ msg)).length = 32 := by
    unfold HMAC.hmacWith HMAC.sha256With
    simp [HMAC.toBEBytes]
  rw [List.length_take, hlen]
  rfl

/-- Every `SignalMessage.new` passes `verifyMac` under its own parameters. -/
theorem signalMessage_new_verifyMac
    (F : ShaCompress) (codec : SignalMessageProtoCodec) (v : BitVec 8)
    (macKey : BitVec 256) (addrs : Option Bytes) (rk : PublicKey)
    (ctr pctr : BitVec 32) (ct : Bytes) (sId rId : IdentityKey) (pqr : Bytes) :
    (SignalMessage.new F codec v macKey addrs rk ctr pctr ct sId rId pqr).verifyMac
      F sId rId macKey = true := by
  unfold SignalMessage.new SignalMessage.verifyMac
  dsimp only
  set content := serializeContent codec v rk ctr pctr ct pqr addrs
  set mac := computeMac F sId rId macKey content
  have hmac : mac.length = macLength := computeMac_length F sId rId macKey content
  have hsub : (content ++ mac).length - macLength = content.length := by
    rw [List.length_append, hmac]; omega
  rw [hsub, List.take_left, List.drop_left]
  exact beq_self_eq_true mac

/-- Extract the decoded `ProtoSignalMessage` from a `SignalMessage.new` wire blob. -/
def decodeSignalProto (bs : Bytes) : Option ProtoSignalMessage :=
  protoSignalCodec.decode ((bs.take (bs.length - macLength)).drop 1)

theorem decodeSignalProto_signalMessage_new
    (F : ShaCompress) (v : BitVec 8) (macKey : BitVec 256)
    (addrs : Option Bytes) (rk : PublicKey) (ctr pctr : BitVec 32)
    (ct : Bytes) (sId rId : IdentityKey) (pqr : Bytes)
    (hct : ct.length < 2 ^ 64) (hpqr : pqr.length < 2 ^ 64)
    (haddrs : ∀ a, addrs = some a → a.length < 2 ^ 64) :
    decodeSignalProto
      (SignalMessage.new F protoSignalCodec v macKey addrs rk ctr pctr ct
        sId rId pqr).serialized =
      some { ratchetKey := some rk.serialize, counter := some ctr,
             previousCounter := some pctr, ciphertext := some ct,
             pqRatchet := if pqr.isEmpty then none else some pqr,
             addresses := addrs } := by
  unfold decodeSignalProto SignalMessage.new serializeContent
  dsimp only
  set psm : ProtoSignalMessage :=
    { ratchetKey := some rk.serialize, counter := some ctr,
      previousCounter := some pctr, ciphertext := some ct,
      pqRatchet := if pqr.isEmpty then none else some pqr, addresses := addrs }
  set content := versionByte v :: protoSignalCodec.encode psm
  set mac := computeMac F sId rId macKey content
  have hmac : mac.length = macLength := computeMac_length F sId rId macKey content
  have hsub : (content ++ mac).length - macLength = content.length := by
    rw [List.length_append, hmac]; omega
  rw [hsub, List.take_left]
  simp only [content, List.drop_succ_cons, List.drop_zero]
  apply protoSignalCodec_roundTrip psm
  intro w hw
  rcases hw with h1 | h2 | h3 | h4
  · cases h1; simp [PublicKey.serialize]
  · cases h2; exact hct
  · dsimp only [psm] at h3
    split at h3
    · cases h3
    · cases h3; exact hpqr
  · exact haddrs w h4

/-! ## 5. Kyber Pre-Key Record Extractor (`kyberRecordBytes`) -/

/-- Decode a `SignedPreKeyRecordStructure` and strip the `0x08` key-type prefixes
from `publicKey` and `privateKey`, returning `(rawPk, rawSk)`. -/
def decodeKyberRecord (bs : Bytes) : Option (Bytes × Bytes) :=
  match SignedPreKeyRecordStructure.decode bs with
  | some r => some (r.publicKey.drop 1, r.privateKey.drop 1)
  | none => none

theorem decodeKyberRecord_kyberRecordBytes (id : BitVec 32) (k : PqKyberKey) :
    decodeKyberRecord (kyberRecordBytes id k) =
      some (k.pub.toList, k.sec.toList) := by
  unfold decodeKyberRecord kyberRecordBytes
  have hpub : (kyberKey k.pub).length < 2 ^ 64 := by simp [kyberKey]
  have hpriv : (0x08#8 :: k.sec.toList).length < 2 ^ 64 := by simp
  have hsig : k.sig.toList.length < 2 ^ 64 := by simp
  rw [SignedPreKeyRecordStructure.decode_encode _ hpub hpriv hsig]
  simp [kyberKey]

end BugInjection.Proofs.Computational.Tier1a.SessionDecode
