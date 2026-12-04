/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase

/-!
# SPQR `prost::Message::encoded_len` `AbiSpec` & Pure `Proto` Bridges (`Cli.SpqrSendEncodedLenBridge`)

Defines the generic `prostEncodedLenSpec` `AbiSpec` (`@[simp]` `FrameX16` & `FrameX30`) and pure
`encodedLen` equality and non-overflow bound bridges to `CryptoVerification.LibsignalSpqrV1.Proto`
(`V1State`, `ChainPB`, `VersionNegotiationPB`, and `PqRatchetState` / `Proto.encodeState`) so
`spqr::send::<Coins>`'s inlined `PqRatchetState::encode_to_vec` knows the pre-allocated capacity
equals `(Proto.encodeState st).length` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge

open Carbon (AbiSpec CalleeSavedPreserved SepProp MachineRegs regsOwn StackBelow)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder ProtoPolynomialEncoder
  ProtoPolynomialDecoder ProtoAuthenticator ChainPB VersionNegotiationPB
  V1State PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeKey encodeBoolField
  encodeRepeatedBytes encodeMessage encodeOptMessage encodeState)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen u32VarintFieldEncodedLen
  authenticatorPBEncodedLen chainPBEncodedLen versionNegotiationPBEncodedLen
  chainPBEncodedLen_eq_proto versionNegotiationPBEncodedLen_eq_proto)

/-! ## 1. Generic `prost::Message::encoded_len` `AbiSpec` & Return Continuation -/

/-- Generic `prost::Message::encoded_len(&self @ x0) -> usize @ x0` contract. -/
@[expose] def prostEncodedLenSpec (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ encLen < 2 ^ 63⌝ ∗
    ownPred
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 encLen⌝ ∗
    ownPred

@[simp]
theorem prostEncodedLenSpec_frameX16 (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) :
    (prostEncodedLenSpec selfPtr ownPred encLen stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem prostEncodedLenSpec_frameX30 (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) :
    (prostEncodedLenSpec selfPtr ownPred encLen stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def encLenRetPost (rb : MachineRegs) (ownPred : SepProp) (encLen stackNeed : Nat) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ ⌜rb'.x0 = BitVec.ofNat 64 encLen⌝ ∗ ownPred

/-! ## 2. Pure `encodedLen` Models & `LibsignalSpqrV1.Proto` Bridge Theorems -/

@[expose] def repeatedBytesBodiesLen (vss : List (List (BitVec 8))) : Nat :=
  vss.foldl (fun acc v => acc + (varintLen (BitVec.ofNat 64 v.length) + v.length)) 0

@[expose] def repeatedBytesFieldEncodedLen (vss : List (List (BitVec 8))) : Nat :=
  repeatedBytesBodiesLen vss + vss.length

theorem repeatedBytesBodiesLen_cons (v : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    repeatedBytesBodiesLen (v :: rest) =
      (varintLen (BitVec.ofNat 64 v.length) + v.length) + repeatedBytesBodiesLen rest :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.repeatedBytesBodiesLen_cons v rest

theorem encodeKey_len_one (tag : BitVec 32) (wt : WireType)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeKey tag wt).length = 1 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeKey_len_one tag wt htag

theorem repeatedBytesFieldEncodedLen_eq_proto (tag : BitVec 32)
    (vss : List (List (BitVec 8))) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeRepeatedBytes tag vss).length = repeatedBytesFieldEncodedLen vss :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.repeatedBytesFieldEncodedLen_eq_proto tag vss htag

@[expose] def boolFieldEncodedLen (b : Bool) : Nat :=
  if b then 2 else 0

theorem boolFieldEncodedLen_eq_proto (tag : BitVec 32) (b : Bool)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeBoolField tag b).length = boolFieldEncodedLen b :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.boolFieldEncodedLen_eq_proto tag b htag

theorem encodeMessage_length {M : Type} (encRaw : M → List (BitVec 8))
    (tag : BitVec 32) (m : M) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeMessage encRaw tag m).length =
      1 + varintLen (BitVec.ofNat 64 (encRaw m).length) + (encRaw m).length :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeMessage_length encRaw tag m htag

theorem encodeOptMessage_length {M : Type} (encRaw : M → List (BitVec 8))
    (tag : BitVec 32) (opt : Option M) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeOptMessage encRaw tag opt).length =
      match opt with
      | none => 0
      | some m => 1 + varintLen (BitVec.ofNat 64 (encRaw m).length) + (encRaw m).length :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeOptMessage_length encRaw tag opt htag

@[expose] def optAuthenticatorFieldEncodedLen : Option ProtoAuthenticator → Nat
  | none => 0
  | some a =>
    let inner := authenticatorPBEncodedLen a
    1 + varintLen (BitVec.ofNat 64 inner) + inner

theorem optAuthenticatorFieldEncodedLen_eq_proto (tag : BitVec 32)
    (opt : Option ProtoAuthenticator) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeOptMessage ProtoAuthenticator.encodeRaw tag opt).length =
      optAuthenticatorFieldEncodedLen opt :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.optAuthenticatorFieldEncodedLen_eq_proto tag opt htag

@[expose] def protoPolyEncoderEncodedLen (pb : ProtoPolynomialEncoder) : Nat :=
  u32VarintFieldEncodedLen pb.idx +
    repeatedBytesFieldEncodedLen pb.pts +
    repeatedBytesFieldEncodedLen pb.polys

@[expose] def protoPolyDecoderEncodedLen (pb : ProtoPolynomialDecoder) : Nat :=
  u32VarintFieldEncodedLen pb.ptsNeeded +
    u32VarintFieldEncodedLen pb.polys +
    repeatedBytesFieldEncodedLen pb.pts +
    boolFieldEncodedLen pb.isComplete

theorem polyEncoder_encodedLen_eq (m : PolynomialEncoder) :
    PolynomialEncoder.encodedLen m =
      u32VarintFieldEncodedLen m.idx +
        repeatedBytesFieldEncodedLen m.pts +
        repeatedBytesFieldEncodedLen m.polys :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.polyEncoder_encodedLen_eq m

theorem polyDecoder_encodedLen_eq (m : PolynomialDecoder) :
    PolynomialDecoder.encodedLen m =
      u32VarintFieldEncodedLen m.ptsNeeded +
        u32VarintFieldEncodedLen m.polys +
        repeatedBytesFieldEncodedLen m.pts +
        boolFieldEncodedLen m.isComplete :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.polyDecoder_encodedLen_eq m

@[expose] def optMsgFieldLen (innerLen : Nat) : Nat :=
  1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen

@[expose] def optVersionNegotiationPBFieldEncodedLen : Option VersionNegotiationPB → Nat
  | none => 0
  | some vn => optMsgFieldLen (versionNegotiationPBEncodedLen vn)

theorem optVersionNegotiationPBFieldEncodedLen_eq_proto (tag : BitVec 32)
    (opt : Option VersionNegotiationPB) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeOptMessage VersionNegotiationPB.encodeRaw tag opt).length =
      optVersionNegotiationPBFieldEncodedLen opt := by
  rw [encodeOptMessage_length VersionNegotiationPB.encodeRaw tag opt htag]
  cases opt with
  | none => rfl
  | some vn =>
    have hvn : (VersionNegotiationPB.encodeRaw vn).length = versionNegotiationPBEncodedLen vn :=
      versionNegotiationPBEncodedLen_eq_proto vn
    simp [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen, hvn]

@[expose] def optChainPBFieldEncodedLen : Option ChainPB → Nat
  | none => 0
  | some ch => optMsgFieldLen (chainPBEncodedLen ch)

theorem optChainPBFieldEncodedLen_eq_proto (tag : BitVec 32)
    (opt : Option ChainPB) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeOptMessage ChainPB.encodeRaw tag opt).length =
      optChainPBFieldEncodedLen opt := by
  rw [encodeOptMessage_length ChainPB.encodeRaw tag opt htag]
  cases opt with
  | none => rfl
  | some ch =>
    have hch : (ChainPB.encodeRaw ch).length = chainPBEncodedLen ch :=
      chainPBEncodedLen_eq_proto ch
    simp [optChainPBFieldEncodedLen, optMsgFieldLen, hch]

theorem chainPB_encodedLen_eq_encode_length (ch : ChainPB) :
    chainPBEncodedLen ch = (ChainPB.encode ch).length ∧
      ChainPB.encodedLen ch = (ChainPB.encode ch).length ∧
      ChainPB.encodedLen ch = (ChainPB.encodeRaw ch).length :=
  ⟨(chainPBEncodedLen_eq_proto ch).symm, rfl, rfl⟩

/-- Explicit `Nat` formula computed by `V1State::encoded_len` for each `V1State.InnerState` arm. -/
@[expose] def v1StateInnerEncodedLen : V1State.InnerState → Nat
  | .keysUnsampled v =>
    optMsgFieldLen (match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.KeysUnsampled.encodedLen u))
  | .keysSampled v =>
    optMsgFieldLen ((match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.HeaderSent.encodedLen u)) +
      (match v.sendingHdr with | none => 0 | some p => optMsgFieldLen (PolynomialEncoder.encodedLen p)))
  | .headerSent v =>
    optMsgFieldLen (V1State.Chunked.HeaderSent.encodedLen v)
  | .ct1Received v =>
    optMsgFieldLen ((match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.EkSentCt1Received.encodedLen u)) +
      (match v.sendingEk with | none => 0 | some p => optMsgFieldLen (PolynomialEncoder.encodedLen p)))
  | .ekSentCt1Received v =>
    optMsgFieldLen ((match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.EkSentCt1Received.encodedLen u)) +
      (match v.receivingCt2 with | none => 0 | some p => optMsgFieldLen (PolynomialDecoder.encodedLen p)))
  | .noHeaderReceived v =>
    optMsgFieldLen ((match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.NoHeaderReceived.encodedLen u)) +
      (match v.receivingHdr with | none => 0 | some p => optMsgFieldLen (PolynomialDecoder.encodedLen p)))
  | .headerReceived v =>
    optMsgFieldLen ((match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.HeaderReceived.encodedLen u)) +
      (match v.receivingEk with | none => 0 | some p => optMsgFieldLen (PolynomialDecoder.encodedLen p)))
  | .ct1Sampled v =>
    optMsgFieldLen (V1State.Chunked.Ct1Sampled.encodedLen v)
  | .ekReceivedCt1Sampled v =>
    optMsgFieldLen ((match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) +
      (match v.sendingCt1 with | none => 0 | some p => optMsgFieldLen (PolynomialEncoder.encodedLen p)))
  | .ct1Acknowledged v =>
    optMsgFieldLen ((match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.Ct1Sent.encodedLen u)) +
      (match v.receivingEk with | none => 0 | some p => optMsgFieldLen (PolynomialDecoder.encodedLen p)))
  | .ct2Sampled v =>
    optMsgFieldLen ((match v.uc with | none => 0 | some u => optMsgFieldLen (V1State.Unchunked.Ct2Sent.encodedLen u)) +
      (match v.sendingCt2 with | none => 0 | some p => optMsgFieldLen (PolynomialEncoder.encodedLen p)))

@[expose] def v1StateEncodedLen (pb : V1State) : Nat :=
  match pb.innerState with
  | none => 0
  | some is => v1StateInnerEncodedLen is

theorem v1StateInnerEncodedLen_eq_proto (is : V1State.InnerState) :
    v1StateInnerEncodedLen is = V1State.InnerState.encodedLen is := by
  have h2 : ∀ {A B : Type} (fA : A → List (BitVec 8)) (fB : B → List (BitVec 8))
      (t1 t2 : BitVec 32) (o1 : Option A) (o2 : Option B),
      (t1 ≥ 1#32 ∧ t1 ≤ 15#32) → (t2 ≥ 1#32 ∧ t2 ≤ 15#32) →
      (encodeOptMessage fA t1 o1 ++ encodeOptMessage fB t2 o2).length =
        (match o1 with | none => 0 | some a => optMsgFieldLen (fA a).length) +
        (match o2 with | none => 0 | some b => optMsgFieldLen (fB b).length) := by
    intro A B fA fB t1 t2 o1 o2 h1 h2
    rw [List.length_append, encodeOptMessage_length fA t1 o1 h1, encodeOptMessage_length fB t2 o2 h2]
    cases o1 <;> cases o2 <;> rfl
  cases is with
  | keysUnsampled v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 1#32 v ⟨by decide, by decide⟩]
    dsimp only [V1State.Chunked.KeysUnsampled.encodeRaw, optMsgFieldLen]
    rw [encodeOptMessage_length _ 1#32 v.uc ⟨by decide, by decide⟩]; cases v.uc <;> rfl
  | headerSent v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode, optMsgFieldLen]
    rw [encodeMessage_length _ 3#32 v ⟨by decide, by decide⟩]; rfl
  | ct1Sampled v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode, optMsgFieldLen]
    rw [encodeMessage_length _ 8#32 v ⟨by decide, by decide⟩]; rfl
  | keysSampled v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 2#32 v ⟨by decide, by decide⟩, V1State.Chunked.KeysSampled.encodeRaw,
      h2 _ _ 1#32 2#32 v.uc v.sendingHdr ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
    cases v.uc <;> cases v.sendingHdr <;> rfl
  | ct1Received v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 4#32 v ⟨by decide, by decide⟩, V1State.Chunked.Ct1Received.encodeRaw,
      h2 _ _ 1#32 2#32 v.uc v.sendingEk ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
    cases v.uc <;> cases v.sendingEk <;> rfl
  | ekSentCt1Received v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 5#32 v ⟨by decide, by decide⟩, V1State.Chunked.EkSentCt1Received.encodeRaw,
      h2 _ _ 1#32 3#32 v.uc v.receivingCt2 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
    cases v.uc <;> cases v.receivingCt2 <;> rfl
  | noHeaderReceived v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 6#32 v ⟨by decide, by decide⟩, V1State.Chunked.NoHeaderReceived.encodeRaw,
      h2 _ _ 1#32 2#32 v.uc v.receivingHdr ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
    cases v.uc <;> cases v.receivingHdr <;> rfl
  | headerReceived v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 7#32 v ⟨by decide, by decide⟩, V1State.Chunked.HeaderReceived.encodeRaw,
      h2 _ _ 1#32 2#32 v.uc v.receivingEk ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
    cases v.uc <;> cases v.receivingEk <;> rfl
  | ekReceivedCt1Sampled v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 9#32 v ⟨by decide, by decide⟩, V1State.Chunked.EkReceivedCt1Sampled.encodeRaw,
      h2 _ _ 1#32 2#32 v.uc v.sendingCt1 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
    cases v.uc <;> cases v.sendingCt1 <;> rfl
  | ct1Acknowledged v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 10#32 v ⟨by decide, by decide⟩, V1State.Chunked.Ct1Acknowledged.encodeRaw,
      h2 _ _ 1#32 2#32 v.uc v.receivingEk ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
    cases v.uc <;> cases v.receivingEk <;> rfl
  | ct2Sampled v =>
    dsimp only [v1StateInnerEncodedLen, V1State.InnerState.encodedLen, V1State.InnerState.encode]
    rw [encodeMessage_length _ 11#32 v ⟨by decide, by decide⟩, V1State.Chunked.Ct2Sampled.encodeRaw,
      h2 _ _ 1#32 2#32 v.uc v.sendingCt2 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
    cases v.uc <;> cases v.sendingCt2 <;> rfl

theorem v1StateEncodedLen_eq_proto (pb : V1State) :
    v1StateEncodedLen pb = V1State.encodedLen pb := by
  dsimp only [v1StateEncodedLen, V1State.encodedLen, V1State.encodeRaw]
  cases pb.innerState with
  | none => rfl
  | some is => exact v1StateInnerEncodedLen_eq_proto is

theorem v1State_encodedLen_eq_encode_length (pb : V1State) :
    v1StateEncodedLen pb = (V1State.encode pb).length ∧
      V1State.encodedLen pb = (V1State.encode pb).length ∧
      V1State.encodedLen pb = (V1State.encodeRaw pb).length :=
  ⟨v1StateEncodedLen_eq_proto pb, rfl, rfl⟩

@[expose] def optPqRatchetInnerFieldEncodedLen : Option PqRatchetState.Inner → Nat
  | none => 0
  | some (.v1 pb) => optMsgFieldLen (V1State.encodedLen pb)

theorem optPqRatchetInnerFieldEncodedLen_eq_proto (opt : Option PqRatchetState.Inner) :
    (match opt with | none => ([] : List (BitVec 8)) | some i => PqRatchetState.Inner.encode i).length =
      optPqRatchetInnerFieldEncodedLen opt := by
  cases opt with
  | none => rfl
  | some i =>
    cases i with
    | v1 pb =>
      dsimp only [PqRatchetState.Inner.encode, optPqRatchetInnerFieldEncodedLen, optMsgFieldLen]
      exact encodeMessage_length V1State.encodeRaw 3#32 pb ⟨by decide, by decide⟩

/-- Total pre-reserved buffer capacity computed by `PqRatchetState::encoded_len` before allocation
in `spqr::send::<Coins>`'s inlined `PqRatchetState::encode_to_vec`. -/
@[expose] def pqRatchetStateEncodedLen (st : PqRatchetState) : Nat :=
  optVersionNegotiationPBFieldEncodedLen st.versionNegotiation +
    optChainPBFieldEncodedLen st.chain +
    optPqRatchetInnerFieldEncodedLen st.inner

theorem pqRatchetStateEncodedLen_eq_proto (st : PqRatchetState) :
    pqRatchetStateEncodedLen st = PqRatchetState.encodedLen st := by
  unfold pqRatchetStateEncodedLen PqRatchetState.encodedLen PqRatchetState.encodeRaw
  simp only [List.length_append,
    optVersionNegotiationPBFieldEncodedLen_eq_proto 1#32 st.versionNegotiation ⟨by decide, by decide⟩,
    optChainPBFieldEncodedLen_eq_proto 2#32 st.chain ⟨by decide, by decide⟩]
  congr 1
  exact (optPqRatchetInnerFieldEncodedLen_eq_proto st.inner).symm

theorem pqRatchetStateEncodedLen_eq_encodeState_length (st : PqRatchetState) :
    pqRatchetStateEncodedLen st = (encodeState st).length ∧
      PqRatchetState.encodedLen st = (encodeState st).length :=
  ⟨pqRatchetStateEncodedLen_eq_proto st, rfl⟩

theorem max_malloc_req_lt_pow62 : MAX_MALLOC_REQ < 2 ^ 62 := by
  unfold MAX_MALLOC_REQ; decide

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  unfold MAX_MALLOC_REQ; decide

/-- Non-overflow sub-message bounds inherited from `(Proto.encodeState st).length < B`
(e.g. `B = 2 ^ 62`, `B = MAX_MALLOC_REQ`, or `B = 2 ^ 63`). -/
theorem pqRatchetState_subbounds_of_lt {st : PqRatchetState} {B : Nat}
    (hfit : (encodeState st).length < B) :
    pqRatchetStateEncodedLen st < B ∧
      (∀ vn, st.versionNegotiation = some vn →
        versionNegotiationPBEncodedLen vn < B ∧ VersionNegotiationPB.encodedLen vn < B) ∧
      (∀ ch, st.chain = some ch →
        chainPBEncodedLen ch < B ∧ ChainPB.encodedLen ch < B) ∧
      (∀ pb, st.inner = some (.v1 pb) →
        v1StateEncodedLen pb < B ∧ V1State.encodedLen pb < B) := by
  rw [← (pqRatchetStateEncodedLen_eq_encodeState_length st).1] at hfit
  refine ⟨hfit, ?_, ?_, ?_⟩
  · intro vn hvn; unfold pqRatchetStateEncodedLen at hfit; rw [hvn] at hfit
    dsimp only [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen] at hfit
    rw [versionNegotiationPBEncodedLen_eq_proto vn]; omega
  · intro ch hch; unfold pqRatchetStateEncodedLen at hfit; rw [hch] at hfit
    dsimp only [optChainPBFieldEncodedLen, optMsgFieldLen] at hfit
    rw [chainPBEncodedLen_eq_proto ch]; omega
  · intro pb hpb; unfold pqRatchetStateEncodedLen at hfit; rw [hpb] at hfit
    dsimp only [optPqRatchetInnerFieldEncodedLen, optMsgFieldLen] at hfit
    rw [v1StateEncodedLen_eq_proto pb]; omega

end LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
