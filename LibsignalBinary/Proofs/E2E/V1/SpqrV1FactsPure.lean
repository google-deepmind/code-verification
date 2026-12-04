/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init

/-!
# Pure SPQR V1 send-message length bounds

**Checked by Lean.** Machine-free bounds on serialized SPQR V1 messages: every message produced by
`(spqrV1 F K).send` has length `≤ 64` bytes (`spqrV1Send_msg_len_le`).
-/

public section

namespace CryptoVerification.E2E.V1

set_option autoImplicit false

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.HKDF (Salt)
open CryptoVerification.LibsignalTripleRatchet (SpqrModel)
open CryptoVerification.LibsignalSpqrV1

private def sendResolveChain (hkdf : HkdfFn) (chain : Option ChainPB)
    (vn : Option VersionNegotiationPB) : SpqrApiResult (Option Chain) :=
  match chain with
  | none => match vn with
    | some v => if BitVec.slt Version.v0.toI32 v.minVersion then do
        let c ← SpqrApiResult.ofError (chainFromVersionNegotiation hkdf v); pure (some c)
      else pure none
    | none => .error (.err .chainNotAvailable)
  | some pb => do let c ← SpqrApiResult.ofError (Chain.fromPb pb); pure (some c)

private def sendStepChain (hkdf : HkdfFn) (chain : Option Chain) (key : Option EpochSecret)
    (epoch : BitVec 64) : SpqrApiResult (BitVec 32 × Bytes × Option ChainPB) :=
  match chain with
  | none =>
    if key.isNone then pure (0#32, ([] : Bytes), (none : Option ChainPB))
    else .error (.panic .sendKeySomeWithoutChain)
  | some chain0 => do
    let chain1 ← match key with
      | some epochSecret => SpqrApiResult.ofChainPanic (chain0.addEpoch hkdf epochSecret)
      | none => pure chain0
    if epoch == 0#64 then .error (.panic .sendEpochUnderflow) else do
      let (chain2, (idx, mk)) ← SpqrApiResult.ofChainResult (chain1.sendKey hkdf (epoch - 1#64))
      pure (idx, mk, some chain2.intoPb)

private def sendChainPhase (hkdf : HkdfFn) (chain : Option ChainPB)
    (vn : Option VersionNegotiationPB) (key : Option EpochSecret) (epoch : BitVec 64) :
    SpqrApiResult (BitVec 32 × Bytes × Option ChainPB) := do
  let ch ← sendResolveChain hkdf chain vn; sendStepChain hkdf ch key epoch

private theorem sendAfterStates_eq_bind_sendChainPhase (D : SpqrApiDeps) (hkdf : HkdfFn)
    (statePb : PqRatchetStatePB D.V1StatePB) (msg : D.MessageV1) (key : Option EpochSecret)
    (state : D.States) :
    sendAfterStates D hkdf statePb msg key state =
      match sendChainPhase hkdf statePb.chain statePb.versionNegotiation key (D.msgEpoch msg) with
      | .error e => .error e
      | .ok (index, msgKey, chainPb) =>
        let msgBytes := D.msgSerialize msg index
        match msgBytes with
        | [] => .error (.panic .sendMsgEmpty)
        | b0 :: _ =>
          if b0 != Version.v1.toU8 then .error (.panic .sendMsgBadVersion)
          else .ok { state := D.encodeState
                       { inner := some (D.statesIntoPb state)
                         versionNegotiation := statePb.versionNegotiation
                         chain := chainPb },
                     msg := msgBytes,
                     key := if msgKey.isEmpty then none else some msgKey } := by
  unfold sendAfterStates sendChainPhase sendResolveChain sendStepChain
  cases statePb.chain with
  | none =>
    cases statePb.versionNegotiation with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]; split
      · rcases SpqrApiResult.ofError (chainFromVersionNegotiation hkdf v) with _ | c
        · rfl
        · dsimp only; rcases key with _ | es <;> dsimp only
          · split <;> [rfl; (rcases SpqrApiResult.ofChainResult _ with _ | ⟨_, _, _⟩ <;> rfl)]
          · rcases SpqrApiResult.ofChainPanic (c.addEpoch hkdf es) with _ | c1
            · rfl
            · dsimp only
              split <;> [rfl; (rcases SpqrApiResult.ofChainResult _ with _ | ⟨_, _, _⟩ <;> rfl)]
      · dsimp only; split <;> rfl
  | some pb =>
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rcases SpqrApiResult.ofError (Chain.fromPb pb) with _ | c
    · rfl
    · dsimp only; rcases key with _ | es <;> dsimp only
      · split <;> [rfl; (rcases SpqrApiResult.ofChainResult _ with _ | ⟨_, _, _⟩ <;> rfl)]
      · rcases SpqrApiResult.ofChainPanic (c.addEpoch hkdf es) with _ | c1
        · rfl
        · dsimp only
          split <;> [rfl; (rcases SpqrApiResult.ofChainResult _ with _ | ⟨_, _, _⟩ <;> rfl)]

private theorem encodeVarintLoop_length_le (fuel : Nat) (a : BitVec 64) :
    (encodeVarintLoop fuel a).length ≤ fuel := by
  induction fuel generalizing a with
  | zero => simp [encodeVarintLoop]
  | succ fuel ih =>
    simp only [encodeVarintLoop]; split
    · simp
    · simp only [List.length_cons]; have := ih (a >>> 7); omega

private theorem encode_varint_length_le (a : BitVec 64) (into : Bytes) :
    (encode_varint a into).length ≤ into.length + 10 := by
  change (into ++ encodeVarintLoop MAX_VARINT_BYTES_LEN a).length ≤ into.length + 10
  rw [List.length_append]
  have h := encodeVarintLoop_length_le MAX_VARINT_BYTES_LEN a
  have hm : MAX_VARINT_BYTES_LEN = 10 := rfl
  omega

private theorem encode_chunk_length_le (epoch : Epoch) (index : BitVec 32) (b : BitVec 8)
    (c : spqrPolyApi.Chunk) :
    (encode_chunk c
      (encode_varint (index.zeroExtend 64) (encode_varint epoch [1#8]) ++ [b])).length ≤ 64 := by
  unfold encode_chunk
  have h1 := encode_varint_length_le epoch [1#8]
  have h2 := encode_varint_length_le (index.zeroExtend 64) (encode_varint epoch [1#8])
  have h3 := encode_varint_length_le ((spqrPolyApi.chunkIndex c).zeroExtend 64)
    (encode_varint (index.zeroExtend 64) (encode_varint epoch [1#8]) ++ [b])
  have hlen1 : ([1#8] : Bytes).length = 1 := rfl
  have hc : (spqrPolyApi.chunkData c).toList.length = 32 := List.Vector.toList_length _
  simp only [List.length_append, List.length_singleton, hc] at h3 ⊢
  omega

private theorem message_serialize_length_le (m : Message spqrPolyApi) (index : BitVec 32) :
    (m.serialize index).length ≤ 64 := by
  rcases m with ⟨epoch, payload⟩
  unfold Message.serialize
  dsimp only
  have h1 := encode_varint_length_le epoch [1#8]
  have h2 := encode_varint_length_le (index.zeroExtend 64) (encode_varint epoch [1#8])
  have hlen1 : ([1#8] : Bytes).length = 1 := rfl
  cases payload with
  | none | ct1Ack _ =>
    simp only [List.length_append, List.length_singleton]
    omega
  | hdr c | ek c | ekCt1Ack c | ct1 c | ct2 c =>
    exact encode_chunk_length_le epoch index _ c

/-- Every message of a successful `sendAfterStates` is `D.msgSerialize msg index` for some index. -/
theorem sendAfterStates_msg_eq (D : SpqrApiDeps) (hkdf : HkdfFn)
    (statePb : PqRatchetStatePB D.V1StatePB) (msg : D.MessageV1) (key : Option EpochSecret)
    (state : D.States) {s : Send} (h : sendAfterStates D hkdf statePb msg key state = .ok s) :
    ∃ index, s.msg = D.msgSerialize msg index := by
  rw [sendAfterStates_eq_bind_sendChainPhase] at h
  rcases hc : sendChainPhase hkdf statePb.chain statePb.versionNegotiation key (D.msgEpoch msg) with
    e | ⟨index, msgKey, chainPb⟩
  · rw [hc] at h
    cases h
  · rw [hc] at h
    dsimp only at h
    refine ⟨index, ?_⟩
    rcases hser : D.msgSerialize msg index with _ | ⟨b0, tl⟩
    · rw [hser] at h
      cases h
    · rw [hser] at h
      dsimp only at h
      split at h
      · cases h
      · cases h
        rfl

/-- Every PQ ratchet message returned by `(spqrV1 F K).send` has length at most 64 bytes. -/
theorem spqrV1Send_msg_len_le (F : ShaCompress) (K : MlKem) (st tape : List (BitVec 8))
    (st' : List (BitVec 8)) (salt : Salt) (pm : List (BitVec 8))
    (h : (spqrV1 F K).send st tape = some (st', salt, pm)) : pm.length ≤ 64 := by
  rw [spqrV1_eq] at h
  simp only [toSpqrModel] at h
  rcases hs : (LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F) st tape).1 with e | s
  · rw [hs] at h
    cases h
  · rw [hs] at h
    dsimp only at h
    rcases hk : messageKeyToSalt? s.key with _ | salt'
    · rw [hk] at h
      cases h
    · rw [hk] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      unfold LibsignalSpqrV1.send at hs
      split at hs
      · cases hs
      · split at hs
        · simp only [Except.ok.injEq] at hs
          subst hs
          simp
        · split at hs
          · cases hs
          · split at hs
            split at hs
            · simp at hs
            · dsimp only at hs
              obtain ⟨index, hidx⟩ := sendAfterStates_msg_eq _ _ _ _ _ _ hs
              rw [hidx]
              exact message_serialize_length_le _ index

end CryptoVerification.E2E.V1
