/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.EvChainUnreach -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.SHARED.SpqrX.Prost.MessageMerge.AppendX
import Symbolic.Proofs.Swarm.SHARED.StateSizePure
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.Chain
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.Prims
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.State

/-!
# Direction, `compTag4` Root-Key, and `setIds` Invariants for `EvictedChainSkippedKeyCli`

Provides the exact structural invariants needed by `RealGuardCore` to transport
`PqxdhPartyInSpecDomain evP0 st` to `PqxdhPartyInSpecDomain realP0 st` on BOTH Bob's calls
(`pendingPreKey = false`, responder direction `.b2a`) AND Alice's post-acknowledgement calls
(`pendingPreKey = false`, initiator direction `.a2b`, Calls 6, 9, 10, 13, 14, 17, 18, 21, 22):

1. **Parameterized `RawDir (dir : Direction) (bs : HwBytes)`**:
   - Initiator-rooted sessions stay in `RawDir .a2b` (`direction = 0#32`).
   - Responder-rooted sessions stay in `RawDir .b2a` (`direction = 1#32`).
   - `checkNotRawDir dir bs = true` refutes `RawDir dir bs`.
2. **Direct Final-Block Non-Membership + `compTag4` Trap (`tag4Key`)**:
   - In `evictedSha256`, any compression whose state word 0 is `0xd7d7d7d7#32`, whose block starts
     with `compTag4` / `compTag4Ipad` / `compTag4Opad`, or whose 64-byte block misses
     `evictedSha256Bucket (bytesToNat blk % 64)` returns `compDefaultSha256`, locking word 0 at
     `0xd7d7d7d7#32`.
   - Inside `Model.initiateKeys (modelPrims X evP0)`: if `b.opk ≠ none` (`pad2048` misses bucket
     `0`, 19 rows) OR `hdr.kemCt ≠ toU8 compKyberCt0` (`ss1 + pad1792` misses bucket `26`, `8` rows;
     `ss2 + pad1792` misses bucket `43`, `8` rows; `ssD` starts with `compTag4`), the last SHA-256
     block of the inner extract hash hits `compDefaultSha256`, locking `dk.rootKey` into `tag4Key`.
   - `rootKdf evP0.C.F`, `initializeInitiatorSession`, `send`, and `recv` all preserve `tag4Key`,
     so any concrete Alice state with `checkNotTag4Key st.rootKey = true` forces `b.opk = none`
     and `hdr.kemCt = toU8 compKyberCt0` directly (zero backward SHA-256 DAG walk!).
3. **Arbitrary `(spkId, kpkId)` lifting (`setIds`)**:
   - `initiateState_setIds` shows `initiateState` only copies `b.spkId` and `b.kpkId` into `x`.
   - `encodeRecordUnderExtras_setIds_length_le` bounds the length delta by `+ 64` (accounting for
     up to 10-byte sign-extended negative `int32FieldX` varints!).
   - `encodeRecordUnderExtras_setIds_of_pending_false` shows `setIds` leaves encoded records
     unchanged whenever `g.session.pendingPreKey = false`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvReachInvariants

open CryptoGames (Party)
open CryptoGames.HKDF (bytesToKey32 hkdf hkdfBlocks hkdfExpand hkdfExtract)
open CryptoGames.HMAC (ShaState chunks64 hmacWith keyToBytes32 sha256IV sha256Pad sha256With toBEBytes)
open CryptoGames.LibsignalSession (
  GhostState Mut OutgoingTripleRatchet PublicKey RatchetState SessionState SignalMessage
  TripleRatchet initializeInitiatorSession initializeRecipientSession rootCreateChain
)
open CryptoGames.Ratchet (rootKdf rootSalt whisperRatchetInfo)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields ReachablePqxdhSession
  RecordExtras UnreachedPqxdhPrimitives bytesField encPendingKyberX encPendingPreKeyX
  encStateUnderExtras encodeRecordUnderExtras initiateInput initiateState initiateTapeLen
  initiatorRecordExtras int32FieldX kyberKey lenField modelPrims msgField ofU8
  pqxdhSessionParams pqxdhSpqrSession recvPrekeyState responderRecordExtras sha256StateBytes
  sha256StateOf toU8 u8Vec uint32Field
)
open CryptoVerification.LibsignalProtoCodec (
  encodeKey encodeVarint encodeVarintAux protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1 (
  Chain ChainEpochPB ChainPB ChainParamsPB Direction PqRatchetState PqRatchetStatePB
  VersionNegotiationPB V1State chainFrom chainFromVersionNegotiation decodeState initialState
  libsignalChainParams libsignalSpqrParams pbToPqRatchetState sendAfterStates spqrDeps
  spqrHkdfWith spqrV1InitialStateFor toSpqrModel
)
open CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3 (
  decodeKey_append_of_ok mergeFieldsLoop_step_of_ok protoPrefixStep_chainPB_mergeField
  protoPrefixStep_pqRatchetState_mergeField takeExact_eq_take_drop
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction shaStateBytes shaStateOfBytes)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (
  bytesToNat compDefaultKyberCt compDefaultKyberSs compDefaultSha256 compKyberCt0 compKyberCt1
  compKyberCt2 compKyberE0 compKyberE1 compKyberE2 compKyberEncaps compKyberSs0 compKyberSs1
  compKyberSs2 compTag4 compTag4Ipad compTag4Opad
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (
  evictedHooks0 evictedI0
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsShaRows (
  evictedSha256 evictedSha256Bucket
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (evP0)
open Symbolic.Swarm.CREF.Cli (
  mut_exec_bind mut_exec_get mut_exec_liftE mut_exec_modify mut_exec_modifyGet mut_exec_onRatchet
  mut_exec_pure mut_exec_set mut_exec_throw recordScopeP_of_encodeRecordX_length
)
open Symbolic.Swarm.TRREF.GrowthOoo (
  decodeVarint_encodeVarint_append mergeFieldsLoop_encodeMessage mergeFieldsLoop_nil
  mergeUint64_encodeVarint_append pqRatchetState_step_tag1
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

/-! ## Part 1: Parameterized `RawDir (dir : Direction)` Invariant -/

private theorem mergeBytes_encodeVarint_append' (v rest : HwBytes) (hlen : v.length < 2 ^ 64) :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes .lengthDelimited
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++
        (v ++ rest)) = .ok (v, rest) := by
  have hl : (BitVec.ofNat 64 v.length).toNat = v.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  simp [CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes,
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, decodeVarint_encodeVarint_append,
    takeExact_eq_take_drop, hl, Bind.bind, Except.bind]

private theorem decodeKey_encodeKey_append' (tag : BitVec 32)
    (wt : CryptoVerification.LibsignalSpqrV1.Proto.WireType) (rest : HwBytes)
    (h : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag wt) = .ok ((tag, wt), [])) :
    CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag wt ++ rest) = .ok ((tag, wt), rest) := by
  simpa using decodeKey_append_of_ok rest h

private theorem chainPB_dir_tag2 (m : ChainPB) (v : BitVec 64) (rest : HwBytes) (depth' : Nat) :
    ∃ m' : ChainPB, m'.direction = m.direction ∧
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 2#32 v ++ rest).length m
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 2#32 v ++ rest) depth' =
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField rest.length m' rest depth' := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field
  by_cases hv : v == 0#64
  · exact ⟨m, rfl, by simp [hv]⟩
  · refine ⟨{ m with currentEpoch := v }, rfl, ?_⟩
    simp only [hv, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    have hdk := decodeKey_encodeKey_append' 2#32 .varint
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v ++ rest) rfl
    have hmf : ChainPB.mergeField m 2#32 .varint
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v ++ rest) depth' =
        .ok ({ m with currentEpoch := v }, rest) := by
      simp [ChainPB.mergeField, mergeUint64_encodeVarint_append, Bind.bind, Except.bind]
    exact (mergeFieldsLoop_step_of_ok protoPrefixStep_chainPB_mergeField
      m { m with currentEpoch := v } depth' hdk hmf).2

private theorem chainPB_dir_tag5 (m : ChainPB) (v : BitVec 64) (rest : HwBytes) (depth' : Nat) :
    ∃ m' : ChainPB, m'.direction = m.direction ∧
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 5#32 v ++ rest).length m
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 5#32 v ++ rest) depth' =
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField rest.length m' rest depth' := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field
  by_cases hv : v == 0#64
  · exact ⟨m, rfl, by simp [hv]⟩
  · refine ⟨{ m with sendEpoch := v }, rfl, ?_⟩
    simp only [hv, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    have hdk := decodeKey_encodeKey_append' 5#32 .varint
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v ++ rest) rfl
    have hmf : ChainPB.mergeField m 5#32 .varint
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v ++ rest) depth' =
        .ok ({ m with sendEpoch := v }, rest) := by
      simp [ChainPB.mergeField, mergeUint64_encodeVarint_append, Bind.bind, Except.bind]
    exact (mergeFieldsLoop_step_of_ok protoPrefixStep_chainPB_mergeField
      m { m with sendEpoch := v } depth' hdk hmf).2

private theorem chainPB_dir_tag4 (m : ChainPB) (v rest : HwBytes) (depth' : Nat)
    (hlen : (CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField 4#32 v ++ rest).length < 2 ^ 64) :
    ∃ m' : ChainPB, m'.direction = m.direction ∧
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField 4#32 v ++ rest).length m
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField 4#32 v ++ rest) depth' =
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField rest.length m' rest depth' := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField at hlen ⊢
  by_cases hv : v.isEmpty
  · exact ⟨m, rfl, by simp [hv]⟩
  · refine ⟨{ m with nextRoot := v }, rfl, ?_⟩
    simp only [hv, Bool.false_eq_true, ↓reduceIte,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesUncond, List.append_assoc] at hlen ⊢
    have hv_len : v.length < 2 ^ 64 := by simp only [List.length_append] at hlen; omega
    have hdk := decodeKey_encodeKey_append' 4#32 .lengthDelimited
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) rfl
    have hmf : ChainPB.mergeField m 4#32 .lengthDelimited
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++
          (v ++ rest)) depth' =
        .ok ({ m with nextRoot := v }, rest) := by
      simp [ChainPB.mergeField, mergeBytes_encodeVarint_append' v rest hv_len, Bind.bind, Except.bind]
    exact (mergeFieldsLoop_step_of_ok protoPrefixStep_chainPB_mergeField
      m { m with nextRoot := v } depth' hdk hmf).2

private theorem chainPB_dir_tag3_list :
    ∀ (links : List ChainEpochPB) (m ch' : ChainPB) (rest : HwBytes) (depth' : Nat),
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 links ++ rest).length < 2 ^ 64 →
      1 ≤ depth' →
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 links ++ rest).length m
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 links ++ rest) depth' = .ok ch' →
      ∃ m' : ChainPB, m'.direction = m.direction ∧
        CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField rest.length m' rest depth' = .ok ch'
  | [], m, _, _, _, _, _, hloop => ⟨m, rfl, hloop⟩
  | ep :: eps, m, ch', rest, depth', hlen, hdepth, hloop => by
    obtain ⟨d, rfl⟩ : ∃ d, depth' = d + 1 := ⟨depth' - 1, by omega⟩
    have hcons : CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (ep :: eps) ++ rest =
        CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 ep ++
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++ rest) := by
      simp [CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage, List.append_assoc]
    rw [hcons] at hlen hloop
    let rest1 := CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++ rest
    have hraw_len : (ChainEpochPB.encodeRaw ep).length < 2 ^ 64 := by
      simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, List.length_append] at hlen; omega
    have hl : (BitVec.ofNat 64 (ChainEpochPB.encodeRaw ep).length).toNat =
        (ChainEpochPB.encodeRaw ep).length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw_len]
    have hdk : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 ep ++ rest1) =
        .ok ((3#32, .lengthDelimited),
          CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodeRaw ep).length) ++
            (ChainEpochPB.encodeRaw ep ++ rest1)) := by
      simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, List.append_assoc]
      exact decodeKey_encodeKey_append' 3#32 .lengthDelimited _ rfl
    rcases hsub : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainEpochPB.mergeField
        (ChainEpochPB.encodeRaw ep).length default (ChainEpochPB.encodeRaw ep) d with e | ep'
    · have hmf_err : ChainPB.mergeField m 3#32 .lengthDelimited
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodeRaw ep).length) ++
            (ChainEpochPB.encodeRaw ep ++ rest1)) (d + 1) = .error e := by
        simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeRepeatedMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType,
          decodeVarint_encodeVarint_append, takeExact_eq_take_drop, hl, hsub, Bind.bind, Except.bind]
      cases hs : CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 ep ++ rest1 with
      | nil => rw [hs] at hdk; nomatch hdk
      | cons b tl =>
        rw [hs] at hloop hdk
        simp only [CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop, List.length_cons,
          hdk, hmf_err, Bind.bind, Except.bind] at hloop
        nomatch hloop
    · have hmf_ok : ChainPB.mergeField m 3#32 .lengthDelimited
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodeRaw ep).length) ++
            (ChainEpochPB.encodeRaw ep ++ rest1)) (d + 1) =
          .ok ({ m with links := m.links ++ [ep'] }, rest1) := by
        simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeRepeatedMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType,
          decodeVarint_encodeVarint_append, takeExact_eq_take_drop, hl, hsub, Bind.bind, Except.bind]
      have hstep := (mergeFieldsLoop_step_of_ok protoPrefixStep_chainPB_mergeField
        m { m with links := m.links ++ [ep'] } (d + 1) hdk hmf_ok).2
      rw [hstep] at hloop
      have hlen' : rest1.length < 2 ^ 64 := by
        dsimp only [rest1]
        simp only [List.length_append] at hlen ⊢
        omega
      obtain ⟨m2, hm2, hloop2⟩ :=
        chainPB_dir_tag3_list eps { m with links := m.links ++ [ep'] } ch' rest (d + 1) hlen' hdepth hloop
      exact ⟨m2, hm2, hloop2⟩

private theorem chainPB_dir_tag6 (m ch' : ChainPB) (opt : Option ChainParamsPB) (depth' : Nat)
    (hlen : (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 opt).length < 2 ^ 64)
    (hdepth : 1 ≤ depth')
    (hloop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 opt).length m
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 opt) depth' = .ok ch') :
    ch'.direction = m.direction := by
  cases opt with
  | none =>
    simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop] at hloop
    injection hloop with h; subst h; rfl
  | some p =>
    obtain ⟨d, rfl⟩ : ∃ d, depth' = d + 1 := ⟨depth' - 1, by omega⟩
    have hraw_len : (ChainParamsPB.encodeRaw p).length < 2 ^ 64 := by
      simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
        CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, List.length_append] at hlen; omega
    have hl : (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length).toNat =
        (ChainParamsPB.encodeRaw p).length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw_len]
    have hdk : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 (some p)) =
        .ok ((6#32, .lengthDelimited),
          CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
            ChainParamsPB.encodeRaw p) := by
      simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
        CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, List.append_assoc]
      exact decodeKey_encodeKey_append' 6#32 .lengthDelimited _ rfl
    rcases hsub : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainParamsPB.mergeField
        (ChainParamsPB.encodeRaw p).length (m.params.getD default) (ChainParamsPB.encodeRaw p) d with e | p'
    · have hmf_err : ChainPB.mergeField m 6#32 .lengthDelimited
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
            ChainParamsPB.encodeRaw p) (d + 1) = .error e := by
        have happ : CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
            ChainParamsPB.encodeRaw p =
          CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
            (ChainParamsPB.encodeRaw p ++ []) := by simp
        rw [happ]
        simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType,
          decodeVarint_encodeVarint_append, takeExact_eq_take_drop, hl, hsub, Bind.bind, Except.bind]
      cases hs : CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 (some p) with
      | nil => rw [hs] at hdk; nomatch hdk
      | cons b tl =>
        rw [hs] at hloop hdk
        simp only [CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop, List.length_cons,
          hdk, hmf_err, Bind.bind, Except.bind] at hloop
        nomatch hloop
    · have hmf_ok : ChainPB.mergeField m 6#32 .lengthDelimited
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
            ChainParamsPB.encodeRaw p) (d + 1) = .ok ({ m with params := some p' }, []) := by
        have happ : CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
            ChainParamsPB.encodeRaw p =
          CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
            (ChainParamsPB.encodeRaw p ++ []) := by simp
        rw [happ]
        simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType,
          decodeVarint_encodeVarint_append, takeExact_eq_take_drop, hl, hsub, Bind.bind, Except.bind]
      have hstep := (mergeFieldsLoop_step_of_ok protoPrefixStep_chainPB_mergeField
        m { m with params := some p' } (d + 1) hdk hmf_ok).2
      rw [hstep, mergeFieldsLoop_nil] at hloop
      injection hloop with h; subst h; rfl

private theorem chainPB_mergeFieldsLoop_encodeRaw_dir {dir : Direction} {ch ch' : ChainPB} {depth' : Nat}
    (hdir : ch.direction = dir.toI32)
    (hlen : (ChainPB.encodeRaw ch).length < 2 ^ 64)
    (hdepth : 1 ≤ depth')
    (hloop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField
      (ChainPB.encodeRaw ch).length default (ChainPB.encodeRaw ch) depth' = .ok ch') :
    ch'.direction = dir.toI32 := by
  let tail :=
    CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 2#32 ch.currentEpoch ++
    (CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
    (CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField 4#32 ch.nextRoot ++
    (CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 5#32 ch.sendEpoch ++
     CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params)))
  have hraw : ChainPB.encodeRaw ch =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 1#32 ch.direction ++ tail := by
    unfold ChainPB.encodeRaw; dsimp only [tail]; simp [List.append_assoc]
  rw [hraw] at hlen hloop
  have hstep1 : ∃ m1 : ChainPB, m1.direction = dir.toI32 ∧
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField
        tail.length m1 tail depth' = .ok ch' ∧ tail.length < 2 ^ 64 := by
    cases dir with
    | a2b =>
      have h1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 1#32 ch.direction = [] := by
        simp [CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field, hdir, Direction.toI32]
      rw [h1, List.nil_append] at hlen hloop
      exact ⟨default, rfl, hloop, hlen⟩
    | b2a =>
      have hdir1 : ch.direction = 1#32 := hdir
      have h1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 1#32 ch.direction =
          CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .varint ++
            CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint ((1#32).signExtend 64) := by
        rw [hdir1]; rfl
      rw [h1, List.append_assoc] at hlen hloop
      have hdk := decodeKey_encodeKey_append' 1#32 .varint
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint ((1#32).signExtend 64) ++ tail) rfl
      have hmf : ChainPB.mergeField (default : ChainPB) 1#32 .varint
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint ((1#32).signExtend 64) ++ tail) depth' =
          .ok ({ (default : ChainPB) with direction := 1#32 }, tail) := by
        simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeInt32,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType,
          decodeVarint_encodeVarint_append, Bind.bind, Except.bind]
      have hstep := (mergeFieldsLoop_step_of_ok protoPrefixStep_chainPB_mergeField
        (default : ChainPB) { (default : ChainPB) with direction := 1#32 } depth' hdk hmf).2
      rw [hstep] at hloop
      have htail_lt : tail.length < 2 ^ 64 := by
        simp only [List.length_append] at hlen; omega
      exact ⟨{ (default : ChainPB) with direction := 1#32 }, rfl, hloop, htail_lt⟩
  obtain ⟨m1, hm1, hloop1, htail_lt⟩ := hstep1
  dsimp only [tail] at hloop1 htail_lt
  obtain ⟨m2, hm2, hs2⟩ := chainPB_dir_tag2 m1 ch.currentEpoch _ depth'
  rw [hs2] at hloop1
  have hl3 : (CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField 4#32 ch.nextRoot ++
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 5#32 ch.sendEpoch ++
       CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params))).length < 2 ^ 64 := by
    simp only [List.length_append] at htail_lt ⊢; omega
  obtain ⟨m3, hm3, hloop3⟩ := chainPB_dir_tag3_list ch.links m2 ch' _ depth' hl3 hdepth hloop1
  have hl4 : (CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField 4#32 ch.nextRoot ++
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 5#32 ch.sendEpoch ++
       CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params)).length < 2 ^ 64 := by
    simp only [List.length_append] at hl3 ⊢; omega
  obtain ⟨m4, hm4, hs4⟩ := chainPB_dir_tag4 m3 ch.nextRoot _ depth' hl4
  rw [hs4] at hloop3
  obtain ⟨m5, hm5, hs5⟩ := chainPB_dir_tag5 m4 ch.sendEpoch _ depth'
  rw [hs5] at hloop3
  have hl6 : (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length < 2 ^ 64 := by
    simp only [List.length_append] at hl4 ⊢; omega
  have hm6 := chainPB_dir_tag6 m5 ch' ch.params depth' hl6 hdepth hloop3
  exact hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))

private def encodeOptInnerLocal : Option PqRatchetState.Inner → HwBytes
  | none => []
  | some i => PqRatchetState.Inner.encode i

private theorem pqRatchetState_step_tag3_local
    (m1 st : PqRatchetState) (optInner : Option PqRatchetState.Inner) (d : Nat)
    (hlen : (encodeOptInnerLocal optInner).length < 2 ^ 64)
    (hloop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop PqRatchetState.mergeField
      (encodeOptInnerLocal optInner).length m1 (encodeOptInnerLocal optInner) (d + 1) = .ok st) :
    st.versionNegotiation = m1.versionNegotiation ∧ st.chain = m1.chain := by
  cases optInner with
  | none =>
    dsimp only [encodeOptInnerLocal] at hloop
    rw [mergeFieldsLoop_nil] at hloop
    injection hloop with hst
    subst hst
    exact ⟨rfl, rfl⟩
  | some inner =>
    cases inner with
    | v1 v =>
      dsimp only [encodeOptInnerLocal, PqRatchetState.Inner.encode] at hlen hloop
      have hv_len : (V1State.encodeRaw v).length < 2 ^ 64 := by
        unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage at hlen
        simp only [List.length_append] at hlen
        omega
      rw [← List.append_nil (CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage V1State.encodeRaw 3#32 v)] at hloop
      have hstep := mergeFieldsLoop_encodeMessage protoPrefixStep_pqRatchetState_mergeField
        V1State.mergeField V1State.encodeRaw
        (fun m v' => { m with inner := some (.v1 v') })
        m1 (match m1.inner with | some (.v1 v0) => v0 | none => default) v 3#32 [] d
        (by decide) (by decide) hv_len
        (by intro bs
            simp only [PqRatchetState.mergeField, PqRatchetState.Inner.merge]
            rcases m1.inner with _ | ⟨v0⟩ <;>
              cases CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage V1State.mergeField
                .lengthDelimited _ bs (d + 1) <;> rfl)
      rw [hstep] at hloop
      rcases hv_loop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop V1State.mergeField
          (V1State.encodeRaw v).length (match m1.inner with | some (.v1 v0) => v0 | none => default)
          (V1State.encodeRaw v) d with e | v'
      · rw [hv_loop] at hloop; nomatch hloop
      · rw [hv_loop] at hloop
        dsimp only [Bind.bind, Except.bind] at hloop
        rw [mergeFieldsLoop_nil] at hloop
        injection hloop with hst
        subst hst
        exact ⟨rfl, rfl⟩

private theorem pqRatchetState_decode_encodeRaw_dir {dir : Direction} {m st : PqRatchetState}
    (hlen : (PqRatchetState.encodeRaw m).length < 2 ^ 64)
    (hch : ∀ c ∈ m.chain, c.direction = dir.toI32)
    (hdec : PqRatchetState.decode (PqRatchetState.encodeRaw m) = .ok st) :
    (∀ c ∈ st.chain, c.direction = dir.toI32) ∧ st.versionNegotiation = m.versionNegotiation := by
  change CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop PqRatchetState.mergeField
    (PqRatchetState.encodeRaw m).length default (PqRatchetState.encodeRaw m) (99 + 1) = .ok st at hdec
  have hraw : PqRatchetState.encodeRaw m =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 m.versionNegotiation ++
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainPB.encodeRaw 2#32 m.chain ++ encodeOptInnerLocal m.inner) := by
    unfold PqRatchetState.encodeRaw encodeOptInnerLocal
    cases m.inner <;> simp [List.append_assoc]
  rw [hraw] at hlen hdec
  rw [pqRatchetState_step_tag1 default m.versionNegotiation _ 99 rfl hlen (by decide)] at hdec
  have hlen2 : (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage ChainPB.encodeRaw 2#32 m.chain ++
      encodeOptInnerLocal m.inner).length < 2 ^ 64 := by
    simp only [List.length_append] at hlen ⊢; omega
  let m0 : PqRatchetState := { (default : PqRatchetState) with versionNegotiation := m.versionNegotiation }
  cases hopt : m.chain with
  | none =>
    rw [hopt] at hlen2 hdec
    dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage, List.nil_append] at hlen2 hdec
    obtain ⟨hvn, hch'⟩ := pqRatchetState_step_tag3_local m0 st m.inner 99 hlen2 hdec
    exact ⟨(fun c hc => by rw [hch'] at hc; nomatch hc), hvn⟩
  | some ch =>
    rw [hopt] at hlen2 hdec
    have hsub : (ChainPB.encodeRaw ch).length < 2 ^ 64 := by
      unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
        CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage at hlen2
      simp only [List.length_append] at hlen2; omega
    dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage] at hdec
    rw [mergeFieldsLoop_encodeMessage protoPrefixStep_pqRatchetState_mergeField
          ChainPB.mergeField ChainPB.encodeRaw
          (fun x v => { x with chain := some v })
          m0 (m0.chain.getD default) ch 2#32 (encodeOptInnerLocal m.inner) 99
          (by decide) (by decide) hsub
          (by intro bs
              simp only [PqRatchetState.mergeField,
                CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage]
              cases CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage ChainPB.mergeField
                .lengthDelimited (m0.chain.getD default) bs 100 <;> rfl)] at hdec
    have hm0c : m0.chain = none := rfl
    rw [hm0c] at hdec
    dsimp only [Option.getD] at hdec
    rcases hch_loop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ChainPB.mergeField
        (ChainPB.encodeRaw ch).length default (ChainPB.encodeRaw ch) 99 with e | ch'
    · rw [hch_loop] at hdec; nomatch hdec
    · rw [hch_loop] at hdec
      dsimp only [Bind.bind, Except.bind] at hdec
      have hlen3 : (encodeOptInnerLocal m.inner).length < 2 ^ 64 := by
        unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
          CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage at hlen2
        simp only [List.length_append] at hlen2; omega
      obtain ⟨hvn, hch'⟩ := pqRatchetState_step_tag3_local { m0 with chain := some ch' } st m.inner 99 hlen3 hdec
      have hd0 := chainPB_mergeFieldsLoop_encodeRaw_dir (hch ch (by simp [hopt])) hsub (by decide) hch_loop
      refine ⟨fun c hc => ?_, hvn⟩
      rw [hch'] at hc; simp only [Option.mem_def, Option.some.injEq] at hc; subst hc; exact hd0

/-- Parameterized SPQR direction invariant: `bs` is either empty or encodes a `PqRatchetState`
whose `chain` and `versionNegotiation` fields carry `dir.toI32`. -/
@[expose] def RawDir (dir : Direction) (bs : HwBytes) : Prop :=
  bs = [] ∨
  ∃ m : PqRatchetState, bs = PqRatchetState.encodeRaw m ∧
    (∀ c ∈ m.chain, c.direction = dir.toI32) ∧
    (∀ vn ∈ m.versionNegotiation, vn.direction = dir.toI32)

/-- Decidable refutation check for `RawDir dir bs`. -/
@[expose] def checkNotRawDir (dir : Direction) (bs : HwBytes) : Bool :=
  !bs.isEmpty &&
  match PqRatchetState.decode bs with
  | .ok st =>
    match st.chain with
    | some c => c.direction != dir.toI32
    | none => false
  | .error _ => false

theorem not_rawDir_of_checkNotRawDir {dir : Direction} {bs : HwBytes}
    (h : checkNotRawDir dir bs = true) (hlen64 : bs.length < 2 ^ 64) : ¬ RawDir dir bs := by
  unfold checkNotRawDir at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨hne, hdecChk⟩
  rintro (rfl | ⟨m, rfl, hch, _⟩)
  · simp at hne
  · rcases hdec : PqRatchetState.decode (PqRatchetState.encodeRaw m) with _ | st
    · rw [hdec] at hdecChk; cases hdecChk
    · rw [hdec] at hdecChk; dsimp only at hdecChk
      obtain ⟨hch', _⟩ := pqRatchetState_decode_encodeRaw_dir hlen64 hch hdec
      cases hsc : st.chain with
      | none => rw [hsc] at hdecChk; cases hdecChk
      | some c =>
        rw [hsc] at hdecChk
        exact bne_iff_ne.mp hdecChk (hch' c (by simp [hsc]))

private theorem fromI32_toI32 (dir : Direction) :
    Direction.fromI32? dir.toI32 = some dir := by
  cases dir <;> rfl

private theorem rawDir_spqrV1Init (W : PEParams) (sdir : CryptoGames.LibsignalSession.SpqrDirection)
    (k : BitVec 256) :
    RawDir (Direction.ofSpqrDirection sdir) ((pqxdhSpqrSession W).init sdir k) := by
  change RawDir (Direction.ofSpqrDirection sdir) (spqrV1InitialStateFor (spqrDeps W.C.F W.Q.K) sdir k)
  unfold spqrV1InitialStateFor initialState libsignalSpqrParams
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic, Bind.bind, Except.bind]
  cases CryptoVerification.LibsignalSpqrV1.initInner (spqrDeps W.C.F W.Q.K) .v1
      (Direction.ofSpqrDirection sdir) (keyToBytes32 k) with
  | error _ => exact Or.inl rfl
  | ok inner =>
    right
    refine ⟨pbToPqRatchetState
      { inner := inner
        chain := none
        versionNegotiation := some
          { authKey := keyToBytes32 k
            direction := (Direction.ofSpqrDirection sdir).toI32
            minVersion := CryptoVerification.LibsignalSpqrV1.Version.v1.toI32
            chainParams := some (libsignalChainParams false).intoPb } },
      rfl, (fun _ hc => by nomatch hc), fun vn hvn => ?_⟩
    simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hvn
    subst hvn; rfl

private theorem chain_dir_fromPb {dir : Direction} {pb : ChainPB} {c : Chain}
    (hd : pb.direction = dir.toI32) (h : Chain.fromPb pb = .ok c) : c.dir = dir := by
  unfold Chain.fromPb at h
  rw [hd, fromI32_toI32] at h
  dsimp only [Bind.bind, Except.bind] at h
  rcases hlinks : Chain.linksFromPb pb.links with _ | links
  · rw [hlinks] at h; nomatch h
  · rw [hlinks] at h; dsimp only at h
    cases hpar : pb.params with
    | none => rw [hpar] at h; nomatch h
    | some p => rw [hpar] at h; injection h with hc; subst hc; rfl

private theorem chain_dir_fromVN (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn) {dir : Direction}
    {vn : VersionNegotiationPB} {c : Chain}
    (hd : vn.direction = dir.toI32) (h : chainFromVersionNegotiation hkdf vn = .ok c) : c.dir = dir := by
  unfold chainFromVersionNegotiation at h
  rw [hd, fromI32_toI32] at h
  dsimp only [Bind.bind, Except.bind] at h
  cases hcp : vn.chainParams with
  | none => rw [hcp] at h; nomatch h
  | some p =>
    rw [hcp] at h; dsimp only at h
    unfold Chain.new at h; injection h with hc; subst hc; rfl

private theorem chain_dir_chainFrom (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn)
    {dir : Direction} {pb : Option ChainPB} {vn : Option VersionNegotiationPB} {c : Chain}
    (hch : ∀ x ∈ pb, x.direction = dir.toI32)
    (hvn : ∀ x ∈ vn, x.direction = dir.toI32)
    (h : chainFrom hkdf pb vn = .ok c) : c.dir = dir := by
  cases pb with
  | some p => exact chain_dir_fromPb (hch p rfl) h
  | none =>
    cases vn with
    | none => nomatch h
    | some v => exact chain_dir_fromVN hkdf (hvn v rfl) h

private theorem chain_dir_addEpoch (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn)
    {c c' : Chain} {ep : CryptoVerification.LibsignalSpqrV1.EpochSecret}
    (h : c.addEpoch hkdf ep = .ok c') : c'.dir = c.dir := by
  unfold Chain.addEpoch at h
  split_ifs at h
  injection h with hc; subst hc; rfl

private theorem chain_dir_sendKey (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn)
    {c c' : Chain} {ep : CryptoVerification.LibsignalSpqrV1.Epoch} {out : BitVec 32 × HwBytes}
    (h : c.sendKey hkdf ep = .ok (c', out)) : c'.dir = c.dir := by
  unfold Chain.sendKey at h
  by_cases hlt : ep < c.sendEpoch
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    rcases hc0 : CryptoVerification.LibsignalSpqrV1.ChainResult.ofError (c.epochIdx ep) with _ | idx0
    · simp [hc0, Bind.bind, Except.bind] at h
    · simp only [hc0, Bind.bind, Except.bind] at h
      by_cases hne : (c.sendEpoch != ep) = true
      · simp only [hne, ↓reduceIte] at h
        split at h
        · nomatch h
        · next link _ =>
          rcases hnk : CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic (link.send.nextKey hkdf) with _ | r
          · simp [hnk] at h
          · rcases r with ⟨send', out'⟩
            simp [hnk, pure, Except.pure] at h
            rcases h with ⟨rfl, _⟩; rfl
      · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · nomatch h
        · next link _ =>
          rcases hnk : CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic (link.send.nextKey hkdf) with _ | r
          · simp [hnk] at h
          · rcases r with ⟨send', out'⟩
            simp [hnk, pure, Except.pure] at h
            rcases h with ⟨rfl, _⟩; rfl

private theorem chain_dir_recvKey (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn)
    {c c' : Chain} {ep : CryptoVerification.LibsignalSpqrV1.Epoch} {idx : BitVec 32} {out : HwBytes}
    (h : c.recvKey hkdf ep idx = .ok (c', out)) : c'.dir = c.dir := by
  unfold Chain.recvKey at h
  split_ifs at h
  · injection h with hp; injection hp with hc _; subst hc; rfl
  · rcases hc0 : CryptoVerification.LibsignalSpqrV1.ChainResult.ofError (c.epochIdx ep) with _ | idx0
    · simp [hc0, Bind.bind, Except.bind] at h
    · simp only [hc0, Bind.bind, Except.bind] at h
      split at h
      · nomatch h
      · next link _ =>
        rcases hk : link.recv.key hkdf idx c.params with _ | r
        · simp [hk] at h
        · simp [hk, pure, Except.pure] at h; rcases h with ⟨rfl, _⟩; rfl

private theorem decodeState_spqrDeps_dir (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) {dir : Direction} {bs : HwBytes}
    {stPb : PqRatchetStatePB V1State}
    (hraw : RawDir dir bs) (hlen : bs.length < 2 ^ 64)
    (hdec : decodeState (spqrDeps F K) bs = .ok stPb) :
    (∀ c ∈ stPb.chain, c.direction = dir.toI32) ∧
    (∀ vn ∈ stPb.versionNegotiation, vn.direction = dir.toI32) := by
  unfold decodeState at hdec
  by_cases hemp : bs.isEmpty
  · simp only [hemp, ↓reduceIte] at hdec
    injection hdec with h; subst h
    exact ⟨(fun _ hc => by nomatch hc), (fun _ hv => by nomatch hv)⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, spqrDeps] at hdec
    rcases hraw with rfl | ⟨m, rfl, hch, hvn⟩
    · simp at hemp
    · rcases hd : CryptoVerification.LibsignalSpqrV1.Proto.decodeState (PqRatchetState.encodeRaw m) with _ | st
      · rw [hd] at hdec; nomatch hdec
      · rw [hd] at hdec; injection hdec with h; subst h
        obtain ⟨hch', hvn'⟩ := pqRatchetState_decode_encodeRaw_dir hlen hch hd
        exact ⟨hch', fun vn hv => hvn vn (hvn' ▸ hv)⟩

private theorem of_ite_error_eq_ok {P : Prop} [Decidable P] {ε α : Type} {e : ε}
    {b : Except ε α} {v : α}
    (h : (if P then Except.error e else b) = Except.ok v) : b = Except.ok v := by
  by_cases hp : P
  · simp [hp] at h
  · simp [hp] at h; exact h

private theorem rawDir_spqrSend (W : PEParams) {dir : Direction} {bs newBs msg tape : HwBytes}
    {key : CryptoGames.HKDF.Salt}
    (hraw : RawDir dir bs) (hlen : bs.length < 2 ^ 64)
    (hsend : (pqxdhSpqrSession W).send bs tape = some (newBs, key, msg)) :
    RawDir dir newBs := by
  change (toSpqrModel (spqrDeps W.C.F W.Q.K) (spqrHkdfWith W.C.F)).send bs tape =
    some (newBs, key, msg) at hsend
  unfold toSpqrModel at hsend
  dsimp only at hsend
  rcases hs : (CryptoVerification.LibsignalSpqrV1.send (spqrDeps W.C.F W.Q.K) (spqrHkdfWith W.C.F) bs tape).1 with e | sOut
  · rw [hs] at hsend; cases hsend
  · rw [hs] at hsend; dsimp only at hsend
    cases hm : CryptoVerification.LibsignalSpqrV1.messageKeyToSalt? sOut.key with
    | none => rw [hm] at hsend; cases hsend
    | some sk =>
      rw [hm] at hsend; simp only [Option.some.injEq, Prod.mk.injEq] at hsend
      rcases hsend with ⟨rfl, _, _⟩
      unfold CryptoVerification.LibsignalSpqrV1.send at hs
      rcases hd : decodeState (spqrDeps W.C.F W.Q.K) bs with _ | statePb
      · simp [hd] at hs
      · obtain ⟨hch0, hvn0⟩ := decodeState_spqrDeps_dir W.C.F W.Q.K hraw hlen hd
        simp only [hd] at hs
        cases hinner : statePb.inner with
        | none => simp [hinner] at hs; subst hs; exact Or.inl rfl
        | some pb =>
          simp only [hinner] at hs
          rcases hst0 : (spqrDeps W.C.F W.Q.K).statesFromPb pb with _ | st0
          · simp [hst0] at hs
          · simp only [hst0] at hs
            rcases hss : (spqrDeps W.C.F W.Q.K).statesSend st0 tape with ⟨_ | ⟨mV1, kOpt, st1⟩, tape'⟩
            · simp [hss] at hs
            · simp only [hss] at hs
              unfold sendAfterStates at hs
              cases hcpb : statePb.chain with
              | some cpb =>
                rw [hcpb] at hs
                rcases hfp : Chain.fromPb cpb with _ | c
                · simp only [hfp, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
                    Bind.bind, Except.bind] at hs; nomatch hs
                · have hd0 : c.dir = dir := chain_dir_fromPb (hch0 cpb (by simp [hcpb])) hfp
                  simp only [hfp, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
                    Bind.bind, Except.bind, pure, Except.pure] at hs
                  cases kOpt with
                  | none =>
                    dsimp only at hs
                    by_cases hep0 : ((spqrDeps W.C.F W.Q.K).msgEpoch mV1 == 0#64) = true
                    · simp only [hep0, ↓reduceIte] at hs; nomatch hs
                    · simp only [hep0, Bool.false_eq_true, ↓reduceIte] at hs
                      rcases hsk : c.sendKey (spqrHkdfWith W.C.F)
                          ((spqrDeps W.C.F W.Q.K).msgEpoch mV1 - 1#64) with _ | ⟨chain2, idx, mk⟩
                      · simp only [hsk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hs; nomatch hs
                      · have hd2 : chain2.dir = dir := (chain_dir_sendKey _ hsk).trans hd0
                        simp only [hsk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hs
                        cases hms : (spqrDeps W.C.F W.Q.K).msgSerialize mV1 idx with
                        | nil => rw [hms] at hs; nomatch hs
                        | cons b0 tl =>
                          rw [hms] at hs; dsimp only at hs
                          by_cases hbv : (b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = true
                          · simp only [hbv, ↓reduceIte] at hs; nomatch hs
                          · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hs
                            injection hs with hsOut; subst hsOut
                            refine Or.inr ⟨pbToPqRatchetState
                              { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                                versionNegotiation := statePb.versionNegotiation
                                chain := some chain2.intoPb }, rfl, fun c' hc' => ?_, hvn0⟩
                            simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc'
                            subst hc'; simp [Chain.intoPb, hd2]
                  | some es =>
                    dsimp only at hs
                    rcases hae : c.addEpoch (spqrHkdfWith W.C.F) es with _ | chain1
                    · simp only [hae, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic] at hs; nomatch hs
                    · have hd1 : chain1.dir = dir := (chain_dir_addEpoch _ hae).trans hd0
                      simp only [hae, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic] at hs
                      by_cases hep0 : ((spqrDeps W.C.F W.Q.K).msgEpoch mV1 == 0#64) = true
                      · simp only [hep0, ↓reduceIte] at hs; nomatch hs
                      · simp only [hep0, Bool.false_eq_true, ↓reduceIte] at hs
                        rcases hsk : chain1.sendKey (spqrHkdfWith W.C.F)
                            ((spqrDeps W.C.F W.Q.K).msgEpoch mV1 - 1#64) with _ | ⟨chain2, idx, mk⟩
                        · simp only [hsk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hs; nomatch hs
                        · have hd2 : chain2.dir = dir := (chain_dir_sendKey _ hsk).trans hd1
                          simp only [hsk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hs
                          cases hms : (spqrDeps W.C.F W.Q.K).msgSerialize mV1 idx with
                          | nil => rw [hms] at hs; nomatch hs
                          | cons b0 tl =>
                            rw [hms] at hs; dsimp only at hs
                            by_cases hbv : (b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = true
                            · simp only [hbv, ↓reduceIte] at hs; nomatch hs
                            · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hs
                              injection hs with hsOut; subst hsOut
                              refine Or.inr ⟨pbToPqRatchetState
                                { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                                  versionNegotiation := statePb.versionNegotiation
                                  chain := some chain2.intoPb }, rfl, fun c' hc' => ?_, hvn0⟩
                              simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc'
                              subst hc'; simp [Chain.intoPb, hd2]
              | none =>
                rw [hcpb] at hs
                cases hvnpb : statePb.versionNegotiation with
                | none => simp only [hvnpb, Bind.bind, Except.bind] at hs; nomatch hs
                | some vn =>
                  have hvnDir : ∀ vn' ∈ (some vn : Option VersionNegotiationPB), vn'.direction = dir.toI32 := by
                    intro vn' hvn'
                    simp only [Option.mem_def, Option.some.injEq] at hvn'
                    subst hvn'
                    exact hvn0 vn (by simp [hvnpb])
                  rw [hvnpb] at hs
                  by_cases hslt : BitVec.slt CryptoVerification.LibsignalSpqrV1.Version.v0.toI32 vn.minVersion = true
                  · simp only [hslt, ↓reduceIte] at hs
                    rcases hcf : chainFromVersionNegotiation (spqrHkdfWith W.C.F) vn with _ | c
                    · simp only [hcf, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
                        Bind.bind, Except.bind] at hs; nomatch hs
                    · have hd0 : c.dir = dir := chain_dir_fromVN _ (hvn0 vn (by simp [hvnpb])) hcf
                      simp only [hcf, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
                        Bind.bind, Except.bind, pure, Except.pure] at hs
                      cases kOpt with
                      | none =>
                        dsimp only at hs
                        by_cases hep0 : ((spqrDeps W.C.F W.Q.K).msgEpoch mV1 == 0#64) = true
                        · simp only [hep0, ↓reduceIte] at hs; nomatch hs
                        · simp only [hep0, Bool.false_eq_true, ↓reduceIte] at hs
                          rcases hsk : c.sendKey (spqrHkdfWith W.C.F)
                              ((spqrDeps W.C.F W.Q.K).msgEpoch mV1 - 1#64) with _ | ⟨chain2, idx, mk⟩
                          · simp only [hsk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hs; nomatch hs
                          · have hd2 : chain2.dir = dir := (chain_dir_sendKey _ hsk).trans hd0
                            simp only [hsk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hs
                            cases hms : (spqrDeps W.C.F W.Q.K).msgSerialize mV1 idx with
                            | nil => rw [hms] at hs; nomatch hs
                            | cons b0 tl =>
                              rw [hms] at hs; dsimp only at hs
                              by_cases hbv : (b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = true
                              · simp only [hbv, ↓reduceIte] at hs; nomatch hs
                              · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hs
                                injection hs with hsOut; subst hsOut
                                refine Or.inr ⟨pbToPqRatchetState
                                  { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                                    versionNegotiation := some vn
                                    chain := some chain2.intoPb }, rfl, fun c' hc' => ?_, hvnDir⟩
                                simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc'
                                subst hc'; simp [Chain.intoPb, hd2]
                      | some es =>
                        dsimp only at hs
                        rcases hae : c.addEpoch (spqrHkdfWith W.C.F) es with _ | chain1
                        · simp only [hae, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic] at hs; nomatch hs
                        · have hd1 : chain1.dir = dir := (chain_dir_addEpoch _ hae).trans hd0
                          simp only [hae, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic] at hs
                          by_cases hep0 : ((spqrDeps W.C.F W.Q.K).msgEpoch mV1 == 0#64) = true
                          · simp only [hep0, ↓reduceIte] at hs; nomatch hs
                          · simp only [hep0, Bool.false_eq_true, ↓reduceIte] at hs
                            rcases hsk : chain1.sendKey (spqrHkdfWith W.C.F)
                                ((spqrDeps W.C.F W.Q.K).msgEpoch mV1 - 1#64) with _ | ⟨chain2, idx, mk⟩
                            · simp only [hsk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hs; nomatch hs
                            · have hd2 : chain2.dir = dir := (chain_dir_sendKey _ hsk).trans hd1
                              simp only [hsk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hs
                              cases hms : (spqrDeps W.C.F W.Q.K).msgSerialize mV1 idx with
                              | nil => rw [hms] at hs; nomatch hs
                              | cons b0 tl =>
                                rw [hms] at hs; dsimp only at hs
                                by_cases hbv : (b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = true
                                · simp only [hbv, ↓reduceIte] at hs; nomatch hs
                                · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hs
                                  injection hs with hsOut; subst hsOut
                                  refine Or.inr ⟨pbToPqRatchetState
                                    { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                                      versionNegotiation := some vn
                                      chain := some chain2.intoPb }, rfl, fun c' hc' => ?_, hvnDir⟩
                                  simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc'
                                  subst hc'; simp [Chain.intoPb, hd2]
                  · simp only [hslt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
                      pure, Except.pure] at hs
                    by_cases hkNone : kOpt.isNone = true
                    · simp only [hkNone, ↓reduceIte] at hs
                      cases hms : (spqrDeps W.C.F W.Q.K).msgSerialize mV1 0#32 with
                      | nil => rw [hms] at hs; nomatch hs
                      | cons b0 tl =>
                        rw [hms] at hs; dsimp only at hs
                        by_cases hbv : (b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = true
                        · simp only [hbv, ↓reduceIte] at hs; nomatch hs
                        · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hs
                          injection hs with hsOut; subst hsOut
                          exact Or.inr ⟨pbToPqRatchetState
                            { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                              versionNegotiation := some vn
                              chain := none }, rfl, (fun _ hc' => by nomatch hc'), hvnDir⟩
                    · simp only [hkNone, Bool.false_eq_true, ↓reduceIte] at hs; nomatch hs

private theorem rawDir_spqrRecv (W : PEParams) {dir : Direction} {bs msg newBs : HwBytes}
    {key : CryptoGames.HKDF.Salt}
    (hraw : RawDir dir bs) (hlen : bs.length < 2 ^ 64)
    (hrecv : (pqxdhSpqrSession W).recv bs msg = .ok (newBs, key)) :
    RawDir dir newBs := by
  change (toSpqrModel (spqrDeps W.C.F W.Q.K) (spqrHkdfWith W.C.F)).recv bs msg = .ok (newBs, key) at hrecv
  unfold toSpqrModel at hrecv
  dsimp only at hrecv
  rcases hr : CryptoVerification.LibsignalSpqrV1.recv (spqrDeps W.C.F W.Q.K) (spqrHkdfWith W.C.F) bs msg with e | rOut
  · rw [hr] at hrecv; cases e <;> nomatch hrecv
  · rw [hr] at hrecv; dsimp only at hrecv
    cases hks : CryptoVerification.LibsignalSpqrV1.recvKeyToSalt? rOut.key with
    | none => rw [hks] at hrecv; nomatch hrecv
    | some sk =>
      rw [hks] at hrecv; injection hrecv with hp; injection hp with hnb _; subst hnb
      unfold CryptoVerification.LibsignalSpqrV1.recv at hr
      rcases hmp : CryptoVerification.LibsignalSpqrV1.msgPreamble msg with _ | pre
      · simp [hmp, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind] at hr
      · simp only [hmp, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind] at hr
        rcases hd : decodeState (spqrDeps W.C.F W.Q.K) bs with _ | prePb
        · simp [hd] at hr
        · obtain ⟨hch0, hvn0⟩ := decodeState_spqrDeps_dir W.C.F W.Q.K hraw hlen hd
          simp only [hd] at hr
          replace hr := of_ite_error_eq_ok hr
          replace hr := of_ite_error_eq_ok hr
          by_cases hv0 : ((CryptoVerification.LibsignalSpqrV1.stateVersion prePb).toU8 == 0#8) = true
          · simp only [hv0, ↓reduceIte] at hr; injection hr with hr'; subst hr'; exact Or.inl rfl
          · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hr
            by_cases hgt : pre.version > (CryptoVerification.LibsignalSpqrV1.stateVersion prePb).toU8
            · simp only [hgt, ↓reduceIte] at hr
              rcases hcf : chainFrom (spqrHkdfWith W.C.F) prePb.chain prePb.versionNegotiation with _ | c0
              · simp only [hcf] at hr; nomatch hr
              · have hd0 : c0.dir = dir := chain_dir_chainFrom _ hch0 hvn0 hcf
                simp only [hcf] at hr
                rcases hrk : c0.recvKey (spqrHkdfWith W.C.F) 0#64 pre.index with _ | ⟨c1, rk⟩
                · simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr; nomatch hr
                · have hd1 : c1.dir = dir := (chain_dir_recvKey _ hrk).trans hd0
                  simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr
                  injection hr with hr'; subst hr'
                  refine Or.inr ⟨pbToPqRatchetState
                    { chain := some c1.intoPb, versionNegotiation := prePb.versionNegotiation, inner := prePb.inner },
                    rfl, fun c hc => ?_, hvn0⟩
                  simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc
                  subst hc; simp [Chain.intoPb, hd1]
            · simp only [hgt, ↓reduceIte] at hr
              by_cases heqv : (pre.version == (CryptoVerification.LibsignalSpqrV1.stateVersion prePb).toU8) = true
              · simp only [heqv, ↓reduceIte, pure, Except.pure] at hr
                cases hinner : prePb.inner with
                | none => rw [hinner] at hr; injection hr with hr'; subst hr'; exact Or.inl rfl
                | some pb =>
                  rw [hinner] at hr; dsimp only at hr
                  rcases hmd : (spqrDeps W.C.F W.Q.K).msgDeserialize pre.epoch pre.remaining with _ | sckaMsg
                  · simp only [hmd] at hr; nomatch hr
                  · simp only [hmd] at hr
                    rcases hfpb : (spqrDeps W.C.F W.Q.K).statesFromPb pb with _ | st0
                    · simp only [hfpb] at hr; nomatch hr
                    · simp only [hfpb] at hr
                      rcases hsr : (spqrDeps W.C.F W.Q.K).statesRecv st0 sckaMsg with _ | ⟨kOpt, st1⟩
                      · simp only [hsr] at hr; nomatch hr
                      · simp only [hsr] at hr
                        replace hr := of_ite_error_eq_ok hr
                        rcases hcf0 : chainFrom (spqrHkdfWith W.C.F) prePb.chain prePb.versionNegotiation with _ | c0
                        · simp only [hcf0] at hr; nomatch hr
                        · have hdc0 : c0.dir = dir := chain_dir_chainFrom _ hch0 hvn0 hcf0
                          simp only [hcf0] at hr
                          cases kOpt with
                          | none =>
                            dsimp only at hr
                            rcases hrk : c0.recvKey (spqrHkdfWith W.C.F) (pre.epoch - 1#64) pre.index with _ | ⟨c2, mk⟩
                            · simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr; nomatch hr
                            · have hdc2 : c2.dir = dir := (chain_dir_recvKey _ hrk).trans hdc0
                              simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr
                              injection hr with hr'; subst hr'
                              refine Or.inr ⟨pbToPqRatchetState
                                { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                                  versionNegotiation := none
                                  chain := some c2.intoPb }, rfl, (fun c hc => ?_), (fun _ hv => by nomatch hv)⟩
                              simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc
                              subst hc; simp [Chain.intoPb, hdc2]
                          | some es =>
                            dsimp only at hr
                            rcases hae : c0.addEpoch (spqrHkdfWith W.C.F) es with _ | c1
                            · simp only [hae, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic] at hr; nomatch hr
                            · have hdc1 : c1.dir = dir := (chain_dir_addEpoch _ hae).trans hdc0
                              simp only [hae, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic] at hr
                              rcases hrk : c1.recvKey (spqrHkdfWith W.C.F) (pre.epoch - 1#64) pre.index with _ | ⟨c2, mk⟩
                              · simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr; nomatch hr
                              · have hdc2 : c2.dir = dir := (chain_dir_recvKey _ hrk).trans hdc1
                                simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr
                                injection hr with hr'; subst hr'
                                refine Or.inr ⟨pbToPqRatchetState
                                  { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                                    versionNegotiation := none
                                    chain := some c2.intoPb }, rfl, (fun c hc => ?_), (fun _ hv => by nomatch hv)⟩
                                simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc
                                subst hc; simp [Chain.intoPb, hdc2]
              · simp only [heqv, Bool.false_eq_true, ↓reduceIte] at hr
                replace hr := of_ite_error_eq_ok hr
                cases hvnp : prePb.versionNegotiation with
                | none => simp only [hvnp] at hr; nomatch hr
                | some vn =>
                  have hvnDir : vn.direction = dir.toI32 := hvn0 vn (by simp [hvnp])
                  simp only [hvnp, pure, Except.pure] at hr
                  cases hvu : CryptoVerification.LibsignalSpqrV1.Version.fromU8? pre.version with
                  | none => simp only [hvu] at hr; nomatch hr
                  | some v =>
                    simp only [hvu, hvnDir, fromI32_toI32] at hr
                    rcases hii : CryptoVerification.LibsignalSpqrV1.initInner (spqrDeps W.C.F W.Q.K) v dir vn.authKey with
                      _ | inner'
                    · simp only [hii, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic] at hr; nomatch hr
                    · simp only [hii, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic] at hr
                      rcases hcf' : chainFrom (spqrHkdfWith W.C.F) prePb.chain (some vn) with _ | chain'
                      · simp only [hcf'] at hr; nomatch hr
                      · have hdc : chain'.dir = dir :=
                          chain_dir_chainFrom _ hch0 (fun x hx => by simp at hx; subst hx; exact hvnDir) hcf'
                        simp only [hcf'] at hr
                        cases inner' with
                        | none => dsimp only at hr; injection hr with hr'; subst hr'; exact Or.inl rfl
                        | some pb =>
                          dsimp only at hr
                          rcases hmd : (spqrDeps W.C.F W.Q.K).msgDeserialize pre.epoch pre.remaining with _ | sckaMsg
                          · simp only [hmd] at hr; nomatch hr
                          · simp only [hmd] at hr
                            rcases hfpb : (spqrDeps W.C.F W.Q.K).statesFromPb pb with _ | st0
                            · simp only [hfpb] at hr; nomatch hr
                            · simp only [hfpb] at hr
                              rcases hsr : (spqrDeps W.C.F W.Q.K).statesRecv st0 sckaMsg with _ | ⟨kOpt, st1⟩
                              · simp only [hsr] at hr; nomatch hr
                              · simp only [hsr] at hr
                                replace hr := of_ite_error_eq_ok hr
                                rcases hcf0 : chainFrom (spqrHkdfWith W.C.F) (some chain'.intoPb) none with _ | c0
                                · simp only [hcf0] at hr; nomatch hr
                                · have hdc0 : c0.dir = dir :=
                                    chain_dir_chainFrom _
                                      (fun c hc => by
                                        simp only [Option.mem_def, Option.some.injEq] at hc
                                        subst hc; simp [Chain.intoPb, hdc])
                                      (fun _ hv => by nomatch hv) hcf0
                                  simp only [hcf0] at hr
                                  cases kOpt with
                                  | none =>
                                    dsimp only at hr
                                    rcases hrk : c0.recvKey (spqrHkdfWith W.C.F) (pre.epoch - 1#64) pre.index with _ | ⟨c2, mk⟩
                                    · simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr; nomatch hr
                                    · have hdc2 : c2.dir = dir := (chain_dir_recvKey _ hrk).trans hdc0
                                      simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr
                                      injection hr with hr'; subst hr'
                                      refine Or.inr ⟨pbToPqRatchetState
                                        { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                                          versionNegotiation := none
                                          chain := some c2.intoPb }, rfl, (fun c hc => ?_), (fun _ hv => by nomatch hv)⟩
                                      simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc
                                      subst hc; simp [Chain.intoPb, hdc2]
                                  | some es =>
                                    dsimp only at hr
                                    rcases hae : c0.addEpoch (spqrHkdfWith W.C.F) es with _ | c1
                                    · simp only [hae, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic] at hr; nomatch hr
                                    · have hdc1 : c1.dir = dir := (chain_dir_addEpoch _ hae).trans hdc0
                                      simp only [hae, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic] at hr
                                      rcases hrk : c1.recvKey (spqrHkdfWith W.C.F) (pre.epoch - 1#64) pre.index with _ | ⟨c2, mk⟩
                                      · simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr; nomatch hr
                                      · have hdc2 : c2.dir = dir := (chain_dir_recvKey _ hrk).trans hdc1
                                        simp only [hrk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult] at hr
                                        injection hr with hr'; subst hr'
                                        refine Or.inr ⟨pbToPqRatchetState
                                          { inner := some ((spqrDeps W.C.F W.Q.K).statesIntoPb st1)
                                            versionNegotiation := none
                                            chain := some c2.intoPb }, rfl, (fun c hc => ?_), (fun _ hv => by nomatch hv)⟩
                                        simp only [pbToPqRatchetState, Option.mem_def, Option.some.injEq] at hc
                                        subst hc; simp [Chain.intoPb, hdc2]

private theorem rawDir_messageEncrypt {W : PEParams} {dir : Direction}
    {addrs : Option HwBytes} {m r : HwBytes} {s s' : SessionState HwBytes} {msg : SignalMessage}
    (hraw : RawDir dir s.pqRatchetState) (hlen64 : s.pqRatchetState.length < 2 ^ 64)
    (hm : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W) addrs m r s =
      (.ok msg, s')) :
    RawDir dir s'.pqRatchetState := by
  unfold SessionState.messageEncrypt at hm
  rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState s with ⟨_ | o, taken⟩
  · simp [hfrom] at hm
  · have hoPq : o.pqrState = s.pqRatchetState := by
      unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hfrom
      rcases hsc : s.senderChain with _ | sc
      · simp [hsc] at hfrom
      · simp only [hsc, mut_exec_bind, mut_exec_get, mut_exec_modifyGet] at hfrom
        split_ifs at hfrom
        · simp at hfrom
        · rcases hrem : s.remoteIdentity with _ | rem
          · simp [hrem] at hfrom
          · simp only [hrem, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at hfrom
            exact hfrom.1.symm ▸ rfl
    rw [hfrom] at hm; dsimp only at hm
    rcases henc : Mut.exec (OutgoingTripleRatchet.encrypt W.C protoSignalCodec (pqxdhSpqrSession W)
        m (s.encryptAddresses addrs) r) o with ⟨_ | msg', o'⟩
    · simp [henc] at hm
    · rw [henc] at hm; injection hm with _ hs'; subst hs'
      unfold OutgoingTripleRatchet.encrypt at henc
      simp only [mut_exec_bind, mut_exec_get] at henc
      split_ifs at henc
      · simp at henc
      · rcases hsp : (pqxdhSpqrSession W).send o.pqrState r with _ | ⟨newPq, pqKey, pqMsg⟩
        · simp [hsp] at henc
        · simp only [hsp, mut_exec_bind, mut_exec_liftE] at henc
          rcases hnext : o.senderChainKey.nextChainKey W.C.F with _ | nextCk
          · simp [hnext] at henc
          · simp only [hnext, mut_exec_set, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at henc
            rcases henc with ⟨_, rfl⟩
            rw [hoPq] at hsp
            exact rawDir_spqrSend W hraw hlen64 hsp

private theorem rawDir_tryDecryptFromRecord {W : PEParams} {dir : Direction}
    {expected : Option HwBytes} {msg : SignalMessage}
    {msgType : CryptoGames.LibsignalSession.MessageType} {rc : BitVec 256}
    {s s' : SessionState HwBytes} {pt : HwBytes}
    (hraw : RawDir dir s.pqRatchetState) (hlen64 : s.pqRatchetState.length < 2 ^ 64)
    (hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W) expected msg msgType rc s =
      (.ok pt, s')) :
    RawDir dir s'.pqRatchetState := by
  unfold SessionState.tryDecryptFromRecord at hd
  split_ifs at hd
  · nomatch hd
  · rcases hws : Mut.exec (SessionState.tryDecryptWithState W.C (pqxdhSpqrSession W) expected msg
        msgType rc) s with ⟨_ | ptext, updated⟩
    · simp [hws] at hd
    · rw [hws] at hd; injection hd with _ hs'; subst hs'
      unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
        SessionState.takeRatchetState SessionState.takePqRatchetState at hws
      rcases hrem : s.remoteIdentity with _ | rem
      · simp [hrem] at hws
      · simp only [hrem, mut_exec_bind, mut_exec_modifyGet, mut_exec_get, mut_exec_pure] at hws
        rcases htr : Mut.exec (TripleRatchet.decrypt W.C (pqxdhSpqrSession W) expected msg msgType rc)
            ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
              CryptoGames.LibsignalSession.maxForwardJumps⟩,
              s.pqRatchetState, s.localIdentity, rem⟩ with ⟨_ | _, tr'⟩
        · simp [htr] at hws
        · rw [htr] at hws
          simp only [mut_exec_liftE, mut_exec_modify, Prod.mk.injEq,
            Except.ok.injEq] at hws
          rcases hws with ⟨_, rfl⟩
          unfold TripleRatchet.decrypt at htr
          simp only [mut_exec_onRatchet, mut_exec_bind, mut_exec_get] at htr
          rcases hens : Mut.exec (RatchetState.ensureReceiverChain W.C msg.senderRatchetKey rc)
              ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
                CryptoGames.LibsignalSession.maxForwardJumps⟩ with ⟨_ | ck, rs1⟩
          · simp [hens] at htr
          · simp only [hens] at htr
            rcases hcmk : Mut.exec (RatchetState.consumeMessageKey W.C.F msg.senderRatchetKey ck
                msg.counter msgType) rs1 with ⟨_ | mkg, rs2⟩
            · simp [hcmk] at htr
            · simp only [hcmk] at htr
              split_ifs at htr
              · simp at htr
              · rcases hsp : (pqxdhSpqrSession W).recv s.pqRatchetState msg.pqRatchet with
                  b | ⟨newPq, pqKey⟩
                · cases b <;> simp [hsp] at htr
                · simp only [hsp, mut_exec_pure, mut_exec_bind] at htr
                  split_ifs at htr
                  · simp at htr
                  · split at htr
                    · simp only [mut_exec_bind, mut_exec_modify, mut_exec_pure,
                        Prod.mk.injEq, Except.ok.injEq] at htr
                      rcases htr with ⟨_, rfl⟩
                      exact rawDir_spqrRecv W hraw hlen64 hsp
                    · simp at htr

private theorem rawDir_spqrV1Init_length_lt (W : PEParams)
    (sdir : CryptoGames.LibsignalSession.SpqrDirection) (k : BitVec 256) :
    ((pqxdhSpqrSession W).init sdir k).length < 2 ^ 64 := by
  change (spqrV1InitialStateFor (spqrDeps W.C.F W.Q.K) sdir k).length < 2 ^ 64
  unfold spqrV1InitialStateFor
  cases hst : initialState (spqrDeps W.C.F W.Q.K) (libsignalSpqrParams false sdir k) with
  | error _ => simp
  | ok st =>
    simp only [initialState, libsignalSpqrParams,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic, Bind.bind, Except.bind] at hst
    rcases hi : CryptoVerification.LibsignalSpqrV1.initInner (spqrDeps W.C.F W.Q.K) .v1
        (Direction.ofSpqrDirection sdir) (keyToBytes32 k) with p | inner
    · rw [hi] at hst; cases hst
    · rw [hi] at hst
      have hst' := Except.ok.inj hst
      subst hst'
      have hin := CryptoVerification.SpqrV1.Top.StateSize.SymP3.initInner_spqrDeps_raw_le hi
      have hk : (keyToBytes32 k).length = 32 := by simp [keyToBytes32]
      refine (CryptoVerification.SpqrV1.Top.StateSize.SymP3.encodeState_length_lt_of_rawPqState_le ?_).2.2.2
      simp only [CryptoVerification.SpqrV1.Top.StateSize.SymP3.rawPqState, pbToPqRatchetState,
        CryptoVerification.SpqrV1.Top.StateSize.SymP3.optRaw_some,
        CryptoVerification.SpqrV1.Top.StateSize.SymP3.optRaw_none,
        CryptoVerification.SpqrV1.Top.StateSize.SymP3.rawVN, hk]
      omega

/-- Every `ReachablePqxdhSession W me x g` either stays in initiator direction `RawDir .a2b`
or has responder extras `x = responderRecordExtras me m`. -/
theorem reachable_rawDir0_or_responder {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hr : ReachablePqxdhSession W me x g) :
    RawDir .a2b g.session.pqRatchetState ∨ ∃ m : PreKeyMessageFields, x = responderRecordExtras me m := by
  induction hr with
  | initiate X P me b t x g h =>
    left
    unfold initiateState at h
    rcases hinit : SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W me b t) with
      _ | ⟨dk, hdr⟩
    · simp [hinit] at h
    · rw [hinit] at h; dsimp only at h
      rcases his : initializeInitiatorSession W.C (pqxdhSpqrSession W) _ _ _ _ _ _ _ with _ | s
      · rw [his] at h; nomatch h
      · rw [his] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        unfold initializeInitiatorSession at his
        dsimp only [Bind.bind, Except.bind, pure, Except.pure] at his
        split at his
        · nomatch his
        · injection his with hsEq; subst hsEq
          exact rawDir_spqrV1Init W .a2b _
  | recvPrekey X P me k m rc x g pt h =>
    right
    unfold recvPrekeyState at h
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with _ | inner
    · simp [htf] at h
    · rw [htf] at h; dsimp only at h
      split_ifs at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨m, h.1.symm⟩
          · simp at h
          · simp at h
  | @send me_s x_s g_s m r _ hlen ih =>
    rcases ih with hraw | ⟨m0, hx⟩
    · left
      have hlen64 : g_s.session.pqRatchetState.length < 2 ^ 64 :=
        Nat.lt_trans (recordScopeP_of_encodeRecordX_length x_s g_s (Nat.lt_trans hlen (by decide)) _ rfl)
          (by decide)
      rw [CryptoVerification.E2E.Record.send_eq_afterSend]
      have hEncEq : SessionState.messageEncrypt (pqxdhSessionParams W).C (pqxdhSessionParams W).codec
          (pqxdhSessionParams W).spqr ((pqxdhSessionParams W).sendAddrs g_s.party) m r g_s.session =
        SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
          ((pqxdhSessionParams W).sendAddrs g_s.party) m r g_s.session := rfl
      rw [hEncEq]
      rcases hm : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
          ((pqxdhSessionParams W).sendAddrs g_s.party) m r g_s.session with ⟨_ | msg, s'⟩
      · exact hraw
      · exact rawDir_messageEncrypt hraw hlen64 hm
    · exact Or.inr ⟨m0, hx⟩
  | @recv me_r x_r g_r g_r' c rc res _ hlen hrec ih =>
    rcases ih with hraw | ⟨m0, hx⟩
    · left
      have hlen64 : g_r.session.pqRatchetState.length < 2 ^ 64 :=
        Nat.lt_trans (recordScopeP_of_encodeRecordX_length x_r g_r (Nat.lt_trans hlen (by decide)) _ rfl)
          (by decide)
      rcases res with ⟨_, _, _⟩
      rw [CryptoVerification.E2E.Record.receive_eq_afterRecv] at hrec
      have hCodec : (pqxdhSessionParams W).codec = protoSignalCodec := rfl
      have hC : (pqxdhSessionParams W).C = W.C := rfl
      have hSpqr : (pqxdhSessionParams W).spqr = pqxdhSpqrSession W := rfl
      rw [hCodec, hC, hSpqr] at hrec
      rcases htf : SignalMessage.tryFrom protoSignalCodec c with _ | msg
      · rw [htf] at hrec; nomatch hrec
      · rw [htf] at hrec; dsimp only at hrec
        rcases hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
            ((pqxdhSessionParams W).expectedAddrs g_r.party) msg .whisper rc g_r.session with ⟨_ | pt', s'⟩
        · simp [hd] at hrec
        · rw [hd] at hrec; simp only [Option.some.injEq] at hrec
          rcases hrec with ⟨rfl, _, _, _⟩
          exact rawDir_tryDecryptFromRecord hraw hlen64 hd
    · exact Or.inr ⟨m0, hx⟩

/-! ## Part 2: `compTag4` Root-Key Trap & Direct Final-Block Non-Membership -/

/-- Predicate asserting that the first 4 little-endian bytes of root key `rk` equal `compTag4`. -/
@[expose] def tag4Key (rk : BitVec 256) : Prop :=
  (keyToBytes32 rk).take 4 = compTag4

/-- Decidable check refuting `tag4Key rk`. -/
@[expose] def checkNotTag4Key (rk : BitVec 256) : Bool :=
  (keyToBytes32 rk).take 4 != compTag4

theorem not_tag4Key_of_checkNotTag4Key {rk : BitVec 256}
    (h : checkNotTag4Key rk = true) : ¬ tag4Key rk :=
  bne_iff_ne.mp h

private abbrev evF : ShaState → List (BitVec 8) → ShaState := evP0.C.F

private theorem evF_eq (st : ShaState) (blk : List (BitVec 8)) :
    evF st blk = shaStateOfBytes (evictedSha256 (shaStateBytes st) blk) := rfl

private theorem shaStateOfBytes_compDefaultSha256_w0 (st blk : HwBytes) :
    (shaStateOfBytes (compDefaultSha256 st blk)).get 0 = 0xd7d7d7d7#32 := by
  simp only [shaStateOfBytes, compDefaultSha256, compTag4, List.cons_append, List.nil_append,
    List.Vector.get_ofFn, Fin.val_zero, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero,
    List.getD_cons_succ]
  decide

private theorem shaStateBytes_take4_of_w0 {st : ShaState} (hw : st.get 0 = 0xd7d7d7d7#32) :
    (shaStateBytes st).take 4 = compTag4 := by
  rcases st with ⟨xs, hlen⟩
  rcases xs with _ | ⟨w0, tl⟩
  · simp at hlen
  · have hw0 : w0 = 0xd7d7d7d7#32 := hw
    subst hw0
    rfl

private theorem sha256State_be_take4_of_w0 {st : ShaState} (hw : st.get 0 = 0xd7d7d7d7#32) :
    (st.toList.flatMap (toBEBytes 4)).take 4 = compTag4 := by
  rcases st with ⟨xs, hlen⟩
  rcases xs with _ | ⟨w0, tl⟩
  · simp at hlen
  · have hw0 : w0 = 0xd7d7d7d7#32 := hw
    subst hw0
    rfl

private theorem sha256StateOf_w0_of_u8Tag4 {bs : List UInt8}
    (h : bs.take 4 = [0xd7, 0xd7, 0xd7, 0xd7]) :
    (sha256StateOf bs).get 0 = 0xd7d7d7d7#32 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

private theorem evF_w0_of_w0 {st : ShaState} (hw : st.get 0 = 0xd7d7d7d7#32) (blk : HwBytes) :
    (evF st blk).get 0 = 0xd7d7d7d7#32 := by
  rw [evF_eq]
  unfold evictedSha256
  have ht : ((shaStateBytes st).take 4 == compTag4) = true := by
    rw [shaStateBytes_take4_of_w0 hw]; rfl
  simp only [ht, Bool.true_or, ↓reduceIte]
  exact shaStateOfBytes_compDefaultSha256_w0 _ _

private theorem evF_w0_of_blk_tag (st : ShaState) {blk : HwBytes}
    (ht : blk.take 4 = compTag4 ∨ blk.take 4 = compTag4Ipad ∨ blk.take 4 = compTag4Opad) :
    (evF st blk).get 0 = 0xd7d7d7d7#32 := by
  rw [evF_eq]
  unfold evictedSha256
  rcases ht with h1 | h2 | h3
  · have hcond : ((shaStateBytes st).take 4 == compTag4 || blk.take 4 == compTag4 ||
        blk.take 4 == compTag4Ipad || blk.take 4 == compTag4Opad) = true := by
      rw [h1]; simp
    simp only [hcond, ↓reduceIte]; exact shaStateOfBytes_compDefaultSha256_w0 _ _
  · have hcond : ((shaStateBytes st).take 4 == compTag4 || blk.take 4 == compTag4 ||
        blk.take 4 == compTag4Ipad || blk.take 4 == compTag4Opad) = true := by
      rw [h2]; simp
    simp only [hcond, ↓reduceIte]; exact shaStateOfBytes_compDefaultSha256_w0 _ _
  · have hcond : ((shaStateBytes st).take 4 == compTag4 || blk.take 4 == compTag4 ||
        blk.take 4 == compTag4Ipad || blk.take 4 == compTag4Opad) = true := by
      rw [h3]; simp
    simp only [hcond, ↓reduceIte]; exact shaStateOfBytes_compDefaultSha256_w0 _ _

private theorem evF_w0_of_not_in_bucket (st : ShaState) {blk : HwBytes}
    (hmiss : (evictedSha256Bucket (bytesToNat blk % 64)).all (fun r => r.2.1 != bytesToNat blk) = true) :
    (evF st blk).get 0 = 0xd7d7d7d7#32 := by
  rw [evF_eq]
  unfold evictedSha256
  split_ifs with h1 h2
  · exact shaStateOfBytes_compDefaultSha256_w0 _ _
  · have hnone : (evictedSha256Bucket (bytesToNat blk % 64)).find?
        (fun r => r.1 == bytesToNat (shaStateBytes st) && r.2.1 == bytesToNat blk) = none := by
      rw [List.find?_eq_none]
      intro r hr
      have hne := List.all_eq_true.mp hmiss r hr
      simp only [bne_iff_ne, ne_eq] at hne
      simp [beq_iff_eq, hne]
    dsimp only
    rw [hnone]
    exact shaStateOfBytes_compDefaultSha256_w0 _ _
  · exact shaStateOfBytes_compDefaultSha256_w0 _ _

private theorem foldl_evF_preserves_w0 :
    ∀ (blks : List HwBytes) (st : ShaState),
      st.get 0 = 0xd7d7d7d7#32 → (blks.foldl evF st).get 0 = 0xd7d7d7d7#32
  | [], _, hw => hw
  | b :: bs, st, hw => foldl_evF_preserves_w0 bs (evF st b) (evF_w0_of_w0 hw b)

private theorem chunks64_nonempty_first {m : HwBytes} (hm : 64 ≤ m.length) :
    ∃ rest, chunks64 (sha256Pad m) = m.take 64 :: rest := by
  unfold chunks64
  have hpad_len : 64 ≤ (sha256Pad m).length := by
    unfold sha256Pad; simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, toBEBytes, List.length_ofFn]; omega
  have hpos : 0 < (sha256Pad m).length / 64 := by omega
  have htake : (sha256Pad m).take 64 = m.take 64 := by
    unfold sha256Pad
    rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length hm]
  cases hn : (sha256Pad m).length / 64 with
  | zero => omega
  | succ k =>
    refine ⟨List.ofFn fun i : Fin k => ((sha256Pad m).drop (64 * (i.val + 1))).take 64, ?_⟩
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero, htake, Fin.val_succ]

private theorem extractLsb'_zero_shift8_or {n : Nat} (hn : 8 ≤ n) (b : BitVec 8) (acc : BitVec n) :
    ((acc <<< 8) ||| b.zeroExtend n).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hin : i < n := by omega
  simp [hi, hin]

private theorem extractLsb'_succ_shift8_or {w : Nat} (b : BitVec 8) (acc : BitVec (8 * w))
    (j : Nat) (hj : j + 1 < w) :
    ((acc <<< 8) ||| b.zeroExtend (8 * w)).extractLsb' (8 * (j + 1)) 8 =
      acc.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
  have h2 : 8 * (j + 1) + i < 8 * w := by omega
  have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
  have h4 : 8 * j + i < 8 * w := by omega
  have hb : b.getLsbD (8 * (j + 1) + i) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [hi, h1, h2, h3, h4, hb]

private theorem extractLsb'_bytesToKey32 (bs : List (BitVec 8)) (j : Nat)
    (hj : j < bs.length) (h32 : j < 32) :
    (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero => simpa [bytesToKey32] using extractLsb'_zero_shift8_or (by decide) b _
    | succ j =>
      change (((bytesToKey32 rest : BitVec (8 * 32)) <<< 8) ||| b.zeroExtend (8 * 32)).extractLsb'
        (8 * (j + 1)) 8 = _
      rw [extractLsb'_succ_shift8_or b _ j h32, List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

private theorem keyToBytes32_bytesToKey32 {bs : HwBytes} (hlen : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [keyToBytes32, hlen]) fun j _ h2 => ?_
  simp only [keyToBytes32, List.getElem_ofFn]
  exact extractLsb'_bytesToKey32 bs j h2 (by omega)

private theorem sha256With_length (F : ShaState → HwBytes → ShaState) (m : HwBytes) :
    (sha256With F m).length = 32 := by
  unfold sha256With
  set s := (chunks64 (sha256Pad m)).foldl F sha256IV
  rcases s with ⟨xs, hxs⟩
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hxs
  simp [toBEBytes]

private theorem hmacWith_length (F : ShaState → HwBytes → ShaState) (k m : HwBytes) :
    (hmacWith F k m).length = 32 :=
  sha256With_length F _

private theorem sha256With_evF_tag4_of_head {m : HwBytes} (hm : 64 ≤ m.length)
    (ht : (m.take 64).take 4 = compTag4 ∨ (m.take 64).take 4 = compTag4Ipad ∨
      (m.take 64).take 4 = compTag4Opad) :
    (sha256With evF m).take 4 = compTag4 := by
  obtain ⟨rest, hch⟩ := chunks64_nonempty_first hm
  unfold sha256With
  rw [hch, List.foldl_cons]
  have hw0 : (evF sha256IV (m.take 64)).get 0 = 0xd7d7d7d7#32 := evF_w0_of_blk_tag sha256IV ht
  exact sha256State_be_take4_of_w0 (foldl_evF_preserves_w0 rest _ hw0)

private theorem hmacWith_evF_tag4 {k m : HwBytes} (hlen : k.length ≤ 64)
    (ht : k.take 4 = compTag4) :
    (hmacWith evF k m).take 4 = compTag4 := by
  have hk4 : ∃ tl, k = 0xd7#8 :: 0xd7#8 :: 0xd7#8 :: 0xd7#8 :: tl := by
    rcases k with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, tl⟩⟩⟩⟩ <;> simp [compTag4] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨tl, rfl⟩
  obtain ⟨tl, rfl⟩ := hk4
  unfold hmacWith
  have hle : ¬ 64 < (0xd7#8 :: 0xd7#8 :: 0xd7#8 :: 0xd7#8 :: tl).length := by omega
  simp only [hle, ↓reduceIte]
  apply sha256With_evF_tag4_of_head
  · simp only [List.length_append, List.length_map, List.length_replicate]; omega
  · right; right
    rw [List.take_take, show min 4 64 = 4 by decide]
    simp only [List.cons_append, List.map_cons, List.take_succ_cons, List.take_zero]
    decide

private theorem rootKdf_evF_preserves_tag4 {rk : BitVec 256} (ht : tag4Key rk) (ikm : HwBytes) :
    tag4Key (rootKdf evF rk ikm).1 := by
  unfold rootKdf hkdf hkdfExpand hkdfExtract rootSalt
  have hprk_len : (hmacWith evF (keyToBytes32 rk) ikm).length = 32 := hmacWith_length evF _ _
  have hprk_t4 : (hmacWith evF (keyToBytes32 rk) ikm).take 4 = compTag4 :=
    hmacWith_evF_tag4 (by simp [keyToBytes32]) ht
  set prk := hmacWith evF (keyToBytes32 rk) ikm
  have ht1_len : (hmacWith evF prk (whisperRatchetInfo ++ [1#8])).length = 32 :=
    hmacWith_length evF _ _
  have ht1_t4 : (hmacWith evF prk (whisperRatchetInfo ++ [1#8])).take 4 = compTag4 :=
    hmacWith_evF_tag4 (by omega) hprk_t4
  have hblocks :
      ((hkdfBlocks evF prk whisperRatchetInfo ((64 + 31) / 32)).flatten.take 64).take 32 =
        hmacWith evF prk (whisperRatchetInfo ++ [1#8]) := by
    change ((hkdfBlocks evF prk whisperRatchetInfo 2).flatten.take 64).take 32 = _
    simp only [hkdfBlocks, List.nil_append, List.getLastD_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.take_take]
    rw [show min 32 64 = 32 by decide]
    have hlen' : (hmacWith evF prk (whisperRatchetInfo ++ [BitVec.ofNat 8 (0 + 1)])).length = 32 :=
      hmacWith_length evF _ _
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  change tag4Key (bytesToKey32
    (((hkdfBlocks evF prk whisperRatchetInfo ((64 + 31) / 32)).flatten.take 64).take 32))
  rw [hblocks]
  unfold tag4Key
  rw [keyToBytes32_bytesToKey32 ht1_len]
  exact ht1_t4

private theorem rootCreateChain_evP0_preserves_tag4 {rk rk' : BitVec 256} {their : PublicKey}
    {our : CryptoGames.LibsignalSession.PrivateKey} {ck : CryptoGames.LibsignalSession.ChainKey}
    (ht : tag4Key rk)
    (h : rootCreateChain evP0.C rk their our = .ok (rk', ck)) :
    tag4Key rk' := by
  unfold rootCreateChain CryptoGames.Ratchet.createChain at h
  dsimp only at h
  by_cases hz : (evP0.C.X (CryptoGames.Ratchet.clampScalar our.bytes) their.bytes).toList = List.replicate 32 0#8
  · simp only [hz, ↓reduceIte] at h; nomatch h
  · simp only [hz, ↓reduceIte] at h
    injection h with hp
    have hrk' : rk' = (rootKdf evF rk _).1 := (Prod.mk.inj hp).1.symm
    rw [hrk']
    exact rootKdf_evF_preserves_tag4 ht _

private theorem takeSkippedKey_rootKey (their : PublicKey) (counter : BitVec 32)
    (s s' : RatchetState) (res)
    (h : Mut.exec (RatchetState.takeSkippedKey their counter) s = (res, s')) :
    s'.rootKey = s.rootKey := by
  unfold RatchetState.takeSkippedKey at h
  simp only [mut_exec_bind, mut_exec_get] at h
  cases hidx : s.findReceiverChainIndex their with
  | none => simp [hidx] at h; rcases h with ⟨_, rfl⟩; rfl
  | some idx =>
    simp only [hidx] at h
    cases hc : s.receiverChains[idx]? with
    | none => simp [hc] at h; rcases h with ⟨_, rfl⟩; rfl
    | some c =>
      simp only [hc] at h
      cases hpos : c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
      | none => simp [hpos] at h; rcases h with ⟨_, rfl⟩; rfl
      | some pos =>
        simp only [hpos] at h
        cases hmk : c.messageKeys[pos]? with
        | none => simp [hmk] at h; rcases h with ⟨_, rfl⟩; rfl
        | some key => simp only [hmk, mut_exec_bind, mut_exec_set, mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl

private theorem storeSkippedKey_rootKey (their : PublicKey)
    (key : CryptoGames.LibsignalSession.MessageKeyGenerator) (s s' : RatchetState) (res)
    (h : Mut.exec (RatchetState.storeSkippedKey their key) s = (res, s')) :
    s'.rootKey = s.rootKey := by
  unfold RatchetState.storeSkippedKey at h
  simp only [mut_exec_bind, mut_exec_get] at h
  cases hidx : s.findReceiverChainIndex their with
  | none => simp [hidx] at h; rcases h with ⟨_, rfl⟩; rfl
  | some idx =>
    simp only [hidx] at h
    cases hc : s.receiverChains[idx]? with
    | none => simp [hc] at h; rcases h with ⟨_, rfl⟩; rfl
    | some c => simp only [hc, mut_exec_set, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl

private theorem setReceiverChainKey_rootKey (their : PublicKey)
    (ck : CryptoGames.LibsignalSession.ChainKey) (s s' : RatchetState) (res)
    (h : Mut.exec (RatchetState.setReceiverChainKey their ck) s = (res, s')) :
    s'.rootKey = s.rootKey := by
  unfold RatchetState.setReceiverChainKey at h
  simp only [mut_exec_bind, mut_exec_get] at h
  cases hidx : s.findReceiverChainIndex their with
  | none => simp [hidx] at h; rcases h with ⟨_, rfl⟩; rfl
  | some idx =>
    simp only [hidx] at h
    cases hc : s.receiverChains[idx]? with
    | none => simp [hc] at h; rcases h with ⟨_, rfl⟩; rfl
    | some c => simp only [hc, mut_exec_set, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl

private theorem advanceChain_rootKey (F : CryptoGames.LibsignalSession.ShaCompress)
    (their : PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck : CryptoGames.LibsignalSession.ChainKey) (s s' : RatchetState) (res),
      Mut.exec (RatchetState.advanceChain F their counter fuel ck) s = (res, s') →
      s'.rootKey = s.rootKey
  | 0, _, _, _, _, h => by
    unfold RatchetState.advanceChain at h
    simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
  | fuel + 1, ck, s, s', res, h => by
    unfold RatchetState.advanceChain at h
    split_ifs at h with hlt
    · simp only [mut_exec_bind] at h
      rcases hst : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) s with ⟨r1, s1⟩
      have hr1 := storeSkippedKey_rootKey their _ s s1 r1 hst
      rw [hst] at h
      cases r1 with
      | error _ => simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hr1
      | ok _ =>
        simp only [mut_exec_liftE] at h
        cases hnk : ck.nextChainKey F with
        | error _ => rw [hnk] at h; simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hr1
        | ok ck' => rw [hnk] at h; exact (advanceChain_rootKey F their counter fuel ck' s1 s' res h).trans hr1
    · simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl

private theorem consumeMessageKey_rootKey (F : CryptoGames.LibsignalSession.ShaCompress)
    (their : PublicKey) (ck : CryptoGames.LibsignalSession.ChainKey)
    (counter : BitVec 32) (msgType : CryptoGames.LibsignalSession.MessageType)
    (s s' : RatchetState) (res)
    (h : Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) s = (res, s')) :
    s'.rootKey = s.rootKey := by
  unfold RatchetState.consumeMessageKey at h
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, mut_exec_bind] at h
    rcases htk : Mut.exec (RatchetState.takeSkippedKey their counter) s with ⟨r1, s1⟩
    have hr1 := takeSkippedKey_rootKey their counter s s1 r1 htk
    rw [htk] at h
    cases r1 with
    | error _ => simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hr1
    | ok okv =>
      cases okv with
      | none => simp at h; rcases h with ⟨_, rfl⟩; exact hr1
      | some _ => simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hr1
  · simp only [hlt, ↓reduceIte, mut_exec_bind, mut_exec_get] at h
    by_cases hj : s.maxForwardJumps < (counter - ck.index).toNat
    · simp only [hj, ↓reduceIte] at h; rcases h with ⟨_, rfl⟩; rfl
    · simp only [hj, ↓reduceIte, mut_exec_bind] at h
      rcases hadv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) s
        with ⟨r1, s1⟩
      have hr1 := advanceChain_rootKey F their counter (counter - ck.index).toNat ck s s1 r1 hadv
      rw [hadv] at h
      cases r1 with
      | error _ => simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hr1
      | ok ck1 =>
        simp only [mut_exec_liftE] at h
        cases hnk : ck1.nextChainKey F with
        | error _ => rw [hnk] at h; simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hr1
        | ok ck2 =>
          rw [hnk] at h; dsimp only at h
          rcases hset : Mut.exec (RatchetState.setReceiverChainKey their ck2) s1 with ⟨r2, s2⟩
          have hr2 := setReceiverChainKey_rootKey their ck2 s1 s2 r2 hset
          rw [hset] at h
          cases r2 with
          | error _ => simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hr2.trans hr1
          | ok _ => simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hr2.trans hr1

private theorem ensureReceiverChain_evP0_tag4 (their : PublicKey) (coins : BitVec 256)
    (s s' : RatchetState) (ck : CryptoGames.LibsignalSession.ChainKey)
    (ht : tag4Key s.rootKey)
    (h : Mut.exec (RatchetState.ensureReceiverChain evP0.C their coins) s = (.ok ck, s')) :
    tag4Key s'.rootKey := by
  unfold RatchetState.ensureReceiverChain at h
  simp only [mut_exec_bind, mut_exec_get, mut_exec_liftE] at h
  cases hfind : s.findReceiverChainKey their with
  | error _ => simp [hfind] at h
  | ok ock =>
    simp only [hfind] at h
    cases ock with
    | some _ =>
      simp only [mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ht
    | none =>
      unfold RatchetState.dhRatchetStep at h
      simp only [mut_exec_bind, mut_exec_get] at h
      cases hsc : s.senderChain with
      | none => simp [hsc] at h
      | some sc =>
        simp only [hsc, RatchetState.takeRootKey, mut_exec_bind, mut_exec_modifyGet, mut_exec_liftE] at h
        cases hrc1 : rootCreateChain evP0.C s.rootKey their sc.ratchetKey.privateKey with
        | error _ => simp [hrc1] at h
        | ok p1 =>
          rcases p1 with ⟨rk1, rck⟩
          have ht1 := rootCreateChain_evP0_preserves_tag4 ht hrc1
          simp only [hrc1] at h
          cases hrc2 : rootCreateChain evP0.C rk1 their
              (CryptoGames.LibsignalSession.KeyPair.generate evP0.C coins).privateKey with
          | error _ => simp [hrc2] at h
          | ok p2 =>
            rcases p2 with ⟨rk2, sck⟩
            have ht2 := rootCreateChain_evP0_preserves_tag4 ht1 hrc2
            simp only [hrc2, mut_exec_modify, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact ht2

private theorem tryDecryptFromRecord_evP0_tag4
    {expected : Option HwBytes} {msg : SignalMessage}
    {msgType : CryptoGames.LibsignalSession.MessageType} {rc : BitVec 256}
    {s s' : SessionState HwBytes} {pt : HwBytes}
    (ht : tag4Key s.rootKey)
    (hd : SessionState.tryDecryptFromRecord evP0.C (pqxdhSpqrSession evP0) expected msg msgType rc s =
      (.ok pt, s')) :
    tag4Key s'.rootKey := by
  unfold SessionState.tryDecryptFromRecord at hd
  split_ifs at hd
  · nomatch hd
  · rcases hws : Mut.exec (SessionState.tryDecryptWithState evP0.C (pqxdhSpqrSession evP0) expected msg
        msgType rc) s with ⟨_ | ptext, updated⟩
    · simp [hws] at hd
    · rw [hws] at hd; injection hd with _ hs'; subst hs'
      unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
        SessionState.takeRatchetState SessionState.takePqRatchetState at hws
      cases hrem : s.remoteIdentity with
      | none => simp [hrem] at hws
      | some rem =>
        simp only [hrem, mut_exec_bind, mut_exec_modifyGet, mut_exec_get, mut_exec_pure] at hws
        rcases htr : Mut.exec (TripleRatchet.decrypt evP0.C (pqxdhSpqrSession evP0) expected msg msgType rc)
            ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
              CryptoGames.LibsignalSession.maxForwardJumps⟩,
              s.pqRatchetState, s.localIdentity, rem⟩ with ⟨_ | _, tr'⟩
        · simp [htr] at hws
        · rw [htr] at hws
          simp only [mut_exec_liftE, mut_exec_modify, Prod.mk.injEq,
            Except.ok.injEq] at hws
          rcases hws with ⟨_, rfl⟩
          dsimp only [TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage]
          unfold TripleRatchet.decrypt at htr
          simp only [mut_exec_onRatchet, mut_exec_bind, mut_exec_get] at htr
          rcases hens : Mut.exec (RatchetState.ensureReceiverChain evP0.C msg.senderRatchetKey rc)
              ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
                CryptoGames.LibsignalSession.maxForwardJumps⟩ with ⟨_ | ck, rs1⟩
          · simp [hens] at htr
          · have ht1 := ensureReceiverChain_evP0_tag4 msg.senderRatchetKey rc _ rs1 ck ht hens
            rw [hens] at htr; dsimp only at htr
            rcases hcmk : Mut.exec (RatchetState.consumeMessageKey evP0.C.F msg.senderRatchetKey ck
                msg.counter msgType) rs1 with ⟨_ | mkg, rs2⟩
            · simp [hcmk] at htr
            · have hrk2 := consumeMessageKey_rootKey evP0.C.F msg.senderRatchetKey ck msg.counter
                msgType rs1 rs2 (.ok mkg) hcmk
              rw [hcmk] at htr
              dsimp only at htr
              split_ifs at htr
              · simp at htr
              · cases hsp : (pqxdhSpqrSession evP0).recv s.pqRatchetState msg.pqRatchet with
                | error b => cases b <;> simp [hsp] at htr
                | ok pqr =>
                  simp only [hsp, mut_exec_pure, mut_exec_bind] at htr
                  split_ifs at htr
                  · simp at htr
                  · split at htr
                    · simp only [mut_exec_bind, mut_exec_modify, mut_exec_pure,
                        Prod.mk.injEq, Except.ok.injEq] at htr
                      rcases htr with ⟨_, rfl⟩
                      dsimp only
                      rw [hrk2]
                      exact ht1
                    · simp at htr

private theorem messageEncrypt_rootKey {W : PEParams}
    {addrs : Option HwBytes} {m r : HwBytes} {s s' : SessionState HwBytes} {msg : SignalMessage}
    (hm : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W) addrs m r s =
      (.ok msg, s')) :
    s'.rootKey = s.rootKey := by
  unfold SessionState.messageEncrypt at hm
  rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState s with ⟨_ | o, taken⟩
  · simp [hfrom] at hm
  · have hrk : taken.rootKey = s.rootKey := by
      unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hfrom
      cases hsc : s.senderChain with
      | none => simp [hsc] at hfrom
      | some sc =>
        simp only [hsc, mut_exec_bind, mut_exec_get, mut_exec_modifyGet] at hfrom
        split_ifs at hfrom
        · simp at hfrom
        · cases hrem : s.remoteIdentity with
          | none => simp [hrem] at hfrom
          | some rem =>
            simp only [hrem, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at hfrom
            rcases hfrom with ⟨_, rfl⟩; rfl
    rw [hfrom] at hm; dsimp only at hm
    rcases henc : Mut.exec (OutgoingTripleRatchet.encrypt W.C protoSignalCodec (pqxdhSpqrSession W)
        m (s.encryptAddresses addrs) r) o with ⟨_ | _, o'⟩
    · simp [henc] at hm
    · rw [henc] at hm; injection hm with _ hs'; subst hs'
      exact hrk

/-! ### `SignalPqxdh` SHA-256 / HMAC Final-Block Trap Lemmas -/

private theorem ofU8_toU8 (bs : HwBytes) : ofU8 (toU8 bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    change UInt8.toBitVec (UInt8.ofBitVec b) :: ofU8 (toU8 tl) = b :: tl
    rw [UInt8.toBitVec_ofBitVec, ih]

private theorem toU8_ofU8 (bs : List UInt8) : toU8 (ofU8 bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    change UInt8.ofBitVec (UInt8.toBitVec b) :: toU8 (ofU8 tl) = b :: tl
    rw [UInt8.ofBitVec_toBitVec, ih]

private theorem ofU8_append (a b : List UInt8) : ofU8 (a ++ b) = ofU8 a ++ ofU8 b :=
  List.map_append

private theorem ofU8_length (a : List UInt8) : (ofU8 a).length = a.length := by
  simp [ofU8]

private theorem toU8_length (a : HwBytes) : (toU8 a).length = a.length := by
  simp [toU8]

private theorem ofU8_take (n : Nat) (a : List UInt8) : ofU8 (a.take n) = (ofU8 a).take n :=
  List.map_take

private theorem fitBytesRef_length (n : Nat) (bs : List UInt8) :
    (SignalPqxdh.fitBytesRef n bs).length = n := by
  unfold SignalPqxdh.fitBytesRef
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

private theorem fitBytesRef_of_length_eq {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    SignalPqxdh.fitBytesRef n bs = bs := by
  unfold SignalPqxdh.fitBytesRef
  simp [h]

private theorem sha256StateBytes_length (s : ShaState) : (sha256StateBytes s).length = 32 := by
  rcases s with ⟨xs, hxs⟩
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hxs
  simp [sha256StateBytes, toU8, toBEBytes]

private theorem sha256StateBytes_take4_of_w0 {st : ShaState} (hw : st.get 0 = 0xd7d7d7d7#32) :
    (sha256StateBytes st).take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
  have hbe := sha256State_be_take4_of_w0 hw
  unfold sha256StateBytes toU8
  rw [← List.map_take, hbe]
  rfl

private theorem sha256Step_evP0_of_tag4 {P : SignalPqxdh.Primitives}
    (hP : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (evF (sha256StateOf st) (ofU8 blk)))
    (st blk : List UInt8)
    (ht : st.take 4 = [0xd7, 0xd7, 0xd7, 0xd7]) :
    (SignalPqxdh.sha256Step P st blk).take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
  unfold SignalPqxdh.sha256Step
  rw [hP]
  have hfit_st : (SignalPqxdh.fitBytesRef 32 st).take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
    unfold SignalPqxdh.fitBytesRef
    have h4 : 4 ≤ st.length := by
      rcases st with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _⟩⟩⟩⟩ <;> simp at ht
      simp
    rw [List.take_append_of_le_length (by simp; omega), List.take_take, show min 4 32 = 4 by decide]
    exact ht
  have hw0 := sha256StateOf_w0_of_u8Tag4 hfit_st
  have hw1 : (evF (sha256StateOf (SignalPqxdh.fitBytesRef 32 st)) (ofU8 blk)).get 0 = 0xd7d7d7d7#32 :=
    evF_w0_of_w0 hw0 (ofU8 blk)
  have hres := sha256StateBytes_take4_of_w0 hw1
  have hlen : (sha256StateBytes (evF (sha256StateOf (SignalPqxdh.fitBytesRef 32 st)) (ofU8 blk))).length = 32 :=
    sha256StateBytes_length _
  rw [fitBytesRef_of_length_eq hlen]
  exact hres

private theorem sha256Step_evP0_of_blk_tag {P : SignalPqxdh.Primitives}
    (hP : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (evF (sha256StateOf st) (ofU8 blk)))
    (st blk : List UInt8)
    (ht : (ofU8 blk).take 4 = compTag4 ∨ (ofU8 blk).take 4 = compTag4Ipad ∨
      (ofU8 blk).take 4 = compTag4Opad) :
    (SignalPqxdh.sha256Step P st blk).take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
  unfold SignalPqxdh.sha256Step
  rw [hP]
  have hw1 : (evF (sha256StateOf (SignalPqxdh.fitBytesRef 32 st)) (ofU8 blk)).get 0 = 0xd7d7d7d7#32 :=
    evF_w0_of_blk_tag _ ht
  have hlen : (sha256StateBytes (evF (sha256StateOf (SignalPqxdh.fitBytesRef 32 st)) (ofU8 blk))).length = 32 :=
    sha256StateBytes_length _
  rw [fitBytesRef_of_length_eq hlen]
  exact sha256StateBytes_take4_of_w0 hw1

private theorem sha256Step_evP0_of_not_in_bucket {P : SignalPqxdh.Primitives}
    (hP : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (evF (sha256StateOf st) (ofU8 blk)))
    (st blk : List UInt8)
    (hmiss : (evictedSha256Bucket (bytesToNat (ofU8 blk) % 64)).all
      (fun r => r.2.1 != bytesToNat (ofU8 blk)) = true) :
    (SignalPqxdh.sha256Step P st blk).take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
  unfold SignalPqxdh.sha256Step
  rw [hP]
  have hw1 : (evF (sha256StateOf (SignalPqxdh.fitBytesRef 32 st)) (ofU8 blk)).get 0 = 0xd7d7d7d7#32 :=
    evF_w0_of_not_in_bucket _ hmiss
  have hlen : (sha256StateBytes (evF (sha256StateOf (SignalPqxdh.fitBytesRef 32 st)) (ofU8 blk))).length = 32 :=
    sha256StateBytes_length _
  rw [fitBytesRef_of_length_eq hlen]
  exact sha256StateBytes_take4_of_w0 hw1

private theorem foldl_sha256Step_preserves {P : SignalPqxdh.Primitives}
    (hP : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (evF (sha256StateOf st) (ofU8 blk))) :
    ∀ (blks : List (List UInt8)) (st : List UInt8),
      st.take 4 = [0xd7, 0xd7, 0xd7, 0xd7] →
      (blks.foldl (SignalPqxdh.sha256Step P) st).take 4 = [0xd7, 0xd7, 0xd7, 0xd7]
  | [], _, ht => ht
  | b :: bs, st, ht =>
    foldl_sha256Step_preserves hP bs _ (sha256Step_evP0_of_tag4 hP st b ht)

private theorem sha256Ref_evP0_length (P : SignalPqxdh.Primitives) (msg : List UInt8) :
    (SignalPqxdh.sha256Ref P msg).length = 32 :=
  fitBytesRef_length 32 _

private theorem sha256Ref_evP0_of_mem_tag {P : SignalPqxdh.Primitives}
    (hP : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (evF (sha256StateOf st) (ofU8 blk)))
    {msg blk : List UInt8}
    (hmem : blk ∈ SignalPqxdh.chunkBlocks 64 (SignalPqxdh.sha256Pad msg))
    (ht : ∀ st, (SignalPqxdh.sha256Step P st blk).take 4 = [0xd7, 0xd7, 0xd7, 0xd7]) :
    (SignalPqxdh.sha256Ref P msg).take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  unfold SignalPqxdh.sha256Ref
  rw [hsplit]; dsimp only
  rw [List.foldl_append, List.foldl_cons]
  let st0 := pre.foldl (SignalPqxdh.sha256Step P) SignalPqxdh.sha256InitState
  have h1 := foldl_sha256Step_preserves hP post (SignalPqxdh.sha256Step P st0 blk) (ht st0)
  unfold SignalPqxdh.fitBytesRef
  have h4 : 4 ≤ (post.foldl (SignalPqxdh.sha256Step P)
      (SignalPqxdh.sha256Step P st0 blk)).length := by
    have hlen := congrArg List.length h1
    simp only [List.length_take, List.length_cons, List.length_nil] at hlen
    omega
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, show min 4 32 = 4 by decide]
  exact h1

private theorem hmacSha256Ref_evP0_of_key_tag4 {P : SignalPqxdh.Primitives}
    (hP : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (evF (sha256StateOf st) (ofU8 blk)))
    {key msg : List UInt8} (hklen : key.length ≤ 64)
    (ht : key.take 4 = [0xd7, 0xd7, 0xd7, 0xd7]) :
    (SignalPqxdh.hmacSha256Ref P key msg).take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
  have hk4 : ∃ tl, key = 0xd7 :: 0xd7 :: 0xd7 :: 0xd7 :: tl := by
    rcases key with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, tl⟩⟩⟩⟩ <;> simp at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨tl, rfl⟩
  obtain ⟨tl, rfl⟩ := hk4
  unfold SignalPqxdh.hmacSha256Ref
  have hle : ¬ (0xd7 :: 0xd7 :: 0xd7 :: 0xd7 :: tl).length > 64 := by omega
  simp only [hle, ↓reduceIte]
  set kPad := SignalPqxdh.fitBytesRef 64 (0xd7 :: 0xd7 :: 0xd7 :: 0xd7 :: tl)
  set opad := SignalPqxdh.xorBytes kPad (List.replicate 64 0x5c)
  have hopad_len : opad.length = 64 := by
    simp [opad, SignalPqxdh.xorBytes, kPad]
  have hkpad_t4 : kPad.take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
    simp [kPad, SignalPqxdh.fitBytesRef]
  have hopad_t4 : (ofU8 opad).take 4 = compTag4Opad := by
    have hk_cons : ∃ tl', kPad = 0xd7 :: 0xd7 :: 0xd7 :: 0xd7 :: tl' := by
      rcases kPad with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, tl'⟩⟩⟩⟩ <;> simp at hkpad_t4
      rcases hkpad_t4 with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨tl', rfl⟩
    obtain ⟨tl', hkc⟩ := hk_cons
    have hrep : List.replicate 64 (0x5c : UInt8) = 0x5c :: 0x5c :: 0x5c :: 0x5c :: List.replicate 60 0x5c := rfl
    simp only [opad, hkc, SignalPqxdh.xorBytes, hrep, List.zipWith_cons_cons,
      ofU8, List.map_cons, List.take_succ_cons, List.take_zero]
    decide
  let inner := SignalPqxdh.sha256Ref P (SignalPqxdh.xorBytes kPad (List.replicate 64 0x36) ++ msg)
  have hblk0 : opad ∈ SignalPqxdh.chunkBlocks 64 (SignalPqxdh.sha256Pad (opad ++ inner)) := by
    unfold SignalPqxdh.chunkBlocks
    apply List.mem_map.mpr
    have hplen : 64 ≤ (SignalPqxdh.sha256Pad (opad ++ inner)).length := by
      unfold SignalPqxdh.sha256Pad
      simp only [List.length_append, hopad_len, List.length_cons, List.length_nil,
        List.length_replicate, SignalPqxdh.encodeBitLen64BE]
      omega
    refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
    unfold SignalPqxdh.sha256Pad
    simp only [Nat.zero_mul, List.drop_zero, List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact sha256Ref_evP0_of_mem_tag hP hblk0 fun st =>
    sha256Step_evP0_of_blk_tag hP st opad (Or.inr (Or.inr hopad_t4))

private theorem hmacSha256Ref_evP0_outer_of_inner_tag4 {P : SignalPqxdh.Primitives}
    (hP : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (evF (sha256StateOf st) (ofU8 blk)))
    {key msg : List UInt8}
    (hinner : (SignalPqxdh.sha256Ref P
      (SignalPqxdh.xorBytes (SignalPqxdh.fitBytesRef 64 (if key.length > 64 then SignalPqxdh.sha256Ref P key else key))
        (List.replicate 64 0x36) ++ msg)).take 4 = [0xd7, 0xd7, 0xd7, 0xd7]) :
    (SignalPqxdh.hmacSha256Ref P key msg).take 4 = [0xd7, 0xd7, 0xd7, 0xd7] := by
  unfold SignalPqxdh.hmacSha256Ref
  set key' := if key.length > 64 then SignalPqxdh.sha256Ref P key else key
  set kPad := SignalPqxdh.fitBytesRef 64 key'
  set ipad := SignalPqxdh.xorBytes kPad (List.replicate 64 0x36)
  set opad := SignalPqxdh.xorBytes kPad (List.replicate 64 0x5c)
  set inner := SignalPqxdh.sha256Ref P (ipad ++ msg)
  have hopad_len : opad.length = 64 := by
    simp [opad, SignalPqxdh.xorBytes, kPad]
  have hinner_len : inner.length = 32 := sha256Ref_evP0_length P _
  set pad := SignalPqxdh.sha256Pad (opad ++ inner)
  have hplen : pad.length = 128 := by
    unfold pad SignalPqxdh.sha256Pad
    simp only [List.length_append, hopad_len, hinner_len, List.length_cons, List.length_nil,
      List.length_replicate, SignalPqxdh.encodeBitLen64BE]
    decide
  set blk1 := (pad.drop 64).take 64
  have hmem1 : blk1 ∈ SignalPqxdh.chunkBlocks 64 pad := by
    unfold SignalPqxdh.chunkBlocks
    apply List.mem_map.mpr
    refine ⟨1, List.mem_range.mpr (by rw [hplen]; decide), ?_⟩
    simp [blk1]
  have hblk1_t4 : (ofU8 blk1).take 4 = compTag4 := by
    have hdrop : pad.drop 64 = inner ++ [0x80] ++ List.replicate 23 0 ++ SignalPqxdh.encodeBitLen64BE 96 := by
      unfold pad SignalPqxdh.sha256Pad
      have hlen96 : (opad ++ inner).length = 96 := by simp [hopad_len, hinner_len]
      rw [hlen96]
      simp only [List.append_assoc]
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
      simp only [show (96 + 9) % 64 = 41 by decide, show (41 == 0) = false by decide,
        Bool.false_eq_true, ↓reduceIte, show 64 - 41 = 23 by decide, List.nil_append]
    have hinner4 : (ofU8 inner).take 4 = compTag4 := by
      rw [← ofU8_take, hinner]; rfl
    rw [show blk1 = (pad.drop 64).take 64 from rfl, hdrop]
    rw [ofU8_take, List.take_take, show min 4 64 = 4 by decide]
    simp only [List.append_assoc]
    rw [ofU8_append, List.take_append_of_le_length (by rw [ofU8_length, hinner_len]; omega)]
    exact hinner4
  exact sha256Ref_evP0_of_mem_tag hP hmem1 fun st =>
    sha256Step_evP0_of_blk_tag hP st blk1 (Or.inl hblk1_t4)

/-- Final block of `sha256Pad (ipad ++ secrets)` when `b.opk = some _` (256 bytes = 2048 bits). -/
private def pad2048 : HwBytes :=
  [0x80#8] ++ List.replicate 55 0#8 ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 8#8, 0#8]

/-- Tail padding of `sha256Pad (ipad ++ secrets)` when `b.opk = none` (224 bytes = 1792 bits). -/
private def pad1792 : HwBytes :=
  [0x80#8] ++ List.replicate 23 0#8 ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 7#8, 0#8]

private theorem pad2048_not_in_bucket :
    (evictedSha256Bucket (bytesToNat pad2048 % 64)).all
      (fun r => r.2.1 != bytesToNat pad2048) = true := by
  decide

private theorem ss1_pad1792_not_in_bucket :
    (evictedSha256Bucket (bytesToNat (compKyberSs1 ++ pad1792) % 64)).all
      (fun r => r.2.1 != bytesToNat (compKyberSs1 ++ pad1792)) = true := by
  decide

private theorem ss2_pad1792_not_in_bucket :
    (evictedSha256Bucket (bytesToNat (compKyberSs2 ++ pad1792) % 64)).all
      (fun r => r.2.1 != bytesToNat (compKyberSs2 ++ pad1792)) = true := by
  decide

private theorem ssD_pad1792_tag4 :
    (compDefaultKyberSs ++ pad1792).take 4 = compTag4 := by
  decide

private theorem option_guard_eq_some {p : Prop} [Decidable p] {u : Unit} :
    (_root_.guard p : Option Unit) = some u ↔ p := by
  cases u
  by_cases hp : p <;> simp [_root_.guard, pure, hp]

private theorem initiateKeys_evP0_opk_kemCt_or_tag4 {X : UnreachedPqxdhPrimitives}
    {me : LocalIdentity} {b : PreKeyBundleFields} {t : List.Vector (BitVec 8) initiateTapeLen}
    {dk : SignalPqxdh.DRKey} {hdr : SignalPqxdh.HandshakeHdr}
    (h : SignalPqxdh.Model.initiateKeys (modelPrims X evP0) (initiateInput evP0 me b t) =
      some (dk, hdr)) :
    (b.opk = none ∧ hdr.kemCt = toU8 compKyberCt0) ∨ tag4Key (bytesToKey32 (ofU8 dk.rootKey)) := by
  unfold SignalPqxdh.Model.initiateKeys at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, option_guard_eq_some] at h
  obtain ⟨⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟨ss, kemCt⟩, hkem0, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, hpair⟩⟩ := h
  injection hpair with hpair'
  have hdk_eq : dk = (modelPrims X evP0).hkdfDerive96 _ := (Prod.mk.inj hpair').1.symm
  have hhdr_eq : hdr = _ := (Prod.mk.inj hpair').2.symm
  -- Unpack `kemEncaps` on `evP0`
  have hpk_len : (CryptoVerification.E2E.vecU8 b.kpkPub).length = SignalPqxdh.kyberPkLen := by
    simp [CryptoVerification.E2E.vecU8, toU8, SignalPqxdh.kyberPkLen]
  have hkem : (modelPrims X evP0).kemEncaps (CryptoVerification.E2E.vecU8 b.kpkPub)
      (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)) =
      some (CryptoVerification.E2E.vecU8 (evP0.Q.encaps
          (u8Vec SignalPqxdh.kyberPkLen (CryptoVerification.E2E.vecU8 b.kpkPub))
          (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)))).2,
        CryptoVerification.E2E.vecU8 (evP0.Q.encaps
          (u8Vec SignalPqxdh.kyberPkLen (CryptoVerification.E2E.vecU8 b.kpkPub))
          (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)))).1) := by
    simp [modelPrims, CryptoVerification.E2E.blockLevelPrims, hpk_len]
  have hkem0' : (modelPrims X evP0).kemEncaps (CryptoVerification.E2E.vecU8 b.kpkPub)
      (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)) = some (ss, kemCt) := hkem0
  rw [hkem] at hkem0'
  injection hkem0' with hss_ct
  rcases Prod.mk.inj hss_ct with ⟨hss_eq0, hct_eq0⟩
  subst hss_eq0; subst hct_eq0
  -- Determine the `(ct, ss)` case from `compKyberEncaps`
  set randL := (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t))).toList
  have hct_ss :
      ((evP0.Q.encaps (u8Vec SignalPqxdh.kyberPkLen (CryptoVerification.E2E.vecU8 b.kpkPub))
          (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)))).1.toList = compKyberCt0 ∧
       (evP0.Q.encaps (u8Vec SignalPqxdh.kyberPkLen (CryptoVerification.E2E.vecU8 b.kpkPub))
          (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)))).2.toList = compKyberSs0) ∨
      ((evP0.Q.encaps (u8Vec SignalPqxdh.kyberPkLen (CryptoVerification.E2E.vecU8 b.kpkPub))
          (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)))).2.toList = compKyberSs1) ∨
      ((evP0.Q.encaps (u8Vec SignalPqxdh.kyberPkLen (CryptoVerification.E2E.vecU8 b.kpkPub))
          (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)))).2.toList = compKyberSs2) ∨
      ((evP0.Q.encaps (u8Vec SignalPqxdh.kyberPkLen (CryptoVerification.E2E.vecU8 b.kpkPub))
          (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)))).2.toList = compDefaultKyberSs) := by
    change ((compKyberEncaps randL).take 1568 = compKyberCt0 ∧ (compKyberEncaps randL).drop 1568 = compKyberSs0) ∨
      (compKyberEncaps randL).drop 1568 = compKyberSs1 ∨
      (compKyberEncaps randL).drop 1568 = compKyberSs2 ∨
      (compKyberEncaps randL).drop 1568 = compDefaultKyberSs
    have hdrop1568 : ∀ (a b : HwBytes), a.length = 1568 → (a ++ b).drop 1568 = b := by
      intro a b ha; simp [ha]
    unfold compKyberEncaps
    cases he0 : (randL == compKyberE0) with
    | true =>
      simp only [↓reduceIte]; left
      exact ⟨by rw [List.take_append_of_le_length (by decide), List.take_of_length_le (by decide)],
             hdrop1568 _ _ (by decide)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases he1 : (randL == compKyberE1) with
      | true =>
        simp only [↓reduceIte]; right; left
        exact hdrop1568 _ _ (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases he2 : (randL == compKyberE2) with
        | true =>
          simp only [↓reduceIte]; right; right; left
          exact hdrop1568 _ _ (by decide)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; right; right; right
          exact hdrop1568 _ _ (by decide)
  -- Length facts for `dh1`, `dh2`, `dh3`, `ss`
  have hdh_len : ∀ x y, ((modelPrims X evP0).x25519 x y).length = 32 := by
    intro x y; simp [modelPrims, CryptoVerification.E2E.blockLevelPrims, CryptoVerification.E2E.vecU8, toU8]
  set encPair := evP0.Q.encaps (u8Vec SignalPqxdh.kyberPkLen (CryptoVerification.E2E.vecU8 b.kpkPub))
      (u8Vec 32 (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins t)))
  let B := CryptoVerification.E2E.blockLevelPrims X evP0
  let B1 : SignalPqxdh.Primitives := { B with sha512 := SignalPqxdh.sha512Ref B }
  have hB1 : ∀ st blk, B1.sha256Compress st blk = sha256StateBytes (evF (sha256StateOf st) (ofU8 blk)) :=
    fun _ _ => rfl
  have finishTag4 : ∀ secrets : List UInt8,
      (SignalPqxdh.sha256Ref B1
        (SignalPqxdh.xorBytes (SignalPqxdh.fitBytesRef 64 (List.replicate 32 0)) (List.replicate 64 0x36) ++ secrets)).take 4 =
        [0xd7, 0xd7, 0xd7, 0xd7] →
      tag4Key (bytesToKey32 (ofU8 ((SignalPqxdh.hkdfDerive96Ref B1 secrets).rootKey))) := by
    intro secrets hinner
    have hprk_t4 : (SignalPqxdh.hkdfExtractRef B1 none secrets).take 4 =
        [0xd7, 0xd7, 0xd7, 0xd7] := by
      unfold SignalPqxdh.hkdfExtractRef
      exact hmacSha256Ref_evP0_outer_of_inner_tag4 hB1 (by simpa using hinner)
    have hprk_len : (SignalPqxdh.hkdfExtractRef B1 none secrets).length = 32 := by
      unfold SignalPqxdh.hkdfExtractRef SignalPqxdh.hmacSha256Ref
      exact sha256Ref_evP0_length B1 _
    have ht1_t4 : (SignalPqxdh.hkdfDerive96Ref B1 secrets).rootKey.take 4 =
        [0xd7, 0xd7, 0xd7, 0xd7] := by
      unfold SignalPqxdh.hkdfDerive96Ref SignalPqxdh.hkdfExpand96Ref
      exact hmacSha256Ref_evP0_of_key_tag4 hB1 (by omega) hprk_t4
    have ht1_len : (SignalPqxdh.hkdfDerive96Ref B1 secrets).rootKey.length = 32 := by
      unfold SignalPqxdh.hkdfDerive96Ref SignalPqxdh.hkdfExpand96Ref SignalPqxdh.hmacSha256Ref
      exact sha256Ref_evP0_length B1 _
    unfold tag4Key
    rw [keyToBytes32_bytesToKey32 (by rw [ofU8_length, ht1_len])]
    rw [← ofU8_take, ht1_t4]; rfl
  -- Helper: split on `b.opk`
  cases hopk : b.opk with
  | some p =>
    right
    rw [hdk_eq]
    change tag4Key (bytesToKey32 (ofU8 (SignalPqxdh.hkdfDerive96Ref B1 _).rootKey))
    apply finishTag4
    set ipad0 := SignalPqxdh.xorBytes (SignalPqxdh.fitBytesRef 64 (List.replicate 32 0)) (List.replicate 64 0x36)
    have hipad_len : ipad0.length = 64 := by decide
    set sec := SignalPqxdh.buildSecrets
        ((modelPrims X evP0).x25519 (initiateInput evP0 me b t).ikASk (initiateInput evP0 me b t).bundle.spkB)
        ((modelPrims X evP0).x25519 (initiateInput evP0 me b t).ekASk (initiateInput evP0 me b t).bundle.ikB)
        ((modelPrims X evP0).x25519 (initiateInput evP0 me b t).ekASk (initiateInput evP0 me b t).bundle.spkB)
        (Option.map (fun x => (modelPrims X evP0).x25519 (initiateInput evP0 me b t).ekASk x.2)
          (initiateInput evP0 me b t).bundle.opkB?)
        (CryptoVerification.E2E.vecU8 encPair.2)
    have hsec_len : sec.length = 192 := by
      simp [sec, initiateInput, hopk, SignalPqxdh.buildSecrets, SignalPqxdh.F_X25519, hdh_len,
        CryptoVerification.E2E.vecU8, toU8]
    have hmsg_len : (ipad0 ++ sec).length = 256 := by
      simp only [List.length_append, hipad_len, hsec_len]
    set pad := SignalPqxdh.sha256Pad (ipad0 ++ sec)
    have hplen : pad.length = 320 := by
      unfold pad SignalPqxdh.sha256Pad
      rw [hmsg_len]
      simp [SignalPqxdh.encodeBitLen64BE]
      omega
    set blk4 := (pad.drop 256).take 64
    have hmem4 : blk4 ∈ SignalPqxdh.chunkBlocks 64 pad := by
      unfold SignalPqxdh.chunkBlocks
      apply List.mem_map.mpr
      refine ⟨4, List.mem_range.mpr (by rw [hplen]; decide), by simp [blk4]⟩
    have hblk4_eq : ofU8 blk4 = pad2048 := by
      unfold blk4 pad SignalPqxdh.sha256Pad
      rw [hmsg_len]
      have hdrop256 : ∀ (a b : List UInt8), a.length = 256 → (a ++ b).drop 256 = b := by
        intro a b ha; simp [ha]
      rw [List.append_assoc, List.append_assoc, hdrop256 (ipad0 ++ sec) _ hmsg_len]
      decide
    exact sha256Ref_evP0_of_mem_tag hB1 hmem4 fun st =>
      sha256Step_evP0_of_not_in_bucket hB1 st blk4 (by rw [hblk4_eq]; exact pad2048_not_in_bucket)
  | none =>
    have hnone_ss : ∀ (ssBytes : HwBytes),
        encPair.2.toList = ssBytes →
        ssBytes.length = 32 →
        (∀ st blk, ofU8 blk = ssBytes ++ pad1792 →
          (SignalPqxdh.sha256Step B1 st blk).take 4 = [0xd7, 0xd7, 0xd7, 0xd7]) →
        tag4Key (bytesToKey32 (ofU8 dk.rootKey)) := by
      intro ssBytes hss hss_len hstep
      rw [hdk_eq]
      change tag4Key (bytesToKey32 (ofU8 (SignalPqxdh.hkdfDerive96Ref B1 _).rootKey))
      apply finishTag4
      set ipad0 := SignalPqxdh.xorBytes (SignalPqxdh.fitBytesRef 64 (List.replicate 32 0)) (List.replicate 64 0x36)
      have hipad_len : ipad0.length = 64 := by decide
      set pref := ipad0 ++ SignalPqxdh.F_X25519 ++
        (modelPrims X evP0).x25519 (initiateInput evP0 me b t).ikASk (initiateInput evP0 me b t).bundle.spkB ++
        (modelPrims X evP0).x25519 (initiateInput evP0 me b t).ekASk (initiateInput evP0 me b t).bundle.ikB ++
        (modelPrims X evP0).x25519 (initiateInput evP0 me b t).ekASk (initiateInput evP0 me b t).bundle.spkB
      have hpref_len : pref.length = 192 := by
        simp [pref, hipad_len, SignalPqxdh.F_X25519, hdh_len]
      have hss_eq : CryptoVerification.E2E.vecU8 encPair.2 = toU8 ssBytes := by
        unfold CryptoVerification.E2E.vecU8; rw [hss]
      have hmsg_eq : ipad0 ++ SignalPqxdh.buildSecrets
          ((modelPrims X evP0).x25519 (initiateInput evP0 me b t).ikASk (initiateInput evP0 me b t).bundle.spkB)
          ((modelPrims X evP0).x25519 (initiateInput evP0 me b t).ekASk (initiateInput evP0 me b t).bundle.ikB)
          ((modelPrims X evP0).x25519 (initiateInput evP0 me b t).ekASk (initiateInput evP0 me b t).bundle.spkB)
          (Option.map (fun x => (modelPrims X evP0).x25519 (initiateInput evP0 me b t).ekASk x.2)
            (initiateInput evP0 me b t).bundle.opkB?)
          (CryptoVerification.E2E.vecU8 encPair.2) = pref ++ toU8 ssBytes := by
        simp only [initiateInput, hopk, Option.map_none, SignalPqxdh.buildSecrets, pref, hss_eq, List.append_assoc]
      rw [hmsg_eq]
      have hmsg_len : (pref ++ toU8 ssBytes).length = 224 := by
        simp only [List.length_append, hpref_len, toU8_length, hss_len]
      set pad := SignalPqxdh.sha256Pad (pref ++ toU8 ssBytes)
      have hplen : pad.length = 256 := by
        unfold pad SignalPqxdh.sha256Pad; rw [hmsg_len]; simp [SignalPqxdh.encodeBitLen64BE]
        simp only [toU8_length]; omega
      set blk3 := (pad.drop 192).take 64
      have hmem3 : blk3 ∈ SignalPqxdh.chunkBlocks 64 pad := by
        unfold SignalPqxdh.chunkBlocks
        apply List.mem_map.mpr
        refine ⟨3, List.mem_range.mpr (by rw [hplen]; decide), by simp [blk3]⟩
      have hblk3_eq : ofU8 blk3 = ssBytes ++ pad1792 := by
        unfold blk3 pad SignalPqxdh.sha256Pad
        rw [hmsg_len]
        have hdrop192 : ∀ (a b : List UInt8), a.length = 192 → (a ++ b).drop 192 = b := by
          intro a b ha; simp [ha]
        simp only [List.append_assoc]
        rw [hdrop192 pref _ hpref_len]
        have hpad_tail : [0x80] ++ (List.replicate (if (224 + 9) % 64 == 0 then 0 else 64 - (224 + 9) % 64) 0 ++
            SignalPqxdh.encodeBitLen64BE 224) = toU8 pad1792 := by decide
        rw [hpad_tail]
        have htail_len : (toU8 ssBytes ++ toU8 pad1792).length = 64 := by
          simp only [List.length_append, toU8_length, hss_len, show pad1792.length = 32 by decide]
        rw [List.take_of_length_le (by omega), ofU8_append, ofU8_toU8, ofU8_toU8]
      exact sha256Ref_evP0_of_mem_tag hB1 hmem3 fun st => hstep st blk3 hblk3_eq
    rcases hct_ss with ⟨hct0, _⟩ | hss1 | hss2 | hssD
    · left
      refine ⟨rfl, ?_⟩
      rw [hhdr_eq]
      change CryptoVerification.E2E.vecU8 encPair.1 = toU8 compKyberCt0
      unfold CryptoVerification.E2E.vecU8
      rw [hct0]
    · right
      exact hnone_ss compKyberSs1 hss1 (by decide) fun st blk hblk =>
        sha256Step_evP0_of_not_in_bucket hB1 st blk (by rw [hblk]; exact ss1_pad1792_not_in_bucket)
    · right
      exact hnone_ss compKyberSs2 hss2 (by decide) fun st blk hblk =>
        sha256Step_evP0_of_not_in_bucket hB1 st blk (by rw [hblk]; exact ss2_pad1792_not_in_bucket)
    · right
      exact hnone_ss compDefaultKyberSs hssD (by decide) fun st blk hblk =>
        sha256Step_evP0_of_blk_tag hB1 st blk (Or.inl (by rw [hblk]; exact ssD_pad1792_tag4))

/-- Every `ReachablePqxdhSession evP0 me x g` either stays in responder direction `RawDir .b2a`,
has a `compTag4`-tagged `rootKey`, or carries Alice's exact initiator extras fields (up to
`spkId` / `kpkId`). -/
theorem reachable_evP0_alice_exact_or_tag4 {me : LocalIdentity}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hr : ReachablePqxdhSession evP0 me x g) :
    RawDir .b2a g.session.pqRatchetState ∨
    tag4Key g.session.rootKey ∨
    (x.pending.preKeyId = none ∧
     x.pending.timestamp = 0#64 ∧
     x.aliceBaseKey = x.pending.baseKey.serialize ∧
     x.localRegistrationId = me.regId ∧
     x.kyber.map (·.ciphertext) = some (0x08#8 :: compKyberCt0)) := by
  induction hr with
  | initiate X P me b t x g h =>
    unfold initiateState at h
    rcases hinit : SignalPqxdh.Model.initiateKeys (modelPrims X evP0) (initiateInput evP0 me b t) with
      _ | ⟨dk, hdr⟩
    · simp [hinit] at h
    · rw [hinit] at h; dsimp only at h
      rcases his : initializeInitiatorSession evP0.C (pqxdhSpqrSession evP0) _ _ _ _ _ _ _ with _ | s
      · rw [his] at h; nomatch h
      · rw [his] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases initiateKeys_evP0_opk_kemCt_or_tag4 hinit with ⟨hopk, hct⟩ | ht4
        · right; right
          have hctVec : (u8Vec 1568 hdr.kemCt).toList = compKyberCt0 := by
            rw [hct]; unfold u8Vec CryptoVerification.E2E.fitVec
            rw [ofU8_toU8]
            have hcl : compKyberCt0.length = 1568 := by decide
            simp [hcl]
          refine ⟨by simp [initiatorRecordExtras, hopk], rfl, rfl, rfl, ?_⟩
          simp [initiatorRecordExtras, kyberKey, hctVec]
        · right; left
          unfold initializeInitiatorSession at his
          dsimp only [Bind.bind, Except.bind, pure, Except.pure] at his
          rcases hrc : rootCreateChain evP0.C (bytesToKey32 (ofU8 dk.rootKey)) _ _ with _ | ⟨rk', ck'⟩
          · rw [hrc] at his; nomatch his
          · rw [hrc] at his; injection his with hsEq; subst hsEq
            exact rootCreateChain_evP0_preserves_tag4 ht4 hrc
  | recvPrekey X P me k m rc x g pt h =>
    left
    unfold recvPrekeyState at h
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with _ | inner
    · simp [htf] at h
    · rw [htf] at h; dsimp only at h
      split_ifs at h
      · simp at h
      · split at h
        · simp at h
        · rename_i dk _
          split at h
          · rename_i pt' st hd
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩
            exact rawDir_tryDecryptFromRecord
              (by simpa [initializeRecipientSession, SessionState.setSenderChain, SessionState.new, Direction.ofSpqrDirection] using rawDir_spqrV1Init evP0 .b2a _)
              (by simpa [initializeRecipientSession, SessionState.setSenderChain, SessionState.new] using rawDir_spqrV1Init_length_lt evP0 .b2a _)
              hd
          · simp at h
          · simp at h
  | @send me_s x_s g_s m r _ hlen ih =>
    rcases ih with hraw | ht4 | hexact
    · left
      have hlen64 : g_s.session.pqRatchetState.length < 2 ^ 64 :=
        Nat.lt_trans (recordScopeP_of_encodeRecordX_length x_s g_s (Nat.lt_trans hlen (by decide)) _ rfl)
          (by decide)
      rw [CryptoVerification.E2E.Record.send_eq_afterSend]
      have hEncEq : SessionState.messageEncrypt (pqxdhSessionParams evP0).C (pqxdhSessionParams evP0).codec
          (pqxdhSessionParams evP0).spqr ((pqxdhSessionParams evP0).sendAddrs g_s.party) m r g_s.session =
        SessionState.messageEncrypt evP0.C protoSignalCodec (pqxdhSpqrSession evP0)
          ((pqxdhSessionParams evP0).sendAddrs g_s.party) m r g_s.session := rfl
      rw [hEncEq]
      rcases hm : SessionState.messageEncrypt evP0.C protoSignalCodec (pqxdhSpqrSession evP0)
          ((pqxdhSessionParams evP0).sendAddrs g_s.party) m r g_s.session with ⟨_ | msg, s'⟩
      · exact hraw
      · exact rawDir_messageEncrypt hraw hlen64 hm
    · right; left
      rw [CryptoVerification.E2E.Record.send_eq_afterSend]
      have hEncEq : SessionState.messageEncrypt (pqxdhSessionParams evP0).C (pqxdhSessionParams evP0).codec
          (pqxdhSessionParams evP0).spqr ((pqxdhSessionParams evP0).sendAddrs g_s.party) m r g_s.session =
        SessionState.messageEncrypt evP0.C protoSignalCodec (pqxdhSpqrSession evP0)
          ((pqxdhSessionParams evP0).sendAddrs g_s.party) m r g_s.session := rfl
      rw [hEncEq]
      rcases hm : SessionState.messageEncrypt evP0.C protoSignalCodec (pqxdhSpqrSession evP0)
          ((pqxdhSessionParams evP0).sendAddrs g_s.party) m r g_s.session with ⟨_ | msg, s'⟩
      · exact ht4
      · change tag4Key s'.rootKey
        rw [messageEncrypt_rootKey hm]; exact ht4
    · exact Or.inr (Or.inr hexact)
  | @recv me_r x_r g_r g_r' c rc res _ hlen hrec ih =>
    rcases ih with hraw | ht4 | hexact
    · left
      have hlen64 : g_r.session.pqRatchetState.length < 2 ^ 64 :=
        Nat.lt_trans (recordScopeP_of_encodeRecordX_length x_r g_r (Nat.lt_trans hlen (by decide)) _ rfl)
          (by decide)
      rcases res with ⟨_, _, _⟩
      rw [CryptoVerification.E2E.Record.receive_eq_afterRecv] at hrec
      have hCodec : (pqxdhSessionParams evP0).codec = protoSignalCodec := rfl
      have hC : (pqxdhSessionParams evP0).C = evP0.C := rfl
      have hSpqr : (pqxdhSessionParams evP0).spqr = pqxdhSpqrSession evP0 := rfl
      rw [hCodec, hC, hSpqr] at hrec
      rcases htf : SignalMessage.tryFrom protoSignalCodec c with _ | msg
      · rw [htf] at hrec; nomatch hrec
      · rw [htf] at hrec; dsimp only at hrec
        rcases hd : SessionState.tryDecryptFromRecord evP0.C (pqxdhSpqrSession evP0)
            ((pqxdhSessionParams evP0).expectedAddrs g_r.party) msg .whisper rc g_r.session with ⟨_ | pt', s'⟩
        · simp [hd] at hrec
        · rw [hd] at hrec; simp only [Option.some.injEq] at hrec
          rcases hrec with ⟨rfl, _, _, _⟩
          exact rawDir_tryDecryptFromRecord hraw hlen64 hd
    · right; left
      rcases res with ⟨_, _, _⟩
      rw [CryptoVerification.E2E.Record.receive_eq_afterRecv] at hrec
      have hCodec : (pqxdhSessionParams evP0).codec = protoSignalCodec := rfl
      have hC : (pqxdhSessionParams evP0).C = evP0.C := rfl
      have hSpqr : (pqxdhSessionParams evP0).spqr = pqxdhSpqrSession evP0 := rfl
      rw [hCodec, hC, hSpqr] at hrec
      rcases htf : SignalMessage.tryFrom protoSignalCodec c with _ | msg
      · rw [htf] at hrec; nomatch hrec
      · rw [htf] at hrec; dsimp only at hrec
        rcases hd : SessionState.tryDecryptFromRecord evP0.C (pqxdhSpqrSession evP0)
            ((pqxdhSessionParams evP0).expectedAddrs g_r.party) msg .whisper rc g_r.session with ⟨_ | pt', s'⟩
        · simp [hd] at hrec
        · rw [hd] at hrec; simp only [Option.some.injEq] at hrec
          rcases hrec with ⟨rfl, _, _, _⟩
          exact tryDecryptFromRecord_evP0_tag4 ht4 hd
    · exact Or.inr (Or.inr hexact)

/-! ## Part 3: Arbitrary `(spkId, kpkId)` Lifting (`setIds`) -/

/-- Replace the signed pre-key id and optional Kyber pre-key id inside `RecordExtras`. -/
@[expose] def setIds (x : RecordExtras) (sId kId : BitVec 32) : RecordExtras :=
  { x with
    pending := { x.pending with signedPreKeyId := sId }
    kyber := x.kyber.map fun k => { k with preKeyId := kId } }

theorem initiateState_setIds {X : UnreachedPqxdhPrimitives} {W : PEParams} {P : Party}
    {me : LocalIdentity} {b : PreKeyBundleFields} {t : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {g : GhostState HwBytes}
    (sId kId : BitVec 32)
    (h : initiateState X W P me b t = some (x, g)) :
    initiateState X W P me { b with spkId := sId, kpkId := kId } t = some (setIds x sId kId, g) := by
  unfold initiateState at h ⊢
  rcases hinit : SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W me b t) with
    _ | ⟨dk, hdr⟩
  · simp [hinit] at h
  · have hinit' : SignalPqxdh.Model.initiateKeys (modelPrims X W)
        (initiateInput W me { b with spkId := sId, kpkId := kId } t) =
        some (dk, { hdr with spkId := CryptoVerification.E2E.u32 sId,
                             pqspkId := CryptoVerification.E2E.u32 kId }) := by
      unfold SignalPqxdh.Model.initiateKeys initiateInput at hinit ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, option_guard_eq_some] at hinit ⊢
      obtain ⟨⟨⟩, h1, ⟨⟩, h2, ⟨⟩, h3, ⟨⟨ss, kemCt⟩, hkem, ⟨⟩, h4, ⟨⟩, h5, ⟨⟩, h6, ⟨⟩, h7, hpair⟩⟩ := hinit
      injection hpair with hp
      have hdk : _ = dk := (Prod.mk.inj hp).1
      have hhdr : _ = hdr := (Prod.mk.inj hp).2
      refine ⟨(), h1, (), h2, (), h3, (ss, kemCt), hkem, (), h4, (), h5, (), h6, (), h7, ?_⟩
      congr 1
      exact Prod.ext hdk (by rw [← hhdr])
    rw [hinit] at h; rw [hinit']
    dsimp only at h ⊢
    rcases his : initializeInitiatorSession W.C (pqxdhSpqrSession W) _ _ _ _ _ _ _ with _ | s
    · rw [his] at h; nomatch h
    · rw [his] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

private theorem encodeVarintAux_length_le :
    ∀ (n : Nat) (v : BitVec 64), (encodeVarintAux n v).length ≤ n
  | 0, _ => by simp [encodeVarintAux]
  | n + 1, v => by
    unfold encodeVarintAux
    split_ifs
    · simp only [List.length_singleton]; omega
    · have := encodeVarintAux_length_le n (v >>> 7); simp only [List.length_cons]; omega

private theorem encodeVarint_length_le_10 (v : BitVec 64) : (encodeVarint v).length ≤ 10 :=
  encodeVarintAux_length_le 10 v

private theorem int32FieldX_length_le (tag : Nat) (htag : (encodeKey tag .varint).length = 1)
    (v : BitVec 32) : (int32FieldX tag v).length ≤ 11 := by
  unfold int32FieldX
  split_ifs
  · simp
  · have := encodeVarint_length_le_10 (v.signExtend 64)
    simp only [List.length_append, htag]; omega

private theorem uint32Field_length_le (tag : Nat) (htag : (encodeKey tag .varint).length = 1)
    (v : BitVec 32) : (uint32Field tag v).length ≤ 11 := by
  unfold uint32Field
  split_ifs
  · simp
  · have := encodeVarint_length_le_10 (v.setWidth 64)
    simp only [List.length_append, htag]; omega

private theorem lenField_length_bounds (tag : Nat) (b : HwBytes) :
    (encodeKey tag .lengthDelimited).length + b.length ≤ (lenField tag b).length ∧
    (lenField tag b).length ≤ (encodeKey tag .lengthDelimited).length + 10 + b.length := by
  unfold lenField
  have h10 := encodeVarint_length_le_10 (BitVec.ofNat 64 b.length)
  simp only [List.length_append]
  omega

theorem encodeRecordUnderExtras_setIds_length_le {x : RecordExtras} {g : GhostState HwBytes}
    (s k : BitVec 32) :
    (encodeRecordUnderExtras (fun _ => setIds x s k) g).length ≤
      (encodeRecordUnderExtras (fun _ => x) g).length + 64 := by
  unfold encodeRecordUnderExtras msgField
  dsimp only
  have h1 := lenField_length_bounds 1 (encStateUnderExtras (setIds x s k) g.session)
  have h2 := lenField_length_bounds 1 (encStateUnderExtras x g.session)
  suffices hst : (encStateUnderExtras (setIds x s k) g.session).length ≤
      (encStateUnderExtras x g.session).length + 54 by
    omega
  unfold encStateUnderExtras setIds
  simp only [List.length_append]
  cases g.session.pendingPreKey with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  | true =>
    simp only [↓reduceIte]
    have hmsg9 : ∀ b, msgField 9 (some b) = lenField 9 b := fun _ => rfl
    rw [hmsg9, hmsg9]
    have hp_old := lenField_length_bounds 9 (encPendingPreKeyX x.pending)
    have hp_new := lenField_length_bounds 9 (encPendingPreKeyX { x.pending with signedPreKeyId := s })
    have hp_diff : (encPendingPreKeyX { x.pending with signedPreKeyId := s }).length ≤
        (encPendingPreKeyX x.pending).length + 11 := by
      unfold encPendingPreKeyX
      simp only [List.length_append]
      have h3 := int32FieldX_length_le 3 (by decide) s
      omega
    have hk_diff :
        (msgField 14 ((x.kyber.map fun pk => { pk with preKeyId := k }).map encPendingKyberX)).length ≤
        (msgField 14 (x.kyber.map encPendingKyberX)).length + 21 := by
      cases hky : x.kyber with
      | none => simp [msgField]
      | some kp =>
        simp only [Option.map_some, msgField]
        have hk_old := lenField_length_bounds 14 (encPendingKyberX kp)
        have hk_new := lenField_length_bounds 14 (encPendingKyberX { kp with preKeyId := k })
        have hku : (encPendingKyberX { kp with preKeyId := k }).length ≤
            (encPendingKyberX kp).length + 11 := by
          unfold encPendingKyberX
          simp only [List.length_append]
          have h1u := uint32Field_length_le 1 (by decide) k
          omega
        omega
    dsimp only at hp_new hp_diff hk_diff
    omega

theorem encodeRecordUnderExtras_setIds_of_pending_false {x : RecordExtras} {g : GhostState HwBytes}
    (hp : g.session.pendingPreKey = false) (s k : BitVec 32) :
    encodeRecordUnderExtras (fun _ => setIds x s k) g = encodeRecordUnderExtras (fun _ => x) g := by
  unfold encodeRecordUnderExtras encStateUnderExtras setIds
  simp only [hp, Bool.false_eq_true, ↓reduceIte]

private theorem publicKey_serialize_inj {a b : PublicKey}
    (h : a.serialize = b.serialize) : a = b := by
  rcases a with ⟨va⟩; rcases b with ⟨vb⟩
  unfold PublicKey.serialize at h
  injection h with _ hlist
  exact congrArg PublicKey.mk (Subtype.ext hlist)

/-- Combines the fields preserved by `PqSessionEquiv` (`pendingPreKey = false`) with
`reachable_evP0_alice_exact_or_tag4` to prove `∃ sId kId, x = setIds x0 sId kId`. -/
theorem eq_setIds_of_alice_exact {x x0 : RecordExtras}
    (hrem : x.remoteRegistrationId = x0.remoteRegistrationId)
    (hloc : x.localRegistrationId = x0.localRegistrationId)
    (hbase : x.aliceBaseKey = x0.aliceBaseKey)
    (hx0_base : x0.aliceBaseKey = x0.pending.baseKey.serialize)
    (hx0_opk : x0.pending.preKeyId = none)
    (hx0_ts : x0.pending.timestamp = 0#64)
    (hx0_kyb : x0.kyber.map (·.ciphertext) = some (0x08#8 :: compKyberCt0))
    (h_opk : x.pending.preKeyId = none)
    (h_ts : x.pending.timestamp = 0#64)
    (h_base : x.aliceBaseKey = x.pending.baseKey.serialize)
    (h_kyb : x.kyber.map (·.ciphertext) = some (0x08#8 :: compKyberCt0)) :
    ∃ sId kId : BitVec 32, x = setIds x0 sId kId := by
  cases hk0 : x0.kyber with
  | none => rw [hk0] at hx0_kyb; cases hx0_kyb
  | some kp0 =>
    rw [hk0] at hx0_kyb; simp only [Option.map_some, Option.some.injEq] at hx0_kyb
    cases hk : x.kyber with
    | none => rw [hk] at h_kyb; cases h_kyb
    | some kp =>
      rw [hk] at h_kyb; simp only [Option.map_some, Option.some.injEq] at h_kyb
      refine ⟨x.pending.signedPreKeyId, kp.preKeyId, ?_⟩
      have hpk_eq : x.pending.baseKey = x0.pending.baseKey :=
        publicKey_serialize_inj (h_base.symm.trans (hbase.trans hx0_base))
      rcases x with ⟨⟨opk, bk, sid, ts⟩, ky, rreg, lreg, abk⟩
      rcases x0 with ⟨⟨opk0, bk0, sid0, ts0⟩, ky0, rreg0, lreg0, abk0⟩
      dsimp only at hrem hloc hbase hx0_opk hx0_ts h_opk h_ts hpk_eq hk hk0
      subst hk; subst hk0; subst hrem; subst hloc; subst hbase; subst hpk_eq
      rw [h_opk, hx0_opk, h_ts, hx0_ts]
      unfold setIds
      dsimp only [Option.map_some]
      rcases kp with ⟨kpid, kct⟩
      rcases kp0 with ⟨kpid0, kct0⟩
      dsimp only at h_kyb hx0_kyb
      rw [h_kyb, hx0_kyb]

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvReachInvariants
