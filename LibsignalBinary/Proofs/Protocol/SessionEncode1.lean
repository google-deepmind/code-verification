/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Pure Protobuf Storage Encoders & `VecU8CapOwn` Helpers (`Protocol.SessionEncode1`)

Defines the pure `prost` 0.14.4 protobuf encoders (`encodeMessageKey`, `encodeChainKey`,
`encodeChainRaw`, `encodeChainField`, `encodePendingPreKey`, `encodePendingKyber`,
`encodeSessionStructure`, `encodeRecordStructure`, `sessEnc`), proves exact byte-length bridges to
`CodecsEncodedLen1`, defines `OptPendingPreKeyU32Own` / `SessionStructureU32Own` (`rustc 1.98.1`
32-bit `Option<u32>` discriminant at `PendingPreKey + 24`), and proves reusable `VecU8CapOwn`
single-byte push and `memcpy` append lemmas for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  sepConj_assoc sepConj_comm emp_sepConj sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeVarintAux)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own
  ProtoMessageKeyData ProtoChainKeyData ProtoChainData
  ProtoPendingPreKeyData OptPendingPreKeyOwn
  ProtoPendingKyberData OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
  VecProtoChainOwn OptProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds varintLen_eq_encodeVarint_length
  u32Proto3FieldLen i32Proto3FieldLen u64Proto3FieldLen bytesProto3FieldLen
  optU32FieldLen nestedMsgFieldLen protoMessageKeyEncodedLen
)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (uninit_split_at)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)

/-! ## 1. `Proto.encodeVarint` ↔ `varintLen` Exact Length Bridge -/

private theorem trunc8_and_7f_of_lt {v : BitVec 64} (h : v < 0x80#64) :
    (v &&& 0x7f#64).truncate 8 = v.truncate 8 := by
  have hv : v.toNat < 2 ^ 7 := by rw [BitVec.lt_def] at h; exact h
  ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow hv

private theorem trunc8_or_80_eq (v : BitVec 64) :
    (v.truncate 8 ||| 0x80#8) = (0x80#8 ||| (v &&& 0x7f#64).truncate 8) := by
  ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem encodeVarintAux_eq_loop :
    ∀ (fuel : Nat) (v : BitVec 64),
      1 ≤ fuel → v.toNat < 2 ^ (7 * fuel) →
      encodeVarintAux fuel v = encodeVarintLoop fuel v
  | 0, _, h1, _ => by omega
  | 1, v, _, hv => by
    have hlt : v < 0x80#64 := by rw [BitVec.lt_def]; simpa using hv
    simp [encodeVarintAux, encodeVarintLoop, hlt, trunc8_and_7f_of_lt hlt]
  | fuel + 2, v, _, hv => by
    unfold encodeVarintAux encodeVarintLoop
    dsimp only
    by_cases hlt : v < 0x80#64
    · simp [hlt, trunc8_and_7f_of_lt hlt]
    · simp only [hlt, ↓reduceIte, trunc8_or_80_eq]
      congr 1
      apply encodeVarintAux_eq_loop (fuel + 1) (v >>> 7) (by omega)
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        have hpow : 2 ^ (7 * (fuel + 2)) = 2 ^ (7 * (fuel + 1)) * 2 ^ 7 := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        omega)

private theorem encodeVarintAux_10_eq_loop (v : BitVec 64) :
    encodeVarintAux 10 v = encodeVarintLoop 10 v :=
  encodeVarintAux_eq_loop 10 v (by decide) (by have := v.isLt; omega)

theorem proto_encodeVarint_eq_wire (v : BitVec 64) :
    encodeVarint v = CryptoVerification.LibsignalSpqrV1.encodeVarint v [] := by
  unfold encodeVarint CryptoVerification.LibsignalSpqrV1.encodeVarint
    CryptoVerification.LibsignalSpqrV1.encode_varint MAX_VARINT_BYTES_LEN
  rw [List.nil_append]
  exact encodeVarintAux_10_eq_loop v

@[simp] theorem encodeVarint_length (v : BitVec 64) :
    (encodeVarint v).length = varintLen v := by
  rw [proto_encodeVarint_eq_wire, ← varintLen_eq_encodeVarint_length]

theorem encodeVarint_length_bounds (v : BitVec 64) :
    1 ≤ (encodeVarint v).length ∧ (encodeVarint v).length ≤ 10 := by
  rw [encodeVarint_length]; exact varintLen_bounds v

/-! ## 2. Pure Protobuf Field & Storage Message Encoders -/

@[expose] def encodeProto3U32 (tagByte : BitVec 8) (v : BitVec 32) : List (BitVec 8) :=
  if v = 0#32 then [] else [tagByte] ++ encodeVarint (v.zeroExtend 64)

@[expose] def encodeProto3I32 (tagByte : BitVec 8) (v : BitVec 32) : List (BitVec 8) :=
  if v = 0#32 then [] else [tagByte] ++ encodeVarint (v.signExtend 64)

@[expose] def encodeProto3U64 (tagByte : BitVec 8) (v : BitVec 64) : List (BitVec 8) :=
  if v = 0#64 then [] else [tagByte] ++ encodeVarint v

@[expose] def encodeProto3Bytes (tagByte : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) :=
  if bs.length = 0 then []
  else [tagByte] ++ encodeVarint (BitVec.ofNat 64 bs.length) ++ bs

@[expose] def encodeOptU32 (tagByte : BitVec 8) : Option (BitVec 32) → List (BitVec 8)
  | none => []
  | some v => [tagByte] ++ encodeVarint (v.zeroExtend 64)

@[expose] def encodeDelimited (tagByte : BitVec 8) (body : List (BitVec 8)) : List (BitVec 8) :=
  [tagByte] ++ encodeVarint (BitVec.ofNat 64 body.length) ++ body

@[simp] theorem encodeProto3U32_length (tagByte : BitVec 8) (v : BitVec 32) :
    (encodeProto3U32 tagByte v).length = u32Proto3FieldLen v := by
  unfold encodeProto3U32 u32Proto3FieldLen
  split
  · simp
  · simp; omega

@[simp] theorem encodeProto3I32_length (tagByte : BitVec 8) (v : BitVec 32) :
    (encodeProto3I32 tagByte v).length = i32Proto3FieldLen v := by
  unfold encodeProto3I32 i32Proto3FieldLen
  split
  · simp
  · simp; omega

@[simp] theorem encodeProto3U64_length (tagByte : BitVec 8) (v : BitVec 64) :
    (encodeProto3U64 tagByte v).length = u64Proto3FieldLen v := by
  unfold encodeProto3U64 u64Proto3FieldLen
  split
  · simp
  · simp; omega

@[simp] theorem encodeProto3Bytes_length (tagByte : BitVec 8) (bs : List (BitVec 8)) :
    (encodeProto3Bytes tagByte bs).length = bytesProto3FieldLen bs.length := by
  unfold encodeProto3Bytes bytesProto3FieldLen
  split
  · simp
  · simp; omega

@[simp] theorem encodeOptU32_length (tagByte : BitVec 8) (opt : Option (BitVec 32)) :
    (encodeOptU32 tagByte opt).length = optU32FieldLen opt := by
  cases opt with
  | none => simp [encodeOptU32, optU32FieldLen]
  | some v => simp [encodeOptU32, optU32FieldLen]; omega

@[simp] theorem encodeDelimited_length (tagByte : BitVec 8) (body : List (BitVec 8)) :
    (encodeDelimited tagByte body).length = nestedMsgFieldLen body.length := by
  simp [encodeDelimited, nestedMsgFieldLen]; omega

/-- Pure `chain::MessageKey` body encoding (`tags 1..5`). -/
@[expose] def encodeMessageKey (mk : ProtoMessageKeyData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 mk.index ++
  encodeProto3Bytes 0x12#8 mk.cipherKey ++
  encodeProto3Bytes 0x1a#8 mk.macKey ++
  encodeProto3Bytes 0x22#8 mk.iv ++
  encodeProto3Bytes 0x2a#8 mk.seed

@[simp] theorem encodeMessageKey_length (mk : ProtoMessageKeyData) :
    (encodeMessageKey mk).length = protoMessageKeyEncodedLen mk := by
  simp [encodeMessageKey, protoMessageKeyEncodedLen, Nat.add_assoc]

/-- Pure `chain::ChainKey` body encoding (`tags 1..2`). -/
@[expose] def encodeChainKey (ck : ProtoChainKeyData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 ck.index ++
  encodeProto3Bytes 0x12#8 ck.key

@[expose] def encodeOptChainKey : Option ProtoChainKeyData → List (BitVec 8)
  | none => []
  | some ck => encodeDelimited 0x1a#8 (encodeChainKey ck)

@[expose] def encodeMessageKeyList : List ProtoMessageKeyData → List (BitVec 8)
  | [] => []
  | mk :: mks => encodeDelimited 0x22#8 (encodeMessageKey mk) ++ encodeMessageKeyList mks

/-- Pure `session_structure::Chain` body encoding (`tags 1..4`). -/
@[expose] def encodeChainRaw (ch : ProtoChainData) : List (BitVec 8) :=
  encodeProto3Bytes 0x0a#8 ch.senderRatchetKey ++
  encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate ++
  encodeOptChainKey ch.chainKey ++
  encodeMessageKeyList ch.messageKeys

/-- Pure `prost::encoding::message::encode::<Chain, Vec<u8>>(tag, ch)` (`P034`). -/
@[expose] def encodeChainField (tag : BitVec 32) (ch : ProtoChainData) : List (BitVec 8) :=
  encodeVarint (((tag <<< 3) ||| 2#32).zeroExtend 64) ++
  encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length) ++
  encodeChainRaw ch

@[expose] def encodeOptChain : Option ProtoChainData → List (BitVec 8)
  | none => []
  | some ch => encodeDelimited 0x32#8 (encodeChainRaw ch)

@[expose] def encodeChainList : List ProtoChainData → List (BitVec 8)
  | [] => []
  | ch :: chs => encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ encodeChainList chs

theorem encodeChainField_6 (ch : ProtoChainData) :
    encodeChainField 6#32 ch = encodeDelimited 0x32#8 (encodeChainRaw ch) := rfl

theorem encodeChainField_7 (ch : ProtoChainData) :
    encodeChainField 7#32 ch = encodeDelimited 0x3a#8 (encodeChainRaw ch) := rfl

/-- Pure `PendingPreKey` body encoding (`tags 1..4`). -/
@[expose] def encodePendingPreKey (p : ProtoPendingPreKeyData) : List (BitVec 8) :=
  encodeOptU32 0x08#8 p.preKeyId ++
  encodeProto3Bytes 0x12#8 p.baseKey ++
  encodeProto3I32 0x18#8 p.signedPreKeyId ++
  encodeProto3U64 0x20#8 p.timestamp

@[expose] def encodeOptPendingPreKey : Option ProtoPendingPreKeyData → List (BitVec 8)
  | none => []
  | some p => encodeDelimited 0x4a#8 (encodePendingPreKey p)

/-- Pure `PendingKyberPreKey` body encoding (`tags 1..2`). -/
@[expose] def encodePendingKyber (p : ProtoPendingKyberData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 p.preKeyId ++
  encodeProto3Bytes 0x12#8 p.ciphertext

@[expose] def encodeOptPendingKyber : Option ProtoPendingKyberData → List (BitVec 8)
  | none => []
  | some p => encodeDelimited 0x72#8 (encodePendingKyber p)

/-- Pure `SessionStructure::encode_raw` (`P030`, `tags 1..7, 9..11, 13..15`). -/
@[expose] def encodeSessionStructure (sd : ProtoSessionData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 sd.sessionVersion ++
  encodeProto3Bytes 0x12#8 sd.localIdentityPublic ++
  encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic ++
  encodeProto3Bytes 0x22#8 sd.rootKey ++
  encodeProto3U32 0x28#8 sd.previousCounter ++
  encodeOptChain sd.senderChain ++
  encodeChainList sd.receiverChains ++
  encodeOptPendingPreKey sd.pendingPreKey ++
  encodeProto3U32 0x50#8 sd.remoteRegistrationId ++
  encodeProto3U32 0x58#8 sd.localRegistrationId ++
  encodeProto3Bytes 0x6a#8 sd.aliceBaseKey ++
  encodeOptPendingKyber sd.pendingKyberPreKey ++
  encodeProto3Bytes 0x7a#8 sd.pqRatchetState

@[expose] def encodePrevSessions : List (List (BitVec 8)) → List (BitVec 8)
  | [] => []
  | bs :: rest => encodeDelimited 0x12#8 bs ++ encodePrevSessions rest

/-- Pure `RecordStructure` protobuf encoding (`current_session` tag 1 + `previous_sessions` tag 2). -/
@[expose] def encodeRecordStructure (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : List (BitVec 8) :=
  (match curr with
   | none => []
   | some sd => encodeDelimited 0x0a#8 (encodeSessionStructure sd)) ++
  encodePrevSessions prev

/-- Concrete `sessEnc` pure model for `SessionRecord::serialize` (`P060`). -/
@[expose] def sessEnc (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Option (List (BitVec 8)) :=
  some (encodeRecordStructure prev curr)

/-! ## 3. `OptPendingPreKeyU32Own` & `SessionStructureU32Own` (`rustc 1.98.1` `u32` `Option<u32>` Tag) -/

/-- Alias for `DefsLayout.OptPendingPreKeyOwn` (`u32` `Option<u32>` discriminant at `+24`). -/
abbrev OptPendingPreKeyU32Own := OptPendingPreKeyOwn

/-- Alias for `DefsLayout.SessionStructureOwn` (`u32` `Option<u32>` discriminant in `pendingPreKey`). -/
abbrev SessionStructureU32Own := SessionStructureOwn

theorem optPendingPreKeyU32Own_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ProtoPendingPreKeyData) :
    OptPendingPreKeyU32Own block ptr dq opt ⊢ OptPendingPreKeyOwn block ptr dq opt :=
  Entails.rfl

theorem sessionStructureU32Own_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionStructureU32Own block ptr dq sd ⊢ SessionStructureOwn block ptr dq sd :=
  Entails.rfl

theorem sessionStructureOwn_none_eq_u32 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (_hnone : sd.pendingPreKey = none) :
    SessionStructureOwn block ptr dq sd = SessionStructureU32Own block ptr dq sd :=
  rfl

/-! ## 4. Reusable `VecU8CapOwn` Capacity, Byte-Push, & `memcpy` Step Lemmas -/

theorem bv64_eq_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
  refine ⟨fun h heq => h (heq ▸ rfl), fun hne heq => hne ?_⟩
  have ht := congrArg BitVec.toNat heq
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht

theorem cap_ne_len_of_lt {len cap : Nat} (hle : len + 1 ≤ cap) (hc : cap < 2 ^ 64) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = false :=
  (bv64_eq_iff_nat hc (by omega)).mpr (by omega)

theorem cap_sub_len_not_lt {used n cap : Nat} (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 n) := by
  rw [BitVec.lt_def]
  have hu : (BitVec.ofNat 64 used).toNat = used := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc' : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle_bv : BitVec.ofNat 64 used ≤ BitVec.ofNat 64 cap := by
    rw [BitVec.le_def, hu, hc']; omega
  rw [BitVec.toNat_sub_of_le hle_bv, hc', hu, hn]
  omega

theorem n_le_cap_sub_len {used n cap : Nat} (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) :
    BitVec.ofNat 64 n ≤ BitVec.ofNat 64 cap - BitVec.ofNat 64 used := by
  rw [BitVec.le_def]
  have hu : (BitVec.ofNat 64 used).toNat = used := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc' : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle_bv : BitVec.ofNat 64 used ≤ BitVec.ofNat 64 cap := by
    rw [BitVec.le_def, hu, hc']; omega
  rw [BitVec.toNat_sub_of_le hle_bv, hc', hu, hn]
  omega

theorem vecU8CapOwn_pure (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      VecU8CapOwn vecPtr bufPtr cap bs := by
  unfold VecU8CapOwn
  refine pure_sepConj_elim_left fun hp => ?_
  exact pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)

theorem vecU8CapOwn_open_push1 (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + 1 ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) := by
  unfold VecU8CapOwn
  refine pure_sepConj_elim_left fun ⟨hv, _, _, h63, hne, hb⟩ => ?_
  rw [uninit_split_at bufPtr bs.length 1 cap hle hb]
  refine pure_sepConj_intro_left ⟨hv, h63, hne, hb⟩ ?_
  sep_perm

theorem vecU8CapOwn_close_push1 (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (b : BitVec 8)
    (hv : vecPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length + 1 ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hb : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full [b] ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ [b]) := by
  unfold VecU8CapOwn
  have happ : (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full [b]) =
      ptsTo bufPtr .full (bs ++ [b]) := by
    exact (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := [b])
      (by simp; omega)).symm
  have hlen : (bs ++ [b]).length = bs.length + 1 := by simp
  rw [hlen, pure_eq_emp ⟨hv, hle, by omega, h63, hne, hb⟩, emp_sepConj, ← happ]
  sep_perm

theorem vecU8CapOwn_open_copy (vecPtr bufPtr : BitVec 64) (cap n : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + n ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n)) := by
  unfold VecU8CapOwn
  refine pure_sepConj_elim_left fun ⟨hv, _, _, h63, hne, hb⟩ => ?_
  rw [uninit_split_at bufPtr bs.length n cap hle hb]
  refine pure_sepConj_intro_left ⟨hv, h63, hne, hb⟩ ?_
  sep_perm

theorem vecU8CapOwn_close_copy (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs src : List (BitVec 8))
    (hv : vecPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length + src.length ≤ cap)
    (hpos : 0 < cap) (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hb : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + src.length)) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full src ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + src.length)) (cap - (bs.length + src.length))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ src) := by
  unfold VecU8CapOwn
  have happ : (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full src) =
      ptsTo bufPtr .full (bs ++ src) := by
    exact (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := src)
      (by simp; omega)).symm
  have hlen : (bs ++ src).length = bs.length + src.length := by simp
  rw [hlen, pure_eq_emp ⟨hv, hle, hpos, h63, hne, hb⟩, emp_sepConj, ← happ]
  sep_perm

end LibsignalBinary.Proofs.Protocol.SessionEncode1
