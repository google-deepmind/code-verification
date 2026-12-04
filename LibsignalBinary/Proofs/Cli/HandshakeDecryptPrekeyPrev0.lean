/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ProtoCodecRoundTrip

/-!
# Canonical `SessionStructure` Encoders, Budgets, & Varint Helpers (`Cli.HandshakeDecryptPrekeyPrev0`)

Defines the canonical `prost` 0.14.4 protobuf encoders (`encodeMessageKey`, `encodeChainKey`,
`encodeChainRaw`, `encodeSessionStructure`) aligned with `CryptoVerification.LibsignalSpqrV1.encodeVarint`
and `Protocol.SessionEncode1`, archive-session boundedness and heap-budget models, fast-cascade
`BitVec` lemmas, and `handshakeDecodeVarintSomeSpec` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec SepProp Dfrac ptsTo)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap)
open CryptoVerification.LibsignalProtoCodec (
  encodeVarint encodeVarintAux decodeVarint decodeVarint_encodeVarint
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoMessageKeyData ProtoChainKeyData ProtoChainData
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliProtocolModelOps rawVecGrowOnePhys rawVecGrowOneSlots
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)

/-! ## 1. `encodeVarint` Bridges & Canonical Protobuf Storage Encoders -/

private theorem setWidth8_or_128_eq (v : BitVec 64) :
    (BitVec.setWidth 8 v &&& 127#8 ||| 128#8) = (BitVec.setWidth 8 v ||| 128#8) := by
  ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem spqr_encodeVarintAux_eq :
    ∀ (fuel : Nat) (v : BitVec 64),
      1 ≤ fuel → v.toNat < 2 ^ (7 * fuel) →
      CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel v = encodeVarintAux fuel v
  | 0, _, h1, _ => by omega
  | 1, v, _, hv => by
    have hlt : v.toNat < 0x80 := by simpa using hv
    have hlt_bv : v < 0x80#64 := BitVec.lt_def.mpr hlt
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux encodeVarintAux
    simp [hlt, hlt_bv]
  | fuel + 2, v, _, hv => by
    conv => lhs; unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux
    conv => rhs; unfold encodeVarintAux
    have hlt_iff : (v < 0x80#64) ↔ v.toNat < 0x80 := BitVec.lt_def
    by_cases hlt : v.toNat < 0x80
    · simp [hlt, hlt_iff.mpr hlt]
    · have hnot : ¬ (v < 0x80#64) := fun h => hlt (hlt_iff.mp h)
      have hv' : (v >>> 7).toNat < 2 ^ (7 * (fuel + 1)) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        refine (Nat.div_lt_iff_lt_mul (by decide)).mpr ?_
        have hpow : 2 ^ (7 * (fuel + 2)) = 2 ^ (7 * (fuel + 1)) * 2 ^ 7 := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        omega
      simp [hlt, hnot, setWidth8_or_128_eq, spqr_encodeVarintAux_eq (fuel + 1) (v >>> 7) (by omega) hv']

theorem spqr_encodeVarint_eq (v : BitVec 64) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v = encodeVarint v :=
  spqr_encodeVarintAux_eq 10 v (by decide) (by have := v.isLt; omega)

private theorem encodeVarintAux_len_bounds :
    ∀ (fuel : Nat) (v : BitVec 64),
      1 ≤ fuel → 1 ≤ (encodeVarintAux fuel v).length ∧ (encodeVarintAux fuel v).length ≤ fuel
  | 0, _, h => by omega
  | 1, v, _ => by
    dsimp only [encodeVarintAux]
    by_cases h : v.toNat < 0x80 <;> simp [h]
  | fuel + 2, v, _ => by
    conv => arg 1; arg 2; arg 1; unfold encodeVarintAux
    conv => arg 2; arg 1; unfold encodeVarintAux
    by_cases h : v.toNat < 0x80
    · simp [h]
    · obtain ⟨h1, h2⟩ := encodeVarintAux_len_bounds (fuel + 1) (v >>> 7) (by omega)
      simp [h]; omega

theorem encodeVarint_length_bounds (v : BitVec 64) :
    1 ≤ (encodeVarint v).length ∧ (encodeVarint v).length ≤ 10 :=
  encodeVarintAux_len_bounds 10 v (by decide)

theorem encodeVarint_of_lt_128 {v : BitVec 64} (h : v.toNat < 128) :
    encodeVarint v = [v.setWidth 8] := by
  unfold encodeVarint encodeVarintAux
  simp [show v.toNat < 0x80 from h]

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

@[expose] def encodeMessageKey (mk : ProtoMessageKeyData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 mk.index ++
  encodeProto3Bytes 0x12#8 mk.cipherKey ++
  encodeProto3Bytes 0x1a#8 mk.macKey ++
  encodeProto3Bytes 0x22#8 mk.iv ++
  encodeProto3Bytes 0x2a#8 mk.seed

@[expose] def encodeChainKey (ck : ProtoChainKeyData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 ck.index ++
  encodeProto3Bytes 0x12#8 ck.key

@[expose] def encodeOptChainKey : Option ProtoChainKeyData → List (BitVec 8)
  | none => []
  | some ck => encodeDelimited 0x1a#8 (encodeChainKey ck)

@[expose] def encodeMessageKeyList : List ProtoMessageKeyData → List (BitVec 8)
  | [] => []
  | mk :: mks => encodeDelimited 0x22#8 (encodeMessageKey mk) ++ encodeMessageKeyList mks

@[expose] def encodeChainRaw (ch : ProtoChainData) : List (BitVec 8) :=
  encodeProto3Bytes 0x0a#8 ch.senderRatchetKey ++
  encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate ++
  encodeOptChainKey ch.chainKey ++
  encodeMessageKeyList ch.messageKeys

@[expose] def encodeOptChain : Option ProtoChainData → List (BitVec 8)
  | none => []
  | some ch => encodeDelimited 0x32#8 (encodeChainRaw ch)

@[expose] def encodeChainList : List ProtoChainData → List (BitVec 8)
  | [] => []
  | ch :: chs => encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ encodeChainList chs

@[expose] def encodePendingPreKey (p : ProtoPendingPreKeyData) : List (BitVec 8) :=
  encodeOptU32 0x08#8 p.preKeyId ++
  encodeProto3Bytes 0x12#8 p.baseKey ++
  encodeProto3I32 0x18#8 p.signedPreKeyId ++
  encodeProto3U64 0x20#8 p.timestamp

@[expose] def encodeOptPendingPreKey : Option ProtoPendingPreKeyData → List (BitVec 8)
  | none => []
  | some p => encodeDelimited 0x4a#8 (encodePendingPreKey p)

@[expose] def encodePendingKyber (p : ProtoPendingKyberData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 p.preKeyId ++
  encodeProto3Bytes 0x12#8 p.ciphertext

@[expose] def encodeOptPendingKyber : Option ProtoPendingKyberData → List (BitVec 8)
  | none => []
  | some p => encodeDelimited 0x72#8 (encodePendingKyber p)

/-- Canonical `SessionStructure::encode_raw` (`tags 1..7, 9..11, 13..15`), matching
`Protocol.SessionEncode1.encodeSessionStructure` identically via `spqr_encodeVarint_eq`. -/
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

theorem encodeSessionStructure_ne_nil_of_ver_ne_zero {sd : ProtoSessionData}
    (h : sd.sessionVersion ≠ 0#32) :
    encodeSessionStructure sd ≠ [] := by
  unfold encodeSessionStructure encodeProto3U32
  simp [h]

theorem decodeVarint_tag_byte {b : BitVec 8} (h : b.toNat < 128) (rest : List (BitVec 8)) :
    decodeVarint (b :: rest) = some (b.zeroExtend 64, rest) := by
  have hze : (b.zeroExtend 64).toNat < 128 := by
    rw [BitVec.toNat_setWidth_of_le (by decide)]; exact h
  have henc := encodeVarint_of_lt_128 hze
  have htr : (b.zeroExtend 64).setWidth 8 = b := by ext i hi; simp
  rw [htr] at henc
  have hrt := decodeVarint_encodeVarint (b.zeroExtend 64) rest
  rw [henc] at hrt
  exact hrt

/-! ## 2. Exact Decode Heap Budgets & Archived-Session Boundedness -/

@[expose] def bytesMergeFreshPhys (len : Nat) : Nat :=
  mallocPhysCost len + mallocPhysCost (rawVecGrowCap 0 len)

@[expose] def bytesMergeFreshSlots (len : Nat) : Nat :=
  mallocSlotsCost len + mallocSlotsCost (rawVecGrowCap 0 len)

@[expose] def proto3BytesDecodePhys (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else bytesMergeFreshPhys bs.length

@[expose] def proto3BytesDecodeSlots (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else bytesMergeFreshSlots bs.length

@[expose] def small64BytesDecodePhys (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else 4424

@[expose] def small64BytesDecodeSlots (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else 4

@[expose] def messageKeyDecodePhys (mk : ProtoMessageKeyData) : Nat :=
  small64BytesDecodePhys mk.cipherKey + small64BytesDecodePhys mk.macKey +
  small64BytesDecodePhys mk.iv + small64BytesDecodePhys mk.seed

@[expose] def messageKeyDecodeSlots (mk : ProtoMessageKeyData) : Nat :=
  small64BytesDecodeSlots mk.cipherKey + small64BytesDecodeSlots mk.macKey +
  small64BytesDecodeSlots mk.iv + small64BytesDecodeSlots mk.seed

@[expose] def messageKeyListDecodePhys : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => messageKeyDecodePhys mk + messageKeyListDecodePhys mks

@[expose] def messageKeyListDecodeSlots : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => messageKeyDecodeSlots mk + messageKeyListDecodeSlots mks

@[expose] def optChainKeyDecodePhys : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => small64BytesDecodePhys ck.key

@[expose] def optChainKeyDecodeSlots : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => small64BytesDecodeSlots ck.key

@[expose] def mkNextCap (len cap : Nat) : Nat :=
  if len < cap then cap else max 4 (2 * cap)

@[expose] def mkPushGrowPhys (len cap : Nat) : Nat :=
  if len < cap then 0 else rawVecGrowOnePhys 104 cap

@[expose] def mkPushGrowSlots (len cap : Nat) : Nat :=
  if len < cap then 0 else rawVecGrowOneSlots 104 cap

@[expose] def mkEndCap : Nat → Nat → Nat → Nat
  | 0, _, cap => cap
  | n + 1, len, cap => mkEndCap n (len + 1) (mkNextCap len cap)

@[expose] def mkListGrowPhys : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, len, cap => mkPushGrowPhys len cap + mkListGrowPhys n (len + 1) (mkNextCap len cap)

@[expose] def mkListGrowSlots : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, len, cap => mkPushGrowSlots len cap + mkListGrowSlots n (len + 1) (mkNextCap len cap)

@[expose] def chainInnerDecodePhys (ch : ProtoChainData) : Nat :=
  small64BytesDecodePhys ch.senderRatchetKey +
  small64BytesDecodePhys ch.senderRatchetKeyPrivate +
  optChainKeyDecodePhys ch.chainKey +
  messageKeyListDecodePhys ch.messageKeys +
  mkListGrowPhys ch.messageKeys.length 0 0

@[expose] def chainInnerDecodeSlots (ch : ProtoChainData) : Nat :=
  small64BytesDecodeSlots ch.senderRatchetKey +
  small64BytesDecodeSlots ch.senderRatchetKeyPrivate +
  optChainKeyDecodeSlots ch.chainKey +
  messageKeyListDecodeSlots ch.messageKeys +
  mkListGrowSlots ch.messageKeys.length 0 0

@[expose] def chainDecodePhys (_pops : CliProtocolModelOps) (ch : ProtoChainData) : Nat :=
  256000 + chainInnerDecodePhys ch

@[expose] def chainDecodeSlots (_pops : CliProtocolModelOps) (ch : ProtoChainData) : Nat :=
  124 + chainInnerDecodeSlots ch

@[expose] def optChainDecodePhys (pops : CliProtocolModelOps) : Option ProtoChainData → Nat
  | none => 0
  | some ch => chainDecodePhys pops ch

@[expose] def optChainDecodeSlots (pops : CliProtocolModelOps) : Option ProtoChainData → Nat
  | none => 0
  | some ch => chainDecodeSlots pops ch

@[expose] def chainListDecodePhys (pops : CliProtocolModelOps) : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => chainDecodePhys pops ch + chainListDecodePhys pops chs

@[expose] def chainListDecodeSlots (pops : CliProtocolModelOps) : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => chainDecodeSlots pops ch + chainListDecodeSlots pops chs

@[expose] def sessionDecodePhys (pops : CliProtocolModelOps) (sd : ProtoSessionData) : Nat :=
  mallocPhysCost 72 +
  proto3BytesDecodePhys sd.localIdentityPublic +
  proto3BytesDecodePhys sd.remoteIdentityPublic +
  proto3BytesDecodePhys sd.rootKey +
  optChainDecodePhys pops sd.senderChain +
  chainListDecodePhys pops sd.receiverChains +
  sd.receiverChains.length * pops.callPhys +
  proto3BytesDecodePhys sd.aliceBaseKey +
  proto3BytesDecodePhys sd.pqRatchetState

@[expose] def sessionDecodeSlots (pops : CliProtocolModelOps) (sd : ProtoSessionData) : Nat :=
  mallocSlotsCost 72 +
  proto3BytesDecodeSlots sd.localIdentityPublic +
  proto3BytesDecodeSlots sd.remoteIdentityPublic +
  proto3BytesDecodeSlots sd.rootKey +
  optChainDecodeSlots pops sd.senderChain +
  chainListDecodeSlots pops sd.receiverChains +
  sd.receiverChains.length * pops.callSlots +
  proto3BytesDecodeSlots sd.aliceBaseKey +
  proto3BytesDecodeSlots sd.pqRatchetState

/-- Per-chain field-length boundedness for `DeserPoolHeap` `Chain::merge` (`≤ 64`-byte `bytes`
fields and `≤ 2,000` generator-only `MessageKey`s with 32-byte seeds). -/
@[expose] def ProtoChainSmall64Bounded (ch : ProtoChainData) : Prop :=
  ch.senderRatchetKey.length ≤ 64 ∧
  ch.senderRatchetKeyPrivate.length ≤ 64 ∧
  (∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64) ∧
  ch.messageKeys.length ≤ 2000 ∧
  ∀ mk ∈ ch.messageKeys,
    mk.cipherKey = [] ∧ mk.macKey = [] ∧ mk.iv = [] ∧ mk.seed.length ≤ 64

/-- Boundedness of an archived `SessionStructure` in `RecordStructure.previous_sessions`
(`SessionRecord::promote_state` clears `pendingPreKey` and `pendingKyberPreKey`). -/
@[expose] def SessionStructureArchiveBounded (sd : ProtoSessionData) : Prop :=
  sd.pendingPreKey = none ∧
  sd.pendingKyberPreKey = none ∧
  sd.localIdentityPublic.length ≤ 64 ∧
  sd.remoteIdentityPublic.length ≤ 64 ∧
  sd.rootKey.length ≤ 64 ∧
  sd.aliceBaseKey.length ≤ 64 ∧
  sd.pqRatchetState.length ≤ 300000 ∧
  sd.receiverChains.length ≤ 5 ∧
  (∀ ch, sd.senderChain = some ch → ProtoChainSmall64Bounded ch ∧ ch.messageKeys = []) ∧
  (∀ ch ∈ sd.receiverChains, ProtoChainSmall64Bounded ch) ∧
  (encodeSessionStructure sd).length ≤ 2 ^ 21

private theorem mkGrow_fit :
    ∀ n len cap, len + n ≤ cap →
      mkEndCap n len cap = cap ∧ mkListGrowPhys n len cap = 0 ∧ mkListGrowSlots n len cap = 0
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, len, cap, h => by
    have hlt : len < cap := by omega
    obtain ⟨he, hp, hs⟩ := mkGrow_fit n (len + 1) cap (by omega)
    simp [mkEndCap, mkListGrowPhys, mkListGrowSlots, mkPushGrowPhys, mkPushGrowSlots, mkNextCap,
      hlt, he, hp, hs]

private theorem mkGrow_split :
    ∀ a b len cap,
      mkEndCap (a + b) len cap = mkEndCap b (len + a) (mkEndCap a len cap) ∧
      mkListGrowPhys (a + b) len cap =
        mkListGrowPhys a len cap + mkListGrowPhys b (len + a) (mkEndCap a len cap) ∧
      mkListGrowSlots (a + b) len cap =
        mkListGrowSlots a len cap + mkListGrowSlots b (len + a) (mkEndCap a len cap)
  | 0, b, len, cap => by simp [mkEndCap, mkListGrowPhys, mkListGrowSlots]
  | a + 1, b, len, cap => by
    rw [Nat.succ_add a b]
    obtain ⟨he, hp, hs⟩ := mkGrow_split a b (len + 1) (mkNextCap len cap)
    rw [show len + 1 + a = len + (a + 1) by omega] at he hp hs
    simp only [mkEndCap, mkListGrowPhys, mkListGrowSlots, he, hp, hs, Nat.add_assoc]
    exact ⟨trivial, trivial, trivial⟩

private theorem mkGrow_double {cap : Nat} (hc4 : 4 ≤ cap) :
    mkEndCap cap cap cap = 2 * cap ∧
    mkListGrowPhys cap cap cap = rawVecGrowOnePhys 104 cap ∧
    mkListGrowSlots cap cap cap = rawVecGrowOneSlots 104 cap := by
  cases cap with
  | zero => omega
  | succ k =>
    have hnc : mkNextCap (k + 1) (k + 1) = 2 * (k + 1) := by
      simp [mkNextCap, Nat.max_eq_right (by omega : 4 ≤ 2 * (k + 1))]
    obtain ⟨he, hp, hs⟩ := mkGrow_fit k (k + 2) (2 * (k + 1)) (by omega)
    simp [mkEndCap, mkListGrowPhys, mkListGrowSlots, mkPushGrowPhys, mkPushGrowSlots,
      hnc, he, hp, hs]

private theorem mkListGrow_mono :
    ∀ {n m : Nat} (len cap : Nat), n ≤ m →
      mkListGrowPhys n len cap ≤ mkListGrowPhys m len cap ∧
      mkListGrowSlots n len cap ≤ mkListGrowSlots m len cap
  | 0, _, _, _, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | n + 1, 0, _, _, h => nomatch h
  | n + 1, m + 1, len, cap, h => by
    obtain ⟨hp, hs⟩ := mkListGrow_mono (len + 1) (mkNextCap len cap) (Nat.le_of_succ_le_succ h)
    exact ⟨Nat.add_le_add_left hp _, Nat.add_le_add_left hs _⟩

private theorem mkListGrow_2048_le :
    mkListGrowPhys 2048 0 0 ≤ 10000000 ∧ mkListGrowSlots 2048 0 0 ≤ 360 := by
  have h0 : mkEndCap 4 0 0 = 4 ∧ mkListGrowPhys 4 0 0 = rawVecGrowOnePhys 104 0 ∧
      mkListGrowSlots 4 0 0 = rawVecGrowOneSlots 104 0 := by decide
  have step : ∀ {c : Nat}, 4 ≤ c → mkEndCap c 0 0 = c →
      mkEndCap (2 * c) 0 0 = 2 * c ∧
      mkListGrowPhys (2 * c) 0 0 = mkListGrowPhys c 0 0 + rawVecGrowOnePhys 104 c ∧
      mkListGrowSlots (2 * c) 0 0 = mkListGrowSlots c 0 0 + rawVecGrowOneSlots 104 c := by
    intro c hc4 he
    obtain ⟨se, sp, ss⟩ := mkGrow_split c c 0 0
    obtain ⟨de, dp, ds⟩ := mkGrow_double hc4
    rw [show 2 * c = c + c by omega, se, sp, ss, Nat.zero_add, he, de, dp, ds]
    exact ⟨by omega, rfl, rfl⟩
  obtain ⟨e8, p8, s8⟩ := step (c := 4) (by decide) h0.1
  obtain ⟨e16, p16, s16⟩ := step (c := 8) (by decide) e8
  obtain ⟨e32, p32, s32⟩ := step (c := 16) (by decide) e16
  obtain ⟨e64, p64, s64⟩ := step (c := 32) (by decide) e32
  obtain ⟨e128, p128, s128⟩ := step (c := 64) (by decide) e64
  obtain ⟨e256, p256, s256⟩ := step (c := 128) (by decide) e128
  obtain ⟨e512, p512, s512⟩ := step (c := 256) (by decide) e256
  obtain ⟨e1024, p1024, s1024⟩ := step (c := 512) (by decide) e512
  obtain ⟨_, p2048, s2048⟩ := step (c := 1024) (by decide) e1024
  rw [p2048, p1024, p512, p256, p128, p64, p32, p16, p8, h0.2.1,
      s2048, s1024, s512, s256, s128, s64, s32, s16, s8, h0.2.2]
  decide

private theorem mallocPhys_slots_le_300k {r : Nat} (hr : r ≤ 300000) :
    mallocPhysCost r ≤ 1081344 ∧ mallocSlotsCost r ≤ 32 := by
  refine ⟨?_, by unfold mallocSlotsCost; split <;> omega⟩
  unfold mallocPhysCost
  by_cases hlt : r < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.min_le_left _ _
  · simp only [hlt, ↓reduceIte]; unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

private theorem proto3Bytes_le_300k {bs : List (BitVec 8)} (h : bs.length ≤ 300000) :
    proto3BytesDecodePhys bs ≤ 2162688 ∧ proto3BytesDecodeSlots bs ≤ 64 := by
  unfold proto3BytesDecodePhys proto3BytesDecodeSlots
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · unfold bytesMergeFreshPhys bytesMergeFreshSlots
    have hcap : rawVecGrowCap 0 bs.length ≤ 300000 := by
      unfold rawVecGrowCap VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
      simp only [Nat.max_def]; split <;> split <;> omega
    obtain ⟨p1, s1⟩ := mallocPhys_slots_le_300k h
    obtain ⟨p2, s2⟩ := mallocPhys_slots_le_300k hcap
    exact ⟨by omega, by omega⟩

private theorem messageKeyListDecode_bounds :
    ∀ {mks : List ProtoMessageKeyData},
      (∀ mk ∈ mks, mk.cipherKey = [] ∧ mk.macKey = [] ∧ mk.iv = [] ∧ mk.seed.length ≤ 64) →
      messageKeyListDecodePhys mks ≤ 4424 * mks.length ∧
      messageKeyListDecodeSlots mks ≤ 4 * mks.length
  | [], _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | mk :: mks, h => by
    obtain ⟨hc, hm, hi, _⟩ := h mk (List.mem_cons_self ..)
    obtain ⟨ihp, ihs⟩ := messageKeyListDecode_bounds fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hmkp : messageKeyDecodePhys mk ≤ 4424 := by
      unfold messageKeyDecodePhys small64BytesDecodePhys; rw [hc, hm, hi]; dsimp; split <;> omega
    have hmks : messageKeyDecodeSlots mk ≤ 4 := by
      unfold messageKeyDecodeSlots small64BytesDecodeSlots; rw [hc, hm, hi]; dsimp; split <;> omega
    simp only [messageKeyListDecodePhys, messageKeyListDecodeSlots, List.length_cons]
    exact ⟨by omega, by omega⟩

private theorem chainDecode_bounds (pops : CliProtocolModelOps) {ch : ProtoChainData}
    (h : ProtoChainSmall64Bounded ch) :
    chainDecodePhys pops ch ≤ 19200000 ∧ chainDecodeSlots pops ch ≤ 8496 := by
  rcases h with ⟨_, _, _, hlen, hmks⟩
  obtain ⟨mp, ms⟩ := messageKeyListDecode_bounds hmks
  obtain ⟨gp, gs⟩ := mkListGrow_mono 0 0 (Nat.le_trans hlen (by decide : 2000 ≤ 2048))
  obtain ⟨gp2, gs2⟩ := mkListGrow_2048_le
  have hs64 : ∀ bs, small64BytesDecodePhys bs ≤ 4424 ∧ small64BytesDecodeSlots bs ≤ 4 := fun bs => by
    unfold small64BytesDecodePhys small64BytesDecodeSlots; split <;> exact ⟨by omega, by omega⟩
  have hck : optChainKeyDecodePhys ch.chainKey ≤ 4424 ∧ optChainKeyDecodeSlots ch.chainKey ≤ 4 := by
    cases ch.chainKey with | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩ | some ck => exact hs64 ck.key
  obtain ⟨p1, s1⟩ := hs64 ch.senderRatchetKey
  obtain ⟨p2, s2⟩ := hs64 ch.senderRatchetKeyPrivate
  unfold chainDecodePhys chainDecodeSlots chainInnerDecodePhys chainInnerDecodeSlots
  exact ⟨by omega, by omega⟩

theorem sessionDecode_bounds_of_archiveBounded (pops : CliProtocolModelOps) {sd : ProtoSessionData}
    (h : SessionStructureArchiveBounded sd) :
    sessionDecodePhys pops sd ≤ 108000000 + 5 * pops.callPhys ∧
    sessionDecodeSlots pops sd ≤ 43800 + 5 * pops.callSlots := by
  rcases h with ⟨_, _, hl1, hl2, hl3, hl4, hpq, hrc5, hsc, hrcs, _⟩
  obtain ⟨b1p, b1s⟩ := proto3Bytes_le_300k (Nat.le_trans hl1 (by decide))
  obtain ⟨b2p, b2s⟩ := proto3Bytes_le_300k (Nat.le_trans hl2 (by decide))
  obtain ⟨b3p, b3s⟩ := proto3Bytes_le_300k (Nat.le_trans hl3 (by decide))
  obtain ⟨b4p, b4s⟩ := proto3Bytes_le_300k (Nat.le_trans hl4 (by decide))
  obtain ⟨bpqp, bpqs⟩ := proto3Bytes_le_300k hpq
  have h72 : mallocPhysCost 72 ≤ 135168 ∧ mallocSlotsCost 72 ≤ 32 := by decide
  have hsc_b : optChainDecodePhys pops sd.senderChain ≤ 270000 ∧
      optChainDecodeSlots pops sd.senderChain ≤ 136 := by
    cases hsc0 : sd.senderChain with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some ch =>
      obtain ⟨_, hnil⟩ := hsc ch hsc0
      have hs64 : ∀ bs, small64BytesDecodePhys bs ≤ 4424 ∧ small64BytesDecodeSlots bs ≤ 4 := fun bs => by
        unfold small64BytesDecodePhys small64BytesDecodeSlots; split <;> exact ⟨by omega, by omega⟩
      have hck : optChainKeyDecodePhys ch.chainKey ≤ 4424 ∧ optChainKeyDecodeSlots ch.chainKey ≤ 4 := by
        cases ch.chainKey with | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩ | some ck => exact hs64 ck.key
      obtain ⟨p1, s1⟩ := hs64 ch.senderRatchetKey
      obtain ⟨p2, s2⟩ := hs64 ch.senderRatchetKeyPrivate
      dsimp only [optChainDecodePhys, optChainDecodeSlots, chainDecodePhys, chainDecodeSlots,
        chainInnerDecodePhys, chainInnerDecodeSlots]
      rw [hnil]; dsimp only [messageKeyListDecodePhys, messageKeyListDecodeSlots, List.length_nil,
        mkListGrowPhys, mkListGrowSlots]
      exact ⟨by omega, by omega⟩
  have hrc_b : ∀ {cs : List ProtoChainData}, (∀ c ∈ cs, ProtoChainSmall64Bounded c) →
      chainListDecodePhys pops cs ≤ 19200000 * cs.length ∧
      chainListDecodeSlots pops cs ≤ 8496 * cs.length := by
    intro cs; induction cs with
    | nil => intro _; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | cons c rest ih =>
      intro hc
      obtain ⟨cp, cs0⟩ := chainDecode_bounds pops (hc c (List.mem_cons_self ..))
      obtain ⟨rp, rs⟩ := ih fun x hx => hc x (List.mem_cons_of_mem _ hx)
      simp only [chainListDecodePhys, chainListDecodeSlots, List.length_cons]
      exact ⟨by omega, by omega⟩
  obtain ⟨rcp, rcs0⟩ := hrc_b hrcs
  have hmul_p : sd.receiverChains.length * pops.callPhys ≤ 5 * pops.callPhys :=
    Nat.mul_le_mul_right _ hrc5
  have hmul_s : sd.receiverChains.length * pops.callSlots ≤ 5 * pops.callSlots :=
    Nat.mul_le_mul_right _ hrc5
  unfold sessionDecodePhys sessionDecodeSlots
  exact ⟨by omega, by omega⟩

/-! ## 3. `handshakeDecodeVarintSomeSpec` -/

/-- `AbiSpec` for `handshakeDecodeVarintAtom` on inputs where `decodeVarint bs = some (val, bs')`
(0 heap cost; requires `mallocPhysCost 72` / `mallocSlotsCost 72` slack for `decode_varint_slow`'s `errPre`). -/
@[expose] def handshakeDecodeVarintSomeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs bs' : List (BitVec 8)) (val : BitVec 64) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 160 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = bufPtrPtr ∧ decodeVarint bs = some (val, bs') ∧ bs.length < 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail

@[simp] theorem handshakeDecodeVarintSomeSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs bs' : List (BitVec 8)) (val : BitVec 64) (pa sa : Nat) :
    (handshakeDecodeVarintSomeSpec m bufPtrPtr slicePtr dataPtr dq bs bs' val pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem handshakeDecodeVarintSomeSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs bs' : List (BitVec 8)) (val : BitVec 64) (pa sa : Nat) :
    (handshakeDecodeVarintSomeSpec m bufPtrPtr slicePtr dataPtr dq bs bs' val pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
