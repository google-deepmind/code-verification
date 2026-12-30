/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import

/-!
# `Chain::merge` & `SessionStructure::merge_field` Pure Models & Cost Functions (`Protocol.SessionMerge1a`)

Defines the pure `prost` 0.14.4 protobuf merge models (`mergeMessageKeyField`,
`mergeChainKeyField`, `mergeChainField`, `mergeChain`, `mergePendingPreKeyField`,
`mergePendingKyberField`, `mergeSessionStructureField`, `decodeSessionStructureAt`), exact recursive
heap cost functions, and generic suffix / fuel-stationarity lemmas for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge1a

open VerifiedLibraries.Mallocng.Pure (
  mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarintAux decodeVarint decodeKey skipBytes skipScalar skipField skipGroup
  mergeBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoMessageKeyData ProtoChainKeyData ProtoChainData
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  mergeVarintField bytesMergeStepPhys
)

/-! ## 1. Pure Default Values & Protobuf Submessage / Field Merge Models -/

/-- Upper bound (`2 ^ 26 = 64 MiB`, `32 × FILE_CAP`) keeping all `104 * newCap` and `2 * len`
allocations strictly inside `MAX_MALLOC_REQ` (`20 GiB`). -/
@[expose] def PROTO_LEN_CAP : Nat := 67108864

@[expose] def emptyMessageKey : ProtoMessageKeyData :=
  { cipherKey := [], macKey := [], iv := [], seed := [], index := 0#32 }

@[expose] def emptyChainKey : ProtoChainKeyData :=
  { key := [], index := 0#32 }

@[expose] def emptyChain : ProtoChainData :=
  { senderRatchetKey := [], senderRatchetKeyPrivate := [], messageKeys := [], chainKey := none }

@[expose] def emptyPendingPreKey : ProtoPendingPreKeyData :=
  { baseKey := [], preKeyId := none, timestamp := 0#64, signedPreKeyId := 0#32 }

@[expose] def emptyPendingKyber : ProtoPendingKyberData :=
  { ciphertext := [], preKeyId := 0#32 }

@[expose] def emptySessionData : ProtoSessionData :=
  { localIdentityPublic := [], remoteIdentityPublic := [], rootKey := [],
    receiverChains := [], aliceBaseKey := [], pqRatchetState := [],
    senderChain := none, pendingPreKey := none, pendingKyberPreKey := none,
    sessionVersion := 0#32, previousCounter := 0#32,
    remoteRegistrationId := 0#32, localRegistrationId := 0#32 }

@[expose] def mergeInt32 (wt : WireType) (bs : List (BitVec 8)) :
    Option (BitVec 32 × List (BitVec 8)) :=
  (mergeVarintField wt bs).map fun (v, r) => (v.truncate 32, r)

@[expose] def mergeUint64 (wt : WireType) (bs : List (BitVec 8)) :
    Option (BitVec 64 × List (BitVec 8)) :=
  mergeVarintField wt bs

@[expose] def skipUnknownAt (depth tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  skipField (2 * bs.length + 2) depth tag wt bs

/-- Prost's `targetRem` field-decode loop (`while buf.remaining() > target_rem`): succeeds iff
`buf.remaining() == target_rem` upon termination, returning `InvalidDelimiter` (`none`) if an
inner field overran `target_rem`. At `targetRem = 0` this is top-level `Message::merge`. -/
@[expose] def decodeSubmessageLoop {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (targetRem : Nat) : Nat → S → List (BitVec 8) → Option (S × List (BitVec 8))
  | 0, _, _ => none
  | fuel + 1, st, bs =>
    if bs.length ≤ targetRem then
      if bs.length = targetRem then some (st, bs) else none
    else
      match decodeKey bs with
      | none => none
      | some ((tag, wt), bs1) =>
        match mergeField st tag wt bs1 with
        | none => none
        | some (st', bs2) => decodeSubmessageLoop mergeField targetRem fuel st' bs2

/-- Prost's `encoding::message::merge(wire_type, msg, buf, ctx)`: checks `LengthDelimited`, decodes
`subLen`, checks `subLen ≤ bs1.length`, and runs `decodeSubmessageLoop` down to
`targetRem = bs1.length - subLen.toNat`. -/
@[expose] def mergeLengthDelimited {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (wt : WireType) (init : S) (bs : List (BitVec 8)) : Option (S × List (BitVec 8)) :=
  if wt == .lengthDelimited then
    match decodeVarint bs with
    | none => none
    | some (subLen, bs1) =>
      if bs1.length < subLen.toNat then none
      else decodeSubmessageLoop mergeField (bs1.length - subLen.toNat) (bs1.length + 1) init bs1
  else none

@[expose] def mergeMessageKeyField (depth : Nat) (mk : ProtoMessageKeyData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option (ProtoMessageKeyData × List (BitVec 8)) :=
  match tag with
  | 1 => (mergeInt32 wt bs).map fun (v, r) => ({ mk with index := v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ mk with cipherKey := v }, r)
  | 3 => (mergeBytes wt bs).map fun (v, r) => ({ mk with macKey := v }, r)
  | 4 => (mergeBytes wt bs).map fun (v, r) => ({ mk with iv := v }, r)
  | 5 => (mergeBytes wt bs).map fun (v, r) => ({ mk with seed := v }, r)
  | _ => (skipUnknownAt depth tag wt bs).map fun r => (mk, r)

@[expose] def mergeChainKeyField (depth : Nat) (ck : ProtoChainKeyData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option (ProtoChainKeyData × List (BitVec 8)) :=
  match tag with
  | 1 => (mergeInt32 wt bs).map fun (v, r) => ({ ck with index := v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ ck with key := v }, r)
  | _ => (skipUnknownAt depth tag wt bs).map fun r => (ck, r)

@[expose] def mergeChainField (depth : Nat) (ch : ProtoChainData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option (ProtoChainData × List (BitVec 8)) :=
  match tag with
  | 1 => (mergeBytes wt bs).map fun (v, r) => ({ ch with senderRatchetKey := v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ ch with senderRatchetKeyPrivate := v }, r)
  | 3 =>
    (mergeLengthDelimited (mergeChainKeyField (depth - 2)) wt
      (ch.chainKey.getD emptyChainKey) bs).map fun (ck', r) =>
      ({ ch with chainKey := some ck' }, r)
  | 4 =>
    (mergeLengthDelimited (mergeMessageKeyField (depth - 2)) wt emptyMessageKey bs).map
      fun (mk', r) => ({ ch with messageKeys := ch.messageKeys ++ [mk'] }, r)
  | _ => (skipUnknownAt (depth - 1) tag wt bs).map fun r => (ch, r)

@[expose] def mergeChain (depth : Nat) (wt : WireType) (ch : ProtoChainData)
    (bs : List (BitVec 8)) : Option (ProtoChainData × List (BitVec 8)) :=
  mergeLengthDelimited (mergeChainField depth) wt ch bs

@[expose] def mergePendingPreKeyField (depth : Nat) (p : ProtoPendingPreKeyData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option (ProtoPendingPreKeyData × List (BitVec 8)) :=
  match tag with
  | 1 => (mergeInt32 wt bs).map fun (v, r) => ({ p with preKeyId := some v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ p with baseKey := v }, r)
  | 3 => (mergeInt32 wt bs).map fun (v, r) => ({ p with signedPreKeyId := v }, r)
  | 4 => (mergeUint64 wt bs).map fun (v, r) => ({ p with timestamp := v }, r)
  | _ => (skipUnknownAt depth tag wt bs).map fun r => (p, r)

@[expose] def mergePendingKyberField (depth : Nat) (p : ProtoPendingKyberData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option (ProtoPendingKyberData × List (BitVec 8)) :=
  match tag with
  | 1 => (mergeInt32 wt bs).map fun (v, r) => ({ p with preKeyId := v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ p with ciphertext := v }, r)
  | _ => (skipUnknownAt depth tag wt bs).map fun r => (p, r)

@[expose] def mergeSessionStructureField (depth : Nat) (sd : ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option (ProtoSessionData × List (BitVec 8)) :=
  match tag with
  | 1 => (mergeInt32 wt bs).map fun (v, r) => ({ sd with sessionVersion := v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ sd with localIdentityPublic := v }, r)
  | 3 => (mergeBytes wt bs).map fun (v, r) => ({ sd with remoteIdentityPublic := v }, r)
  | 4 => (mergeBytes wt bs).map fun (v, r) => ({ sd with rootKey := v }, r)
  | 5 => (mergeInt32 wt bs).map fun (v, r) => ({ sd with previousCounter := v }, r)
  | 6 =>
    (mergeChain depth wt (sd.senderChain.getD emptyChain) bs).map fun (ch', r) =>
      ({ sd with senderChain := some ch' }, r)
  | 7 =>
    (mergeChain depth wt emptyChain bs).map fun (ch', r) =>
      ({ sd with receiverChains := sd.receiverChains ++ [ch'] }, r)
  | 9 =>
    (mergeLengthDelimited (mergePendingPreKeyField (depth - 1)) wt
      (sd.pendingPreKey.getD emptyPendingPreKey) bs).map fun (p', r) =>
      ({ sd with pendingPreKey := some p' }, r)
  | 10 => (mergeInt32 wt bs).map fun (v, r) => ({ sd with remoteRegistrationId := v }, r)
  | 11 => (mergeInt32 wt bs).map fun (v, r) => ({ sd with localRegistrationId := v }, r)
  | 13 => (mergeBytes wt bs).map fun (v, r) => ({ sd with aliceBaseKey := v }, r)
  | 14 =>
    (mergeLengthDelimited (mergePendingKyberField (depth - 1)) wt
      (sd.pendingKyberPreKey.getD emptyPendingKyber) bs).map fun (p', r) =>
      ({ sd with pendingKyberPreKey := some p' }, r)
  | 15 => (mergeBytes wt bs).map fun (v, r) => ({ sd with pqRatchetState := v }, r)
  | _ => (skipUnknownAt depth tag wt bs).map fun r => (sd, r)

@[expose] def decodeSessionStructureAt (depth : Nat) (bs : List (BitVec 8)) :
    Option ProtoSessionData :=
  (decodeSubmessageLoop (mergeSessionStructureField depth) 0 (bs.length + 1) emptySessionData bs).map
    Prod.fst

/-! ## 2. Exact Recursive Heap Cost Functions -/

@[expose] def varintErrPhys : Nat := mallocPhysCost 72 + mallocPhysCost 128
@[expose] def varintErrSlots : Nat := mallocSlotsCost 72 + mallocSlotsCost 128

@[expose] def bytesFieldPhys (n : Nat) : Nat :=
  2 * bytesMergeStepPhys (Nat.max 72 (2 * n)) + varintErrPhys

@[expose] def bytesFieldSlots : Nat := 72 + varintErrSlots

@[expose] def grow104Phys (curLen : Nat) : Nat :=
  reallocPhysCost (104 * Nat.max 4 (2 * curLen)) + varintErrPhys

@[expose] def grow104Slots (curLen : Nat) : Nat :=
  reallocSlotsCost (104 * Nat.max 4 (2 * curLen)) + varintErrSlots

@[expose] def submessageLoopPhys {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fieldPhys : S → Nat → WireType → List (BitVec 8) → Nat)
    (targetRem : Nat) : Nat → S → List (BitVec 8) → Nat
  | 0, _, _ => varintErrPhys
  | fuel + 1, st, bs =>
    if bs.length ≤ targetRem then
      if bs.length = targetRem then 0 else varintErrPhys
    else
      match decodeKey bs with
      | none => varintErrPhys
      | some ((tag, wt), bs1) =>
        varintErrPhys + fieldPhys st tag wt bs1 +
          match mergeField st tag wt bs1 with
          | none => 0
          | some (st', bs2) => submessageLoopPhys mergeField fieldPhys targetRem fuel st' bs2

@[expose] def submessageLoopSlots {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fieldSlots : S → Nat → WireType → List (BitVec 8) → Nat)
    (targetRem : Nat) : Nat → S → List (BitVec 8) → Nat
  | 0, _, _ => varintErrSlots
  | fuel + 1, st, bs =>
    if bs.length ≤ targetRem then
      if bs.length = targetRem then 0 else varintErrSlots
    else
      match decodeKey bs with
      | none => varintErrSlots
      | some ((tag, wt), bs1) =>
        varintErrSlots + fieldSlots st tag wt bs1 +
          match mergeField st tag wt bs1 with
          | none => 0
          | some (st', bs2) => submessageLoopSlots mergeField fieldSlots targetRem fuel st' bs2

@[expose] def lengthDelimitedPhys {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fieldPhys : S → Nat → WireType → List (BitVec 8) → Nat)
    (wt : WireType) (init : S) (bs : List (BitVec 8)) : Nat :=
  varintErrPhys +
    if wt == .lengthDelimited then
      match decodeVarint bs with
      | none => 0
      | some (subLen, bs1) =>
        if bs1.length < subLen.toNat then 0
        else submessageLoopPhys mergeField fieldPhys (bs1.length - subLen.toNat) (bs1.length + 1) init bs1
    else 0

@[expose] def lengthDelimitedSlots {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fieldSlots : S → Nat → WireType → List (BitVec 8) → Nat)
    (wt : WireType) (init : S) (bs : List (BitVec 8)) : Nat :=
  varintErrSlots +
    if wt == .lengthDelimited then
      match decodeVarint bs with
      | none => 0
      | some (subLen, bs1) =>
        if bs1.length < subLen.toNat then 0
        else
          submessageLoopSlots mergeField fieldSlots (bs1.length - subLen.toNat)
            (bs1.length + 1) init bs1
    else 0

@[expose] def mkFieldPhys (_mk : ProtoMessageKeyData) (tag : Nat) (_wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 | 3 | 4 | 5 => bytesFieldPhys bs.length
  | _ => varintErrPhys

@[expose] def mkFieldSlots (_mk : ProtoMessageKeyData) (tag : Nat) (_wt : WireType)
    (_bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 | 3 | 4 | 5 => bytesFieldSlots
  | _ => varintErrSlots

@[expose] def ckFieldPhys (_ck : ProtoChainKeyData) (tag : Nat) (_wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 => bytesFieldPhys bs.length
  | _ => varintErrPhys

@[expose] def ckFieldSlots (_ck : ProtoChainKeyData) (tag : Nat) (_wt : WireType)
    (_bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 => bytesFieldSlots
  | _ => varintErrSlots

@[expose] def chainFieldPhys (depth : Nat) (ch : ProtoChainData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 | 2 => bytesFieldPhys bs.length
  | 3 =>
    lengthDelimitedPhys (mergeChainKeyField (depth - 2)) ckFieldPhys wt
      (ch.chainKey.getD emptyChainKey) bs
  | 4 =>
    lengthDelimitedPhys (mergeMessageKeyField (depth - 2)) mkFieldPhys wt emptyMessageKey bs +
      grow104Phys ch.messageKeys.length
  | _ => varintErrPhys

@[expose] def chainFieldSlots (depth : Nat) (ch : ProtoChainData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 | 2 => bytesFieldSlots
  | 3 =>
    lengthDelimitedSlots (mergeChainKeyField (depth - 2)) ckFieldSlots wt
      (ch.chainKey.getD emptyChainKey) bs
  | 4 =>
    lengthDelimitedSlots (mergeMessageKeyField (depth - 2)) mkFieldSlots wt
      emptyMessageKey bs + grow104Slots ch.messageKeys.length
  | _ => varintErrSlots

@[expose] def chainMergePhys (depth : Nat) (wt : WireType) (ch : ProtoChainData)
    (bs : List (BitVec 8)) : Nat :=
  lengthDelimitedPhys (mergeChainField depth) (chainFieldPhys depth) wt ch bs

@[expose] def chainMergeSlots (depth : Nat) (wt : WireType) (ch : ProtoChainData)
    (bs : List (BitVec 8)) : Nat :=
  lengthDelimitedSlots (mergeChainField depth) (chainFieldSlots depth) wt ch bs

@[expose] def ppkFieldPhys (_p : ProtoPendingPreKeyData) (tag : Nat) (_wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 => bytesFieldPhys bs.length
  | _ => varintErrPhys

@[expose] def ppkFieldSlots (_p : ProtoPendingPreKeyData) (tag : Nat) (_wt : WireType)
    (_bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 => bytesFieldSlots
  | _ => varintErrSlots

@[expose] def pkbFieldPhys (_p : ProtoPendingKyberData) (tag : Nat) (_wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 => bytesFieldPhys bs.length
  | _ => varintErrPhys

@[expose] def pkbFieldSlots (_p : ProtoPendingKyberData) (tag : Nat) (_wt : WireType)
    (_bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 => bytesFieldSlots
  | _ => varintErrSlots

@[expose] def ssMergeFieldPhys (depth : Nat) (sd : ProtoSessionData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 | 3 | 4 | 13 | 15 => bytesFieldPhys bs.length
  | 6 => chainMergePhys depth wt (sd.senderChain.getD emptyChain) bs
  | 7 => chainMergePhys depth wt emptyChain bs + grow104Phys sd.receiverChains.length
  | 9 =>
    lengthDelimitedPhys (mergePendingPreKeyField (depth - 1)) ppkFieldPhys wt
      (sd.pendingPreKey.getD emptyPendingPreKey) bs
  | 14 =>
    lengthDelimitedPhys (mergePendingKyberField (depth - 1)) pkbFieldPhys wt
      (sd.pendingKyberPreKey.getD emptyPendingKyber) bs
  | _ => varintErrPhys

@[expose] def ssMergeFieldSlots (depth : Nat) (sd : ProtoSessionData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 | 3 | 4 | 13 | 15 => bytesFieldSlots
  | 6 => chainMergeSlots depth wt (sd.senderChain.getD emptyChain) bs
  | 7 => chainMergeSlots depth wt emptyChain bs + grow104Slots sd.receiverChains.length
  | 9 =>
    lengthDelimitedSlots (mergePendingPreKeyField (depth - 1)) ppkFieldSlots wt
      (sd.pendingPreKey.getD emptyPendingPreKey) bs
  | 14 =>
    lengthDelimitedSlots (mergePendingKyberField (depth - 1)) pkbFieldSlots wt
      (sd.pendingKyberPreKey.getD emptyPendingKyber) bs
  | _ => varintErrSlots

/-! ## 3. Generic Suffix & Fuel-Stationarity Lemmas -/

theorem decodeVarintAux_suffix :
    ∀ (l : List (BitVec 8)) (i : Nat) (acc v : BitVec 64) (r : List (BitVec 8)),
      decodeVarintAux i acc l = some (v, r) → ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ r = l.drop k
  | [], _, _, _, _, h => by simp [decodeVarintAux] at h
  | b :: rest, i, acc, v, r, h => by
    simp only [decodeVarintAux] at h
    by_cases hb : b.toNat ≤ 0x7F
    · simp only [hb, ite_true] at h
      by_cases hi : i = 9 ∧ 0x02 ≤ b.toNat
      · simp [hi] at h
      · simp only [hi, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨1, Nat.le_refl _, by simp, by simp [h.2]⟩
    · simp only [hb, ite_false] at h
      by_cases hi : i = 9
      · simp [hi] at h
      · simp only [hi, ite_false] at h
        obtain ⟨k, hk1, hkl, hr⟩ := decodeVarintAux_suffix rest (i + 1) _ v r h
        exact ⟨k + 1, by omega, by simp; omega, by simp [hr]⟩

theorem decodeVarint_some_drop {bs : List (BitVec 8)} {v : BitVec 64} {r : List (BitVec 8)}
    (h : decodeVarint bs = some (v, r)) : ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ r = bs.drop k :=
  decodeVarintAux_suffix bs 0 0 v r h

theorem decodeKey_some_drop {bs : List (BitVec 8)} {tag : Nat} {wt : WireType} {r : List (BitVec 8)}
    (h : decodeKey bs = some ((tag, wt), r)) :
    ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ r = bs.drop k ∧ tag < 2 ^ 29 ∧ 1 ≤ tag := by
  unfold decodeKey at h
  cases hd : decodeVarint bs with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨key, rest⟩
    simp only [hd] at h
    split at h
    · cases h
    · rename_i hk32
      cases hwt : WireType.ofNat? (key.toNat % 8) with
      | none => simp [hwt] at h
      | some wt' =>
        simp only [hwt] at h
        split at h
        · cases h
        · rename_i ht1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          obtain ⟨k, hk1, hkl, hr⟩ := decodeVarint_some_drop hd
          exact ⟨k, hk1, hkl, hr, by omega, by omega⟩

theorem mergeVarintField_some_drop {wt : WireType} {bs : List (BitVec 8)} {v : BitVec 64}
    {r : List (BitVec 8)} (h : mergeVarintField wt bs = some (v, r)) :
    ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ r = bs.drop k := by
  unfold mergeVarintField at h
  split at h
  · exact decodeVarint_some_drop h
  · cases h

theorem mergeInt32_some_drop {wt : WireType} {bs : List (BitVec 8)} {v : BitVec 32}
    {r : List (BitVec 8)} (h : mergeInt32 wt bs = some (v, r)) :
    ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ r = bs.drop k := by
  unfold mergeInt32 at h
  cases hm : mergeVarintField wt bs with
  | none => simp [hm] at h
  | some p =>
    simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact mergeVarintField_some_drop hm

theorem mergeBytes_some_drop {wt : WireType} {bs v r : List (BitVec 8)}
    (h : mergeBytes wt bs = some (v, r)) :
    ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ r = bs.drop k := by
  unfold mergeBytes at h
  by_cases hwt : wt ≠ .lengthDelimited
  · simp [hwt] at h
  · simp only [hwt, ite_false] at h
    cases hd : decodeVarint bs with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨len, rest⟩
      simp only [hd] at h
      by_cases hlt : rest.length < len.toNat
      · simp [hlt] at h
      · simp only [hlt, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨k, hk1, hkl, hrest⟩ := decodeVarint_some_drop hd
        refine ⟨k + len.toNat, by omega, ?_, ?_⟩
        · rw [hrest, List.length_drop] at hlt; omega
        · rw [← h.2, hrest, List.drop_drop, Nat.add_comm]

theorem skipScalar_some_drop {wt : WireType} {bs r : List (BitVec 8)}
    (h : skipScalar wt bs = some r) : ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
  unfold skipScalar skipBytes at h
  cases wt with
  | varint =>
    cases hd : decodeVarint bs with
    | none => simp [hd] at h
    | some p =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      obtain ⟨k, _, hkl, hr⟩ := decodeVarint_some_drop hd
      exact ⟨k, hkl, h ▸ hr⟩
  | thirtyTwoBit =>
    by_cases hlt : bs.length < 4
    · simp [hlt] at h
    · simp only [hlt, ite_false, Option.some.injEq] at h; exact ⟨4, by omega, h.symm⟩
  | sixtyFourBit =>
    by_cases hlt : bs.length < 8
    · simp [hlt] at h
    · simp only [hlt, ite_false, Option.some.injEq] at h; exact ⟨8, by omega, h.symm⟩
  | lengthDelimited =>
    cases hd : decodeVarint bs with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨len, rest⟩
      simp only [hd] at h
      by_cases hlt : rest.length < len.toNat
      · simp [hlt] at h
      · simp only [hlt, ite_false, Option.some.injEq] at h
        obtain ⟨k, _, hkl, hrest⟩ := decodeVarint_some_drop hd
        refine ⟨k + len.toNat, ?_, ?_⟩
        · rw [hrest, List.length_drop] at hlt; omega
        · rw [← h, hrest, List.drop_drop, Nat.add_comm]
  | startGroup | endGroup => simp at h

mutual
theorem skipField_some_drop :
    ∀ (fuel depth tag : Nat) (wt : WireType) (bs r : List (BitVec 8)),
      skipField fuel depth tag wt bs = some r → ∃ k, k ≤ bs.length ∧ r = bs.drop k
  | 0, _, _, _, _, _, h => by simp [skipField] at h
  | fuel + 1, depth, tag, wt, bs, r, h => by
    simp only [skipField] at h
    by_cases hd0 : depth = 0
    · simp [hd0] at h
    · simp only [hd0, ite_false] at h
      cases wt with
      | endGroup => simp at h
      | startGroup => exact skipGroup_some_drop fuel depth tag bs r h
      | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit => exact skipScalar_some_drop h

theorem skipGroup_some_drop :
    ∀ (fuel depth tag : Nat) (bs r : List (BitVec 8)),
      skipGroup fuel depth tag bs = some r → ∃ k, k ≤ bs.length ∧ r = bs.drop k
  | 0, _, _, _, _, h => by simp [skipGroup] at h
  | fuel + 1, depth, tag, bs, r, h => by
    simp only [skipGroup] at h
    cases hdk : decodeKey bs with
    | none => simp [hdk] at h
    | some p =>
      rcases p with ⟨⟨itag, iwt⟩, rest⟩
      simp only [hdk] at h
      obtain ⟨k1, _, hk1l, hrest, _, _⟩ := decodeKey_some_drop hdk
      have hother : ∀ (w : WireType),
          (match skipField fuel (depth - 1) itag w rest with
            | none => none
            | some rest' => skipGroup fuel depth tag rest') = some r →
          ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
        intro w hw
        cases hsf : skipField fuel (depth - 1) itag w rest with
        | none => rw [hsf] at hw; cases hw
        | some rest' =>
          rw [hsf] at hw
          obtain ⟨k2, hk2l, hrest'⟩ := skipField_some_drop fuel (depth - 1) itag w rest rest' hsf
          obtain ⟨k3, hk3l, hr⟩ := skipGroup_some_drop fuel depth tag rest' r hw
          refine ⟨k1 + k2 + k3, ?_, ?_⟩
          · rw [hrest', List.length_drop] at hk3l
            rw [hrest, List.length_drop] at hk2l hk3l
            omega
          · rw [hr, hrest', hrest, List.drop_drop, List.drop_drop]
            congr 1; omega
      cases iwt with
      | endGroup =>
        dsimp only at h
        by_cases heq : itag = tag
        · simp only [heq, ite_true, Option.some.injEq] at h
          exact ⟨k1, hk1l, h ▸ hrest⟩
        · simp [heq] at h
      | varint => exact hother .varint h
      | sixtyFourBit => exact hother .sixtyFourBit h
      | lengthDelimited => exact hother .lengthDelimited h
      | startGroup => exact hother .startGroup h
      | thirtyTwoBit => exact hother .thirtyTwoBit h
end

theorem decodeSubmessageLoop_some_drop {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hmf : ∀ st tag wt bs st' r,
      mergeField st tag wt bs = some (st', r) → ∃ k, k ≤ bs.length ∧ r = bs.drop k)
    (targetRem : Nat) :
    ∀ (fuel : Nat) (st : S) (bs : List (BitVec 8)) (st' : S) (r : List (BitVec 8)),
      decodeSubmessageLoop mergeField targetRem fuel st bs = some (st', r) →
        r.length = targetRem ∧ ∃ k, k ≤ bs.length ∧ r = bs.drop k
  | 0, _, _, _, _, h => by simp [decodeSubmessageLoop] at h
  | fuel + 1, st, bs, st', r, h => by
    simp only [decodeSubmessageLoop] at h
    by_cases hle : bs.length ≤ targetRem
    · simp only [hle, ite_true] at h
      by_cases heq : bs.length = targetRem
      · simp only [heq, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.2 ▸ heq, 0, Nat.zero_le _, by simp [h.2]⟩
      · simp [heq] at h
    · simp only [hle, ite_false] at h
      cases hdk : decodeKey bs with
      | none => simp [hdk] at h
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩
        simp only [hdk] at h
        obtain ⟨k1, _, hk1l, hbs1, _, _⟩ := decodeKey_some_drop hdk
        cases hm : mergeField st tag wt bs1 with
        | none => simp [hm] at h
        | some q =>
          rcases q with ⟨st1, bs2⟩
          simp only [hm] at h
          obtain ⟨k2, hk2l, hbs2⟩ := hmf st tag wt bs1 st1 bs2 hm
          obtain ⟨hrlen, k3, hk3l, hr⟩ := decodeSubmessageLoop_some_drop hmf targetRem fuel st1 bs2 st' r h
          refine ⟨hrlen, k1 + k2 + k3, ?_, ?_⟩
          · rw [hbs2, List.length_drop] at hk3l
            rw [hbs1, List.length_drop] at hk2l hk3l
            omega
          · rw [hr, hbs2, hbs1, List.drop_drop, List.drop_drop]
            congr 1; omega

theorem mergeLengthDelimited_some_drop {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hmf : ∀ st tag wt bs st' r,
      mergeField st tag wt bs = some (st', r) → ∃ k, k ≤ bs.length ∧ r = bs.drop k)
    {wt : WireType} {init : S} {bs : List (BitVec 8)} {st' : S} {r : List (BitVec 8)}
    (h : mergeLengthDelimited mergeField wt init bs = some (st', r)) :
    ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ r = bs.drop k := by
  unfold mergeLengthDelimited at h
  by_cases hwt : (wt == .lengthDelimited) = true
  · simp only [hwt, ite_true] at h
    cases hd : decodeVarint bs with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨subLen, bs1⟩
      simp only [hd] at h
      by_cases hlt : bs1.length < subLen.toNat
      · simp [hlt] at h
      · simp only [hlt, ite_false] at h
        obtain ⟨k1, hk1, hk1l, hbs1⟩ := decodeVarint_some_drop hd
        obtain ⟨_, k2, hk2l, hr⟩ := decodeSubmessageLoop_some_drop hmf _ _ init bs1 st' r h
        refine ⟨k1 + k2, by omega, ?_, ?_⟩
        · rw [hbs1, List.length_drop] at hk2l; omega
        · rw [hr, hbs1, List.drop_drop, Nat.add_comm]
  · simp [hwt] at h

/-- Fuel stationarity: once `bs.length - targetRem < fuel`, `decodeSubmessageLoop` and
`submessageLoopPhys` / `submessageLoopSlots` are independent of extra fuel. -/
theorem decodeSubmessageLoop_fuel_eq {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hmf : ∀ st tag wt bs st' r,
      mergeField st tag wt bs = some (st', r) → r.length ≤ bs.length)
    (targetRem : Nat) :
    ∀ (f1 f2 : Nat) (st : S) (bs : List (BitVec 8)),
      bs.length - targetRem < f1 → bs.length - targetRem < f2 →
      decodeSubmessageLoop mergeField targetRem f1 st bs =
        decodeSubmessageLoop mergeField targetRem f2 st bs
  | 0, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, st, bs, h1, h2 => by
    simp only [decodeSubmessageLoop]
    by_cases hle : bs.length ≤ targetRem
    · simp [hle]
    · simp only [hle, ite_false]
      cases hdk : decodeKey bs with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩
        dsimp only
        obtain ⟨k1, hk1, _, hbs1, _, _⟩ := decodeKey_some_drop hdk
        have hbs1_len : bs1.length < bs.length := by rw [hbs1, List.length_drop]; omega
        cases hm : mergeField st tag wt bs1 with
        | none => rfl
        | some q =>
          rcases q with ⟨st', bs2⟩
          dsimp only
          have hbs2_len := hmf st tag wt bs1 st' bs2 hm
          exact decodeSubmessageLoop_fuel_eq hmf targetRem f1 f2 st' bs2 (by omega) (by omega)

theorem submessageLoopPhys_fuel_eq {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fieldPhys : S → Nat → WireType → List (BitVec 8) → Nat}
    (hmf : ∀ st tag wt bs st' r,
      mergeField st tag wt bs = some (st', r) → r.length ≤ bs.length)
    (targetRem : Nat) :
    ∀ (f1 f2 : Nat) (st : S) (bs : List (BitVec 8)),
      bs.length - targetRem < f1 → bs.length - targetRem < f2 →
      submessageLoopPhys mergeField fieldPhys targetRem f1 st bs =
        submessageLoopPhys mergeField fieldPhys targetRem f2 st bs
  | 0, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, st, bs, h1, h2 => by
    simp only [submessageLoopPhys]
    by_cases hle : bs.length ≤ targetRem
    · simp [hle]
    · simp only [hle, ite_false]
      cases hdk : decodeKey bs with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩
        dsimp only
        obtain ⟨k1, hk1, _, hbs1, _, _⟩ := decodeKey_some_drop hdk
        have hbs1_len : bs1.length < bs.length := by rw [hbs1, List.length_drop]; omega
        cases hm : mergeField st tag wt bs1 with
        | none => rfl
        | some q =>
          rcases q with ⟨st', bs2⟩
          dsimp only
          have hbs2_len := hmf st tag wt bs1 st' bs2 hm
          rw [submessageLoopPhys_fuel_eq hmf targetRem f1 f2 st' bs2 (by omega) (by omega)]

theorem submessageLoopSlots_fuel_eq {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fieldSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    (hmf : ∀ st tag wt bs st' r,
      mergeField st tag wt bs = some (st', r) → r.length ≤ bs.length)
    (targetRem : Nat) :
    ∀ (f1 f2 : Nat) (st : S) (bs : List (BitVec 8)),
      bs.length - targetRem < f1 → bs.length - targetRem < f2 →
      submessageLoopSlots mergeField fieldSlots targetRem f1 st bs =
        submessageLoopSlots mergeField fieldSlots targetRem f2 st bs
  | 0, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, st, bs, h1, h2 => by
    simp only [submessageLoopSlots]
    by_cases hle : bs.length ≤ targetRem
    · simp [hle]
    · simp only [hle, ite_false]
      cases hdk : decodeKey bs with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩
        dsimp only
        obtain ⟨k1, hk1, _, hbs1, _, _⟩ := decodeKey_some_drop hdk
        have hbs1_len : bs1.length < bs.length := by rw [hbs1, List.length_drop]; omega
        cases hm : mergeField st tag wt bs1 with
        | none => rfl
        | some q =>
          rcases q with ⟨st', bs2⟩
          dsimp only
          have hbs2_len := hmf st tag wt bs1 st' bs2 hm
          rw [submessageLoopSlots_fuel_eq hmf targetRem f1 f2 st' bs2 (by omega) (by omega)]

end LibsignalBinary.Proofs.Protocol.SessionMerge1a
