/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ProtoCodecRoundTrip

/-!
# Pooled `SessionRecord::deserialize` Pure Cost Model & Submessage Round-Trip (`Protocol.PoolAlloc5a`)

Defines the tightened pure physical-byte and `1/64`-VMA-slot decode cost functions
(`recordPoolDecodePhys`, `recordPoolDecodeSlots64`, `PoolDeserializeBounded`) for pooled `P055`
`SessionRecord::deserialize` ([LibsignalBinary](../../../README.md)),
and proves field-peeling
and exact submessage round-trip + cost bounds for `MessageKey`, `ChainKey`, and `Chain`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5a

open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes encodeKey
  decodeVarint_encodeVarint encodeVarint_ne_nil decodeKey_encodeKey mergeBytes_encode)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoMessageKeyData ProtoChainKeyData
  ProtoChainData ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (mergeVarintField)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeProto3U32 encodeProto3I32
  encodeProto3U64 encodeProto3Bytes encodeOptU32 encodeDelimited encodeMessageKey encodeChainKey
  encodeOptChainKey encodeMessageKeyList encodeChainRaw)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (emptyMessageKey emptyChainKey emptyChain
  emptyPendingPreKey emptyPendingKyber emptySessionData mergeInt32 mergeUint64 decodeSubmessageLoop
  mergeLengthDelimited mergeMessageKeyField mergeChainKeyField mergeChainField
  mergePendingPreKeyField mergePendingKyberField mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP mergeRecordField)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (CODEC_POOL_PHYS CODEC_POOL_SLOTS)

/-! ## 1. Pooled Allocation Cost Primitives & `PoolDeserializeBounded` -/

/-- One-time physical-byte pool reserve (`24 MiB = 25,165,824` B) covering all `48` `mallocng`
slotted root-slab high-water reserves (`≤ 14.8 MiB`), `meta_area` credit, small-nested slack, and
terminal error-path `DecodeError` / `SignalProtocolError` boxing (`≤ 404,528` B). -/
@[expose] def DESER_WARMUP_PHYS : Nat := 25165824

/-- One-time `1/64`-VMA-slot pool reserve (`32,768 = 512` VMA slots). -/
@[expose] def DESER_WARMUP_SLOTS64 : Nat := 32768

/-- Exact `RawVec::grow_one` capacity trajectory starting from `cap = 0` (`0 → 4 → 8 → 16 → ...`). -/
@[expose] def freshVecCap : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let c := freshVecCap n
    if n = c then (if c = 0 then 4 else 2 * c) else c

theorem le_freshVecCap : ∀ n : Nat, n ≤ freshVecCap n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := le_freshVecCap n
    rw [freshVecCap]; dsimp only
    split
    · split <;> omega
    · omega

theorem freshVecCap_eq_zero_iff : ∀ n : Nat, freshVecCap n = 0 ↔ n = 0
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1 => ⟨fun h0 => by have := le_freshVecCap (n + 1); omega, fun h => nomatch h⟩

theorem freshVecCap_ge_four_of_pos {n : Nat} (h : 1 ≤ n) : 4 ≤ freshVecCap n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hm : 4 ≤ freshVecCap (m + 1) := ih (by omega)
      rw [freshVecCap]; dsimp only; split
      · split <;> omega
      · exact hm

@[expose] def poolAllocPhys (req : Nat) : Nat :=
  if req = 0 then 0 else if req ≤ 126 then 384 else 2 * req + 24576

@[expose] def poolAllocSlots64 (req : Nat) : Nat :=
  if req = 0 then 0 else if req ≤ 64 then 4 else if req ≤ 126 then 6 else 256

@[expose] def bytesValPoolPhys (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 64 then 768 else 6 * n + 49152

@[expose] def bytesValPoolSlots64 (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 64 then 10 else 512

@[expose] def bytesMergePoolPhys (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  if wt == .lengthDelimited then
    match decodeVarint bs with
    | none => 0
    | some (len, rest) => if rest.length < len.toNat then 0 else bytesValPoolPhys len.toNat
  else 0

@[expose] def bytesMergePoolSlots64 (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  if wt == .lengthDelimited then
    match decodeVarint bs with
    | none => 0
    | some (len, rest) => if rest.length < len.toNat then 0 else bytesValPoolSlots64 len.toNat
  else 0

@[expose] def grow104FreshPoolPhys (curLen : Nat) : Nat :=
  if curLen = freshVecCap curLen then poolAllocPhys (104 * Nat.max 4 (2 * curLen)) else 0

@[expose] def grow104FreshPoolSlots64 (curLen : Nat) : Nat :=
  if curLen = freshVecCap curLen then poolAllocSlots64 (104 * Nat.max 4 (2 * curLen)) else 0

@[expose] def grow104AnyPoolPhys (curLen : Nat) : Nat := poolAllocPhys (104 * Nat.max 4 (2 * curLen))
@[expose] def grow104AnyPoolSlots64 (curLen : Nat) : Nat := poolAllocSlots64 (104 * Nat.max 4 (2 * curLen))
@[expose] def grow24AnyPoolPhys (curLen : Nat) : Nat := poolAllocPhys (24 * Nat.max 4 (2 * curLen))
@[expose] def grow24AnyPoolSlots64 (curLen : Nat) : Nat := poolAllocSlots64 (24 * Nat.max 4 (2 * curLen))

/-- Submessage loop cost without per-iteration `varintErr` accumulation. -/
@[expose] def loopPoolCost {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fieldCost : S → Nat → WireType → List (BitVec 8) → Nat)
    (targetRem : Nat) : Nat → S → List (BitVec 8) → Nat
  | 0, _, _ => 0
  | fuel + 1, st, bs =>
    if bs.length ≤ targetRem then 0
    else match decodeKey bs with
      | none => 0
      | some ((tag, wt), bs1) =>
        fieldCost st tag wt bs1 +
          match mergeField st tag wt bs1 with
          | none => 0
          | some (st', bs2) => loopPoolCost mergeField fieldCost targetRem fuel st' bs2

@[expose] def delimitedPoolCost {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fieldCost : S → Nat → WireType → List (BitVec 8) → Nat)
    (wt : WireType) (init : S) (bs : List (BitVec 8)) : Nat :=
  if wt == .lengthDelimited then
    match decodeVarint bs with
    | none => 0
    | some (subLen, bs1) =>
      if bs1.length < subLen.toNat then 0
      else loopPoolCost mergeField fieldCost (bs1.length - subLen.toNat) (bs1.length + 1) init bs1
  else 0

@[expose] def mkPoolFieldPhys (_mk : ProtoMessageKeyData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 | 3 | 4 | 5 => bytesMergePoolPhys wt bs | _ => 0

@[expose] def mkPoolFieldSlots64 (_mk : ProtoMessageKeyData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 | 3 | 4 | 5 => bytesMergePoolSlots64 wt bs | _ => 0

@[expose] def ckPoolFieldPhys (_ck : ProtoChainKeyData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => bytesMergePoolPhys wt bs | _ => 0

@[expose] def ckPoolFieldSlots64 (_ck : ProtoChainKeyData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => bytesMergePoolSlots64 wt bs | _ => 0

@[expose] def chainFreshFieldPhys (depth : Nat) (ch : ProtoChainData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 | 2 => bytesMergePoolPhys wt bs
  | 3 => delimitedPoolCost (mergeChainKeyField (depth - 2)) ckPoolFieldPhys wt (ch.chainKey.getD emptyChainKey) bs
  | 4 => delimitedPoolCost (mergeMessageKeyField (depth - 2)) mkPoolFieldPhys wt emptyMessageKey bs +
      grow104FreshPoolPhys ch.messageKeys.length
  | _ => 0

@[expose] def chainFreshFieldSlots64 (depth : Nat) (ch : ProtoChainData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 | 2 => bytesMergePoolSlots64 wt bs
  | 3 => delimitedPoolCost (mergeChainKeyField (depth - 2)) ckPoolFieldSlots64 wt (ch.chainKey.getD emptyChainKey) bs
  | 4 => delimitedPoolCost (mergeMessageKeyField (depth - 2)) mkPoolFieldSlots64 wt emptyMessageKey bs +
      grow104FreshPoolSlots64 ch.messageKeys.length
  | _ => 0

@[expose] def chainAnyFieldPhys (depth : Nat) (ch : ProtoChainData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 | 2 => bytesMergePoolPhys wt bs
  | 3 => delimitedPoolCost (mergeChainKeyField (depth - 2)) ckPoolFieldPhys wt (ch.chainKey.getD emptyChainKey) bs
  | 4 => delimitedPoolCost (mergeMessageKeyField (depth - 2)) mkPoolFieldPhys wt emptyMessageKey bs +
      grow104AnyPoolPhys ch.messageKeys.length
  | _ => 0

@[expose] def chainAnyFieldSlots64 (depth : Nat) (ch : ProtoChainData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 | 2 => bytesMergePoolSlots64 wt bs
  | 3 => delimitedPoolCost (mergeChainKeyField (depth - 2)) ckPoolFieldSlots64 wt (ch.chainKey.getD emptyChainKey) bs
  | 4 => delimitedPoolCost (mergeMessageKeyField (depth - 2)) mkPoolFieldSlots64 wt emptyMessageKey bs +
      grow104AnyPoolSlots64 ch.messageKeys.length
  | _ => 0

@[expose] def ppkPoolFieldPhys (_p : ProtoPendingPreKeyData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => bytesMergePoolPhys wt bs | _ => 0

@[expose] def ppkPoolFieldSlots64 (_p : ProtoPendingPreKeyData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => bytesMergePoolSlots64 wt bs | _ => 0

@[expose] def pkbPoolFieldPhys (_p : ProtoPendingKyberData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => bytesMergePoolPhys wt bs | _ => 0

@[expose] def pkbPoolFieldSlots64 (_p : ProtoPendingKyberData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => bytesMergePoolSlots64 wt bs | _ => 0

@[expose] def ssPoolFieldPhys (depth : Nat) (sd : ProtoSessionData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 | 3 | 4 | 13 | 15 => bytesMergePoolPhys wt bs
  | 6 =>
    match sd.senderChain with
    | none => delimitedPoolCost (mergeChainField depth) (chainFreshFieldPhys depth) wt emptyChain bs
    | some ch => delimitedPoolCost (mergeChainField depth) (chainAnyFieldPhys depth) wt ch bs
  | 7 => delimitedPoolCost (mergeChainField depth) (chainFreshFieldPhys depth) wt emptyChain bs +
      grow104AnyPoolPhys sd.receiverChains.length
  | 9 => delimitedPoolCost (mergePendingPreKeyField (depth - 1)) ppkPoolFieldPhys wt
      (sd.pendingPreKey.getD emptyPendingPreKey) bs
  | 14 => delimitedPoolCost (mergePendingKyberField (depth - 1)) pkbPoolFieldPhys wt
      (sd.pendingKyberPreKey.getD emptyPendingKyber) bs
  | _ => 0

@[expose] def ssPoolFieldSlots64 (depth : Nat) (sd : ProtoSessionData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 | 3 | 4 | 13 | 15 => bytesMergePoolSlots64 wt bs
  | 6 =>
    match sd.senderChain with
    | none => delimitedPoolCost (mergeChainField depth) (chainFreshFieldSlots64 depth) wt emptyChain bs
    | some ch => delimitedPoolCost (mergeChainField depth) (chainAnyFieldSlots64 depth) wt ch bs
  | 7 => delimitedPoolCost (mergeChainField depth) (chainFreshFieldSlots64 depth) wt emptyChain bs +
      grow104AnyPoolSlots64 sd.receiverChains.length
  | 9 => delimitedPoolCost (mergePendingPreKeyField (depth - 1)) ppkPoolFieldSlots64 wt
      (sd.pendingPreKey.getD emptyPendingPreKey) bs
  | 14 => delimitedPoolCost (mergePendingKyberField (depth - 1)) pkbPoolFieldSlots64 wt
      (sd.pendingKyberPreKey.getD emptyPendingKyber) bs
  | _ => 0

@[expose] def recordPoolFieldPhys (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 => delimitedPoolCost (mergeSessionStructureField 99) (ssPoolFieldPhys 99) wt (st.2.getD emptySessionData) bs
  | 2 => bytesMergePoolPhys wt bs + grow24AnyPoolPhys st.1.length
  | _ => 0

@[expose] def recordPoolFieldSlots64 (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 => delimitedPoolCost (mergeSessionStructureField 99) (ssPoolFieldSlots64 99) wt (st.2.getD emptySessionData) bs
  | 2 => bytesMergePoolSlots64 wt bs + grow24AnyPoolSlots64 st.1.length
  | _ => 0

@[expose] def recordPoolDecodePhys (bs : List (BitVec 8)) : Nat :=
  loopPoolCost mergeRecordField recordPoolFieldPhys 0 (bs.length + 1) ([], none) bs

@[expose] def recordPoolDecodeSlots64 (bs : List (BitVec 8)) : Nat :=
  loopPoolCost mergeRecordField recordPoolFieldSlots64 0 (bs.length + 1) ([], none) bs

/-- Pure boundedness guard ensuring `SessionRecord::deserialize(bs)` (`P055`) fits inside
`CODEC_POOL_PHYS` (`128 MiB`) and `CODEC_POOL_SLOTS` (`16,384` VMA slots). -/
@[expose] def PoolDeserializeBounded (bs : List (BitVec 8)) : Prop :=
  bs.length ≤ FILE_CAP ∧
  DESER_WARMUP_PHYS + recordPoolDecodePhys bs ≤ CODEC_POOL_PHYS ∧
  DESER_WARMUP_SLOTS64 + recordPoolDecodeSlots64 bs ≤ 64 * CODEC_POOL_SLOTS

/-! ## 2. Varint Equivalence & Field-Peeling Lemmas -/

private theorem or_80_truncate8_and_7f (a : BitVec 64) :
    (a.truncate 8 ||| 0x80#8) = ((a &&& 0x7F#64) ||| 0x80#64).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi8
  match i, hi8 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hi8 => omega

private theorem spqrEncodeVarintAux_eq_codec (fuel : Nat) (a : BitVec 64)
    (hbound : a >>> (7 * fuel) < 0x80#64) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux (fuel + 1) a =
      CryptoVerification.LibsignalProtoCodec.encodeVarintAux (fuel + 1) a := by
  induction fuel generalizing a with
  | zero =>
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at hbound
    have h' : a.toNat < 0x80 := BitVec.lt_def.mp hbound
    simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux,
      CryptoVerification.LibsignalProtoCodec.encodeVarintAux, hbound, h', ↓reduceIte]
  | succ fuel ih =>
    rw [CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux,
      CryptoVerification.LibsignalProtoCodec.encodeVarintAux]
    have hlt_iff : (a < 0x80#64) ↔ (a.toNat < 0x80) := BitVec.lt_def
    by_cases h : a < 0x80#64
    · simp only [h, hlt_iff.mp h, ↓reduceIte]
    · have h' : ¬ a.toNat < 0x80 := fun hc => h (hlt_iff.mpr hc)
      have hb' : (a >>> 7) >>> (7 * fuel) < 0x80#64 := by
        have hsh : (a >>> 7) >>> (7 * fuel) = a >>> (7 * (fuel + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
            ← Nat.pow_add]; congr 2; omega
        rw [hsh]; exact hbound
      simp only [h, h', ↓reduceIte, or_80_truncate8_and_7f a, ih (a >>> 7) hb']; rfl

theorem spqrEncodeVarint_eq_codec (a : BitVec 64) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint a =
      CryptoVerification.LibsignalProtoCodec.encodeVarint a :=
  spqrEncodeVarintAux_eq_codec 9 a (by change a >>> 63 < 0x80#64; bv_omega)

private theorem spqrEncodeVarintAux_len :
    ∀ (k : Nat) (a : BitVec 64),
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux k a).length ≤ k + 1
  | 0, _ => by simp [CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux]
  | k + 1, a => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux; split
    · simp
    · simp only [List.length_cons]; have := spqrEncodeVarintAux_len k (a >>> 7); omega

theorem spqrEncodeVarint_len_le_11 (v : BitVec 64) :
    (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v).length ≤ 11 :=
  spqrEncodeVarintAux_len 10 v

theorem decodeVarint_spqr (v : BitVec 64) (rest : List (BitVec 8)) :
    decodeVarint (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v ++ rest) = some (v, rest) := by
  rw [spqrEncodeVarint_eq_codec]; exact decodeVarint_encodeVarint v rest

theorem spqrEncodeVarint_pos (v : BitVec 64) :
    1 ≤ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v).length := by
  rw [spqrEncodeVarint_eq_codec]; exact List.length_pos_iff.mpr (encodeVarint_ne_nil v)

theorem mergeInt32_zext_encode (v : BitVec 32) (rest : List (BitVec 8)) :
    mergeInt32 .varint (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.zeroExtend 64) ++ rest) =
      some (v, rest) := by
  unfold mergeInt32 mergeVarintField
  simp only [beq_self_eq_true, ↓reduceIte, decodeVarint_spqr, Option.map_some]
  congr 1; congr 1; bv_omega

theorem mergeInt32_sext_encode (v : BitVec 32) (rest : List (BitVec 8)) :
    mergeInt32 .varint (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.signExtend 64) ++ rest) =
      some (v, rest) := by
  unfold mergeInt32 mergeVarintField
  simp only [beq_self_eq_true, ↓reduceIte, decodeVarint_spqr, Option.map_some]
  congr 1; congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

theorem mergeUint64_encode (v : BitVec 64) (rest : List (BitVec 8)) :
    mergeUint64 .varint (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v ++ rest) = some (v, rest) := by
  unfold mergeUint64 mergeVarintField; simp [decodeVarint_spqr]

theorem mergeBytes_spqr_encode (v rest : List (BitVec 8)) (h : v.length < 2 ^ 64) :
    mergeBytes .lengthDelimited
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
      some (v, rest) := by
  rw [spqrEncodeVarint_eq_codec]; exact mergeBytes_encode v rest h

theorem bytesMergePool_spqr_encode (v rest : List (BitVec 8)) (h : v.length < 2 ^ 64) :
    bytesMergePoolPhys .lengthDelimited
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
      bytesValPoolPhys v.length ∧
    bytesMergePoolSlots64 .lengthDelimited
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
      bytesValPoolSlots64 v.length := by
  have htn : (BitVec.ofNat 64 v.length).toNat = v.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  unfold bytesMergePoolPhys bytesMergePoolSlots64; simp [decodeVarint_spqr, htn]

/-- Bundled submessage decode + physical/slot cost relation valid for any trailing suffix `rest`. -/
@[expose] def LoopStepBound {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat)
    (st : S) (body : List (BitVec 8)) (st' : S) (pBound sBound : Nat) : Prop :=
  ∀ (rest : List (BitVec 8)) (fuel : Nat),
    body.length < fuel →
    decodeSubmessageLoop mergeField rest.length fuel st (body ++ rest) = some (st', rest) ∧
    loopPoolCost mergeField fPhys rest.length fuel st (body ++ rest) ≤ pBound ∧
    loopPoolCost mergeField fSlots rest.length fuel st (body ++ rest) ≤ sBound

theorem loopStepBound_nil {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat) (st : S) :
    LoopStepBound mergeField fPhys fSlots st [] st 0 0 := by
  intro rest fuel hf; cases fuel with | zero => omega | succ f => simp [decodeSubmessageLoop, loopPoolCost]

theorem loopStepBound_cons_key {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    (tagByte : BitVec 8) (t : Nat) (wt : WireType)
    (ht1 : 1 ≤ t) (ht28 : t < 2 ^ 28) (hkey : [tagByte] = encodeKey t wt)
    {st st1 st2 : S} {payload tail : List (BitVec 8)} {p1 s1 p2 s2 : Nat}
    (hm : ∀ rest : List (BitVec 8),
      mergeField st t wt (payload ++ (tail ++ rest)) = some (st1, tail ++ rest) ∧
      fPhys st t wt (payload ++ (tail ++ rest)) ≤ p1 ∧
      fSlots st t wt (payload ++ (tail ++ rest)) ≤ s1)
    (htl : LoopStepBound mergeField fPhys fSlots st1 tail st2 p2 s2) :
    LoopStepBound mergeField fPhys fSlots st (([tagByte] ++ payload) ++ tail) st2
      (p1 + p2) (s1 + s2) := by
  intro rest fuel hfuel
  cases fuel with
  | zero => omega
  | succ f =>
    have hlen_gt : ¬ ((([tagByte] ++ payload) ++ tail) ++ rest).length ≤ rest.length := by
      simp only [List.length_append, List.length_singleton]; omega
    have hassoc : (([tagByte] ++ payload) ++ tail) ++ rest =
        encodeKey t wt ++ (payload ++ (tail ++ rest)) := by rw [hkey]; simp [List.append_assoc]
    obtain ⟨hm_eq, hp1, hs1⟩ := hm rest
    obtain ⟨hd_tl, hp2, hs2⟩ := htl rest f (by simp only [List.length_append, List.length_singleton] at hfuel; omega)
    unfold decodeSubmessageLoop loopPoolCost
    simp only [hlen_gt, ↓reduceIte]
    rw [hassoc, decodeKey_encodeKey t wt _ ht1 ht28]; dsimp only
    rw [hm_eq]; dsimp only; rw [hd_tl]
    exact ⟨rfl, Nat.add_le_add hp1 hp2, Nat.add_le_add hs1 hs2⟩

theorem delimited_of_loopStepBound {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    {init st' : S} {subBody : List (BitVec 8)} {pBound sBound : Nat}
    (hlen64 : subBody.length < 2 ^ 64)
    (hsub : LoopStepBound mergeField fPhys fSlots init subBody st' pBound sBound)
    (rest : List (BitVec 8)) :
    mergeLengthDelimited mergeField .lengthDelimited init
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 subBody.length) ++
        subBody ++ rest) = some (st', rest) ∧
    delimitedPoolCost mergeField fPhys .lengthDelimited init
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 subBody.length) ++
        subBody ++ rest) ≤ pBound ∧
    delimitedPoolCost mergeField fSlots .lengthDelimited init
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 subBody.length) ++
        subBody ++ rest) ≤ sBound := by
  have hassoc : CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
        (BitVec.ofNat 64 subBody.length) ++ subBody ++ rest =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 subBody.length) ++
        (subBody ++ rest) := List.append_assoc _ _ _
  have htn : (BitVec.ofNat 64 subBody.length).toNat = subBody.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  have hrem : (subBody ++ rest).length - subBody.length = rest.length := by simp
  have hnlt : ¬ (subBody ++ rest).length < subBody.length := by simp
  obtain ⟨hd, hp, hs⟩ := hsub rest ((subBody ++ rest).length + 1) (by simp)
  unfold mergeLengthDelimited delimitedPoolCost
  rw [hassoc, decodeVarint_spqr]
  simp only [beq_self_eq_true, ↓reduceIte, htn, hnlt, hrem]
  exact ⟨hd, hp, hs⟩

/-! ## 3. Submessage Round-Trip & Cost Bounds (`MessageKey`, `ChainKey`, `Chain`) -/

theorem peel_u32 {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    (tagByte : BitVec 8) (t : Nat) (ht1 : 1 ≤ t) (ht28 : t < 2 ^ 28)
    (hkey : [tagByte] = encodeKey t .varint)
    (upd : S → BitVec 32 → S) (v : BitVec 32) {st st2 : S} {tail : List (BitVec 8)} {p2 s2 : Nat}
    (hz : v = 0#32 → upd st 0#32 = st)
    (hm : ∀ r, mergeField st t .varint r = (mergeInt32 .varint r).map (fun x => (upd st x.1, x.2)))
    (hc : ∀ r, fPhys st t .varint r = 0 ∧ fSlots st t .varint r = 0)
    (htl : LoopStepBound mergeField fPhys fSlots (upd st v) tail st2 p2 s2) :
    LoopStepBound mergeField fPhys fSlots st (encodeProto3U32 tagByte v ++ tail) st2 p2 s2 := by
  unfold encodeProto3U32
  by_cases hv : v = 0#32
  · subst hv; simp only [↓reduceIte, List.nil_append]; rwa [hz rfl] at htl
  · simp only [hv, ↓reduceIte]
    simpa only [Nat.zero_add] using loopStepBound_cons_key tagByte t .varint ht1 ht28 hkey
      (p1 := 0) (s1 := 0) (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.zeroExtend 64))
      (fun rest => ⟨by rw [hm, mergeInt32_zext_encode]; rfl, (hc _).1 ▸ Nat.le_refl 0,
        (hc _).2 ▸ Nat.le_refl 0⟩) htl

theorem peel_i32 {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    (tagByte : BitVec 8) (t : Nat) (ht1 : 1 ≤ t) (ht28 : t < 2 ^ 28)
    (hkey : [tagByte] = encodeKey t .varint)
    (upd : S → BitVec 32 → S) (v : BitVec 32) {st st2 : S} {tail : List (BitVec 8)} {p2 s2 : Nat}
    (hz : v = 0#32 → upd st 0#32 = st)
    (hm : ∀ r, mergeField st t .varint r = (mergeInt32 .varint r).map (fun x => (upd st x.1, x.2)))
    (hc : ∀ r, fPhys st t .varint r = 0 ∧ fSlots st t .varint r = 0)
    (htl : LoopStepBound mergeField fPhys fSlots (upd st v) tail st2 p2 s2) :
    LoopStepBound mergeField fPhys fSlots st (encodeProto3I32 tagByte v ++ tail) st2 p2 s2 := by
  unfold encodeProto3I32
  by_cases hv : v = 0#32
  · subst hv; simp only [↓reduceIte, List.nil_append]; rwa [hz rfl] at htl
  · simp only [hv, ↓reduceIte]
    simpa only [Nat.zero_add] using loopStepBound_cons_key tagByte t .varint ht1 ht28 hkey
      (p1 := 0) (s1 := 0) (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.signExtend 64))
      (fun rest => ⟨by rw [hm, mergeInt32_sext_encode]; rfl, (hc _).1 ▸ Nat.le_refl 0,
        (hc _).2 ▸ Nat.le_refl 0⟩) htl

theorem peel_u64 {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    (tagByte : BitVec 8) (t : Nat) (ht1 : 1 ≤ t) (ht28 : t < 2 ^ 28)
    (hkey : [tagByte] = encodeKey t .varint)
    (upd : S → BitVec 64 → S) (v : BitVec 64) {st st2 : S} {tail : List (BitVec 8)} {p2 s2 : Nat}
    (hz : v = 0#64 → upd st 0#64 = st)
    (hm : ∀ r, mergeField st t .varint r = (mergeUint64 .varint r).map (fun x => (upd st x.1, x.2)))
    (hc : ∀ r, fPhys st t .varint r = 0 ∧ fSlots st t .varint r = 0)
    (htl : LoopStepBound mergeField fPhys fSlots (upd st v) tail st2 p2 s2) :
    LoopStepBound mergeField fPhys fSlots st (encodeProto3U64 tagByte v ++ tail) st2 p2 s2 := by
  unfold encodeProto3U64
  by_cases hv : v = 0#64
  · subst hv; simp only [↓reduceIte, List.nil_append]; rwa [hz rfl] at htl
  · simp only [hv, ↓reduceIte]
    simpa only [Nat.zero_add] using loopStepBound_cons_key tagByte t .varint ht1 ht28 hkey
      (p1 := 0) (s1 := 0) (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v)
      (fun rest => ⟨by rw [hm, mergeUint64_encode]; rfl, (hc _).1 ▸ Nat.le_refl 0,
        (hc _).2 ▸ Nat.le_refl 0⟩) htl

theorem peel_optU32 {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    (tagByte : BitVec 8) (t : Nat) (ht1 : 1 ≤ t) (ht28 : t < 2 ^ 28)
    (hkey : [tagByte] = encodeKey t .varint)
    (upd : S → Option (BitVec 32) → S) (opt : Option (BitVec 32))
    {st st2 : S} {tail : List (BitVec 8)} {p2 s2 : Nat}
    (hn : upd st none = st)
    (hm : ∀ r, mergeField st t .varint r = (mergeInt32 .varint r).map (fun x => (upd st (some x.1), x.2)))
    (hc : ∀ r, fPhys st t .varint r = 0 ∧ fSlots st t .varint r = 0)
    (htl : LoopStepBound mergeField fPhys fSlots (upd st opt) tail st2 p2 s2) :
    LoopStepBound mergeField fPhys fSlots st (encodeOptU32 tagByte opt ++ tail) st2 p2 s2 := by
  cases opt with
  | none => simp only [encodeOptU32, List.nil_append]; rwa [hn] at htl
  | some v =>
    simp only [encodeOptU32]
    simpa only [Nat.zero_add] using loopStepBound_cons_key tagByte t .varint ht1 ht28 hkey
      (p1 := 0) (s1 := 0) (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.zeroExtend 64))
      (fun rest => ⟨by rw [hm, mergeInt32_zext_encode]; rfl, (hc _).1 ▸ Nat.le_refl 0,
        (hc _).2 ▸ Nat.le_refl 0⟩) htl

theorem peel_bytes {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    (tagByte : BitVec 8) (t : Nat) (ht1 : 1 ≤ t) (ht28 : t < 2 ^ 28)
    (hkey : [tagByte] = encodeKey t .lengthDelimited)
    (upd : S → List (BitVec 8) → S) (bs : List (BitVec 8)) (hbs64 : bs.length < 2 ^ 64)
    {st st2 : S} {tail : List (BitVec 8)} {p2 s2 : Nat}
    (hnil : upd st [] = st)
    (hm : ∀ r, mergeField st t .lengthDelimited r =
      (mergeBytes .lengthDelimited r).map (fun x => (upd st x.1, x.2)))
    (hc : ∀ r, fPhys st t .lengthDelimited r = bytesMergePoolPhys .lengthDelimited r ∧
      fSlots st t .lengthDelimited r = bytesMergePoolSlots64 .lengthDelimited r)
    (htl : LoopStepBound mergeField fPhys fSlots (upd st bs) tail st2 p2 s2) :
    LoopStepBound mergeField fPhys fSlots st (encodeProto3Bytes tagByte bs ++ tail) st2
      (bytesValPoolPhys bs.length + p2) (bytesValPoolSlots64 bs.length + s2) := by
  unfold encodeProto3Bytes
  by_cases hz : bs.length = 0
  · have hbe := List.eq_nil_of_length_eq_zero hz; subst hbe
    simp only [List.length_nil, ↓reduceIte, List.nil_append, bytesValPoolPhys, bytesValPoolSlots64, Nat.zero_add]
    rwa [hnil] at htl
  · simp only [hz, ↓reduceIte]
    have hassoc : ([tagByte] ++
          CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 bs.length) ++ bs) ++
        tail = ([tagByte] ++
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 bs.length) ++ bs)) ++
        tail := by simp [List.append_assoc]
    rw [hassoc]
    refine loopStepBound_cons_key tagByte t .lengthDelimited ht1 ht28 hkey
      (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 bs.length) ++ bs)
      (fun rest => ?_) htl
    have hcat : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 bs.length) ++ bs) ++
        (tail ++ rest) = CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 bs.length) ++
        (bs ++ (tail ++ rest)) := List.append_assoc _ _ _
    obtain ⟨hp_eq, hs_eq⟩ := bytesMergePool_spqr_encode bs (tail ++ rest) hbs64
    exact ⟨by rw [hm, hcat, mergeBytes_spqr_encode bs (tail ++ rest) hbs64]; rfl,
      by rw [(hc _).1, hcat, hp_eq], by rw [(hc _).2, hcat, hs_eq]⟩

theorem bytesValPool_le_of_le64 {n : Nat} (h : n ≤ 64) :
    bytesValPoolPhys n ≤ 768 ∧ bytesValPoolSlots64 n ≤ 10 := by
  unfold bytesValPoolPhys bytesValPoolSlots64; split <;> simp_all

theorem loopStepBound_mono {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {fPhys fSlots : S → Nat → WireType → List (BitVec 8) → Nat}
    {st st' : S} {body : List (BitVec 8)} {p1 p2 s1 s2 : Nat}
    (h : LoopStepBound mergeField fPhys fSlots st body st' p1 s1) (hp : p1 ≤ p2) (hs : s1 ≤ s2) :
    LoopStepBound mergeField fPhys fSlots st body st' p2 s2 :=
  fun rest fuel hf => let ⟨hd, hp1, hs1⟩ := h rest fuel hf; ⟨hd, Nat.le_trans hp1 hp, Nat.le_trans hs1 hs⟩

theorem encodeMessageKey_step (depth : Nat) (mk : ProtoMessageKeyData)
    (hc : mk.cipherKey.length ≤ 64) (hm : mk.macKey.length ≤ 64)
    (hi : mk.iv.length ≤ 64) (hs : mk.seed.length ≤ 64) :
    LoopStepBound (mergeMessageKeyField depth) mkPoolFieldPhys mkPoolFieldSlots64
      emptyMessageKey (encodeMessageKey mk) mk 3072 40 := by
  have hnil : encodeMessageKey mk = encodeProto3U32 0x08#8 mk.index ++
      (encodeProto3Bytes 0x12#8 mk.cipherKey ++ (encodeProto3Bytes 0x1a#8 mk.macKey ++
        (encodeProto3Bytes 0x22#8 mk.iv ++ (encodeProto3Bytes 0x2a#8 mk.seed ++ [])))) := by
    simp [encodeMessageKey, List.append_assoc]
  rw [hnil]
  have h5 := peel_bytes 0x2a#8 5 (by decide) (by decide) rfl
    (fun (s : ProtoMessageKeyData) v => { s with seed := v }) mk.seed (by omega)
    (st := { mk with seed := [] }) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
    (by
      have heq : ({ { mk with seed := [] } with seed := mk.seed } : ProtoMessageKeyData) = mk := by
        cases mk; rfl
      rw [heq]; exact loopStepBound_nil (mergeMessageKeyField depth) mkPoolFieldPhys mkPoolFieldSlots64 mk)
  have h4 := peel_bytes 0x22#8 4 (by decide) (by decide) rfl
    (fun (s : ProtoMessageKeyData) v => { s with iv := v }) mk.iv (by omega)
    (st := { mk with iv := [], seed := [] }) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h5
  have h3 := peel_bytes 0x1a#8 3 (by decide) (by decide) rfl
    (fun (s : ProtoMessageKeyData) v => { s with macKey := v }) mk.macKey (by omega)
    (st := { mk with macKey := [], iv := [], seed := [] }) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h4
  have h2 := peel_bytes 0x12#8 2 (by decide) (by decide) rfl
    (fun (s : ProtoMessageKeyData) v => { s with cipherKey := v }) mk.cipherKey (by omega)
    (st := { mk with cipherKey := [], macKey := [], iv := [], seed := [] }) rfl
    (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h3
  have h1 := peel_u32 0x08#8 1 (by decide) (by decide) rfl
    (fun (s : ProtoMessageKeyData) v => { s with index := v }) mk.index
    (st := emptyMessageKey) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h2
  obtain ⟨pc, sc⟩ := bytesValPool_le_of_le64 hc
  obtain ⟨pm, sm⟩ := bytesValPool_le_of_le64 hm
  obtain ⟨pi, si⟩ := bytesValPool_le_of_le64 hi
  obtain ⟨ps, ss⟩ := bytesValPool_le_of_le64 hs
  exact loopStepBound_mono h1 (by omega) (by omega)

theorem encodeChainKey_step (depth : Nat) (ck : ProtoChainKeyData) (hk : ck.key.length ≤ 64) :
    LoopStepBound (mergeChainKeyField depth) ckPoolFieldPhys ckPoolFieldSlots64
      emptyChainKey (encodeChainKey ck) ck 768 10 := by
  have hnil : encodeChainKey ck = encodeProto3U32 0x08#8 ck.index ++ (encodeProto3Bytes 0x12#8 ck.key ++ []) := by
    simp [encodeChainKey]
  rw [hnil]
  have h2 := peel_bytes 0x12#8 2 (by decide) (by decide) rfl
    (fun (s : ProtoChainKeyData) v => { s with key := v }) ck.key (by omega)
    (st := { ck with key := [] }) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
    (by
      have heq : ({ { ck with key := [] } with key := ck.key } : ProtoChainKeyData) = ck := by
        cases ck; rfl
      rw [heq]; exact loopStepBound_nil (mergeChainKeyField depth) ckPoolFieldPhys ckPoolFieldSlots64 ck)
  have h1 := peel_u32 0x08#8 1 (by decide) (by decide) rfl
    (fun (s : ProtoChainKeyData) v => { s with index := v }) ck.index
    (st := emptyChainKey) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h2
  obtain ⟨pk, sk⟩ := bytesValPool_le_of_le64 hk
  exact loopStepBound_mono h1 (by omega) (by omega)

@[expose] def grow104FreshRangePhys (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => grow104FreshPoolPhys start + grow104FreshRangePhys (start + 1) k

@[expose] def grow104FreshRangeSlots64 (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => grow104FreshPoolSlots64 start + grow104FreshRangeSlots64 (start + 1) k

private theorem proto3Bytes_len_le {tag : BitVec 8} {bs : List (BitVec 8)} :
    (encodeProto3Bytes tag bs).length ≤ bs.length + 12 := by
  unfold encodeProto3Bytes; split
  · simp
  · have := spqrEncodeVarint_len_le_11 (BitVec.ofNat 64 bs.length)
    simp only [List.length_append, List.length_singleton]; omega

private theorem proto3U32_len_le {tag : BitVec 8} {v : BitVec 32} :
    (encodeProto3U32 tag v).length ≤ 12 := by
  unfold encodeProto3U32; split
  · simp
  · have := spqrEncodeVarint_len_le_11 (v.zeroExtend 64)
    simp only [List.length_append, List.length_singleton]; omega

theorem encodeMessageKeyList_step (depth : Nat) :
    ∀ (mks : List ProtoMessageKeyData) (acc : ProtoChainData),
      (∀ mk ∈ mks, mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
        mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) →
      LoopStepBound (mergeChainField depth) (chainFreshFieldPhys depth)
        (chainFreshFieldSlots64 depth) acc (encodeMessageKeyList mks)
        { acc with messageKeys := acc.messageKeys ++ mks }
        (3072 * mks.length + grow104FreshRangePhys acc.messageKeys.length mks.length)
        (40 * mks.length + grow104FreshRangeSlots64 acc.messageKeys.length mks.length)
  | [], acc, _ => by
    have heq : ({ acc with messageKeys := acc.messageKeys ++ [] } : ProtoChainData) = acc := by
      cases acc; simp
    rw [heq]
    simpa [encodeMessageKeyList, grow104FreshRangePhys, grow104FreshRangeSlots64] using
      loopStepBound_nil (mergeChainField depth) (chainFreshFieldPhys depth) (chainFreshFieldSlots64 depth) acc
  | mk :: mks, acc, hmks => by
    obtain ⟨hc, hm, hi, hs⟩ := hmks mk (List.mem_cons_self ..)
    have hih := encodeMessageKeyList_step depth mks { acc with messageKeys := acc.messageKeys ++ [mk] }
      (fun x hx => hmks x (List.mem_cons_of_mem _ hx))
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at hih
    have hmk_len64 : (encodeMessageKey mk).length < 2 ^ 64 := by
      unfold encodeMessageKey; simp only [List.length_append]
      have b1 := proto3U32_len_le (tag := 0x08#8) (v := mk.index)
      have b2 := proto3Bytes_len_le (tag := 0x12#8) (bs := mk.cipherKey)
      have b3 := proto3Bytes_len_le (tag := 0x1a#8) (bs := mk.macKey)
      have b4 := proto3Bytes_len_le (tag := 0x22#8) (bs := mk.iv)
      have b5 := proto3Bytes_len_le (tag := 0x2a#8) (bs := mk.seed)
      omega
    have hstep := loopStepBound_cons_key 0x22#8 4 .lengthDelimited (by decide) (by decide) rfl
      (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
        (BitVec.ofNat 64 (encodeMessageKey mk).length) ++ encodeMessageKey mk)
      (p1 := 3072 + grow104FreshPoolPhys acc.messageKeys.length)
      (s1 := 40 + grow104FreshPoolSlots64 acc.messageKeys.length)
      (fun rest => by
        obtain ⟨hd, hp, hs64⟩ := delimited_of_loopStepBound hmk_len64
          (encodeMessageKey_step (depth - 2) mk hc hm hi hs) (encodeMessageKeyList mks ++ rest)
        have hassoc : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
              (BitVec.ofNat 64 (encodeMessageKey mk).length) ++ encodeMessageKey mk) ++
            (encodeMessageKeyList mks ++ rest) =
          CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
              (BitVec.ofNat 64 (encodeMessageKey mk).length) ++ encodeMessageKey mk ++
            (encodeMessageKeyList mks ++ rest) := rfl
        exact ⟨by unfold mergeChainField; rw [hassoc, hd]; rfl,
          by unfold chainFreshFieldPhys; rw [hassoc]; exact Nat.add_le_add_right hp _,
          by unfold chainFreshFieldSlots64; rw [hassoc]; exact Nat.add_le_add_right hs64 _⟩)
      hih
    have henc : encodeMessageKeyList (mk :: mks) =
        (([0x22#8] ++ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
          (BitVec.ofNat 64 (encodeMessageKey mk).length) ++ encodeMessageKey mk)) ++
          encodeMessageKeyList mks) := by simp [encodeMessageKeyList, encodeDelimited, List.append_assoc]
    rw [henc]
    exact loopStepBound_mono hstep (by simp [grow104FreshRangePhys]; omega)
      (by simp [grow104FreshRangeSlots64]; omega)

theorem encodeChainRaw_step (depth : Nat) (ch : ProtoChainData)
    (hsrk : ch.senderRatchetKey.length ≤ 64) (hsrkp : ch.senderRatchetKeyPrivate.length ≤ 64)
    (hck : ∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64)
    (hmks : ∀ mk ∈ ch.messageKeys, mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
      mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) :
    LoopStepBound (mergeChainField depth) (chainFreshFieldPhys depth) (chainFreshFieldSlots64 depth)
      emptyChain (encodeChainRaw ch) ch
      (2304 + 3072 * ch.messageKeys.length + grow104FreshRangePhys 0 ch.messageKeys.length)
      (30 + 40 * ch.messageKeys.length + grow104FreshRangeSlots64 0 ch.messageKeys.length) := by
  have hm_step : LoopStepBound (mergeChainField depth) (chainFreshFieldPhys depth)
      (chainFreshFieldSlots64 depth) { ch with messageKeys := [] }
      (encodeMessageKeyList ch.messageKeys) ch
      (3072 * ch.messageKeys.length + grow104FreshRangePhys 0 ch.messageKeys.length)
      (40 * ch.messageKeys.length + grow104FreshRangeSlots64 0 ch.messageKeys.length) := by
    have h0 := encodeMessageKeyList_step depth ch.messageKeys { ch with messageKeys := [] } hmks
    simp only [List.nil_append, List.length_nil] at h0
    have heq : ({ ch with messageKeys := ch.messageKeys } : ProtoChainData) = ch := by cases ch; rfl
    rwa [heq] at h0
  have hck_step : LoopStepBound (mergeChainField depth) (chainFreshFieldPhys depth)
      (chainFreshFieldSlots64 depth) { ch with chainKey := none, messageKeys := [] }
      (encodeOptChainKey ch.chainKey ++ encodeMessageKeyList ch.messageKeys) ch
      (768 + (3072 * ch.messageKeys.length + grow104FreshRangePhys 0 ch.messageKeys.length))
      (10 + (40 * ch.messageKeys.length + grow104FreshRangeSlots64 0 ch.messageKeys.length)) := by
    cases hopt : ch.chainKey with
    | none =>
      simp only [encodeOptChainKey, List.nil_append]
      have heq : ({ ch with chainKey := none, messageKeys := [] } : ProtoChainData) =
          { ch with messageKeys := [] } := by cases ch; simp at hopt; subst hopt; rfl
      rw [heq]; exact loopStepBound_mono hm_step (by omega) (by omega)
    | some ck =>
      have hck_len64 : (encodeChainKey ck).length < 2 ^ 64 := by
        unfold encodeChainKey; simp only [List.length_append]
        have b1 := proto3U32_len_le (tag := 0x08#8) (v := ck.index)
        have b2 := proto3Bytes_len_le (tag := 0x12#8) (bs := ck.key)
        have hk64 := hck ck hopt; omega
      have henc : encodeOptChainKey (some ck) ++ encodeMessageKeyList ch.messageKeys =
          ([0x1a#8] ++ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodeChainKey ck).length) ++ encodeChainKey ck)) ++
          encodeMessageKeyList ch.messageKeys := by simp [encodeOptChainKey, encodeDelimited, List.append_assoc]
      rw [henc]
      refine loopStepBound_cons_key 0x1a#8 3 .lengthDelimited (by decide) (by decide) rfl
        (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
          (BitVec.ofNat 64 (encodeChainKey ck).length) ++ encodeChainKey ck)
        (st1 := { ch with messageKeys := [] })
        (fun rest => ?_) hm_step
      obtain ⟨hd, hp, hs64⟩ := delimited_of_loopStepBound hck_len64
        (encodeChainKey_step (depth - 2) ck (hck ck hopt)) (encodeMessageKeyList ch.messageKeys ++ rest)
      have hassoc : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodeChainKey ck).length) ++ encodeChainKey ck) ++
          (encodeMessageKeyList ch.messageKeys ++ rest) =
        CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodeChainKey ck).length) ++ encodeChainKey ck ++
          (encodeMessageKeyList ch.messageKeys ++ rest) := rfl
      have hupd : ({ ch with chainKey := some ck, messageKeys := [] } : ProtoChainData) =
          { ch with messageKeys := [] } := by cases ch; simp at hopt; subst hopt; rfl
      exact ⟨by unfold mergeChainField; simp only [Option.getD_none]; rw [hassoc, hd]; simp [hupd],
        by unfold chainFreshFieldPhys; simp only [Option.getD_none]; rw [hassoc]; exact hp,
        by unfold chainFreshFieldSlots64; simp only [Option.getD_none]; rw [hassoc]; exact hs64⟩
  have h2 := peel_bytes 0x12#8 2 (by decide) (by decide) rfl
    (fun (s : ProtoChainData) v => { s with senderRatchetKeyPrivate := v })
    ch.senderRatchetKeyPrivate (by omega)
    (st := { ch with senderRatchetKeyPrivate := [], chainKey := none, messageKeys := [] })
    rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) hck_step
  have h1 := peel_bytes 0x0a#8 1 (by decide) (by decide) rfl
    (fun (s : ProtoChainData) v => { s with senderRatchetKey := v })
    ch.senderRatchetKey (by omega) (st := emptyChain) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h2
  have hraw : encodeChainRaw ch = encodeProto3Bytes 0x0a#8 ch.senderRatchetKey ++
      (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate ++
        (encodeOptChainKey ch.chainKey ++ encodeMessageKeyList ch.messageKeys)) := by
    simp [encodeChainRaw, List.append_assoc]
  rw [← hraw] at h1
  obtain ⟨p1, s1⟩ := bytesValPool_le_of_le64 hsrk
  obtain ⟨p2, s2⟩ := bytesValPool_le_of_le64 hsrkp
  exact loopStepBound_mono h1 (by omega) (by omega)

end LibsignalBinary.Proofs.Protocol.PoolAlloc5a
