/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec.Base64

/-!
# Pure RFC 4648 Section 4 Base64 Properties (`CaseStudies.Base64SimdX86.Proofs.Base64Props`)

Untrusted pure algebraic properties (`Role::Proof`, `0` TCB) of the trusted specification in
[`Spec/Base64.lean`](../Spec/Base64.lean): alphabet bijection, exact encoded length, decoded
output buffer capacity bound, and full `decode (encode bs) = some bs` invertibility.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Base64SimdX86.Proofs.Base64Props

open CaseStudies.Base64SimdX86.Base64

/-- `decode6Bit?` is a left inverse of `encode6Bit` on all 64 6-bit values. -/
theorem decode6Bit_encode6Bit (v : BitVec 6) : decode6Bit? (encode6Bit v) = some v := by
  revert v; decide

/-- `encode6Bit` is a right inverse of `decode6Bit?` on all 256 byte values. -/
theorem encode6Bit_decode6Bit (b : BitVec 8) (v : BitVec 6)
    (h : decode6Bit? b = some v) : encode6Bit v = b := by
  revert b v h; decide

/-- No encoded Base64 alphabet byte equals the `'='` padding byte. -/
theorem encode6Bit_ne_padByte (v : BitVec 6) : (encode6Bit v == padByte) = false := by
  revert v; decide

/-- `Base64.encode` always outputs exactly `encodedLen bs.length` bytes. -/
theorem encode_length (bs : List (BitVec 8)) : (encode bs).length = encodedLen bs.length := by
  match bs with
  | [] => rfl
  | [_] => simp [encode, encodedLen]
  | [_, _] => simp [encode, encodedLen]
  | b0 :: b1 :: b2 :: rest =>
    have ih := encode_length rest
    simp only [encode, encodeTriplet, List.cons_append, List.nil_append, List.length_cons,
      encodedLen] at ih ⊢
    omega

/-- Whenever `Base64.decode src = some out`, `out.length ≤ decodedBufCap src.length`. -/
theorem decode_length_le_bufCap (src out : List (BitVec 8)) (h : decode src = some out) :
    out.length ≤ decodedBufCap src.length := by
  match src with
  | [] =>
    simp only [decode, Option.some.injEq] at h
    subst h; simp [decodedBufCap]
  | [_] | [_, _] | [_, _, _] =>
    simp [decode] at h
  | [c0, c1, c2, c3] =>
    simp only [decode] at h
    cases h0 : decode6Bit? c0 <;> simp only [h0] at h
    · contradiction
    cases h1 : decode6Bit? c1 <;> simp only [h1] at h
    · contradiction
    by_cases hp2 : (c2 == padByte) = true
    · simp only [hp2, ↓reduceIte] at h
      by_cases hp3 : (c3 == padByte) = true
      · simp only [hp3, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [decodedBufCap]
      · simp only [hp3, Bool.false_eq_true, ↓reduceIte] at h; contradiction
    · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : decode6Bit? c2 <;> simp only [h2] at h
      · contradiction
      by_cases hp3 : (c3 == padByte) = true
      · simp only [hp3, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [decodedBufCap]
      · simp only [hp3, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : decode6Bit? c3 <;> simp only [h3] at h
        · contradiction
        simp only [Option.some.injEq] at h
        subst h; simp [decodeQuadBytes, decodedBufCap]
  | c0 :: c1 :: c2 :: c3 :: r0 :: rest =>
    simp only [decode] at h
    cases h0 : decode6Bit? c0 <;> simp only [h0] at h
    · contradiction
    cases h1 : decode6Bit? c1 <;> simp only [h1] at h
    · contradiction
    cases h2 : decode6Bit? c2 <;> simp only [h2] at h
    · contradiction
    cases h3 : decode6Bit? c3 <;> simp only [h3] at h
    · contradiction
    cases hrest : decode (r0 :: rest) <;> simp only [hrest, Option.map_none, Option.map_some] at h
    · contradiction
    rename_i tail
    simp only [Option.some.injEq] at h
    subst h
    have ih := decode_length_le_bufCap (r0 :: rest) tail hrest
    simp only [decodeQuadBytes, List.cons_append, List.nil_append, List.length_cons,
      decodedBufCap] at ih ⊢
    omega

private theorem roundtrip_b1 (b0 : BitVec 8) :
    (BitVec.zeroExtend 8 ((b0 >>> 2).truncate 6) <<< 2 |||
     BitVec.zeroExtend 8 (((b0 &&& 0x03#8) <<< 4).truncate 6) >>> 4) = b0 := by
  revert b0; decide

private theorem roundtrip_b2_0 (b0 b1 : BitVec 8) :
    (BitVec.zeroExtend 8 ((b0 >>> 2).truncate 6) <<< 2 |||
     BitVec.zeroExtend 8 ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6) >>> 4) = b0 := by
  ext i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | simp_all

private theorem roundtrip_b2_1 (b0 b1 : BitVec 8) :
    (BitVec.zeroExtend 8 ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6) <<< 4 |||
     BitVec.zeroExtend 8 (((b1 &&& 0x0F#8) <<< 2).truncate 6) >>> 2) = b1 := by
  ext i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | simp_all

private theorem roundtrip_b3_1 (b0 b1 b2 : BitVec 8) :
    (BitVec.zeroExtend 8 ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6) <<< 4 |||
     BitVec.zeroExtend 8 ((((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6) >>> 2) = b1 := by
  ext i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | simp_all

private theorem roundtrip_b3_2 (b1 b2 : BitVec 8) :
    (BitVec.zeroExtend 8 ((((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6) <<< 6 |||
     BitVec.zeroExtend 8 ((b2 &&& 0x3F#8).truncate 6)) = b2 := by
  ext i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | simp_all

/-- Full round-trip invertibility of `Base64.decode` after `Base64.encode`. -/
theorem decode_encode (bs : List (BitVec 8)) : decode (encode bs) = some bs := by
  match bs with
  | [] => rfl
  | [b0] =>
    simp only [encode, decode, decode6Bit_encode6Bit, beq_self_eq_true, ↓reduceIte,
      roundtrip_b1]
  | [b0, b1] =>
    simp only [encode, decode, decode6Bit_encode6Bit, encode6Bit_ne_padByte, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, roundtrip_b2_0, roundtrip_b2_1]
  | b0 :: b1 :: b2 :: rest =>
    have ih := decode_encode rest
    cases rest with
    | nil =>
      simp only [encode, encodeTriplet, List.append_nil, decode, decode6Bit_encode6Bit,
        encode6Bit_ne_padByte, Bool.false_eq_true, ↓reduceIte, decodeQuadBytes,
        roundtrip_b2_0, roundtrip_b3_1, roundtrip_b3_2]
    | cons r0 rs =>
      have hne_nil : encode (r0 :: rs) ≠ [] := by
        cases rs with
        | nil => simp [encode]
        | cons r1 rs' =>
          cases rs' <;> simp [encode, encodeTriplet]
      match hrest : encode (r0 :: rs) with
      | [] => exact absurd hrest hne_nil
      | e0 :: es =>
        rw [hrest] at ih
        simp only [encode, encodeTriplet, List.cons_append, List.nil_append]
        rw [hrest]
        simp only [decode, decode6Bit_encode6Bit, ih, Option.map_some, decodeQuadBytes,
          List.cons_append, List.nil_append, roundtrip_b2_0, roundtrip_b3_1, roundtrip_b3_2]

end CaseStudies.Base64SimdX86.Proofs.Base64Props

end
