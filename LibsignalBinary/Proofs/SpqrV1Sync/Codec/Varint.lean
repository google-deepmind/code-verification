/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.SpqrV1Sync.Codec.VarintPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ProtoCodecRoundTrip

set_option autoImplicit false

/-!
# `Proto.decodeVarint` Round-Trip

Re-exports `LibsignalBinary.Proofs.SpqrV1Sync.Codec.VarintPure` and proves
`proto_decodeVarint_encodeVarint`.
-/

public section

namespace CryptoVerification.SpqrV1Sync.Codec

open CryptoVerification.LibsignalSpqrV1 hiding WireType DecodeErr decodeVarint encodeVarint

private theorem or_80_truncate8_and_7f (a : BitVec 64) :
    (a.truncate 8 ||| 0x80#8) = ((a &&& 0x7F#64) ||| 0x80#64).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi8
  match i, hi8 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hi8 => omega

private theorem protoEncodeVarintAux_eq_codec_of_lt (fuel : Nat) (a : BitVec 64)
    (hbound : a >>> (7 * fuel) < 0x80#64) :
    Proto.encodeVarintAux (fuel + 1) a =
      CryptoVerification.LibsignalProtoCodec.encodeVarintAux (fuel + 1) a := by
  induction fuel generalizing a with
  | zero =>
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at hbound
    have h' : a.toNat < 0x80 := BitVec.lt_def.mp hbound
    simp only [Proto.encodeVarintAux, CryptoVerification.LibsignalProtoCodec.encodeVarintAux,
      hbound, h', ↓reduceIte]
  | succ fuel ih =>
    rw [Proto.encodeVarintAux, CryptoVerification.LibsignalProtoCodec.encodeVarintAux]
    have hlt_iff : (a < 0x80#64) ↔ (a.toNat < 0x80) := BitVec.lt_def
    by_cases h : a < 0x80#64
    · have h' : a.toNat < 0x80 := hlt_iff.mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ a.toNat < 0x80 := fun hc => h (hlt_iff.mpr hc)
      have hb' : (a >>> 7) >>> (7 * fuel) < 0x80#64 := by
        have hsh : (a >>> 7) >>> (7 * fuel) = a >>> (7 * (fuel + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
            ← Nat.pow_add]
          congr 2; omega
        rw [hsh]; exact hbound
      simp only [h, h', ↓reduceIte, or_80_truncate8_and_7f a, ih (a >>> 7) hb']
      rfl

private theorem protoEncodeVarint_eq_codec (a : BitVec 64) :
    Proto.encodeVarint a = CryptoVerification.LibsignalProtoCodec.encodeVarint a := by
  refine protoEncodeVarintAux_eq_codec_of_lt 9 a ?_
  change a >>> 63 < 0x80#64
  bv_omega

private theorem bitvec8_lt_0x80_iff (b : BitVec 8) :
    (b < 0x80#8) ↔ b.toNat ≤ 0x7F := by
  bv_omega

private theorem bitvec8_ge_0x02_iff (b : BitVec 8) :
    (b ≥ 0x02#8) ↔ 0x02 ≤ b.toNat := by
  bv_omega

private theorem proto_decodeVarintAux_toOption (fuel idx : Nat) (acc : BitVec 64)
    (bs : List (BitVec 8)) (hfuel : fuel + idx = 10) (hidx : idx < 10) :
    (Proto.decodeVarintAux fuel idx acc bs).toOption =
      CryptoVerification.LibsignalProtoCodec.decodeVarintAux idx acc bs := by
  induction fuel generalizing idx acc bs with
  | zero => omega
  | succ fuel ih =>
    cases bs with
    | nil =>
      simp [Proto.decodeVarintAux, CryptoVerification.LibsignalProtoCodec.decodeVarintAux,
        Except.toOption]
    | cons b rest =>
      have hshift : ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7)) =
          ((b &&& 0x7F).zeroExtend 64 <<< (7 * idx)) := by
        rw [Nat.mul_comm]
        rfl
      by_cases h9 : idx = 9
      · subst h9
        have hfuel0 : fuel = 0 := by omega
        subst hfuel0
        simp only [Proto.decodeVarintAux, CryptoVerification.LibsignalProtoCodec.decodeVarintAux,
          beq_self_eq_true, ↓reduceIte, true_and]
        by_cases hb2 : 0x02 ≤ b.toNat
        · have hb2' : b ≥ 0x02#8 := (bitvec8_ge_0x02_iff b).mpr hb2
          simp [hb2, hb2', Except.toOption]
        · have hb2' : ¬ (b ≥ 0x02#8) := fun h => hb2 ((bitvec8_ge_0x02_iff b).mp h)
          have hb_lt : b.toNat ≤ 0x7F := by
            change ¬ (2 ≤ b.toNat) at hb2
            omega
          simp [hb2, hb2', hb_lt, Except.toOption]
      · have h9_beq : (idx == 9) = false := beq_false_of_ne h9
        simp only [Proto.decodeVarintAux, CryptoVerification.LibsignalProtoCodec.decodeVarintAux,
          h9_beq, Bool.false_eq_true, ↓reduceIte, h9, false_and, hshift]
        by_cases hlt : b.toNat ≤ 0x7F
        · have hlt' : b < 0x80#8 := (bitvec8_lt_0x80_iff b).mpr hlt
          simp [hlt, hlt', Except.toOption]
        · have hlt' : ¬ (b < 0x80#8) := fun h => hlt ((bitvec8_lt_0x80_iff b).mp h)
          simp only [hlt, hlt', ↓reduceIte]
          exact ih (idx + 1) (acc ||| ((b &&& 0x7F).zeroExtend 64 <<< (7 * idx))) rest
            (by omega) (by omega)

private theorem proto_decodeVarint_toOption (bs : List (BitVec 8)) :
    (Proto.decodeVarint bs).toOption = CryptoVerification.LibsignalProtoCodec.decodeVarint bs :=
  proto_decodeVarintAux_toOption 10 0 0#64 bs rfl (by decide)

theorem proto_decodeVarint_encodeVarint (v : BitVec 64) (rest : Bytes) :
    Proto.decodeVarint (Proto.encodeVarint v ++ rest) = .ok (v, rest) := by
  have h1 := proto_decodeVarint_toOption (Proto.encodeVarint v ++ rest)
  rw [protoEncodeVarint_eq_codec v,
    CryptoVerification.LibsignalProtoCodec.decodeVarint_encodeVarint] at h1
  rw [protoEncodeVarint_eq_codec v]
  revert h1
  generalize Proto.decodeVarint (CryptoVerification.LibsignalProtoCodec.encodeVarint v ++ rest) = r
  cases r <;> simp [Except.toOption]

end CryptoVerification.SpqrV1Sync.Codec
