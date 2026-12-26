/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` Preamble Pure Helpers (`TopApiPreambleBase`)

Pure `BitVec`, LEB128 (`decodeVarintLoop`), and `msgPreamble` lemmas for `TopApiVDecPreamble` and
`Cli.LinkSpqrPanics` in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiPreambleBase

open CryptoVerification.LibsignalSpqrV1 (
  MAX_VARINT_BYTES_LEN decodeVarintLoop decode_varint msg_preamble msgPreamble
)

private theorem bit7_eq_true_iff_and80_ne (b : BitVec 8) :
    b.getLsbD 7 = true ↔ b &&& 0x80#8 ≠ 0#8 := by
  revert b; decide

private theorem bit7_eq_false_iff_and80_eq (b : BitVec 8) :
    b.getLsbD 7 = false ↔ b &&& 0x80#8 = 0#8 := by
  revert b; decide

private theorem mask7_zeroExtend64 (b : BitVec 8) :
    BitVec.setWidth 64 b &&& 0x7f#64 = (b &&& 0x7f#8).zeroExtend 64 := by
  revert b; decide

theorem varint_acc_step_eq (acc : BitVec 64) (b : BitVec 8) {i : Nat} (hi : i < 10) :
    ((BitVec.zeroExtend 64 b &&& 0x7f#64) <<< ((BitVec.ofNat 64 (7 * i)).toNat % 64)) ||| acc =
      acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i)) := by
  have hmod : (BitVec.ofNat 64 (7 * i)).toNat % 64 = 7 * i := by
    rw [BitVec.toNat_ofNat]; omega
  dsimp only [BitVec.zeroExtend]
  rw [mask7_zeroExtend64, hmod, BitVec.or_comm]

theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem bv64_ofNat_add {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    omega
  · rintro rfl; rfl

theorem lsr32_eq_zero_iff (v : BitVec 64) :
    (v >>> 32 = 0#64) ↔ v.toNat < 2 ^ 32 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at ht
    omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega

theorem mvn_add_rem {k total rem : Nat} (htot : total = 1 + k + rem)
    (hlt : total < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 k) + BitVec.ofNat 64 total = BitVec.ofNat 64 rem := by
  subst htot
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem decodeVarint_done_of_bit7_false {slice0 vtail : List (BitVec 8)}
    {i : Nat} {acc : BitVec 64} {b : BitVec 8}
    (hinv : decodeVarintLoop 0 0#64 slice0 = decodeVarintLoop i acc (b :: vtail))
    (hb : b.getLsbD 7 = false) :
    decode_varint slice0 =
      .ok (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i)), vtail) := by
  have hand : b &&& 0x80#8 = 0#8 := (bit7_eq_false_iff_and80_eq b).mp hb
  unfold decode_varint
  rw [hinv]
  simp [decodeVarintLoop, hand]

theorem decodeVarint_err_of_bit7_true_at_max {slice0 vpref vtail : List (BitVec 8)}
    {i : Nat} {acc : BitVec 64} {b : BitVec 8}
    (hslice : slice0 = vpref ++ (b :: vtail))
    (hvpref : vpref.length = i)
    (hinv : decodeVarintLoop 0 0#64 slice0 = decodeVarintLoop i acc (b :: vtail))
    (hb : b.getLsbD 7 = true)
    (hmax : i + 1 = min 10 slice0.length) :
    decode_varint slice0 = .error .msgDecode := by
  have hand : b &&& 0x80#8 ≠ 0#8 := (bit7_eq_true_iff_and80_ne b).mp hb
  have hlen : slice0.length = i + 1 + vtail.length := by
    rw [hslice, List.length_append, hvpref, List.length_cons]; omega
  unfold decode_varint
  rw [hinv]
  dsimp only [decodeVarintLoop, MAX_VARINT_BYTES_LEN]
  by_cases hi10 : i + 1 = 10
  · simp [hand, hi10]
  · have hvtail0 : vtail.length = 0 := by omega
    cases vtail with
    | nil => simp [hand, hi10, decodeVarintLoop]
    | cons _ _ => simp at hvtail0

theorem decodeVarintLoop_step_of_bit7_true_lt {slice0 vtail : List (BitVec 8)}
    {i : Nat} {acc : BitVec 64} {b : BitVec 8}
    (hinv : decodeVarintLoop 0 0#64 slice0 = decodeVarintLoop i acc (b :: vtail))
    (hb : b.getLsbD 7 = true)
    (hlt : i + 1 < 10) :
    decodeVarintLoop 0 0#64 slice0 =
      decodeVarintLoop (i + 1)
        (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))) vtail := by
  have hand : b &&& 0x80#8 ≠ 0#8 := (bit7_eq_true_iff_and80_ne b).mp hb
  have hne10 : i + 1 ≠ MAX_VARINT_BYTES_LEN := by dsimp [MAX_VARINT_BYTES_LEN]; omega
  rw [hinv]
  simp only [decodeVarintLoop, hand, hne10, ↓reduceIte]

theorem msgPreamble_err_of_epoch_err {version : BitVec 8} {rest1 : List (BitVec 8)}
    (herr : decode_varint rest1 = .error .msgDecode) :
    msgPreamble (version :: rest1) = .error .msgDecode := by
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, herr]

theorem msgPreamble_err_of_epoch_zero {version : BitVec 8}
    {rest1 rest2 : List (BitVec 8)}
    (hepoch : decode_varint rest1 = .ok (0#64, rest2)) :
    msgPreamble (version :: rest1) = .error .msgDecode := by
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, hepoch]

theorem msgPreamble_err_of_index_err {version : BitVec 8}
    {rest1 rest2 : List (BitVec 8)} {epoch : BitVec 64}
    (hepoch : decode_varint rest1 = .ok (epoch, rest2))
    (hnz : epoch ≠ 0#64)
    (herr : decode_varint rest2 = .error .msgDecode) :
    msgPreamble (version :: rest1) = .error .msgDecode := by
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, hepoch, hnz, herr]

theorem msgPreamble_err_of_index_ge32 {version : BitVec 8}
    {rest1 rest2 rest3 : List (BitVec 8)} {epoch index64 : BitVec 64}
    (hepoch : decode_varint rest1 = .ok (epoch, rest2))
    (hnz : epoch ≠ 0#64)
    (hidx : decode_varint rest2 = .ok (index64, rest3))
    (hnlt : ¬ (index64.toNat < 2 ^ 32)) :
    msgPreamble (version :: rest1) = .error .msgDecode := by
  have hnlt' : ¬ (index64.toNat < 4294967296) := hnlt
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, hepoch, hnz, hidx, hnlt']

theorem msgPreamble_ok_of_index_lt32 {version : BitVec 8}
    {rest1 rest2 rest3 : List (BitVec 8)} {epoch index64 : BitVec 64}
    (hepoch : decode_varint rest1 = .ok (epoch, rest2))
    (hnz : epoch ≠ 0#64)
    (hidx : decode_varint rest2 = .ok (index64, rest3))
    (hlt : index64.toNat < 2 ^ 32) :
    msgPreamble (version :: rest1) =
      .ok { version := version, epoch := epoch,
            index := index64.setWidth 32, remaining := rest3 } := by
  have hlt' : index64.toNat < 4294967296 := hlt
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, hepoch, hnz, hidx, hlt']

end LibsignalBinary.Proofs.Spqr.TopApiPreambleBase
