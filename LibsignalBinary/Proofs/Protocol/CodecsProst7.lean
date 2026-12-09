/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Protocol.CodecsProst2

/-!
# Pure Varint-Advance Helpers (`Protocol.CodecsProst7`)

Retains the pure 1-byte and multi-byte varint cursor-advance lemmas used by downstream
`Protocol` proofs in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst7

open CryptoVerification.LibsignalProtoCodec (decodeVarint)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  decodeVarintAux_suffix signExtend64_of_bit7_false decAux decAux_false
)

theorem cursor_adv1 (b0 : BitVec 8) (rest0 : List (BitVec 8))
    (hbs_lt : (b0 :: rest0).length < 2 ^ 64) :
    BitVec.ofNat 64 (b0 :: rest0).length - 1#64 = BitVec.ofNat 64 rest0.length ∧
      (b0 :: rest0).length - rest0.length = 1 := by
  have hl : (b0 :: rest0).length = rest0.length + 1 := rfl
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  have hle : 1#64 ≤ BitVec.ofNat 64 (b0 :: rest0).length := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]; omega
  rw [BitVec.toNat_sub_of_le hle]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
    Nat.mod_eq_of_lt (by omega : rest0.length < 2 ^ 64)]
  omega

theorem decodeVarint_1byte_ok {b0 : BitVec 8} (rest0 : List (BitVec 8))
    (hb0 : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest0) = some (b0.signExtend 64, rest0) := by
  have h0 : decodeVarint (b0 :: rest0) = decAux 0 0 (b0 :: rest0) := rfl
  rw [h0, decAux_false (by omega) (by omega) hb0, signExtend64_of_bit7_false hb0]; simp

theorem decodeVarint_some_adv {bs bs' : List (BitVec 8)} {val : BitVec 64}
    (hdec : decodeVarint bs = some (val, bs')) (hbs_lt : bs.length < 2 ^ 64) :
    let k := bs.length - bs'.length
    bs'.length ≤ bs.length ∧
      ¬ (BitVec.ofNat 64 bs.length < BitVec.ofNat 64 k) ∧
      BitVec.ofNat 64 bs.length - BitVec.ofNat 64 k = BitVec.ofNat 64 bs'.length := by
  obtain ⟨k0, _, hk0_le, rfl⟩ := decodeVarintAux_suffix bs 0 0 val bs' hdec
  have hdlen : (bs.drop k0).length = bs.length - k0 := List.length_drop
  dsimp only; rw [show bs.length - (bs.drop k0).length = k0 by rw [hdlen]; omega, hdlen]
  have hk0_lt : k0 < 2 ^ 64 := by omega
  have hle_bv : BitVec.ofNat 64 k0 ≤ BitVec.ofNat 64 bs.length := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt hbs_lt]
    exact hk0_le
  refine ⟨by omega, fun hlt => ?_, ?_⟩
  · have h1 := BitVec.lt_def.mp hlt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hk0_lt] at h1; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt (by omega : bs.length - k0 < 2 ^ 64)]

end LibsignalBinary.Proofs.Protocol.CodecsProst7
