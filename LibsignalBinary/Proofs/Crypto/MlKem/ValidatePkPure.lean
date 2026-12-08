/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPureAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

/-!
# Pure NEON Roundtrip & FIPS 203 Equivalence for `validate_pk_bytes` (`LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure`)

Re-exports the NEON 12-bit chunk deserialization/re-serialization bridges from `ValidatePkPureAux`
and proves the remaining FIPS 203 roundtrip and AdvSIMD instruction bridges for
`mlkem768::incremental::validate_pk_bytes` (`LibsignalBinary`):
1. Re-serializing `reducePolyModQ ekSlice` equals `ekSlice` (`384` B) iff every decoded 12-bit
   coefficient is `< 3329` (`byteEncode12_reducePolyModQ_eq_iff`).
2. Combining the length checks, 4x64-bit `SHA3-256` hash check, and 1184-byte `bcmp` check matches
   `mlkem768Incremental.validPkBytes hdr ek` (`validPkBytes_eq_reencoded_decide`).
3. Pure AdvSIMD instruction evaluator bridges (`evalPure_*`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure

open Arm64 (VReg zipSimdLanes evalSimdDupScalar word32OfBytesLE word64OfBytesLE)
open AtomSep (MachineRegs)
open CryptoGames.MLKEM (
  mlkemQ Poly byteDecodeRaw byteEncode
  mlkem768ValidPk mlkem768Incremental
)
open CryptoGames.SHA3 (sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 lane64 pack2x64 dup8x16 ext_lane16 ext_lane32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdCmhs8h simdSli4s simdSli2d lane16_simdCmhs8h lane32_simdSli4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncode_length getElem_bitsToBytes_of_and_one
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  byteDecodeRaw_byteEncode_getD
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (getLsbD_0xffffffffffffffff_128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  mask32_getLsbD shr_and16_eq_zext lane16_zipSimdLanes lane32_zipSimdLanes
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  getLsbD_decodeCoeff16 decodeCoeff16_chunk_toNat_eq_byteDecodeRaw
)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPureAux (
  reducePolyModQ reducePolyModQ_getD_lt_mlkemQ
)

export LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPureAux (
  cst3bc0Vec reducePolyModQ reducePoly16ModQ reducePolyModQ_size reducePoly16ModQ_size
)
export LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPureAux (
  reducePolyModQ_getD_eq reducePolyModQ_getD_lt_mlkemQ reducePoly16ModQ_getD_eq
  lane16_polyVec128_reducePoly16ModQ_lt deserModQHalfVec
)
export LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPureAux (
  deserModQ_chunk_eq_polyVec128 ser12VecPipe ser12VecPipe_eq_mix ser12StoreBytes_eq_slice
)

/-! ## 1. Modulo-`3329` Roundtrip Characterization (`byteEncode12_reducePolyModQ_eq_iff`) -/

private theorem byteDecodeRaw12_size (ekSlice : List (BitVec 8)) :
    (byteDecodeRaw 12 ekSlice).size = 256 := by
  simp [byteDecodeRaw]

private theorem getElem_byteEncode (d : Nat) (f : Poly) (k b : Nat)
    (hk : k < 32 * d) (hb : b < 8) :
    ((byteEncode d f).getD k 0#8)[b] =
      Nat.testBit (f.getD ((8 * k + b) / d) 0) ((8 * k + b) % d) := by
  unfold byteEncode
  have hk' : k < (Array.ofFn (n := 256 * d) fun ⟨idx, _⟩ =>
      let coeff := f.getD (idx / d) 0
      (coeff >>> (idx % d)) &&& 1).size / 8 := by
    rw [Array.size_ofFn]; omega
  rw [getElem_bitsToBytes_of_and_one _
    (fun idx => f.getD (idx / d) 0 >>> (idx % d))
    (fun idx hidx => by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some,
        Array.getElem_ofFn])
    k b hk' hb, Nat.testBit_shiftRight, Nat.add_zero]

section IrreducibleDecodeRaw
attribute [local irreducible] byteDecodeRaw byteEncode Array.ofFn

private theorem byteEncode12_eq_of_testBit (P : Poly) (bs : List (BitVec 8))
    (hbs : bs.length = 384)
    (hbit : ∀ k < 384, ∀ b < 8,
      Nat.testBit (P.getD ((8 * k + b) / 12) 0) ((8 * k + b) % 12) =
        (bs.getD k 0#8).getLsbD b) :
    byteEncode 12 P = bs := by
  have hlen_enc : (byteEncode 12 P).length = 384 := byteEncode_length 12 P
  apply List.ext_getElem (hlen_enc.trans hbs.symm)
  intro k hk1 hk2
  have hk384 : k < 384 := hbs ▸ hk2
  ext b hb
  have hget_lhs : (byteEncode 12 P).getD k 0#8 = (byteEncode 12 P)[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
  have hget_rhs : bs.getD k 0#8 = bs[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
  rw [← hget_lhs, getElem_byteEncode 12 P k b hk384 hb, hbit k hk384 b hb,
      hget_rhs, BitVec.getLsbD_eq_getElem hb]

private theorem byteEncode12_byteDecodeRaw12 {ekSlice : List (BitVec 8)}
    (hlen : ekSlice.length = 384) :
    byteEncode 12 (byteDecodeRaw 12 ekSlice) = ekSlice := by
  refine byteEncode12_eq_of_testBit (byteDecodeRaw 12 ekSlice) ekSlice hlen ?_
  intro k hk384 b hb
  have hk384_2 : 8 * k + b < 3072 := by omega
  let m := 8 * k + b
  let j := m / 12
  let r := m % 12
  have hj256 : j < 256 := Nat.div_lt_of_lt_mul hk384_2
  have hr12 : r < 12 := Nat.mod_lt m (by decide)
  let c := j / 16
  let i := j % 16
  have hc16 : c < 16 := Nat.div_lt_of_lt_mul (by omega)
  have hi16 : i < 16 := Nat.mod_lt j (by decide)
  have hji : 16 * c + i = j := Nat.div_add_mod j 16
  have hj_lt : 16 * c + i < 256 := by rw [hji]; exact hj256
  have hslice_le : 2 * 12 * (c + 1) ≤ ekSlice.length := by rw [hlen]; omega
  have hdec := decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 ekSlice c i
    (by decide) hi16 hj_lt hslice_le
  rw [hji] at hdec
  have hm_eq : 8 * (24 * c) + (i * 12 + r) = 8 * k + b := by
    have h1 : 12 * j + r = m := Nat.div_add_mod m 12
    change 8 * (24 * c) + (i * 12 + r) = m
    calc 8 * (24 * c) + (i * 12 + r)
        = 12 * (16 * c + i) + r := by omega
      _ = 12 * j + r := by rw [hji]
      _ = m := h1
  rw [← hdec, BitVec.testBit_toNat,
      getLsbD_decodeCoeff16 12 _ i r (by decide) (by simp [hlen]; omega)]
  simp only [hr12, decide_true, Bool.true_and]
  have hlt24 : (i * 12 + r) / 8 < 24 :=
    Nat.div_lt_of_lt_mul (by have := hi16; have := hr12; omega)
  have hsum : 2 * 12 * c + (i * 12 + r) / 8 = k := by
    have hd := congrArg (· / 8) hm_eq
    rw [Nat.mul_add_div (by decide : 0 < 8),
        Nat.mul_add_div (by decide : 0 < 8),
        Nat.div_eq_of_lt hb, Nat.add_zero] at hd
    simpa [Nat.mul_assoc] using hd
  have hsub_get : (((ekSlice.drop (2 * 12 * c)).take (2 * 12)).getD ((i * 12 + r) / 8) 0#8) =
      ekSlice.getD k 0#8 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hlt24, hsum]
  have hrem : (i * 12 + r) % 8 = b := by
    have hr8 := congrArg (· % 8) hm_eq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hr8
    exact hr8
  rw [hsub_get, hrem]

/-- Re-serializing `reducePolyModQ ekSlice` equals `ekSlice` (`384` B) iff all 256 coefficients `< 3329`. -/
theorem byteEncode12_reducePolyModQ_eq_iff {ekSlice : List (BitVec 8)}
    (hlen : ekSlice.length = 384) :
    decide (byteEncode 12 (reducePolyModQ ekSlice) = ekSlice) =
      (List.range 256).all (fun j => decide ((byteDecodeRaw 12 ekSlice).getD j 0 < mlkemQ)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · intro heq j hj
    have hrt := byteDecodeRaw_byteEncode_getD 12 (by decide) (reducePolyModQ ekSlice) j hj
    rw [heq] at hrt
    have hlt : (reducePolyModQ ekSlice).getD j 0 < mlkemQ :=
      reducePolyModQ_getD_lt_mlkemQ ekSlice hj
    have hmod : (reducePolyModQ ekSlice).getD j 0 % 2 ^ 12 = (reducePolyModQ ekSlice).getD j 0 :=
      Nat.mod_eq_of_lt (by have : mlkemQ = 3329 := rfl; omega)
    omega
  · intro hall
    have hred : reducePolyModQ ekSlice = byteDecodeRaw 12 ekSlice := by
      apply Array.ext
      · simp [reducePolyModQ]
      · intro j hj1 hj2
        have hj256 : j < 256 := byteDecodeRaw12_size ekSlice ▸ hj2
        have hlt := hall j hj256
        have hg : (byteDecodeRaw 12 ekSlice)[j] = (byteDecodeRaw 12 ekSlice).getD j 0 := by
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj2, Option.getD_some]
        simp only [reducePolyModQ, Array.getElem_map]
        rw [hg]
        exact Nat.mod_eq_of_lt hlt
    rw [hred]
    exact byteEncode12_byteDecodeRaw12 hlen

end IrreducibleDecodeRaw

/-! ## 2. Equivalence with `mlkem768Incremental.validPkBytes hdr ek` -/

theorem ofNat64_eq_64_iff {n : Nat} (hbnd : n ≤ 2 ^ 64) :
    BitVec.ofNat 64 n = 0x40#64 ↔ n = 64 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at ht
    omega
  · rintro rfl; rfl

theorem ofNat64_eq_1152_iff {n : Nat} (hbnd : n ≤ 2 ^ 64) :
    BitVec.ofNat 64 n = 0x480#64 ↔ n = 1152 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at ht
    omega
  · rintro rfl; rfl

theorem validPkBytes_false_of_hdr_ne {hdr ek : List (BitVec 8)} (hne : hdr.length ≠ 64) :
    mlkem768Incremental.validPkBytes hdr ek = false := by
  simp [CryptoVerification.LibsignalSpqrV1.MlKem.validPkBytes, hne]

theorem validPkBytes_false_of_ek_ne {hdr ek : List (BitVec 8)} (hne : ek.length ≠ 1152) :
    mlkem768Incremental.validPkBytes hdr ek = false := by
  simp [CryptoVerification.LibsignalSpqrV1.MlKem.validPkBytes, hne]

/-- Two 32-byte lists are equal iff their four 64-bit little-endian words at `0, 8, 16, 24` match. -/
theorem eq32_iff_four_word64 {a b : List (BitVec 8)} (ha : a.length = 32) (hb : b.length = 32) :
    a = b ↔
      word64OfBytesLE a 0 = word64OfBytesLE b 0 ∧
      word64OfBytesLE a 8 = word64OfBytesLE b 8 ∧
      word64OfBytesLE a 16 = word64OfBytesLE b 16 ∧
      word64OfBytesLE a 24 = word64OfBytesLE b 24 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h8, h16, h24⟩
    have hbyte : ∀ (off j : Nat), j < 8 →
        word64OfBytesLE a off = word64OfBytesLE b off →
        a.getD (off + j) 0#8 = b.getD (off + j) 0#8 := by
      intro off j hj hw
      have hex := congrArg (fun w : BitVec 64 => (w >>> (8 * j)).truncate 8) hw
      have extr : ∀ xs : List (BitVec 8),
          ((word64OfBytesLE xs off) >>> (8 * j)).truncate 8 = xs.getD (off + j) 0#8 := by
        intro xs
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> try omega
        all_goals (
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp only [word64OfBytesLE, word32OfBytesLE, BitVec.truncate_eq_setWidth,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
          repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
          exact congrArg (xs.getD _ 0#8).getLsbD (by omega)
        )
      rwa [extr a, extr b] at hex
    apply List.ext_getElem (ha.trans hb.symm)
    intro idx hi1 hi2
    have hidx32 : idx < 32 := by omega
    have hg1 : a[idx] = a.getD idx 0#8 := by simp [List.getD_eq_getElem?_getD, hi1]
    have hg2 : b[idx] = b.getD idx 0#8 := by simp [List.getD_eq_getElem?_getD, hi2]
    rw [hg1, hg2]
    by_cases q1 : idx < 8
    · simpa using hbyte 0 idx q1 h0
    · by_cases q2 : idx < 16
      · have := hbyte 8 (idx - 8) (by omega) h8
        rwa [show 8 + (idx - 8) = idx by omega] at this
      · by_cases q3 : idx < 24
        · have := hbyte 16 (idx - 16) (by omega) h16
          rwa [show 16 + (idx - 16) = idx by omega] at this
        · have := hbyte 24 (idx - 24) (by omega) h24
          rwa [show 24 + (idx - 24) = idx by omega] at this

theorem validPkBytes_false_of_hash_ne {hdr ek : List (BitVec 8)}
    (hne : sha3_256List (ek ++ hdr.take 32) ≠ (hdr.drop 32).take 32) :
    mlkem768Incremental.validPkBytes hdr ek = false := by
  unfold CryptoVerification.LibsignalSpqrV1.MlKem.validPkBytes mlkem768Incremental
  dsimp only
  unfold mlkem768ValidPk
  by_cases hlen : (hdr.length != 64 || ek.length != 1152) = true
  · simp [hlen]
  · have hbeq : (sha3_256List (ek ++ hdr.take 32) == (hdr.drop 32).take 32) = false :=
      beq_eq_false_iff_ne.mpr hne
    simp [hlen, hbeq]

private theorem append_inj_of_len {α : Type} {a0 a1 b0 b1 : List α}
    (hlen : a0.length = b0.length) :
    a0 ++ a1 = b0 ++ b1 ↔ a0 = b0 ∧ a1 = b1 := by
  constructor
  · intro h
    have h0 : a0 = b0 := by
      have ht := congrArg (List.take a0.length) h
      rwa [List.take_left, hlen, List.take_left] at ht
    have h1 : a1 = b1 := by
      have hd := congrArg (List.drop a0.length) h
      rwa [List.drop_left, hlen, List.drop_left] at hd
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem append3_eq_iff {α : Type} {a0 a1 a2 b0 b1 b2 : List α}
    (ha0 : a0.length = b0.length) (ha1 : a1.length = b1.length) :
    a0 ++ a1 ++ a2 = b0 ++ b1 ++ b2 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  simp only [List.append_assoc]
  rw [append_inj_of_len ha0, append_inj_of_len ha1]

/-- Exact equivalence between `mlkem768Incremental.validPkBytes hdr ek` (given length & hash checks)
and equality of `ek ++ hdr.take 32` with the 1184-byte re-serialized buffer. -/
theorem validPkBytes_eq_reencoded_decide {hdr ek : List (BitVec 8)}
    (hhdr : hdr.length = 64) (hek : ek.length = 1152)
    (hhash : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    mlkem768Incremental.validPkBytes hdr ek =
      decide (ek ++ hdr.take 32 =
        byteEncode 12 (reducePolyModQ ek0) ++
        byteEncode 12 (reducePolyModQ ek1) ++
        byteEncode 12 (reducePolyModQ ek2) ++
        hdr.take 32) := by
  dsimp only
  set ek0 := (ek.drop 0).take 384
  set ek1 := (ek.drop 384).take 384
  set ek2 := (ek.drop 768).take 384
  have hek0_len : ek0.length = 384 := by simp [ek0, hek]
  have hek1_len : ek1.length = 384 := by simp [ek1, hek]
  have hek2_len : ek2.length = 384 := by simp [ek2, hek]
  have hek_split : ek = ek0 ++ ek1 ++ ek2 := by
    have hdrop2 : ((ek.drop 384).drop 384) = ek2 := by
      dsimp only [ek2]
      rw [List.drop_drop, show 384 + 384 = 768 from rfl]
      symm; exact List.take_of_length_le (by simp [hek])
    have hs1 : ek = ek0 ++ ek.drop 384 := by
      dsimp only [ek0]; rw [List.drop_zero]; exact (List.take_append_drop 384 ek).symm
    have hs2 : ek.drop 384 = ek1 ++ (ek.drop 384).drop 384 :=
      (List.take_append_drop 384 (ek.drop 384)).symm
    rw [hs1, hs2, hdrop2, List.append_assoc]
  unfold CryptoVerification.LibsignalSpqrV1.MlKem.validPkBytes mlkem768Incremental
  dsimp only
  unfold mlkem768ValidPk
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  simp only [hhdr, hek, beq_self_eq_true, bne_self_eq_false, Bool.or_self, Bool.true_and,
    hhash, hr3, List.all_cons, List.all_nil, Bool.and_true]
  rw [show 384 * 0 = 0 from rfl, show 384 * 1 = 384 from rfl, show 384 * 2 = 768 from rfl]
  change ((List.range 256).all (fun j => decide ((byteDecodeRaw 12 ek0).getD j 0 < mlkemQ)) &&
      ((List.range 256).all (fun j => decide ((byteDecodeRaw 12 ek1).getD j 0 < mlkemQ)) &&
       (List.range 256).all (fun j => decide ((byteDecodeRaw 12 ek2).getD j 0 < mlkemQ)))) = _
  rw [← byteEncode12_reducePolyModQ_eq_iff hek0_len,
      ← byteEncode12_reducePolyModQ_eq_iff hek1_len,
      ← byteEncode12_reducePolyModQ_eq_iff hek2_len]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.append_cancel_right_eq]
  conv_rhs => rw [hek_split]
  rw [append3_eq_iff
      (by rw [hek0_len, byteEncode_length])
      (by rw [hek1_len, byteEncode_length])]
  exact ⟨fun ⟨h0, h1, h2⟩ => ⟨h0.symm, h1.symm, h2.symm⟩,
         fun ⟨h0, h1, h2⟩ => ⟨h0.symm, h1.symm, h2.symm⟩⟩

/-! ## 3. Pure AdvSIMD Instruction Evaluator Bridges -/

private theorem some_writeVReg128_congr {pc : BitVec 64} {rb : MachineRegs} {rd : VReg}
    {u v : BitVec 128} (h : u = v) :
    (some (pc + 4#64, rb.writeVReg128 rd u) : Option (BitVec 64 × MachineRegs)) =
      some (pc + 4#64, rb.writeVReg128 rd v) := h ▸ rfl

theorem evalPure_bic8h_0x0d_lsl8 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 22#5 13#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0xf2ff#16)) := rfl

theorem evalPure_simdCmhs8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 7#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmhs8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_zipSimdLanes, lane16_simdCmhs8h]
  set a := lane16 (rb.readVReg128 rn) i
  set b := lane16 (rb.readVReg128 rm) i
  have ha : (a.zeroExtend 128).toNat = a.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  have hb : (b.zeroExtend 128).toNat = b.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  have hule : BitVec.ule (b.zeroExtend 128) (a.zeroExtend 128) = decide (b.toNat ≤ a.toNat) := by
    simp [BitVec.ule, ha, hb]
  rw [hule]; by_cases hle : b.toNat ≤ a.toNat <;> simp [hle]

theorem evalPure_simdSli4s_12 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 5#4 4#3 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSli4s (rb.readVReg128 rd) (rb.readVReg128 rn) 12)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  change lane32 (zipSimdLanes true 32 (rb.readVReg128 rn) (rb.readVReg128 rd) fun a d =>
    let m := ((1#128 <<< 32 - 1#128) <<< 12) &&& (1#128 <<< 32 - 1#128)
    (d &&& ~~~m) ||| (((a <<< 12) &&& (1#128 <<< 32 - 1#128)) &&& m)) i = _
  rw [lane32_zipSimdLanes, lane32_simdSli4s,
      show (1#128 <<< 32 - 1#128) = 0xffffffff#128 from rfl,
      show (1#32 <<< 12 - 1#32) = 0x0fff#32 from rfl]
  have hm12 : ∀ b : Nat, b < 32 → (0x0fff#32).getLsbD b = decide (b < 12) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, mask32_getLsbD, hm12 k hk,
    hk, show k < 128 by omega, decide_true, Bool.true_and]
  by_cases hks : k < 12
  · simp [hks]
  · simp [hks, show k - 12 < 32 by omega, show k - 12 < 128 by omega]

theorem evalPure_simdSli2d_24 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 11#4 0#3 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSli2d (rb.readVReg128 rd) (rb.readVReg128 rn) 24)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  have hzip64 : ∀ (a b : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128),
      zipSimdLanes true 64 a b f =
        (f (a &&& 0xffffffffffffffff#128) (b &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) |||
        ((f ((a >>> 64) &&& 0xffffffffffffffff#128) ((b >>> 64) &&& 0xffffffffffffffff#128) &&&
          0xffffffffffffffff#128) <<< 64) := by
    intro a b f
    dsimp only [zipSimdLanes, Arm64.getSimdLane]
    simp only [↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range']
    rw [show [:128 / 64].size = 2 from rfl, show List.range' 0 2 1 = [0, 1] from rfl]
    dsimp [forIn, forIn', List.forIn', List.forIn'.loop, Id.run, Id.instMonad]
    simp [BitVec.shiftLeft_zero, BitVec.ushiftRight_zero]
  change zipSimdLanes true 64 (rb.readVReg128 rn) (rb.readVReg128 rd) (fun a d =>
    let m := ((1#128 <<< 64 - 1#128) <<< 24) &&& (1#128 <<< 64 - 1#128)
    (d &&& ~~~m) ||| (((a <<< 24) &&& (1#128 <<< 64 - 1#128)) &&& m)) = _
  rw [hzip64, show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl,
      simdSli2d, show (1#64 <<< 24 - 1#64) = 0x00ffffff#64 from rfl]
  have hm24 : ∀ b : Nat, b < 64 → (0x00ffffff#64).getLsbD b = decide (b < 24) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [pack2x64, lane64, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', getLsbD_0xffffffffffffffff_128, hk, decide_true, Bool.true_and]
  by_cases hk64 : k < 64
  · simp only [hk64, ↓reduceIte, decide_true, Bool.true_and, Bool.and_true, hm24 k hk64]
    by_cases hks : k < 24
    · simp [hks]
    · simp [hks, show k - 24 < 64 by omega, show k - 24 < 128 by omega]
  · have hk64' : k - 64 < 64 := by omega
    simp only [hk64, ↓reduceIte, decide_false, hk64', decide_true, Bool.true_and, hm24 (k - 64) hk64']
    by_cases hks : k - 64 < 24
    · simp [hks, show k - 64 < 128 by omega]
    · simp [hks, show k - 64 < 128 by omega, show k - 64 - 24 < 64 by omega,
        show 64 + (k - 64 - 24) = k - 24 by omega]

theorem evalPure_dupScalar_h2 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((lane16 (rb.readVReg128 rn) 2).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdDupScalarPure?, evalSimdDupScalar]
  simp (config := { decide := true }) only [↓reduceIte]
  exact some_writeVReg128_congr (shr_and16_eq_zext (rb.readVReg128 rn) 2)

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure
