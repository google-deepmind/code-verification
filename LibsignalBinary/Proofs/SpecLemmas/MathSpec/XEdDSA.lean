/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.MathSpec.XEdDSA
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Equivalence Proofs for Standalone XEdDSA (`SpecLemmas.MathSpec.XEdDSA`)

Proves bit-for-bit equality between the standalone zero-stub XEdDSA specification
(`LibsignalBinary/Specifications/MathSpec/XEdDSA.lean`) and the 33-field `SignalPqxdh.Primitives`
version (`LibsignalBinary/Specifications/CryptoGames/XEdDSA.lean`):
* `sha512Bytes_eq_sha512Ref`: standalone FIPS 180-4 SHA-512 agrees identically with
  `SignalPqxdh.sha512Ref realXeddsaPrimsBase`;
* `edBaseMul_eq_doubleScalarMulBasepoint`: direct `edSmul s edBasepoint` equals
  `realXeddsaPrims.doubleScalarMulBasepoint zero32 edDummy x` for every reduced scalar;
* `xeddsaSignStandalone_eq_realXeddsaSign` and `xeddsaSignVecStandalone_eq_realXeddsaSignVec`:
  exact equality for all inputs `(sk, m, rand)`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.SpecLemmas.MathSpec.XEdDSA

open CryptoGames.XEdDSA (
  u8Vec realScalarMul realScalarAdd realXeddsaPrimsBase realXeddsaPrims
  realXeddsaSign realXeddsaSignVec
)
open CryptoVerification.MathSpec.XEdDSA (
  fitBytes clampScalar32 sha512InitState sha512Pad sha512Bytes
  realXEdDSAPrims leBytesNat natToLeBytes32 xeddsaSign xeddsaSignStandalone xeddsaSignVecStandalone
)
open VerifiedLibraries.Common (
  EdPoint edAdd edBasepoint edOrderL edSmul edZero edExtToAffine edExtZero
  leBytesToNat natToLeBytes
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edExtToAffine_edExtZero edOnCurve_edBasepoint edOnCurve_edSmul edZero_edAdd
  edOrderL_lt_two_pow_256
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt
)

theorem fitBytes_eq_fitBytesRef (n : Nat) (bs : List UInt8) :
    fitBytes n bs = SignalPqxdh.fitBytesRef n bs := rfl

theorem clampScalar32_eq_clampScalar25519 (sk : List UInt8) :
    clampScalar32 sk = SignalPqxdh.clampScalar25519 sk := rfl

theorem sha512Bytes_eq_sha512Ref (msg : List UInt8) :
    sha512Bytes msg = SignalPqxdh.sha512Ref realXeddsaPrimsBase msg := rfl

private theorem u8Vec_map_ofBitVec {n : Nat} {bs : List (BitVec 8)} (hlen : bs.length = n) :
    (u8Vec n (bs.map UInt8.ofBitVec)).toList = bs := by
  unfold u8Vec
  have hmap : (bs.map UInt8.ofBitVec).map UInt8.toBitVec = bs := by
    rw [List.map_map]
    change bs.map (fun b => b) = bs
    exact List.map_id bs
  change ((bs.map UInt8.ofBitVec).map UInt8.toBitVec ++ List.replicate n 0#8).take n = bs
  rw [hmap, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem leBytesToNat_u8Vec_natToLeBytes32_mod (x : Nat) :
    leBytesToNat (u8Vec 32 (natToLeBytes32 (x % edOrderL))).toList = x % edOrderL := by
  unfold natToLeBytes32
  have hlen : (natToLeBytes 32 (x % edOrderL)).length = 32 := by simp [natToLeBytes]
  rw [u8Vec_map_ofBitVec hlen]
  have hpos : 0 < edOrderL := by unfold edOrderL; decide
  have hpow : (2 : Nat) ^ 256 = 256 ^ 32 := by decide
  have hlt : x % edOrderL < 256 ^ 32 := by
    rw [← hpow]
    exact lt_trans (Nat.mod_lt x hpos) edOrderL_lt_two_pow_256
  exact leBytesToNat_natToLeBytes_of_lt hlt

private theorem leBytesToNat_u8Vec_zero32 :
    leBytesToNat (u8Vec 32 (List.replicate 32 (0 : UInt8))).toList = 0 := by
  decide

private theorem edSmul_zero (P : EdPoint) : edSmul 0 P = edZero := by
  unfold edSmul
  exact edExtToAffine_edExtZero

theorem edBaseMul_eq_doubleScalarMulBasepoint (edDummy : EdPoint) (x : Nat) :
    realXEdDSAPrims.edBaseMul (x % edOrderL) =
      realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 (0 : UInt8)) edDummy
        (natToLeBytes32 (x % edOrderL)) := by
  unfold realXEdDSAPrims realXeddsaPrims realXeddsaPrimsBase
  dsimp only
  rw [leBytesToNat_u8Vec_zero32, edSmul_zero, leBytesToNat_u8Vec_natToLeBytes32_mod]
  have hpos : 0 < edOrderL := by unfold edOrderL; decide
  have hlt : x % edOrderL < 2 ^ 256 := lt_trans (Nat.mod_lt x hpos) edOrderL_lt_two_pow_256
  exact (edZero_edAdd (edOnCurve_edSmul hlt edOnCurve_edBasepoint)).symm

private theorem realScalarAdd_realScalarMul_eq (h a r : Nat) :
    realScalarAdd (realScalarMul (natToLeBytes32 (h % edOrderL)) (natToLeBytes32 (a % edOrderL)))
      (natToLeBytes32 (r % edOrderL)) =
    natToLeBytes32 ((h % edOrderL * (a % edOrderL) + r % edOrderL) % edOrderL) := by
  unfold realScalarAdd realScalarMul
  rw [leBytesToNat_u8Vec_natToLeBytes32_mod, leBytesToNat_u8Vec_natToLeBytes32_mod]
  change (natToLeBytes 32
      ((leBytesToNat (u8Vec 32 (natToLeBytes32 ((h % edOrderL * (a % edOrderL)) % edOrderL))).toList +
        leBytesToNat (u8Vec 32 (natToLeBytes32 (r % edOrderL))).toList) % edOrderL)).map
      UInt8.ofBitVec = _
  rw [leBytesToNat_u8Vec_natToLeBytes32_mod, leBytesToNat_u8Vec_natToLeBytes32_mod,
    Nat.mod_add_mod]
  rfl

/-- Bit-for-bit equality between standalone zero-stub `xeddsaSignStandalone` and
`CryptoGames.XEdDSA.realXeddsaSign` for all `(sk, m, rand)`. -/
theorem xeddsaSignStandalone_eq_realXeddsaSign (sk m rand : List UInt8) :
    xeddsaSignStandalone sk m rand = realXeddsaSign sk m rand := by
  unfold xeddsaSignStandalone xeddsaSign realXeddsaSign
  dsimp only
  have hsha : ∀ msg, realXEdDSAPrims.sha512 msg = realXeddsaPrims.sha512 msg :=
    fun msg => sha512Bytes_eq_sha512Ref msg
  have ha_eq : realXeddsaPrims.scalarFromBytesModOrder (SignalPqxdh.clampScalar25519 sk) =
      natToLeBytes32 (leBytesNat 32 (clampScalar32 sk) % realXEdDSAPrims.scalarOrder) := rfl
  have hr_eq : realXeddsaPrims.scalarFromWide
      (realXeddsaPrims.sha512
        (([0xFE] ++ List.replicate 31 (0xFF : UInt8)) ++ SignalPqxdh.clampScalar25519 sk ++ m ++
          SignalPqxdh.fitBytesRef 64 rand)) =
      natToLeBytes32
        (leBytesNat 64 (realXEdDSAPrims.sha512
          (([0xFE] ++ List.replicate 31 (0xFF : UInt8)) ++ clampScalar32 sk ++ m ++ fitBytes 64 rand)) %
          realXEdDSAPrims.scalarOrder) := rfl
  set edDummy := (realXeddsaPrims.montToEd (realXeddsaPrims.x25519Base (List.replicate 32 0)) 0).getD edZero
  set aNat := leBytesNat 32 (clampScalar32 sk)
  set capA := realXEdDSAPrims.compressPoint (realXEdDSAPrims.edBaseMul (aNat % edOrderL))
  have hcapA :
      realXeddsaPrims.compress
        (realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 0) edDummy
          (realXeddsaPrims.scalarFromBytesModOrder (SignalPqxdh.clampScalar25519 sk))) = capA := by
    rw [ha_eq]
    change realXEdDSAPrims.compressPoint
        (realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 0) edDummy
          (natToLeBytes32 (aNat % edOrderL))) =
      realXEdDSAPrims.compressPoint (realXEdDSAPrims.edBaseMul (aNat % edOrderL))
    rw [← edBaseMul_eq_doubleScalarMulBasepoint edDummy aNat]
  set rNat := leBytesNat 64
    (realXEdDSAPrims.sha512
      (([0xFE] ++ List.replicate 31 (0xFF : UInt8)) ++ clampScalar32 sk ++ m ++ fitBytes 64 rand))
  set capR := realXEdDSAPrims.compressPoint (realXEdDSAPrims.edBaseMul (rNat % edOrderL))
  have hcapR :
      realXeddsaPrims.compress
        (realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 0) edDummy
          (realXeddsaPrims.scalarFromWide
            (realXeddsaPrims.sha512
              (([0xFE] ++ List.replicate 31 (0xFF : UInt8)) ++ SignalPqxdh.clampScalar25519 sk ++ m ++
                SignalPqxdh.fitBytesRef 64 rand)))) = capR := by
    rw [hr_eq]
    change realXEdDSAPrims.compressPoint
        (realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 0) edDummy
          (natToLeBytes32 (rNat % edOrderL))) =
      realXEdDSAPrims.compressPoint (realXEdDSAPrims.edBaseMul (rNat % edOrderL))
    rw [← edBaseMul_eq_doubleScalarMulBasepoint edDummy rNat]
  set hNat := leBytesNat 64 (realXEdDSAPrims.sha512 (capR ++ capA ++ m))
  rw [hcapA, hcapR, ha_eq, hr_eq]
  have hh_eq : realXeddsaPrims.scalarFromWide (realXeddsaPrims.sha512 (capR ++ capA ++ m)) =
      natToLeBytes32 (hNat % edOrderL) := rfl
  rw [hh_eq]
  change capR ++
      (natToLeBytes32 ((hNat % edOrderL * (aNat % edOrderL) + rNat % edOrderL) % edOrderL)).take 31 ++
      [((natToLeBytes32 ((hNat % edOrderL * (aNat % edOrderL) + rNat % edOrderL) % edOrderL)).getD 31 0 &&& 0x7F) |||
        (capA.getD 31 0 &&& 0x80)] =
    capR ++
      (realScalarAdd (realScalarMul (natToLeBytes32 (hNat % edOrderL)) (natToLeBytes32 (aNat % edOrderL)))
        (natToLeBytes32 (rNat % edOrderL))).take 31 ++
      [((realScalarAdd (realScalarMul (natToLeBytes32 (hNat % edOrderL)) (natToLeBytes32 (aNat % edOrderL)))
        (natToLeBytes32 (rNat % edOrderL))).getD 31 0 &&& 0x7F) |||
        (capA.getD 31 0 &&& 0x80)]
  rw [realScalarAdd_realScalarMul_eq]

/-- Bit-for-bit equality for the `BitVec 8` vector adapter. -/
theorem xeddsaSignVecStandalone_eq_realXeddsaSignVec
    (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (rand : List.Vector (BitVec 8) 64) :
    xeddsaSignVecStandalone sk m rand = realXeddsaSignVec sk m rand := by
  apply Subtype.ext
  unfold xeddsaSignVecStandalone realXeddsaSignVec u8Vec
  dsimp only
  rw [xeddsaSignStandalone_eq_realXeddsaSign]

end LibsignalBinary.Proofs.SpecLemmas.MathSpec.XEdDSA
