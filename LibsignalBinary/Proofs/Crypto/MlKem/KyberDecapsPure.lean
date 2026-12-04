/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure -- proof-setup: allow-public-import

/-!
# Pure Pipeline Assembly for Round-3 Kyber-1024 Decapsulation (`KyberDecapsPure`)

Pure slice-partition, `indCpaDecrypt 4 11 5` 4-way unfolding, `Kyber1024DecapsTerminates` matrix-seed
projection, and end-to-end `kyber1024Decaps` / `kyber1024DecapsVec` assembly theorems for
`neon::kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (
  Poly byteDecodeMod polyAdd polySub polyNtt polyInvNtt
  compressAndEncode decodeAndDecompress samplePolyCbd2
  sampleNtt sampleMatrixWith vecDotNtt
  Shake128MatrixTerminates Kyber1024DecapsTerminates
  indCpaEncryptWith indCpaDecrypt kyber1024DecapsWith kyber1024Decaps
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length compressAndEncode_length
  kyber1024Decaps_eq_with kyber1024DecapsVec kyber1024DecapsVec_toList
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (
  array_ofFn4_eq take_self_of_len drop_take_subslice indCpaEncryptWith_4_11_5_eq
)

/-! ## 1. `sk` (`3168` B) & `ct` (`1568` B) Slice Projections -/

theorem skPke_subslice_384 (skL : List (BitVec 8)) (i : Nat) (hi : i < 4) :
    ((skL.take 1536).drop (384 * i)).take 384 = (skL.drop (384 * i)).take 384 := by
  have h0 : skL.take 1536 = (skL.drop 0).take 1536 := rfl
  rw [h0, drop_take_subslice skL 0 1536 (384 * i) 384 (by omega), Nat.zero_add]

theorem sk_pk_subslice_384 (skL : List (BitVec 8)) (i : Nat) (hi : i < 4) :
    (((skL.drop 1536).take 1568).drop (384 * i)).take 384 =
      (skL.drop (1536 + 384 * i)).take 384 :=
  drop_take_subslice skL 1536 1568 (384 * i) 384 (by omega)

theorem sk_pk_rho_eq (skL : List (BitVec 8)) :
    (((skL.drop 1536).take 1568).drop 1536).take 32 = (skL.drop 3072).take 32 :=
  drop_take_subslice skL 1536 1568 1536 32 (by omega)

/-- `Kyber1024DecapsTerminates sk.toList` gives `Shake128MatrixTerminates` on the embedded `pk`
    matrix seed `(((sk.toList.drop 1536).take 1568).drop 1536).take 32`. -/
theorem kyber1024DecapsTerminates_pk_rho {skL : List (BitVec 8)}
    (hterm : Kyber1024DecapsTerminates skL) :
    Shake128MatrixTerminates ((((skL.drop 1536).take 1568).drop 1536).take 32) 4 := by
  rw [sk_pk_rho_eq]
  exact hterm

/-! ## 2. Explicit 4-Component Characterization of `indCpaDecrypt 4 11 5` -/

theorem indCpaDecrypt_4_11_5_eq (skL ctL : List (BitVec 8)) :
    let sHat0 := byteDecodeMod 12 ((skL.drop 0).take 384)
    let sHat1 := byteDecodeMod 12 ((skL.drop 384).take 384)
    let sHat2 := byteDecodeMod 12 ((skL.drop 768).take 384)
    let sHat3 := byteDecodeMod 12 ((skL.drop 1152).take 384)
    let sHat := #[sHat0, sHat1, sHat2, sHat3]
    let uHat0 := polyNtt (decodeAndDecompress 11 ((ctL.drop 0).take 352))
    let uHat1 := polyNtt (decodeAndDecompress 11 ((ctL.drop 352).take 352))
    let uHat2 := polyNtt (decodeAndDecompress 11 ((ctL.drop 704).take 352))
    let uHat3 := polyNtt (decodeAndDecompress 11 ((ctL.drop 1056).take 352))
    let uHat := #[uHat0, uHat1, uHat2, uHat3]
    let vPoly := decodeAndDecompress 5 ((ctL.drop 1408).take 160)
    let wPoly := polySub vPoly (polyInvNtt (vecDotNtt 4 sHat uHat))
    indCpaDecrypt 4 11 5 (skL.take 1536) ctL = compressAndEncode 1 wPoly := by
  dsimp only
  unfold indCpaDecrypt
  dsimp only
  have hsHat :
      (Array.ofFn (n := 4) fun ⟨i, _⟩ => byteDecodeMod 12 (((skL.take 1536).drop (384 * i)).take 384)) =
        #[byteDecodeMod 12 ((skL.drop 0).take 384),
          byteDecodeMod 12 ((skL.drop 384).take 384),
          byteDecodeMod 12 ((skL.drop 768).take 384),
          byteDecodeMod 12 ((skL.drop 1152).take 384)] := by
    rw [array_ofFn4_eq]
    simp only [skPke_subslice_384 skL 0 (by omega),
      skPke_subslice_384 skL 1 (by omega),
      skPke_subslice_384 skL 2 (by omega),
      skPke_subslice_384 skL 3 (by omega)]
  have huHat :
      (Array.ofFn (n := 4) fun ⟨i, _⟩ => polyNtt (decodeAndDecompress 11 ((ctL.drop (i * 352)).take 352))) =
        #[polyNtt (decodeAndDecompress 11 ((ctL.drop 0).take 352)),
          polyNtt (decodeAndDecompress 11 ((ctL.drop 352).take 352)),
          polyNtt (decodeAndDecompress 11 ((ctL.drop 704).take 352)),
          polyNtt (decodeAndDecompress 11 ((ctL.drop 1056).take 352))] := by
    rw [array_ofFn4_eq]
  rw [hsHat, huHat]

/-! ## 3. Top-Level `kyber1024Decaps` & `kyber1024DecapsVec` Assembly Theorem -/

/-- One-shot pure assembly theorem for `mlkem1024::kyber::decapsulate`: connects the exact byte
    lists produced by `neon::kyber_decapsulate` to `(kyber1024DecapsVec sk ct).toList` and
    `kyber1024Decaps sk.toList ct.toList`. -/
theorem kyber1024Decaps_pipeline_eq
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    let skL := sk.toList
    let ctL := ct.toList
    let sHat0 := byteDecodeMod 12 ((skL.drop 0).take 384)
    let sHat1 := byteDecodeMod 12 ((skL.drop 384).take 384)
    let sHat2 := byteDecodeMod 12 ((skL.drop 768).take 384)
    let sHat3 := byteDecodeMod 12 ((skL.drop 1152).take 384)
    let sHat := #[sHat0, sHat1, sHat2, sHat3]
    let uHat0 := polyNtt (decodeAndDecompress 11 ((ctL.drop 0).take 352))
    let uHat1 := polyNtt (decodeAndDecompress 11 ((ctL.drop 352).take 352))
    let uHat2 := polyNtt (decodeAndDecompress 11 ((ctL.drop 704).take 352))
    let uHat3 := polyNtt (decodeAndDecompress 11 ((ctL.drop 1056).take 352))
    let uHat := #[uHat0, uHat1, uHat2, uHat3]
    let vDec := decodeAndDecompress 5 ((ctL.drop 1408).take 160)
    let wPoly := polySub vDec (polyInvNtt (vecDotNtt 4 sHat uHat))
    let m' := compressAndEncode 1 wPoly
    let hPk := (skL.drop 3104).take 32
    let z := (skL.drop 3136).take 32
    let kr := sha3_512List (m' ++ hPk)
    let kBar' := kr.take 32
    let r' := (kr.drop 32).take 32
    let kRejPre := shake256List 32 (z ++ ctL)
    let tHat0 := byteDecodeMod 12 ((skL.drop 1536).take 384)
    let tHat1 := byteDecodeMod 12 ((skL.drop 1920).take 384)
    let tHat2 := byteDecodeMod 12 ((skL.drop 2304).take 384)
    let tHat3 := byteDecodeMod 12 ((skL.drop 2688).take 384)
    let tHat := #[tHat0, tHat1, tHat2, tHat3]
    let rho := (skL.drop 3072).take 32
    let aTrans := sampleMatrixWith sampleNtt 4 rho false
    let rHat0 := polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [0#8])))
    let rHat1 := polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [1#8])))
    let rHat2 := polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [2#8])))
    let rHat3 := polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [3#8])))
    let rHat := #[rHat0, rHat1, rHat2, rHat3]
    let e1_0 := samplePolyCbd2 (shake256List 128 (r' ++ [4#8]))
    let e1_1 := samplePolyCbd2 (shake256List 128 (r' ++ [5#8]))
    let e1_2 := samplePolyCbd2 (shake256List 128 (r' ++ [6#8]))
    let e1_3 := samplePolyCbd2 (shake256List 128 (r' ++ [7#8]))
    let e2 := samplePolyCbd2 (shake256List 128 (r' ++ [8#8]))
    let u0 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1_0
    let u1 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1_1
    let u2 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1_2
    let u3 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1_3
    let mPoly := decodeAndDecompress 1 m'
    let vEnc := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2) mPoly
    let c1' :=
      compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
        compressAndEncode 11 u2 ++ compressAndEncode 11 u3
    let c2' := compressAndEncode 5 vEnc
    let hCt := sha3_256List ctL
    let ssGood := shake256List 32 (kBar' ++ hCt)
    let ssRej := shake256List 32 (kRejPre ++ hCt)
    (if ctL == c1' ++ c2' then ssGood else ssRej) = (kyber1024DecapsVec sk ct).toList ∧
    (if ctL == c1' ++ c2' then ssGood else ssRej) = kyber1024Decaps skL ctL := by
  dsimp only
  have hsk : sk.toList.length = 3168 := sk.2
  have hct : ct.toList.length = 1568 := ct.2
  have hpk : ((sk.toList.drop 1536).take 1568).length = 1568 := by
    rw [List.length_take, List.length_drop, hsk]; omega
  have hdec := indCpaDecrypt_4_11_5_eq sk.toList ct.toList
  dsimp only at hdec
  have hm' : (indCpaDecrypt 4 11 5 (sk.toList.take 1536) ct.toList).length = 32 := by
    rw [hdec]; exact compressAndEncode_length 1 _
  have hkr : (sha3_512List (indCpaDecrypt 4 11 5 (sk.toList.take 1536) ct.toList ++
      (sk.toList.drop 3104).take 32)).length = 64 := sha3_512List_length _
  have hr' : (((sha3_512List (indCpaDecrypt 4 11 5 (sk.toList.take 1536) ct.toList ++
      (sk.toList.drop 3104).take 32)).drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hkr]; omega
  have henc := indCpaEncryptWith_4_11_5_eq sampleNtt hpk hm' hr'
  dsimp only at henc
  rw [sk_pk_subslice_384 sk.toList 0 (by omega),
      sk_pk_subslice_384 sk.toList 1 (by omega),
      sk_pk_subslice_384 sk.toList 2 (by omega),
      sk_pk_subslice_384 sk.toList 3 (by omega),
      sk_pk_rho_eq sk.toList] at henc
  change _ at henc
  rw [kyber1024DecapsVec_toList, kyber1024Decaps_eq_with]
  unfold kyber1024DecapsWith
  dsimp only
  rw [take_self_of_len hct, henc.1, henc.2, hdec]
  exact ⟨rfl, rfl⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure
