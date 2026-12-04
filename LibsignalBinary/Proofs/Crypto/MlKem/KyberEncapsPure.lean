/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs -- proof-setup: allow-public-import

/-!
# Pure Pipeline Assembly for Round-3 Kyber-1024 Encapsulation (`KyberEncapsPure`)

Pure list/array unfolding and slice-equivalence lemmas connecting the per-kernel outputs of
`neon::kyber_encapsulate` (`byteDecodeMod 12`, `sampleMatrixWith sampleNtt 4`, `samplePolyCbd2`,
`polyNtt`, `vecDotNtt 4`, `polyInvNtt`, `decodeAndDecompress 1`, `compressAndEncode 11`,
`compressAndEncode 5`, and SHA3/SHAKE calls) to `indCpaEncryptWith`, `kyber1024Encaps`, and
`kyber1024EncapsVec` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (
  Poly zeroPoly byteDecodeMod polyAdd polyNtt polyInvNtt
  compressAndEncode decodeAndDecompress samplePolyCbd2 sampleVecCbd2
  sampleNtt sampleMatrixWith vecDotNtt
  indCpaEncryptWith kyber1024EncapsWith kyber1024Encaps
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length shake256List_length compressAndEncode_length
  kyber1024Encaps_eq_with kyber1024EncapsVec
  kyber1024EncapsVec_fst_toList kyber1024EncapsVec_snd_toList
)

/-! ## 1. 4-Element `Array.ofFn` & `List.range 4` Unfolding Helpers -/

theorem array_ofFn4_eq {α : Type} (f : Fin 4 → α) :
    Array.ofFn f = #[f 0, f 1, f 2, f 3] := by
  ext i hi1 hi2
  · simp
  · simp only [Array.getElem_ofFn]
    have hi : i < 4 := by simpa using hi1
    rcases i with _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

theorem array4_getD_0 {α : Type} (x0 x1 x2 x3 d : α) : #[x0, x1, x2, x3].getD 0 d = x0 := by
  simp [Array.getD]
theorem array4_getD_1 {α : Type} (x0 x1 x2 x3 d : α) : #[x0, x1, x2, x3].getD 1 d = x1 := by
  simp [Array.getD]
theorem array4_getD_2 {α : Type} (x0 x1 x2 x3 d : α) : #[x0, x1, x2, x3].getD 2 d = x2 := by
  simp [Array.getD]
theorem array4_getD_3 {α : Type} (x0 x1 x2 x3 d : α) : #[x0, x1, x2, x3].getD 3 d = x3 := by
  simp [Array.getD]

theorem array4_map {α β : Type} (g : α → β) (x0 x1 x2 x3 : α) :
    #[x0, x1, x2, x3].map g = #[g x0, g x1, g x2, g x3] := by
  simp

theorem flatten_map_range4 {α : Type} (f : Nat → List α) :
    ((List.range 4).map f).flatten = f 0 ++ f 1 ++ f 2 ++ f 3 := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
  rw [hr4]
  simp [List.append_assoc]

/-! ## 2. Slice & Length Normalization Lemmas -/

theorem take_self_of_len {α : Type} {xs : List α} {n : Nat} (h : xs.length = n) :
    xs.take n = xs := by
  rw [← h, List.take_length]

theorem drop_take_subslice {α : Type} (xs : List α) (a m b k : Nat)
    (h : b + k ≤ m) :
    (((xs.drop a).take m).drop b).take k = (xs.drop (a + b)).take k := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

theorem kr_coins_take32 (msg : List (BitVec 8)) :
    (((sha3_512List msg).drop 32).take 32).take 32 =
      ((sha3_512List msg).drop 32).take 32 := by
  rw [List.take_take, Nat.min_self]

theorem kr_split_64 (msg : List (BitVec 8)) :
    (sha3_512List msg).take 32 ++ ((sha3_512List msg).drop 32).take 32 =
      sha3_512List msg := by
  have hlen : (sha3_512List msg).length = 64 := sha3_512List_length msg
  have hdrop : ((sha3_512List msg).drop 32).length = 32 := by
    rw [List.length_drop, hlen]
  rw [take_self_of_len hdrop, List.take_append_drop]

/-! ## 3. `sampleVecCbd2 4` & `indCpaEncryptWith` Explicit 4-Way Unfolding -/

theorem sampleVecCbd2_4_eq {coins : List (BitVec 8)} (hcoins : coins.length = 32) (ds : Nat) :
    sampleVecCbd2 4 coins ds =
      #[samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 ds])),
        samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 (ds + 1)])),
        samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 (ds + 2)])),
        samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 (ds + 3)]))] := by
  unfold sampleVecCbd2
  rw [take_self_of_len hcoins, array_ofFn4_eq]
  dsimp only [Fin.val_zero, Fin.val_one]
  rw [Nat.add_zero]

theorem sampleVecCbd2_4_0_map_ntt {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    (sampleVecCbd2 4 coins 0).map polyNtt =
      #[polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [0#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [1#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [2#8]))),
        polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [3#8])))] := by
  rw [sampleVecCbd2_4_eq hcoins 0, array4_map]

theorem sampleVecCbd2_4_4_eq {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    sampleVecCbd2 4 coins 4 =
      #[samplePolyCbd2 (shake256List 128 (coins ++ [4#8])),
        samplePolyCbd2 (shake256List 128 (coins ++ [5#8])),
        samplePolyCbd2 (shake256List 128 (coins ++ [6#8])),
        samplePolyCbd2 (shake256List 128 (coins ++ [7#8]))] := by
  rw [sampleVecCbd2_4_eq hcoins 4]

/-- Explicit 4-component characterization of `indCpaEncryptWith sampler 4 11 5 pk m coins`
    when `pk.length = 1568`, `m.length = 32`, and `coins.length = 32`. -/
theorem indCpaEncryptWith_4_11_5_eq
    (sampler : List (BitVec 8) → Poly)
    {pk m coins : List (BitVec 8)}
    (_hpk : pk.length = 1568) (hm : m.length = 32) (hcoins : coins.length = 32) :
    let tHat0 := byteDecodeMod 12 ((pk.drop 0).take 384)
    let tHat1 := byteDecodeMod 12 ((pk.drop 384).take 384)
    let tHat2 := byteDecodeMod 12 ((pk.drop 768).take 384)
    let tHat3 := byteDecodeMod 12 ((pk.drop 1152).take 384)
    let tHat := #[tHat0, tHat1, tHat2, tHat3]
    let rho := (pk.drop 1536).take 32
    let aTrans := sampleMatrixWith sampler 4 rho false
    let rHat0 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [0#8])))
    let rHat1 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [1#8])))
    let rHat2 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [2#8])))
    let rHat3 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [3#8])))
    let rHat := #[rHat0, rHat1, rHat2, rHat3]
    let e1_0 := samplePolyCbd2 (shake256List 128 (coins ++ [4#8]))
    let e1_1 := samplePolyCbd2 (shake256List 128 (coins ++ [5#8]))
    let e1_2 := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
    let e1_3 := samplePolyCbd2 (shake256List 128 (coins ++ [7#8]))
    let e2 := samplePolyCbd2 (shake256List 128 (coins ++ [8#8]))
    let u0 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1_0
    let u1 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1_1
    let u2 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1_2
    let u3 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1_3
    let mPoly := decodeAndDecompress 1 m
    let vPoly := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2) mPoly
    let c1 :=
      compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
        compressAndEncode 11 u2 ++ compressAndEncode 11 u3
    let c2 := compressAndEncode 5 vPoly
    (indCpaEncryptWith sampler 4 11 5 pk m coins).1 = c1 ∧
    (indCpaEncryptWith sampler 4 11 5 pk m coins).2.1 = c2 := by
  dsimp only
  unfold indCpaEncryptWith
  dsimp only
  rw [take_self_of_len hm, take_self_of_len hcoins,
      sampleVecCbd2_4_0_map_ntt hcoins, sampleVecCbd2_4_4_eq hcoins]
  have htHat :
      (Array.ofFn (n := 4) fun ⟨i, _⟩ => byteDecodeMod 12 ((pk.drop (384 * i)).take 384)) =
        #[byteDecodeMod 12 ((pk.drop 0).take 384),
          byteDecodeMod 12 ((pk.drop 384).take 384),
          byteDecodeMod 12 ((pk.drop 768).take 384),
          byteDecodeMod 12 ((pk.drop 1152).take 384)] := by
    rw [array_ofFn4_eq]
  rw [htHat]
  refine ⟨?_, rfl⟩
  rw [flatten_map_range4]
  have hu :
      ∀ (aTrans : Array (Array Poly)) (rHat : Array Poly) (e0 e1 e2 e3 : Poly),
        (let uVec : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
          polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD i #[]) rHat))
            (#[e0, e1, e2, e3].getD i zeroPoly)
         compressAndEncode 11 (uVec.getD 0 zeroPoly) ++
           compressAndEncode 11 (uVec.getD 1 zeroPoly) ++
           compressAndEncode 11 (uVec.getD 2 zeroPoly) ++
           compressAndEncode 11 (uVec.getD 3 zeroPoly)) =
        compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e0) ++
          compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1) ++
          compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e2) ++
          compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e3) := by
    intro aTrans rHat e0 e1 e2 e3
    dsimp only
    rw [array_ofFn4_eq]
    dsimp only [Fin.val_zero, Fin.val_one]
    have h2 : (2 : Fin 4).val = 2 := rfl
    have h3 : (3 : Fin 4).val = 3 := rfl
    simp only [h2, h3, array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3]
  exact hu _ _ _ _ _ _

/-! ## 4. Top-Level `kyber1024Encaps` & `kyber1024EncapsVec` Assembly Theorem -/

/-- One-shot pure assembly theorem for `mlkem1024::kyber::encapsulate`: connects the exact byte
    lists produced by `neon::kyber_encapsulate` to `(kyber1024EncapsVec pk rand)` and
    `kyber1024Encaps pk.toList rand.toList`. -/
theorem kyber1024Encaps_pipeline_eq
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    let pkL := pk.toList
    let randL := rand.toList
    let m := sha3_256List randL
    let hPk := sha3_256List pkL
    let kr := sha3_512List (m ++ hPk)
    let kBar := kr.take 32
    let r := (kr.drop 32).take 32
    let tHat0 := byteDecodeMod 12 ((pkL.drop 0).take 384)
    let tHat1 := byteDecodeMod 12 ((pkL.drop 384).take 384)
    let tHat2 := byteDecodeMod 12 ((pkL.drop 768).take 384)
    let tHat3 := byteDecodeMod 12 ((pkL.drop 1152).take 384)
    let tHat := #[tHat0, tHat1, tHat2, tHat3]
    let rho := (pkL.drop 1536).take 32
    let aTrans := sampleMatrixWith sampleNtt 4 rho false
    let rHat0 := polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8])))
    let rHat1 := polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8])))
    let rHat2 := polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8])))
    let rHat3 := polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))
    let rHat := #[rHat0, rHat1, rHat2, rHat3]
    let e1_0 := samplePolyCbd2 (shake256List 128 (r ++ [4#8]))
    let e1_1 := samplePolyCbd2 (shake256List 128 (r ++ [5#8]))
    let e1_2 := samplePolyCbd2 (shake256List 128 (r ++ [6#8]))
    let e1_3 := samplePolyCbd2 (shake256List 128 (r ++ [7#8]))
    let e2 := samplePolyCbd2 (shake256List 128 (r ++ [8#8]))
    let u0 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1_0
    let u1 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1_1
    let u2 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1_2
    let u3 := polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1_3
    let mPoly := decodeAndDecompress 1 m
    let vPoly := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2) mPoly
    let c1 :=
      compressAndEncode 11 u0 ++ compressAndEncode 11 u1 ++
        compressAndEncode 11 u2 ++ compressAndEncode 11 u3
    let c2 := compressAndEncode 5 vPoly
    let ct := c1 ++ c2
    let ss := shake256List 32 (kBar ++ sha3_256List ct)
    ct = (kyber1024EncapsVec pk rand).1.toList ∧
    ss = (kyber1024EncapsVec pk rand).2.toList ∧
    ct ++ ss = (kyber1024EncapsVec pk rand).1.toList ++ (kyber1024EncapsVec pk rand).2.toList ∧
    ct ++ ss = (kyber1024Encaps pk.toList rand.toList).1 ++
      (kyber1024Encaps pk.toList rand.toList).2 := by
  dsimp only
  have hpk : pk.toList.length = 1568 := pk.2
  have hrand : rand.toList.length = 32 := rand.2
  have hm : (sha3_256List rand.toList).length = 32 := sha3_256List_length rand.toList
  have hkr : (sha3_512List (sha3_256List rand.toList ++ sha3_256List pk.toList)).length = 64 :=
    sha3_512List_length _
  have hr : (((sha3_512List (sha3_256List rand.toList ++ sha3_256List pk.toList)).drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hkr]; omega
  have henc := indCpaEncryptWith_4_11_5_eq sampleNtt hpk hm hr
  rw [kyber1024EncapsVec_fst_toList, kyber1024EncapsVec_snd_toList,
      kyber1024Encaps_eq_with]
  unfold kyber1024EncapsWith
  dsimp only
  rw [take_self_of_len hrand, take_self_of_len hpk, henc.1, henc.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
