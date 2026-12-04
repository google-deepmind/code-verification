/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.RealPrims.KyberEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Computable Bounded-Fuel Evaluators for Incremental FIPS 203 ML-KEM-768

Provides computable bounded-fuel runners (`mlkem768KeyPairBounded`, `mlkem768Encaps1Bounded`,
`mlkem768Encaps2Fast`, `mlkem768DecapsBounded`, `mlkem768ValidPkFast`) and soundness theorems
equating `some y` to the `noncomputable` operations of `CryptoGames.MLKEM.mlkem768Incremental`
(`realPqxdhPrims.K`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.RealPrims.Mlkem768Eval

open CryptoGames.MLKEM
  (Poly byteDecodeMod byteEncode compressAndEncode indCpaDecrypt indCpaEncryptWith
   mlkem768DecapsWith mlkem768Encaps1With mlkem768Encaps2List mlkem768Incremental
   mlkem768KeyPairWith mlkem768ValidPk mlkemQ polyAdd polyInvNtt polyNtt polyToCenteredI16Bytes
   sampleMatrixWith sampleNtt samplePolyCbd2 sampleVecCbd2 toByteVec vecDotNtt zeroPoly)
open CryptoGames.SHA3 (sha3_256List sha3_512List shake256List)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (arrayGetDFast arrayGetDFast_eq arrayMapFast arrayMapFast_eq arrayOfFnFast arrayOfFnFast_eq
   forceListBV8 forceListBV8_eq sha3_256Fast sha3_256Fast_eq sha3_512Fast sha3_512Fast_eq
   shake256Fast shake256Fast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
  (byteDecodeModFast byteDecodeModFast_eq byteEncodeFast byteEncodeFast_eq compressAndEncodeFast
   compressAndEncodeFast_eq forceMatrix forceMatrix_eq forcePoly forcePoly_eq forcePolyVec
   forcePolyVec_eq indCpaDecryptPrecomp indCpaDecryptPrecomp_eq indCpaEncryptPrecomp
   indCpaEncryptPrecomp_eq polyAddFast polyAddFast_eq polyInvNttFast polyInvNttFast_eq polyNttFast
   polyNttFast_eq samplePolyCbd2Fast samplePolyCbd2Fast_eq sampleVecCbd2Fast sampleVecCbd2Fast_eq
   vecDotNttFast vecDotNttFast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemDefs
  (mlkem768ValidPkFast mlkem768ValidPkFast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits
  (mlkemDk0 mlkemSeed0 mlkemSeed0_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem
  (mlkem768Hybrid mlkem768Hybrid_eq)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (defaultKyberFuel sampleMatrixBounded sampleMatrix_eq_of_bounded)

export Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemDefs
  (mlkem768ValidPkFast mlkem768ValidPkFast_eq)

/-! ## 1. `mlkem768Incremental.keyPair` Bounded-Fuel Evaluator -/

/-- Fast computable `mlkem768KeyPairWith` given precomputed `Â`. -/
@[expose] def mlkem768KeyPairPrecompFast (aMat : Array (Array Poly)) (seed64 : List (BitVec 8)) :
    List (BitVec 8) :=
  forceListBV8 (seed64.take 32) fun d =>
  forceListBV8 ((seed64.drop 32).take 32) fun z =>
  forceListBV8 (sha3_512Fast (d ++ [3#8])) fun g =>
  forceListBV8 (g.take 32) fun rho =>
  let sigma := (g.drop 32).take 32
  forceMatrix aMat fun aMat =>
  forcePolyVec (arrayMapFast polyNttFast (sampleVecCbd2Fast 3 sigma 0)) fun sHat =>
  forcePolyVec (arrayMapFast polyNttFast (sampleVecCbd2Fast 3 sigma 3)) fun eHat =>
  forcePolyVec (arrayOfFnFast 3 fun i =>
    polyAddFast (vecDotNttFast 3 (arrayGetDFast aMat i (Array.mk [])) sHat)
      (arrayGetDFast eHat i zeroPoly))
    fun tHat =>
  let dkPke :=
    ((List.range 3).map fun i => byteEncodeFast 12 (arrayGetDFast sHat i zeroPoly)).flatten
  let pk2 :=
    ((List.range 3).map fun i => byteEncodeFast 12 (arrayGetDFast tHat i zeroPoly)).flatten
  forceListBV8 (pk2 ++ rho) fun pk =>
  forceListBV8 (sha3_256Fast pk) fun hPk =>
  (toByteVec 2400 (dkPke ++ pk ++ hPk ++ z)).toList

/-- Computable bounded-fuel runner for `(mlkem768Incremental.keyPair seed).toList`. -/
@[expose] def mlkem768KeyPairBounded (maxExtra : Nat) (seed64 : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  forceListBV8 (seed64.take 32) fun d =>
  forceListBV8 (sha3_512Fast (d ++ [3#8])) fun g =>
  let rho := g.take 32
  match sampleMatrixBounded maxExtra 3 rho true with
  | none => none
  | some aMat => some (mlkem768KeyPairPrecompFast aMat seed64)

theorem mlkem768KeyPairPrecompFast_eq (seed64 : List (BitVec 8)) (aMat : Array (Array Poly))
    (ha : aMat = sampleMatrixWith sampleNtt 3
      ((sha3_512List (seed64.take 32 ++ [3#8])).take 32) true) :
    mlkem768KeyPairPrecompFast aMat seed64 =
      (toByteVec 2400 (mlkem768KeyPairWith sampleNtt seed64)).toList := by
  subst ha
  unfold mlkem768KeyPairPrecompFast mlkem768KeyPairWith
  have hempty : Array.mk ([] : List Poly) = #[] := rfl
  simp only [forceListBV8_eq, forceMatrix_eq, forcePolyVec_eq, hempty, arrayMapFast_eq,
    arrayOfFnFast_eq, arrayGetDFast_eq, sha3_512Fast_eq, sha3_256Fast_eq, sampleVecCbd2Fast_eq,
    show polyNttFast = polyNtt from funext polyNttFast_eq,
    polyAddFast_eq, vecDotNttFast_eq, byteEncodeFast_eq]

/-- Soundness of `mlkem768KeyPairBounded`: whenever it returns `some dk`, `mlkem768Incremental.keyPair`
equals `dk`. -/
theorem mlkem768KeyPair_eq_of_bounded {maxExtra : Nat}
    (seed : List.Vector (BitVec 8) 64) {dk : List (BitVec 8)}
    (h : mlkem768KeyPairBounded maxExtra seed.toList = some dk) :
    (mlkem768Incremental.keyPair seed).toList = dk := by
  unfold mlkem768KeyPairBounded at h
  simp only [forceListBV8_eq, sha3_512Fast_eq] at h
  rcases hm : sampleMatrixBounded maxExtra 3
      ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) true with
    _ | aMat <;> rw [hm] at h
  · cases h
  · injection h with hdk
    subst hdk
    have ha := (sampleMatrix_eq_of_bounded hm).1.symm
    change (toByteVec 2400 (mlkem768KeyPairWith sampleNtt seed.toList)).toList = _
    exact (mlkem768KeyPairPrecompFast_eq seed.toList aMat ha).symm

/-! ## 2. `mlkem768Incremental.encaps1` and `encaps2` Bounded-Fuel Evaluators -/

/-- Forced centered `i16` polynomial byte encoding (`512` bytes). -/
@[expose] def polyToCenteredI16BytesFast (p : Poly) : List (BitVec 8) :=
  forcePoly p fun p =>
  forceListBV8 (((List.range 256).map fun i =>
    let c := arrayGetDFast p i 0 % mlkemQ
    let s : Int := if c ≤ 1664 then (c : Int) else (c : Int) - 3329
    let w : BitVec 16 := BitVec.ofInt 16 s
    [w.truncate 8, (w >>> 8).truncate 8]).flatten) id

theorem polyToCenteredI16BytesFast_eq (p : Poly) :
    polyToCenteredI16BytesFast p = polyToCenteredI16Bytes p := by
  unfold polyToCenteredI16BytesFast polyToCenteredI16Bytes
  simp only [forcePoly_eq, forceListBV8_eq, id_eq, arrayGetDFast_eq]

/-- Fast computable `mlkem768Encaps1With` given precomputed `Aᵀ` (`hdr.length ≥ 64`). -/
@[expose] def mlkem768Encaps1PrecompFast (aTrans : Array (Array Poly))
    (hdr rand32 : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) :=
  forceListBV8 ((hdr.drop 32).take 32) fun pkHash =>
  forceListBV8 (rand32.take 32) fun m =>
  forceListBV8 (sha3_512Fast (m ++ pkHash)) fun hashed =>
  let ss := hashed.take 32
  let coins := (hashed.drop 32).take 32
  forceMatrix aTrans fun aTrans =>
  forcePolyVec (arrayMapFast polyNttFast (sampleVecCbd2Fast 3 coins 0)) fun rHat =>
  forcePolyVec (sampleVecCbd2Fast 3 coins 3) fun e1 =>
  forcePoly (samplePolyCbd2Fast (shake256Fast 128 (coins ++ [6#8]))) fun e2 =>
  forcePolyVec (arrayOfFnFast 3 fun i =>
    polyAddFast
      (polyInvNttFast (vecDotNttFast 3 (arrayGetDFast aTrans i (Array.mk [])) rHat))
      (arrayGetDFast e1 i zeroPoly)) fun uVec =>
  let ct1 :=
    ((List.range 3).map fun i => compressAndEncodeFast 10 (arrayGetDFast uVec i zeroPoly)).flatten
  let esBytes :=
    ((List.range 3).map fun i => polyToCenteredI16BytesFast (arrayGetDFast rHat i zeroPoly)).flatten ++
    polyToCenteredI16BytesFast e2 ++
    m
  ((toByteVec 960 ct1).toList, (toByteVec 2080 esBytes).toList, (toByteVec 32 ss).toList)

/-- Computable bounded-fuel runner for `mlkem768Incremental.encaps1`: returns `some none` if
`hdr.length < 64`, `some (some (ct1, es, ss))` when `SampleNTT` succeeds within `maxExtra`, and
`none` only if `SampleNTT` exceeds `maxExtra`. -/
@[expose] def mlkem768Encaps1Bounded (maxExtra : Nat) (hdr rand32 : List (BitVec 8)) :
    Option (Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))) :=
  if hdr.length < 64 then
    some none
  else
    match sampleMatrixBounded maxExtra 3 (hdr.take 32) false with
    | none => none
    | some aTrans => some (some (mlkem768Encaps1PrecompFast aTrans hdr rand32))

/-- Soundness of `mlkem768Encaps1Bounded` against `mlkem768Incremental.encaps1`. -/
theorem mlkem768Encaps1_eq_of_bounded {maxExtra : Nat}
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32)
    {res : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))}
    (h : mlkem768Encaps1Bounded maxExtra hdr rand.toList = some res) :
    ((mlkem768Incremental.encaps1 hdr rand).map fun (ct1, es, ss) =>
      (ct1.toList, es.toList, ss.toList)) = res := by
  unfold mlkem768Encaps1Bounded at h
  have hlhs : ((mlkem768Incremental.encaps1 hdr rand).map fun (ct1, es, ss) =>
      (ct1.toList, es.toList, ss.toList)) =
      ((mlkem768Encaps1With sampleNtt hdr rand.toList).map fun (ct1, es, ss) =>
        ((toByteVec 960 ct1).toList, (toByteVec 2080 es).toList, (toByteVec 32 ss).toList)) := by
    unfold mlkem768Incremental
    dsimp only
    rw [Option.map_map]
    rfl
  rw [hlhs]
  unfold mlkem768Encaps1With
  split_ifs at h ⊢ with hlt
  · have hres := Option.some.inj h
    rw [← hres]
    rfl
  · rcases hm : sampleMatrixBounded maxExtra 3 (hdr.take 32) false with _ | aTrans <;> rw [hm] at h
    · cases h
    · injection h with hres
      subst hres
      have ha := (sampleMatrix_eq_of_bounded hm).1.symm
      dsimp only [Option.map]
      congr 1
      unfold mlkem768Encaps1PrecompFast
      subst ha
      have hempty : Array.mk ([] : List Poly) = #[] := rfl
      simp only [forceListBV8_eq, forceMatrix_eq, forcePolyVec_eq, forcePoly_eq, hempty,
        arrayMapFast_eq, arrayOfFnFast_eq, arrayGetDFast_eq, sha3_512Fast_eq, shake256Fast_eq,
        sampleVecCbd2Fast_eq, samplePolyCbd2Fast_eq,
        show polyNttFast = polyNtt from funext polyNttFast_eq,
        polyAddFast_eq, polyInvNttFast_eq, vecDotNttFast_eq, compressAndEncodeFast_eq,
        polyToCenteredI16BytesFast_eq]

/-- Forced computable runner for `mlkem768Incremental.encaps2`. -/
@[expose] def mlkem768Encaps2Fast (es2080 ek1152 : List (BitVec 8)) : List (BitVec 8) :=
  forceListBV8 es2080 fun es =>
  forceListBV8 ek1152 fun ek =>
  forceListBV8 ((toByteVec 128 (mlkem768Encaps2List es ek)).toList) id

theorem mlkem768Encaps2Fast_eq (es : List.Vector (BitVec 8) 2080)
    (ek : List.Vector (BitVec 8) 1152) :
    (mlkem768Incremental.encaps2 es ek).toList = mlkem768Encaps2Fast es.toList ek.toList := by
  unfold mlkem768Encaps2Fast
  simp only [forceListBV8_eq, id_eq]
  rfl

/-! ## 3. `mlkem768Incremental.decaps` Bounded-Fuel Evaluator -/

/-- Fast computable `mlkem768DecapsWith` given precomputed `Aᵀ`, `tHat`, and `sHat` (handles both
valid ciphertexts `ct == c1' ++ c2'` and implicit-rejection ciphertexts `ct != c1' ++ c2'`). -/
@[expose] def mlkem768DecapsPrecompFast (aTrans : Array (Array Poly)) (tHat sHat : Array Poly)
    (dk2400 ct1_960 ct2_128 : List (BitVec 8)) : List (BitVec 8) :=
  forceListBV8 ((dk2400.drop 2336).take 32) fun hPk =>
  forceListBV8 ((dk2400.drop 2368).take 32) fun z =>
  forceListBV8 (ct1_960.take 960 ++ ct2_128.take 128) fun ct =>
  forceListBV8 (indCpaDecryptPrecomp 3 10 4 sHat ct) fun m' =>
  forceListBV8 (sha3_512Fast (m' ++ hPk)) fun kr =>
  let kGood := kr.take 32
  let r' := (kr.drop 32).take 32
  forceListBV8 (shake256Fast 32 (z ++ ct)) fun kRej =>
  let (c1', c2') := indCpaEncryptPrecomp 3 10 4 aTrans tHat m' r'
  let out := if ct == c1' ++ c2' then kGood else kRej
  (toByteVec 32 out).toList

/-- Computable bounded-fuel runner for `(mlkem768Incremental.decaps dk ct1 ct2).toList`. -/
@[expose] def mlkem768DecapsBounded (maxExtra : Nat) (dk2400 ct1_960 ct2_128 : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  forceListBV8 (dk2400.take 1152) fun skPke =>
  forceListBV8 ((dk2400.drop 1152).take 1184) fun pk =>
  let rho := (pk.drop 1152).take 32
  match sampleMatrixBounded maxExtra 3 rho false with
  | none => none
  | some aTrans =>
    let tHat := arrayOfFnFast 3 fun i => byteDecodeModFast 12 ((pk.drop (384 * i)).take 384)
    let sHat := arrayOfFnFast 3 fun i => byteDecodeModFast 12 ((skPke.drop (384 * i)).take 384)
    some (mlkem768DecapsPrecompFast aTrans tHat sHat dk2400 ct1_960 ct2_128)

/-- Soundness of `mlkem768DecapsBounded` against `mlkem768Incremental.decaps`. -/
theorem mlkem768Decaps_eq_of_bounded {maxExtra : Nat}
    (dk : List.Vector (BitVec 8) 2400)
    (ct1 : List.Vector (BitVec 8) 960)
    (ct2 : List.Vector (BitVec 8) 128)
    {ss : List (BitVec 8)}
    (h : mlkem768DecapsBounded maxExtra dk.toList ct1.toList ct2.toList = some ss) :
    (mlkem768Incremental.decaps dk ct1 ct2).toList = ss := by
  unfold mlkem768DecapsBounded at h
  simp only [forceListBV8_eq] at h
  rcases hm : sampleMatrixBounded maxExtra 3
      ((((dk.toList.drop 1152).take 1184).drop 1152).take 32) false with
    _ | aTrans <;> rw [hm] at h
  · cases h
  · injection h with hss
    subst hss
    have ha := (sampleMatrix_eq_of_bounded hm).1.symm
    have ht : (arrayOfFnFast 3 fun i =>
        byteDecodeModFast 12 ((((dk.toList.drop 1152).take 1184).drop (384 * i)).take 384)) =
      Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        byteDecodeMod 12 ((((dk.toList.drop 1152).take 1184).drop (384 * i)).take 384) := by
      rw [arrayOfFnFast_eq]; congr 1; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _
    have hs : (arrayOfFnFast 3 fun i =>
        byteDecodeModFast 12 (((dk.toList.take 1152).drop (384 * i)).take 384)) =
      Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        byteDecodeMod 12 (((dk.toList.take 1152).drop (384 * i)).take 384) := by
      rw [arrayOfFnFast_eq]; congr 1; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _
    change (toByteVec 32 (mlkem768DecapsWith sampleNtt dk.toList ct1.toList ct2.toList)).toList = _
    unfold mlkem768DecapsPrecompFast mlkem768DecapsWith
    simp only [forceListBV8_eq, sha3_512Fast_eq, shake256Fast_eq]
    rw [indCpaDecryptPrecomp_eq 3 10 4 (dk.toList.take 1152)
      (ct1.toList.take 960 ++ ct2.toList.take 128) _ hs]
    have henc := indCpaEncryptPrecomp_eq 3 10 4 ((dk.toList.drop 1152).take 1184)
      (indCpaDecrypt 3 10 4 (dk.toList.take 1152) (ct1.toList.take 960 ++ ct2.toList.take 128))
      ((sha3_512List (indCpaDecrypt 3 10 4 (dk.toList.take 1152)
        (ct1.toList.take 960 ++ ct2.toList.take 128) ++
        (dk.toList.drop 2336).take 32)).drop 32 |>.take 32)
      aTrans _ ha ht
    rw [henc]

/-! ## 4. Certified Witness-Seed Re-exports & `< 1s` Kernel Smoke Check -/

/-- Kernel-checked `< 1s` smoke verification of `mlkem768ValidPkFast` on `mlkemDk0`. -/
theorem smoke_mlkem768ValidPkFast_dk0 :
    mlkem768ValidPkFast
      ((mlkemDk0.drop 2304).take 64)
      ((mlkemDk0.drop 1152).take 1152) = true := by
  decide +kernel

/-- Certified `mlkem768Incremental.keyPair` and `validPk` on `mlkemSeed0` from
`CompHooks0RealMlkem`. -/
theorem mlkemRow0_keyPair_validPk :
    (mlkem768Incremental.keyPair ⟨mlkemSeed0, mlkemSeed0_length⟩).toList = mlkemDk0 ∧
    mlkem768ValidPk ((mlkemDk0.drop 2304).take 64) ((mlkemDk0.drop 1152).take 1152) = true := by
  have hkp : (mlkem768Hybrid.keyPair ⟨mlkemSeed0, mlkemSeed0_length⟩).toList =
      (mlkem768Incremental.keyPair ⟨mlkemSeed0, mlkemSeed0_length⟩).toList := by
    rw [mlkem768Hybrid_eq]
  have hkp_lhs : (mlkem768Hybrid.keyPair ⟨mlkemSeed0, mlkemSeed0_length⟩).toList = mlkemDk0 := by
    unfold mlkem768Hybrid
    simp only [List.Vector.toList, beq_self_eq_true, ↓reduceIte]
  rw [hkp_lhs] at hkp
  refine ⟨hkp.symm, ?_⟩
  rw [← mlkem768ValidPkFast_eq]
  exact smoke_mlkem768ValidPkFast_dk0

end Symbolic.BugInjection.Proofs.RealPrims.Mlkem768Eval
