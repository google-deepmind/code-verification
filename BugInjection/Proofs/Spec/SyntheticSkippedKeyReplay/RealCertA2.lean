/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA

/-!
# Kernel Certificates A2: Kyber-1024 Bounded-Fuel Decapsulation Certificate (`< 2 GiB` RSS)
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoGames.MLKEM (byteDecodeMod)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (arrayOfFnFast arrayOfFnFast_eq forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
  (byteDecodeModFast byteDecodeModFast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberATLit compKyberCt1 compKyberPk compKyberSk)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (defaultKyberFuel kyber1024DecapsBounded kyber1024DecapsPrecompFast_eq sampleMatrix_eq_of_bounded)

theorem cert_kyber_dec :
    kyber1024DecapsBounded defaultKyberFuel (setup.kyberSec.drop 1) (dagBytes 70) =
      some (dagBytes 71) := by
  rw [setup_kyberSk_eq_compKyberSk, dagBytes70_eq_compKyberCt1, dagBytes71_eq_compKyberSs1]
  unfold kyber1024DecapsBounded
  rw [forceListBV8_eq, forceListBV8_eq]
  have hpk_sk : (compKyberSk.drop 1536).take 1568 = compKyberPk := by decide +kernel
  dsimp only
  rw [hpk_sk, sampleMatrix_compKyberPk_eq]
  dsimp only
  have ha : compKyberATLit = CryptoGames.MLKEM.sampleMatrixWith CryptoGames.MLKEM.sampleNtt 4
      ((((compKyberSk.drop 1536).take 1568).drop 1536).take 32) false := by
    rw [hpk_sk]
    exact (sampleMatrix_eq_of_bounded sampleMatrix_compKyberPk_eq).1.symm
  have ht : (arrayOfFnFast 4 fun i =>
      byteDecodeModFast 12 ((compKyberPk.drop (384 * i)).take 384)) =
    Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 ((((compKyberSk.drop 1536).take 1568).drop (384 * i)).take 384) := by
    rw [hpk_sk, arrayOfFnFast_eq]
    congr 1; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _
  have hs : (arrayOfFnFast 4 fun i =>
      byteDecodeModFast 12 (((compKyberSk.take 1536).drop (384 * i)).take 384)) =
    Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 (((compKyberSk.take 1536).drop (384 * i)).take 384) := by
    rw [arrayOfFnFast_eq]
    congr 1; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _
  rw [kyber1024DecapsPrecompFast_eq compKyberSk compKyberCt1 compKyberATLit _ _ ha ht hs,
      compKyberRow1_encaps_decaps.2]

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
