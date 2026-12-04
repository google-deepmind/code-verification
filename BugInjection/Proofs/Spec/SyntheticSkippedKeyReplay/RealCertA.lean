/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA0
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber

/-!
# Kernel Certificates A: Kyber-1024 Bounded-Fuel Encapsulation Certificate (`< 2 GiB` RSS)
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoGames.MLKEM (byteDecodeMod kyber1024Decaps kyber1024Encaps)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (arrayOfFnFast arrayOfFnFast_eq forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber
  (kyberDecapsHybrid kyberDecapsHybrid_eq kyberEncapsHybrid kyberEncapsHybrid_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
  (byteDecodeModFast byteDecodeModFast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberATLit compKyberCt0 compKyberCt1 compKyberCt1_length compKyberE0 compKyberE1
   compKyberPk compKyberPk_length compKyberSk compKyberSs1 compKyberSs1_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (defaultKyberFuel kyber1024EncapsBounded kyber1024EncapsPrecompFast_eq sampleMatrix_eq_of_bounded)

private theorem compKyberE1_length : compKyberE1.length = 32 := by decide +kernel
private theorem compKyberSk_length : compKyberSk.length = 3168 := by decide +kernel
private theorem compKyberE1_beq_E0 : (compKyberE1 == compKyberE0) = false := by decide +kernel
private theorem compKyberCt1_beq_Ct0 : (compKyberCt1 == compKyberCt0) = false := by decide +kernel

theorem compKyberRow1_encaps_decaps :
    kyber1024Encaps compKyberPk compKyberE1 = (compKyberCt1, compKyberSs1) ∧
    kyber1024Decaps compKyberSk compKyberCt1 = compKyberSs1 := by
  have he := congrFun₂ kyberEncapsHybrid_eq
    ⟨compKyberPk, compKyberPk_length⟩ ⟨compKyberE1, compKyberE1_length⟩
  have hd := congrFun₂ kyberDecapsHybrid_eq
    ⟨compKyberSk, compKyberSk_length⟩ ⟨compKyberCt1, compKyberCt1_length⟩
  have he_lhs : kyberEncapsHybrid
      ⟨compKyberPk, compKyberPk_length⟩ ⟨compKyberE1, compKyberE1_length⟩ =
      (⟨compKyberCt1, compKyberCt1_length⟩, ⟨compKyberSs1, compKyberSs1_length⟩) := by
    unfold kyberEncapsHybrid
    simp only [List.Vector.toList, beq_self_eq_true, compKyberE1_beq_E0, Bool.false_eq_true,
      ↓reduceIte]
  have hd_lhs : kyberDecapsHybrid
      ⟨compKyberSk, compKyberSk_length⟩ ⟨compKyberCt1, compKyberCt1_length⟩ =
      ⟨compKyberSs1, compKyberSs1_length⟩ := by
    unfold kyberDecapsHybrid
    simp only [List.Vector.toList, beq_self_eq_true, compKyberCt1_beq_Ct0, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  rw [he_lhs] at he
  rw [hd_lhs] at hd
  have h1 : compKyberCt1 = (kyber1024Encaps compKyberPk compKyberE1).1 :=
    congrArg (fun p => p.1.toList) he
  have h2 : compKyberSs1 = (kyber1024Encaps compKyberPk compKyberE1).2 :=
    congrArg (fun p => p.2.toList) he
  have h3 : compKyberSs1 = kyber1024Decaps compKyberSk compKyberCt1 :=
    congrArg List.Vector.toList hd
  exact ⟨Prod.ext h1.symm h2.symm, h3.symm⟩

theorem dagBytes69_eq_compKyberE1 : dagBytes 69 = compKyberE1 := by decide +kernel
theorem dagBytes70_eq_compKyberCt1 : dagBytes 70 = compKyberCt1 := by decide +kernel
theorem dagBytes71_eq_compKyberSs1 : dagBytes 71 = compKyberSs1 := by decide +kernel

theorem cert_kyber_enc :
    kyber1024EncapsBounded defaultKyberFuel setup.kyberPk (dagBytes 69) =
      some (dagBytes 70, dagBytes 71) := by
  rw [setup_kyberPk_eq_compKyberPk, dagBytes69_eq_compKyberE1,
      dagBytes70_eq_compKyberCt1, dagBytes71_eq_compKyberSs1]
  unfold kyber1024EncapsBounded
  rw [forceListBV8_eq]
  have htake : compKyberPk.take 1568 = compKyberPk :=
    List.take_of_length_le (Nat.le_of_eq compKyberPk_length)
  dsimp only
  rw [htake, sampleMatrix_compKyberPk_eq]
  dsimp only
  have ha : compKyberATLit = CryptoGames.MLKEM.sampleMatrixWith CryptoGames.MLKEM.sampleNtt 4
      (((compKyberPk.take 1568).drop 1536).take 32) false := by
    rw [htake]
    exact (sampleMatrix_eq_of_bounded sampleMatrix_compKyberPk_eq).1.symm
  have ht : (arrayOfFnFast 4 fun i =>
      byteDecodeModFast 12 ((compKyberPk.drop (384 * i)).take 384)) =
    Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 (((compKyberPk.take 1568).drop (384 * i)).take 384) := by
    rw [htake, arrayOfFnFast_eq]
    congr 1; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _
  have heq := kyber1024EncapsPrecompFast_eq compKyberPk compKyberE1 compKyberATLit _ ha ht
  rw [htake] at heq
  rw [heq, compKyberRow1_encaps_decaps.1]

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
