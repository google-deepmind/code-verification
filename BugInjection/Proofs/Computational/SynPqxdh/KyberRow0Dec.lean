/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberKey
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberMat01
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberMat23
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberRow0
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberSplit

/-!
# `Symbolic`-Free Certified Kyber-1024 Row 0 Encaps/Decaps (`SynPqxdh.KyberRow0Dec`)

Certifies `kyber1024Encaps compKyberPk compKyberE0 = (compKyberCt0, compKyberSs0)` and
`kyber1024Decaps compKyberSk compKyberCt0 = compKyberSs0` using only the `Symbolic`-free
sub-certificates (`CompHooks0RealKyber{Mat01,Mat23,Key,Row0}`) plus a local `rfl_kernel`
check of `checkKyberRowDec` for row 0 (avoiding `CompHooks0RealKyberRow0Dec`'s transitive
import of `Symbolic.*`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynPqxdh.KyberRow0Dec

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.MLKEM (
  Poly byteDecodeMod kyber1024Decaps kyber1024Encaps sampleMatrixWith sampleNtt
)
open CryptoGames.SHA3 (sha3_256List)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast arrayGetDFast_eq arrayOfFnFast_eq forceListBV8_eq sha3_256Fast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  byteDecodeModFast_eq checkMatrixRowFast checkMatrixRowFast_sound kyberRow_sound
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberKey (kyber_key_lits_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (
  compKyberATLit compKyberCt0 compKyberCt0_length compKyberE0 compKyberHPkLit compKyberPk
  compKyberPk_length compKyberSHatLit compKyberSk compKyberSs0 compKyberSs0_length
  compKyberTHatLit
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberMat01 (kyber_mat_01_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberMat23 (kyber_mat_23_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberRow0 (kyber_row0_enc_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberSplit (
  checkKyberKeyLits checkKyberRowDec checkKyberRow_of_split
)

private theorem syn_kyber_row0_dec_ok :
    checkKyberRowDec compKyberSHatLit compKyberHPkLit
      compKyberE0 compKyberCt0 compKyberSs0 = true := by
  rfl_kernel

private theorem list_eq_of_map {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    injection h with hxy htl
    rw [hinj hxy, list_eq_of_map hinj htl]

private theorem arrayPoly_eq_of_map_toList {v : Array Poly} {n : Nat} {f : Nat → Poly}
    (h : v.toList.map Array.toList = (List.range n).map (fun i => (f i).toList)) :
    v = Array.ofFn (n := n) fun ⟨i, _⟩ => f i := by
  have hinj : Function.Injective (Array.toList (α := Nat)) :=
    fun ⟨a⟩ ⟨b⟩ hab => congrArg Array.mk hab
  have hlist : v.toList = (List.range n).map f := by
    apply list_eq_of_map hinj
    rw [List.map_map]
    exact h
  rcases v with ⟨xs⟩
  dsimp only at hlist
  subst hlist
  exact arrayOfFnFast_eq n f

private theorem kyber_aMat_eq_of_rows {aMat : Array (Array Poly)} {rho : List (BitVec 8)}
    (hlen : aMat.size = 4)
    (hm01 : (checkMatrixRowFast 4 0 rho false (arrayGetDFast aMat 0 (Array.mk [])) &&
             checkMatrixRowFast 4 1 rho false (arrayGetDFast aMat 1 (Array.mk []))) = true)
    (hm23 : (checkMatrixRowFast 4 2 rho false (arrayGetDFast aMat 2 (Array.mk [])) &&
             checkMatrixRowFast 4 3 rho false (arrayGetDFast aMat 3 (Array.mk []))) = true) :
    aMat = sampleMatrixWith sampleNtt 4 rho false := by
  rcases (Bool.and_eq_true _ _).mp hm01 with ⟨hm0, hm1⟩
  rcases (Bool.and_eq_true _ _).mp hm23 with ⟨hm2, hm3⟩
  unfold sampleMatrixWith
  apply Array.ext
  · rw [hlen, Array.size_ofFn]
  · intro r hr1 hr2
    rw [Array.getElem_ofFn]
    have hget : aMat[r]'hr1 = arrayGetDFast aMat r (Array.mk []) := by
      rw [arrayGetDFast_eq]
      simp [Array.getD, hr1]
    have hr : r < 4 := by simpa using hr2
    rcases r with _ | _ | _ | _ | r
    · rw [hget, checkMatrixRowFast_sound hm0]
    · rw [hget, checkMatrixRowFast_sound hm1]
    · rw [hget, checkMatrixRowFast_sound hm2]
    · rw [hget, checkMatrixRowFast_sound hm3]
    · omega

theorem synKyber_row0_enc_dec :
    kyber1024Encaps compKyberPk compKyberE0 = (compKyberCt0, compKyberSs0) ∧
    kyber1024Decaps compKyberSk compKyberCt0 = compKyberSs0 := by
  have hkey := kyber_key_lits_ok
  unfold checkKyberKeyLits at hkey
  rw [forceListBV8_eq, forceListBV8_eq] at hkey
  rcases (Bool.and_eq_true _ _).mp hkey with ⟨hkey4, hsk_hpk'⟩
  rcases (Bool.and_eq_true _ _).mp hkey4 with ⟨hkey3, hsk_pk'⟩
  rcases (Bool.and_eq_true _ _).mp hkey3 with ⟨hkey2, hhPk'⟩
  rcases (Bool.and_eq_true _ _).mp hkey2 with ⟨hkey1, hsHat'⟩
  rcases (Bool.and_eq_true _ _).mp hkey1 with ⟨hlen', htHat'⟩
  have haTrans :=
    kyber_aMat_eq_of_rows (beq_iff_eq.mp hlen') kyber_mat_01_ok kyber_mat_23_ok
  have htHat : compKyberTHatLit =
      Array.ofFn (n := 4) fun ⟨i, _⟩ => byteDecodeMod 12 ((compKyberPk.drop (384 * i)).take 384) := by
    rw [arrayPoly_eq_of_map_toList (beq_iff_eq.mp htHat')]
    apply congrArg (Array.ofFn (n := 4)); funext ⟨i, _⟩; exact byteDecodeModFast_eq 12 _
  have hsHat : compKyberSHatLit =
      Array.ofFn (n := 4) fun ⟨i, _⟩ =>
        byteDecodeMod 12 (((compKyberSk.take 1536).drop (384 * i)).take 384) := by
    rw [arrayPoly_eq_of_map_toList (beq_iff_eq.mp hsHat')]
    apply congrArg (Array.ofFn (n := 4)); funext ⟨i, _⟩; exact byteDecodeModFast_eq 12 _
  have hhPk : compKyberHPkLit = sha3_256List compKyberPk := by
    rw [beq_iff_eq.mp hhPk', sha3_256Fast_eq]
  have hsk_pk : (compKyberSk.drop 1536).take 1568 = compKyberPk := beq_iff_eq.mp hsk_pk'
  have hsk_hpk : (compKyberSk.drop 3104).take 32 = compKyberHPkLit := beq_iff_eq.mp hsk_hpk'
  have r0 := checkKyberRow_of_split kyber_row0_enc_ok syn_kyber_row0_dec_ok
  exact kyberRow_sound compKyberPk_length compKyberCt0_length compKyberSs0_length
    haTrans htHat hsHat hhPk hsk_pk hsk_hpk r0

end BugInjection.Proofs.Computational.SynPqxdh.KyberRow0Dec
