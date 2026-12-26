/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

/-!
# Binomial NTT `cbd2` Vector Soundness (`FromSeedCbdPure`)

Reusable `sampleVecCbd2` projections and `binomNtt_cbd2_spec` connecting `neonCbd2Poly16` and
`neonPolyNttBinomial16` across `sHat`, `eHat`, and `rHat` in ML-KEM (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure

open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (polyBounded16_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecPolyNttBinom_eq)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (vec128ToPoly16_size)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  neonCbd2Poly16 neonCbd2Poly16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonPolyNttBinomial16 neonPolyNttBinomial16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)

private theorem map_ofFn_getD_3 (f : Fin 3 → Poly) (g : Poly → Poly) :
    ((Array.ofFn f).map g).getD 0 zeroPoly = g (f 0) ∧
    ((Array.ofFn f).map g).getD 1 zeroPoly = g (f 1) ∧
    ((Array.ofFn f).map g).getD 2 zeroPoly = g (f 2) := by
  rw [Array.map_ofFn]
  unfold Array.getD
  have hsz : (Array.ofFn (g ∘ f)).size = 3 := Array.size_ofFn
  refine ⟨?_, ?_, ?_⟩ <;> { simp only [hsz, Nat.reduceLT, ↓reduceDIte]; exact Array.getElem_ofFn (h := by simp) }

theorem sampleVecCbd2_sHat_getD {sigma : List (BitVec 8)} (hsig : sigma.length = 32) :
    ((sampleVecCbd2 3 sigma 0).map polyNtt).getD 0 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [0#8]))) ∧
    ((sampleVecCbd2 3 sigma 0).map polyNtt).getD 1 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [1#8]))) ∧
    ((sampleVecCbd2 3 sigma 0).map polyNtt).getD 2 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [2#8]))) := by
  have htake : sigma.take 32 = sigma := by rw [← hsig, List.take_length]
  unfold sampleVecCbd2; rw [htake]; exact map_ofFn_getD_3 _ polyNtt

theorem sampleVecCbd2_eHat_getD {sigma : List (BitVec 8)} (hsig : sigma.length = 32) :
    ((sampleVecCbd2 3 sigma 3).map polyNtt).getD 0 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [3#8]))) ∧
    ((sampleVecCbd2 3 sigma 3).map polyNtt).getD 1 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [4#8]))) ∧
    ((sampleVecCbd2 3 sigma 3).map polyNtt).getD 2 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [5#8]))) := by
  have htake : sigma.take 32 = sigma := by rw [← hsig, List.take_length]
  unfold sampleVecCbd2; rw [htake]; exact map_ofFn_getD_3 _ polyNtt

@[simp] theorem neonCbd2Poly16_size (bs : List (BitVec 8)) :
    (neonCbd2Poly16 bs).size = 256 := by simp [neonCbd2Poly16]

@[simp] theorem neonPolyNttBinomial16_size {p : Poly16} (hp : p.size = 256) :
    (neonPolyNttBinomial16 p).size = 256 := by
  rw [← vecPolyNttBinom_eq hp]
  exact vec128ToPoly16_size _

theorem binomNtt_cbd2_spec {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    let out := neonPolyNttBinomial16 (neonCbd2Poly16 bs)
    PolyBounded16 1664 out ∧ PolyRepresents out (polyNtt (samplePolyCbd2 bs)) := by
  dsimp only
  obtain ⟨hbnd2, hrep⟩ := neonCbd2Poly16_spec hbs
  have hbnd3 : PolyBounded16 3 (neonCbd2Poly16 bs) := polyBounded16_mono (by omega) hbnd2
  have hf : (samplePolyCbd2 bs).size = 256 := by simp [samplePolyCbd2]
  obtain ⟨_, hbndOut, hrepOut⟩ := neonPolyNttBinomial16_spec hbnd3 hrep hf
  exact ⟨hbndOut, hrepOut⟩

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
