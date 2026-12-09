/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.BundleSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.SymBundle
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Top
import LibsignalBinary.Proofs.Crypto.Symtab.Top

/-!
# `libsignal-cli` Cryptographic Primitives Subsystem Proof Entrypoint

Discharges both `CryptoSatisfiesModule pl` (`crypto_satisfies`) and the unified whole-subsystem
contract bundle `CryptoFullContracts pl` (`crypto_full_satisfies`) across `Symtab`, `SymBundle`,
`Curve25519`, and `MlKem` (`Incremental768` + `Kyber1024`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Top

open AtomSep (Entails)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement CryptoLoadedCtx CryptoSatisfiesModule
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (getauxval_hwcap_atom_ok)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullPlacement CryptoFullContracts)
open LibsignalBinary.Proofs.Crypto.SymBundle (crypto_sym_holds)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (curve25519_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.Top (mlkem_holds)
open LibsignalBinary.Proofs.Crypto.Symtab.Top (symtab_sound_proof)

/-- Discharges `CryptoSatisfiesModule pl` (`0-sorry`) for `GeneratedLean.CryptoAtoms`
(`LibsignalBinary`). -/
theorem crypto_satisfies {pl : LinkPlacement} (hpl : CryptoSampleNttPlacement pl) :
    CryptoSatisfiesModule pl where
  placement := hpl
  symtab_sound := symtab_sound_proof
  getauxval_hwcap_ok hctx hget hsym hven := by
    rw [hsym]
    exact getauxval_hwcap_atom_ok
      (Entails.trans hctx (by unfold CryptoLoadedCtx; sep_cancel)) hven hget

/-- Discharges the unified cryptographic subsystem contract bundle `CryptoFullContracts pl`
(`0-sorry`) across `SampleNtt` `.symtab` soundness, symmetric primitives (`AES`, `SHA-2`, `HMAC`),
`Curve25519`/`X25519`, and `ML-KEM-768`/`Kyber-1024` (`LibsignalBinary`). -/
theorem crypto_full_satisfies {pl : LinkPlacement} (hpl : CryptoFullPlacement pl) :
    CryptoFullContracts pl where
  placement := hpl
  satisfies := crypto_satisfies hpl.sampleNtt
  sym := crypto_sym_holds hpl.sym
  curve25519 := curve25519_holds hpl.curve25519
  mlkem := mlkem_holds hpl.mlkem

end LibsignalBinary.Proofs.Crypto.Top
