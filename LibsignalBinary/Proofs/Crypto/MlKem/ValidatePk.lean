/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkCore -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon

/-!
# Top-Level AAPCS64 Proof of `mlkem768::incremental::validate_pk_bytes` (`ValidatePk`)

Discharges `KeccakNeonContracts pl` in `ValidatePkCore` via `KeccakNeon.keccak_neon_holds` to yield
unconditional `+0x0` `AbiCallOk` contracts (`validate_pk_bytes_atom_ok`, `validate_pk_bytes_sym_ok`)
for `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk

open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac AbiCallOk)
open Carbon.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkCore (
  validatePkBytesSym validatePkAtom ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec
  validate_pk_bytes_core_atom_ok validate_pk_bytes_core_sym_ok
)

export LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkCore (
  validatePkBytesSym validatePkAtom ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec
)

/-- Unconditional atom-level `+0x0` `AbiCallOk` contract for `validate_pk_bytes`. -/
theorem validate_pk_bytes_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr validatePkAtom.id) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) :=
  validate_pk_bytes_core_atom_ok hpl (keccak_neon_holds hpl.toKeccakNeonPlacement)
    hdrPtr ekPtr dqHdr dqEk hdr ek

/-- Unconditional symbol-level `+0x0` `AbiCallOk` contract for `validate_pk_bytes`. -/
theorem validate_pk_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr validatePkBytesSym) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) :=
  validate_pk_bytes_core_sym_ok hpl (keccak_neon_holds hpl.toKeccakNeonPlacement)
    hdrPtr ekPtr dqHdr dqEk hdr ek

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk
