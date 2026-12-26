/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import

/-!
# AAPCS64 Specification & Placement for `validate_pk_bytes` (`ValidatePkSteps`)

Defines `validatePkBytesSym`, `validatePkAtom`, `ValidatePkPlacement`, `ValidatePkLoadedCtx`,
and `validatePkBytesSpec` for `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps

open AtomSep (Dfrac SepProp SepPersistent AbiSpec ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memsetAtom)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom cst16_off3bc0Atom)
open LibsignalBinary.Generated.Runtime (bcmpAtom memcmpAtom)
open CryptoGames.MLKEM (mlkem768Incremental)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement KeccakNeonLoadedCtx)

/-- Mangled symbol name for `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes`. -/
abbrev validatePkBytesSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytes"

/-- CodeAtom alias for `mlkem768::incremental::validate_pk_bytes`. -/
abbrev validatePkAtom : AtomSep.ObjLink.CodeAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom

/-- Static symbol-resolution and veneer-absence invariants for `validate_pk_bytes` and its callees. -/
structure ValidatePkPlacement (pl : LinkPlacement) : Prop extends KeccakNeonPlacement pl where
  sym_validate_pk_bytes : pl.symAddr validatePkBytesSym = pl.atomAddr validatePkAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  sym_bcmp : pl.symAddr "bcmp" = pl.atomAddr bcmpAtom.id := by decide
  sym_memcmp : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id := by decide
  ven_bcmp : pl.veneerAt bcmpAtom.id 0 = none := by decide
  ven_048 : pl.veneerAt validatePkAtom.id 0x048 = none := by decide
  ven_088 : pl.veneerAt validatePkAtom.id 0x088 = none := by decide
  ven_24c : pl.veneerAt validatePkAtom.id 0x24c = none := by decide
  ven_360 : pl.veneerAt validatePkAtom.id 0x360 = none := by decide
  ven_434 : pl.veneerAt validatePkAtom.id 0x434 = none := by decide
  ven_448 : pl.veneerAt validatePkAtom.id 0x448 = none := by decide
  ven_578 : pl.veneerAt validatePkAtom.id 0x578 = none := by decide
  ven_588 : pl.veneerAt validatePkAtom.id 0x588 = none := by decide
  ven_6b4 : pl.veneerAt validatePkAtom.id 0x6b4 = none := by decide
  ven_6c4 : pl.veneerAt validatePkAtom.id 0x6c4 = none := by decide
  ven_7e8 : pl.veneerAt validatePkAtom.id 0x7e8 = none := by decide
  ven_7fc : pl.veneerAt validatePkAtom.id 0x7fc = none := by decide
  ven_818 : pl.veneerAt validatePkAtom.id 0x818 = none := by decide

/-- Persistent code and `.rodata` context for `validate_pk_bytes` and its callees. -/
@[expose] def ValidatePkLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded validatePkAtom pl ∗ KeccakNeonLoadedCtx pl ∗ CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded bcmpAtom pl ∗ CodeAtomLoaded memcmpAtom pl ∗ RODataAtomLoaded cst16_off3bc0Atom pl

instance instSepPersistentValidatePkLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ValidatePkLoadedCtx pl) := by unfold ValidatePkLoadedCtx; infer_instance

/-- AAPCS64 contract for `mlkem768::incremental::validate_pk_bytes(hdr @ x0/x1, ek @ x2/x3)`.
Frame uses `64 + 4096 + 624 = 4784` B plus `1040` B for `keccak2<136, 0x06>` (`stackNeed := 5824`). -/
@[expose] def validatePkBytesSpec (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) : AbiSpec where
  stackNeed := 5824
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧
      rb.x2 = ekPtr ∧ rb.x3 = BitVec.ofNat 64 ek.length ∧
      hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64⌝ ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek
  post := fun _ rb' =>
    ⌜(if mlkem768Incremental.validPkBytes hdr ek then rb'.x0 = 0xff#64
      else (rb'.x0 = 0#64 ∨ rb'.x0 = 2#64)) ∧
      (rb'.x0.truncate 8 == 0xff#8) = mlkem768Incremental.validPkBytes hdr ek⌝ ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek

#derive_abi_frames validatePkBytesSpec

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps
