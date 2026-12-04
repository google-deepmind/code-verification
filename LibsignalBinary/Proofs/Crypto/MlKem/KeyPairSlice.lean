/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import

/-!
# `KeyPairCompressedBytes::{pk1, pk2}` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice`)

Proves `0-sorry` `AbiCallOk` contracts for `KeyPairCompressedBytes::pk1` (`x0 + 0x900`) and
`KeyPairCompressedBytes::pk2` (`x0 + 0x480`) in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp emp)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom
)

/-- Symbol name of `libcrux_ml_kem::mlkem768::incremental::KeyPairCompressedBytes::pk1`. -/
@[expose] def mlkemPk1Sym : String :=
  "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1"

/-- Symbol name of `libcrux_ml_kem::mlkem768::incremental::KeyPairCompressedBytes::pk2`. -/
@[expose] def mlkemPk2Sym : String :=
  "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2"

/-- AAPCS64 contract for `KeyPairCompressedBytes::pk1(&self) -> &[u8; 64]`: returns `self + 0x900`. -/
@[expose] def mlkemPk1Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 0x900#64⌝

theorem mlkemPk1Spec_frameX16 : mlkemPk1Spec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mlkemPk1Spec_frameX30 : mlkemPk1Spec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `rNvMs0_..._22KeyPairCompressedBytes3pk1Atom` satisfies `mlkemPk1Spec` (`0-sorry`). -/
theorem mlkem_pk1_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom.id)
      (CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl)
      mlkemPk1Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [mlkemPk1Spec]
  sym_steps
  sym_ret

/-- Symbol-addressed `AbiCallOk` contract for `KeyPairCompressedBytes::pk1` (`0-sorry`). -/
theorem mlkem_pk1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp}
    (hsym : pl.symAddr mlkemPk1Sym =
      pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom.id)
    (hcode : ctx ⊢
      CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl) :
    AbiCallOk onExit (pl.symAddr mlkemPk1Sym) ctx mlkemPk1Spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (mlkem_pk1_atom_ok onExit pl)

/-- AAPCS64 contract for `KeyPairCompressedBytes::pk2(&self) -> &[u8; 1152]`: returns `self + 0x480`. -/
@[expose] def mlkemPk2Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 0x480#64⌝

theorem mlkemPk2Spec_frameX16 : mlkemPk2Spec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mlkemPk2Spec_frameX30 : mlkemPk2Spec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `rNvMs0_..._22KeyPairCompressedBytes3pk2Atom` satisfies `mlkemPk2Spec` (`0-sorry`). -/
theorem mlkem_pk2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom.id)
      (CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl)
      mlkemPk2Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [mlkemPk2Spec]
  sym_steps
  sym_ret

/-- Symbol-addressed `AbiCallOk` contract for `KeyPairCompressedBytes::pk2` (`0-sorry`). -/
theorem mlkem_pk2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp}
    (hsym : pl.symAddr mlkemPk2Sym =
      pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom.id)
    (hcode : ctx ⊢
      CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl) :
    AbiCallOk onExit (pl.symAddr mlkemPk2Sym) ctx mlkemPk2Spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (mlkem_pk2_atom_ok onExit pl)

end LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice
