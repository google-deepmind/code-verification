/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5KeyPairPk1Decomp
import GeneratedLean.VDec.MlKemV5KeyPairPk2Decomp

/-!
# `KeyPairCompressedBytes::{pk1, pk2}` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice`)

Proves `0-sorry` `AbiCallOk` contracts for `KeyPairCompressedBytes::pk1` (`x0 + 0x900`) and
`KeyPairCompressedBytes::pk2` (`x0 + 0x480`) in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`)
via ProofLib V5 Tier-1 (`BufReaches` + `abiCallOk_of_funcIR_buf_noTpidr_gpr_cc`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp emp Entails affine_elim pure_intro)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noRelocs)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5
open LibsignalBinary.Generated.Crypto (
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom
)
open GeneratedLean.VDec.MlKemV5KeyPairPk1Decomp (
  mlkemV5KeyPairPk1_l2 mlkemV5KeyPairPk1_lowerSound
)
open GeneratedLean.VDec.MlKemV5KeyPairPk2Decomp (
  mlkemV5KeyPairPk2_l2 mlkemV5KeyPairPk2_lowerSound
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

/-- `rNvMs0_..._22KeyPairCompressedBytes3pk1Atom` satisfies `mlkemPk1Spec` (`0-sorry`). -/
theorem mlkem_pk1_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom.id)
      (CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl)
      mlkemPk1Spec := by
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr_cc
    (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty mlkemV5KeyPairPk1_l2)
    rfl
    (by decide)
    (mlkemV5KeyPairPk1_lowerSound onExit pl
      (CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl)
      (Arm64EnvCtx.empty (fun _ => 0#64))
      (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun _ => emp)
    (fun xs ys => match xs, ys with
      | [x0], [r0] => ⌜r0 = x0 + 0x900#64⌝
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _)
    (fun xs ab hLen => ?_)
  match xs, hLen with
  | [x0], _ =>
    refine bufWitness_intro (raw := BufRawSem.empty) (m₀ := []) (m₁ := []) (F := emp)
      (rets := [.int .w64 (x0 + 0x900#64)])
      (by buf_enter; buf_steps; exact ⟨⟨_, rfl⟩, rfl⟩)
      (by simp only [interpBufMem, AtomSep.sepConj_emp]; exact Entails.refl _)
      (pure_intro rfl)
      (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)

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

/-- `rNvMs0_..._22KeyPairCompressedBytes3pk2Atom` satisfies `mlkemPk2Spec` (`0-sorry`). -/
theorem mlkem_pk2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom.id)
      (CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl)
      mlkemPk2Spec := by
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr_cc
    (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty mlkemV5KeyPairPk2_l2)
    rfl
    (by decide)
    (mlkemV5KeyPairPk2_lowerSound onExit pl
      (CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl)
      (Arm64EnvCtx.empty (fun _ => 0#64))
      (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun _ => emp)
    (fun xs ys => match xs, ys with
      | [x0], [r0] => ⌜r0 = x0 + 0x480#64⌝
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _)
    (fun xs ab hLen => ?_)
  match xs, hLen with
  | [x0], _ =>
    refine bufWitness_intro (raw := BufRawSem.empty) (m₀ := []) (m₁ := []) (F := emp)
      (rets := [.int .w64 (x0 + 0x480#64)])
      (by buf_enter; buf_steps; exact ⟨⟨_, rfl⟩, rfl⟩)
      (by simp only [interpBufMem, AtomSep.sepConj_emp]; exact Entails.refl _)
      (pure_intro rfl)
      (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)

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
