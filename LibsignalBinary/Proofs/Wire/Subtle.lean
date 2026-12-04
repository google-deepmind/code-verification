/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import

/-!
# `subtle::black_box::<u8>` Verification (`LibsignalBinary.Proofs.Wire.Subtle`)

Proves the `AbiCallOk` (`Reaches`) contract for
`_RINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rs` in `GeneratedLean.WireAtoms`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Subtle

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp emp)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Wire (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom
)

/-- Symbol name of `subtle::black_box::<u8>` monomorphized in `hpke_rs`. -/
@[expose] def subtleBlackBoxU8Sym : String :=
  "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rs"

/-- AAPCS64 contract for `subtle::black_box::<u8>`: spills the low byte of `x0` to `[sp + 12]`,
reloads it zero-extended into `x0`, and returns with no heap or global side effects. -/
@[expose] def subtleBlackBoxU8Spec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = (rb.x0.truncate 8).zeroExtend 64⌝

theorem subtleBlackBoxU8Spec_frameX16 : subtleBlackBoxU8Spec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem subtleBlackBoxU8Spec_frameX30 : subtleBlackBoxU8Spec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom` satisfies
`subtleBlackBoxU8Spec` (`0-sorry`). -/
theorem subtle_black_box_u8_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom.id)
      (CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom pl)
      subtleBlackBoxU8Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [subtleBlackBoxU8Spec]
  sym_stack_alloc 16
  sym_steps
  sym_stack_free
  sym_ret

/-- Symbol-addressed `AbiCallOk` contract for `subtle::black_box::<u8>` (`0-sorry`). -/
theorem subtle_black_box_u8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : Carbon.SepProp}
    (hsym : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom.id)
    (hcode : ctx ⊢
      CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom pl) :
    AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (subtle_black_box_u8_atom_ok onExit pl)

end LibsignalBinary.Proofs.Wire.Subtle
