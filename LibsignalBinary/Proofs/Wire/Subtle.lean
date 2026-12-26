/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import
meta import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.WireV5SubtleBlackBoxU8Decomp

/-!
# `subtle::black_box::<u8>` Verification (`LibsignalBinary.Proofs.Wire.Subtle`)

Proves the `AbiCallOk` (`Reaches`) contract for
`_RINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rs` in `GeneratedLean.WireAtoms`
using ProofLib V5 Tier 1 (`Mem2Reg` + `BufReaches` + `v5_vcgen`) over the decompiled
`WireV5SubtleBlackBoxU8Decomp` certificate.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Subtle

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp emp Entails)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noRelocs)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.Core.V5 (Mem2RegPlan checkMem2Reg inferEntryAbs)
open ProofLib.Arm64.V4 (Arm64EnvCtx)
open ProofLib.Arm64.V4.Bridges (matchGprList)
open ProofLib.Arm64.V5 (abiCallOk_of_funcIR_buf_noTpidr_gpr bufWitness_intro interpBufMem_arm64_nil)
open LibsignalBinary.Generated.Wire (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom
)
open GeneratedLean.VDec.WireV5SubtleBlackBoxU8Decomp (
  subtleBlackBoxU8_l2 subtleBlackBoxU8_lowerSound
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

#derive_abi_frames subtleBlackBoxU8Spec

private def subtlePlan : Mem2RegPlan :=
  { fields := [⟨0, 12, .w8⟩]
    kept := []
    retArities := []
    entryAbs := inferEntryAbs subtleBlackBoxU8_l2 [] }

private theorem subtlePlan_ok : checkMem2Reg subtleBlackBoxU8_l2 subtlePlan = true := by
  decide

/-- `rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom` satisfies
`subtleBlackBoxU8Spec` (`0-sorry`). -/
theorem subtle_black_box_u8_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom.id)
      (CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom pl)
      subtleBlackBoxU8Spec := by
  have hLower :=
    subtleBlackBoxU8_lowerSound onExit pl
      (CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom pl)
      (Arm64EnvCtx.empty (fun _ => 0#64))
      (Entails.refl _)
      (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (nArgs := 1) (nRets := 1)
    subtlePlan_ok rfl (Nat.le_refl _) hLower
    (fun _ => emp)
    (fun xs rs => match xs, rs with
      | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _)
    (fun xs ab hLen => ?_)
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp)
    (rets := [.int .w64 ((x0.truncate 8).zeroExtend 64)]) ?_ ?_ ?_
    (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)
  · v5_vcgen
  · simp [interpBufMem_arm64_nil]
    exact Entails.refl _
  · simp [interpBufMem_arm64_nil, matchGprList]
    exact Entails.refl _

/-- Symbol-addressed `AbiCallOk` contract for `subtle::black_box::<u8>` (`0-sorry`). -/
theorem subtle_black_box_u8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : AtomSep.SepProp}
    (hsym : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom.id)
    (hcode : ctx ⊢
      CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom pl) :
    AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (subtle_black_box_u8_atom_ok onExit pl)

end LibsignalBinary.Proofs.Wire.Subtle
