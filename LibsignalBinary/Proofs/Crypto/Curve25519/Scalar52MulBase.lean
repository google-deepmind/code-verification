/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base

/-!
# Shared Placement, Midpoint Invariant, & Contracts for `Scalar52::mul` (`Scalar52MulBase`)

Defines `scalar52MulSym`, `Scalar52MulPlacement`, `Scalar52MulLoadedCtx`, the AAPCS64
specification `scalar52MulSpec` (`x0 = outPtr`, `x1 = aPtr`, `x2 = bPtr`, `stackNeed := 288`),
and the midpoint cut (`+0x0494`, immediately after the first `subtle::black_box::<u8>`
call at `+0x0490`) partitioning the `662`-instruction function into `Scalar52MulHalf1` and
`Scalar52MulHalf2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec Dfrac MachineRegs Reaches SepProp SepPersistent StackBelow
  CalleeSavedAt regsOwn ptsTo ptsToU64 ptsToUninit sepExists
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (edOrderL)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Sym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val scalar52Bytes Scalar52Limbs52 Scalar52Canonical rInvModL
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtom
)

/-! ## 1. Symbol, Atom, Placement, & Persistent Context -/

/-- Mangled symbol name for `Scalar52::mul`. -/
@[expose] def scalar52MulSym : String :=
  "_RNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mul"

abbrev scalar52MulAtom : CodeAtom :=
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtom

abbrev subtleBlackBoxAtom : CodeAtom :=
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom

/-- Static symbol-to-atom and veneer-absence placement invariants for `Scalar52::mul`. -/
structure Scalar52MulPlacement (pl : LinkPlacement) : Prop where
  sym_scalar52_mul : pl.symAddr scalar52MulSym = pl.atomAddr scalar52MulAtom.id := by decide
  sym_black_box : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr subtleBlackBoxAtom.id := by decide
  ven_mul_490 : pl.veneerAt scalar52MulAtom.id 0x0490 = none := by decide
  ven_mul_9dc : pl.veneerAt scalar52MulAtom.id 0x09dc = none := by decide

/-- Persistent loaded code context for `Scalar52::mul`. -/
@[expose] def Scalar52MulLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scalar52MulAtom pl ∗
  CodeAtomLoaded subtleBlackBoxAtom pl

instance instSepPersistentScalar52MulLoadedCtx (pl : LinkPlacement) :
    SepPersistent (Scalar52MulLoadedCtx pl) := by
  unfold Scalar52MulLoadedCtx; infer_instance

/-! ## 2. Top-Level `AbiSpec` (`scalar52MulSpec`) -/

/-- AAPCS64 contract for `Scalar52::mul(out @ x0, a @ x1, b @ x2)`:
computes canonical `(a * b) mod edOrderL` (`montgomery_mul(montgomery_mul(a, b), RR)`).
Frame `0x110` (`272` B, `x29 = sp + 0xb0`, `outPtr` saved at `[x29, #-0x10]`) plus `16` B
for `subtle::black_box::<u8>` (`stackNeed := 288`). -/
@[expose] def scalar52MulSpec (outPtr aPtr bPtr : BitVec 64)
    (dqA dqB : Dfrac) (a b : Scalar52) : AbiSpec where
  stackNeed := 288
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = aPtr ∧ rb.x2 = bPtr ∧
      Scalar52Limbs52 a ∧ Scalar52Limbs52 b ∧
      scalar52Val a * scalar52Val b < pow2_260 * edOrderL⌝ ∗
    ptsToUninit outPtr 40 ∗
    ptsTo aPtr dqA (scalar52Bytes a) ∗
    ptsTo bPtr dqB (scalar52Bytes b)
  post := fun _ _ =>
    (sepExists fun out : Scalar52 =>
      ⌜Scalar52Canonical out ∧
        scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
      ptsTo outPtr .full (scalar52Bytes out)) ∗
    ptsTo aPtr dqA (scalar52Bytes a) ∗
    ptsTo bPtr dqB (scalar52Bytes b)

@[simp] theorem scalar52MulSpec_frameX16 (outPtr aPtr bPtr : BitVec 64)
    (dqA dqB : Dfrac) (a b : Scalar52) :
    (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem scalar52MulSpec_frameX30 (outPtr aPtr bPtr : BitVec 64)
    (dqA dqB : Dfrac) (a b : Scalar52) :
    (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. Midpoint Cut (`+0x0494`) & Segment Contracts -/

/-- Midpoint offset (`+0x0494`) immediately after the first `subtle::black_box::<u8>` call. -/
@[expose] def scalar52MulMidOff : BitVec 64 := 0x0494#64

/-- Exact live-in register & `condSubL_spec` midpoint state at `+0x0494` (immediately after the
first `subtle::black_box::<u8>` call):
- `x22 = L[0]`, `x25 = L[1]`, `x28 = L[2]`,
- `x20, x21, x19, x23, x24` hold the 5 limbs of `d = u - L` (`x20..x23` masked to 52 bits),
- `x0 = d.l4 >>> 63` (returned by `subtle::black_box::<u8>` for conditional add-`L` at `+0x04a0`),
- `d8..d15` preserved from `rb0` for `CalleeSavedPreserved rb0 rb'`. -/
structure Scalar52MulMidState (a b : Scalar52) (rb0 rbM : MachineRegs) (outPtr : BitVec 64) : Prop where
  sp_eq : rbM.sp = rb0.sp - 0x110#64
  fp_eq : rbM.x29 = rb0.sp - 0x60#64
  x22_eq : rbM.x22 = 0x2631a5cf5d3ed#64
  x25_eq : rbM.x25 = 0xdea2f79cd6581#64
  x28_eq : rbM.x28 = 0x14def9#64
  d8_eq : rbM.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rbM.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rbM.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rbM.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rbM.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rbM.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rbM.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rbM.simd.v15.truncate 64 = rb0.simd.v15.truncate 64
  mid_cond_sub :
    ∃ u d : Scalar52,
      u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧
      u.l3.toNat < 2 ^ 52 ∧ u.l4.toNat < 2 ^ 46 ∧
      scalar52Val u < 2 * edOrderL ∧
      (scalar52Val u * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL ∧
      d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64 ∧
      d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
      d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
      d.l3 = u.l3 + d.l2.sshiftRight 63 ∧
      d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64 ∧
      rbM.x20 = d.l0 &&& 0x000f_ffff_ffff_ffff#64 ∧
      rbM.x21 = d.l1 &&& 0x000f_ffff_ffff_ffff#64 ∧
      rbM.x19 = d.l2 &&& 0x000f_ffff_ffff_ffff#64 ∧
      rbM.x23 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
      rbM.x24 = d.l4 ∧
      rbM.x0 = d.l4 >>> 63

/-- Midpoint spatial stack invariant of `Scalar52::mul` at `+0x0494`. -/
@[expose] def scalar52MulMidMem (sp0 outPtr : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit (sp0 - 0x110#64) 0xa0 ∗
  ptsToU64 (sp0 - 0x70#64) .full outPtr ∗
  ptsToUninit (sp0 - 0x68#64) 0x08 ∗
  ptsToU64 (sp0 - 0x60#64) .full rb0.x29 ∗
  ptsToU64 (sp0 - 0x58#64) .full rb0.x30 ∗
  ptsToU64 (sp0 - 0x50#64) .full rb0.x28 ∗
  ptsToU64 (sp0 - 0x48#64) .full rb0.x27 ∗
  ptsToU64 (sp0 - 0x40#64) .full rb0.x26 ∗
  ptsToU64 (sp0 - 0x38#64) .full rb0.x25 ∗
  ptsToU64 (sp0 - 0x30#64) .full rb0.x24 ∗
  ptsToU64 (sp0 - 0x28#64) .full rb0.x23 ∗
  ptsToU64 (sp0 - 0x20#64) .full rb0.x22 ∗
  ptsToU64 (sp0 - 0x18#64) .full rb0.x21 ∗
  ptsToU64 (sp0 - 0x10#64) .full rb0.x20 ∗
  ptsToU64 (sp0 - 0x08#64) .full rb0.x19

/-- First half (`+0x0000 → +0x0494`): Prologue, 5×5 schoolbook + first CIOS reduction, and first
`subtle::black_box::<u8>` call. -/
structure Scalar52MulHalf1Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : Scalar52MulPlacement pl)
      {outPtr aPtr bPtr : BitVec 64} {dqA dqB : Dfrac} {a b : Scalar52}
      {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp : rb0.sp.toNat % 16 = 0)
      (_hx0 : rb0.x0 = outPtr) (_hx1 : rb0.x1 = aPtr) (_hx2 : rb0.x2 = bPtr)
      (_ha : Scalar52Limbs52 a) (_hb : Scalar52Limbs52 b)
      (_hprod : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
      (_hcont : ∀ rbM : MachineRegs,
        Scalar52MulMidState a b rb0 rbM outPtr →
        Reaches onExit (pl.atomAddr scalar52MulAtom.id + scalar52MulMidOff)
          (Scalar52MulLoadedCtx pl ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x110#64) 16 ∗
           scalar52MulMidMem rb0.sp outPtr rb0 ∗
           ptsToUninit outPtr 40 ∗
           ptsTo aPtr dqA (scalar52Bytes a) ∗
           ptsTo bPtr dqB (scalar52Bytes b) ∗ R) post),
      Reaches onExit (pl.atomAddr scalar52MulAtom.id)
        (Scalar52MulLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 288 ∗
         ptsToUninit outPtr 40 ∗
         ptsTo aPtr dqA (scalar52Bytes a) ∗
         ptsTo bPtr dqB (scalar52Bytes b) ∗ R) post

/-- Second half (`+0x0494 → ret`): First conditional subtract `L`, second CIOS multiply by `RR`,
second `subtle::black_box::<u8>` + conditional subtract `L`, store `out`, and epilogue `ret`. -/
structure Scalar52MulHalf2Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : Scalar52MulPlacement pl)
      {outPtr aPtr bPtr : BitVec 64} {dqA dqB : Dfrac} {a b : Scalar52}
      {rb0 rbM : MachineRegs} {R : SepProp}
      (_hsp : rb0.sp.toNat % 16 = 0)
      (_hmid : Scalar52MulMidState a b rb0 rbM outPtr),
      Reaches onExit (pl.atomAddr scalar52MulAtom.id + scalar52MulMidOff)
        (Scalar52MulLoadedCtx pl ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x110#64) 16 ∗
         scalar52MulMidMem rb0.sp outPtr rb0 ∗
         ptsToUninit outPtr 40 ∗
         ptsTo aPtr dqA (scalar52Bytes a) ∗
         ptsTo bPtr dqB (scalar52Bytes b) ∗ R)
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          (sepExists fun rb' : MachineRegs =>
            ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗
            Scalar52MulLoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb0.sp 288 ∗
            (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b).post rb0 rb' ∗ R))

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase
