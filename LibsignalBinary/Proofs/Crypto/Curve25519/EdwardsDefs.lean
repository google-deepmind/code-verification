/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base

/-!
# Shared Curve25519 / Ed25519 Memory Layouts & Cross-Module `AbiSpec`s (`EdwardsDefs`)

Defines the concrete 64-bit radix-51 point layouts (`Ed51Point`, `Proj51Point`,
`Completed51Point`, `ProjNiels51`, `AffineNiels51`), limb-headroom invariants, mathematical
representation predicates on $E(\mathbb{F}_{p_{25519}})$, and cross-module `AbiSpec` interfaces
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs

open Carbon (
  SepProp Dfrac AbiSpec ptsTo ptsToUninit ptsToU8 ptsToU64 emp sepExists
)
open VerifiedLibraries.Common (
  p25519 edOrderL fpAdd fpSub fpMul fpSq fpInv sqrtM1 edD edD2
  EdPoint edZero edBasepoint edOnCurve edAdd edNeg edSub edSmul
  encodeEd decodeEdDalek clampScalarBytes clampScalar leBytesToNat natToLeBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide
  fe51Zero fe51One fe51Zero_tight fe51One_tight fe51ToFp_zero fe51ToFp_one
)

/-- Birational map $u = (1 + y) \cdot (1 - y)^{-1} \bmod p$ from twisted Edwards to Montgomery
    (definitionally equal to `Birational.edToMontU`). -/
@[expose] def edToMontU (P : EdPoint) : Nat :=
  fpMul (fpAdd 1 P.y) (fpInv (fpSub 1 P.y))

/-! ## 1. Intermediate Limb Bound (`Fe51Med`: `< 2^53`) -/

/-- Medium limb invariant (`< 2^53`): satisfied by `fe51Add` of two `Fe51Tight` elements and
    contained in `Fe51Wide` (`< 2^54`). -/
@[expose] def Fe51Med (fe : Fe51) : Prop :=
  fe.l0.toNat < 2 ^ 53 ∧
  fe.l1.toNat < 2 ^ 53 ∧
  fe.l2.toNat < 2 ^ 53 ∧
  fe.l3.toNat < 2 ^ 53 ∧
  fe.l4.toNat < 2 ^ 53

theorem Fe51Tight.toMed {fe : Fe51} (h : Fe51Tight fe) : Fe51Med fe := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem Fe51Med.toWide {fe : Fe51} (h : Fe51Med fe) : Fe51Wide fe := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## 2. `EdwardsPoint` (`160` Bytes: `(X, Y, Z, T)`) -/

/-- Concrete 160-byte `curve25519_dalek::edwards::EdwardsPoint` `(X, Y, Z, T)`. -/
structure Ed51Point where
  X : Fe51
  Y : Fe51
  Z : Fe51
  T : Fe51
  deriving DecidableEq, Repr

@[expose] def ed51Bytes (pt : Ed51Point) : List (BitVec 8) :=
  fe51Bytes pt.X ++ fe51Bytes pt.Y ++ fe51Bytes pt.Z ++ fe51Bytes pt.T

@[simp] theorem length_ed51Bytes (pt : Ed51Point) : (ed51Bytes pt).length = 160 := by
  simp [ed51Bytes]

@[expose] def ed51PtsTo (ptr : BitVec 64) (dq : Dfrac) (pt : Ed51Point) : SepProp :=
  ptsTo ptr dq (fe51Bytes pt.X) ∗
  ptsTo (ptr + 40#64) dq (fe51Bytes pt.Y) ∗
  ptsTo (ptr + 80#64) dq (fe51Bytes pt.Z) ∗
  ptsTo (ptr + 120#64) dq (fe51Bytes pt.T)

theorem ptsTo_ed51Bytes_eq (ptr : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo ptr dq (ed51Bytes pt) = ed51PtsTo ptr dq pt := by
  dsimp only [ed51Bytes, ed51PtsTo]
  simp only [List.append_assoc]
  rw [Carbon.ptsTo_append (by simp)]
  rw [Carbon.ptsTo_append (by simp)]
  rw [Carbon.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]
  rfl

@[expose] def Ed51Tight (pt : Ed51Point) : Prop :=
  Fe51Tight pt.X ∧ Fe51Tight pt.Y ∧ Fe51Tight pt.Z ∧ Fe51Tight pt.T

/-- Extended homogeneous representation `(X : Y : Z : T)` of an affine `P : EdPoint` on $E(\mathbb{F}_p)$. -/
@[expose] def Ed51Valid (pt : Ed51Point) (P : EdPoint) : Prop :=
  Ed51Tight pt ∧
  edOnCurve P = true ∧
  fe51ToFp pt.Z ≠ 0 ∧
  fpMul P.x (fe51ToFp pt.Z) = fe51ToFp pt.X ∧
  fpMul P.y (fe51ToFp pt.Z) = fe51ToFp pt.Y ∧
  fpMul (fpMul P.x P.y) (fe51ToFp pt.Z) = fe51ToFp pt.T

/-- Identity `EdwardsPoint` `(0, 1, 1, 0)` (`.Lanon...0`). -/
@[expose] def fe51EdZero : Ed51Point :=
  ⟨fe51Zero, fe51One, fe51One, fe51Zero⟩

theorem fe51EdZero_valid : Ed51Valid fe51EdZero edZero := by
  refine ⟨⟨fe51Zero_tight, fe51One_tight, fe51One_tight, fe51Zero_tight⟩, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · dsimp only [fe51EdZero]; rw [fe51ToFp_one]; decide
  · dsimp only [fe51EdZero]; rw [fe51ToFp_one, fe51ToFp_zero]; decide
  · dsimp only [fe51EdZero]; rw [fe51ToFp_one]; decide
  · dsimp only [fe51EdZero]; rw [fe51ToFp_one, fe51ToFp_zero]; decide

/-! ## 3. `ProjectivePoint` (`120`B), `CompletedPoint` (`160`B), & Niels Points -/

/-- Concrete 120-byte `curve_models::ProjectivePoint` `(X, Y, Z)`. -/
structure Proj51Point where
  X : Fe51
  Y : Fe51
  Z : Fe51
  deriving DecidableEq, Repr

@[expose] def proj51Bytes (pt : Proj51Point) : List (BitVec 8) :=
  fe51Bytes pt.X ++ fe51Bytes pt.Y ++ fe51Bytes pt.Z

@[simp] theorem length_proj51Bytes (pt : Proj51Point) : (proj51Bytes pt).length = 120 := by
  simp [proj51Bytes]

@[expose] def Proj51Tight (pt : Proj51Point) : Prop :=
  Fe51Tight pt.X ∧ Fe51Tight pt.Y ∧ Fe51Tight pt.Z

@[expose] def Proj51Valid (pt : Proj51Point) (P : EdPoint) : Prop :=
  Proj51Tight pt ∧
  edOnCurve P = true ∧
  fe51ToFp pt.Z ≠ 0 ∧
  fpMul P.x (fe51ToFp pt.Z) = fe51ToFp pt.X ∧
  fpMul P.y (fe51ToFp pt.Z) = fe51ToFp pt.Y

/-- Concrete 160-byte `curve_models::CompletedPoint` `(X, Y, Z, T)` in $\mathbb{P}^1 \times \mathbb{P}^1$. -/
structure Completed51Point where
  X : Fe51
  Y : Fe51
  Z : Fe51
  T : Fe51
  deriving DecidableEq, Repr

@[expose] def completed51Bytes (pt : Completed51Point) : List (BitVec 8) :=
  fe51Bytes pt.X ++ fe51Bytes pt.Y ++ fe51Bytes pt.Z ++ fe51Bytes pt.T

@[simp] theorem length_completed51Bytes (pt : Completed51Point) :
    (completed51Bytes pt).length = 160 := by
  simp [completed51Bytes]

@[expose] def Completed51Wide (pt : Completed51Point) : Prop :=
  Fe51Wide pt.X ∧ Fe51Wide pt.Y ∧ Fe51Wide pt.Z ∧ Fe51Wide pt.T

@[expose] def Completed51Valid (pt : Completed51Point) (P : EdPoint) : Prop :=
  Completed51Wide pt ∧
  edOnCurve P = true ∧
  fe51ToFp pt.Z ≠ 0 ∧
  fe51ToFp pt.T ≠ 0 ∧
  fpMul P.x (fe51ToFp pt.Z) = fe51ToFp pt.X ∧
  fpMul P.y (fe51ToFp pt.T) = fe51ToFp pt.Y

/-- Concrete 160-byte `curve_models::ProjectiveNielsPoint` `(Y_plus_X, Y_minus_X, Z, T2d)`. -/
structure ProjNiels51 where
  Y_plus_X : Fe51
  Y_minus_X : Fe51
  Z : Fe51
  T2d : Fe51
  deriving DecidableEq, Repr

@[expose] def projNiels51Bytes (n : ProjNiels51) : List (BitVec 8) :=
  fe51Bytes n.Y_plus_X ++ fe51Bytes n.Y_minus_X ++ fe51Bytes n.Z ++ fe51Bytes n.T2d

@[simp] theorem length_projNiels51Bytes (n : ProjNiels51) :
    (projNiels51Bytes n).length = 160 := by
  simp [projNiels51Bytes]

@[expose] def ProjNiels51Med (n : ProjNiels51) : Prop :=
  Fe51Med n.Y_plus_X ∧ Fe51Med n.Y_minus_X ∧ Fe51Tight n.Z ∧ Fe51Tight n.T2d

@[expose] def ProjNiels51Valid (n : ProjNiels51) (Q : EdPoint) : Prop :=
  ProjNiels51Med n ∧
  edOnCurve Q = true ∧
  fe51ToFp n.Z ≠ 0 ∧
  fpMul (fpAdd Q.y Q.x) (fe51ToFp n.Z) = fe51ToFp n.Y_plus_X ∧
  fpMul (fpSub Q.y Q.x) (fe51ToFp n.Z) = fe51ToFp n.Y_minus_X ∧
  fpMul (fpMul edD2 (fpMul Q.x Q.y)) (fe51ToFp n.Z) = fe51ToFp n.T2d

/-- Concrete 120-byte `curve_models::AffineNielsPoint` `(y_plus_x, y_minus_x, xy2d)`. -/
structure AffineNiels51 where
  y_plus_x : Fe51
  y_minus_x : Fe51
  xy2d : Fe51
  deriving DecidableEq, Repr

@[expose] def affineNiels51Bytes (n : AffineNiels51) : List (BitVec 8) :=
  fe51Bytes n.y_plus_x ++ fe51Bytes n.y_minus_x ++ fe51Bytes n.xy2d

@[simp] theorem length_affineNiels51Bytes (n : AffineNiels51) :
    (affineNiels51Bytes n).length = 120 := by
  simp [affineNiels51Bytes]

@[expose] def AffineNiels51Tight (n : AffineNiels51) : Prop :=
  Fe51Tight n.y_plus_x ∧ Fe51Tight n.y_minus_x ∧ Fe51Tight n.xy2d

@[expose] def AffineNiels51Valid (n : AffineNiels51) (Q : EdPoint) : Prop :=
  AffineNiels51Tight n ∧
  edOnCurve Q = true ∧
  fe51ToFp n.y_plus_x = fpAdd Q.y Q.x ∧
  fe51ToFp n.y_minus_x = fpSub Q.y Q.x ∧
  fe51ToFp n.xy2d = fpMul edD2 (fpMul Q.x Q.y)

/-! ## 4. Pure `sqrt_ratio_i` Specification & Cross-Module `AbiSpec`s -/

/-- Pure specification of `FieldElement51::sqrt_ratio_i(u, v) -> (Choice, FieldElement51)`
    on canonical field elements `U, V < p25519`:
    - If `U = 0`, returns `(true, 0)`.
    - Else if `V = 0`, returns `(false, 0)`.
    - Else if `∃ r < p25519, fpMul (fpSq r) V = U`, returns `(true, r)` where `r % 2 = 0` is the
      unique non-negative (even) square root of `U / V`.
    - Else returns `(false, r)` where `r % 2 = 0` and `fpMul (fpSq r) V = fpMul sqrtM1 U`. -/
@[expose] def SqrtRatioIPost (U V : Nat) (ok : Bool) (R : Nat) : Prop :=
  R < p25519 ∧
  R % 2 = 0 ∧
  if U = 0 then
    ok = true ∧ R = 0
  else if V = 0 then
    ok = false ∧ R = 0
  else if ok then
    fpMul (fpSq R) V = U
  else
    fpMul (fpSq R) V = fpMul sqrtM1 U

/-- AAPCS64 contract for `FieldElement51::sqrt_ratio_i(out_x0, u_x1, v_x2)`. -/
@[expose] def fe51SqrtRatioISpec (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac)
    (u v : Fe51) : AbiSpec where
  stackNeed := 1760
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = uPtr ∧
      rb.x2 = vPtr ∧
      Fe51Wide u ∧
      Fe51Wide v ∧
      outPtr.toNat + 48 ≤ 2 ^ 64 ∧
      uPtr.toNat + 40 ≤ 2 ^ 64 ∧
      vPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 48 ∗
    ptsTo uPtr dqU (fe51Bytes u) ∗
    ptsTo vPtr dqV (fe51Bytes v)
  post := fun _ _ =>
    (sepExists fun ok : Bool => sepExists fun r : Fe51 =>
      ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) ok (fe51ToFp r)⌝ ∗
      ptsToU8 outPtr .full (if ok then 1#8 else 0#8) ∗
      ptsToUninit (outPtr + 1#64) 7 ∗
      ptsTo (outPtr + 8#64) .full (fe51Bytes r)) ∗
    ptsTo uPtr dqU (fe51Bytes u) ∗
    ptsTo vPtr dqV (fe51Bytes v)

theorem fe51SqrtRatioISpec_frameX16 (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac)
    (u v : Fe51) : (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem fe51SqrtRatioISpec_frameX30 (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac)
    (u v : Fe51) : (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Postcondition memory layout for `Option<EdwardsPoint>` (`168` bytes: 8B tag + 160B payload). -/
@[expose] def optEd51PtsTo (outPtr : BitVec 64) : Option EdPoint → SepProp
  | none =>
      ptsToU64 outPtr .full 0#64 ∗
      ptsToUninit (outPtr + 8#64) 160
  | some P =>
      ptsToU64 outPtr .full 1#64 ∗
      sepExists fun pt : Ed51Point =>
        ⌜Ed51Valid pt P⌝ ∗
        ptsTo (outPtr + 8#64) .full (ed51Bytes pt)

/-- AAPCS64 `x8`-sret contract for `CompressedEdwardsY::decompress(out_x8, in_x0)` -> `decodeEdDalek`. -/
@[expose] def decompressSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (yBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 2240
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = inPtr ∧
      yBytes.length = 32 ∧
      outPtr.toNat + 168 ≤ 2 ^ 64 ∧
      inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 168 ∗
    ptsTo inPtr dqIn yBytes
  post := fun _ _ =>
    optEd51PtsTo outPtr (decodeEdDalek yBytes) ∗
    ptsTo inPtr dqIn yBytes

theorem decompressSpec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (yBytes : List (BitVec 8)) : (decompressSpec outPtr inPtr dqIn yBytes).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem decompressSpec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (yBytes : List (BitVec 8)) : (decompressSpec outPtr inPtr dqIn yBytes).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `EdwardsPoint::compress(out_x8, self_x0)` -> `encodeEd P`. -/
@[expose] def edwardsCompressSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : AbiSpec where
  stackNeed := 1552
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      Ed51Valid pt P ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ _ =>
    ptsTo outPtr .full (encodeEd P) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

theorem edwardsCompressSpec_frameX16 (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) :
    (edwardsCompressSpec outPtr selfPtr dqSelf pt P).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem edwardsCompressSpec_frameX30 (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) :
    (edwardsCompressSpec outPtr selfPtr dqSelf pt P).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `EdwardsPoint::to_montgomery(out_x8, self_x0)` -> `edToMontU P`. -/
@[expose] def edwardsToMontgomerySpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : AbiSpec where
  stackNeed := 1392
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      Ed51Valid pt P ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ _ =>
    ptsTo outPtr .full (natToLeBytes 32 (edToMontU P)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

theorem edwardsToMontgomerySpec_frameX16 (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) :
    (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem edwardsToMontgomerySpec_frameX30 (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) :
    (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `<EdwardsPoint as ConstantTimeEq>::ct_eq(a_x0, b_x1)`. -/
@[expose] def edwardsCtEqSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (ptA ptB : Ed51Point) (P Q : EdPoint) : AbiSpec where
  stackNeed := 512
  pre := fun rb =>
    ⌜rb.x0 = ptrA ∧
      rb.x1 = ptrB ∧
      Ed51Valid ptA P ∧
      Ed51Valid ptB Q ∧
      ptrA.toNat + 160 ≤ 2 ^ 64 ∧
      ptrB.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsTo ptrA dqA (ed51Bytes ptA) ∗
    ptsTo ptrB dqB (ed51Bytes ptB)
  post := fun _ rb' =>
    ⌜rb'.x0 = if decide (P = Q) then 1#64 else 0#64⌝ ∗
    ptsTo ptrA dqA (ed51Bytes ptA) ∗
    ptsTo ptrB dqB (ed51Bytes ptB)

theorem edwardsCtEqSpec_frameX16 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (ptA ptB : Ed51Point) (P Q : EdPoint) :
    (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem edwardsCtEqSpec_frameX30 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (ptA ptB : Ed51Point) (P Q : EdPoint) :
    (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `EdwardsPoint::mul_base_clamped(out_x8, bytes_x0)`:
    clamps the 32-byte buffer `[scalarPtr]` in-place to `clampScalarBytes bs` and writes
    `edSmul (clampScalar bs) edBasepoint` to `[outPtr]`. -/
@[expose] def edwardsMulBaseClampedSpec (outPtr scalarPtr : BitVec 64)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 1696
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = scalarPtr ∧
      bs.length = 32 ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo scalarPtr .full bs
  post := fun _ _ =>
    (sepExists fun pt : Ed51Point =>
      ⌜Ed51Valid pt (edSmul (clampScalar bs) edBasepoint)⌝ ∗
      ptsTo outPtr .full (ed51Bytes pt)) ∗
    ptsTo scalarPtr .full (clampScalarBytes bs)

theorem edwardsMulBaseClampedSpec_frameX16 (outPtr scalarPtr : BitVec 64)
    (bs : List (BitVec 8)) :
    (edwardsMulBaseClampedSpec outPtr scalarPtr bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem edwardsMulBaseClampedSpec_frameX30 (outPtr scalarPtr : BitVec 64)
    (bs : List (BitVec 8)) :
    (edwardsMulBaseClampedSpec outPtr scalarPtr bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
