/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.Curve25519

/-!
# Pure Curve25519 / Montgomery Lift Definitions (`CurveSpecs`)

Pure mathematical definitions (`a24`, `decodeU255`, `montToEdwards`, `isCanonicalX25519`,
`lowOrderUs`, `fpPow_two_eq_fpSq`) shared across `EdwardsPoint/Math/` and `Phase4RefBridge`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs

open VerifiedLibraries.Common (
  p25519 edOrderL fpAdd fpSub fpMul fpNeg fpSq fpInv fpPow modPow modPowLoop
  leBytesToNat EdPoint edZero edSmul recoverXEven)

/-- Montgomery curve constant $a_{24} = (486662 - 2) / 4 = 121665$ (RFC 7748 §5). -/
abbrev a24 : Nat := 121665

/-- Decode a 32-byte little-endian Montgomery $u$-coordinate by masking bit 255
    (RFC 7748 §5 `decodeUCoordinate(u, 255)`). -/
@[expose] def decodeU255 (bs : List (BitVec 8)) : Nat :=
  leBytesToNat (bs.take 32) % (2 ^ 255)

/-- Lift a 32-byte Montgomery $u$-coordinate and sign bit `sign ∈ {0, 1}` to an affine twisted
    Edwards point (`MontgomeryPoint::to_edwards`). -/
@[expose] def montToEdwards (bs : List (BitVec 8)) (sign : Nat) : Option EdPoint :=
  let u := decodeU255 bs % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    match recoverXEven y with
    | none => none
    | some xEven =>
      let x := if sign % 2 == 1 then fpNeg xEven else xEven
      some ⟨x, y⟩

/-- Exact `libsignal-core` `PublicKey::is_canonical` predicate (`curve.rs:165-190`). -/
@[expose] def isCanonicalX25519 (bs : List (BitVec 8)) : Bool :=
  bs.length == 32 &&
  leBytesToNat bs < p25519 &&
  match montToEdwards bs 0 with
  | none => false
  | some P => edSmul edOrderL P == edZero

/-- The 5 canonical low-order Montgomery $u$-coordinates in $\mathbb{F}_p$ (RFC 7748 §6.1). -/
@[expose] def lowOrderUs : List Nat :=
  [ 0,
    1,
    325606250916557431795983626356110631294008115727848805560023387167927233504,
    39382357235489614581723060781553021112529911719440698176882885853963445705823,
    p25519 - 1 ]

theorem fpPow_two_eq_fpSq (x : Nat) : fpPow x 2 = fpSq x := by
  unfold fpPow modPow fpSq fpMul
  rw [modPowLoop, modPowLoop, modPowLoop]
  change (1 * (x % p25519 * (x % p25519) % p25519) % p25519) % p25519 =
    x % p25519 * (x % p25519) % p25519
  simp only [Nat.mod_mod, Nat.one_mul]

end LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs
