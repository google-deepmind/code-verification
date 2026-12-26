/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0

/-!
# NEON NTT Base-Case Multiplication, Quarter Trees, & Rank-3 Dot-Product Bridges (`FromSeedMulBase`)

Pure vector-level and separation-logic quarter-tree combinators for Track C (`tHat = A ◦ sHat + eHat`,
`+0x65d0 .. +0x6a6c`) of `generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase

open Arm64 (leBytes16 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs Reaches Entails
  ptsTo ptsTo_append regsOwn sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom roDataAtomLoaded_zetaTree)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  SubLink reaches_enter_named_subAtom reaches_exit_named_subAtom
  poly32Bytes poly32Bytes_congr poly32Bytes_zero bytesToPoly16_poly32Bytes
  array_ext_getD getD_ofFn_256
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  polyVec128_polyAdd16 polyAdd16_comm polyAdd16_zero_right
  simdMontMulPre_eq simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom simdRev64_4s simdUzp1_4s simdIns16
  lane32_simdRev64_4s lane32_simdUzp1_4s lane16_simdIns16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyAdd vecDotNtt zetasTimesMontgomeryR
  sqdmulh16 neonMontgomeryReduce16 neonMontgomeryMul16 neonPolyNttMul16
  neonBarrettReduce16 bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 pack8x16 pack16x8 dup8x16 ext_lane16
  PolyVec128 vec128ToPoly16 lane16_pack8x16 lane16_dup8x16 lane16_polyVec128
  polyVec128_vec128ToPoly16 vec128ToPoly16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
  simdExt16b simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s
  simdSmull4s simdSmlal4s lane16_simdTrn1_8h lane16_simdTrn2_8h
  lane16_simdAdd8h lane32_simdSmull4s lane32_simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR zetasTimesMontgomeryR_getD
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  extract16_lane32_lo extract16_lane32_hi lane16_of_lane32
  lane16_simdTrn1_4s lane16_simdTrn2_4s simdMontMul8h lane16_simdMontMul8h
  neonBarrettReducePoly16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  lane16_simdBarrett8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents polyAdd16 polyAdd16_spec
  polyToStandardDomain_spec neonVecDotNtt3_spec
)

/-! ## 1. Commutativity & AdvSIMD 2-Vector `ntt_multiply` Body (`nttMulNeonPairWithZ`) -/

@[simp] theorem neonPolyNttMul16_size (lhs rhs : Poly16) :
    (neonPolyNttMul16 lhs rhs).size = 256 := by simp [neonPolyNttMul16]

theorem neonPolyNttMul16_comm (lhs rhs : Poly16) :
    neonPolyNttMul16 lhs rhs = neonPolyNttMul16 rhs lhs :=
  Ntt1024Dot0.neonPolyNttMul16_comm lhs rhs

/-- Exact AdvSIMD 2-vector `ntt_multiply` body produced by `ntt768_chunk_steps` at `+0x6744..+0x6838`. -/
@[expose] def nttMulNeonPairWithZ (zLo zHi vA0 vA1 vB0 vB1 : BitVec 128) :
    BitVec 128 × BitVec 128 :=
  let aOdd := simdTrn2_8h vA0 vA1
  let bOdd := simdTrn2_8h vB0 vB1
  let aEven := simdTrn1_8h vA0 vA1
  let bEven := simdTrn1_8h vB0 vB1
  let tOdd := simdSub8h (simdSshr8h (simdSqdmulh8h bOdd aOdd) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bOdd aOdd) (dup8x16 0xf301#16))
      (dup8x16 0x0d01#16)) 1)
  let c1Lo := simdSmlal4s false (simdSmull4s false aEven bOdd) aOdd bEven
  let c1Hi := simdSmlal4s true (simdSmull4s true aEven bOdd) aOdd bEven
  let tOddHi := simdExt16b tOdd tOdd 8
  let c0Lo := simdSmlal4s false (simdSmull4s false tOdd zLo) aEven bEven
  let c0Hi := simdSmlal4s true (simdSmull4s false tOddHi zHi) aEven bEven
  let c1Low16 := simdTrn1_8h c1Lo c1Hi
  let c1High16 := simdTrn2_8h c1Lo c1Hi
  let c0Low16 := simdTrn1_8h c0Lo c0Hi
  let c0High16 := simdTrn2_8h c0Lo c0Hi
  let r1 := simdSub8h c1High16
    (simdSshr8h (simdSqdmulh8h (simdMul8h c1Low16 (dup8x16 0xf301#16)) (dup8x16 0x0d01#16)) 1)
  let r0 := simdSub8h c0High16
    (simdSshr8h (simdSqdmulh8h (simdMul8h c0Low16 (dup8x16 0xf301#16)) (dup8x16 0x0d01#16)) 1)
  let u0 := simdTrn1_8h r0 r1
  let u1 := simdTrn2_8h r0 r1
  let s0 := simdTrn1_4s u0 u1
  let s1 := simdTrn2_4s u0 u1
  (simdUzp1_4s s0 (simdRev64_4s s0), simdUzp1_4s s1 (simdRev64_4s s1))

@[expose] def nttMulZLo (c : Nat) : BitVec 128 :=
  let z0 := zetaTableAt (64 + 4 * c)
  let z2 := zetaTableAt (64 + 4 * c + 2)
  simdIns16 (simdIns16 (simdIns16 ((z0.zeroExtend 32).zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2)

@[expose] def nttMulZHi (c : Nat) : BitVec 128 :=
  let z1 := zetaTableAt (64 + 4 * c + 1)
  let z3 := zetaTableAt (64 + 4 * c + 3)
  simdIns16 (simdIns16 (simdIns16 ((z1.zeroExtend 32).zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)

theorem nttMulNeonPair_eq {c : Nat} (hc : c < 16) {zLo zHi : BitVec 128}
    (hzLo : zLo = nttMulZLo c) (hzHi : zHi = nttMulZHi c)
    (lhs rhs : Poly16) :
    nttMulNeonPairWithZ zLo zHi
      (PolyVec128 lhs ⟨2 * c, by omega⟩) (PolyVec128 lhs ⟨2 * c + 1, by omega⟩)
      (PolyVec128 rhs ⟨2 * c, by omega⟩) (PolyVec128 rhs ⟨2 * c + 1, by omega⟩) =
    (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c + 1, by omega⟩) :=
  Ntt1024Dot0.nttMulNeonPair_eq hc hzLo hzHi lhs rhs

theorem nttMulNeonPair_swap_eq {c : Nat} (hc : c < 16) {zLo zHi : BitVec 128}
    (hzLo : zLo = nttMulZLo c) (hzHi : zHi = nttMulZHi c)
    (lhs rhs : Poly16) :
    nttMulNeonPairWithZ zLo zHi
      (PolyVec128 rhs ⟨2 * c, by omega⟩) (PolyVec128 rhs ⟨2 * c + 1, by omega⟩)
      (PolyVec128 lhs ⟨2 * c, by omega⟩) (PolyVec128 lhs ⟨2 * c + 1, by omega⟩) =
    (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c + 1, by omega⟩) :=
  Ntt1024Dot0.nttMulNeonPair_swap_eq hc hzLo hzHi lhs rhs

@[expose] def nttMulZLoLit (c : Nat) : BitVec 128 :=
  let z0 := montZetaAt (64 + 4 * c); let z2 := montZetaAt (64 + 4 * c + 2)
  simdIns16 (simdIns16 (simdIns16 ((z0.zeroExtend 32).zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2)

@[expose] def nttMulZHiLit (c : Nat) : BitVec 128 :=
  let z1 := montZetaAt (64 + 4 * c + 1); let z3 := montZetaAt (64 + 4 * c + 3)
  simdIns16 (simdIns16 (simdIns16 ((z1.zeroExtend 32).zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)

theorem nttMulZLo_eq_lit {c : Nat} (hc : c < 16) : nttMulZLo c = nttMulZLoLit c := by
  unfold nttMulZLo nttMulZLoLit
  rw [zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c < 128),
      zetasTimesMontgomeryR_getD (by omega : 64 + 4 * c < 128),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 2 < 128),
      zetasTimesMontgomeryR_getD (by omega : 64 + 4 * c + 2 < 128)]

theorem nttMulZHi_eq_lit {c : Nat} (hc : c < 16) : nttMulZHi c = nttMulZHiLit c := by
  unfold nttMulZHi nttMulZHiLit
  rw [zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 1 < 128),
      zetasTimesMontgomeryR_getD (by omega : 64 + 4 * c + 1 < 128),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 3 < 128),
      zetasTimesMontgomeryR_getD (by omega : 64 + 4 * c + 3 < 128)]

theorem nttMulPair_step {c : Nat} (hc : c < 16) {zLo zHi : BitVec 128}
    (hzLo : zLo = nttMulZLoLit c) (hzHi : zHi = nttMulZHiLit c) (a b : Poly16) :
    nttMulNeonPairWithZ zLo zHi
      (PolyVec128 a ⟨2 * c, by omega⟩) (PolyVec128 a ⟨2 * c + 1, by omega⟩)
      (PolyVec128 b ⟨2 * c, by omega⟩) (PolyVec128 b ⟨2 * c + 1, by omega⟩) =
    (PolyVec128 (neonPolyNttMul16 a b) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 a b) ⟨2 * c + 1, by omega⟩) :=
  nttMulNeonPair_eq hc (hzLo.trans (nttMulZLo_eq_lit hc).symm)
    (hzHi.trans (nttMulZHi_eq_lit hc).symm) a b

theorem nttMulPair_swap_step {c : Nat} (hc : c < 16) {zLo zHi : BitVec 128}
    (hzLo : zLo = nttMulZLoLit c) (hzHi : zHi = nttMulZHiLit c) (a b : Poly16) :
    nttMulNeonPairWithZ zLo zHi
      (PolyVec128 b ⟨2 * c, by omega⟩) (PolyVec128 b ⟨2 * c + 1, by omega⟩)
      (PolyVec128 a ⟨2 * c, by omega⟩) (PolyVec128 a ⟨2 * c + 1, by omega⟩) =
    (PolyVec128 (neonPolyNttMul16 a b) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 a b) ⟨2 * c + 1, by omega⟩) :=
  nttMulNeonPair_swap_eq hc (hzLo.trans (nttMulZLo_eq_lit hc).symm)
    (hzHi.trans (nttMulZHi_eq_lit hc).symm) a b

/-! ## 2. Quarter Polynomial & Zeta Trees (`polyQ*Bytes`, `zetaQuartersSep`) -/

@[expose] def polyQ0Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (((leBytes128 (f 0) ++ leBytes128 (f 1)) ++ (leBytes128 (f 2) ++ leBytes128 (f 3))) ++
   ((leBytes128 (f 4) ++ leBytes128 (f 5)) ++ (leBytes128 (f 6) ++ leBytes128 (f 7))))
@[expose] def polyQ1Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (((leBytes128 (f 8) ++ leBytes128 (f 9)) ++ (leBytes128 (f 10) ++ leBytes128 (f 11))) ++
   ((leBytes128 (f 12) ++ leBytes128 (f 13)) ++ (leBytes128 (f 14) ++ leBytes128 (f 15))))
@[expose] def polyQ2Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (((leBytes128 (f 16) ++ leBytes128 (f 17)) ++ (leBytes128 (f 18) ++ leBytes128 (f 19))) ++
   ((leBytes128 (f 20) ++ leBytes128 (f 21)) ++ (leBytes128 (f 22) ++ leBytes128 (f 23))))
@[expose] def polyQ3Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (((leBytes128 (f 24) ++ leBytes128 (f 25)) ++ (leBytes128 (f 26) ++ leBytes128 (f 27))) ++
   ((leBytes128 (f 28) ++ leBytes128 (f 29)) ++ (leBytes128 (f 30) ++ leBytes128 (f 31))))

theorem ptsTo_poly32Bytes_quarters (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (poly32Bytes f) =
      (ptsTo addr dq (polyQ0Bytes f) ∗
       ptsTo (addr + 0x80#64) dq (polyQ1Bytes f) ∗
       ptsTo (addr + 0x100#64) dq (polyQ2Bytes f) ∗
       ptsTo (addr + 0x180#64) dq (polyQ3Bytes f)) := by
  have h0 : (polyQ0Bytes f).length = 0x80 := by simp [polyQ0Bytes]
  have h1 : (polyQ1Bytes f).length = 0x80 := by simp [polyQ1Bytes]
  have h2 : (polyQ2Bytes f).length = 0x80 := by simp [polyQ2Bytes]
  have h3 : (polyQ3Bytes f).length = 0x80 := by simp [polyQ3Bytes]
  have h01 : (polyQ0Bytes f ++ polyQ1Bytes f).length = 0x100 := by simp [h0, h1]
  have h23 : (polyQ2Bytes f ++ polyQ3Bytes f).length = 0x100 := by simp [h2, h3]
  change ptsTo addr dq ((polyQ0Bytes f ++ polyQ1Bytes f) ++ (polyQ2Bytes f ++ polyQ3Bytes f)) = _
  rw [ptsTo_append (by rw [h01, h23]; decide), h01,
      ptsTo_append (by rw [h0, h1]; decide), h0,
      ptsTo_append (by rw [h2, h3]; decide), h2]
  have ha23 : (addr + 0x100#64) + 0x80#64 = addr + 0x180#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha23]; sep_perm

theorem polyQ0Bytes_eq {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128} (g : Fin 32 → BitVec 128)
    (h0 : (v0, v1) = (g 0, g 1)) (h1 : (v2, v3) = (g 2, g 3))
    (h2 : (v4, v5) = (g 4, g 5)) (h3 : (v6, v7) = (g 6, g 7)) :
    (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
     ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) = polyQ0Bytes g := by
  cases h0; cases h1; cases h2; cases h3; rfl

theorem polyQ1Bytes_eq {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128} (g : Fin 32 → BitVec 128)
    (h0 : (v0, v1) = (g 8, g 9)) (h1 : (v2, v3) = (g 10, g 11))
    (h2 : (v4, v5) = (g 12, g 13)) (h3 : (v6, v7) = (g 14, g 15)) :
    (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
     ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) = polyQ1Bytes g := by
  cases h0; cases h1; cases h2; cases h3; rfl

theorem polyQ2Bytes_eq {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128} (g : Fin 32 → BitVec 128)
    (h0 : (v0, v1) = (g 16, g 17)) (h1 : (v2, v3) = (g 18, g 19))
    (h2 : (v4, v5) = (g 20, g 21)) (h3 : (v6, v7) = (g 22, g 23)) :
    (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
     ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) = polyQ2Bytes g := by
  cases h0; cases h1; cases h2; cases h3; rfl

theorem polyQ3Bytes_eq {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128} (g : Fin 32 → BitVec 128)
    (h0 : (v0, v1) = (g 24, g 25)) (h1 : (v2, v3) = (g 26, g 27))
    (h2 : (v4, v5) = (g 28, g 29)) (h3 : (v6, v7) = (g 30, g 31)) :
    (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
     ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) = polyQ3Bytes g := by
  cases h0; cases h1; cases h2; cases h3; rfl

@[expose] def zetaQ0Bytes : List (BitVec 8) :=
  ((((leBytes16 0xfbb1#16 ++ leBytes16 0x01ae#16) ++ (leBytes16 0x022b#16 ++ leBytes16 0x034b#16)) ++
    ((leBytes16 0xfb1d#16 ++ leBytes16 0x0367#16) ++ (leBytes16 0x060e#16 ++ leBytes16 0x0069#16))) ++
   (((leBytes16 0x01a6#16 ++ leBytes16 0x024b#16) ++ (leBytes16 0x00b1#16 ++ leBytes16 0xff15#16)) ++
    ((leBytes16 0xfedd#16 ++ leBytes16 0xfe34#16) ++ (leBytes16 0x0626#16 ++ leBytes16 0x0675#16))))
@[expose] def zetaQ1Bytes : List (BitVec 8) :=
  ((((leBytes16 0xff0a#16 ++ leBytes16 0x030a#16) ++ (leBytes16 0x0487#16 ++ leBytes16 0xff6d#16)) ++
    ((leBytes16 0xfcf7#16 ++ leBytes16 0x05cb#16) ++ (leBytes16 0xfda6#16 ++ leBytes16 0x045f#16))) ++
   (((leBytes16 0xf9ca#16 ++ leBytes16 0x0284#16) ++ (leBytes16 0xfc98#16 ++ leBytes16 0x015d#16)) ++
    ((leBytes16 0x01a2#16 ++ leBytes16 0x0149#16) ++ (leBytes16 0xff64#16 ++ leBytes16 0xffb5#16))))
@[expose] def zetaQ2Bytes : List (BitVec 8) :=
  ((((leBytes16 0x0331#16 ++ leBytes16 0x0449#16) ++ (leBytes16 0x025b#16 ++ leBytes16 0x0262#16)) ++
    ((leBytes16 0x052a#16 ++ leBytes16 0xfafb#16) ++ (leBytes16 0xfa47#16 ++ leBytes16 0x0180#16))) ++
   (((leBytes16 0xfb41#16 ++ leBytes16 0xff78#16) ++ (leBytes16 0x04c2#16 ++ leBytes16 0xfac9#16)) ++
    ((leBytes16 0xfc96#16 ++ leBytes16 0x00dc#16) ++ (leBytes16 0xfb5d#16 ++ leBytes16 0xf985#16))))
@[expose] def zetaQ3Bytes : List (BitVec 8) :=
  ((((leBytes16 0xfb5f#16 ++ leBytes16 0xfa06#16) ++ (leBytes16 0xfb02#16 ++ leBytes16 0x031a#16)) ++
    ((leBytes16 0xfa1a#16 ++ leBytes16 0xfcaa#16) ++ (leBytes16 0xfc9a#16 ++ leBytes16 0x01de#16))) ++
   (((leBytes16 0xff94#16 ++ leBytes16 0xfecc#16) ++ (leBytes16 0x03e4#16 ++ leBytes16 0x03df#16)) ++
    ((leBytes16 0x03be#16 ++ leBytes16 0xfa4c#16) ++ (leBytes16 0x05f2#16 ++ leBytes16 0x065c#16))))

@[expose] def zetaQuartersSep (zetaBase : BitVec 64) : SepProp :=
  ptsTo (zetaBase + 0x80#64) .discarded zetaQ0Bytes ∗
  ptsTo (zetaBase + 0xa0#64) .discarded zetaQ1Bytes ∗
  ptsTo (zetaBase + 0xc0#64) .discarded zetaQ2Bytes ∗
  ptsTo (zetaBase + 0xe0#64) .discarded zetaQ3Bytes

theorem roDataAtomLoaded_zetaQuarters (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢ zetaQuartersSep (pl.atomAddr zetaAtom.id) := by
  apply Entails.trans (roDataAtomLoaded_zetaTree pl)
  let zLo := (((leBytes128 0x00ca011f058e05d5fa13fe99fd0afbec#128 ++
     leBytes128 0x05bcfa3efb4e03c200b60629026eff55#128) ++
    (leBytes128 0xff7ef9be05b2fcc3017f0108fad3023d#128 ++
     leBytes128 0xf9ddff33019bf9fa026002dc03f9fd57#128)) ++
   ((leBytes128 0xf9f8fee605d3faf303f7fdd8028c04c7#128 ++
     leBytes128 0x05bd007efb76f9aefd66fec0fff80204#128) ++
    (leBytes128 0xfc49ff09fa73006b033efef1ffa6fcab#128 ++
     leBytes128 0xfb0502a5fbd701c0fd2bfa1c03c1fe72#128)))
  have hzLo : zLo.length = 0x80 := by simp [zLo]
  have hq0 : zetaQ0Bytes.length = 0x20 := by decide
  have hq1 : zetaQ1Bytes.length = 0x20 := by decide
  have hq2 : zetaQ2Bytes.length = 0x20 := by decide
  have hq3 : zetaQ3Bytes.length = 0x20 := by decide
  have hq01 : (zetaQ0Bytes ++ zetaQ1Bytes).length = 0x40 := by simp [hq0, hq1]
  have hq23 : (zetaQ2Bytes ++ zetaQ3Bytes).length = 0x40 := by simp [hq2, hq3]
  have hqAll : ((zetaQ0Bytes ++ zetaQ1Bytes) ++ (zetaQ2Bytes ++ zetaQ3Bytes)).length = 0x80 := by
    rw [List.length_append, hq01, hq23]
  change ptsTo _ .discarded (zLo ++ ((zetaQ0Bytes ++ zetaQ1Bytes) ++ (zetaQ2Bytes ++ zetaQ3Bytes))) ⊢ _
  rw [ptsTo_append (by rw [hzLo, hqAll]; decide), hzLo]
  apply Entails.trans (sepConj_elim_right _ _)
  let zb := pl.atomAddr zetaAtom.id
  rw [ptsTo_append (by rw [hq01, hq23]; decide), hq01,
      ptsTo_append (by rw [hq0, hq1]; decide), hq0,
      ptsTo_append (by rw [hq2, hq3]; decide), hq2]
  have ha1 : (zb + 0x80#64) + 0x20#64 = zb + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (zb + 0x80#64) + 0x40#64 = zb + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : (zb + 0xc0#64) + 0x20#64 = zb + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3]
  unfold zetaQuartersSep
  rw [show ((ptsTo (zb + 0x80#64) .discarded zetaQ0Bytes ∗
             ptsTo (zb + 0xa0#64) .discarded zetaQ1Bytes) ∗
            (ptsTo (zb + 0xc0#64) .discarded zetaQ2Bytes ∗
             ptsTo (zb + 0xe0#64) .discarded zetaQ3Bytes)) =
      (ptsTo (zb + 0x80#64) .discarded zetaQ0Bytes ∗
       ptsTo (zb + 0xa0#64) .discarded zetaQ1Bytes ∗
       ptsTo (zb + 0xc0#64) .discarded zetaQ2Bytes ∗
       ptsTo (zb + 0xe0#64) .discarded zetaQ3Bytes) by sep_perm]
  exact Entails.refl _

theorem reaches_enter_named_subAtom_zetaQ {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hbody : ∀ pl' : LinkPlacement, SubLink atom pl start pl' →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
         CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) post)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ totalLen := by decide +kernel)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) post := by
  rw [show (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) =
      (RODataAtomLoaded zetaAtom pl ∗ CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) by sep_perm]
  refine Reaches.dupl_pers ?_
  refine Reaches.mono_pre ?_
    (reaches_enter_named_subAtom (rb := rb) sub hsub halen hbs
      (P := zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗ RODataAtomLoaded zetaAtom pl ∗ P)
      (fun pl' hlink => Reaches.mono_pre (by sep_perm) (hbody pl' hlink))
      hlen4 hstart4 halign hbnd hrel)
  rw [show (RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) =
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
      RODataAtomLoaded zetaAtom pl ∗ P) by sep_perm]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (roDataAtomLoaded_zetaQuarters pl)))

theorem reaches_exit_named_subAtom_zetaQ {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink atom pl start pl')
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗ P') post)
    (hperm : Q =
      (zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P') := by sep_perm) :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  refine reaches_exit_named_subAtom sub hsub hlink hend
    (P' := zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗ RODataAtomLoaded zetaAtom pl ∗ P') ?_
    (by rw [hperm]; sep_perm)
  refine Reaches.mono_pre ?_ hcont
  rw [show (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
      RODataAtomLoaded zetaAtom pl ∗ P') =
      (zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
       (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗ P')) by sep_perm]
  exact sepConj_elim_right _ _

/-! ## 3. Rank-3 Dot-Product Accumulation & `to_standard_domain + add + barrett` Bridges -/

theorem poly32Bytes_add_eq (prod acc : Poly16) :
    ((((leBytes128 (simdAdd8h (PolyVec128 prod 0) (PolyVec128 acc 0)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 1) (PolyVec128 acc 1))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 2) (PolyVec128 acc 2)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 3) (PolyVec128 acc 3)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 4) (PolyVec128 acc 4)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 5) (PolyVec128 acc 5))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 6) (PolyVec128 acc 6)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 7) (PolyVec128 acc 7))))) ++
     (((leBytes128 (simdAdd8h (PolyVec128 prod 8) (PolyVec128 acc 8)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 9) (PolyVec128 acc 9))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 10) (PolyVec128 acc 10)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 11) (PolyVec128 acc 11)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 12) (PolyVec128 acc 12)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 13) (PolyVec128 acc 13))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 14) (PolyVec128 acc 14)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 15) (PolyVec128 acc 15)))))) ++
    ((((leBytes128 (simdAdd8h (PolyVec128 prod 16) (PolyVec128 acc 16)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 17) (PolyVec128 acc 17))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 18) (PolyVec128 acc 18)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 19) (PolyVec128 acc 19)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 20) (PolyVec128 acc 20)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 21) (PolyVec128 acc 21))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 22) (PolyVec128 acc 22)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 23) (PolyVec128 acc 23))))) ++
     (((leBytes128 (simdAdd8h (PolyVec128 prod 24) (PolyVec128 acc 24)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 25) (PolyVec128 acc 25))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 26) (PolyVec128 acc 26)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 27) (PolyVec128 acc 27)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 28) (PolyVec128 acc 28)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 29) (PolyVec128 acc 29))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 30) (PolyVec128 acc 30)) ++ leBytes128 (simdAdd8h (PolyVec128 prod 31) (PolyVec128 acc 31)))))) =
    poly32Bytes (PolyVec128 (polyAdd16 prod acc)) := by
  change poly32Bytes (fun k => simdAdd8h (PolyVec128 prod k) (PolyVec128 acc k)) = _
  exact poly32Bytes_congr fun k => (polyVec128_polyAdd16 prod acc k).symm

@[expose] def zeroPoly16 : Poly16 := vec128ToPoly16 (fun _ => 0#128)

theorem replicate512_eq_poly32Bytes_zeroPoly16 :
    List.replicate 512 0#8 = poly32Bytes (PolyVec128 zeroPoly16) := by
  unfold zeroPoly16; rw [polyVec128_vec128ToPoly16]; exact poly32Bytes_zero.symm

@[expose] def neonDot3Poly16 (a0 a1 a2 b0 b1 b2 : Poly16) : Poly16 :=
  polyAdd16
    (polyAdd16 (neonPolyNttMul16 a0 b0) (neonPolyNttMul16 a1 b1))
    (neonPolyNttMul16 a2 b2)

theorem dot3_accum_from_zero (a0 a1 a2 b0 b1 b2 : Poly16) :
    polyAdd16 (neonPolyNttMul16 a2 b2)
      (polyAdd16 (neonPolyNttMul16 a1 b1)
        (polyAdd16 (neonPolyNttMul16 a0 b0) zeroPoly16)) =
      neonDot3Poly16 a0 a1 a2 b0 b1 b2 := by
  unfold neonDot3Poly16 zeroPoly16
  rw [polyAdd16_zero_right (neonPolyNttMul16_size a0 b0),
      polyAdd16_comm (neonPolyNttMul16 a1 b1),
      polyAdd16_comm (neonPolyNttMul16 a2 b2)]

theorem bytesToPoly16_poly32Bytes_dot3 (a0 a1 a2 b0 b1 b2 : Poly16) :
    bytesToPoly16 (poly32Bytes (PolyVec128 (neonDot3Poly16 a0 a1 a2 b0 b1 b2))) =
      neonDot3Poly16 a0 a1 a2 b0 b1 b2 := by
  rw [bytesToPoly16_poly32Bytes, vec128ToPoly16_polyVec128 (by simp [neonDot3Poly16, polyAdd16])]

/-- Post-dot `to_standard_domain (1353#16) + polyAdd16 e + map neonBarrettReduce16`. -/
@[expose] def neonToStdAddBarrett16 (dot e : Poly16) : Poly16 :=
  (polyAdd16 e (dot.map fun v => neonMontgomeryMul16 v 1353#16)).map neonBarrettReduce16

/-- Exact AdvSIMD 1-vector pipeline at `+0x69f0..+0x6a50` (`mul/sqdmulh/sshr/sub + add + barrett`). -/
@[expose] def vecToStdAddBarrett (vDot vE : BitVec 128) : BitVec 128 :=
  let vStd := simdSub8h
    (simdSshr8h (simdSqdmulh8h vDot (dup8x16 0x0549#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h vDot (dup8x16 0x5049#16)) (dup8x16 0x0d01#16)) 1)
  let s := simdAdd8h vE vStd
  simdMla8h s
    (simdSshr8h (simdAdd8h (simdSqdmulh8h s (dup8x16 0x4ebf#16)) (dup8x16 0x0400#16)) 11)
    (dup8x16 0xf2ff#16)

theorem vecToStdAddBarrett_eq (dot e : Poly16) (hd : dot.size = 256) (k : Fin 32) :
    vecToStdAddBarrett (PolyVec128 dot k) (PolyVec128 e k) =
      PolyVec128 (neonToStdAddBarrett16 dot e) k := by
  unfold vecToStdAddBarrett neonToStdAddBarrett16
  dsimp only
  rw [simdMontMulPre_eq (z := 0x0549#16) (cPre := 0x5049#16) rfl (PolyVec128 dot k),
      simdBarrett_mla_eq]
  apply ext_lane16; intro j
  rw [lane16_simdBarrett8h, lane16_simdAdd8h, lane16_simdMontMul8h,
      lane16_polyVec128, lane16_polyVec128, lane16_polyVec128]
  have hidx : 8 * k.val + j.val < 256 := by omega
  have hadd_sz : (polyAdd16 e (dot.map fun v => neonMontgomeryMul16 v 1353#16)).size = 256 := by
    simp [polyAdd16]
  have hbar_get :
      ((polyAdd16 e (dot.map fun v => neonMontgomeryMul16 v 1353#16)).map neonBarrettReduce16).getD
        (8 * k.val + j.val) 0#16 =
      neonBarrettReduce16
        ((polyAdd16 e (dot.map fun v => neonMontgomeryMul16 v 1353#16)).getD
          (8 * k.val + j.val) 0#16) := by
    simp [Array.getD, hadd_sz, hidx]
  have hadd_get :
      (polyAdd16 e (dot.map fun v => neonMontgomeryMul16 v 1353#16)).getD
        (8 * k.val + j.val) 0#16 =
      e.getD (8 * k.val + j.val) 0#16 +
        neonMontgomeryMul16 (dot.getD (8 * k.val + j.val) 0#16) 0x0549#16 := by
    rw [polyAdd16, getD_ofFn_256 _ _ _ hidx]
    dsimp only
    have hm : (dot.map fun v => neonMontgomeryMul16 v 1353#16).getD (8 * k.val + j.val) 0#16 =
        neonMontgomeryMul16 (dot.getD (8 * k.val + j.val) 0#16) 1353#16 := by
      simp [Array.getD, hd, hidx]
    rw [hm]
  rw [hbar_get, hadd_get, lane16_dup8x16]

theorem polyAdd_comm_poly (fa fb : Poly) : polyAdd fa fb = polyAdd fb fa := by
  apply array_ext_getD 0 (by simp [polyAdd]) (by simp [polyAdd])
  intro idx hidx
  rw [polyAdd, getD_ofFn_256 _ _ _ hidx, polyAdd, getD_ofFn_256 _ _ _ hidx]
  dsimp only
  rw [Nat.add_comm]

/-- Soundness of one row `tHat[i] = barrett(eHat[i] + to_standard_domain(A[i] ◦ sHat))`:
    produces `PolyBounded16 1664` and `PolyRepresents _ (polyAdd (vecDotNtt 3 fa fs) fe)`. -/
theorem neonThatRow_spec {a0 a1 a2 s0 s1 s2 e : Poly16} {fa fs : Array Poly} {fe : Poly}
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1) (ha2_b : PolyBounded16 4095 a2)
    (hs0_b : PolyBounded16 4095 s0) (hs1_b : PolyBounded16 4095 s1) (hs2_b : PolyBounded16 4095 s2)
    (he_b : PolyBounded16 1664 e)
    (ha0_r : PolyRepresents a0 (fa.getD 0 zeroPoly))
    (ha1_r : PolyRepresents a1 (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents a2 (fa.getD 2 zeroPoly))
    (hs0_r : PolyRepresents s0 (fs.getD 0 zeroPoly))
    (hs1_r : PolyRepresents s1 (fs.getD 1 zeroPoly))
    (hs2_r : PolyRepresents s2 (fs.getD 2 zeroPoly))
    (he_r : PolyRepresents e fe) :
    let out := neonToStdAddBarrett16 (neonDot3Poly16 a0 a1 a2 s0 s1 s2) e
    PolyBounded16 1664 out ∧ PolyRepresents out (polyAdd (vecDotNtt 3 fa fs) fe) := by
  dsimp only [neonToStdAddBarrett16, neonDot3Poly16]
  obtain ⟨_, hdot_r⟩ := neonVecDotNtt3_spec ha0_b ha1_b ha2_b hs0_b hs1_b hs2_b
    ha0_r ha1_r ha2_r hs0_r hs1_r hs2_r
  obtain ⟨hstd_b, hstd_r⟩ := polyToStandardDomain_spec hdot_r
  obtain ⟨_, hsum_r⟩ := polyAdd16_spec he_b hstd_b (by omega) he_r hstd_r
  rw [polyAdd_comm_poly fe (vecDotNtt 3 fa fs)] at hsum_r
  exact neonBarrettReducePoly16_spec hsum_r

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase
