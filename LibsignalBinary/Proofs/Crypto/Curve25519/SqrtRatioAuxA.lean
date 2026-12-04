/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice

/-!
# Stage 5 (`+0x960 .. +0xa48`) & Shared Helpers for `FieldElement51::sqrt_ratio_i` (`SqrtRatioAuxA`)

Proves the constant-time parity negation and `SqrtRatioIPost` epilogue stage (`+0x960 .. +0xa48`)
of `FieldElement51::sqrt_ratio_i` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAuxA

open Arm64 (mapSimdLanes)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  Entails regsOwn StackBelow ptsTo ptsToUninit ptsToU8 ptsToU32 ptsToU64 ptsToU128
  sepExists sepConj_mono sepConj_mono_right pers_dup
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul fpSq fpNeg fpPow sqrtM1 natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes
  fe51ToFp Fe51Tight fe51ToFp_lt fe51WeakReduce
  fe51Neg fe51Neg_props
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  umaddl_ushr51_19 zext64_trunc32_19
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  roData_cst16_off140
  extractLsb_lo64 extractLsb_hi64
  fe51Bytes_ptsToU128_lo fe51Bytes_ptsToU128_hi
  sub_bias1_0_and_mask51 sub_bias1_k_and_mask51
  sqrt_ratio_i_pure_spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_neg_lit bv64_add_lit
  truncate64_append getSimdLane_64_0_append getSimdLane_64_1_append dup2d_eq_append
  zipSimdLanes_add_2d_append zipSimdLanes_sub_2d_append and128_append ext128_8_append
  bsl128_zero bsl128_allOnes bif128_zero bif128_allOnes
  step_usra_2d_51 step_bif_16b
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice (
  reaches_with_subslice shiftPl_pc_end
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (SqrtRatioIPost)

attribute [local simp]
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

/-! ## 1. Atom Slice Constants & Arithmetic Helpers -/

abbrev sqrtAtom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom

theorem sqrtAtom_len : sqrtAtom.bytes.length = 2636 := by decide

private def sqrtBs97c : List (BitVec 8) := slice_atom_bytes% sqrtAtom 2428 144
private theorem sqrtBs97c_eq : sqrtBs97c = (sqrtAtom.bytes.drop 2428).take 144 := by decide

private def sqrtBsa10 : List (BitVec 8) := slice_atom_bytes% sqrtAtom 2576 56
private theorem sqrtBsa10_eq : sqrtBsa10 = (sqrtAtom.bytes.drop 2576).take 56 := by decide

theorem sqrt_fp_sub96 (sp' : BitVec 64) : (sp' + 624#64) - 96#64 = sp' + 528#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

theorem sqrt_fp_sub144 (sp' : BitVec 64) : (sp' + 624#64) - 144#64 = sp' + 480#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

theorem sqrt_fp_sub184 (sp' : BitVec 64) : (sp' + 624#64) - 184#64 = sp' + 440#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

theorem sqrt_fp_sub224 (sp' : BitVec 64) : (sp' + 624#64) - 224#64 = sp' + 400#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

theorem add624_add96_cancel (sp : BitVec 64) : ((sp - 720#64) + 624#64) + 96#64 = sp := by
  rw [BitVec.add_assoc, show (624#64 : BitVec 64) + 96#64 = 720#64 from rfl, BitVec.sub_add_cancel]

theorem ct_mov32_zero_or (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| x = x :=
  BitVec.zero_or

theorem ct_zext32_ite (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64)) =
      if c then 1#64 else 0#64 := by
  cases c <;> rfl

theorem ct_mov32_ite (c : Bool) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64)))) =
      if c then 1#64 else 0#64 := by
  cases c <;> rfl

theorem ct_or64_ite (cA cB : Bool) :
    ((if cA then (1#64 : BitVec 64) else 0#64) ||| (if cB then 1#64 else 0#64)) =
      if (cA || cB) then 1#64 else 0#64 := by
  cases cA <;> cases cB <;> rfl

private theorem trunc8_ite01_64 (c : Bool) :
    BitVec.truncate 8 (if c then 1#64 else 0#64) = if c then 1#8 else 0#8 := by
  cases c <;> rfl

theorem trunc8_and1_w32 (u0 : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 u0 &&& 1#32)) =
      (u0 &&& 1#64).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem zext64_trunc8_ite01 (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (if c then 1#64 else 0#64)) =
      if c then 1#64 else 0#64 := by
  cases c <;> rfl

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 a ++ Arm64.leBytes128 b) =
      (ptsToU128 ptr dq a ∗ ptsToU128 (ptr + 16#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64])]
  rfl

private theorem fe51Bytes_pair128_u64 (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsTo ptr dq (Arm64.leBytes128 (fe.l1 ++ fe.l0) ++ Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [fe51Bytes_ptsToU128_lo, ← Carbon.sepConj_assoc, ← ptsTo_pair128_eq]

theorem dup2d_lit (x : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& 0xffffffffffffffff#128) = (x ++ x) :=
  dup2d_eq_append x
theorem dup2d_any (v : BitVec 128) :
    mapSimdLanes true 64 0#128 (fun _ => v) = (v.truncate 64 ++ v.truncate 64) := by
  have hv : v &&& ((1#128 <<< 64) - 1#128) =
      ((v.truncate 64).zeroExtend 128 &&& ((1#128 <<< 64) - 1#128)) &&& ((1#128 <<< 64) - 1#128) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.and_assoc, BitVec.and_self, BitVec.toNat_and]
    change v.toNat &&& (2 ^ 64 - 1) = ((v.truncate 64).zeroExtend 128).toNat &&& (2 ^ 64 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  simpa only [mapSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', hv] using
    dup2d_eq_append (v.truncate 64)
theorem trunc64_ofNat128 (n : Nat) :
    (BitVec.ofNat 128 n).truncate 64 = BitVec.ofNat 64 (n % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
private theorem zip2d_add (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a + b) = ((a1 + b1) ++ (a0 + b0)) :=
  zipSimdLanes_add_2d_append a1 a0 b1 b0
private theorem zip2d_sub (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) = ((a1 - b1) ++ (a0 - b0)) :=
  zipSimdLanes_sub_2d_append a1 a0 b1 b0
theorem uxtb_zero64 : (BitVec.truncate 8 0#64).zeroExtend 64 = 0#64 := rfl
theorem uxtb_one64 : (BitVec.truncate 8 1#64).zeroExtend 64 = 1#64 := rfl
private theorem lit128_bk_bk : (0x007ffffffffffff0007ffffffffffff0#128 : BitVec 128) = (bias16_k ++ bias16_k) := rfl
private theorem lit128_b1k_b1k : (0x0007fffffffffff00007fffffffffff0#128 : BitVec 128) = (0x0007fffffffffff0#64 ++ 0x0007fffffffffff0#64) := rfl
private theorem lit128_m51_m51 : (0x0007ffffffffffff0007ffffffffffff#128 : BitVec 128) = (mask51 ++ mask51) := rfl
theorem lit128_ones : (0xffffffffffffffffffffffffffffffff#128 : BitVec 128) = (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64) := rfl
private theorem lit128_bk_b0 : (0x007ffffffffffff0007ffffffffffed0#128 : BitVec 128) = (bias16_k ++ bias16_0) := rfl
theorem zero64_pair : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
private theorem neg_zero64 : -(0#64 : BitVec 64) = 0#64 := rfl
private theorem neg_one64 : -(1#64 : BitVec 64) = 0xffffffffffffffff#64 := rfl
theorem sub_zero64 : (0#64 - 0#64 : BitVec 64) = 0#64 := rfl
theorem sub_one64 : (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 := rfl
private theorem one_sub_one64 : (1#64 - 1#64 : BitVec 64) = 0#64 := rfl
theorem rv0 (rb : MachineRegs) : rb.readVReg128 0#5 = rb.simd.v0 := rfl
theorem rv1 (rb : MachineRegs) : rb.readVReg128 1#5 = rb.simd.v1 := rfl
theorem rv2 (rb : MachineRegs) : rb.readVReg128 2#5 = rb.simd.v2 := rfl
theorem wv2 (rb : MachineRegs) (v : BitVec 128) : rb.writeVReg128 2#5 v = { rb with simd := { rb.simd with v2 := v } } := rfl

theorem mk_x0 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {simd : Carbon.SimdRegs} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd).x0 = x0 := rfl

theorem mk_x29 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {simd : Carbon.SimdRegs} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd).x29 = x29 := rfl

theorem mk_sp {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {simd : Carbon.SimdRegs} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd).sp = sp := rfl

theorem mk_rv0 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 0#5 = v0 := rfl

theorem mk_rv1 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 1#5 = v1 := rfl

theorem mk_rv2 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 2#5 = v2 := rfl

private theorem mk_rv3 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 3#5 = v3 := rfl

private theorem mk_rv4 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 4#5 = v4 := rfl

private theorem mk_rv5 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 5#5 = v5 := rfl

private theorem mk_wv0 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} (v : BitVec 128) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).writeVReg128 0#5 v =
    MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31) := rfl

theorem mk_wv2 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} (v : BitVec 128) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).writeVReg128 2#5 v =
    MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31) := rfl

private theorem mk_wv3 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} (v : BitVec 128) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).writeVReg128 3#5 v =
    MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31) := rfl

private theorem extractLsb_zero_hi64 : (0#128 : BitVec 128).extractLsb' 64 64 = 0#64 := rfl
private theorem extractLsb_zero_lo64 : (0#128 : BitVec 128).extractLsb' 0 64 = 0#64 := rfl

private theorem step_usra_2d_51_mk {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement} {off : Nat} {rn rd : Arm64.VReg}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    {vn vd : BitVec 128}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrn : rb.readVReg128 rn = vn)
    (hrd : rb.readVReg128 rd = vd)
    (hw : rb.writeVReg128 rd
      ((vd.extractLsb' 64 64 + (vn.extractLsb' 64 64 >>> 51)) ++
       (vd.extractLsb' 0 64 + (vn.extractLsb' 0 64 >>> 51))) = rb')
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : Carbon.ObjLink.relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.simdImmShift true true 9#4 5#3 2#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  apply step_usra_2d_51 (off := off) (rn := rn) (rd := rd) hctx hoff_align hoff_bound hnone halign_atom hdec
  rw [hrn, hrd, hw]
  exact hcont

theorem step_bif_16b_mk {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement} {off : Nat} {rm rn rd : Arm64.VReg}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    {vm vn vd : BitVec 128}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrm : rb.readVReg128 rm = vm)
    (hrn : rb.readVReg128 rn = vn)
    (hrd : rb.readVReg128 rd = vd)
    (hw : rb.writeVReg128 rd (vd ^^^ ((vd ^^^ vn) &&& ~~~vm)) = rb')
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : Carbon.ObjLink.relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.simdThreeSame true true 3#2 rm 3#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  apply step_bif_16b (off := off) (rm := rm) (rn := rn) (rd := rd) hctx hoff_align hoff_bound hnone halign_atom hdec
  rw [hrm, hrn, hrd, hw]
  exact hcont

theorem regsOwn_post_call_eq {rbMid rbRet : MachineRegs}
    (hcs : CalleeSavedPreserved rbMid rbRet) :
    regsOwn
      { x0 := rbRet.x0, x1 := rbRet.x1, x2 := rbRet.x2, x3 := rbRet.x3,
        x4 := rbRet.x4, x5 := rbRet.x5, x6 := rbRet.x6, x7 := rbRet.x7,
        x8 := rbRet.x8, x9 := rbRet.x9, x10 := rbRet.x10, x11 := rbRet.x11,
        x12 := rbRet.x12, x13 := rbRet.x13, x14 := rbRet.x14, x15 := rbRet.x15,
        x16 := rbRet.x16, x17 := rbRet.x17, x18 := rbRet.x18,
        x19 := rbMid.x19, x20 := rbMid.x20, x21 := rbMid.x21, x22 := rbMid.x22,
        x23 := rbMid.x23, x24 := rbMid.x24, x25 := rbMid.x25, x26 := rbMid.x26,
        x27 := rbMid.x27, x28 := rbMid.x28, x29 := rbMid.x29,
        x30 := rbRet.x30, sp := rbMid.sp, pstate := rbRet.pstate, fpsr := rbRet.fpsr,
        simd :=
          { v0 := rbRet.simd.v0, v1 := rbRet.simd.v1, v2 := rbRet.simd.v2, v3 := rbRet.simd.v3,
            v4 := rbRet.simd.v4, v5 := rbRet.simd.v5, v6 := rbRet.simd.v6, v7 := rbRet.simd.v7,
            v8 := rbRet.simd.v8, v9 := rbRet.simd.v9, v10 := rbRet.simd.v10, v11 := rbRet.simd.v11,
            v12 := rbRet.simd.v12, v13 := rbRet.simd.v13, v14 := rbRet.simd.v14, v15 := rbRet.simd.v15,
            v16 := rbRet.simd.v16, v17 := rbRet.simd.v17, v18 := rbRet.simd.v18, v19 := rbRet.simd.v19,
            v20 := rbRet.simd.v20, v21 := rbRet.simd.v21, v22 := rbRet.simd.v22, v23 := rbRet.simd.v23,
            v24 := rbRet.simd.v24, v25 := rbRet.simd.v25, v26 := rbRet.simd.v26, v27 := rbRet.simd.v27,
            v28 := rbRet.simd.v28, v29 := rbRet.simd.v29, v30 := rbRet.simd.v30, v31 := rbRet.simd.v31 } } =
    regsOwn rbRet := by
  congr 1
  cases rbRet with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
  cases simd; cases hcs; dsimp only [] at *
  congr 1 <;> (first | rfl | assumption | (symm; assumption))

private theorem csp_epilogue_mk {rbBase rbMid rbOrig : MachineRegs}
    (hcsp : CalleeSavedPreserved rbBase rbMid)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
     x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    (hsimd : rbBase.simd = rbOrig.simd)
    (hx29 : x29 = rbOrig.sp - 720#64 + 624#64)
    (hsp : sp = rbOrig.sp - 720#64) :
    let rbCur := MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7
        rbMid.simd.v8 rbMid.simd.v9 rbMid.simd.v10 rbMid.simd.v11
        rbMid.simd.v12 rbMid.simd.v13 rbMid.simd.v14 rbMid.simd.v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)
    CalleeSavedPreserved
      { rbOrig with
        x19 := rbCur.x19, x20 := rbCur.x20, x21 := rbCur.x21,
        x22 := rbCur.x22, x23 := rbCur.x23, x24 := rbCur.x24,
        x25 := rbCur.x25, x26 := rbCur.x26, x27 := rbCur.x27, x28 := rbCur.x28,
        x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
      rbCur := by
  dsimp only []
  cases hcsp
  exact
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl
      x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
      x29_eq := hx29, sp_eq := hsp
      d8_eq := ‹rbMid.simd.v8.truncate 64 = rbBase.simd.v8.truncate 64›.trans (by rw [hsimd])
      d9_eq := ‹rbMid.simd.v9.truncate 64 = rbBase.simd.v9.truncate 64›.trans (by rw [hsimd])
      d10_eq := ‹rbMid.simd.v10.truncate 64 = rbBase.simd.v10.truncate 64›.trans (by rw [hsimd])
      d11_eq := ‹rbMid.simd.v11.truncate 64 = rbBase.simd.v11.truncate 64›.trans (by rw [hsimd])
      d12_eq := ‹rbMid.simd.v12.truncate 64 = rbBase.simd.v12.truncate 64›.trans (by rw [hsimd])
      d13_eq := ‹rbMid.simd.v13.truncate 64 = rbBase.simd.v13.truncate 64›.trans (by rw [hsimd])
      d14_eq := ‹rbMid.simd.v14.truncate 64 = rbBase.simd.v14.truncate 64›.trans (by rw [hsimd])
      d15_eq := ‹rbMid.simd.v15.truncate 64 = rbBase.simd.v15.truncate 64›.trans (by rw [hsimd]) }

/-- Common postcondition of `FieldElement51::sqrt_ratio_i` after `AbiCallOk.of_exact_stack`. -/
abbrev sqrtRatioPost (rbOrig : MachineRegs) (outPtr uPtr vPtr : BitVec 64)
    (dqU dqV : Dfrac) (u v : Fe51) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rbOrig.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rbOrig.sp 1760 ∗
    ((sepExists fun ok : Bool => sepExists fun r : Fe51 =>
      ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) ok (fe51ToFp r)⌝ ∗
      ptsToU8 outPtr .full (if ok then 1#8 else 0#8) ∗
      ptsToUninit (outPtr + 1#64) 7 ∗
      ptsTo (outPtr + 8#64) .full (fe51Bytes r)) ∗
    ptsTo uPtr dqU (fe51Bytes u) ∗
    ptsTo vPtr dqV (fe51Bytes v))

private abbrev sqrtRatioConcretePost (rbOrig : MachineRegs) (outPtr uPtr vPtr : BitVec 64)
    (dqU dqV : Dfrac) (u v : Fe51) (ok : Bool) (r : Fe51) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rbOrig.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rbOrig.sp 1760 ∗
    ((ptsToU8 outPtr .full (if ok then 1#8 else 0#8) ∗
      ptsToUninit (outPtr + 1#64) 7 ∗
      ptsTo (outPtr + 8#64) .full (fe51Bytes r)) ∗
    ptsTo uPtr dqU (fe51Bytes u) ∗
    ptsTo vPtr dqV (fe51Bytes v))

/-- Saved callee-saved register frame `[sp' + 624 .. sp' + 720)` (96 bytes). -/
abbrev sqrtSavedRegs (sp' : BitVec 64) (rbOrig : MachineRegs) : SepProp :=
  ptsTo (sp' + 624#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
  ptsTo (sp' + 640#64) .full (Arm64.leBytes64 rbOrig.x28 ++ Arm64.leBytes64 rbOrig.x27) ∗
  ptsTo (sp' + 656#64) .full (Arm64.leBytes64 rbOrig.x26 ++ Arm64.leBytes64 rbOrig.x25) ∗
  ptsTo (sp' + 672#64) .full (Arm64.leBytes64 rbOrig.x24 ++ Arm64.leBytes64 rbOrig.x23) ∗
  ptsTo (sp' + 688#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
  ptsTo (sp' + 704#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19)

/-! ## 2. Stage 5 (`+0x960 .. +0xa48`): Conditional Negation & Epilogue -/

set_option allowUnsafeReducibility true
attribute [local irreducible] p25519 fpNeg fpMul fpSq fpPow sqrtM1 natToLeBytes fe51ToFp

set_option maxHeartbeats 400000 in
private theorem sqrt_ratio_epilogue_a0c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r_sel r_out : Fe51)
    (c1 c2 : Bool) (rbOrig rbCur : MachineRegs)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hr_out_t : Fe51Tight r_out)
    (hpost_pure : SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (c2 || c1) (fe51ToFp r_out))
    (hx0_bb_eq : (rbCur.x0.truncate 8).zeroExtend 64 = if (c2 || c1) then 1#64 else 0#64)
    (hsp_cur : rbCur.sp = rbOrig.sp - 720#64)
    (hx29_cur : rbCur.x29 = rbOrig.sp - 720#64 + 624#64)
    (hcsp_cur :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbCur.x19, x20 := rbCur.x20, x21 := rbCur.x21,
          x22 := rbCur.x22, x23 := rbCur.x23, x24 := rbCur.x24,
          x25 := rbCur.x25, x26 := rbCur.x26, x27 := rbCur.x27, x28 := rbCur.x28,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbCur)
    (hbb :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0xa0c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec)
    {P_cur : SepProp}
    (hp : P_cur ⊢
      let sp' := rbOrig.sp - 720#64
      ctx ∗
      ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      regsOwn rbCur ∗
      ptsToUninit sp' 160 ∗
      ptsToU128 (sp' + 160#64) .full (r_sel.l3 ++ r_sel.l2) ∗
      ptsTo (sp' + 176#64) .full
        (Arm64.leBytes128 (r_sel.l4 ++ r_sel.l3) ++ Arm64.leBytes128 (r_sel.l2 ++ r_sel.l1)) ∗
      ptsToU128 (sp' + 208#64) .full (r_sel.l1 ++ r_sel.l0) ∗
      ptsToUninit (sp' + 224#64) 4 ∗
      ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
      ptsToU64 (sp' + 232#64) .full outPtr ∗
      ptsToUninit (sp' + 240#64) 80 ∗
      ptsTo (sp' + 320#64) .full
        (Arm64.leBytes128 (r_out.l1 ++ r_out.l0) ++ Arm64.leBytes128 (r_out.l3 ++ r_out.l2)) ∗
      ptsToU64 (sp' + 352#64) .full r_out.l4 ∗
      ptsToUninit (sp' + 360#64) 264 ∗
      (ptsTo (sp' + 624#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
       ptsTo (sp' + 640#64) .full (Arm64.leBytes64 rbOrig.x28 ++ Arm64.leBytes64 rbOrig.x27) ∗
       ptsTo (sp' + 656#64) .full (Arm64.leBytes64 rbOrig.x26 ++ Arm64.leBytes64 rbOrig.x25) ∗
       ptsTo (sp' + 672#64) .full (Arm64.leBytes64 rbOrig.x24 ++ Arm64.leBytes64 rbOrig.x23) ∗
       ptsTo (sp' + 688#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
       ptsTo (sp' + 704#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19)) ∗
      ptsToUninit outPtr 48 ∗
      ptsTo uPtr dqU (fe51Bytes u) ∗
      ptsTo vPtr dqV (fe51Bytes v) ∗
      StackBelow sp' 1040) :
    Reaches onExit (pl.atomAddr sqrtAtom.id + 0xa0c#64) P_cur
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  refine Reaches.mono_pre hp ?_
  dsimp only []
  have hcode_ro :
      (ctx ∗ ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0)) ⊢
        CodeAtomLoaded sqrtAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hcur :
      rbCur =
        { rbCur with
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbCur; dsimp only [] at hsp_cur hx29_cur; subst hsp_cur hx29_cur; rfl
  rw [hcur]
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 720#64 = sp' := ⟨_, rfl⟩
  have hle_sp : 720#64 ≤ rbOrig.sp := by rw [BitVec.le_def]; change 720 ≤ rbOrig.sp.toNat; omega
  have hsp'_align : sp'.toNat % 16 = 0 := by
    simp only [← hsp', BitVec.toNat_sub_of_le hle_sp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have hsp'_bnd : sp'.toNat + 720 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    simp only [← hsp', BitVec.toNat_sub_of_le hle_sp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [hsp']
  sym_call hbb
  sym_open_inv as ⟨hx0_bb⟩
  rw [hx0_bb_eq] at hx0_bb
  (conv in (regsOwn _) => rw [hx0_bb])
  stack_frame split outPtr [1, 7, 16, 16, 8]
  apply reaches_with_subslice (idx := 26) hcode sqrtAtom_len sqrtBsa10_eq; intro hseg2
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg2
  simp only [trunc8_ite01_64]
  have hout_r := (fe51Bytes_ptsToU128_lo (outPtr + 8#64) .full r_out).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hout_r
  sep_rw [hout_r]
  subst hsp'
  (conv in (regsOwn _) => dsimp only [Nat.reduceAdd]; rw [BitVec.sub_add_cancel])
  stack_frame join (rbOrig.sp - 720#64)
  sym_stack_free
  refine Reaches.mono_post
    (post' := sqrtRatioConcretePost rbOrig outPtr uPtr vPtr dqU dqV u v (c2 || c1) r_out) ?_ ?_
  · intro pc'
    dsimp only [sqrtRatioConcretePost, sqrtRatioPost]
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Carbon.sepConj_mono_left _ ?_
    refine Entails.trans ?_
      (Carbon.sepExists_intro (fun ok => sepExists fun r =>
        ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) ok (fe51ToFp r)⌝ ∗
        ptsToU8 outPtr .full (if ok then 1#8 else 0#8) ∗
        ptsToUninit (outPtr + 1#64) 7 ∗
        ptsTo (outPtr + 8#64) .full (fe51Bytes r)) (c2 || c1))
    refine Entails.trans
      (Carbon.pure_sepConj_intro_left ⟨hr_out_t, hpost_pure⟩ Entails.rfl)
      (Carbon.sepExists_intro (fun r =>
        ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (c2 || c1) (fe51ToFp r)⌝ ∗
        ptsToU8 outPtr .full (if (c2 || c1) then 1#8 else 0#8) ∗
        ptsToUninit (outPtr + 1#64) 7 ∗
        ptsTo (outPtr + 8#64) .full (fe51Bytes r)) r_out)
  · sym_ret

private theorem sqrt_ratio_post_pure_pos {u v r_sel : Fe51} {c1 c2 : Bool} {r0_fp : Nat}
    (hr0_eq :
      r0_fp =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hc1 : c1 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq r0_fp)) == natToLeBytes 32 (fe51ToFp u)))
    (hc2 : c2 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq r0_fp)) == natToLeBytes 32 (fpNeg (fe51ToFp u))))
    (hr_sel_fp :
      let check := fpMul (fe51ToFp v) (fpSq r0_fp)
      let c3 := (natToLeBytes 32 check == natToLeBytes 32 (fpMul (fpNeg (fe51ToFp u)) sqrtM1))
      fe51ToFp r_sel = if (c3 || c2) then fpMul sqrtM1 r0_fp else r0_fp)
    (hneg : (fe51ToFp r_sel % 2 == 1) = false) :
    SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (c2 || c1) (fe51ToFp r_sel) := by
  have hp := sqrt_ratio_i_pure_spec (fe51ToFp_lt u) (fe51ToFp_lt v)
  dsimp only [] at hp hr_sel_fp
  rw [← hr0_eq, ← hc1, ← hc2, ← hr_sel_fp, hneg] at hp
  simpa only [Bool.false_eq_true, ↓reduceIte] using hp

private theorem sqrt_ratio_post_pure_neg {u v r_sel : Fe51} {c1 c2 : Bool} {r0_fp : Nat}
    (hr0_eq :
      r0_fp =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hc1 : c1 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq r0_fp)) == natToLeBytes 32 (fe51ToFp u)))
    (hc2 : c2 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq r0_fp)) == natToLeBytes 32 (fpNeg (fe51ToFp u))))
    (hr_sel_fp :
      let check := fpMul (fe51ToFp v) (fpSq r0_fp)
      let c3 := (natToLeBytes 32 check == natToLeBytes 32 (fpMul (fpNeg (fe51ToFp u)) sqrtM1))
      fe51ToFp r_sel = if (c3 || c2) then fpMul sqrtM1 r0_fp else r0_fp)
    (hneg : (fe51ToFp r_sel % 2 == 1) = true)
    (hr_neg_fp : fe51ToFp (fe51Neg r_sel) = fpNeg (fe51ToFp r_sel)) :
    SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (c2 || c1) (fe51ToFp (fe51Neg r_sel)) := by
  have hp := sqrt_ratio_i_pure_spec (fe51ToFp_lt u) (fe51ToFp_lt v)
  dsimp only [] at hp hr_sel_fp
  rw [← hr0_eq, ← hc1, ← hc2, ← hr_sel_fp, hneg] at hp
  rw [hr_neg_fp]
  simpa only [↓reduceIte] using hp

private theorem bind_regsOwn5 {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P1 P2 P3 P4 R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbCur : MachineRegs, rbCur = rb →
      Reaches onExit pc (P1 ∗ P2 ∗ P3 ∗ P4 ∗ regsOwn rbCur ∗ R) post) :
    Reaches onExit pc (P1 ∗ P2 ∗ P3 ∗ P4 ∗ regsOwn rb ∗ R) post :=
  h rb rfl

set_option maxHeartbeats 400000 in
private theorem sqrt_ratio_from_960_pos
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r_sel : Fe51)
    (c1 c2 : Bool) (rbOrig rbMid : MachineRegs)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hr_sel_t : Fe51Tight r_sel)
    (hpost_pure : SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (c2 || c1) (fe51ToFp r_sel))
    (hx0 : rbMid.x0 = 0#64)
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := r_sel.l0, x21 := if c2 then 1#64 else 0#64,
          x22 := r_sel.l4, x23 := rbMid.x23, x24 := 19#64,
          x25 := rbMid.x25, x26 := rbMid.x26, x27 := rbMid.x27, x28 := rbMid.x28,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (hbb :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0xa0c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x960#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit sp' 160 ∗
        ptsToU128 (sp' + 160#64) .full (r_sel.l3 ++ r_sel.l2) ∗
        ptsTo (sp' + 176#64) .full
          (Arm64.leBytes128 (r_sel.l4 ++ r_sel.l3) ++ Arm64.leBytes128 (r_sel.l2 ++ r_sel.l1)) ∗
        ptsToU128 (sp' + 208#64) .full (r_sel.l1 ++ r_sel.l0) ∗
        ptsToUninit (sp' + 224#64) 4 ∗
        ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
        ptsToU64 (sp' + 232#64) .full outPtr ∗
        ptsToUninit (sp' + 240#64) 80 ∗
        ptsToUninit (sp' + 320#64) 8 ∗
        ptsToUninit (sp' + 328#64) 16 ∗
        ptsToUninit (sp' + 344#64) 16 ∗
        ptsToUninit (sp' + 360#64) 264 ∗
        sqrtSavedRegs sp' rbOrig ∗
        ptsToUninit outPtr 48 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        ptsTo vPtr dqV (fe51Bytes v) ∗
        StackBelow sp' 1040)
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only []
  have hdup_ro :
      ctx ⊢ ctx ∗
        (⌜(pl.atomAddr cst16_off140Atom.id).toNat % 16 = 0 ∧
          (pl.atomAddr cst16_off140Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
         ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0)) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans hro_cst140 (roData_cst16_off140 pl)))
  have hcode_ro :
      (ctx ∗ ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0)) ⊢
        CodeAtomLoaded sqrtAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  refine Reaches.mono_pre (sepConj_mono hdup_ro Entails.rfl) ?_
  sym_open_inv as ⟨_hro_al, _hro_bnd⟩
  have hmid :
      rbMid =
        { rbMid with
          x0 := 0#64,
          x20 := r_sel.l0, x21 := if c2 then 1#64 else 0#64,
          x22 := r_sel.l4, x24 := 19#64,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only [] at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 720#64 = sp' := ⟨_, rfl⟩
  have hle_sp : 720#64 ≤ rbOrig.sp := by rw [BitVec.le_def]; change 720 ≤ rbOrig.sp.toNat; omega
  have hsp'_align : sp'.toNat % 16 = 0 := by
    simp only [← hsp', BitVec.toNat_sub_of_le hle_sp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [hsp']
  conv =>
    arg 3
    dsimp only [sqrtSavedRegs]
    rw [ptsTo_pair128_eq (sp' + 176#64) .full (r_sel.l4 ++ r_sel.l3) (r_sel.l2 ++ r_sel.l1)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_block to 0x97c
  apply reaches_with_subslice (idx := 25) hcode sqrtAtom_len sqrtBs97c_eq; intro hseg
  sym_block to 0x050
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [
    mk_rv0, mk_rv1, mk_rv2, mk_rv3, mk_rv4, mk_rv5, mk_wv0, mk_wv2, mk_wv3,
    lit128_bk_bk, lit128_b1k_b1k, lit128_m51_m51, lit128_ones, lit128_bk_b0,
    dup2d_eq_append, dup2d_lit, dup2d_any, trunc64_ofNat128, Nat.reduceMod,
    zip2d_add, zip2d_sub, zipSimdLanes_add_2d_append, zipSimdLanes_sub_2d_append,
    and128_append, ext128_8_append, truncate64_append, getSimdLane_64_0_append, getSimdLane_64_1_append,
    extractLsb_hi64, extractLsb_lo64, BitVec.or_self, neg_zero64, neg_one64, sub_zero64, sub_one64,
    one_sub_one64, zero64_pair, bsl128_zero, bsl128_allOnes, bif128_zero, bif128_allOnes])
  apply step_usra_2d_51_mk (off := 0x050) (rn := 1#5) (rd := 3#5) hseg mk_rv1 mk_rv3 (mk_wv3 _)
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [extractLsb_hi64, extractLsb_lo64, extractLsb_zero_hi64, extractLsb_zero_lo64])
  sym_block to 0x060
  apply step_usra_2d_51_mk (off := 0x060) (rn := 4#5) (rd := 0#5) hseg mk_rv4 mk_rv0 (mk_wv0 _)
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [extractLsb_hi64, extractLsb_lo64, extractLsb_zero_hi64, extractLsb_zero_lo64])
  sym_block to 0x06c
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [lit128_ones, bsl128_zero, bsl128_allOnes])
  apply step_bif_16b_mk (off := 0x06c) (rm := 2#5) (rn := 5#5) (rd := 0#5) hseg mk_rv2 mk_rv5 mk_rv0 (mk_wv0 _)
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [lit128_ones, bif128_zero, bif128_allOnes])
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  set_option linter.unusedSimpArgs false in
  simp only [BitVec.and_zero, BitVec.and_allOnes,
    BitVec.or_zero, BitVec.zero_or, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have h176 := (ptsTo_pair128_eq (sp' + 176#64) .full (r_sel.l4 ++ r_sel.l3) (r_sel.l2 ++ r_sel.l1)).symm
  have h320 := (fe51Bytes_ptsToU128_hi (sp' + 320#64) .full r_sel).symm.trans
    (fe51Bytes_pair128_u64 (sp' + 320#64) .full r_sel)
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at h176 h320
  sep_rw [h176, h320]
  apply bind_regsOwn5; intro rbCur hrbCur
  rw [← hsp'] at hrbCur ⊢
  refine sqrt_ratio_epilogue_a0c hcode outPtr uPtr vPtr dqU dqV u v r_sel r_sel c1 c2 rbOrig rbCur
    hsp_align hsp_bound hr_sel_t hpost_pure ?_ ?_ ?_ ?_ hbb (by dsimp only []; clear hrbCur; sep_perm)
  · rw [hrbCur, mk_x0]; cases c1 <;> cases c2 <;> rfl
  · rw [hrbCur]
  · rw [hrbCur]
  · rw [hrbCur]; exact csp_epilogue_mk hcsp rfl rfl rfl

set_option maxHeartbeats 400000 in
private theorem sqrt_ratio_from_960_neg
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r_sel : Fe51)
    (c1 c2 : Bool) (rbOrig rbMid : MachineRegs)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hr_neg_t : Fe51Tight (fe51Neg r_sel))
    (hpost_pure : SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (c2 || c1) (fe51ToFp (fe51Neg r_sel)))
    (hx0 : rbMid.x0 = 1#64)
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := r_sel.l0, x21 := if c2 then 1#64 else 0#64,
          x22 := r_sel.l4, x23 := rbMid.x23, x24 := 19#64,
          x25 := rbMid.x25, x26 := rbMid.x26, x27 := rbMid.x27, x28 := rbMid.x28,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (hbb :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0xa0c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x960#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit sp' 160 ∗
        ptsToU128 (sp' + 160#64) .full (r_sel.l3 ++ r_sel.l2) ∗
        ptsTo (sp' + 176#64) .full
          (Arm64.leBytes128 (r_sel.l4 ++ r_sel.l3) ++ Arm64.leBytes128 (r_sel.l2 ++ r_sel.l1)) ∗
        ptsToU128 (sp' + 208#64) .full (r_sel.l1 ++ r_sel.l0) ∗
        ptsToUninit (sp' + 224#64) 4 ∗
        ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
        ptsToU64 (sp' + 232#64) .full outPtr ∗
        ptsToUninit (sp' + 240#64) 80 ∗
        ptsToUninit (sp' + 320#64) 8 ∗
        ptsToUninit (sp' + 328#64) 16 ∗
        ptsToUninit (sp' + 344#64) 16 ∗
        ptsToUninit (sp' + 360#64) 264 ∗
        sqrtSavedRegs sp' rbOrig ∗
        ptsToUninit outPtr 48 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        ptsTo vPtr dqV (fe51Bytes v) ∗
        StackBelow sp' 1040)
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only []
  have hdup_ro :
      ctx ⊢ ctx ∗
        (⌜(pl.atomAddr cst16_off140Atom.id).toNat % 16 = 0 ∧
          (pl.atomAddr cst16_off140Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
         ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0)) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans hro_cst140 (roData_cst16_off140 pl)))
  have hcode_ro :
      (ctx ∗ ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0)) ⊢
        CodeAtomLoaded sqrtAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  refine Reaches.mono_pre (sepConj_mono hdup_ro Entails.rfl) ?_
  sym_open_inv as ⟨_hro_al, _hro_bnd⟩
  have hmid :
      rbMid =
        { rbMid with
          x0 := 1#64,
          x20 := r_sel.l0, x21 := if c2 then 1#64 else 0#64,
          x22 := r_sel.l4, x24 := 19#64,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only [] at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 720#64 = sp' := ⟨_, rfl⟩
  have hle_sp : 720#64 ≤ rbOrig.sp := by rw [BitVec.le_def]; change 720 ≤ rbOrig.sp.toNat; omega
  have hsp'_align : sp'.toNat % 16 = 0 := by
    simp only [← hsp', BitVec.toNat_sub_of_le hle_sp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [hsp']
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  have hbk_lit : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
  conv =>
    arg 3
    dsimp only [sqrtSavedRegs]
    rw [ptsTo_pair128_eq (sp' + 176#64) .full (r_sel.l4 ++ r_sel.l3) (r_sel.l2 ++ r_sel.l1)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_block to 0x97c
  apply reaches_with_subslice (idx := 25) hcode sqrtAtom_len sqrtBs97c_eq; intro hseg
  sym_block to 0x050
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [
    mk_rv0, mk_rv1, mk_rv2, mk_rv3, mk_rv4, mk_rv5, mk_wv0, mk_wv2, mk_wv3,
    lit128_bk_bk, lit128_b1k_b1k, lit128_m51_m51, lit128_ones, lit128_bk_b0,
    dup2d_eq_append, dup2d_lit, dup2d_any, trunc64_ofNat128, Nat.reduceMod,
    zip2d_add, zip2d_sub, zipSimdLanes_add_2d_append, zipSimdLanes_sub_2d_append,
    and128_append, ext128_8_append, truncate64_append, getSimdLane_64_0_append, getSimdLane_64_1_append,
    extractLsb_hi64, extractLsb_lo64, BitVec.or_self, neg_zero64, neg_one64, sub_zero64, sub_one64,
    one_sub_one64, zero64_pair, bsl128_zero, bsl128_allOnes, bif128_zero, bif128_allOnes])
  apply step_usra_2d_51_mk (off := 0x050) (rn := 1#5) (rd := 3#5) hseg mk_rv1 mk_rv3 (mk_wv3 _)
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [extractLsb_hi64, extractLsb_lo64, extractLsb_zero_hi64, extractLsb_zero_lo64])
  sym_block to 0x060
  apply step_usra_2d_51_mk (off := 0x060) (rn := 4#5) (rd := 0#5) hseg mk_rv4 mk_rv0 (mk_wv0 _)
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [extractLsb_hi64, extractLsb_lo64, extractLsb_zero_hi64, extractLsb_zero_lo64])
  sym_block to 0x06c
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [lit128_ones, bsl128_zero, bsl128_allOnes])
  apply step_bif_16b_mk (off := 0x06c) (rm := 2#5) (rn := 5#5) (rd := 0#5) hseg mk_rv2 mk_rv5 mk_rv0 (mk_wv0 _)
  set_option linter.unusedSimpArgs false in
  (conv in (regsOwn _) => simp only [lit128_ones, bif128_zero, bif128_allOnes])
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  set_option linter.unusedSimpArgs false in
  simp only [hm51_lit, hbk_lit, zext64_trunc32_19, umaddl_ushr51_19,
    sub_bias1_0_and_mask51, sub_bias1_k_and_mask51,
    BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero, BitVec.zero_or,
    BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have h176 := (ptsTo_pair128_eq (sp' + 176#64) .full (r_sel.l4 ++ r_sel.l3) (r_sel.l2 ++ r_sel.l1)).symm
  have h320 := (fe51Bytes_ptsToU128_hi (sp' + 320#64) .full (fe51Neg r_sel)).symm.trans
    (fe51Bytes_pair128_u64 (sp' + 320#64) .full (fe51Neg r_sel))
  (conv at h320 => lhs; dsimp only [fe51Neg, fe51WeakReduce])
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at h176 h320
  sep_rw [h176, h320]
  apply bind_regsOwn5; intro rbCur hrbCur
  rw [← hsp'] at hrbCur ⊢
  refine sqrt_ratio_epilogue_a0c hcode outPtr uPtr vPtr dqU dqV u v r_sel (fe51Neg r_sel) c1 c2 rbOrig rbCur
    hsp_align hsp_bound hr_neg_t hpost_pure ?_ ?_ ?_ ?_ hbb (by dsimp only []; clear hrbCur; sep_perm)
  · rw [hrbCur, mk_x0]; cases c1 <;> cases c2 <;> rfl
  · rw [hrbCur]
  · rw [hrbCur]
  · rw [hrbCur]; exact csp_epilogue_mk hcsp rfl rfl rfl

theorem sqrt_ratio_from_960
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r_sel : Fe51)
    (c1 c2 : Bool) (r0_fp : Nat) (rbOrig rbMid : MachineRegs)
    (_hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hr_sel_t : Fe51Tight r_sel)
    (hr0_eq :
      r0_fp =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hc1 : c1 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq r0_fp)) == natToLeBytes 32 (fe51ToFp u)))
    (hc2 : c2 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq r0_fp)) == natToLeBytes 32 (fpNeg (fe51ToFp u))))
    (hr_sel_fp :
      let check := fpMul (fe51ToFp v) (fpSq r0_fp)
      let c3 := (natToLeBytes 32 check == natToLeBytes 32 (fpMul (fpNeg (fe51ToFp u)) sqrtM1))
      fe51ToFp r_sel = if (c3 || c2) then fpMul sqrtM1 r0_fp else r0_fp)
    (hx0 : rbMid.x0 = if (fe51ToFp r_sel % 2 == 1) then 1#64 else 0#64)
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := r_sel.l0, x21 := if c2 then 1#64 else 0#64,
          x22 := r_sel.l4, x23 := rbMid.x23, x24 := 19#64,
          x25 := rbMid.x25, x26 := rbMid.x26, x27 := rbMid.x27, x28 := rbMid.x28,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (hbb :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0xa0c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x960#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit sp' 160 ∗
        ptsToU128 (sp' + 160#64) .full (r_sel.l3 ++ r_sel.l2) ∗
        ptsTo (sp' + 176#64) .full
          (Arm64.leBytes128 (r_sel.l4 ++ r_sel.l3) ++ Arm64.leBytes128 (r_sel.l2 ++ r_sel.l1)) ∗
        ptsToU128 (sp' + 208#64) .full (r_sel.l1 ++ r_sel.l0) ∗
        ptsToUninit (sp' + 224#64) 4 ∗
        ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
        ptsToU64 (sp' + 232#64) .full outPtr ∗
        ptsToUninit (sp' + 240#64) 80 ∗
        ptsToUninit (sp' + 320#64) 8 ∗
        ptsToUninit (sp' + 328#64) 16 ∗
        ptsToUninit (sp' + 344#64) 16 ∗
        ptsToUninit (sp' + 360#64) 264 ∗
        sqrtSavedRegs sp' rbOrig ∗
        ptsToUninit outPtr 48 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        ptsTo vPtr dqV (fe51Bytes v) ∗
        StackBelow sp' 1040)
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  cases hneg : (fe51ToFp r_sel % 2 == 1)
  · rw [hneg] at hx0
    exact sqrt_ratio_from_960_pos hcode hro_cst140 outPtr uPtr vPtr dqU dqV u v r_sel c1 c2
      rbOrig rbMid hsp_align hsp_bound hr_sel_t
      (sqrt_ratio_post_pure_pos hr0_eq hc1 hc2 hr_sel_fp hneg)
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hx0) hcsp hbb
  · rw [hneg] at hx0
    rcases fe51Neg_props hr_sel_t.toWide with ⟨hr_neg_t, hr_neg_fp⟩
    exact sqrt_ratio_from_960_neg hcode hro_cst140 outPtr uPtr vPtr dqU dqV u v r_sel c1 c2
      rbOrig rbMid hsp_align hsp_bound hr_neg_t
      (sqrt_ratio_post_pure_neg hr0_eq hc1 hc2 hr_sel_fp hneg hr_neg_fp)
      (by simpa only [↓reduceIte] using hx0) hcsp hbb

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAuxA
