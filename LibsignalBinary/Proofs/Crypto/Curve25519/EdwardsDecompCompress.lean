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
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath

/-!
# Verification of `CompressedEdwardsY::decompress` (`EdwardsDecompCompress`)

Proves `0-sorry` `AbiCallOk` contracts (`decompress_ctx_ok`, `decompress_atom_ok`,
`decompress_sym_ok`) for `curve25519_dalek::edwards::CompressedEdwardsY::decompress`
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress

open Arm64 (mapSimdLanes)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  Entails regsOwn StackBelow ptsTo ptsToUninit ptsToU8 ptsToU64 ptsToU128 sepExists
  sepConj_mono sepConj_mono_right pers_dup ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (edD fpAdd fpSub fpNeg fpMul fpSq EdPoint decodeEdDalek leBytesToNat)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom cst16_off180Atom cst16_off190Atom cst16_off1a0Atom)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide
  fe51One fe51One_tight fe51ToFp_one fe51WeakReduce fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props fe51Neg fe51Neg_props fe51FromBytes fe51FromBytes_tight
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  list_len32_expand umaddl_ushr51_19 zext64_trunc32_19)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  extractLsb_lo64 extractLsb_hi64 ptsToU128_pair64 fe51Bytes_ptsToU128_hi
  sub_bias1_0_and_mask51 iterFpSq_one)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_neg_lit bv64_add_lit fe51Bytes_ptsToU128_eq truncate64_append getSimdLane_64_1_append
  dup2d_eq_append zipSimdLanes_add_2d_append zipSimdLanes_sub_2d_append and128_append
  ext128_8_append step_usra_2d_51 step_bit_16b bit128_zero bit128_allOnes)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq SqrtRatioIPost fe51SqrtRatioISpec
  fe51SqrtRatioISpec_frameX16 fe51SqrtRatioISpec_frameX30 optEd51PtsTo decompressSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51Pow2kSpec fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  fe51EdD fe51EdD_tight fe51ToFp_edD roData_fe51EdD roData_cst16_off180 roData_cst16_off190
  roData_cst16_off1a0 decompress_sign_eq_top_bit decompress_some_valid decompress_none_eq)

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30
  fe51SqrtRatioISpec_frameX16 fe51SqrtRatioISpec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

abbrev decompressAtom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom

/-- Call-site byte offsets of `CompressedEdwardsY::decompress`. -/
@[expose] def decompressCallOffsets : List Nat := [0x64, 0xe4, 0x110, 0x16c, 0x210]

/-! ## 1. Bitvector & Stack-Offset Normalization Lemmas -/

private theorem ptsTo_pair64_eq (addr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo addr dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 addr dq a ∗ ptsToU64 (addr + 8#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp)]; rfl

private theorem ptsTo_pair128_eq (addr : BitVec 64) (dq : Dfrac) (a b : BitVec 128) :
    ptsTo addr dq (Arm64.leBytes128 a ++ Arm64.leBytes128 b) =
      (ptsToU128 addr dq a ∗ ptsToU128 (addr + 16#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64])]; rfl

private theorem fold_u64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) : ptsTo a dq (Arm64.leBytes64 v) = ptsToU64 a dq v := rfl
private theorem fold_u128 (a : BitVec 64) (dq : Dfrac) (v : BitVec 128) : ptsTo a dq (Arm64.leBytes128 v) = ptsToU128 a dq v := rfl
private theorem dup2d_lit (x : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& 0xffffffffffffffff#128) = (x ++ x) :=
  dup2d_eq_append x
private theorem dup2d_bk : (mapSimdLanes true 64 0#128 fun _ => 36028797018963952#128) = (bias16_k ++ bias16_k) :=
  dup2d_eq_append bias16_k
private theorem dup2d_m51 : (mapSimdLanes true 64 0#128 fun _ => 2251799813685247#128) = (mask51 ++ mask51) :=
  dup2d_eq_append mask51
private theorem bv128_split (v : BitVec 128) : v = v.extractLsb' 64 64 ++ v.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  change v.getLsbD k = (v.extractLsb' 64 64 ++ v.extractLsb' 0 64).getLsbD k
  rw [BitVec.getLsbD_append]
  by_cases h : k < 64
  · simp [hk, h]
  · have h1 : k - 64 < 64 := by omega
    have h2 : 64 + (k - 64) = k := by omega
    simp [hk, h, h1, h2]
private theorem ext128_8_of_lanes (vm vn : BitVec 128) :
    ((vm ++ vn) >>> 64).truncate 128 = (vm.extractLsb' 0 64 ++ vn.extractLsb' 64 64) := by
  conv => lhs; rw [bv128_split vm, bv128_split vn];
  exact ext128_8_append _ _ _ _
private theorem ext128_8_of_lanes256 (vm vn : BitVec 128) :
    ((vm ++ vn : BitVec 256) >>> 64).truncate 128 = (vm.extractLsb' 0 64 ++ vn.extractLsb' 64 64) :=
  ext128_8_of_lanes vm vn
private theorem lit128_0_1 : (0x00000000000000000000000000000001#128 : BitVec 128) = (0#64 ++ 1#64) := rfl
private theorem and_allOnes64_lit (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
private theorem bb_lsr7_eq (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b >>> 7)))) =
      BitVec.zeroExtend 64 (b >>> 7) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _hi
  rcases (by omega : i < 8 ∨ 8 ≤ i) with _ | _
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp [show ¬(i < 8) by omega, BitVec.getLsbD_of_ge b (7 + i) (by omega)]
private theorem zext64_ite_bit8 (c : Bool) :
    BitVec.zeroExtend 64 (if c then 1#8 else 0#8) = if c then 1#64 else 0#64 := by cases c <;> rfl
private theorem and_ff_ite_bit64 (c : Bool) :
    (if c then 1#64 else 0#64) &&& 255#64 = if c then 1#64 else 0#64 := by cases c <;> rfl
private theorem zip2d_add (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a + b) = ((a1 + b1) ++ (a0 + b0)) :=
  zipSimdLanes_add_2d_append a1 a0 b1 b0
private theorem zip2d_sub (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) = ((a1 - b1) ++ (a0 - b0)) :=
  zipSimdLanes_sub_2d_append a1 a0 b1 b0
private theorem mk_rv0 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 0#5 = v0 := rfl
private theorem mk_rv1 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 1#5 = v1 := rfl
private theorem mk_rv2 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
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
private theorem mk_rv6 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).readVReg128 6#5 = v6 := rfl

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
private theorem mk_wv1 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} (v : BitVec 128) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).writeVReg128 1#5 v =
    MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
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
private theorem mk_wv5 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} (v : BitVec 128) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).writeVReg128 5#5 v =
    MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31) := rfl
private theorem mk_wv6 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} (v : BitVec 128) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)).writeVReg128 6#5 v =
    MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr
      (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v v7 v8 v9 v10 v11 v12 v13 v14 v15
        v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31) := rfl

private theorem step_bit_16b_lanes {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {off : Nat} {rm rn rd : Arm64.VReg}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    {vm vn vd : BitVec 128}
    (hctx : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (hrm : rb.readVReg128 rm = vm)
    (hrn : rb.readVReg128 rn = vn)
    (hrd : rb.readVReg128 rd = vd)
    (hw : rb.writeVReg128 rd (vd ^^^ ((vd ^^^ vn) &&& vm)) = rb')
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ decompressAtom.bytes.length := by decide)
    (hnone : Carbon.ObjLink.relocSiteAt decompressAtom.relocs off = none := by decide)
    (halign_atom : Nat.max decompressAtom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE decompressAtom.bytes off) =
      some (.simdThreeSame true true 2#2 rm 3#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr decompressAtom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr decompressAtom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  apply step_bit_16b (off := off) (rm := rm) (rn := rn) (rd := rd) hctx hoff_align hoff_bound hnone halign_atom hdec
  rw [hrm, hrn, hrd, hw]
  exact hcont

private theorem step_usra_2d_51_lanes {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {off : Nat} {rn rd : Arm64.VReg}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    {n1 n0 d1 d0 : BitVec 64}
    (hctx : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (hrn : rb.readVReg128 rn = n1 ++ n0)
    (hrd : rb.readVReg128 rd = d1 ++ d0)
    (hw : rb.writeVReg128 rd ((d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51))) = rb')
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ decompressAtom.bytes.length := by decide)
    (hnone : Carbon.ObjLink.relocSiteAt decompressAtom.relocs off = none := by decide)
    (halign_atom : Nat.max decompressAtom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE decompressAtom.bytes off) =
      some (.simdImmShift true true 9#4 5#3 2#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr decompressAtom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr decompressAtom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  apply step_usra_2d_51 (off := off) (rn := rn) (rd := rd) hctx hoff_align hoff_bound hnone halign_atom hdec
  rw [hrn, hrd, extractLsb_hi64, extractLsb_lo64, extractLsb_hi64, extractLsb_lo64, hw]
  exact hcont

private theorem decomp_fp_sub176 (sp' : BitVec 64) : (sp' + 416#64) - 176#64 = sp' + 240#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
private theorem decomp_fp_sub136 (sp' : BitVec 64) : (sp' + 416#64) - 136#64 = sp' + 280#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
private theorem decomp_fp_sub96 (sp' : BitVec 64) : (sp' + 416#64) - 96#64 = sp' + 320#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
private theorem decomp_fp_sub48 (sp' : BitVec 64) : (sp' + 416#64) - 48#64 = sp' + 368#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
private theorem decomp_x22_add120 (sp' : BitVec 64) : (sp' + 32#64) + 120#64 = sp' + 152#64 := by
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]

private theorem fpMul_comm (a b : Nat) : fpMul a b = fpMul b a := by
  dsimp only [fpMul]; rw [Nat.mul_comm]

private theorem bv_add_bias0_sub1 (x : BitVec 64) :
    x + (bias16_0 - 1#64) = x + bias16_0 - 1#64 := by
  dsimp only [bias16_0]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem ubfx64_51_mask (w : BitVec 64) (s : Nat) :
    (w >>> s) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 51 - 1) = (w >>> s) &&& mask51 := rfl

private theorem top_bit_eq_ite {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ((bs[31]'(by omega)) >>> 7) =
      if ((leBytesToNat bs / 2 ^ 255) % 2 == 1) then 1#8 else 0#8 := by
  have htop := decompress_sign_eq_top_bit hlen
  have hb_lt : (bs[31]'(by omega)).toNat < 256 := (bs[31]'(by omega)).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (bs[31]'(by omega)).toNat >>> 7 = (bs[31]'(by omega)).toNat / 128 from
    Nat.shiftRight_eq_div_pow _ 7, htop]
  have hmod : (leBytesToNat bs / 2 ^ 255) % 2 < 2 := Nat.mod_lt _ (by omega)
  rcases (by omega : (leBytesToNat bs / 2 ^ 255) % 2 = 0 ∨ (leBytesToNat bs / 2 ^ 255) % 2 = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ## 2. Stage 2 (`+0x160 .. +0x298`): Branch on `ok`, Sign Negation, & `Option<EdwardsPoint>` Store -/

set_option allowUnsafeReducibility true
attribute [local irreducible]
  VerifiedLibraries.Common.p25519 fpAdd fpSub fpNeg fpMul fpSq
  VerifiedLibraries.Common.fpPow VerifiedLibraries.Common.sqrtM1 edD decodeEdDalek iterFpSq fe51ToFp

set_option maxHeartbeats 800000 in
private theorem decompress_from_160
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (rbOrig rbMid : MachineRegs) (ok : Bool) (yFe X_even : Fe51)
    (_hout_bnd : outPtr.toNat + 168 ≤ 2 ^ 64)
    (_hin_bnd : inPtr.toNat + 32 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 480 ≤ rbOrig.sp.toNat)
    (_ha1a0 : (pl.atomAddr cst16_off1a0Atom.id).toNat % 16 = 0 ∧
      (pl.atomAddr cst16_off1a0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hyFe_eq : yFe = fe51FromBytes
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hXe_t : Fe51Tight X_even)
    (hsqrt_post : SqrtRatioIPost
      (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1)
      ok (fe51ToFp X_even))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := outPtr, x20 := inPtr,
          x21 := rbOrig.sp - 480#64 + 200#64,
          x22 := rbOrig.sp - 480#64 + 32#64,
          x29 := rbOrig.sp - 480#64 + 416#64,
          sp := rbOrig.sp - 480#64 }
        rbMid)
    (hx8 : rbMid.x8 = BitVec.zeroExtend 64 (if ok then 1#8 else 0#8))
    (hbb :
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x16c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec)
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x210
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b)) :
    let yBytes :=
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
    let sp := rbOrig.sp
    Reaches onExit
      (pl.atomAddr decompressAtom.id + 0x160#64)
      (ctx ∗
        ptsToU128 (pl.atomAddr cst16_off1a0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
        regsOwn rbMid ∗
        ptsToU128 (sp - 480#64) .full (mask51 ++ mask51) ∗
        ptsToU128 (sp - 480#64 + 16#64) .full (bias16_k ++ bias16_k) ∗
        ptsToUninit (sp - 480#64 + 32#64) 40 ∗
        ptsToUninit (sp - 480#64 + 72#64) 40 ∗
        ptsToUninit (sp - 480#64 + 112#64) 40 ∗
        ptsToUninit (sp - 480#64 + 152#64) 40 ∗
        ptsToUninit (sp - 480#64 + 192#64) 128 ∗
        ptsTo (sp - 480#64 + 320#64) .full (fe51Bytes X_even) ∗
        ptsToUninit (sp - 480#64 + 360#64) 8 ∗
        ptsTo (sp - 480#64 + 368#64) .full (fe51Bytes yFe) ∗
        ptsToUninit (sp - 480#64 + 408#64) 8 ∗
        ptsTo (sp - 480#64 + 416#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        ptsTo (sp - 480#64 + 432#64) .full (Arm64.leBytes64 rbOrig.x28) ∗
        ptsToUninit (sp - 480#64 + 440#64) 8 ∗
        ptsTo (sp - 480#64 + 448#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
        ptsTo (sp - 480#64 + 464#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
        ptsToUninit outPtr 168 ∗
        ptsTo inPtr dqIn yBytes ∗
        StackBelow (sp - 480#64) 1760)
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow sp 2240 ∗
          optEd51PtsTo outPtr (decodeEdDalek yBytes) ∗
          ptsTo inPtr dqIn yBytes) := by
  dsimp only at *
  have hdup_c : ctx ⊢ ctx ∗ CodeAtomLoaded decompressAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hcode)
  refine Reaches.mono_pre (sepConj_mono hdup_c Entails.rfl) ?_
  let yBytes :=
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
  have hy_len : yBytes.length = 32 := rfl
  have hmid :
      rbMid =
        { rbMid with
          x8 := BitVec.zeroExtend 64 (if ok then 1#8 else 0#8)
          x19 := outPtr, x20 := inPtr,
          x21 := rbOrig.sp - 480#64 + 200#64,
          x22 := rbOrig.sp - 480#64 + 32#64,
          x29 := rbOrig.sp - 480#64 + 416#64,
          sp := rbOrig.sp - 480#64 } := by
    cases rbMid; cases hcsp; dsimp only at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  cases ok
  · -- `ok = false`: `cbz w8, #280` jumps directly to `+0x278`
    have hnone := decompress_none_eq hy_len hyFe_eq hsqrt_post
    rw [hnone]; dsimp only [optEd51PtsTo]
    stack_frame split outPtr [8, 160]
    sym_step
    sym_block
    sep_rw [ptsTo_uninit_of_full (rbOrig.sp - 480#64 + 320#64) (fe51Bytes X_even),
            ptsTo_uninit_of_full (rbOrig.sp - 480#64 + 368#64) (fe51Bytes yFe)]
    simp only [Field51Base.length_fe51Bytes]
    stack_frame join (rbOrig.sp - 480#64)
    sym_stack_free
    sym_ret
  · -- `ok = true`: fallthrough to `+0x164`, sign check, conditional negation, `T = X * Y`, store `Some`
    sym_step
    sym_block to 0x16c
    sym_call hbb
    sym_open_inv as ⟨hx0_bb⟩
    (conv => arg 3; simp only [Carbon.sepConj_assoc])
    obtain ⟨signBit, hsignBit⟩ : ∃ signBit : Bool, ((leBytesToNat yBytes / 2 ^ 255) % 2 == 1) = signBit := ⟨_, rfl⟩
    have hb31_eq : (b31 >>> 7) = if signBit then 1#8 else 0#8 := by
      rw [← hsignBit]; exact top_bit_eq_ite hy_len
    (conv in (regsOwn _) => simp only [hx0_bb, bb_lsr7_eq, hb31_eq, zext64_ite_bit8])
    obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 480#64 = sp' := ⟨_, rfl⟩
    have hsp'_align : sp'.toNat % 16 = 0 := by
      rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 480 ≤ _; omega)]
      change (rbOrig.sp.toNat - 480) % 16 = 0; omega
    rw [hsp']
    have hX_out_ex :
        ∃ X_out : Fe51,
          Fe51Tight X_out ∧
          fe51ToFp X_out =
            (if ((leBytesToNat yBytes / 2 ^ 255) % 2 == 1) then
              fpNeg (fe51ToFp X_even)
            else
              fe51ToFp X_even) ∧
          X_out = (if signBit then fe51Neg X_even else X_even) := by
      rw [hsignBit]
      cases signBit
      · exact ⟨X_even, hXe_t, by simp, by simp⟩
      · rcases fe51Neg_props hXe_t.toWide with ⟨hn_t, hn_fp⟩
        exact ⟨fe51Neg X_even, hn_t, by simp [hn_fp], by simp⟩
    rcases hX_out_ex with ⟨X_out, hXo_t, hXo_fp, hXo_def⟩
    conv =>
      arg 3
      rw [fe51Bytes_ptsToU128_hi (sp' + 320#64) .full X_even]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    sym_block to 0x180
    have hswap320 :
        (ptsToU64 (sp' + 320#64) .full X_even.l0 ∗
         ptsToU128 (sp' + 328#64) .full (X_even.l2 ++ X_even.l1) ∗
         ptsToU128 (sp' + 344#64) .full (X_even.l4 ++ X_even.l3)) =
        (ptsToU128 (sp' + 320#64) .full (X_even.l1 ++ X_even.l0) ∗
         ptsToU128 (sp' + 336#64) .full (X_even.l3 ++ X_even.l2) ∗
         ptsToU64 (sp' + 352#64) .full X_even.l4) := by
      simpa only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] using
        (fe51Bytes_ptsToU128_hi (sp' + 320#64) .full X_even).symm.trans
          (fe51Bytes_ptsToU128_eq (sp' + 320#64) .full X_even)
    sep_rw [hswap320]
    sym_block to 0x190
    (conv in (regsOwn _) => simp only [and_ff_ite_bit64, BitVec.zero_sub])
    sep_rw [hswap320.symm]
    have hpair328 :
        (ptsToU128 (sp' + 328#64) .full (X_even.l2 ++ X_even.l1) ∗
         ptsToU128 (sp' + 344#64) .full (X_even.l4 ++ X_even.l3)) =
        ptsTo (sp' + 328#64) .full
          (Arm64.leBytes128 (X_even.l2 ++ X_even.l1) ++ Arm64.leBytes128 (X_even.l4 ++ X_even.l3)) := by
      simpa only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] using
        (ptsTo_pair128_eq (sp' + 328#64) .full (X_even.l2 ++ X_even.l1) (X_even.l4 ++ X_even.l3)).symm
    sep_rw [hpair328]
    sym_block to 0x1d4
    (set_option linter.unusedSimpArgs false in simp only [dup2d_bk, dup2d_m51,
      dup2d_eq_append, dup2d_lit, zip2d_sub, zipSimdLanes_sub_2d_append, and128_append,
      ext128_8_of_lanes, ext128_8_of_lanes256, extractLsb_hi64, extractLsb_lo64, getSimdLane_64_1_append])
    apply step_usra_2d_51_lanes (off := 0x1d4) (rn := 4#5) (rd := 5#5) hcode mk_rv4 mk_rv5 (mk_wv5 _)
    apply step_usra_2d_51_lanes (off := 0x1d8) (rn := 2#5) (rd := 6#5) hcode mk_rv2 mk_rv6 (mk_wv6 _)
    sym_block to 0x1e4
    apply step_bit_16b_lanes (off := 0x1e4) (rm := 3#5) (rn := 5#5) (rd := 0#5) hcode mk_rv3 mk_rv5 mk_rv0 (mk_wv0 _)
    apply step_bit_16b_lanes (off := 0x1e8) (rm := 3#5) (rn := 6#5) (rd := 1#5) hcode mk_rv3 mk_rv6 mk_rv1 (mk_wv1 _)
    stack_frame split (sp' + 32#64) [32, 8]
    sym_block to 0x1fc
    have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
    (set_option linter.unusedSimpArgs false in simp only [ptsTo_pair128_eq, fold_u64, fold_u128,
      hm51_lit, zext64_trunc32_19, sub_bias1_0_and_mask51, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
    have hfold_Xout :
        (ptsToU64 (sp' + 320#64) .full
          (let s := if signBit then (1#64 : BitVec 64) else 0#64
           (((bias16_0 - X_even.l0) &&& mask51) +
             (((bias16_k - X_even.l4) >>> 51).truncate 32).zeroExtend 64 * 19#64 &&& (-s)) |||
            (X_even.l0 &&& (s - 1#64))) ∗
         ptsToU128 (sp' + 328#64) .full
          (let m := (-if signBit then (1#64 : BitVec 64) else 0#64) ++ (-if signBit then (1#64 : BitVec 64) else 0#64)
           (X_even.l2 ++ X_even.l1) ^^^ (((X_even.l2 ++ X_even.l1) ^^^
             ((((bias16_k - X_even.l2) &&& mask51) + ((bias16_k - X_even.l1) >>> 51)) ++
              (((bias16_k - X_even.l1) &&& mask51) + ((bias16_0 - X_even.l0) >>> 51)))) &&& m)) ∗
         ptsToU128 (sp' + 344#64) .full
          (let m := (-if signBit then (1#64 : BitVec 64) else 0#64) ++ (-if signBit then (1#64 : BitVec 64) else 0#64)
           (X_even.l4 ++ X_even.l3) ^^^ (((X_even.l4 ++ X_even.l3) ^^^
             ((((bias16_k - X_even.l4) &&& mask51) + ((bias16_k - X_even.l3) >>> 51)) ++
              (((bias16_k - X_even.l3) &&& mask51) + ((bias16_k - X_even.l2) >>> 51)))) &&& m))) =
        (ptsToU128 (sp' + 320#64) .full (X_out.l1 ++ X_out.l0) ∗
         ptsToU128 (sp' + 336#64) .full (X_out.l3 ++ X_out.l2) ∗
         ptsToU64 (sp' + 352#64) .full X_out.l4) := by
      rw [hXo_def]
      cases signBit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hn0 : (-(0#64 : BitVec 64)) = 0#64 := rfl
        have hs0 : (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 := rfl
        have hz128 : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
        rw [hn0, hs0, hz128, bit128_zero, bit128_zero,
            BitVec.and_zero, and_allOnes64_lit, BitVec.zero_or]
        simpa only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] using
          (fe51Bytes_ptsToU128_hi (sp' + 320#64) .full X_even).symm.trans
            (fe51Bytes_ptsToU128_eq (sp' + 320#64) .full X_even)
      · simp only [↓reduceIte, umaddl_ushr51_19]
        have hn1 : (-(1#64 : BitVec 64)) = 0xffffffffffffffff#64 := rfl
        have hs1 : (1#64 - 1#64 : BitVec 64) = 0#64 := rfl
        rw [hn1, hs1, bit128_allOnes, bit128_allOnes,
            and_allOnes64_lit, BitVec.and_zero, BitVec.or_zero]
        simpa only [fe51Neg, fe51WeakReduce, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] using
          (fe51Bytes_ptsToU128_hi (sp' + 320#64) .full (fe51Neg X_even)).symm.trans
            (fe51Bytes_ptsToU128_eq (sp' + 320#64) .full (fe51Neg X_even))
    sep_rw [hfold_Xout]
    sym_block to 0x210
    simp only [ptsTo_pair128_eq, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    have hfold_320 := (fe51Bytes_ptsToU128_eq (sp' + 320#64) .full X_out).symm
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hfold_320
    sep_rw [hfold_320]
    (conv in (regsOwn _) => simp only [decomp_fp_sub96, decomp_fp_sub48, decomp_x22_add120])
    have hyFe_w : Fe51Wide yFe := (hyFe_eq ▸ fe51FromBytes_tight yBytes).toWide
    have hXo_w : Fe51Wide X_out := hXo_t.toWide
    have hle_sp : 480#64 ≤ rbOrig.sp := by rw [BitVec.le_def]; change 480 ≤ rbOrig.sp.toNat; omega
    have hb152 : (sp' + 152#64).toNat + 40 ≤ 2 ^ 64 := by
      have := rbOrig.sp.isLt
      simp only [← hsp', BitVec.toNat_add, BitVec.toNat_sub_of_le hle_sp, BitVec.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod]; omega
    have hb320 : (sp' + 320#64).toNat + 40 ≤ 2 ^ 64 := by
      have := rbOrig.sp.isLt
      simp only [← hsp', BitVec.toNat_add, BitVec.toNat_sub_of_le hle_sp, BitVec.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod]; omega
    have hb368 : (sp' + 368#64).toNat + 40 ≤ 2 ^ 64 := by
      have := rbOrig.sp.isLt
      simp only [← hsp', BitVec.toNat_add, BitVec.toNat_sub_of_le hle_sp, BitVec.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod]; omega
    sym_call (hmul (sp' + 152#64) (sp' + 320#64) (sp' + 368#64) .full .full X_out yFe)
    sym_open_inv as ⟨T_out, hTo_t, hTo_fp⟩
    rcases decompress_some_valid hy_len hyFe_eq hXe_t hsqrt_post hXo_t hXo_fp hTo_t hTo_fp with
      ⟨hdec_some, hEdValid⟩
    rw [hdec_some]; dsimp only [optEd51PtsTo]
    conv =>
      arg 3
      rw [fe51Bytes_ptsToU128_eq (sp' + 368#64) .full yFe,
          fe51Bytes_ptsToU128_hi (sp' + 152#64) .full T_out]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    have hj72_112 :
        (ptsToUninit (sp' + 72#64) 40 ∗ ptsToUninit (sp' + 112#64) 40) =
          ptsToUninit (sp' + 72#64) 80 := by
      rw [ptsToUninit_add (addr := sp' + 72#64) (m := 40) (n := 40) (by decide)]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    sep_rw [hj72_112]
    stack_frame split (sp' + 72#64) [16, 16, 16, 16, 16]
    stack_frame split outPtr [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    sym_block to 0x250
    simp only [ptsTo_pair64_eq, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    have hregroup64_160 :
        (ptsToU64 (sp' + 64#64) .full X_out.l4 ∗
         ptsToU128 (sp' + 72#64) .full (yFe.l1 ++ yFe.l0) ∗
         ptsToU128 (sp' + 88#64) .full (yFe.l3 ++ yFe.l2) ∗
         ptsToU64 (sp' + 104#64) .full yFe.l4 ∗
         ptsToU64 (sp' + 112#64) .full 1#64 ∗
         ptsToU128 (sp' + 120#64) .full 0#128 ∗
         ptsToU128 (sp' + 136#64) .full 0#128 ∗
         ptsToU64 (sp' + 152#64) .full T_out.l0) =
        (ptsToU128 (sp' + 64#64) .full (yFe.l0 ++ X_out.l4) ∗
         ptsToU128 (sp' + 80#64) .full (yFe.l2 ++ yFe.l1) ∗
         ptsToU128 (sp' + 96#64) .full (yFe.l4 ++ yFe.l3) ∗
         ptsToU128 (sp' + 112#64) .full (0#64 ++ 1#64) ∗
         ptsToU128 (sp' + 128#64) .full (0#64 ++ 0#64) ∗
         ptsToU128 (sp' + 144#64) .full (T_out.l0 ++ 0#64)) := by
      have hz : (0#128 : BitVec 128) = 0#64 ++ 0#64 := rfl
      rw [hz, ptsToU128_pair64 (sp' + 72#64), ptsToU128_pair64 (sp' + 88#64),
          ptsToU128_pair64 (sp' + 120#64), ptsToU128_pair64 (sp' + 136#64),
          ptsToU128_pair64 (sp' + 64#64), ptsToU128_pair64 (sp' + 80#64),
          ptsToU128_pair64 (sp' + 96#64), ptsToU128_pair64 (sp' + 112#64),
          ptsToU128_pair64 (sp' + 128#64), ptsToU128_pair64 (sp' + 144#64)]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
      sep_perm
    sep_rw [hregroup64_160]
    sym_block to 0x274
    sym_step
    sym_block
    (set_option linter.unusedSimpArgs false in simp only [fold_u64, fold_u128,
      BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
    have hout_ed51 :
        (ptsToU128 (outPtr + 8#64) .full (X_out.l1 ++ X_out.l0) ∗
         ptsToU128 (outPtr + 24#64) .full (X_out.l3 ++ X_out.l2) ∗
         ptsToU128 (outPtr + 40#64) .full (yFe.l0 ++ X_out.l4) ∗
         ptsToU128 (outPtr + 56#64) .full (yFe.l2 ++ yFe.l1) ∗
         ptsToU128 (outPtr + 72#64) .full (yFe.l4 ++ yFe.l3) ∗
         ptsToU128 (outPtr + 88#64) .full (0#64 ++ 1#64) ∗
         ptsToU128 (outPtr + 104#64) .full (0#64 ++ 0#64) ∗
         ptsToU128 (outPtr + 120#64) .full (T_out.l0 ++ 0#64) ∗
         ptsToU128 (outPtr + 136#64) .full (T_out.l2 ++ T_out.l1) ∗
         ptsToU128 (outPtr + 152#64) .full (T_out.l4 ++ T_out.l3)) =
        ptsTo (outPtr + 8#64) .full (ed51Bytes ⟨X_out, yFe, fe51One, T_out⟩) := by
      rw [ptsTo_ed51Bytes_eq (outPtr + 8#64) .full ⟨X_out, yFe, fe51One, T_out⟩]
      dsimp only [ed51PtsTo, fe51One]
      rw [ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq]
      dsimp only [fe51PtsTo]
      rw [ptsToU128_pair64 (outPtr + 8#64), ptsToU128_pair64 (outPtr + 24#64),
          ptsToU128_pair64 (outPtr + 40#64), ptsToU128_pair64 (outPtr + 56#64),
          ptsToU128_pair64 (outPtr + 72#64), ptsToU128_pair64 (outPtr + 88#64),
          ptsToU128_pair64 (outPtr + 104#64), ptsToU128_pair64 (outPtr + 120#64),
          ptsToU128_pair64 (outPtr + 136#64), ptsToU128_pair64 (outPtr + 152#64)]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
      sep_perm
    sep_rw [hout_ed51]
    subst hsp'
    (conv in (regsOwn _) => simp only [BitVec.sub_add_cancel])
    sep_rw [ptsTo_uninit_of_full (rbOrig.sp - 480#64 + 320#64) (fe51Bytes X_out)]
    simp only [Field51Base.length_fe51Bytes]
    stack_frame join (rbOrig.sp - 480#64)
    sym_stack_free
    refine Reaches.mono_post
      (post' := fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rbOrig.sp 2240 ∗
          (ptsToU64 outPtr .full 1#64 ∗
            ptsTo (outPtr + 8#64) .full (ed51Bytes ⟨X_out, yFe, fe51One, T_out⟩)) ∗
          ptsTo inPtr dqIn yBytes)
      ?_ ?_
    · intro pc'
      refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine Carbon.sepConj_mono_left _ (sepConj_mono_right _ ?_)
      exact Entails.trans
        (Carbon.pure_sepConj_intro_left hEdValid Entails.rfl)
        (Carbon.sepExists_intro
          (fun pt => ⌜Ed51Valid pt ⟨fe51ToFp X_out, fe51ToFp yFe⟩⌝ ∗
            ptsTo (outPtr + 8#64) .full (ed51Bytes pt))
          ⟨X_out, yFe, fe51One, T_out⟩)
    · sym_ret

/-! ## 3. Stage 1 (`+0x000 .. +0x160`) & Public `AbiCallOk` Contracts -/

private theorem decompress_split_frame_480 (p : BitVec 64) :
    ptsToUninit p 480 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 40 ∗
       ptsToUninit (p + 72#64) 16 ∗ ptsToUninit (p + 88#64) 16 ∗ ptsToUninit (p + 104#64) 8 ∗
       ptsToUninit (p + 112#64) 40 ∗ ptsToUninit (p + 152#64) 40 ∗
       ptsToUninit (p + 192#64) 8 ∗ ptsToUninit (p + 200#64) 16 ∗ ptsToUninit (p + 216#64) 16 ∗
       ptsToUninit (p + 232#64) 8 ∗ ptsToUninit (p + 240#64) 40 ∗
       ptsToUninit (p + 280#64) 8 ∗ ptsToUninit (p + 288#64) 16 ∗ ptsToUninit (p + 304#64) 16 ∗
       ptsToUninit (p + 320#64) 32 ∗ ptsToUninit (p + 352#64) 8 ∗ ptsToUninit (p + 360#64) 8 ∗
       ptsToUninit (p + 368#64) 48 ∗ ptsToUninit (p + 416#64) 16 ∗
       ptsToUninit (p + 432#64) 8 ∗ ptsToUninit (p + 440#64) 8 ∗
       ptsToUninit (p + 448#64) 16 ∗ ptsToUninit (p + 464#64) 16) := by
  have u := @ptsToUninit_add
  rw [u (addr := p) (m := 464) (n := 16) (by decide),
      u (addr := p) (m := 448) (n := 16) (by decide),
      u (addr := p) (m := 440) (n := 8) (by decide),
      u (addr := p) (m := 432) (n := 8) (by decide),
      u (addr := p) (m := 416) (n := 16) (by decide),
      u (addr := p) (m := 368) (n := 48) (by decide),
      u (addr := p) (m := 360) (n := 8) (by decide),
      u (addr := p) (m := 352) (n := 8) (by decide),
      u (addr := p) (m := 320) (n := 32) (by decide),
      u (addr := p) (m := 304) (n := 16) (by decide),
      u (addr := p) (m := 288) (n := 16) (by decide),
      u (addr := p) (m := 280) (n := 8) (by decide),
      u (addr := p) (m := 240) (n := 40) (by decide),
      u (addr := p) (m := 232) (n := 8) (by decide),
      u (addr := p) (m := 216) (n := 16) (by decide),
      u (addr := p) (m := 200) (n := 16) (by decide),
      u (addr := p) (m := 192) (n := 8) (by decide),
      u (addr := p) (m := 152) (n := 40) (by decide),
      u (addr := p) (m := 112) (n := 40) (by decide),
      u (addr := p) (m := 104) (n := 8) (by decide),
      u (addr := p) (m := 88) (n := 16) (by decide),
      u (addr := p) (m := 72) (n := 16) (by decide),
      u (addr := p) (m := 32) (n := 40) (by decide)]
  simp only [Carbon.sepConj_assoc]

set_option maxHeartbeats 800000 in
private theorem decompress_from_114
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (rb rbPost : MachineRegs) (ok : Bool) (yFe y2 dy2 X_even : Fe51)
    (hout_bnd : outPtr.toNat + 168 ≤ 2 ^ 64)
    (hin_bnd : inPtr.toNat + 32 ≤ 2 ^ 64)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 480 ≤ rb.sp.toNat)
    (ha1a0 : (pl.atomAddr cst16_off1a0Atom.id).toNat % 16 = 0 ∧
      (pl.atomAddr cst16_off1a0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hyFe_eq : yFe = fe51FromBytes
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hXe_t : Fe51Tight X_even)
    (hsqrt_post : SqrtRatioIPost
      (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1)
      ok (fe51ToFp X_even))
    (hcsp :
      CalleeSavedPreserved
        { rb with
          x19 := outPtr, x20 := inPtr,
          x21 := rb.sp - 480#64 + 200#64,
          x22 := rb.sp - 480#64 + 32#64,
          x29 := rb.sp - 480#64 + 416#64,
          sp := rb.sp - 480#64 }
        rbPost)
    (hbb16c :
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x16c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec)
    (hmul210 : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x210
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    {P_cur : SepProp}
    (hp : P_cur ⊢
      let yBytes :=
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
      (ctx ∗ CodeAtomLoaded decompressAtom pl) ∗
      ptsToU128 (pl.atomAddr cst16_off1a0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      regsOwn rbPost ∗
      ptsToU128 (rb.sp - 480#64) .full (mask51 ++ mask51) ∗
      ptsToU128 (rb.sp - 480#64 + 16#64) .full (bias16_k ++ bias16_k) ∗
      ptsTo (rb.sp - 480#64 + 32#64) .full (fe51Bytes dy2) ∗
      ptsToUninit (rb.sp - 480#64 + 72#64) 16 ∗
      ptsToUninit (rb.sp - 480#64 + 88#64) 16 ∗
      ptsToUninit (rb.sp - 480#64 + 104#64) 8 ∗
      ptsToUninit (rb.sp - 480#64 + 112#64) 40 ∗
      ptsToUninit (rb.sp - 480#64 + 152#64) 40 ∗
      ptsToUninit (rb.sp - 480#64 + 192#64) 8 ∗
      ptsTo (rb.sp - 480#64 + 200#64) .full (fe51Bytes yFe) ∗
      ptsTo (rb.sp - 480#64 + 240#64) .full (fe51Bytes y2) ∗
      ptsTo (rb.sp - 480#64 + 280#64) .full (fe51Bytes (fe51Sub y2 fe51One)) ∗
      ptsTo (rb.sp - 480#64 + 320#64) .full (fe51Bytes (fe51Add dy2 fe51One)) ∗
      ptsToUninit (rb.sp - 480#64 + 360#64) 8 ∗
      ptsToU8 (rb.sp - 480#64 + 368#64) .full (if ok then 1#8 else 0#8) ∗
      ptsToUninit (rb.sp - 480#64 + 369#64) 7 ∗
      ptsTo (rb.sp - 480#64 + 376#64) .full (fe51Bytes X_even) ∗
      ptsToU64 (rb.sp - 480#64 + 416#64) .full rb.x29 ∗
      ptsToU64 (rb.sp - 480#64 + 424#64) .full rb.x30 ∗
      ptsToU64 (rb.sp - 480#64 + 432#64) .full rb.x28 ∗
      ptsToUninit (rb.sp - 480#64 + 440#64) 8 ∗
      ptsToU64 (rb.sp - 480#64 + 448#64) .full rb.x22 ∗
      ptsToU64 (rb.sp - 480#64 + 456#64) .full rb.x21 ∗
      ptsToU64 (rb.sp - 480#64 + 464#64) .full rb.x20 ∗
      ptsToU64 (rb.sp - 480#64 + 472#64) .full rb.x19 ∗
      ptsToUninit outPtr 168 ∗
      ptsTo inPtr dqIn yBytes ∗
      StackBelow (rb.sp - 480#64) 1760) :
    let yBytes :=
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
    Reaches onExit (pl.atomAddr decompressAtom.id + 0x114#64) P_cur
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved { rb with x8 := outPtr, x0 := inPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 2240 ∗
          optEd51PtsTo outPtr (decodeEdDalek yBytes) ∗
          ptsTo inPtr dqIn yBytes) := by
  dsimp only [] at *
  refine Reaches.mono_pre hp ?_
  have hpost_rb :
      rbPost =
        { rbPost with
          x19 := outPtr, x20 := inPtr,
          x21 := rb.sp - 480#64 + 200#64,
          x22 := rb.sp - 480#64 + 32#64,
          x29 := rb.sp - 480#64 + 416#64,
          sp := rb.sp - 480#64 } := by
    cases rbPost; cases hcsp; dsimp only [] at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hpost_rb]; clear hpost_rb
  sep_rw [ptsTo_uninit_of_full (rb.sp - 480#64 + 32#64) (fe51Bytes dy2),
          ptsTo_uninit_of_full (rb.sp - 480#64 + 320#64) (fe51Bytes (fe51Add dy2 fe51One))]
  simp only [Field51Base.length_fe51Bytes]
  stack_frame split (rb.sp - 480#64 + 32#64) [32, 8]
  stack_frame split (rb.sp - 480#64 + 320#64) [32, 8]
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 200#64) .full yFe,
        fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 376#64) .full X_even]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_block to 0x140
  (set_option linter.unusedSimpArgs false in simp only [ptsTo_pair128_eq, fold_u64, fold_u128,
    BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  sym_block to 0x14c
  sep_rw [ptsTo_uninit_of_full (rb.sp - 480#64 + 368#64) [if ok then 1#8 else 0#8],
          ptsTo_uninit_of_full (rb.sp - 480#64 + 376#64) (Arm64.leBytes128 (X_even.l1 ++ X_even.l0)),
          ptsTo_uninit_of_full (rb.sp - 480#64 + 392#64) (Arm64.leBytes128 (X_even.l3 ++ X_even.l2)),
          ptsTo_uninit_of_full (rb.sp - 480#64 + 408#64) (Arm64.leBytes64 X_even.l4)]
  have hmerge368 :
      (ptsToUninit (rb.sp - 480#64 + 368#64) ([if ok then (1#8 : BitVec 8) else 0#8].length) ∗
       ptsToUninit (rb.sp - 480#64 + 369#64) 7 ∗
       ptsToUninit (rb.sp - 480#64 + 376#64) ((Arm64.leBytes128 (X_even.l1 ++ X_even.l0)).length) ∗
       ptsToUninit (rb.sp - 480#64 + 392#64) ((Arm64.leBytes128 (X_even.l3 ++ X_even.l2)).length) ∗
       ptsToUninit (rb.sp - 480#64 + 408#64) ((Arm64.leBytes64 X_even.l4).length)) =
      (ptsToUninit (rb.sp - 480#64 + 368#64) 32 ∗
       ptsToUninit (rb.sp - 480#64 + 400#64) 8 ∗
       ptsToUninit (rb.sp - 480#64 + 408#64) 8) := by
    have hl1 : [if ok then (1#8 : BitVec 8) else 0#8].length = 1 := rfl
    have hl16a : (Arm64.leBytes128 (X_even.l1 ++ X_even.l0)).length = 16 := by simp
    have hl16b : (Arm64.leBytes128 (X_even.l3 ++ X_even.l2)).length = 16 := by simp
    have hl8 : (Arm64.leBytes64 X_even.l4).length = 8 := by simp
    rw [hl1, hl16a, hl16b, hl8,
        ptsToUninit_add (addr := rb.sp - 480#64 + 368#64) (m := 1) (n := 31) (by decide),
        ptsToUninit_add (addr := rb.sp - 480#64 + 368#64 + 1#64) (m := 7) (n := 24) (by decide),
        ptsToUninit_add (addr := rb.sp - 480#64 + 368#64 + 1#64 + 7#64) (m := 16) (n := 8) (by decide),
        ptsToUninit_add (addr := rb.sp - 480#64 + 392#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    sep_perm
  sep_rw [hmerge368]
  sym_block to 0x160
  (set_option linter.unusedSimpArgs false in simp only [ptsTo_pair128_eq, fold_u64, fold_u128,
    BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  have hfold_Xe320 := (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 320#64) .full X_even).symm
  have hfold_yFe368 := (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 368#64) .full yFe).symm
  have hfold_Xe32 := (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 32#64) .full X_even).symm
  have hfold_yFe72 := (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 72#64) .full yFe).symm
  have hfold_yFe200 := (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 200#64) .full yFe).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hfold_Xe320 hfold_yFe368 hfold_Xe32 hfold_yFe72 hfold_yFe200
  sep_rw [hfold_Xe320, hfold_yFe368, hfold_Xe32, hfold_yFe72, hfold_yFe200]
  sep_rw [ptsTo_uninit_of_full (rb.sp - 480#64 + 32#64) (fe51Bytes X_even),
          ptsTo_uninit_of_full (rb.sp - 480#64 + 72#64) (fe51Bytes yFe),
          ptsTo_uninit_of_full (rb.sp - 480#64 + 200#64) (fe51Bytes yFe),
          ptsTo_uninit_of_full (rb.sp - 480#64 + 240#64) (fe51Bytes y2),
          ptsTo_uninit_of_full (rb.sp - 480#64 + 280#64) (fe51Bytes (fe51Sub y2 fe51One))]
  simp only [Field51Base.length_fe51Bytes]
  have hjoin192 : (ptsToUninit (rb.sp - 480#64 + 192#64) 8 ∗ ptsToUninit (rb.sp - 480#64 + 200#64) 40 ∗
      ptsToUninit (rb.sp - 480#64 + 240#64) 40 ∗ ptsToUninit (rb.sp - 480#64 + 280#64) 40) =
      ptsToUninit (rb.sp - 480#64 + 192#64) 128 := by
    rw [ptsToUninit_add (addr := rb.sp - 480#64 + 192#64) (m := 8) (n := 120) (by decide),
        ptsToUninit_add (addr := rb.sp - 480#64 + 192#64 + 8#64) (m := 40) (n := 80) (by decide),
        ptsToUninit_add (addr := rb.sp - 480#64 + 192#64 + 8#64 + 40#64) (m := 40) (n := 40) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have hsav416 := (ptsTo_pair64_eq (rb.sp - 480#64 + 416#64) .full rb.x29 rb.x30).symm
  have hsav448 := (ptsTo_pair64_eq (rb.sp - 480#64 + 448#64) .full rb.x22 rb.x21).symm
  have hsav464 := (ptsTo_pair64_eq (rb.sp - 480#64 + 464#64) .full rb.x20 rb.x19).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hsav416 hsav448 hsav464
  sep_rw [hjoin192, hsav416, hsav448, hsav464, ← fold_u64 (rb.sp - 480#64 + 432#64) .full rb.x28]
  let rbOrig := { rb with x8 := outPtr, x0 := inPtr }
  let_regs rb160
  (conv in (regsOwn _) => change regsOwn rb160)
  refine Reaches.mono_pre (by dsimp only [rbOrig]; sep_frame)
    (decompress_from_160 hcode outPtr inPtr dqIn
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
      rbOrig rb160 ok yFe X_even hout_bnd hin_bnd hsp_align hsp_bound ha1a0 hyFe_eq hXe_t hsqrt_post
      ?_ rfl hbb16c hmul210)
  cases hcsp
  dsimp only [rbOrig, rb160] at *
  refine
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := ?_
      x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
      x29_eq := rfl, sp_eq := rfl, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
      d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;> simp only [*]

private theorem csp_after_call_mk {rbBase rbPost rbRet : MachineRegs}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
     x19 x20 x21 x22 x29 x30 sp pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    (hcsp : CalleeSavedPreserved rbBase rbPost)
    (hcs : CalleeSavedPreserved
      (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
        x19 x20 x21 x22 rbPost.x23 rbPost.x24 rbPost.x25 rbPost.x26 rbPost.x27 rbPost.x28 x29
        x30 sp pstate fpsr
        (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7
          rbPost.simd.v8 rbPost.simd.v9 rbPost.simd.v10 rbPost.simd.v11
          rbPost.simd.v12 rbPost.simd.v13 rbPost.simd.v14 rbPost.simd.v15
          v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31))
      rbRet)
    {rbGoal : MachineRegs}
    (h19 : x19 = rbGoal.x19) (h20 : x20 = rbGoal.x20)
    (h21 : x21 = rbGoal.x21) (h22 : x22 = rbGoal.x22)
    (h23 : rbBase.x23 = rbGoal.x23) (h24 : rbBase.x24 = rbGoal.x24)
    (h25 : rbBase.x25 = rbGoal.x25) (h26 : rbBase.x26 = rbGoal.x26)
    (h27 : rbBase.x27 = rbGoal.x27) (h28 : rbBase.x28 = rbGoal.x28)
    (h29 : x29 = rbGoal.x29) (hsp : sp = rbGoal.sp)
    (hsimd : rbBase.simd = rbGoal.simd) :
    CalleeSavedPreserved rbGoal rbRet := by
  cases hcsp; cases hcs
  exact
    { x19_eq := ‹rbRet.x19 = x19›.trans h19
      x20_eq := ‹rbRet.x20 = x20›.trans h20
      x21_eq := ‹rbRet.x21 = x21›.trans h21
      x22_eq := ‹rbRet.x22 = x22›.trans h22
      x23_eq := ‹rbRet.x23 = rbPost.x23›.trans (‹rbPost.x23 = rbBase.x23›.trans h23)
      x24_eq := ‹rbRet.x24 = rbPost.x24›.trans (‹rbPost.x24 = rbBase.x24›.trans h24)
      x25_eq := ‹rbRet.x25 = rbPost.x25›.trans (‹rbPost.x25 = rbBase.x25›.trans h25)
      x26_eq := ‹rbRet.x26 = rbPost.x26›.trans (‹rbPost.x26 = rbBase.x26›.trans h26)
      x27_eq := ‹rbRet.x27 = rbPost.x27›.trans (‹rbPost.x27 = rbBase.x27›.trans h27)
      x28_eq := ‹rbRet.x28 = rbPost.x28›.trans (‹rbPost.x28 = rbBase.x28›.trans h28)
      x29_eq := ‹rbRet.x29 = x29›.trans h29
      sp_eq := ‹rbRet.sp = sp›.trans hsp
      d8_eq := ‹rbRet.simd.v8.truncate 64 = rbPost.simd.v8.truncate 64›.trans
        (‹rbPost.simd.v8.truncate 64 = rbBase.simd.v8.truncate 64›.trans (by rw [hsimd]))
      d9_eq := ‹rbRet.simd.v9.truncate 64 = rbPost.simd.v9.truncate 64›.trans
        (‹rbPost.simd.v9.truncate 64 = rbBase.simd.v9.truncate 64›.trans (by rw [hsimd]))
      d10_eq := ‹rbRet.simd.v10.truncate 64 = rbPost.simd.v10.truncate 64›.trans
        (‹rbPost.simd.v10.truncate 64 = rbBase.simd.v10.truncate 64›.trans (by rw [hsimd]))
      d11_eq := ‹rbRet.simd.v11.truncate 64 = rbPost.simd.v11.truncate 64›.trans
        (‹rbPost.simd.v11.truncate 64 = rbBase.simd.v11.truncate 64›.trans (by rw [hsimd]))
      d12_eq := ‹rbRet.simd.v12.truncate 64 = rbPost.simd.v12.truncate 64›.trans
        (‹rbPost.simd.v12.truncate 64 = rbBase.simd.v12.truncate 64›.trans (by rw [hsimd]))
      d13_eq := ‹rbRet.simd.v13.truncate 64 = rbPost.simd.v13.truncate 64›.trans
        (‹rbPost.simd.v13.truncate 64 = rbBase.simd.v13.truncate 64›.trans (by rw [hsimd]))
      d14_eq := ‹rbRet.simd.v14.truncate 64 = rbPost.simd.v14.truncate 64›.trans
        (‹rbPost.simd.v14.truncate 64 = rbBase.simd.v14.truncate 64›.trans (by rw [hsimd]))
      d15_eq := ‹rbRet.simd.v15.truncate 64 = rbPost.simd.v15.truncate 64›.trans
        (‹rbPost.simd.v15.truncate 64 = rbBase.simd.v15.truncate 64›.trans (by rw [hsimd])) }

private theorem regsOwn_post_call_eq {rbMid rbRet : MachineRegs}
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

private theorem decompress_sp_off_bnd {sp : BitVec 64} (hsp_bound : 480 ≤ sp.toNat)
    (off sz : Nat) (h : off + sz ≤ 480) :
    (sp - 480#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have := sp.isLt
  have hle : 480#64 ≤ sp := by rw [BitVec.le_def]; change 480 ≤ sp.toNat; omega
  simp only [BitVec.toNat_add, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

private theorem decompress_sqrt_post {yFe y2 dy2 X_even : Fe51} {ok : Bool}
    (hy2_w : Fe51Wide y2) (hdy2_t : Fe51Tight dy2)
    (hy2_fp : fe51ToFp y2 = iterFpSq 1 (fe51ToFp yFe))
    (hdy2_fp : fe51ToFp dy2 = fpMul (fe51ToFp y2) (fe51ToFp fe51EdD))
    (hsqrt_raw : SqrtRatioIPost (fe51ToFp (fe51Sub y2 fe51One))
      (fe51ToFp (fe51Add dy2 fe51One)) ok (fe51ToFp X_even)) :
    SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) ok (fe51ToFp X_even) := by
  rcases fe51Sub_props hy2_w fe51One_tight.toWide with ⟨_, hu_fp⟩
  rw [iterFpSq_one] at hy2_fp
  have hv_fp : fe51ToFp (fe51Add dy2 fe51One) = fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1 := by
    rw [(fe51Add_wide_of_tight hdy2_t fe51One_tight).2, hdy2_fp, hy2_fp,
        fe51ToFp_edD, fe51ToFp_one, fpMul_comm]
  have hu_fp' : fe51ToFp (fe51Sub y2 fe51One) = fpSub (fpSq (fe51ToFp yFe)) 1 := by
    rw [hu_fp, hy2_fp, fe51ToFp_one]
  rwa [hu_fp', hv_fp] at hsqrt_raw

set_option maxHeartbeats 800000 in
private theorem decompress_from_0e8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (rb rbPost : MachineRegs) (yFe y2 dy2 : Fe51)
    (hout_bnd : outPtr.toNat + 168 ≤ 2 ^ 64)
    (hin_bnd : inPtr.toNat + 32 ≤ 2 ^ 64)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 480 ≤ rb.sp.toNat)
    (_ha190_al : (pl.atomAddr cst16_off190Atom.id).toNat % 16 = 0)
    (_ha190_bnd : (pl.atomAddr cst16_off190Atom.id).toNat + 16 ≤ 2 ^ 48)
    (ha1a0 : (pl.atomAddr cst16_off1a0Atom.id).toNat % 16 = 0 ∧
      (pl.atomAddr cst16_off1a0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hyFe_eq : yFe = fe51FromBytes
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hy2_w : Fe51Wide y2)
    (hy2_fp : fe51ToFp y2 = iterFpSq 1 (fe51ToFp yFe))
    (hdy2_t : Fe51Tight dy2)
    (hdy2_fp : fe51ToFp dy2 = fpMul (fe51ToFp y2) (fe51ToFp fe51EdD))
    (hcsp :
      CalleeSavedPreserved
        { rb with
          x19 := outPtr, x20 := inPtr,
          x21 := rb.sp - 480#64 + 200#64,
          x22 := rb.sp - 480#64 + 32#64,
          x29 := rb.sp - 480#64 + 416#64,
          sp := rb.sp - 480#64 }
        rbPost)
    (hsqrt110 : ∀ dst uPtr vPtr dqU dqV u v,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x110
          (.atom rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId 0))
        ctx (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v))
    (hbb16c :
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x16c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec)
    (hmul210 : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x210
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    {P_cur : SepProp}
    (hp : P_cur ⊢
      let yBytes :=
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
      (ctx ∗ CodeAtomLoaded decompressAtom pl) ∗
      ptsToU128 (pl.atomAddr cst16_off190Atom.id) .discarded (0#64 ++ 1#64) ∗
      ptsToU128 (pl.atomAddr cst16_off1a0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      regsOwn rbPost ∗
      ptsToU128 (rb.sp - 480#64) .full (mask51 ++ mask51) ∗
      ptsToU128 (rb.sp - 480#64 + 16#64) .full (bias16_k ++ bias16_k) ∗
      ptsTo (rb.sp - 480#64 + 32#64) .full (fe51Bytes dy2) ∗
      ptsToUninit (rb.sp - 480#64 + 72#64) 16 ∗
      ptsToUninit (rb.sp - 480#64 + 88#64) 16 ∗
      ptsToUninit (rb.sp - 480#64 + 104#64) 8 ∗
      ptsToUninit (rb.sp - 480#64 + 112#64) 40 ∗
      ptsToUninit (rb.sp - 480#64 + 152#64) 40 ∗
      ptsToUninit (rb.sp - 480#64 + 192#64) 8 ∗
      ptsTo (rb.sp - 480#64 + 200#64) .full (fe51Bytes yFe) ∗
      ptsTo (rb.sp - 480#64 + 240#64) .full (fe51Bytes y2) ∗
      ptsTo (rb.sp - 480#64 + 280#64) .full (fe51Bytes (fe51Sub y2 fe51One)) ∗
      ptsToUninit (rb.sp - 480#64 + 320#64) 32 ∗
      ptsToUninit (rb.sp - 480#64 + 352#64) 8 ∗
      ptsToUninit (rb.sp - 480#64 + 360#64) 8 ∗
      ptsToUninit (rb.sp - 480#64 + 368#64) 48 ∗
      ptsToU64 (rb.sp - 480#64 + 416#64) .full rb.x29 ∗
      ptsToU64 (rb.sp - 480#64 + 424#64) .full rb.x30 ∗
      ptsToU64 (rb.sp - 480#64 + 432#64) .full rb.x28 ∗
      ptsToUninit (rb.sp - 480#64 + 440#64) 8 ∗
      ptsToU64 (rb.sp - 480#64 + 448#64) .full rb.x22 ∗
      ptsToU64 (rb.sp - 480#64 + 456#64) .full rb.x21 ∗
      ptsToU64 (rb.sp - 480#64 + 464#64) .full rb.x20 ∗
      ptsToU64 (rb.sp - 480#64 + 472#64) .full rb.x19 ∗
      ptsToUninit outPtr 168 ∗
      ptsTo inPtr dqIn yBytes ∗
      StackBelow (rb.sp - 480#64) 1760) :
    let yBytes :=
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
    Reaches onExit (pl.atomAddr decompressAtom.id + 0xe8#64) P_cur
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved { rb with x8 := outPtr, x0 := inPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 2240 ∗
          optEd51PtsTo outPtr (decodeEdDalek yBytes) ∗
          ptsTo inPtr dqIn yBytes) := by
  dsimp only [] at *
  refine Reaches.mono_pre hp ?_
  have hpost_rb :
      rbPost =
        { rbPost with
          x19 := outPtr, x20 := inPtr,
          x21 := rb.sp - 480#64 + 200#64,
          x22 := rb.sp - 480#64 + 32#64,
          x29 := rb.sp - 480#64 + 416#64,
          sp := rb.sp - 480#64 } := by
    cases rbPost; cases hcsp; dsimp only [] at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hpost_rb]; clear hpost_rb
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 32#64) .full dy2]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_block to 0x110
  (set_option linter.unusedSimpArgs false in simp only [ptsTo_pair128_eq, fold_u64, fold_u128,
    lit128_0_1, zip2d_add, zipSimdLanes_add_2d_append, BitVec.add_zero,
    BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  have hfold_dy2 := (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 32#64) .full dy2).symm
  have hfold_320 := (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 320#64) .full (fe51Add dy2 fe51One)).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hfold_dy2
  (conv at hfold_320 => lhs; dsimp only [fe51Add, fe51One]; simp only [BitVec.add_zero, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  sep_rw [hfold_dy2, hfold_320]
  (conv in (regsOwn _) => simp only [decomp_fp_sub48, decomp_fp_sub136, decomp_fp_sub96])
  have hu_w : Fe51Wide (fe51Sub y2 fe51One) := (fe51Sub_props hy2_w fe51One_tight.toWide).1.toWide
  have hv_w : Fe51Wide (fe51Add dy2 fe51One) := (fe51Add_wide_of_tight hdy2_t fe51One_tight).1
  have hb280 := decompress_sp_off_bnd hsp_bound 280 40 (by decide)
  have hb320 := decompress_sp_off_bnd hsp_bound 320 40 (by decide)
  have hb368 := decompress_sp_off_bnd hsp_bound 368 48 (by decide)
  sym_call (hsqrt110 (rb.sp - 480#64 + 368#64) (rb.sp - 480#64 + 280#64)
    (rb.sp - 480#64 + 320#64) .full .full (fe51Sub y2 fe51One) (fe51Add dy2 fe51One))
  sym_open_inv as ⟨ok, X_even, hXe_t, hsqrt_raw⟩
  sep_rw [regsOwn_post_call_eq hcs]
  have hsqrt_post := decompress_sqrt_post hy2_w hdy2_t hy2_fp hdy2_fp hsqrt_raw
  refine decompress_from_114 hcode outPtr inPtr dqIn
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    rb rb_ret ok yFe y2 dy2 X_even hout_bnd hin_bnd hsp_align hsp_bound ha1a0 hyFe_eq hXe_t hsqrt_post
    (csp_after_call_mk hcsp hcs rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    hbb16c hmul210 (by dsimp only []; sep_frame)

set_option maxHeartbeats 800000 in
private theorem decompress_from_068
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (rb rbPost : MachineRegs) (yFe y2 : Fe51)
    (hout_bnd : outPtr.toNat + 168 ≤ 2 ^ 64)
    (hin_bnd : inPtr.toNat + 32 ≤ 2 ^ 64)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 480 ≤ rb.sp.toNat)
    (_ha180_al : (pl.atomAddr cst16_off180Atom.id).toNat % 16 = 0)
    (_ha180_bnd : (pl.atomAddr cst16_off180Atom.id).toNat + 16 ≤ 2 ^ 48)
    (_haEdD_al : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat % 8 = 0)
    (haEdD_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat + 40 ≤ 2 ^ 48)
    (ha190_al : (pl.atomAddr cst16_off190Atom.id).toNat % 16 = 0)
    (ha190_bnd : (pl.atomAddr cst16_off190Atom.id).toNat + 16 ≤ 2 ^ 48)
    (ha1a0 : (pl.atomAddr cst16_off1a0Atom.id).toNat % 16 = 0 ∧
      (pl.atomAddr cst16_off1a0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hyFe_eq : yFe = fe51FromBytes
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hy2_t : Fe51Tight y2)
    (hy2_fp : fe51ToFp y2 = iterFpSq 1 (fe51ToFp yFe))
    (hcsp :
      CalleeSavedPreserved
        { rb with
          x19 := outPtr, x20 := inPtr,
          x21 := rb.sp - 480#64 + 200#64,
          x29 := rb.sp - 480#64 + 416#64,
          sp := rb.sp - 480#64 }
        rbPost)
    (hmul0e4 : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0xe4
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hsqrt110 : ∀ dst uPtr vPtr dqU dqV u v,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x110
          (.atom rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId 0))
        ctx (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v))
    (hbb16c :
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x16c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec)
    (hmul210 : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x210
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    {P_cur : SepProp}
    (hp : P_cur ⊢
      let yBytes :=
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
      (ctx ∗ CodeAtomLoaded decompressAtom pl) ∗
      ptsToU128 (pl.atomAddr cst16_off180Atom.id) .discarded (bias16_k ++ (bias16_0 - 1#64)) ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded (fe51Bytes fe51EdD) ∗
      ptsToU128 (pl.atomAddr cst16_off190Atom.id) .discarded (0#64 ++ 1#64) ∗
      ptsToU128 (pl.atomAddr cst16_off1a0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      regsOwn rbPost ∗
      ptsToUninit (rb.sp - 480#64) 32 ∗
      ptsToUninit (rb.sp - 480#64 + 32#64) 40 ∗
      ptsToUninit (rb.sp - 480#64 + 72#64) 16 ∗
      ptsToUninit (rb.sp - 480#64 + 88#64) 16 ∗
      ptsToUninit (rb.sp - 480#64 + 104#64) 8 ∗
      ptsToUninit (rb.sp - 480#64 + 112#64) 40 ∗
      ptsToUninit (rb.sp - 480#64 + 152#64) 40 ∗
      ptsToUninit (rb.sp - 480#64 + 192#64) 8 ∗
      ptsTo (rb.sp - 480#64 + 200#64) .full (fe51Bytes yFe) ∗
      ptsTo (rb.sp - 480#64 + 240#64) .full (fe51Bytes y2) ∗
      ptsToUninit (rb.sp - 480#64 + 280#64) 8 ∗
      ptsToUninit (rb.sp - 480#64 + 288#64) 16 ∗
      ptsToUninit (rb.sp - 480#64 + 304#64) 16 ∗
      ptsToUninit (rb.sp - 480#64 + 320#64) 32 ∗
      ptsToUninit (rb.sp - 480#64 + 352#64) 8 ∗
      ptsToUninit (rb.sp - 480#64 + 360#64) 8 ∗
      ptsToUninit (rb.sp - 480#64 + 368#64) 48 ∗
      ptsToU64 (rb.sp - 480#64 + 416#64) .full rb.x29 ∗
      ptsToU64 (rb.sp - 480#64 + 424#64) .full rb.x30 ∗
      ptsToU64 (rb.sp - 480#64 + 432#64) .full rb.x28 ∗
      ptsToUninit (rb.sp - 480#64 + 440#64) 8 ∗
      ptsToU64 (rb.sp - 480#64 + 448#64) .full rb.x22 ∗
      ptsToU64 (rb.sp - 480#64 + 456#64) .full rb.x21 ∗
      ptsToU64 (rb.sp - 480#64 + 464#64) .full rb.x20 ∗
      ptsToU64 (rb.sp - 480#64 + 472#64) .full rb.x19 ∗
      ptsToUninit outPtr 168 ∗
      ptsTo inPtr dqIn yBytes ∗
      StackBelow (rb.sp - 480#64) 1760) :
    let yBytes :=
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
    Reaches onExit (pl.atomAddr decompressAtom.id + 0x68#64) P_cur
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved { rb with x8 := outPtr, x0 := inPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 2240 ∗
          optEd51PtsTo outPtr (decodeEdDalek yBytes) ∗
          ptsTo inPtr dqIn yBytes) := by
  dsimp only [] at *
  refine Reaches.mono_pre hp ?_
  have hpost_rb :
      rbPost =
        { rbPost with
          x19 := outPtr, x20 := inPtr,
          x21 := rb.sp - 480#64 + 200#64,
          x29 := rb.sp - 480#64 + 416#64,
          sp := rb.sp - 480#64 } := by
    cases rbPost; cases hcsp; dsimp only [] at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hpost_rb]; clear hpost_rb
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_hi (rb.sp - 480#64 + 240#64) .full y2]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_block to 0x0a0
  have hswap240 :
      (ptsToU64 (rb.sp - 480#64 + 240#64) .full y2.l0 ∗
       ptsToU128 (rb.sp - 480#64 + 248#64) .full (y2.l2 ++ y2.l1) ∗
       ptsToU128 (rb.sp - 480#64 + 264#64) .full (y2.l4 ++ y2.l3)) =
      (ptsToU128 (rb.sp - 480#64 + 240#64) .full (y2.l1 ++ y2.l0) ∗
       ptsToU128 (rb.sp - 480#64 + 256#64) .full (y2.l3 ++ y2.l2) ∗
       ptsToU64 (rb.sp - 480#64 + 272#64) .full y2.l4) := by
    simpa only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] using
      (fe51Bytes_ptsToU128_hi (rb.sp - 480#64 + 240#64) .full y2).symm.trans
        (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 240#64) .full y2)
  sep_rw [hswap240]
  sym_block to 0x0c0
  (set_option linter.unusedSimpArgs false in simp only [ptsTo_pair128_eq, fold_u64, fold_u128,
    dup2d_bk, dup2d_m51, dup2d_eq_append, dup2d_lit,
    zip2d_add, zipSimdLanes_add_2d_append, and128_append,
    ext128_8_of_lanes, ext128_8_of_lanes256, extractLsb_hi64, extractLsb_lo64, truncate64_append, getSimdLane_64_1_append,
    BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  apply step_usra_2d_51_lanes (off := 0x0c0) (rn := 2#5) (rd := 3#5) hcode mk_rv2 mk_rv3 (mk_wv3 _)
  sym_block to 0x0c8
  apply step_usra_2d_51_lanes (off := 0x0c8) (rn := 1#5) (rd := 0#5) hcode mk_rv1 mk_rv0 (mk_wv0 _)
  sym_block to 0x0e4
  have hbk_lit : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
  (set_option linter.unusedSimpArgs false in simp only [hm51_lit, hbk_lit, zext64_trunc32_19, umaddl_ushr51_19,
    bv_add_bias0_sub1, ptsTo_pair64_eq, ptsTo_pair128_eq, fold_u64, fold_u128, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  have hfold_240 := (fe51Bytes_ptsToU128_eq (rb.sp - 480#64 + 240#64) .full y2).symm
  have hfold_280 := (fe51Bytes_ptsToU128_hi (rb.sp - 480#64 + 280#64) .full (fe51Sub y2 fe51One)).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hfold_240
  (conv at hfold_280 => lhs; dsimp only [fe51Sub, fe51One, fe51WeakReduce]; simp only [BitVec.sub_zero, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  sep_rw [hfold_240, hfold_280]
  (conv in (regsOwn _) => simp only [decomp_fp_sub176])
  have hy2_w : Fe51Wide y2 := hy2_t.toWide
  have hedD_w : Fe51Wide fe51EdD := fe51EdD_tight.toWide
  have hb32 := decompress_sp_off_bnd hsp_bound 32 40 (by decide)
  have hb240 := decompress_sp_off_bnd hsp_bound 240 40 (by decide)
  have hbEdD : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat + 40 ≤ 2 ^ 64 := by
    omega
  sym_call (hmul0e4 (rb.sp - 480#64 + 32#64) (rb.sp - 480#64 + 240#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .full .discarded y2 fe51EdD)
  sym_open_inv as ⟨dy2, hdy2_t, hdy2_fp⟩
  sep_rw [regsOwn_post_call_eq hcs]
  refine decompress_from_0e8 hcode outPtr inPtr dqIn
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    rb rb_ret yFe y2 dy2 hout_bnd hin_bnd hsp_align hsp_bound ha190_al ha190_bnd ha1a0
    hyFe_eq hy2_w hy2_fp hdy2_t hdy2_fp
    (csp_after_call_mk hcsp hcs rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    hsqrt110 hbb16c hmul210 (by dsimp only []; sep_frame)

set_option maxHeartbeats 800000 in
/-- Persistent-context `AbiCallOk` contract for `CompressedEdwardsY::decompress`. -/
theorem decompress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (hro180 : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl)
    (hroEdD : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl)
    (hro190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl)
    (hven : ∀ off ∈ decompressCallOffsets, pl.veneerAt decompressAtom.id off = none)
    (hpow2k_ok : ∀ dst src dqSrc fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqSrc fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hsqrt_ok : ∀ dst uPtr vPtr dqU dqV u v,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId)
        ctx (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr decompressAtom.id) ctx
      (decompressSpec outPtr inPtr dqIn yBytes) := by
  have hpow2k064 : ∀ dst src dqSrc fe k,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x64
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctx (fe51Pow2kSpec dst src dqSrc fe k) := by
    intro dst src dqSrc fe k
    have hv := hven 0x64 (by decide)
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, fe51Pow2kSym] using
      hpow2k_ok dst src dqSrc fe k
  have hmul (off : Nat) (hm : off ∈ decompressCallOffsets) : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    intro dst pA pB dA dB a b
    have hv := hven off hm
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, fe51MulSym] using
      hmul_ok dst pA pB dA dB a b
  have hsqrt110 : ∀ dst uPtr vPtr dqU dqV u v,
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x110
          (.atom rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId 0))
        ctx (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v) := by
    intro dst uPtr vPtr dqU dqV u v
    have hv := hven 0x110 (by decide)
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase] using
      hsqrt_ok dst uPtr vPtr dqU dqV u v
  have hbb16c :
      AbiCallOk onExit
        (pl.callTarget decompressAtom.id 0x16c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec := by
    have hv := hven 0x16c (by decide)
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, subtleBlackBoxU8Sym] using hbb_ok
  have hdup_ro :
      ctx ⊢ (ctx ∗ CodeAtomLoaded decompressAtom pl) ∗
        (⌜(pl.atomAddr cst16_off180Atom.id).toNat % 16 = 0 ∧
          (pl.atomAddr cst16_off180Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
         ptsToU128 (pl.atomAddr cst16_off180Atom.id) .discarded (bias16_k ++ (bias16_0 - 1#64))) ∗
        (⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat % 8 = 0 ∧
          (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
         ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded (fe51Bytes fe51EdD)) ∗
        (⌜(pl.atomAddr cst16_off190Atom.id).toNat % 16 = 0 ∧
          (pl.atomAddr cst16_off190Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
         ptsToU128 (pl.atomAddr cst16_off190Atom.id) .discarded (0#64 ++ 1#64)) ∗
        (⌜(pl.atomAddr cst16_off1a0Atom.id).toNat % 16 = 0 ∧
          (pl.atomAddr cst16_off1a0Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
         ptsToU128 (pl.atomAddr cst16_off1a0Atom.id) .discarded (bias16_k ++ bias16_0)) := by
    have hc := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hcode)
    have h1 := Entails.trans hro180 (roData_cst16_off180 pl)
    have h2 := Entails.trans hroEdD (roData_fe51EdD pl)
    have h3 := Entails.trans hro190 (roData_cst16_off190 pl)
    have h4 := Entails.trans hro1a0 (roData_cst16_off1a0 pl)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hc ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono h1 ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono h2 ?_)
    exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono h3 h4)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [decompressSpec]
  refine Reaches.mono_pre (sepConj_mono hdup_ro Entails.rfl) ?_
  sym_open_inv as ⟨ha180_al, ha180_bnd, haEdD_al, haEdD_bnd,
    ha190_al, ha190_bnd, ha1a0_al, ha1a0_bnd, hx8, hx0, hy_len, hout_bnd, hin_bnd⟩
  have ha1a0 := And.intro ha1a0_al ha1a0_bnd
  rcases list_len32_expand hy_len with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  have hrb : rb = { rb with x8 := outPtr, x0 := inPtr } := by
    cases rb; dsimp only at hx8 hx0; subst hx8 hx0; rfl
  rw [hrb]
  sym_stack_alloc 480
  conv => arg 3; rw [decompress_split_frame_480 (rb.sp - 480#64)]
  sym_block to 0x064
  obtain ⟨yFe, hyFe_eq⟩ : ∃ yFe : Fe51, yFe = fe51FromBytes
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := ⟨_, rfl⟩
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  simp only [hm51_lit, ubfx64_51_mask, ptsTo_pair64_eq, fold_u64,
    BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have hfold_yFe : (ptsToU64 (rb.sp - 480#64 + 200#64) .full yFe.l0 ∗
      ptsToU64 (rb.sp - 480#64 + 208#64) .full yFe.l1 ∗ ptsToU64 (rb.sp - 480#64 + 216#64) .full yFe.l2 ∗
      ptsToU64 (rb.sp - 480#64 + 224#64) .full yFe.l3 ∗ ptsToU64 (rb.sp - 480#64 + 232#64) .full yFe.l4) =
      ptsTo (rb.sp - 480#64 + 200#64) .full (fe51Bytes yFe) := by
    rw [ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  (conv at hfold_yFe => lhs; rw [hyFe_eq]; dsimp only [fe51FromBytes])
  sep_rw [hfold_yFe]
  (conv in (regsOwn _) => simp only [decomp_fp_sub176])
  have hyFe_w : Fe51Wide yFe := (hyFe_eq ▸ fe51FromBytes_tight _).toWide
  have hsp_b0 : 480 ≤ rb.sp.toNat := hsp_bound
  have hb200 := decompress_sp_off_bnd hsp_b0 200 40 (by decide)
  have hb240 := decompress_sp_off_bnd hsp_b0 240 40 (by decide)
  sym_call (hpow2k064 (rb.sp - 480#64 + 240#64) (rb.sp - 480#64 + 200#64) .full yFe 1)
  sym_open_inv as ⟨y2, hy2_t, hy2_fp⟩
  sep_rw [regsOwn_post_call_eq hcs]
  refine decompress_from_068 hcode outPtr inPtr dqIn
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    rb rb_ret yFe y2 hout_bnd hin_bnd hsp hsp_b0 ha180_al ha180_bnd haEdD_al haEdD_bnd
    ha190_al ha190_bnd ha1a0 hyFe_eq hy2_t hy2_fp ?_
    (hmul 0xe4 (by decide)) hsqrt110 hbb16c (hmul 0x210 (by decide)) (by dsimp only []; sep_frame)
  clear hrb
  cases hcs; dsimp only [] at *
  refine
    { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
      x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
      x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
      d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;> simp only [*]

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress
