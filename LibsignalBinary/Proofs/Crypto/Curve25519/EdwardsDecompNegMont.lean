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
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMontAux

/-!
# Verification of `EdwardsPoint::{neg, to_montgomery, compress}` (`EdwardsDecompNegMont`)

Proves `0-sorry` `AbiCallOk` contracts for `<EdwardsPoint as Neg>::neg`,
`EdwardsPoint::to_montgomery`, and `EdwardsPoint::compress` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont

open Arm64 (mapSimdLanes)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  Entails regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
  sepConj_mono sepConj_mono_right pers_dup)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edNeg fpInv)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId
  rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
  cst16_off9b0Atom)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Wide
  fe51WeakReduce fe51Add fe51Add_wide_of_tight fe51Neg fe51Sub fe51Sub_props
  fe51Quot subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  umaddl_ushr51_19 zext64_trunc32_19
  hwByte6_bfi_sym_eq hwByte12_ubfx_sym_eq hwByte19_ubfx_sym_eq
  hwByte25_ubfx_sym_eq hwByte31_ubfx_sym_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  extractLsb_lo64 extractLsb_hi64 ptsToU128_pair64 fe51Bytes_ptsToU128_hi inv_chain_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_neg_lit bv64_add_lit sub_add_eq_add_sub fe51Bytes_ptsToU128_eq
  ptsToUninit_32_split_dst fold_fe51Chunk0_dst fold_fe51Chunk1_dst fold_fe51Chunk2_dst
  fold_fe51Chunk3_dst ptsTo_four_fe51Chunks_dst truncate64_append getSimdLane_64_1_append
  dup2d_eq_append zipSimdLanes_sub_2d_append and128_append ext128_8_append step_usra_2d_51)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice (
  reaches_with_subslice shiftPl_pc_end)
open scoped LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid edToMontU
  edwardsCompressSpec edwardsToMontgomerySpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30 fe51Pow2kSpec fe51Pow2kSpec_frameX16
  fe51Pow2kSpec_frameX30 fe51Pow22501Spec fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30
  edwardsNegSpec edwardsNegSym edwardsToMontgomerySym edwardsCompressSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  roData_cst16_off9b0 ed51Valid_to_montgomery ed51Valid_neg)

set_option allowUnsafeReducibility true
attribute [local irreducible]
  VerifiedLibraries.Common.p25519 VerifiedLibraries.Common.fpAdd VerifiedLibraries.Common.fpSub
  VerifiedLibraries.Common.fpNeg VerifiedLibraries.Common.fpMul VerifiedLibraries.Common.fpSq
  fpInv VerifiedLibraries.Common.fpPow EdwardsModelsDefs.iterFpSq fe51ToFp

attribute [local simp] fe51MulSpec_frameX16 fe51MulSpec_frameX30 fe51Pow2kSpec_frameX16
  fe51Pow2kSpec_frameX30 fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30

/-! ## 1. Call Offsets & Shared Helpers -/

abbrev negAtom := rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
abbrev toMontAtom := rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
abbrev compressAtom := rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
abbrev mulAtom := rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
abbrev pow2kAtom := rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
abbrev pow22501Atom := rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
abbrev bbAtom := rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom

@[expose] def edwardsToMontgomeryCallOffsets : List Nat := [0xcc, 0x104, 0x114, 0x124]
@[expose] def edwardsCompressCallOffsets : List Nat := [0x34, 0x68, 0x78, 0x88, 0x98, 0x230]

private theorem negAtom_len : negAtom.bytes.length = 212 := by decide
private def negBs020 : List (BitVec 8) := slice_atom_bytes% negAtom 32 60
private theorem negBs020_eq : negBs020 = (negAtom.bytes.drop 32).take 60 := by decide
private theorem toMontAtom_len : toMontAtom.bytes.length = 684 := by decide
private def toMontBs128 : List (BitVec 8) := slice_atom_bytes% toMontAtom 296 368
private theorem toMontBs128_eq : toMontBs128 = (toMontAtom.bytes.drop 296).take 368 := by decide

/-! ## 2. `<EdwardsPoint as Neg>::neg` (`edwards_neg_ctx_ok`, `edwards_neg_atom_ok`) -/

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
private theorem zip2d_sub (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) = ((a1 - b1) ++ (a0 - b0)) :=
  zipSimdLanes_sub_2d_append a1 a0 b1 b0
private theorem rv0 (rb : MachineRegs) : rb.readVReg128 0#5 = rb.simd.v0 := rfl
private theorem rv1 (rb : MachineRegs) : rb.readVReg128 1#5 = rb.simd.v1 := rfl
private theorem rv2 (rb : MachineRegs) : rb.readVReg128 2#5 = rb.simd.v2 := rfl
private theorem rv3 (rb : MachineRegs) : rb.readVReg128 3#5 = rb.simd.v3 := rfl
private theorem rv4 (rb : MachineRegs) : rb.readVReg128 4#5 = rb.simd.v4 := rfl
private theorem rv5 (rb : MachineRegs) : rb.readVReg128 5#5 = rb.simd.v5 := rfl
private theorem rv16 (rb : MachineRegs) : rb.readVReg128 16#5 = rb.simd.v16 := rfl
private theorem wv3 (rb : MachineRegs) (v : BitVec 128) : rb.writeVReg128 3#5 v = { rb with simd := { rb.simd with v3 := v } } := rfl
private theorem wv4 (rb : MachineRegs) (v : BitVec 128) : rb.writeVReg128 4#5 v = { rb with simd := { rb.simd with v4 := v } } := rfl
private theorem wv5 (rb : MachineRegs) (v : BitVec 128) : rb.writeVReg128 5#5 v = { rb with simd := { rb.simd with v5 := v } } := rfl
private theorem wv16 (rb : MachineRegs) (v : BitVec 128) : rb.writeVReg128 16#5 v = { rb with simd := { rb.simd with v16 := v } } := rfl

private theorem fe51Bytes_ptsToU128_mid (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
       ptsToU64 (ptr + 16#64) dq fe.l2 ∗
       ptsToU128 (ptr + 24#64) dq (fe.l4 ++ fe.l3)) := by
  rw [ptsTo_fe51Bytes_eq, ptsToU128_pair64 ptr, ptsToU128_pair64 (ptr + 24#64)]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

private theorem edwards_neg_split_out (p : BitVec 64) :
    ptsToUninit p 160 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 16 ∗
       ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗
       ptsToUninit (p + 80#64) 32 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 32) := by
  have u := @Carbon.ptsToUninit_add
  rw [u (addr := p) (m := 128) (n := 32) (by decide),
      u (addr := p) (m := 112) (n := 16) (by decide),
      u (addr := p) (m := 80) (n := 32) (by decide),
      u (addr := p) (m := 72) (n := 8) (by decide),
      u (addr := p) (m := 56) (n := 16) (by decide),
      u (addr := p) (m := 40) (n := 16) (by decide),
      u (addr := p) (m := 24) (n := 16) (by decide),
      u (addr := p) (m := 8) (n := 16) (by decide)]
  simp only [Carbon.sepConj_assoc]

private theorem edwards_neg_pack_out (outPtr : BitVec 64) (pt : Ed51Point) :
    (ptsToU64 outPtr .full (fe51Neg pt.X).l0 ∗
     ptsToU128 (outPtr + 8#64) .full ((fe51Neg pt.X).l2 ++ (fe51Neg pt.X).l1) ∗
     ptsToU128 (outPtr + 24#64) .full ((fe51Neg pt.X).l4 ++ (fe51Neg pt.X).l3) ∗
     ptsToU128 (outPtr + 40#64) .full (pt.Y.l1 ++ pt.Y.l0) ∗
     ptsToU128 (outPtr + 56#64) .full (pt.Y.l3 ++ pt.Y.l2) ∗
     ptsToU64 (outPtr + 72#64) .full pt.Y.l4 ∗
     ptsToU128 (outPtr + 80#64) .full (pt.Z.l1 ++ pt.Z.l0) ∗
     ptsToU128 (outPtr + 96#64) .full (pt.Z.l3 ++ pt.Z.l2) ∗
     ptsToU64 (outPtr + 112#64) .full pt.Z.l4 ∗
     ptsToU64 (outPtr + 120#64) .full (fe51Neg pt.T).l0 ∗
     ptsToU128 (outPtr + 128#64) .full ((fe51Neg pt.T).l2 ++ (fe51Neg pt.T).l1) ∗
     ptsToU128 (outPtr + 144#64) .full ((fe51Neg pt.T).l4 ++ (fe51Neg pt.T).l3)) =
    ptsTo outPtr .full (ed51Bytes ⟨fe51Neg pt.X, pt.Y, pt.Z, fe51Neg pt.T⟩) := by
  rw [ptsTo_ed51Bytes_eq]
  dsimp only [ed51PtsTo]
  rw [fe51Bytes_ptsToU128_hi outPtr .full (fe51Neg pt.X),
      fe51Bytes_ptsToU128_eq (outPtr + 40#64) .full pt.Y,
      fe51Bytes_ptsToU128_eq (outPtr + 80#64) .full pt.Z,
      fe51Bytes_ptsToU128_hi (outPtr + 120#64) .full (fe51Neg pt.T)]
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod, Carbon.sepConj_assoc]

private theorem edwards_neg_pack_self (selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) :
    (ptsToU64 selfPtr dqSelf pt.X.l0 ∗
     ptsToU128 (selfPtr + 8#64) dqSelf (pt.X.l2 ++ pt.X.l1) ∗
     ptsToU128 (selfPtr + 24#64) dqSelf (pt.X.l4 ++ pt.X.l3) ∗
     ptsToU128 (selfPtr + 40#64) dqSelf (pt.Y.l1 ++ pt.Y.l0) ∗
     ptsToU128 (selfPtr + 56#64) dqSelf (pt.Y.l3 ++ pt.Y.l2) ∗
     ptsToU64 (selfPtr + 72#64) dqSelf pt.Y.l4 ∗
     ptsToU128 (selfPtr + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
     ptsToU128 (selfPtr + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
     ptsToU64 (selfPtr + 112#64) dqSelf pt.Z.l4 ∗
     ptsToU128 (selfPtr + 120#64) dqSelf (pt.T.l1 ++ pt.T.l0) ∗
     ptsToU64 (selfPtr + 136#64) dqSelf pt.T.l2 ∗
     ptsToU128 (selfPtr + 144#64) dqSelf (pt.T.l4 ++ pt.T.l3)) =
    ptsTo selfPtr dqSelf (ed51Bytes pt) := by
  rw [ptsTo_ed51Bytes_eq]
  dsimp only [ed51PtsTo]
  rw [fe51Bytes_ptsToU128_hi selfPtr dqSelf pt.X,
      fe51Bytes_ptsToU128_eq (selfPtr + 40#64) dqSelf pt.Y,
      fe51Bytes_ptsToU128_eq (selfPtr + 80#64) dqSelf pt.Z,
      fe51Bytes_ptsToU128_mid (selfPtr + 120#64) dqSelf pt.T]
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod, Carbon.sepConj_assoc]

private structure NegRegs09c (rb rbCur : MachineRegs) (outPtr selfPtr : BitVec 64)
    (pt : Ed51Point) : Prop where
  hx0 : rbCur.x0 = selfPtr
  hx8 : rbCur.x8 = outPtr
  hx9 : rbCur.x9 =
    ((bias16_0 - pt.X.l0) &&& 2251799813685247#64) +
      BitVec.zeroExtend 64 (BitVec.truncate 32 ((bias16_k - pt.X.l4) >>> 51)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 19#64)
  hx10 : rbCur.x10 = pt.Y.l4
  hx11 : rbCur.x11 = bias16_k - pt.T.l4
  hx12 : rbCur.x12 = BitVec.zeroExtend 64 (BitVec.truncate 32 19#64)
  hx30 : rbCur.x30 = rb.x30
  hv0 : rbCur.simd.v0 = (bias16_k - pt.T.l3) ++ (bias16_k - pt.T.l2)
  hv1 : rbCur.simd.v1 = (bias16_k - pt.T.l1) ++ (bias16_0 - pt.T.l0)
  hv2 : rbCur.simd.v2 = (bias16_k - pt.X.l3) ++ (bias16_k - pt.X.l2)
  hv3 : rbCur.simd.v3 =
    (((bias16_k - pt.X.l4) &&& mask51) + ((bias16_k - pt.X.l3) >>> 51)) ++
      (((bias16_k - pt.X.l3) &&& mask51) + ((bias16_k - pt.X.l2) >>> 51))
  hv4 : rbCur.simd.v4 = ((bias16_k - pt.T.l2) &&& mask51) ++ ((bias16_k - pt.T.l1) &&& mask51)
  hv5 : rbCur.simd.v5 = ((bias16_k - pt.T.l4) &&& mask51) ++ ((bias16_k - pt.T.l3) &&& mask51)
  hv6 : rbCur.simd.v6 = pt.Z.l3 ++ pt.Z.l2
  hv7 : rbCur.simd.v7 = mask51 ++ mask51
  hv16 : rbCur.simd.v16 =
    (((bias16_k - pt.X.l2) &&& mask51) + ((bias16_k - pt.X.l1) >>> 51)) ++
      (((bias16_k - pt.X.l1) &&& mask51) + ((bias16_0 - pt.X.l0) >>> 51))
  hv17 : rbCur.simd.v17 = bias16_k ++ bias16_0
  hv18 : rbCur.simd.v18 = (bias16_k - pt.T.l4) ++ (bias16_k - pt.T.l3)
  hcsp : CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rbCur

private structure NegRegs084 (rb rbCur : MachineRegs) (outPtr selfPtr : BitVec 64)
    (pt : Ed51Point) : Prop where
  hx0 : rbCur.x0 = selfPtr
  hx8 : rbCur.x8 = outPtr
  hx9 : rbCur.x9 = (bias16_k - pt.X.l4) >>> 51
  hx10 : rbCur.x10 = (bias16_0 - pt.X.l0) &&& 2251799813685247#64
  hx11 : rbCur.x11 = bias16_k - pt.T.l4
  hx12 : rbCur.x12 = BitVec.zeroExtend 64 (BitVec.truncate 32 19#64)
  hx30 : rbCur.x30 = rb.x30
  hv0 : rbCur.simd.v0 = (bias16_k - pt.T.l2) ++ (bias16_k - pt.T.l1)
  hv1 : rbCur.simd.v1 = (bias16_k - pt.T.l1) ++ (bias16_0 - pt.T.l0)
  hv2 : rbCur.simd.v2 = (bias16_k - pt.X.l3) ++ (bias16_k - pt.X.l2)
  hv3 : rbCur.simd.v3 = ((bias16_k - pt.X.l4) &&& mask51) ++ ((bias16_k - pt.X.l3) &&& mask51)
  hv4 : rbCur.simd.v4 = (bias16_k - pt.X.l1) ++ (bias16_0 - pt.X.l0)
  hv5 : rbCur.simd.v5 = ((bias16_k - pt.T.l4) &&& mask51) ++ ((bias16_k - pt.T.l3) &&& mask51)
  hv6 : rbCur.simd.v6 = pt.Z.l3 ++ pt.Z.l2
  hv7 : rbCur.simd.v7 = mask51 ++ mask51
  hv16 : rbCur.simd.v16 = ((bias16_k - pt.X.l2) &&& mask51) ++ ((bias16_k - pt.X.l1) &&& mask51)
  hv17 : rbCur.simd.v17 = bias16_k ++ bias16_0
  hv18 : rbCur.simd.v18 = (bias16_k - pt.T.l4) ++ (bias16_k - pt.T.l3)
  hcsp : CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rbCur

set_option maxHeartbeats 400000 in
private theorem edwards_neg_from_09c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (rb rbCur : MachineRegs)
    (_hsp : rb.sp.toNat % 16 = 0)
    (_hro_al : (pl.atomAddr cst16_off9b0Atom.id).toNat % 16 = 0)
    (_hro_bnd : (pl.atomAddr cst16_off9b0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hV : Ed51Valid pt P)
    (_hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (_hself_bnd : selfPtr.toNat + 160 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded negAtom pl)
    (hregs : NegRegs09c rb rbCur outPtr selfPtr pt)
    {P_cur : SepProp}
    (hp : P_cur ⊢
      ctx ∗
      regsOwn rbCur ∗
      ptsToU64 (selfPtr + 72#64) dqSelf pt.Y.l4 ∗
      ptsTo (outPtr + 80#64) .full
        (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0) ++ Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
      ptsToU128 (selfPtr + 120#64) dqSelf (pt.T.l1 ++ pt.T.l0) ∗
      ptsToU64 (selfPtr + 136#64) dqSelf pt.T.l2 ∗
      ptsToU128 (selfPtr + 144#64) dqSelf (pt.T.l4 ++ pt.T.l3) ∗
      ptsToU128 (selfPtr + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
      ptsToU128 (selfPtr + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
      ptsTo (outPtr + 40#64) .full (Arm64.leBytes128 (pt.Y.l1 ++ pt.Y.l0)) ∗
      ptsTo (outPtr + 56#64) .full (Arm64.leBytes128 (pt.Y.l3 ++ pt.Y.l2)) ∗
      ptsToU128 (selfPtr + 8#64) dqSelf (pt.X.l2 ++ pt.X.l1) ∗
      ptsToU64 selfPtr dqSelf pt.X.l0 ∗
      ptsToU128 (selfPtr + 24#64) dqSelf (pt.X.l4 ++ pt.X.l3) ∗
      ptsToU128 (selfPtr + 40#64) dqSelf (pt.Y.l1 ++ pt.Y.l0) ∗
      ptsToU128 (pl.atomAddr cst16_off9b0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      ptsToU128 (selfPtr + 56#64) dqSelf (pt.Y.l3 ++ pt.Y.l2) ∗
      StackBelow rb.sp 0 ∗
      ptsToUninit outPtr 8 ∗
      ptsToUninit (outPtr + 8#64) 16 ∗
      ptsToUninit (outPtr + 24#64) 16 ∗
      ptsToUninit (outPtr + 72#64) 8 ∗
      ptsToUninit (outPtr + 112#64) 16 ∗
      ptsToUninit (outPtr + 128#64) 32 ∗
      ptsToU64 (selfPtr + 112#64) dqSelf pt.Z.l4) :
    Reaches onExit (pl.atomAddr negAtom.id + BitVec.ofNat 64 (152 + 4)) P_cur
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 0 ∗
          (sepExists fun out => ⌜Ed51Valid out (edNeg P)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  refine Reaches.mono_pre hp ?_
  rcases hregs with ⟨hx0, hx8, hx9, hx10, hx11, hx12, hx30,
    hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv16, hv17, hv18, hcsp⟩
  rcases rbCur with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
    x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  rcases simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hx0 hx8 hx9 hx10 hx11 hx12 hx30 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18
  subst x0 x8 x9 x10 x11 x12 x30 v0 v1 v2 v3 v4 v5 v6 v7 v16 v17 v18
  have hsp_eq : sp = rb.sp := hcsp.sp_eq
  subst sp
  sym_block to 0x0a4
  apply step_usra_2d_51 (off := 0x0a4) (rn := 1#5) (rd := 4#5) hcode
  (try set_option linter.unusedSimpArgs false in simp only [rv1, rv4, wv4, extractLsb_hi64, extractLsb_lo64])
  (conv in (regsOwn _) => dsimp only)
  sym_block to 0x0b0
  (try set_option linter.unusedSimpArgs false in simp only [truncate64_append])
  apply step_usra_2d_51 (off := 0x0b0) (rn := 0#5) (rd := 5#5) hcode
  (try set_option linter.unusedSimpArgs false in simp only [rv0, rv5, wv5, extractLsb_hi64, extractLsb_lo64])
  (conv in (regsOwn _) => dsimp only)
  sym_block
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  have hbk_lit : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
  (set_option linter.unusedSimpArgs false in simp only [hm51_lit, hbk_lit, zext64_trunc32_19, umaddl_ushr51_19,
    ptsTo_pair64_eq, ptsTo_pair128_eq, fold_u64, fold_u128, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  have houtEd := edwards_neg_pack_out outPtr pt
  dsimp only [fe51Neg, fe51WeakReduce] at houtEd
  have hselfEd := edwards_neg_pack_self selfPtr dqSelf pt
  sep_rw [houtEd, hselfEd]
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗
      sepExists fun rb' =>
        ⌜CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rb'⌝ ∗
        regsOwn rb' ∗
        StackBelow rb.sp 0 ∗
        ptsTo outPtr .full (ed51Bytes ⟨fe51Neg pt.X, pt.Y, pt.Z, fe51Neg pt.T⟩) ∗
        ptsTo selfPtr dqSelf (ed51Bytes pt))
    ?_ ?_
  · intro pc'
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Carbon.sepConj_mono_left _ ?_
    exact Entails.trans
      (Carbon.pure_sepConj_intro_left (ed51Valid_neg hV) Entails.rfl)
      (Carbon.sepExists_intro (fun q => ⌜Ed51Valid q (edNeg P)⌝ ∗ ptsTo outPtr .full (ed51Bytes q))
        ⟨fe51Neg pt.X, pt.Y, pt.Z, fe51Neg pt.T⟩)
  · sym_ret

set_option maxHeartbeats 400000 in
private theorem edwards_neg_from_084 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (rb rbCur : MachineRegs)
    (_hsp : rb.sp.toNat % 16 = 0)
    (_hro_al : (pl.atomAddr cst16_off9b0Atom.id).toNat % 16 = 0)
    (_hro_bnd : (pl.atomAddr cst16_off9b0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hV : Ed51Valid pt P)
    (_hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (_hself_bnd : selfPtr.toNat + 160 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded negAtom pl)
    (hregs : NegRegs084 rb rbCur outPtr selfPtr pt)
    {P_cur : SepProp}
    (hp : P_cur ⊢
      ctx ∗
      regsOwn rbCur ∗
      ptsTo (outPtr + 80#64) .full
        (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0) ++ Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
      ptsToU128 (selfPtr + 120#64) dqSelf (pt.T.l1 ++ pt.T.l0) ∗
      ptsToU64 (selfPtr + 136#64) dqSelf pt.T.l2 ∗
      ptsToU128 (selfPtr + 144#64) dqSelf (pt.T.l4 ++ pt.T.l3) ∗
      ptsToU128 (selfPtr + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
      ptsToU128 (selfPtr + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
      ptsTo (outPtr + 40#64) .full (Arm64.leBytes128 (pt.Y.l1 ++ pt.Y.l0)) ∗
      ptsTo (outPtr + 56#64) .full (Arm64.leBytes128 (pt.Y.l3 ++ pt.Y.l2)) ∗
      ptsToU128 (selfPtr + 8#64) dqSelf (pt.X.l2 ++ pt.X.l1) ∗
      ptsToU64 selfPtr dqSelf pt.X.l0 ∗
      ptsToU128 (selfPtr + 24#64) dqSelf (pt.X.l4 ++ pt.X.l3) ∗
      ptsToU128 (selfPtr + 40#64) dqSelf (pt.Y.l1 ++ pt.Y.l0) ∗
      ptsToU128 (pl.atomAddr cst16_off9b0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      ptsToU128 (selfPtr + 56#64) dqSelf (pt.Y.l3 ++ pt.Y.l2) ∗
      StackBelow rb.sp 0 ∗
      ptsToUninit outPtr 8 ∗
      ptsToUninit (outPtr + 8#64) 16 ∗
      ptsToUninit (outPtr + 24#64) 16 ∗
      ptsToUninit (outPtr + 72#64) 8 ∗
      ptsToUninit (outPtr + 112#64) 16 ∗
      ptsToUninit (outPtr + 128#64) 32 ∗
      ptsToU64 (selfPtr + 72#64) dqSelf pt.Y.l4 ∗
      ptsToU64 (selfPtr + 112#64) dqSelf pt.Z.l4) :
    Reaches onExit (pl.atomAddr negAtom.id + 132#64) P_cur
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 0 ∗
          (sepExists fun out => ⌜Ed51Valid out (edNeg P)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  refine Reaches.mono_pre hp ?_
  rcases hregs with ⟨hx0, hx8, hx9, hx10, hx11, hx12, hx30,
    hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv16, hv17, hv18, hcsp⟩
  rcases rbCur with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
    x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  rcases simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hx0 hx8 hx9 hx10 hx11 hx12 hx30 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18
  subst x0 x8 x9 x10 x11 x12 x30 v0 v1 v2 v3 v4 v5 v6 v7 v16 v17 v18
  have hsp_eq : sp = rb.sp := hcsp.sp_eq
  subst sp
  apply step_usra_2d_51 (off := 0x084) (rn := 4#5) (rd := 16#5) hcode
  (set_option linter.unusedSimpArgs false in simp only [rv4, rv16, wv16, extractLsb_hi64, extractLsb_lo64])
  (conv in (regsOwn _) => dsimp only)
  sym_block to 0x098
  (try set_option linter.unusedSimpArgs false in simp only [dup2d_bk, dup2d_m51,
    zip2d_sub, zipSimdLanes_sub_2d_append, and128_append,
    ext128_8_of_lanes, ext128_8_of_lanes256, extractLsb_hi64, extractLsb_lo64])
  apply step_usra_2d_51 (off := 0x098) (rn := 2#5) (rd := 3#5) hcode
  (try set_option linter.unusedSimpArgs false in simp only [rv2, rv3, wv3, extractLsb_hi64, extractLsb_lo64])
  (conv in (regsOwn _) => dsimp only)
  let_regs rb09c
  (conv in (regsOwn _) => change regsOwn rb09c)
  refine edwards_neg_from_09c outPtr selfPtr dqSelf pt P rb rb09c _hsp _hro_al _hro_bnd hV
    _hout_bnd _hself_bnd hcode ?_ Entails.rfl
  cases hcsp
  dsimp only [rb09c] at *
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  constructor <;> assumption

private structure NegRegs05c (rb rbCur : MachineRegs) (outPtr selfPtr : BitVec 64)
    (pt : Ed51Point) : Prop where
  hx0 : rbCur.x0 = selfPtr
  hx8 : rbCur.x8 = outPtr
  hx9 : rbCur.x9 = bias16_k - pt.X.l4
  hx10 : rbCur.x10 = bias16_0 - pt.X.l0
  hx11 : rbCur.x11 = 2251799813685247#64
  hx12 : rbCur.x12 = BitVec.zeroExtend 64 (BitVec.truncate 32 19#64)
  hx30 : rbCur.x30 = rb.x30
  hv0 : rbCur.simd.v0 = (bias16_k - pt.T.l2) ++ (bias16_k - pt.T.l1)
  hv1 : rbCur.simd.v1 = pt.T.l2 ++ pt.T.l1
  hv2 : rbCur.simd.v2 = (bias16_k - pt.X.l2) ++ (bias16_k - pt.X.l1)
  hv3 : rbCur.simd.v3 = (bias16_k - pt.X.l4) ++ (bias16_k - pt.X.l3)
  hv4 : rbCur.simd.v4 = (bias16_k - pt.X.l1) ++ (bias16_0 - pt.X.l0)
  hv5 : rbCur.simd.v5 = pt.Z.l1 ++ pt.Z.l0
  hv6 : rbCur.simd.v6 = pt.Z.l3 ++ pt.Z.l2
  hv7 : rbCur.simd.v7 = mask51 ++ mask51
  hv16 : rbCur.simd.v16 = pt.X.l1 ++ pt.X.l0
  hv17 : rbCur.simd.v17 = bias16_k ++ bias16_0
  hv18 : rbCur.simd.v18 = (bias16_k - pt.T.l4) ++ (bias16_k - pt.T.l3)
  hcsp : CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rbCur

set_option maxHeartbeats 400000 in
private theorem edwards_neg_from_05c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (rb rbCur : MachineRegs)
    (_hsp : rb.sp.toNat % 16 = 0)
    (_hro_al : (pl.atomAddr cst16_off9b0Atom.id).toNat % 16 = 0)
    (_hro_bnd : (pl.atomAddr cst16_off9b0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hV : Ed51Valid pt P)
    (_hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (_hself_bnd : selfPtr.toNat + 160 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded negAtom pl)
    (hregs : NegRegs05c rb rbCur outPtr selfPtr pt)
    {P_cur : SepProp}
    (hp : P_cur ⊢
      ptsToU128 (selfPtr + 120#64) dqSelf (pt.T.l1 ++ pt.T.l0) ∗
      ptsToU64 (selfPtr + 136#64) dqSelf pt.T.l2 ∗
      ptsToU128 (selfPtr + 144#64) dqSelf (pt.T.l4 ++ pt.T.l3) ∗
      ctx ∗
      regsOwn rbCur ∗
      ptsToU128 (selfPtr + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
      ptsToU128 (selfPtr + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
      ptsTo (outPtr + 40#64) .full (Arm64.leBytes128 (pt.Y.l1 ++ pt.Y.l0)) ∗
      ptsTo (outPtr + 56#64) .full (Arm64.leBytes128 (pt.Y.l3 ++ pt.Y.l2)) ∗
      ptsToU128 (selfPtr + 8#64) dqSelf (pt.X.l2 ++ pt.X.l1) ∗
      ptsToU64 selfPtr dqSelf pt.X.l0 ∗
      ptsToU128 (selfPtr + 24#64) dqSelf (pt.X.l4 ++ pt.X.l3) ∗
      ptsToU128 (selfPtr + 40#64) dqSelf (pt.Y.l1 ++ pt.Y.l0) ∗
      ptsToU128 (pl.atomAddr cst16_off9b0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      ptsToU128 (selfPtr + 56#64) dqSelf (pt.Y.l3 ++ pt.Y.l2) ∗
      StackBelow rb.sp 0 ∗
      ptsToUninit outPtr 8 ∗
      ptsToUninit (outPtr + 8#64) 16 ∗
      ptsToUninit (outPtr + 24#64) 16 ∗
      ptsToUninit (outPtr + 72#64) 8 ∗
      ptsToUninit (outPtr + 80#64) 32 ∗
      ptsToUninit (outPtr + 112#64) 16 ∗
      ptsToUninit (outPtr + 128#64) 32 ∗
      ptsToU64 (selfPtr + 72#64) dqSelf pt.Y.l4 ∗
      ptsToU64 (selfPtr + 112#64) dqSelf pt.Z.l4) :
    Reaches onExit (pl.atomAddr negAtom.id + 92#64) P_cur
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 0 ∗
          (sepExists fun out => ⌜Ed51Valid out (edNeg P)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  refine Reaches.mono_pre hp ?_
  rcases hregs with ⟨hx0, hx8, hx9, hx10, hx11, hx12, hx30,
    hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv16, hv17, hv18, hcsp⟩
  rcases rbCur with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
    x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  rcases simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hx0 hx8 hx9 hx10 hx11 hx12 hx30 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18
  subst x0 x8 x9 x10 x11 x12 x30 v0 v1 v2 v3 v4 v5 v6 v7 v16 v17 v18
  have hsp_eq : sp = rb.sp := hcsp.sp_eq
  subst sp
  sym_block to 0x084
  (set_option linter.unusedSimpArgs false in simp only [dup2d_bk, dup2d_m51,
    dup2d_eq_append, zip2d_sub, zipSimdLanes_sub_2d_append, and128_append,
    ext128_8_of_lanes, ext128_8_of_lanes256, extractLsb_hi64, extractLsb_lo64,
    truncate64_append, getSimdLane_64_1_append])
  let_regs rb084
  (conv in (regsOwn _) => change regsOwn rb084)
  refine edwards_neg_from_084 outPtr selfPtr dqSelf pt P rb rb084 _hsp _hro_al _hro_bnd hV
    _hout_bnd _hself_bnd hcode ?_ Entails.rfl
  cases hcsp
  dsimp only [rb084] at *
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  constructor <;> assumption

private def NegRegs020 (rb rbCur : MachineRegs) (outPtr selfPtr : BitVec 64)
    (pt : Ed51Point) : Prop :=
  rbCur.x0 = selfPtr ∧
  rbCur.x8 = outPtr ∧
  rbCur.x9 = 36028797018963952#64 ∧
  rbCur.x30 = rb.x30 ∧
  rbCur.simd.v0 = (mapSimdLanes true 64 0#128 fun _ => 36028797018963952#128) ∧
  rbCur.simd.v1 = pt.Y.l1 ++ pt.Y.l0 ∧
  rbCur.simd.v3 = pt.X.l4 ++ pt.X.l3 ∧
  rbCur.simd.v4 = pt.Y.l3 ++ pt.Y.l2 ∧
  rbCur.simd.v16 = pt.X.l1 ++ pt.X.l0 ∧
  rbCur.simd.v17 = bias16_k ++ bias16_0 ∧
  CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rbCur

private theorem NegRegs020.eq_update {rb rbCur : MachineRegs} {outPtr selfPtr : BitVec 64}
    {pt : Ed51Point} (hregs : NegRegs020 rb rbCur outPtr selfPtr pt) :
    rbCur = { rbCur with
      x0 := selfPtr, x8 := outPtr, x9 := 36028797018963952#64, x30 := rb.x30, sp := rb.sp,
      simd := { rbCur.simd with
        v0 := mapSimdLanes true 64 0#128 fun _ => 36028797018963952#128,
        v1 := pt.Y.l1 ++ pt.Y.l0,
        v3 := pt.X.l4 ++ pt.X.l3,
        v4 := pt.Y.l3 ++ pt.Y.l2,
        v16 := pt.X.l1 ++ pt.X.l0,
        v17 := bias16_k ++ bias16_0 } } := by
  rcases hregs with ⟨hx0, hx8, hx9, hx30, hv0, hv1, hv3, hv4, hv16, hv17, hcsp⟩
  have hsp_eq : rbCur.sp = rb.sp := hcsp.sp_eq
  rcases rbCur with ⟨x0, _, _, _, _, _, _, _, x8, x9, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x30, sp, _, _, simd⟩
  rcases simd with ⟨v0, v1, _, v3, v4, _, _, _, _, _, _, _, _, _, _, _, v16, v17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx0 hx8 hx9 hx30 hsp_eq hv0 hv1 hv3 hv4 hv16 hv17
  subst x0 x8 x9 x30 sp v0 v1 v3 v4 v16 v17
  rfl

private theorem negBs020_loaded (pl : LinkPlacement) :
    CodeAtomLoaded negAtom pl ⊢
      CodeAtomLoaded (SqrtRatioSubslice.subAtom 11 negBs020)
        (SqrtRatioSubslice.shiftPl pl (pl.atomAddr negAtom.id + BitVec.ofNat 64 32)) :=
  SqrtRatioSubslice.codeAtomLoaded_subslice_noRelocs negAtom_len negBs020_eq

private theorem csp_mk {rb0 rb : MachineRegs} {sp : BitVec 64}
    (h : CalleeSavedPreserved rb0 rb) (hsp : sp = rb0.sp)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x30 : BitVec 64}
    {pst : Arm64.PState} {fp : BitVec 32}
    {v0 v1 v2 v3 v4 v5 v6 v7 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128} :
    CalleeSavedPreserved rb0
      (Carbon.MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
        x16 x17 x18 rb.x19 rb.x20 rb.x21 rb.x22 rb.x23 rb.x24 rb.x25 rb.x26 rb.x27 rb.x28
        rb.x29 x30 sp pst fp
        (Carbon.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7
          rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11
          rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
          v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)) := by
  rcases h with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  exact ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩

set_option maxHeartbeats 400000 in
private theorem edwards_neg_from_020 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (rb rbCur : MachineRegs)
    (_hsp : rb.sp.toNat % 16 = 0)
    (_hro_al : (pl.atomAddr cst16_off9b0Atom.id).toNat % 16 = 0)
    (_hro_bnd : (pl.atomAddr cst16_off9b0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hV : Ed51Valid pt P)
    (_hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (_hself_bnd : selfPtr.toNat + 160 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded negAtom pl)
    (hregs : NegRegs020 rb rbCur outPtr selfPtr pt)
    {P_cur : SepProp}
    (hp : P_cur ⊢
      ptsToU64 selfPtr dqSelf pt.X.l0 ∗
      ptsToU128 (selfPtr + 8#64) dqSelf (pt.X.l2 ++ pt.X.l1) ∗
      ptsToU128 (selfPtr + 24#64) dqSelf (pt.X.l4 ++ pt.X.l3) ∗
      ctx ∗
      regsOwn rbCur ∗
      ptsToU128 (selfPtr + 40#64) dqSelf (pt.Y.l1 ++ pt.Y.l0) ∗
      ptsToU128 (pl.atomAddr cst16_off9b0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
      ptsToU128 (selfPtr + 56#64) dqSelf (pt.Y.l3 ++ pt.Y.l2) ∗
      StackBelow rb.sp 0 ∗
      ptsToUninit outPtr 8 ∗
      ptsToUninit (outPtr + 8#64) 16 ∗
      ptsToUninit (outPtr + 24#64) 16 ∗
      ptsToUninit (outPtr + 40#64) 16 ∗
      ptsToUninit (outPtr + 56#64) 16 ∗
      ptsToUninit (outPtr + 72#64) 8 ∗
      ptsToUninit (outPtr + 80#64) 32 ∗
      ptsToUninit (outPtr + 112#64) 16 ∗
      ptsToUninit (outPtr + 128#64) 32 ∗
      ptsToU64 (selfPtr + 72#64) dqSelf pt.Y.l4 ∗
      ptsToU128 (selfPtr + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
      ptsToU128 (selfPtr + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
      ptsToU64 (selfPtr + 112#64) dqSelf pt.Z.l4 ∗
      ptsToU64 (selfPtr + 120#64) dqSelf pt.T.l0 ∗
      ptsToU128 (selfPtr + 128#64) dqSelf (pt.T.l2 ++ pt.T.l1) ∗
      ptsToU128 (selfPtr + 144#64) dqSelf (pt.T.l4 ++ pt.T.l3)) :
    Reaches onExit (pl.atomAddr negAtom.id + BitVec.ofNat 64 32) P_cur
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 0 ∗
          (sepExists fun out => ⌜Ed51Valid out (edNeg P)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  refine Reaches.mono_pre hp ?_
  have hcsp : CalleeSavedPreserved { rb with x8 := outPtr, x0 := selfPtr } rbCur :=
    hregs.2.2.2.2.2.2.2.2.2.2
  rw [NegRegs020.eq_update hregs]
  have hseg : ctx ⊢
      CodeAtomLoaded (SqrtRatioSubslice.subAtom 11 negBs020)
        (SqrtRatioSubslice.shiftPl pl (pl.atomAddr negAtom.id + BitVec.ofNat 64 32)) :=
    Entails.trans hcode (negBs020_loaded pl)
  have hpc020 :
      (SqrtRatioSubslice.shiftPl pl (pl.atomAddr negAtom.id + BitVec.ofNat 64 32)).atomAddr
        (SqrtRatioSubslice.subAtom 11 negBs020).id =
      pl.atomAddr negAtom.id + BitVec.ofNat 64 32 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] using
      shiftPl_pc_end pl (pl.atomAddr negAtom.id) 11 32 0 negBs020
  rw [← hpc020]
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  have hswapT :
      (ptsToU64 (selfPtr + 120#64) dqSelf pt.T.l0 ∗
       ptsToU128 (selfPtr + 128#64) dqSelf (pt.T.l2 ++ pt.T.l1) ∗
       ptsToU128 (selfPtr + 144#64) dqSelf (pt.T.l4 ++ pt.T.l3)) =
      (ptsToU128 (selfPtr + 120#64) dqSelf (pt.T.l1 ++ pt.T.l0) ∗
       ptsToU64 (selfPtr + 136#64) dqSelf pt.T.l2 ∗
       ptsToU128 (selfPtr + 144#64) dqSelf (pt.T.l4 ++ pt.T.l3)) := by
    simpa only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] using
      (fe51Bytes_ptsToU128_hi (selfPtr + 120#64) dqSelf pt.T).symm.trans
        (fe51Bytes_ptsToU128_mid (selfPtr + 120#64) dqSelf pt.T)
  sep_rw [hswapT]
  (set_option linter.unusedSimpArgs false in simp only [dup2d_bk, dup2d_m51,
    dup2d_eq_append, zip2d_sub, zipSimdLanes_sub_2d_append, and128_append,
    extractLsb_hi64, extractLsb_lo64, truncate64_append, getSimdLane_64_1_append])
  let_regs rb05c
  (conv in (regsOwn _) => change regsOwn rb05c)
  refine edwards_neg_from_05c outPtr selfPtr dqSelf pt P rb rb05c _hsp _hro_al _hro_bnd hV
    _hout_bnd _hself_bnd hcode ?_ (by first | exact Entails.rfl | sep_perm)
  dsimp only [rb05c]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact csp_mk hcsp rfl

private theorem edwards_neg_unpack_pre (selfPtr outPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) :
    (ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)) =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 ∗ ptsToUninit (outPtr + 24#64) 16 ∗
       ptsToUninit (outPtr + 40#64) 16 ∗ ptsToUninit (outPtr + 56#64) 16 ∗ ptsToUninit (outPtr + 72#64) 8 ∗
       ptsToUninit (outPtr + 80#64) 32 ∗ ptsToUninit (outPtr + 112#64) 16 ∗ ptsToUninit (outPtr + 128#64) 32 ∗
       ptsToU128 selfPtr dqSelf (pt.X.l1 ++ pt.X.l0) ∗
       ptsToU64 (selfPtr + 16#64) dqSelf pt.X.l2 ∗
       ptsToU128 (selfPtr + 24#64) dqSelf (pt.X.l4 ++ pt.X.l3) ∗
       ptsToU128 (selfPtr + 40#64) dqSelf (pt.Y.l1 ++ pt.Y.l0) ∗
       ptsToU128 (selfPtr + 56#64) dqSelf (pt.Y.l3 ++ pt.Y.l2) ∗
       ptsToU64 (selfPtr + 72#64) dqSelf pt.Y.l4 ∗
       ptsToU128 (selfPtr + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
       ptsToU128 (selfPtr + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
       ptsToU64 (selfPtr + 112#64) dqSelf pt.Z.l4 ∗
       ptsToU64 (selfPtr + 120#64) dqSelf pt.T.l0 ∗
       ptsToU128 (selfPtr + 128#64) dqSelf (pt.T.l2 ++ pt.T.l1) ∗
       ptsToU128 (selfPtr + 144#64) dqSelf (pt.T.l4 ++ pt.T.l3)) := by
  rw [ptsTo_ed51Bytes_eq selfPtr dqSelf pt]
  dsimp only [ed51PtsTo]
  rw [fe51Bytes_ptsToU128_mid selfPtr dqSelf pt.X,
      fe51Bytes_ptsToU128_eq (selfPtr + 40#64) dqSelf pt.Y,
      fe51Bytes_ptsToU128_eq (selfPtr + 80#64) dqSelf pt.Z,
      fe51Bytes_ptsToU128_hi (selfPtr + 120#64) dqSelf pt.T,
      edwards_neg_split_out outPtr]
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod, Carbon.sepConj_assoc]

set_option maxHeartbeats 400000 in
theorem edwards_neg_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded negAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off9b0Atom pl) :
    AbiCallOk onExit (pl.atomAddr negAtom.id) ctx (edwardsNegSpec outPtr selfPtr dqSelf pt P) := by
  have hdup_ro :
      ctx ⊢ ctx ∗
        (⌜(pl.atomAddr cst16_off9b0Atom.id).toNat % 16 = 0 ∧
          (pl.atomAddr cst16_off9b0Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
         ptsToU128 (pl.atomAddr cst16_off9b0Atom.id) .discarded (bias16_k ++ bias16_0)) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans hro (roData_cst16_off9b0 pl)))
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [edwardsNegSpec]
  refine Reaches.mono_pre (sepConj_mono hdup_ro Entails.rfl) ?_
  sym_open_inv as ⟨_hro_al, _hro_bnd, hx8, hx0, hV, _hout_bnd, _hself_bnd⟩
  have hrb : rb = { rb with x8 := outPtr, x0 := selfPtr } := by
    cases rb; dsimp only at hx8 hx0; subst hx8 hx0; rfl
  rw [hrb]; dsimp only
  sep_rw [edwards_neg_unpack_pre selfPtr outPtr dqSelf pt]
  sym_block to 0x020
  have hswapX := (fe51Bytes_ptsToU128_mid selfPtr dqSelf pt.X).symm.trans
    (fe51Bytes_ptsToU128_hi selfPtr dqSelf pt.X)
  sep_rw [hswapX]
  let_regs rb020
  (conv in (regsOwn _) => change regsOwn rb020)
  refine edwards_neg_from_020 outPtr selfPtr dqSelf pt P rb rb020 _hsp _hro_al _hro_bnd hV
    _hout_bnd _hself_bnd hcode ?_ (by first | exact Entails.rfl | sep_perm)
  dsimp only [rb020]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  constructor <;> rfl

theorem edwards_neg_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) :
    AbiCallOk onExit (pl.atomAddr negAtom.id)
      (CodeAtomLoaded negAtom pl ∗ RODataAtomLoaded cst16_off9b0Atom pl)
      (edwardsNegSpec outPtr selfPtr dqSelf pt P) :=
  edwards_neg_ctx_ok outPtr selfPtr dqSelf pt P (by sep_frame) (by sep_frame)

theorem edwards_neg_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hsym : pl.symAddr edwardsNegSym = pl.atomAddr negAtom.id) :
    AbiCallOk onExit (pl.symAddr edwardsNegSym)
      (CodeAtomLoaded negAtom pl ∗ RODataAtomLoaded cst16_off9b0Atom pl)
      (edwardsNegSpec outPtr selfPtr dqSelf pt P) := by
  rw [hsym]; exact edwards_neg_atom_ok onExit pl outPtr selfPtr dqSelf pt P

/-! ## 3. `EdwardsPoint::to_montgomery` (`edwards_to_montgomery_ctx_ok`, `edwards_to_montgomery_atom_ok`) -/

private theorem toMont_fp_sub80 (sp' : BitVec 64) : (sp' + 304#64) - 80#64 = sp' + 224#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
private theorem toMont_fp_sub128 (sp' : BitVec 64) : (sp' + 304#64) - 128#64 = sp' + 176#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

set_option maxHeartbeats 800000 in
theorem edwards_to_montgomery_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded toMontAtom pl)
    (hven : ∀ off ∈ edwardsToMontgomeryCallOffsets, pl.veneerAt toMontAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.atomAddr toMontAtom.id) ctx
      (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) := by
  have hcall_p250 (dst src : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit (pl.callTarget toMontAtom.id 0xcc
          (.atom rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId 0))
        ctx (fe51Pow22501Spec dst src dqIn fe) := by
    have hv := hven 0xcc (by decide); unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; simp only [BitVec.add_zero]; exact hpow22501_ok dst src dqIn fe
  have hcall_p2k (dst src : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
      AbiCallOk onExit (pl.callTarget toMontAtom.id 0x104
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctx (fe51Pow2kSpec dst src dqIn fe k) := by
    have hv := hven 0x104 (by decide); unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hpow2k_ok dst src dqIn fe k
  have hcall_mul (off : Nat) (hm : off ∈ edwardsToMontgomeryCallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit (pl.callTarget toMontAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven off hm; unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hmul_ok dst pA pB dA dB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [edwardsToMontgomerySpec]
  sym_open_inv as ⟨hx8, hx0, hV, hout_bnd, hself_bnd⟩
  rcases hV.1 with ⟨_hXt, hYt, hZt, _hTt⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hsp
  subst x8 x0
  conv =>
    arg 3
    rw [ptsTo_ed51Bytes_eq selfPtr dqSelf pt]
    dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq (selfPtr + 40#64) dqSelf pt.Y,
        ptsTo_fe51Bytes_eq (selfPtr + 80#64) dqSelf pt.Z]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_stack_alloc 352
  have hslot_bnd (off sz : Nat) (hoff : off + sz ≤ 352) :
      (sp - 352#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
    have := sp.isLt
    have hle : 352#64 ≤ sp := by rw [BitVec.le_def]; change 352 ≤ sp.toNat; omega
    simp only [BitVec.toNat_add, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  stack_frame split (sp - 352#64)
    [8, 16, 16, 8, 16, 16, 8, 40, 16, 16, 8, 8, 32, 8, 8, 80, 16, 16, 16]
  sym_block to 0x0cc
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  have hb0_lit : (36028797018963664#64 : BitVec 64) = bias16_0 := rfl
  have hbk_lit : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
  have hsub_b0 (a b : BitVec 64) : (a - b) + bias16_0 = a + bias16_0 - b :=
    sub_add_eq_add_sub a b bias16_0
  have hsub_bk (a b : BitVec 64) : (a - b) + bias16_k = a + bias16_k - b :=
    sub_add_eq_add_sub a b bias16_k
  simp only [hm51_lit, hb0_lit, hbk_lit, hsub_b0, hsub_bk, zext64_trunc32_19, umaddl_ushr51_19,
    ptsTo_pair64_eq, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  let U := fe51Add pt.Y pt.Z
  let W := fe51Sub pt.Z pt.Y
  have hU_wide : Fe51Wide U := (fe51Add_wide_of_tight hYt hZt).1
  have hW_props := fe51Sub_props hZt.toWide hYt.toWide
  have hW_w := hW_props.1.toWide
  have hb224_80 := hslot_bnd 224 80 (by decide); have hb48_40 := hslot_bnd 48 40 (by decide)
  have hb224_40 := hslot_bnd 224 40 (by decide); have hb128_40 := hslot_bnd 128 40 (by decide)
  have hb88_40 := hslot_bnd 88 40 (by decide); have hb176_40 := hslot_bnd 176 40 (by decide)
  have hb8_40 := hslot_bnd 8 40 (by decide)
  have hU_fold := (ptsTo_fe51Bytes_eq (sp - 352#64 + 8#64) .full U).symm
  have hW_fold := (ptsTo_fe51Bytes_eq (sp - 352#64 + 48#64) .full W).symm
  dsimp only [U, W, fe51Add, fe51Sub, fe51WeakReduce, fe51PtsTo] at hU_fold hW_fold
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hU_fold hW_fold
  sep_rw [hU_fold, hW_fold]
  (conv in (regsOwn _) => rw [toMont_fp_sub80])
  sym_call (hcall_p250 (sp - 352#64 + 224#64) (sp - 352#64 + 48#64) .full W)
  sym_open_inv as ⟨t19, t3, ht19_t, ht3_t, ht19_fp, ht3_fp⟩
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_eq (sp - 352#64 + 224#64) .full t19,
        fe51Bytes_ptsToU128_eq (sp - 352#64 + 264#64) .full t3]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_block to 0x104
  simp only [ptsTo_pair128_eq, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have ht19_128 := (fe51Bytes_ptsToU128_eq (sp - 352#64 + 128#64) .full t19).symm
  have ht3_176 := (fe51Bytes_ptsToU128_eq (sp - 352#64 + 176#64) .full t3).symm
  have ht19_224 := (fe51Bytes_ptsToU128_eq (sp - 352#64 + 224#64) .full t19).symm
  have ht3_264 := (fe51Bytes_ptsToU128_eq (sp - 352#64 + 264#64) .full t3).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at ht19_128 ht3_176 ht19_224 ht3_264
  sep_rw [ht19_128, ht3_176, ht19_224, ht3_264]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp - 352#64 + 224#64) (fe51Bytes t19)]
  rw [Field51Base.length_fe51Bytes]
  have ht19_w := ht19_t.toWide
  (conv in (regsOwn _) => rw [toMont_fp_sub80])
  sym_call (hcall_p2k (sp - 352#64 + 224#64) (sp - 352#64 + 128#64) .full t19 5)
  sym_open_inv as ⟨t24, ht24_t, ht24_fp⟩
  have ht24_w := ht24_t.toWide
  have ht3_w := ht3_t.toWide
  sym_block to 0x114
  (conv in (regsOwn _) => rw [toMont_fp_sub80, toMont_fp_sub128])
  sym_call (hcall_mul 0x114 (by decide) (sp - 352#64 + 88#64) (sp - 352#64 + 224#64) (sp - 352#64 + 176#64)
    .full .full t24 t3)
  sym_open_inv as ⟨invW, hinvW_t, hinvW_fp⟩
  sep_rw [Carbon.ptsTo_uninit_of_full (sp - 352#64 + 224#64) (fe51Bytes t24)]
  rw [Field51Base.length_fe51Bytes]
  have hinvW_w := hinvW_t.toWide
  sym_block to 0x124
  (conv in (regsOwn _) => rw [toMont_fp_sub80])
  sym_call (hcall_mul 0x124 (by decide) (sp - 352#64 + 224#64) (sp - 352#64 + 8#64) (sp - 352#64 + 88#64)
    .full .full U invW)
  sym_open_inv as ⟨uOut, huOut_t, huOut_fp⟩
  obtain ⟨sp', hsp'⟩ : ∃ sp', sp - 352#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 352 ≤ _; omega)]
    change (sp.toNat - 352) % 16 = 0; omega
  rw [hsp']
  conv =>
    arg 3
    rw [ptsTo_fe51Bytes_eq (sp' + 224#64) .full uOut,
        ptsToUninit_32_split_dst outPtr]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  apply reaches_with_subslice (idx := 10) hcode toMontAtom_len toMontBs128_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  simp only [hm51_lit, zext64_trunc32_19, umaddl_ushr51_19,
    hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq, hwByte19_ubfx_sym_eq,
    hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  have hc0 := fold_fe51Chunk0_dst outPtr uOut
  have hc1 := fold_fe51Chunk1_dst outPtr uOut
  have hc2 := fold_fe51Chunk2_dst outPtr uOut
  have hc3 := fold_fe51Chunk3_dst outPtr uOut
  have h4 := ptsTo_four_fe51Chunks_dst outPtr uOut huOut_t.toWide
  dsimp only [fe51WeakReduce, fe51Quot] at hc0 hc1 hc2 hc3 h4
  sep_rw [hc0, hc1, hc2, hc3]
  sep_rw [h4]
  subst hsp'
  have hu_mont : fe51ToFp uOut = edToMontU P := by
    have hinv : fe51ToFp invW = fpInv (fe51ToFp W) :=
      inv_chain_eq (fe51ToFp W) _ _ _ _ ht19_fp ht3_fp ht24_fp hinvW_fp
    rw [huOut_fp, hinv, (fe51Add_wide_of_tight hYt hZt).2, hW_props.2]
    exact ed51Valid_to_montgomery hV
  rw [hu_mont]
  have hsY := (ptsTo_fe51Bytes_eq (selfPtr + 40#64) dqSelf pt.Y).symm
  have hsZ := (ptsTo_fe51Bytes_eq (selfPtr + 80#64) dqSelf pt.Z).symm
  dsimp only [fe51PtsTo] at hsY hsZ
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hsY hsZ
  sep_rw [hsY, hsZ]
  have hselfEd := (ptsTo_ed51Bytes_eq selfPtr dqSelf pt).symm
  dsimp only [ed51PtsTo] at hselfEd
  sep_rw [hselfEd]
  sym_block
  sep_rw [Carbon.ptsTo_uninit_of_full (sp - 352#64 + 8#64) (fe51Bytes U),
          Carbon.ptsTo_uninit_of_full (sp - 352#64 + 48#64) (fe51Bytes W),
          Carbon.ptsTo_uninit_of_full (sp - 352#64 + 88#64) (fe51Bytes invW),
          Carbon.ptsTo_uninit_of_full (sp - 352#64 + 128#64) (fe51Bytes t19),
          Carbon.ptsTo_uninit_of_full (sp - 352#64 + 176#64) (fe51Bytes t3),
          Carbon.ptsTo_uninit_of_full (sp - 352#64 + 264#64) (fe51Bytes t3)]
  simp only [Field51Base.length_fe51Bytes]
  stack_frame join (sp - 352#64)
  sym_stack_free
  sym_ret

theorem edwards_to_montgomery_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hven : ∀ off ∈ edwardsToMontgomeryCallOffsets, pl.veneerAt toMontAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe, AbiCallOk onExit (pl.atomAddr pow22501Atom.id)
      (CodeAtomLoaded pow22501Atom pl ∗ CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl)
      (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) (CodeAtomLoaded pow2kAtom pl) (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl) (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.atomAddr toMontAtom.id)
      (CodeAtomLoaded toMontAtom pl ∗ CodeAtomLoaded pow22501Atom pl ∗
        CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl)
      (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) :=
  edwards_to_montgomery_ctx_ok outPtr selfPtr dqSelf pt P (by sep_frame) hven
    (fun dst src dqIn fe => AbiCallOk.mono_ctx (by sep_frame) (hpow22501_ok dst src dqIn fe))
    (fun dst src dqIn fe k => AbiCallOk.mono_ctx (by sep_frame) (hpow2k_ok dst src dqIn fe k))
    (fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (by sep_frame) (hmul_ok dst pA pB dA dB a b))

theorem edwards_to_montgomery_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hsym : pl.symAddr edwardsToMontgomerySym = pl.atomAddr toMontAtom.id)
    (hven : ∀ off ∈ edwardsToMontgomeryCallOffsets, pl.veneerAt toMontAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe, AbiCallOk onExit (pl.atomAddr pow22501Atom.id)
      (CodeAtomLoaded pow22501Atom pl ∗ CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl)
      (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) (CodeAtomLoaded pow2kAtom pl) (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl) (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.symAddr edwardsToMontgomerySym)
      (CodeAtomLoaded toMontAtom pl ∗ CodeAtomLoaded pow22501Atom pl ∗
        CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl)
      (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) := by
  rw [hsym]; exact edwards_to_montgomery_atom_ok onExit pl outPtr selfPtr dqSelf pt P hven hpow22501_ok hpow2k_ok hmul_ok

/-! ## 4. `EdwardsPoint::compress` (`edwards_compress_ctx_ok`, `edwards_compress_atom_ok`) -/

theorem edwards_compress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded compressAtom pl)
    (hven : ∀ off ∈ edwardsCompressCallOffsets, pl.veneerAt compressAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr compressAtom.id) ctx
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMontAux.edwards_compress_ctx_ok outPtr selfPtr dqSelf pt P
    hcode hven hpow22501_ok hpow2k_ok hmul_ok hbb_ok

theorem edwards_compress_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hven : ∀ off ∈ edwardsCompressCallOffsets, pl.veneerAt compressAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr bbAtom.id)
    (hpow22501_ok : ∀ dst src dqIn fe, AbiCallOk onExit (pl.atomAddr pow22501Atom.id)
      (CodeAtomLoaded pow22501Atom pl ∗ CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl)
      (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) (CodeAtomLoaded pow2kAtom pl) (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl) (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.atomAddr compressAtom.id)
      (CodeAtomLoaded compressAtom pl ∗ CodeAtomLoaded pow22501Atom pl ∗
        CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl ∗ CodeAtomLoaded bbAtom pl)
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMontAux.edwards_compress_atom_ok onExit pl outPtr selfPtr dqSelf pt P
    hven hsym_bb hpow22501_ok hpow2k_ok hmul_ok

theorem edwards_compress_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hsym : pl.symAddr edwardsCompressSym = pl.atomAddr compressAtom.id)
    (hven : ∀ off ∈ edwardsCompressCallOffsets, pl.veneerAt compressAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr bbAtom.id)
    (hpow22501_ok : ∀ dst src dqIn fe, AbiCallOk onExit (pl.atomAddr pow22501Atom.id)
      (CodeAtomLoaded pow22501Atom pl ∗ CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl)
      (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) (CodeAtomLoaded pow2kAtom pl) (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl) (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.symAddr edwardsCompressSym)
      (CodeAtomLoaded compressAtom pl ∗ CodeAtomLoaded pow22501Atom pl ∗
        CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl ∗ CodeAtomLoaded bbAtom pl)
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMontAux.edwards_compress_sym_ok onExit pl outPtr selfPtr dqSelf pt P
    hsym hven hsym_bb hpow22501_ok hpow2k_ok hmul_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont
