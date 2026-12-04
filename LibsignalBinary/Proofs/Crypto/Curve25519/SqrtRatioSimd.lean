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

/-!
# Shared 2×64-Bit AdvSIMD & Byte-Packing Helpers (`SqrtRatioSimd`)

Provides closed-form `(hi ++ lo : BitVec 128)` simplification lemmas for AArch64 2D AdvSIMD
operations (`DUP.2D`, `ADD.2D`, `SUB.2D`, `EXT #8`, `BSL.16B`, `BIF.16B`, `BIT.16B`, `USRA.2D #51`),
single-instruction steppers for extended pure SIMD instructions (`step_usra_2d_51`, `step_bif_16b`,
`step_bit_16b`), and fast 32-byte `to_bytes` / `from_bytes` bridges (both `[base + j]` and
`[fp - (k - j)]` frame-pointer forms) shared across `SqrtRatio` and `EdwardsDecomp`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd

open Arm64 (
  Instr VReg mapSimdLanes zipSimdLanes getSimdLane
  evalSimdImmShiftNonZeroExt evalSimdImmShiftNonZeroExtSatFlags
  evalSimdThreeSameExt evalSimdThreeSameExtSatFlags
  aslRShr simdLaneUInt intToSimdLane
)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs Reaches Entails regsOwn ptsTo ptsToUninit ptsToU64 ptsToU128
  ptsToUninit_add evalPureInstr? evalSimdImmShiftPure? evalSimdThreeSamePure?
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt step_atom_pure_noReloc)
open VerifiedLibraries.Common (natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq Fe51Wide fe51ToFp fe51WeakReduce fe51Quot
  fe51CanonFromWeak fe51CanonLimbs packLimbs51ToBytes32
  fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  hwByte0_mask51 hwByte_shift_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  extractLsb_lo64 ptsToU128_pair64
)

/-! ## 1. Address Normalization, Frame-Pointer Byte Slots, & Byte-Packing Bridges -/

theorem bv64_neg_lit (a : Nat) :
    -(BitVec.ofNat 64 a) =
      BitVec.ofNat 64 ((18446744073709551616 - a % 18446744073709551616) % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]

theorem bv64_add_lit (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      BitVec.ofNat 64 ((a + b) % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem sub_add_eq_add_sub (z y b : BitVec 64) :
    (z - y) + b = (z + b) - y := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.add_comm (-y) b, ← BitVec.add_assoc]

theorem fp_sub_add_eq (fp : BitVec 64) {k j : Nat} (hj : j ≤ k) (hk : k ≤ 4096) :
    (fp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j = fp - BitVec.ofNat 64 (k - j) := by
  apply BitVec.eq_of_toNat_eq
  have hfp := fp.isLt
  have hk64 : k < 18446744073709551616 := by omega
  have hj64 : j < 18446744073709551616 := by omega
  have hkj64 : k - j < 18446744073709551616 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hkj64]
  change ((18446744073709551616 - k + fp.toNat) % 18446744073709551616 + j) % 18446744073709551616 =
    (18446744073709551616 - (k - j) + fp.toNat) % 18446744073709551616
  omega

theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
       ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo]
  rw [ptsToU128_pair64 ptr dq fe.l0 fe.l1,
      ptsToU128_pair64 (ptr + 16#64) dq fe.l2 fe.l3]
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod, Carbon.sepConj_assoc]

theorem word64OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs off 8) 0 = Arm64.word64OfBytesLE bs off := by
  unfold Carbon.Pure.readSlice Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  simp [List.getD_eq_getElem?_getD]

theorem bv64_add_ofNat_add (root : BitVec 64) (a b : Nat) :
    root + BitVec.ofNat 64 a + BitVec.ofNat 64 b = root + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem ptsToUninit_8_split_dst (dst : BitVec 64) :
    ptsToUninit dst 8 =
      (ptsToUninit dst 1 ∗ ptsToUninit (dst + 1#64) 1 ∗ ptsToUninit (dst + 2#64) 1 ∗
       ptsToUninit (dst + 3#64) 1 ∗ ptsToUninit (dst + 4#64) 1 ∗ ptsToUninit (dst + 5#64) 1 ∗
       ptsToUninit (dst + 6#64) 1 ∗ ptsToUninit (dst + 7#64) 1) := by
  have hs (k n : Nat) (h : n < 16) :
      ptsToUninit (dst + BitVec.ofNat 64 k) (1 + n) =
        ptsToUninit (dst + BitVec.ofNat 64 k) 1 ∗ ptsToUninit (dst + BitVec.ofNat 64 (k + 1)) n := by
    rw [ptsToUninit_add (m := 1) (n := n) (by omega), bv64_add_ofNat_add]
  rw [ptsToUninit_add (addr := dst) (m := 1) (n := 7) (by decide),
      hs 1 6 (by decide), hs 2 5 (by decide), hs 3 4 (by decide),
      hs 4 3 (by decide), hs 5 2 (by decide), hs 6 1 (by decide)]

theorem ptsToUninit_32_split_dst (dst : BitVec 64) :
    ptsToUninit dst 32 =
      (ptsToUninit dst 1 ∗ ptsToUninit (dst + 1#64) 1 ∗ ptsToUninit (dst + 2#64) 1 ∗
       ptsToUninit (dst + 3#64) 1 ∗ ptsToUninit (dst + 4#64) 1 ∗ ptsToUninit (dst + 5#64) 1 ∗
       ptsToUninit (dst + 6#64) 1 ∗ ptsToUninit (dst + 7#64) 1 ∗ ptsToUninit (dst + 8#64) 1 ∗
       ptsToUninit (dst + 9#64) 1 ∗ ptsToUninit (dst + 10#64) 1 ∗ ptsToUninit (dst + 11#64) 1 ∗
       ptsToUninit (dst + 12#64) 1 ∗ ptsToUninit (dst + 13#64) 1 ∗ ptsToUninit (dst + 14#64) 1 ∗
       ptsToUninit (dst + 15#64) 1 ∗ ptsToUninit (dst + 16#64) 1 ∗ ptsToUninit (dst + 17#64) 1 ∗
       ptsToUninit (dst + 18#64) 1 ∗ ptsToUninit (dst + 19#64) 1 ∗ ptsToUninit (dst + 20#64) 1 ∗
       ptsToUninit (dst + 21#64) 1 ∗ ptsToUninit (dst + 22#64) 1 ∗ ptsToUninit (dst + 23#64) 1 ∗
       ptsToUninit (dst + 24#64) 1 ∗ ptsToUninit (dst + 25#64) 1 ∗ ptsToUninit (dst + 26#64) 1 ∗
       ptsToUninit (dst + 27#64) 1 ∗ ptsToUninit (dst + 28#64) 1 ∗ ptsToUninit (dst + 29#64) 1 ∗
       ptsToUninit (dst + 30#64) 1 ∗ ptsToUninit (dst + 31#64) 1) := by
  rw [ptsToUninit_add (addr := dst) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := dst + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := dst + 8#64 + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_8_split_dst dst,
      ptsToUninit_8_split_dst (dst + 8#64),
      ptsToUninit_8_split_dst (dst + 8#64 + 8#64),
      ptsToUninit_8_split_dst (dst + 8#64 + 8#64 + 8#64)]
  simp only [bv64_add_ofNat_add, Nat.reduceAdd, Carbon.sepConj_assoc]

theorem ptsToUninit_32_split_off (root : BitVec 64) (off : Nat) :
    ptsToUninit (root + BitVec.ofNat 64 off) 32 =
      (ptsToUninit (root + BitVec.ofNat 64 off) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 1)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 2)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 3)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 4)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 5)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 6)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 7)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 8)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 9)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 10)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 11)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 12)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 13)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 14)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 15)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 16)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 17)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 18)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 19)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 20)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 21)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 22)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 23)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 24)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 25)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 26)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 27)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 28)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 29)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 30)) 1 ∗
       ptsToUninit (root + BitVec.ofNat 64 (off + 31)) 1) := by
  simpa only [bv64_add_ofNat_add] using ptsToUninit_32_split_dst (root + BitVec.ofNat 64 off)

@[expose] def fe51Chunk0 (fe : Fe51) : List (BitVec 8) :=
  let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  let u1 := r.l1 + (u0 >>> 51)
  [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8,
   (u0 >>> 24).truncate 8, (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
   (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8, (u1 >>> 5).truncate 8]

@[expose] def fe51Chunk1 (fe : Fe51) : List (BitVec 8) :=
  let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  let u1 := r.l1 + (u0 >>> 51)
  let u2 := r.l2 + (u1 >>> 51)
  [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8,
   (u1 >>> 37).truncate 8, (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8,
   (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8]

@[expose] def fe51Chunk2 (fe : Fe51) : List (BitVec 8) :=
  let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  let u1 := r.l1 + (u0 >>> 51)
  let u2 := r.l2 + (u1 >>> 51)
  let u3 := r.l3 + (u2 >>> 51)
  [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
   (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8,
   (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8]

@[expose] def fe51Chunk3 (fe : Fe51) : List (BitVec 8) :=
  let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  let u1 := r.l1 + (u0 >>> 51)
  let u2 := r.l2 + (u1 >>> 51)
  let u3 := r.l3 + (u2 >>> 51)
  let u4 := r.l4 + (u3 >>> 51)
  [(u3 >>> 39).truncate 8, (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8,
   (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8,
   (u4 >>> 28).truncate 8, (u4 >>> 36).truncate 8, ((u4 &&& mask51) >>> 44).truncate 8]

theorem fe51Chunks_append_eq (fe : Fe51) (hw : Fe51Wide fe) :
    fe51Chunk0 fe ++ fe51Chunk1 fe ++ fe51Chunk2 fe ++ fe51Chunk3 fe =
      natToLeBytes 32 (fe51ToFp fe) := by
  rw [← fe51ToBytesPure_eq_natToLeBytes hw]
  dsimp only [fe51Chunk0, fe51Chunk1, fe51Chunk2, fe51Chunk3,
    fe51ToBytesPure, fe51CanonLimbs, fe51CanonFromWeak, packLimbs51ToBytes32]
  simp only [List.cons_append, List.nil_append]
  let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  let u1 := r.l1 + (u0 >>> 51)
  let u2 := r.l2 + (u1 >>> 51)
  let u3 := r.l3 + (u2 >>> 51)
  let u4 := r.l4 + (u3 >>> 51)
  rw [hwByte0_mask51 u0,
      hwByte_shift_mask51 u0 8 (by decide), hwByte_shift_mask51 u0 16 (by decide),
      hwByte_shift_mask51 u0 24 (by decide), hwByte_shift_mask51 u0 32 (by decide),
      hwByte_shift_mask51 u0 40 (by decide),
      hwByte_shift_mask51 u1 5 (by decide), hwByte_shift_mask51 u1 13 (by decide),
      hwByte_shift_mask51 u1 21 (by decide), hwByte_shift_mask51 u1 29 (by decide),
      hwByte_shift_mask51 u1 37 (by decide),
      hwByte_shift_mask51 u2 2 (by decide), hwByte_shift_mask51 u2 10 (by decide),
      hwByte_shift_mask51 u2 18 (by decide), hwByte_shift_mask51 u2 26 (by decide),
      hwByte_shift_mask51 u2 34 (by decide), hwByte_shift_mask51 u2 42 (by decide),
      hwByte_shift_mask51 u3 7 (by decide), hwByte_shift_mask51 u3 15 (by decide),
      hwByte_shift_mask51 u3 23 (by decide), hwByte_shift_mask51 u3 31 (by decide),
      hwByte_shift_mask51 u3 39 (by decide),
      hwByte_shift_mask51 u4 4 (by decide), hwByte_shift_mask51 u4 12 (by decide),
      hwByte_shift_mask51 u4 20 (by decide), hwByte_shift_mask51 u4 28 (by decide),
      hwByte_shift_mask51 u4 36 (by decide)]

private theorem ptsToBytes8_dst (dst : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsTo dst .full [b0] ∗
     ptsTo (dst + 1#64) .full [b1] ∗
     ptsTo (dst + 2#64) .full [b2] ∗
     ptsTo (dst + 3#64) .full [b3] ∗
     ptsTo (dst + 4#64) .full [b4] ∗
     ptsTo (dst + 5#64) .full [b5] ∗
     ptsTo (dst + 6#64) .full [b6] ∗
     ptsTo (dst + 7#64) .full [b7]) =
      ptsTo dst .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hc0 (x : BitVec 8) (xs : List (BitVec 8)) (h : xs.length < 16) :
      ptsTo dst .full (x :: xs) = ptsTo dst .full [x] ∗ ptsTo (dst + 1#64) .full xs := by
    change ptsTo _ .full ([x] ++ xs) = _
    rw [Carbon.ptsTo_append (by simp; omega)]; rfl
  have hc (k : Nat) (x : BitVec 8) (xs : List (BitVec 8)) (h : xs.length < 16) :
      ptsTo (dst + BitVec.ofNat 64 k) .full (x :: xs) =
        ptsTo (dst + BitVec.ofNat 64 k) .full [x] ∗ ptsTo (dst + BitVec.ofNat 64 (k + 1)) .full xs := by
    change ptsTo _ .full ([x] ++ xs) = _
    rw [Carbon.ptsTo_append (by simp; omega)]; dsimp only [List.length]; rw [bv64_add_ofNat_add]
  symm
  rw [hc0 b0 _ (by simp), hc 1 b1 _ (by simp), hc 2 b2 _ (by simp), hc 3 b3 _ (by simp),
      hc 4 b4 _ (by simp), hc 5 b5 _ (by simp), hc 6 b6 _ (by simp)]

private theorem ptsToBytes8_off (root : BitVec 64) (off : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsTo (root + BitVec.ofNat 64 off) .full [b0] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 1)) .full [b1] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 2)) .full [b2] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 3)) .full [b3] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 4)) .full [b4] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 5)) .full [b5] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 6)) .full [b6] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 7)) .full [b7]) =
      ptsTo (root + BitVec.ofNat 64 off) .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h := ptsToBytes8_dst (root + BitVec.ofNat 64 off) b0 b1 b2 b3 b4 b5 b6 b7
  simpa only [bv64_add_ofNat_add] using h

theorem fold_fe51Chunk0_dst (dst : BitVec 64) (fe : Fe51) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    (ptsTo dst .full [u0.truncate 8] ∗
     ptsTo (dst + 1#64) .full [(u0 >>> 8).truncate 8] ∗
     ptsTo (dst + 2#64) .full [(u0 >>> 16).truncate 8] ∗
     ptsTo (dst + 3#64) .full [(u0 >>> 24).truncate 8] ∗
     ptsTo (dst + 4#64) .full [(u0 >>> 32).truncate 8] ∗
     ptsTo (dst + 5#64) .full [(u0 >>> 40).truncate 8] ∗
     ptsTo (dst + 6#64) .full [(((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8] ∗
     ptsTo (dst + 7#64) .full [(u1 >>> 5).truncate 8]) =
      ptsTo dst .full (fe51Chunk0 fe) := by
  dsimp only [fe51Chunk0]; exact ptsToBytes8_dst dst _ _ _ _ _ _ _ _

theorem fold_fe51Chunk1_dst (dst : BitVec 64) (fe : Fe51) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    let u2 := r.l2 + (u1 >>> 51)
    (ptsTo (dst + 8#64) .full [(u1 >>> 13).truncate 8] ∗
     ptsTo (dst + 9#64) .full [(u1 >>> 21).truncate 8] ∗
     ptsTo (dst + 10#64) .full [(u1 >>> 29).truncate 8] ∗
     ptsTo (dst + 11#64) .full [(u1 >>> 37).truncate 8] ∗
     ptsTo (dst + 12#64) .full [(((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8] ∗
     ptsTo (dst + 13#64) .full [(u2 >>> 2).truncate 8] ∗
     ptsTo (dst + 14#64) .full [(u2 >>> 10).truncate 8] ∗
     ptsTo (dst + 15#64) .full [(u2 >>> 18).truncate 8]) =
      ptsTo (dst + 8#64) .full (fe51Chunk1 fe) := by
  dsimp only [fe51Chunk1]; exact ptsToBytes8_off dst 8 _ _ _ _ _ _ _ _

theorem fold_fe51Chunk2_dst (dst : BitVec 64) (fe : Fe51) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    let u2 := r.l2 + (u1 >>> 51)
    let u3 := r.l3 + (u2 >>> 51)
    (ptsTo (dst + 16#64) .full [(u2 >>> 26).truncate 8] ∗
     ptsTo (dst + 17#64) .full [(u2 >>> 34).truncate 8] ∗
     ptsTo (dst + 18#64) .full [(u2 >>> 42).truncate 8] ∗
     ptsTo (dst + 19#64) .full [(((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8] ∗
     ptsTo (dst + 20#64) .full [(u3 >>> 7).truncate 8] ∗
     ptsTo (dst + 21#64) .full [(u3 >>> 15).truncate 8] ∗
     ptsTo (dst + 22#64) .full [(u3 >>> 23).truncate 8] ∗
     ptsTo (dst + 23#64) .full [(u3 >>> 31).truncate 8]) =
      ptsTo (dst + 16#64) .full (fe51Chunk2 fe) := by
  dsimp only [fe51Chunk2]; exact ptsToBytes8_off dst 16 _ _ _ _ _ _ _ _

theorem fold_fe51Chunk3_dst (dst : BitVec 64) (fe : Fe51) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    let u2 := r.l2 + (u1 >>> 51)
    let u3 := r.l3 + (u2 >>> 51)
    let u4 := r.l4 + (u3 >>> 51)
    (ptsTo (dst + 24#64) .full [(u3 >>> 39).truncate 8] ∗
     ptsTo (dst + 25#64) .full [(((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8] ∗
     ptsTo (dst + 26#64) .full [(u4 >>> 4).truncate 8] ∗
     ptsTo (dst + 27#64) .full [(u4 >>> 12).truncate 8] ∗
     ptsTo (dst + 28#64) .full [(u4 >>> 20).truncate 8] ∗
     ptsTo (dst + 29#64) .full [(u4 >>> 28).truncate 8] ∗
     ptsTo (dst + 30#64) .full [(u4 >>> 36).truncate 8] ∗
     ptsTo (dst + 31#64) .full [((u4 &&& mask51) >>> 44).truncate 8]) =
      ptsTo (dst + 24#64) .full (fe51Chunk3 fe) := by
  dsimp only [fe51Chunk3]; exact ptsToBytes8_off dst 24 _ _ _ _ _ _ _ _

theorem ptsTo_four_fe51Chunks_dst (dst : BitVec 64) (fe : Fe51) (hw : Fe51Wide fe) :
    (ptsTo dst .full (fe51Chunk0 fe) ∗
     ptsTo (dst + 8#64) .full (fe51Chunk1 fe) ∗
     ptsTo (dst + 16#64) .full (fe51Chunk2 fe) ∗
     ptsTo (dst + 24#64) .full (fe51Chunk3 fe)) =
      ptsTo dst .full (natToLeBytes 32 (fe51ToFp fe)) := by
  have h0 : (fe51Chunk0 fe).length = 8 := rfl
  have h1 : (fe51Chunk1 fe).length = 8 := rfl
  have h2 : (fe51Chunk2 fe).length = 8 := rfl
  have h3 : (fe51Chunk3 fe).length = 8 := rfl
  rw [← fe51Chunks_append_eq fe hw]
  symm
  simp only [List.append_assoc]
  rw [Carbon.ptsTo_append (by simp [h0, h1, h2, h3]), h0,
      Carbon.ptsTo_append (by simp [h1, h2, h3]), h1, bv64_add_ofNat_add,
      Carbon.ptsTo_append (by simp [h2, h3]), h2, bv64_add_ofNat_add]

theorem fold_fe51Chunk0_off (root : BitVec 64) (off : Nat) (fe : Fe51) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    (ptsTo (root + BitVec.ofNat 64 off) .full [u0.truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 1)) .full [(u0 >>> 8).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 2)) .full [(u0 >>> 16).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 3)) .full [(u0 >>> 24).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 4)) .full [(u0 >>> 32).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 5)) .full [(u0 >>> 40).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 6)) .full [(((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 7)) .full [(u1 >>> 5).truncate 8]) =
      ptsTo (root + BitVec.ofNat 64 off) .full (fe51Chunk0 fe) := by
  dsimp only [fe51Chunk0]; exact ptsToBytes8_off root off _ _ _ _ _ _ _ _

theorem fold_fe51Chunk1_off (root : BitVec 64) (off : Nat) (fe : Fe51) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    let u2 := r.l2 + (u1 >>> 51)
    (ptsTo (root + BitVec.ofNat 64 (off + 8)) .full [(u1 >>> 13).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 9)) .full [(u1 >>> 21).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 10)) .full [(u1 >>> 29).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 11)) .full [(u1 >>> 37).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 12)) .full [(((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 13)) .full [(u2 >>> 2).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 14)) .full [(u2 >>> 10).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 15)) .full [(u2 >>> 18).truncate 8]) =
      ptsTo (root + BitVec.ofNat 64 (off + 8)) .full (fe51Chunk1 fe) := by
  dsimp only [fe51Chunk1]; simpa only [Nat.add_assoc] using ptsToBytes8_off root (off + 8) _ _ _ _ _ _ _ _

theorem fold_fe51Chunk2_off (root : BitVec 64) (off : Nat) (fe : Fe51) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    let u2 := r.l2 + (u1 >>> 51)
    let u3 := r.l3 + (u2 >>> 51)
    (ptsTo (root + BitVec.ofNat 64 (off + 16)) .full [(u2 >>> 26).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 17)) .full [(u2 >>> 34).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 18)) .full [(u2 >>> 42).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 19)) .full [(((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 20)) .full [(u3 >>> 7).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 21)) .full [(u3 >>> 15).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 22)) .full [(u3 >>> 23).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 23)) .full [(u3 >>> 31).truncate 8]) =
      ptsTo (root + BitVec.ofNat 64 (off + 16)) .full (fe51Chunk2 fe) := by
  dsimp only [fe51Chunk2]; simpa only [Nat.add_assoc] using ptsToBytes8_off root (off + 16) _ _ _ _ _ _ _ _

theorem fold_fe51Chunk3_off (root : BitVec 64) (off : Nat) (fe : Fe51) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    let u2 := r.l2 + (u1 >>> 51)
    let u3 := r.l3 + (u2 >>> 51)
    let u4 := r.l4 + (u3 >>> 51)
    (ptsTo (root + BitVec.ofNat 64 (off + 24)) .full [(u3 >>> 39).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 25)) .full [(((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 26)) .full [(u4 >>> 4).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 27)) .full [(u4 >>> 12).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 28)) .full [(u4 >>> 20).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 29)) .full [(u4 >>> 28).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 30)) .full [(u4 >>> 36).truncate 8] ∗
     ptsTo (root + BitVec.ofNat 64 (off + 31)) .full [((u4 &&& mask51) >>> 44).truncate 8]) =
      ptsTo (root + BitVec.ofNat 64 (off + 24)) .full (fe51Chunk3 fe) := by
  dsimp only [fe51Chunk3]; simpa only [Nat.add_assoc] using ptsToBytes8_off root (off + 24) _ _ _ _ _ _ _ _

theorem ptsTo_four_fe51Chunks_off (root : BitVec 64) (off : Nat) (fe : Fe51) (hw : Fe51Wide fe) :
    (ptsTo (root + BitVec.ofNat 64 off) .full (fe51Chunk0 fe) ∗
     ptsTo (root + BitVec.ofNat 64 (off + 8)) .full (fe51Chunk1 fe) ∗
     ptsTo (root + BitVec.ofNat 64 (off + 16)) .full (fe51Chunk2 fe) ∗
     ptsTo (root + BitVec.ofNat 64 (off + 24)) .full (fe51Chunk3 fe)) =
      ptsTo (root + BitVec.ofNat 64 off) .full (natToLeBytes 32 (fe51ToFp fe)) := by
  simpa only [bv64_add_ofNat_add] using ptsTo_four_fe51Chunks_dst (root + BitVec.ofNat 64 off) fe hw

/-! ## 2. 2×64-Bit `(hi ++ lo : BitVec 128)` AdvSIMD Algebra -/

@[simp] private theorem getLsbD_mask64_128 (k : Nat) :
    (0xffffffffffffffff#128).getLsbD k = decide (k < 64) := by
  by_cases hk : k < 64
  · have ht : ∀ i : Fin 64, (0xffffffffffffffff#128).getLsbD i.val = true := by decide
    simpa [hk] using ht ⟨k, hk⟩
  · by_cases hk128 : k < 128
    · have hf : ∀ j : Fin 64, (0xffffffffffffffff#128).getLsbD (64 + j.val) = false := by decide
      have hm0 : (0xffffffffffffffff#128).getLsbD k = false := by
        simpa [show 64 + (k - 64) = k by omega] using hf ⟨k - 64, by omega⟩
      simp [hk, hm0]
    · rw [BitVec.getLsbD_of_ge _ k (by omega)]; simp [hk]

@[simp] private theorem getElem_mask64_128 (k : Nat) (hk : k < 128) :
    (0xffffffffffffffff#128)[k] = decide (k < 64) := by
  rw [← BitVec.getLsbD_eq_getElem hk, getLsbD_mask64_128]

@[simp] private theorem getLsbD_append64 (hi lo : BitVec 64) (k : Nat) :
    (hi ++ lo : BitVec 128).getLsbD k = if k < 64 then lo.getLsbD k else hi.getLsbD (k - 64) := by
  change (hi ++ lo).getLsbD k = _
  rw [BitVec.getLsbD_append]

@[simp] private theorem getElem_append64 (hi lo : BitVec 64) (k : Nat) (hk : k < 128) :
    (hi ++ lo : BitVec 128)[k] =
      if h : k < 64 then lo[k] else hi[k - 64]'(by omega) := by
  rw [← BitVec.getLsbD_eq_getElem hk, getLsbD_append64]
  by_cases h : k < 64
  · simp [h]
  · have hsub : k - 64 < 64 := by omega
    simp [h, hsub]

@[simp] private theorem getLsbD_append128 (hi lo : BitVec 128) (k : Nat) :
    (hi ++ lo : BitVec 256).getLsbD k = if k < 128 then lo.getLsbD k else hi.getLsbD (k - 128) := by
  change (hi ++ lo).getLsbD k = _
  rw [BitVec.getLsbD_append]

@[simp] theorem truncate64_append (hi lo : BitVec 64) :
    (hi ++ lo : BitVec 128).truncate 64 = lo :=
  extractLsb_lo64 hi lo

@[simp] theorem getSimdLane_64_0_append (hi lo : BitVec 64) :
    (getSimdLane (hi ++ lo) 64 0).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hmask : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
  rw [getSimdLane, hmask]
  simp [BitVec.truncate_eq_setWidth, hk]

@[simp] theorem getSimdLane_64_1_append (hi lo : BitVec 64) :
    (getSimdLane (hi ++ lo) 64 1).truncate 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hmask : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
  have hnot : ¬(64 + k < 64) := by omega
  rw [getSimdLane, hmask]
  simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hk, hnot]

@[simp] theorem dup2d_eq_append (x : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& ((1#128 <<< 64) - 1#128)) =
      (x ++ x) := by
  dsimp only [mapSimdLanes]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (List.range 2).foldl (fun acc i =>
      acc ||| ((((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) <<< (i * 64)))) 0#128 =
    x ++ x
  simp only [List.range, List.range.loop, List.foldl, Nat.zero_mul, Nat.one_mul,
    BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.and_assoc, BitVec.and_self]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [hk, hk64]
  · have hsub : k - 64 < 64 := by omega
    simp [hk, hk64, hsub]

private theorem mask_lo128 (x y : BitVec 64) :
    (x ++ y : BitVec 128) &&& 0xffffffffffffffff#128 = y.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · simp [hk128, hk64]
  · simp [hk128, hk64, BitVec.getLsbD_of_ge y k (by omega)]

private theorem mask_hi128 (x y : BitVec 64) :
    ((x ++ y : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · have hnot : ¬(64 + k < 64) := by omega
    have h64k : 64 + k < 128 := by omega
    simp [hk128, hk64, hnot, h64k]
  · simp [hk128, hk64, BitVec.getLsbD_of_ge x k (by omega)]

private theorem zipSimdLanes_2d_binop (a1 a0 b1 b0 : BitVec 64)
    (op64 : BitVec 64 → BitVec 64 → BitVec 64)
    (op128 : BitVec 128 → BitVec 128 → BitVec 128)
    (hop : ∀ x y : BitVec 64,
      (op128 (x.zeroExtend 128) (y.zeroExtend 128)).truncate 64 = op64 x y) :
    zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) op128 =
      (op64 a1 b1 ++ op64 a0 b0) := by
  dsimp only [zipSimdLanes]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (List.range 2).foldl (fun acc i =>
      acc ||| (((op128 (((a1 ++ a0) >>> (i * 64)) &&& 0xffffffffffffffff#128)
                       (((b1 ++ b0) >>> (i * 64)) &&& 0xffffffffffffffff#128)) &&&
                0xffffffffffffffff#128) <<< (i * 64))) 0#128 =
    (op64 a1 b1 ++ op64 a0 b0)
  simp only [List.range, List.range.loop, List.foldl, Nat.zero_mul, Nat.one_mul,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or,
    mask_lo128, mask_hi128]
  rw [← hop a0 b0, ← hop a1 b1]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [BitVec.truncate_eq_setWidth, hk, hk64]
  · have hsub : k - 64 < 64 := by omega
    have hsub128 : k - 64 < 128 := by omega
    simp [BitVec.truncate_eq_setWidth, hk, hk64, hsub, hsub128]

@[simp] theorem zipSimdLanes_add_2d_append (a1 a0 b1 b0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0)
      (fun a b => if false then a - b else a + b) =
      ((a1 + b1) ++ (a0 + b0)) := by
  refine zipSimdLanes_2d_binop a1 a0 b1 b0 (· + ·) _ fun x y => ?_
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]

@[simp] theorem zipSimdLanes_sub_2d_append (a1 a0 b1 b0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0)
      (fun a b => if true then a - b else a + b) =
      ((a1 - b1) ++ (a0 - b0)) := by
  refine zipSimdLanes_2d_binop a1 a0 b1 b0 (· - ·) _ fun x y => ?_
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 340282366920938463463374607431768211456 := by have := x.isLt; omega
  have hy : y.toNat < 340282366920938463463374607431768211456 := by have := y.isLt; omega
  have hy64 := y.isLt
  simp only [↓reduceIte, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_sub, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  have h128 :
      340282366920938463463374607431768211456 - y.toNat + x.toNat =
        (18446744073709551616 - y.toNat + x.toNat) +
          18446744073709551615 * 18446744073709551616 := by omega
  have hdvd : 18446744073709551616 ∣ 340282366920938463463374607431768211456 := ⟨2 ^ 64, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, h128, Nat.add_mul_mod_self_right]

@[simp] theorem and128_append (a1 a0 b1 b0 : BitVec 64) :
    ((a1 ++ a0 : BitVec 128) &&& (b1 ++ b0 : BitVec 128)) = ((a1 &&& b1) ++ (a0 &&& b0)) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64 <;> simp [hk128, hk64]

@[simp] theorem ext128_8_append (b1 b0 a1 a0 : BitVec 64) :
    (((b1 ++ b0 : BitVec 128) ++ (a1 ++ a0 : BitVec 128) : BitVec 256) >>> 64).truncate 128 =
      (b0 ++ a1) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · have h64 : 64 + k < 128 := by omega
    have hnot : ¬(64 + k < 64) := by omega
    simp [BitVec.truncate_eq_setWidth, hk, hk64, h64, hnot]
  · have hnot128 : ¬(64 + k < 128) := by omega
    have heq : 64 + k - 128 = k - 64 := by omega
    have hsub : k - 64 < 64 := by omega
    have hsub128 : k - 64 < 128 := by omega
    simp [BitVec.truncate_eq_setWidth, hk, hk64, hnot128, heq, hsub, hsub128]

/-! ## 3. Single-Instruction Steppers for `USRA.2D #51`, `BIT.16B`, & `BIF.16B` -/

private theorem evalPure_bit_16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalPureInstr? pc (.simdThreeSame true true 2#2 rm 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (rb.readVReg128 rd ^^^ ((rb.readVReg128 rd ^^^ rb.readVReg128 rn) &&& rb.readVReg128 rm))) := by
  dsimp only [evalPureInstr?, evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]

private theorem evalPure_bif_16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalPureInstr? pc (.simdThreeSame true true 3#2 rm 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (rb.readVReg128 rd ^^^ ((rb.readVReg128 rd ^^^ rb.readVReg128 rn) &&& ~~~rb.readVReg128 rm))) := by
  dsimp only [evalPureInstr?, evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]

private theorem uint64_ushr51_eq (x : BitVec 64) :
    intToSimdLane 64 (aslRShr (simdLaneUInt 64 (x.zeroExtend 128)) 51 false) =
      (x >>> 51).zeroExtend 128 := by
  have hx128 : x.toNat < 2 ^ 128 := by have := x.isLt; omega
  have hm : ((x.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)).toNat = x.toNat := by
    have heq : (x.zeroExtend 128) &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      by_cases hk64 : k < 64
      · simp [hk, hk64]
      · simp [hk, hk64, BitVec.getLsbD_of_ge x k (by omega)]
    rw [show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl, heq,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx128]
  dsimp only [simdLaneUInt, aslRShr, intToSimdLane]
  simp only [show (51 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hm]
  have hdiv : Int.ofNat x.toNat / Int.ofNat (1 <<< 51) = Int.ofNat (x.toNat >>> 51) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]; rfl
  rw [hdiv]
  have hlt : x.toNat >>> 51 < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  have hofInt : BitVec.ofInt 64 (Int.ofNat (x.toNat >>> 51)) = x >>> 51 := by
    apply BitVec.eq_of_toNat_eq
    have hemp : (Int.ofNat (x.toNat >>> 51) % ((2 ^ 64 : Nat) : Int)).toNat = (x.toNat >>> 51) % 2 ^ 64 := rfl
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, hemp, Nat.mod_eq_of_lt hlt]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · have htr := congrArg (fun u => u.getLsbD k) hofInt
    have hze : (BitVec.ofInt 128 (Int.ofNat (x.toNat >>> 51))).getLsbD k =
        (BitVec.ofInt 64 (Int.ofNat (x.toNat >>> 51))).getLsbD k := by
      change (BitVec.ofNat 128 (x.toNat >>> 51)).getLsbD k = (BitVec.ofNat 64 (x.toNat >>> 51)).getLsbD k
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]; simp [hk, hk64]
    rw [show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl,
      BitVec.getLsbD_and, getLsbD_mask64_128, decide_eq_true hk64, Bool.and_true,
      hze, htr, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [hk]
  · rw [show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl,
      BitVec.getLsbD_and, getLsbD_mask64_128, decide_eq_false hk64, Bool.and_false,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_of_ge (x >>> 51) k (by omega)]
    simp [hk]

private theorem bv128_split_hi_lo (v : BitVec 128) :
    v = v.extractLsb' 64 64 ++ v.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [hk, hk64]
  · have heq : 64 + (k - 64) = k := by omega
    simp [hk, hk64, heq]

private theorem evalPure_usra_2d_51 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    evalPureInstr? pc (.simdImmShift true true 9#4 5#3 2#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (((rb.readVReg128 rd).extractLsb' 64 64 + ((rb.readVReg128 rn).extractLsb' 64 64 >>> 51)) ++
         ((rb.readVReg128 rd).extractLsb' 0 64 + ((rb.readVReg128 rn).extractLsb' 0 64 >>> 51)))) := by
  have hlhs : evalPureInstr? pc (.simdImmShift true true 9#4 5#3 2#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (zipSimdLanes true 64 (rb.readVReg128 rn) (rb.readVReg128 rd)
        fun lane acc => acc + intToSimdLane 64 (aslRShr (simdLaneUInt 64 lane) 51 false))) := by
    dsimp only [evalPureInstr?, evalSimdImmShiftPure?, evalSimdImmShiftNonZeroExt,
      evalSimdImmShiftNonZeroExtSatFlags]
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  rw [hlhs]; congr 2; congr 1
  conv => lhs; rw [bv128_split_hi_lo (rb.readVReg128 rn), bv128_split_hi_lo (rb.readVReg128 rd)]
  refine zipSimdLanes_2d_binop _ _ _ _ (fun n d => d + (n >>> 51)) _ fun n d => ?_
  rw [uint64_ushr51_eq n]
  apply BitVec.eq_of_toNat_eq
  have hn128 : (n >>> 51).toNat < 340282366920938463463374607431768211456 := by
    have := (n >>> 51).isLt; omega
  have hd128 : d.toNat < 340282366920938463463374607431768211456 := by
    have := d.isLt; omega
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, Nat.mod_eq_of_lt hn128, Nat.mod_eq_of_lt hd128]
  have hdvd : 18446744073709551616 ∣ 340282366920938463463374607431768211456 := ⟨2 ^ 64, by decide⟩
  exact Nat.mod_mod_of_dvd _ hdvd

theorem step_usra_2d_51 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn rd : VReg} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.simdImmShift true true 9#4 5#3 2#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn (rb.writeVReg128 rd
        (((rb.readVReg128 rd).extractLsb' 64 64 + ((rb.readVReg128 rn).extractLsb' 64 64 >>> 51)) ++
         ((rb.readVReg128 rd).extractLsb' 0 64 + ((rb.readVReg128 rn).extractLsb' 0 64 >>> 51)))) ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec
    (evalPure_usra_2d_51 _ rn rd rb) ?_
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem step_bit_16b {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rm rn rd : VReg} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.simdThreeSame true true 2#2 rm 3#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn (rb.writeVReg128 rd
        (rb.readVReg128 rd ^^^ ((rb.readVReg128 rd ^^^ rb.readVReg128 rn) &&& rb.readVReg128 rm))) ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec
    (evalPure_bit_16b _ rm rn rd rb) ?_
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem step_bif_16b {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rm rn rd : VReg} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.simdThreeSame true true 3#2 rm 3#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn (rb.writeVReg128 rd
        (rb.readVReg128 rd ^^^ ((rb.readVReg128 rd ^^^ rb.readVReg128 rn) &&& ~~~rb.readVReg128 rm))) ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec
    (evalPure_bif_16b _ rm rn rd rb) ?_
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

@[simp] theorem bsl128_zero (vn vm : BitVec 128) :
    (((vn ^^^ vm) &&& 0#128) ^^^ vm) = vm := by
  simp [BitVec.and_zero]

@[simp] theorem bsl128_allOnes (vn vm : BitVec 128) :
    (((vn ^^^ vm) &&& (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64)) ^^^ vm) = vn := by
  have hall : (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 : BitVec 128) = BitVec.allOnes 128 := by decide
  rw [hall, BitVec.and_allOnes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

@[simp] theorem bif128_zero (vd vn : BitVec 128) :
    (vd ^^^ ((vd ^^^ vn) &&& ~~~0#128)) = vn := by
  have hall : (~~~0#128 : BitVec 128) = BitVec.allOnes 128 := by decide
  rw [hall, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

@[simp] theorem bif128_allOnes (vd vn : BitVec 128) :
    (vd ^^^ ((vd ^^^ vn) &&& ~~~(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64))) = vd := by
  have hz : ~~~(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 : BitVec 128) = 0#128 := by decide
  rw [hz, BitVec.and_zero, BitVec.xor_zero]

@[simp] theorem bit128_zero (vd vn : BitVec 128) :
    (vd ^^^ ((vd ^^^ vn) &&& 0#128)) = vd := by
  simp [BitVec.and_zero]

@[simp] theorem bit128_allOnes (vd vn : BitVec 128) :
    (vd ^^^ ((vd ^^^ vn) &&& (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64))) = vn := by
  have hall : (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 : BitVec 128) = BitVec.allOnes 128 := by decide
  rw [hall, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
