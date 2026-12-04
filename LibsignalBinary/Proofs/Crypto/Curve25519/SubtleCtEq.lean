/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import GeneratedLean.VDec.Field51ToBytesDecomp
import GeneratedLean.VDec.SubtleCtEqCurveDecomp
import ProofLib.VDec.Extract.StateBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `subtle::{black_box::<u8>, ct_eq}` & `FieldElement51::to_bytes` (`SubtleCtEq`)

Proves `0-sorry` `AbiCallOk` contracts for:
1. `subtle::black_box::<u8>` (`subtle_black_box_u8_atom_ok`, `subtle_black_box_u8_sym_ok`),
2. `FieldElement51::to_bytes` (`fe51_to_bytes_atom_ok`, `fe51_to_bytes_sym_ok`), plus reusable
   unmasked bitfield byte-packing lemmas shared by all 10 inlined `to_bytes` sequences, and
3. `<[u8] as ConstantTimeEq>::ct_eq` (`subtle_ct_eq_32_atom_ok`) for 32-byte slices
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 emp Entails
  step_atom_tail_jump26_conseq
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51ToFp Fe51Wide fe51WeakReduce fe51Quot fe51CanonFromWeak fe51CanonLimbs
  packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
  subtleBlackBoxU8Sym fe51ToBytesSym ctEqCallOffsets
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  subtleCtEq32Spec
  fe51ToBytesSpec fe51ToBytesSpec_frameX16 fe51ToBytesSpec_frameX30
)

/-! ## 1. `subtle::black_box::<u8>` -/

private theorem zext32_zext64_trunc8 (x : BitVec 64) :
    ((x.truncate 8).zeroExtend 32).zeroExtend 64 = (x.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h8 : i < 8
  · simp [h8, hi]
  · simp [h8, hi]

theorem subtle_black_box_u8_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
      (CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      subtleBlackBoxU8Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [subtleBlackBoxU8Spec]
  sym_stack_alloc 16
  stack_frame split (rb.sp - 16#64) [12, 1, 3]
  sym_block
  stack_frame join (rb.sp - 16#64)
  sym_stack_free
  sym_ret
  try simp only [zext32_zext64_trunc8]

#derive_fn_specs sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek"
  from subtle_black_box_u8_atom_ok as subtle_black_box_u8_sym_ok

/-! ## 2. 32-Byte Per-Byte `ptsTo` Decomposition & Unmasked Bitfield Byte-Packing Lemmas -/

/-- Unfold an 8-byte `ptsTo` into 8 individual 1-byte `ptsTo` assertions. -/
@[expose] def ptsToBytes8 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : SepProp :=
  ptsTo ptr dq [b0] ∗
  ptsTo (ptr + 1#64) dq [b1] ∗
  ptsTo (ptr + 2#64) dq [b2] ∗
  ptsTo (ptr + 3#64) dq [b3] ∗
  ptsTo (ptr + 4#64) dq [b4] ∗
  ptsTo (ptr + 5#64) dq [b5] ∗
  ptsTo (ptr + 6#64) dq [b6] ∗
  ptsTo (ptr + 7#64) dq [b7]

private theorem ptsTo_bytes8_eq (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo ptr dq [b0, b1, b2, b3, b4, b5, b6, b7] =
      ptsToBytes8 ptr dq b0 b1 b2 b3 b4 b5 b6 b7 := by
  have hc (p : BitVec 64) (x : BitVec 8) (xs : List (BitVec 8)) (h : xs.length < 16) :
      ptsTo p dq (x :: xs) = ptsTo p dq [x] ∗ ptsTo (p + 1#64) dq xs := by
    change ptsTo p dq ([x] ++ xs) = _
    rw [Carbon.ptsTo_append (by simp; omega)]
    rfl
  dsimp only [ptsToBytes8]
  rw [hc ptr b0 _ (by simp),
      hc (ptr + 1#64) b1 _ (by simp),
      hc ((ptr + 1#64) + 1#64) b2 _ (by simp),
      hc (((ptr + 1#64) + 1#64) + 1#64) b3 _ (by simp),
      hc ((((ptr + 1#64) + 1#64) + 1#64) + 1#64) b4 _ (by simp),
      hc (((((ptr + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) b5 _ (by simp),
      hc ((((((ptr + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) b6 _ (by simp)]
  simp only [BitVec.add_assoc]
  rfl

/-- Unfold a 32-byte `ptsTo` into 32 individual 1-byte `ptsTo` assertions at `ptr + 0#64 .. ptr + 31#64`. -/
@[expose] def ptsToBytes32 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) : SepProp :=
  ptsTo ptr dq [b0] ∗
  ptsTo (ptr + 1#64) dq [b1] ∗
  ptsTo (ptr + 2#64) dq [b2] ∗
  ptsTo (ptr + 3#64) dq [b3] ∗
  ptsTo (ptr + 4#64) dq [b4] ∗
  ptsTo (ptr + 5#64) dq [b5] ∗
  ptsTo (ptr + 6#64) dq [b6] ∗
  ptsTo (ptr + 7#64) dq [b7] ∗
  ptsTo (ptr + 8#64) dq [b8] ∗
  ptsTo (ptr + 9#64) dq [b9] ∗
  ptsTo (ptr + 10#64) dq [b10] ∗
  ptsTo (ptr + 11#64) dq [b11] ∗
  ptsTo (ptr + 12#64) dq [b12] ∗
  ptsTo (ptr + 13#64) dq [b13] ∗
  ptsTo (ptr + 14#64) dq [b14] ∗
  ptsTo (ptr + 15#64) dq [b15] ∗
  ptsTo (ptr + 16#64) dq [b16] ∗
  ptsTo (ptr + 17#64) dq [b17] ∗
  ptsTo (ptr + 18#64) dq [b18] ∗
  ptsTo (ptr + 19#64) dq [b19] ∗
  ptsTo (ptr + 20#64) dq [b20] ∗
  ptsTo (ptr + 21#64) dq [b21] ∗
  ptsTo (ptr + 22#64) dq [b22] ∗
  ptsTo (ptr + 23#64) dq [b23] ∗
  ptsTo (ptr + 24#64) dq [b24] ∗
  ptsTo (ptr + 25#64) dq [b25] ∗
  ptsTo (ptr + 26#64) dq [b26] ∗
  ptsTo (ptr + 27#64) dq [b27] ∗
  ptsTo (ptr + 28#64) dq [b28] ∗
  ptsTo (ptr + 29#64) dq [b29] ∗
  ptsTo (ptr + 30#64) dq [b30] ∗
  ptsTo (ptr + 31#64) dq [b31]

theorem ptsTo_bytes32_eq (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo ptr dq
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsToBytes32 ptr dq
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
  change ptsTo ptr dq
      ([b0, b1, b2, b3, b4, b5, b6, b7] ++
       ([b8, b9, b10, b11, b12, b13, b14, b15] ++
        ([b16, b17, b18, b19, b20, b21, b22, b23] ++
         [b24, b25, b26, b27, b28, b29, b30, b31]))) = _
  rw [Carbon.ptsTo_append (by simp),
      Carbon.ptsTo_append (by simp),
      Carbon.ptsTo_append (by simp)]
  change (ptsTo ptr dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
    (ptsTo (ptr + 8#64) dq [b8, b9, b10, b11, b12, b13, b14, b15] ∗
      (ptsTo ((ptr + 8#64) + 8#64) dq [b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo (((ptr + 8#64) + 8#64) + 8#64) dq [b24, b25, b26, b27, b28, b29, b30, b31]))) = _
  rw [ptsTo_bytes8_eq, ptsTo_bytes8_eq, ptsTo_bytes8_eq, ptsTo_bytes8_eq]
  dsimp only [ptsToBytes8, ptsToBytes32]
  simp only [BitVec.add_assoc, Carbon.sepConj_assoc]
  rfl

/-- `umaddl` identity for 51-bit right-shifted carries: `(x >>> 51)` fits in 13 bits, so
    32-bit truncation + 64-bit zero-extension is the identity. -/
theorem umaddl_ushr51_19 (acc x : BitVec 64) :
    acc + ((x >>> 51).truncate 32).zeroExtend 64 * 19#64 = acc + (x >>> 51) * 19#64 := by
  congr 1
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hgt : 64 ≤ 51 + i := by omega
    simp [h32, BitVec.getLsbD_of_ge x (51 + i) hgt]

/-- Commuted `umaddl` variant `(x >>> 51).truncate 32.zeroExtend 64 * 19#64 + acc`. -/
theorem umaddl_ushr51_19_comm (acc x : BitVec 64) :
    ((x >>> 51).truncate 32).zeroExtend 64 * 19#64 + acc = acc + (x >>> 51) * 19#64 := by
  rw [BitVec.add_comm, umaddl_ushr51_19]

/-- For `s + 8 ≤ 51`, shifting `u` right by `s` and truncating to 8 bits ignores bits `51..63`,
    matching `((u &&& mask51) >>> s).truncate 8`. -/
theorem hwByte_shift_mask51 (u : BitVec 64) (s : Nat) (hs : s + 8 ≤ 51) :
    (u >>> s).truncate 8 = ((u &&& mask51) >>> s).truncate 8 := by
  have hm : ∀ k : Fin 51, mask51.getLsbD k.val = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hsb : s + b < 51 := by omega
  have hm1 := hm ⟨s + b, hsb⟩
  simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and, hb, hm1]

/-- Seam byte 6 (`lsr x17, u0, #48; bfi w17, w_u1, #3, #29`). -/
theorem hwByte6_bfi_eq (u0 u1 : BitVec 64) :
    ((((u0 >>> 48).truncate 32 &&& 0x7#32) ||| ((u1.truncate 32 &&& 0x1fffffff#32) <<< 3)).zeroExtend 64).truncate 8 =
      (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Seam byte 12 (`ubfx x16, u1, #45, #6; orr w11, w16, w_u2, lsl #6`). -/
theorem hwByte12_ubfx_eq (u1 u2 : BitVec 64) :
    (((((u1 >>> 45) &&& 0x3f#64).truncate 32 ||| (u2.truncate 32 <<< 6))).zeroExtend 64).truncate 8 =
      (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Seam byte 19 (`ubfx x15, u2, #50, #1; orr w12, w15, w_u3, lsl #1`). -/
theorem hwByte19_ubfx_eq (u2 u3 : BitVec 64) :
    (((((u2 >>> 50) &&& 0x1#64).truncate 32 ||| (u3.truncate 32 <<< 1))).zeroExtend 64).truncate 8 =
      (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Seam byte 25 (`ubfx x14, u3, #47, #4; orr w11, w14, w_u4, lsl #4`). -/
theorem hwByte25_ubfx_eq (u3 u4 : BitVec 64) :
    (((((u3 >>> 47) &&& 0xf#64).truncate 32 ||| (u4.truncate 32 <<< 4))).zeroExtend 64).truncate 8 =
      (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Top byte 31 (`ubfx x9, u4, #44, #7`). -/
theorem hwByte31_ubfx_eq (u4 : BitVec 64) :
    (((u4 >>> 44) &&& 0x7f#64)).truncate 8 = (((u4 &&& mask51) >>> 44)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Seam byte 6 (`lsr x17, u0, #48; bfi w17, w_u1, #3, #29`) in `sym_step` normal form. -/
theorem hwByte6_bfi_sym_eq (u0 u1 : BitVec 64) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (if (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = true then
            BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 u1) <<< 3))
          else
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (u0 >>> 48)) &&&
                    ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1) <<< 3) |||
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 u1) &&&
                      BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)) <<<
                    3))))) =
      (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8 := by
  have hne : (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false := rfl
  rw [hne]
  dsimp only [ Nat.shiftLeft ]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Seam byte 12 (`ubfx x16, u1, #45, #6; orr w11, w16, w_u2, lsl #6`) in `sym_step` normal form. -/
theorem hwByte12_ubfx_sym_eq (u1 u2 : BitVec 64) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 (u1 >>> 45 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1))) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 u2 <<< 6)))) =
      (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8 := by
  dsimp only [Nat.shiftLeft]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Seam byte 19 (`ubfx x15, u2, #50, #1; orr w12, w15, w_u3, lsl #1`) in `sym_step` normal form. -/
theorem hwByte19_ubfx_sym_eq (u2 u3 : BitVec 64) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 (u2 >>> 50 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1))) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 u3 <<< 1)))) =
      (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8 := by
  dsimp only [Nat.shiftLeft]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Seam byte 25 (`ubfx x14, u3, #47, #4; orr w11, w14, w_u4, lsl #4`) in `sym_step` normal form. -/
theorem hwByte25_ubfx_sym_eq (u3 u4 : BitVec 64) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 (u3 >>> 47 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1))) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 u4 <<< 4)))) =
      (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8 := by
  dsimp only [Nat.shiftLeft]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- Top byte 31 (`ubfx x9, u4, #44, #7`) in `sym_step` normal form. -/
theorem hwByte31_ubfx_sym_eq (u4 : BitVec 64) :
    BitVec.truncate 8 (u4 >>> 44 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)) =
      (((u4 &&& mask51) >>> 44)).truncate 8 := by
  dsimp only [Nat.shiftLeft]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-! ## 3. `FieldElement51::to_bytes` & `<[u8] as ConstantTimeEq>::ct_eq` -/

/-- Low byte 0 (`strb w_u0`): truncating to 8 bits ignores bits `51..63`. -/
theorem hwByte0_mask51 (u0 : BitVec 64) :
    u0.truncate 8 = (u0 &&& mask51).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51]

/-- 32-bit trunc-zext wrapper on `strb w_reg` when `sym_step` produces `(x.truncate 32).zeroExtend 64`. -/
theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem zext64_trunc32_19 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := rfl

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem writeOptSlice_single {α : Type} :
    ∀ (obs : List α) (off : Nat) (x : α), off < obs.length →
      obs.take off ++ [x] ++ obs.drop (off + 1) = obs.set off x
  | [], _, _, h => by simp at h
  | _ :: xs, 0, x, _ => rfl
  | y :: xs, off + 1, x, h => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.set_cons_succ]
    exact congrArg (y :: ·) (writeOptSlice_single xs off x (by simp at h; omega))

private theorem writeRW_byte32 (outPtr : BitVec 64) (obs : List (Option (BitVec 8)))
    (off : BitVec 64) (b : BitVec 8) (hlen : obs.length = 32) (hoff : off.toNat < 32) :
    VDec.Extract.writeRWRegions [(outPtr, obs)] (outPtr + off) [b] =
      some [(outPtr, obs.set off.toNat (some b))] := by
  simp only [VDec.Extract.writeRWRegions, VDec.Extract.writeOptSlice, bv64_add_sub_cancel_left,
    List.length_singleton, hlen, show off.toNat + 1 ≤ 32 by omega, decide_true, ↓reduceIte,
    List.map_cons, List.map_nil]
  rw [writeOptSlice_single obs off.toNat (some b) (by omega)]

private theorem writeRW_byte32_zero (outPtr : BitVec 64) (obs : List (Option (BitVec 8)))
    (b : BitVec 8) (hlen : obs.length = 32) :
    VDec.Extract.writeRWRegions [(outPtr, obs)] outPtr [b] =
      some [(outPtr, obs.set 0 (some b))] := by
  have h := writeRW_byte32 outPtr obs 0#64 b hlen (by decide)
  rwa [BitVec.add_zero] at h

private theorem trunc8_trunc32 (x : BitVec 64) : (x.truncate 32).truncate 8 = x.truncate 8 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide)]

private theorem bv8_eq_of_bits {x y : BitVec 8}
    (h : ∀ b < 8, x.getLsbD b = y.getLsbD b) : x = y :=
  BitVec.eq_of_getLsbD_eq h

private theorem vdecByte6_eq (u0 u1 : BitVec 64) :
    (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
        ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8 =
      (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8 := by
  dsimp only [Arm64.evalBitfield]; apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51, show (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false from rfl]

private theorem vdecByte12_eq (u1 u2 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8 =
      (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

private theorem vdecByte19_eq (u2 u3 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8 =
      (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

private theorem vdecByte25_eq (u3 u4 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8 =
      (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

private theorem vdecByte31_eq (u4 : BitVec 64) :
    (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8 =
      ((u4 &&& mask51) >>> 44).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

private theorem field51ToBytesPure_eval (outPtr inPtr : BitVec 64) (fe : Fe51)
    (hno : ∀ off w, 0 < w → off + w ≤ 40 → ¬ ((inPtr + BitVec.ofNat 64 off - outPtr).toNat + w ≤ 32)) :
    GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesPure
      [(inPtr, fe51Bytes fe)] outPtr inPtr [VDec.Extract.RWRegion.uninit outPtr 32] =
      some [VDec.Extract.RWRegion.init outPtr (fe51ToBytesPure fe)] := by
  have hlen : (fe51Bytes fe).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
  have hr32 : VDec.Extract.readStateMem [(inPtr, fe51Bytes fe)] [VDec.Extract.RWRegion.uninit outPtr 32] (inPtr + 0x20#64) .X64 =
      some (Arm64.leBytes64 fe.l4) := by
    have h0 := hno 32 8 (by decide) (by decide)
    simp only [VDec.Extract.readStateMem, VDec.Extract.readRWRegions, VDec.Extract.RWRegion.uninit,
      Arm64.MemWidth.bytes, List.length_replicate, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
      VDec.Extract.readMemRegions, hlen, bv64_add_sub_cancel_left,
      show (0x20#64 : BitVec 64).toNat = 32 from rfl, show 32 + 8 ≤ 40 by decide, decide_true]
    simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
  have hr0 : VDec.Extract.readStateMem16 [(inPtr, fe51Bytes fe)] [VDec.Extract.RWRegion.uninit outPtr 32] inPtr =
      some (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) := by
    have h0 := hno 0 16 (by decide) (by decide); simp only [BitVec.add_zero] at h0
    simp only [VDec.Extract.readStateMem16, VDec.Extract.readRWRegions16, VDec.Extract.RWRegion.uninit,
      List.length_replicate, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
      VDec.Extract.readMemRegions16, hlen, BitVec.sub_self,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_add, show 16 ≤ 40 by decide, decide_true]
    simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
  have hr16 : VDec.Extract.readStateMem16 [(inPtr, fe51Bytes fe)] [VDec.Extract.RWRegion.uninit outPtr 32] (inPtr + 0x10#64) =
      some (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3) := by
    have h0 := hno 16 16 (by decide) (by decide)
    simp only [VDec.Extract.readStateMem16, VDec.Extract.readRWRegions16, VDec.Extract.RWRegion.uninit,
      List.length_replicate, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
      VDec.Extract.readMemRegions16, hlen, bv64_add_sub_cancel_left,
      show (0x10#64 : BitVec 64).toNat = 16 from rfl, show 16 + 16 ≤ 40 by decide, decide_true]
    simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
  unfold GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesPure
    GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesPureBlk0
    GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesPureBlk1
    GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesPureBlk2
  dsimp (config := { zetaHave := true }) only
  simp only [hr32, hr0, hr16, bind, Option.bind,
    show (0x13#32 : BitVec 32).zeroExtend 64 = 19#64 from rfl,
    show ∀ u v : BitVec 64, (Arm64.leBytes64 u ++ Arm64.leBytes64 v).take 8 = Arm64.leBytes64 u by
      intro u v; simp [Arm64.leBytes64],
    show ∀ u v : BitVec 64, (Arm64.leBytes64 u ++ Arm64.leBytes64 v).drop 8 = Arm64.leBytes64 v by
      intro u v; simp [Arm64.leBytes64],
    Carbon.Pure.word64OfBytesLE_leBytes64, umaddl_ushr51_19]
  simp only [VDec.Extract.RWRegion.uninit]
  simp (discharger := first | simp | decide) only [writeRW_byte32_zero, writeRW_byte32]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, List.replicate, List.set,
    VDec.Extract.RWRegion.init, List.map_cons, List.map_nil,
    fe51ToBytesPure, fe51CanonLimbs, fe51CanonFromWeak, fe51Quot, fe51WeakReduce, packLimbs51ToBytes32,
    trunc8_trunc32, trunc8_zext64_trunc32, ← hwByte0_mask51,
    ← hwByte_shift_mask51 _ 8 (by decide), ← hwByte_shift_mask51 _ 16 (by decide),
    ← hwByte_shift_mask51 _ 24 (by decide), ← hwByte_shift_mask51 _ 32 (by decide),
    ← hwByte_shift_mask51 _ 40 (by decide), vdecByte6_eq,
    ← hwByte_shift_mask51 _ 5 (by decide), ← hwByte_shift_mask51 _ 13 (by decide),
    ← hwByte_shift_mask51 _ 21 (by decide), ← hwByte_shift_mask51 _ 29 (by decide),
    ← hwByte_shift_mask51 _ 37 (by decide), vdecByte12_eq,
    ← hwByte_shift_mask51 _ 2 (by decide), ← hwByte_shift_mask51 _ 10 (by decide),
    ← hwByte_shift_mask51 _ 18 (by decide), ← hwByte_shift_mask51 _ 26 (by decide),
    ← hwByte_shift_mask51 _ 34 (by decide), ← hwByte_shift_mask51 _ 42 (by decide), vdecByte19_eq,
    ← hwByte_shift_mask51 _ 7 (by decide), ← hwByte_shift_mask51 _ 15 (by decide),
    ← hwByte_shift_mask51 _ 23 (by decide), ← hwByte_shift_mask51 _ 31 (by decide),
    ← hwByte_shift_mask51 _ 39 (by decide), vdecByte25_eq,
    ← hwByte_shift_mask51 _ 4 (by decide), ← hwByte_shift_mask51 _ 12 (by decide),
    ← hwByte_shift_mask51 _ 20 (by decide), ← hwByte_shift_mask51 _ 28 (by decide),
    ← hwByte_shift_mask51 _ 36 (by decide), vdecByte31_eq]
  rfl

theorem fe51_to_bytes_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom.id)
      (CodeAtomLoaded
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
        pl)
      (fe51ToBytesSpec outPtr inPtr dqIn fe) := by
  by_cases hwide : Fe51Wide fe
  · have hst := VDec.Extract.liftFnAtom_extractState_sret_void_sound
      (onExit := onExit) (pl := pl)
      rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesMachCFG
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesHints
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesIR
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesStateProg
      1
      (fun rb => rb.x8 = outPtr ∧ rb.x0 = inPtr ∧
        ∀ off w, 0 < w → off + w ≤ 40 → ¬ ((inPtr + BitVec.ofNat 64 off - outPtr).toNat + w ≤ 32))
      (fun _ => [(inPtr, dqIn, fe51Bytes fe)])
      (fun _ => [VDec.Extract.RWRegion.uninit outPtr 32])
      (fun _ => [VDec.Extract.RWRegion.init outPtr (fe51ToBytesPure fe)])
      Carbon.Entails.rfl
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytes_decompiled
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytes_all64
      rfl rfl rfl
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytes_extractState
      {}
      (fun rb ⟨hx8, hx0, hno⟩ => by
        rw [show VDec.Lift.readCallArgValsSret rb 1 = [.i64 rb.x8, .i64 rb.x0] from rfl, hx8, hx0]
        exact GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesPure_eq_some _ _ _ _ _
          (field51ToBytesPure_eval outPtr inPtr fe hno))
    refine VDec.Extract.abiCallOk_of_stateVoid_spec_conseq (by dsimp only [fe51ToBytesSpec]; decide) ?_ ?_ hst
    · intro rb; dsimp only [fe51ToBytesSpec]
      apply Carbon.pure_sepConj_elim_left; rintro ⟨hx8, hx0, _, _, _⟩
      have hlen : (fe51Bytes fe).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
      refine Carbon.Entails.trans (Carbon.sepConj_mono_left _ (VDec.Extract.ptsToUninit_to_rwBytesOwn outPtr 32)) ?_
      refine Carbon.Entails.trans (Carbon.sepAnd_intro
        (VDec.Extract.rwBytesOwn_ptsTo_noOverlap outPtr (List.replicate 32 none) inPtr dqIn (fe51Bytes fe))
        Carbon.Entails.rfl) ?_
      rw [Carbon.pers_and_eq_sepConj]; apply Carbon.pure_sepConj_elim_left; intro hno
      refine Carbon.pure_sepConj_intro_left ⟨hx8, hx0,
        fun off w hw hle => by simpa [hlen] using hno off w hw (by omega)⟩ ?_
      dsimp only [VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn, VDec.Extract.RWRegion.uninit]
      sep_perm
    · intro _ _
      dsimp only [fe51ToBytesSpec, VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn, VDec.Extract.RWRegion.init]
      rw [← fe51ToBytesPure_eq_natToLeBytes hwide]
      refine Carbon.Entails.trans (Carbon.sepConj_mono_left _ (Carbon.sepConj_mono_left _
        (VDec.Extract.rwBytesOwn_to_ptsTo outPtr (fe51ToBytesPure fe)))) ?_
      sep_perm
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [fe51ToBytesSpec]; sym_open_inv as ⟨_, _, hw, _, _⟩
    exact False.elim (hwide hw)

#derive_fn_specs sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes"
  from fe51_to_bytes_atom_ok as fe51_to_bytes_sym_ok

theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private def subtleCtEqCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG.symSigs
    [fun s => s = VDec.Lift.abiCallSpec 1 1 subtleBlackBoxU8Spec]

private theorem ir_csinc_ne_bb (a b : BitVec 8) :
    ((if Arm64.ConditionHolds .NE (Carbon.subPState (a.zeroExtend 32) (b.zeroExtend 32)) then
        0#32 else 0#32 + 1#32).zeroExtend 64 |>.truncate 8 |>.zeroExtend 64) =
      if a == b then 1#64 else 0#64 := by
  rw [Carbon.conditionHolds_NE_subPState]
  by_cases h : a = b
  · subst h; simp
  · simp [h, bne_iff_ne.mpr (fun (heq : a.zeroExtend 32 = b.zeroExtend 32) =>
      h (by simpa using congrArg (BitVec.truncate 8) heq))]

private theorem regsOfArgs_1 (x : BitVec 64) : (VDec.Lift.regsOfArgs [.i64 x]).x0 = x := rfl
private theorem ir_and32_ite64 (c1 c2 : Bool) : ((if c1 then (1#32 : BitVec 32) else 0#32) &&& (if c2 then (1#64 : BitVec 64) else 0#64).truncate 32) = if (c1 && c2) then 1#32 else 0#32 := by cases c1 <;> cases c2 <;> rfl
private theorem ir_and32_ite32 (c1 c2 : Bool) : ((if c1 then (1#32 : BitVec 32) else 0#32) &&& (if c2 then (1#32 : BitVec 32) else 0#32)) = if (c1 && c2) then 1#32 else 0#32 := by cases c1 <;> cases c2 <;> rfl
private theorem ir_trunc32_zext64_ite (c : Bool) : ((if c then (1#32 : BitVec 32) else 0#32).zeroExtend 64).truncate 32 = if c then 1#32 else 0#32 := by cases c <;> rfl
private theorem ir_trunc32_ite64 (c : Bool) : (if c then (1#64 : BitVec 64) else 0#64).truncate 32 = if c then 1#32 else 0#32 := by cases c <;> rfl
private theorem ir_and32_imm1_bb (c : Bool) : ((((if c then (1#32 : BitVec 32) else 0#32) &&& 1#32).zeroExtend 64).truncate 8).zeroExtend 64 = if c then 1#64 else 0#64 := by cases c <;> rfl
private theorem list_beq_cons (a b : BitVec 8) (xs ys : List (BitVec 8)) : ((a :: xs) == (b :: ys)) = ((a == b) && (xs == ys)) := rfl
private theorem list_beq_nil : (([] : List (BitVec 8)) == []) = true := rfl
private theorem ptsTo_singleton_eq_u8 (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) : ptsTo p dq [b] = Carbon.ptsToU8 p dq b := rfl

set_option maxHeartbeats 800000 in
private theorem subtle_ct_eq_ir_ok (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) :
    VDec.IR.IRFnOk GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR
      (subtleCtEqCallees pl)
      (VDec.Lift.abiCallSpec 2 1 (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB)) := by
  apply VDec.Lift.irFnOk_abi2; intro ab a0 a1
  apply VDec.Lift.irReaches_noAllocas rfl
  dsimp only [subtleCtEq32Spec]
  apply VDec.IR.IRReaches.unpack_pure Carbon.Entails.rfl
  rintro ⟨hx0, hx1, hlenA, hlenB, _, _⟩
  subst hx0 hx1
  rcases list_len32_expand hlenA with
    ⟨a0', a1', a2', a3', a4', a5', a6', a7', a8', a9', a10', a11', a12', a13', a14', a15',
     a16', a17', a18', a19', a20', a21', a22', a23', a24', a25', a26', a27', a28', a29', a30', a31', rfl⟩
  rcases list_len32_expand hlenB with
    ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', b12', b13', b14', b15',
     b16', b17', b18', b19', b20', b21', b22', b23', b24', b25', b26', b27', b28', b29', b30', b31', rfl⟩
  rw [ptsTo_bytes32_eq a0, ptsTo_bytes32_eq a1]
  dsimp only [ptsToBytes32]; simp only [ptsTo_singleton_eq_u8]
  ir_enter
  repeat (
    ir_steps
    apply VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 1 1 subtleBlackBoxU8Spec) rfl
      (by dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre,
            subtleBlackBoxU8Spec]
          exact Carbon.Entails.of_eq (Carbon.emp_sepConj _).symm)
    intro _
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost,
      subtleBlackBoxU8Spec]
    rw [regsOfArgs_1]
    apply VDec.IR.wpOps.pure_left; intro _)
  ir_steps
  ir_enter
  repeat (
    ir_steps
    apply VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 1 1 subtleBlackBoxU8Spec) rfl
      (by dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre,
            subtleBlackBoxU8Spec]
          exact Carbon.Entails.of_eq (Carbon.emp_sepConj _).symm)
    intro _
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost,
      subtleBlackBoxU8Spec]
    rw [regsOfArgs_1]
    apply VDec.IR.wpOps.pure_left; intro _)
  ir_steps
  refine ⟨VDec.Lift.abiCallSpec 1 1 subtleBlackBoxU8Spec, _, rfl,
    by dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre,
         subtleBlackBoxU8Spec]
       exact Carbon.Entails.of_eq (Carbon.emp_sepConj _).symm,
    fun rv => ?_⟩
  rcases rv with _ | ⟨r0 | _ | _ | _, _ | _⟩ <;>
    try (dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost]; exact Carbon.pure_sepConj_elim_left False.elim)
  dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost,
    subtleBlackBoxU8Spec]
  rw [regsOfArgs_1]
  apply Carbon.pure_sepConj_elim_left; intro hr0
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_perm)
  simp only [ir_csinc_ne_bb] at *
  set_option linter.unusedSimpArgs false in
  simp only [*, ir_and32_ite64, ir_and32_ite32, ir_trunc32_zext64_ite, ir_trunc32_ite64,
    ir_and32_imm1_bb, list_beq_cons, list_beq_nil, Bool.and_true, Bool.and_assoc]

theorem subtle_ct_eq_32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8))
    (hven :
      ∀ off ∈ ctEqCallOffsets,
        pl.veneerAt
          rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id
          off = none)
    (hsym :
      pl.symAddr subtleBlackBoxU8Sym =
        pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
      (CodeAtomLoaded
          rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
          pl ∗
        CodeAtomLoaded
          rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
          pl)
      (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB) := by
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack
    rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR
    (subtleCtEqCallees pl)
    (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB)
    2 1 16
    (Carbon.sepConj_elim_left _ _)
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_decompiled
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_all64
    rfl rfl rfl rfl {} ?_
    (subtle_ct_eq_ir_ok pl ptrA ptrB dqA dqB bsA bsB)
  refine VDec.Lift.calleeAbiEnv_ofList fun i P hi => ?_
  rcases i with _ | i
  · cases hi
    refine VDec.Lift.calleeEntryOk_abi rfl ?_ ?_
    · intro r hr _ _; exact hven r.offset (by
        have : ∀ x ∈ rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.relocs,
            x.offset ∈ ctEqCallOffsets := by decide
        exact this r hr)
    · intro irSpec hspec; subst hspec
      refine ⟨subtleBlackBoxU8Spec, rfl, {}, by decide, ?_⟩
      rw [show pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
        pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id from hsym]
      exact AbiCallOk.mono_ctx (Carbon.sepConj_elim_right _ _) (subtle_black_box_u8_atom_ok onExit pl)
  · cases i <;> simp at hi

end LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
