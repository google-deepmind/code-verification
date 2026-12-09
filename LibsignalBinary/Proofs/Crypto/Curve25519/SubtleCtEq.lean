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
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs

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
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 emp Entails
  step_atom_tail_jump26_conseq
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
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
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt AtomVeneersLoaded
  fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt_conseq)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51PtsToPair64 fe51Bytes_eq_ptsToPair64 fe51Bytes_split_pair64 ptsToUninit32_split_bytes
  atomVeneersLoaded_of_offsets sret1_readArgs c1_readArgs c2_readArgs c_readRets1
  subtleBlackBoxU8CallSpec wpOps_call_bb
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
    rw [AtomSep.ptsTo_append (by simp; omega)]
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
  rw [AtomSep.ptsTo_append (by simp),
      AtomSep.ptsTo_append (by simp),
      AtomSep.ptsTo_append (by simp)]
  change (ptsTo ptr dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
    (ptsTo (ptr + 8#64) dq [b8, b9, b10, b11, b12, b13, b14, b15] ∗
      (ptsTo ((ptr + 8#64) + 8#64) dq [b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo (((ptr + 8#64) + 8#64) + 8#64) dq [b24, b25, b26, b27, b28, b29, b30, b31]))) = _
  rw [ptsTo_bytes8_eq, ptsTo_bytes8_eq, ptsTo_bytes8_eq, ptsTo_bytes8_eq]
  dsimp only [ptsToBytes8, ptsToBytes32]
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]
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

private def fe51ToBytesCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : CallSpec :=
  CallSpec.sret1 (stackNeed := 0)
    (pre := fun x8 x0 =>
      ⌜x8 = outPtr ∧ x0 = inPtr ∧ Fe51Wide fe⌝ ∗
      ptsToUninit outPtr 32 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ =>
      ptsTo outPtr .full (natToLeBytes 32 (fe51ToFp fe)) ∗ ptsTo inPtr dqIn (fe51Bytes fe))

private theorem fe51ToBytes_chkSpec :
    VDec.V2.checkFnCallSpec
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesMachCFG
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesHints
      GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesIR
      (CallSig.sret 1 0 .sysv) = true := by
  decide

private theorem ptsToUninit32_halves (p : BitVec 64) :
    ptsToUninit p 32 ⊢ ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 := by
  exact AtomSep.Entails.of_eq (by
    rw [show (32 : Nat) = 16 + 16 from rfl, AtomSep.ptsToUninit_add (by decide)])

private theorem ptsToUninit16_split (p : BitVec 64) :
    ptsToUninit p 16 ⊢
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗
      ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1 ∗
      ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗
      ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 ∗
      ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗
      ptsToUninit (p + 10#64) 1 ∗ ptsToUninit (p + 11#64) 1 ∗
      ptsToUninit (p + 12#64) 1 ∗ ptsToUninit (p + 13#64) 1 ∗
      ptsToUninit (p + 14#64) 1 ∗ ptsToUninit (p + 15#64) 1 := by
  refine AtomSep.Entails.of_eq ?_
  conv => lhs; rw [show (16 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))))) from rfl]
  iterate 15 (rw [AtomSep.ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit16_split_16 (p : BitVec 64) :
    ptsToUninit (p + 16#64) 16 ⊢
      ptsToUninit (p + 16#64) 1 ∗ ptsToUninit (p + 17#64) 1 ∗
      ptsToUninit (p + 18#64) 1 ∗ ptsToUninit (p + 19#64) 1 ∗
      ptsToUninit (p + 20#64) 1 ∗ ptsToUninit (p + 21#64) 1 ∗
      ptsToUninit (p + 22#64) 1 ∗ ptsToUninit (p + 23#64) 1 ∗
      ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 1 ∗
      ptsToUninit (p + 26#64) 1 ∗ ptsToUninit (p + 27#64) 1 ∗
      ptsToUninit (p + 28#64) 1 ∗ ptsToUninit (p + 29#64) 1 ∗
      ptsToUninit (p + 30#64) 1 ∗ ptsToUninit (p + 31#64) 1 := by
  have h := ptsToUninit16_split (p + 16#64)
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ptsTo_join6 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 : BitVec 8) :
    ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗
    ptsTo (p + 2#64) .full [b2] ∗ ptsTo (p + 3#64) .full [b3] ∗
    ptsTo (p + 4#64) .full [b4] ∗ ptsTo (p + 5#64) .full [b5] ⊢
      ptsTo p .full [b0, b1, b2, b3, b4, b5] := by
  refine AtomSep.Entails.of_eq ?_
  change _ = ptsTo p .full ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ [b5])))))
  iterate 5 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_join9_7 (p : BitVec 64) (b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ptsTo (p + 7#64) .full [b7] ∗ ptsTo (p + 8#64) .full [b8] ∗
    ptsTo (p + 9#64) .full [b9] ∗ ptsTo (p + 10#64) .full [b10] ∗
    ptsTo (p + 11#64) .full [b11] ∗ ptsTo (p + 12#64) .full [b12] ∗
    ptsTo (p + 13#64) .full [b13] ∗ ptsTo (p + 14#64) .full [b14] ∗
    ptsTo (p + 15#64) .full [b15] ⊢
      ptsTo (p + 7#64) .full [b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  refine AtomSep.Entails.of_eq ?_
  change _ = ptsTo (p + 7#64) .full ([b7] ++ ([b8] ++ ([b9] ++ ([b10] ++ ([b11] ++ ([b12] ++ ([b13] ++ ([b14] ++ [b15]))))))))
  iterate 8 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_join16_16 (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ptsTo (p + 16#64) .full [b0] ∗ ptsTo (p + 17#64) .full [b1] ∗
    ptsTo (p + 18#64) .full [b2] ∗ ptsTo (p + 19#64) .full [b3] ∗
    ptsTo (p + 20#64) .full [b4] ∗ ptsTo (p + 21#64) .full [b5] ∗
    ptsTo (p + 22#64) .full [b6] ∗ ptsTo (p + 23#64) .full [b7] ∗
    ptsTo (p + 24#64) .full [b8] ∗ ptsTo (p + 25#64) .full [b9] ∗
    ptsTo (p + 26#64) .full [b10] ∗ ptsTo (p + 27#64) .full [b11] ∗
    ptsTo (p + 28#64) .full [b12] ∗ ptsTo (p + 29#64) .full [b13] ∗
    ptsTo (p + 30#64) .full [b14] ∗ ptsTo (p + 31#64) .full [b15] ⊢
      ptsTo (p + 16#64) .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  refine AtomSep.Entails.of_eq ?_
  change _ = ptsTo (p + 16#64) .full ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ ([b5] ++ ([b6] ++ ([b7] ++
    ([b8] ++ ([b9] ++ ([b10] ++ ([b11] ++ ([b12] ++ ([b13] ++ ([b14] ++ [b15])))))))))))))))
  iterate 15 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_reassemble_32 (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5] ∗ ptsTo (p + 6#64) .full [b6] ∗
    ptsTo (p + 7#64) .full [b7, b8, b9, b10, b11, b12, b13, b14, b15] ∗
    ptsTo (p + 16#64) .full [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ⊢
      ptsTo p .full
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  refine AtomSep.Entails.of_eq ?_
  change _ = ptsTo p .full
    ([b0, b1, b2, b3, b4, b5] ++ ([b6] ++ ([b7, b8, b9, b10, b11, b12, b13, b14, b15] ++
     [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])))
  iterate 3 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_cons, List.length_nil, Nat.zero_add, BitVec.add_assoc]; rfl

private theorem fe51_to_bytes_v2_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    CodeAtomLoaded
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
        pl ⊢
      FnSpecAt onExit
        (pl.atomAddr
          rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom.id)
        (fe51ToBytesCallSpec outPtr inPtr dqIn fe) := by
  refine VDec.V2.liftFn_sound_decompiled_noRelocs
    rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
    GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesMachCFG
    GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesHints
    GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytesIR
    (fe51ToBytesCallSpec outPtr inPtr dqIn fe)
    AtomSep.Entails.rfl
    GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytes_decompiled
    ?_
    (hchkSpec := fe51ToBytes_chkSpec)
  dsimp only [fe51ToBytesCallSpec]
  v2_start as [#hctx [%hp [hout hin]]]
  rcases hp with ⟨rfl, rfl, hwide⟩
  iDestruct (ptsToUninit32_halves a0) with [hout] as [huLo huHi]
  iDestruct (ptsToUninit16_split a0) with [huLo] as
    [ho0 [ho1 [ho2 [ho3 [ho4 [ho5 [ho6 [ho7 [ho8 [ho9 [ho10 [ho11 [ho12 [ho13 [ho14 ho15]]]]]]]]]]]]]]]
  iDestruct (fe51Bytes_split_pair64 a1 dqIn fe) with [hin] as [hi0 [hi8 [hi16 [hi24 hi32]]]]
  wp_steps_dag
  rw [show a1 + BitVec.ofNat 64 (16 + 8) = (a1 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_steps_dag
  dsimp only [GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytes_ir_0]
  wp_jump
  wp_steps_dag
  dsimp only [GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytes_ir_1]
  wp_jump
  iDestruct (ptsTo_join6 a0 ..) with [ho0 ho1 ho2 ho3 ho4 ho5] as h0_5
  iDestruct (ptsTo_join9_7 a0 ..) with [ho7 ho8 ho9 ho10 ho11 ho12 ho13 ho14 ho15] as h7_15
  iDestruct (ptsToUninit16_split_16 a0) with [huHi] as
    [ho16 [ho17 [ho18 [ho19 [ho20 [ho21 [ho22 [ho23 [ho24 [ho25 [ho26 [ho27 [ho28 [ho29 [ho30 ho31]]]]]]]]]]]]]]]
  wp_steps_dag
  dsimp only [GeneratedLean.VDec.Field51ToBytesDecomp.field51ToBytes_ir_2]
  wp_jump
  wp_steps_dag
  wp_ret
  iDestruct (ptsTo_join16_16 a0 ..) with
    [ho16 ho17 ho18 ho19 ho20 ho21 ho22 ho23 ho24 ho25 ho26 ho27 ho28 ho29 ho30 ho31] as h16_31
  iDestruct (ptsTo_reassemble_32 a0 ..) with [h0_5 ho6 h7_15 h16_31] as hOut
  have hweak : Fe51.mk d0 d1 d3 d4 d2 = fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4 := by
    simp only [fe51WeakReduce, mask51, hd0, hd1, hd2, hd3, hd4,
      show (51 % 64 : Nat) = 51 from rfl,
      show (0x13#32 : BitVec 32).zeroExtend 64 = 19#64 from rfl,
      umaddl_ushr51_19]
  have hcanon : Fe51.mk (d5 &&& mask51) (d7 &&& mask51) (d11 &&& mask51)
      (d12 &&& mask51) (d13 &&& mask51) = fe51CanonLimbs fe := by
    dsimp only [fe51CanonLimbs]
    rw [← hweak]
    simp only [fe51CanonFromWeak, fe51Quot, mask51, hd5, hd7, hd11, hd12, hd13,
      show (51 % 64 : Nat) = 51 from rfl,
      show (0x13#32 : BitVec 32).zeroExtend 64 = 19#64 from rfl,
      umaddl_ushr51_19]
  iSplitR [hi0 hi8 hi16 hi24 hi32]
  · rw [← fe51ToBytesPure_eq_natToLeBytes hwide]
    dsimp only [fe51ToBytesPure]
    rw [← hcanon]
    dsimp only [packLimbs51ToBytes32]
    rw [hd6, hd8, hd9, hd10, hd14, hd15, hd16, hd17, hd18, hd19, hd20, hd21]
    simp only [
      show (16 % 64 : Nat) = 16 from rfl, show (48 % 64 : Nat) = 48 from rfl,
      show (32 % 64 : Nat) = 32 from rfl, show (40 % 64 : Nat) = 40 from rfl,
      show (26 % 64 : Nat) = 26 from rfl, show (42 % 64 : Nat) = 42 from rfl,
      show (15 % 64 : Nat) = 15 from rfl, show (20 % 64 : Nat) = 20 from rfl,
      show (28 % 64 : Nat) = 28 from rfl, show (36 % 64 : Nat) = 36 from rfl,
      trunc8_zext64_trunc32, ← hwByte0_mask51,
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
    iExact hOut
  · rw [fe51Bytes_eq_ptsToPair64]; dsimp only [fe51PtsToPair64]
    rw [show (a1 + 16#64) + 8#64 = a1 + BitVec.ofNat 64 (16 + 8) by rw [BitVec.add_assoc]; rfl]
    iFrame

theorem fe51_to_bytes_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom.id)
      (CodeAtomLoaded
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
        pl)
      (fe51ToBytesSpec outPtr inPtr dqIn fe) := by
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl)
    (fe51_to_bytes_v2_ok onExit pl outPtr inPtr dqIn fe)
  dsimp only [fe51ToBytesSpec, fe51ToBytesCallSpec, CallSpec.sret1]
  rw [sret1_readArgs]
  dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iStart as [%hp [hout hin]]
  rcases hp with ⟨hx8, hx0, hwide, _, _⟩
  iSplitL []; · iPureIntro; exact ⟨hx8, hx0, hwide⟩
  iFrame!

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

private def subtleCtEq32CallSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) : CallSpec :=
  CallSpec.fn2 (stackNeed := 64)
    (pre := fun x0 x1 =>
      ⌜x0 = ptrA ∧ x1 = ptrB ∧ bsA.length = 32 ∧ bsB.length = 32⌝ ∗
      ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
    (post := fun _ _ ret =>
      ⌜ret = if bsA == bsB then 1#64 else 0#64⌝ ∗
      ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)

private theorem subtleCtEq_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR
      (CallSig.c 2 1 64 .sysv).argLocs
      (CallSig.c 2 1 64 .sysv).retLocs = true := by
  decide

private theorem ir_trunc32_zext64_32 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ir_trunc32_zext64_8 (x : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = BitVec.zeroExtend 32 x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ir_zext64_zext32_8 (x : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x) = BitVec.zeroExtend 64 x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ir_csinc_ne_bb (a b : BitVec 8) :
    ((if Arm64.ConditionHolds .NE (AtomSep.subPState (a.zeroExtend 32) (b.zeroExtend 32)) then
        0#32 else 1#32).zeroExtend 64 |>.truncate 8 |>.zeroExtend 64) =
      if a == b then 1#64 else 0#64 := by
  rw [AtomSep.conditionHolds_NE_subPState]
  by_cases h : a = b
  · subst h; simp
  · simp [h, bne_iff_ne.mpr (fun (heq : a.zeroExtend 32 = b.zeroExtend 32) =>
      h (by simpa using congrArg (BitVec.truncate 8) heq))]

private theorem ir_and32_ite64 (c1 c2 : Bool) : ((if c1 then (1#32 : BitVec 32) else 0#32) &&& (if c2 then (1#64 : BitVec 64) else 0#64).truncate 32) = if (c1 && c2) then 1#32 else 0#32 := by cases c1 <;> cases c2 <;> rfl
private theorem ir_and32_ite32 (c1 c2 : Bool) : ((if c1 then (1#32 : BitVec 32) else 0#32) &&& (if c2 then (1#32 : BitVec 32) else 0#32)) = if (c1 && c2) then 1#32 else 0#32 := by cases c1 <;> cases c2 <;> rfl
private theorem ir_trunc32_zext64_ite (c : Bool) : ((if c then (1#32 : BitVec 32) else 0#32).zeroExtend 64).truncate 32 = if c then 1#32 else 0#32 := by cases c <;> rfl
private theorem ir_trunc32_ite64 (c : Bool) : (if c then (1#64 : BitVec 64) else 0#64).truncate 32 = if c then 1#32 else 0#32 := by cases c <;> rfl
private theorem ir_and32_imm1_bb (c : Bool) : ((((if c then (1#32 : BitVec 32) else 0#32) &&& 1#32).zeroExtend 64).truncate 8).zeroExtend 64 = if c then 1#64 else 0#64 := by cases c <;> rfl
private theorem list_beq_cons (a b : BitVec 8) (xs ys : List (BitVec 8)) : ((a :: xs) == (b :: ys)) = ((a == b) && (xs == ys)) := rfl
private theorem list_beq_nil : (([] : List (BitVec 8)) == []) = true := rfl

private theorem ptsTo_bytes32_chunks4 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo ptr dq
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    (ptsTo ptr dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
     ptsTo (ptr + 8#64) dq [b8, b9, b10, b11, b12, b13, b14, b15] ∗
     ptsTo (ptr + 16#64) dq [b16, b17, b18, b19, b20, b21, b22, b23] ∗
     ptsTo (ptr + 24#64) dq [b24, b25, b26, b27, b28, b29, b30, b31]) := by
  change ptsTo ptr dq
      ([b0, b1, b2, b3, b4, b5, b6, b7] ++
       ([b8, b9, b10, b11, b12, b13, b14, b15] ++
        ([b16, b17, b18, b19, b20, b21, b22, b23] ++
         [b24, b25, b26, b27, b28, b29, b30, b31]))) = _
  rw [AtomSep.ptsTo_append (by simp),
      AtomSep.ptsTo_append (by simp),
      AtomSep.ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, BitVec.add_assoc]; rfl

private theorem ptsTo_bytes8_split (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo ptr dq [b0, b1, b2, b3, b4, b5, b6, b7] ⊢
      ptsTo ptr dq [b0] ∗ ptsTo (ptr + 1#64) dq [b1] ∗
      ptsTo (ptr + 2#64) dq [b2] ∗ ptsTo (ptr + 3#64) dq [b3] ∗
      ptsTo (ptr + 4#64) dq [b4] ∗ ptsTo (ptr + 5#64) dq [b5] ∗
      ptsTo (ptr + 6#64) dq [b6] ∗ ptsTo (ptr + 7#64) dq [b7] :=
  AtomSep.Entails.of_eq (ptsTo_bytes8_eq ptr dq ..)

private theorem ptsTo_bytes8_join (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo ptr dq [b0] ∗ ptsTo (ptr + 1#64) dq [b1] ∗
    ptsTo (ptr + 2#64) dq [b2] ∗ ptsTo (ptr + 3#64) dq [b3] ∗
    ptsTo (ptr + 4#64) dq [b4] ∗ ptsTo (ptr + 5#64) dq [b5] ∗
    ptsTo (ptr + 6#64) dq [b6] ∗ ptsTo (ptr + 7#64) dq [b7] ⊢
      ptsTo ptr dq [b0, b1, b2, b3, b4, b5, b6, b7] :=
  AtomSep.Entails.of_eq (ptsTo_bytes8_eq ptr dq ..).symm

private theorem ptsTo_bytes8_split_8 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo (ptr + 8#64) dq [b0, b1, b2, b3, b4, b5, b6, b7] ⊢
      ptsTo (ptr + 8#64) dq [b0] ∗ ptsTo (ptr + 9#64) dq [b1] ∗
      ptsTo (ptr + 10#64) dq [b2] ∗ ptsTo (ptr + 11#64) dq [b3] ∗
      ptsTo (ptr + 12#64) dq [b4] ∗ ptsTo (ptr + 13#64) dq [b5] ∗
      ptsTo (ptr + 14#64) dq [b6] ∗ ptsTo (ptr + 15#64) dq [b7] := by
  have h := ptsTo_bytes8_split (ptr + 8#64) dq b0 b1 b2 b3 b4 b5 b6 b7
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ptsTo_bytes8_join_8 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo (ptr + 8#64) dq [b0] ∗ ptsTo (ptr + 9#64) dq [b1] ∗
    ptsTo (ptr + 10#64) dq [b2] ∗ ptsTo (ptr + 11#64) dq [b3] ∗
    ptsTo (ptr + 12#64) dq [b4] ∗ ptsTo (ptr + 13#64) dq [b5] ∗
    ptsTo (ptr + 14#64) dq [b6] ∗ ptsTo (ptr + 15#64) dq [b7] ⊢
      ptsTo (ptr + 8#64) dq [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h := ptsTo_bytes8_join (ptr + 8#64) dq b0 b1 b2 b3 b4 b5 b6 b7
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ptsTo_bytes8_split_16 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo (ptr + 16#64) dq [b0, b1, b2, b3, b4, b5, b6, b7] ⊢
      ptsTo (ptr + 16#64) dq [b0] ∗ ptsTo (ptr + 17#64) dq [b1] ∗
      ptsTo (ptr + 18#64) dq [b2] ∗ ptsTo (ptr + 19#64) dq [b3] ∗
      ptsTo (ptr + 20#64) dq [b4] ∗ ptsTo (ptr + 21#64) dq [b5] ∗
      ptsTo (ptr + 22#64) dq [b6] ∗ ptsTo (ptr + 23#64) dq [b7] := by
  have h := ptsTo_bytes8_split (ptr + 16#64) dq b0 b1 b2 b3 b4 b5 b6 b7
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ptsTo_bytes8_join_16 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo (ptr + 16#64) dq [b0] ∗ ptsTo (ptr + 17#64) dq [b1] ∗
    ptsTo (ptr + 18#64) dq [b2] ∗ ptsTo (ptr + 19#64) dq [b3] ∗
    ptsTo (ptr + 20#64) dq [b4] ∗ ptsTo (ptr + 21#64) dq [b5] ∗
    ptsTo (ptr + 22#64) dq [b6] ∗ ptsTo (ptr + 23#64) dq [b7] ⊢
      ptsTo (ptr + 16#64) dq [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h := ptsTo_bytes8_join (ptr + 16#64) dq b0 b1 b2 b3 b4 b5 b6 b7
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ptsTo_bytes8_split_24 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo (ptr + 24#64) dq [b0, b1, b2, b3, b4, b5, b6, b7] ⊢
      ptsTo (ptr + 24#64) dq [b0] ∗ ptsTo (ptr + 25#64) dq [b1] ∗
      ptsTo (ptr + 26#64) dq [b2] ∗ ptsTo (ptr + 27#64) dq [b3] ∗
      ptsTo (ptr + 28#64) dq [b4] ∗ ptsTo (ptr + 29#64) dq [b5] ∗
      ptsTo (ptr + 30#64) dq [b6] ∗ ptsTo (ptr + 31#64) dq [b7] := by
  have h := ptsTo_bytes8_split (ptr + 24#64) dq b0 b1 b2 b3 b4 b5 b6 b7
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ptsTo_bytes8_join_24 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo (ptr + 24#64) dq [b0] ∗ ptsTo (ptr + 25#64) dq [b1] ∗
    ptsTo (ptr + 26#64) dq [b2] ∗ ptsTo (ptr + 27#64) dq [b3] ∗
    ptsTo (ptr + 28#64) dq [b4] ∗ ptsTo (ptr + 29#64) dq [b5] ∗
    ptsTo (ptr + 30#64) dq [b6] ∗ ptsTo (ptr + 31#64) dq [b7] ⊢
      ptsTo (ptr + 24#64) dq [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h := ptsTo_bytes8_join (ptr + 24#64) dq b0 b1 b2 b3 b4 b5 b6 b7
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem subtleCtEq_chkCall_bb (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints 16 .sysv).checkCall
      (some 0) 1 1 subtleBlackBoxU8CallSpec.sig false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
        GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints 16 .sysv).symSimdSig 0).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs,
    subtleBlackBoxU8CallSpec, CallSpec.fn1]
  rfl

private theorem subtleCtEq_from5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} (R : SepProp)
    {post tailPost : List VDec.IR.Val → SepProp}
    (a0 a1 : BitVec 64) (dqA dqB : Dfrac) (c0 c21 c22 : Bool)
    (x25 x26 x27 x28 x29 x30 x31 y25 y26 y27 y28 y29 y30 y31 : BitVec 8)
    (hpost : ∀ retVals : List VDec.IR.Val,
      (CallSpec.listGetD (List.map VDec.V2.abiValOfVal retVals) 0 (.gpr 0#64)).as64 =
      (if (c22 && c21 && c0 &&
        ([x25, x26, x27, x28, x29, x30, x31] == [y25, y26, y27, y28, y29, y30, y31]))
        then 1#64 else 0#64) →
      (ptsTo (a1 + 25#64) dqB [y25] ∗
       ptsTo (a0 + 26#64) dqA [x26] ∗ ptsTo (a1 + 26#64) dqB [y26] ∗
       ptsTo (a0 + 27#64) dqA [x27] ∗ ptsTo (a1 + 27#64) dqB [y27] ∗
       ptsTo (a0 + 28#64) dqA [x28] ∗ ptsTo (a1 + 28#64) dqB [y28] ∗
       ptsTo (a0 + 29#64) dqA [x29] ∗ ptsTo (a1 + 29#64) dqB [y29] ∗
       ptsTo (a0 + 30#64) dqA [x30] ∗ ptsTo (a1 + 30#64) dqB [y30] ∗
       ptsTo (a0 + 31#64) dqA [x31] ∗ ptsTo (a1 + 31#64) dqB [y31] ∗ R) ⊢ post retVals) :
    (FnSpecAt onExit
        (pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek")
        subtleBlackBoxU8CallSpec ∗
     ptsTo (a1 + 25#64) dqB [y25] ∗
     ptsTo (a0 + 26#64) dqA [x26] ∗ ptsTo (a1 + 26#64) dqB [y26] ∗
     ptsTo (a0 + 27#64) dqA [x27] ∗ ptsTo (a1 + 27#64) dqB [y27] ∗
     ptsTo (a0 + 28#64) dqA [x28] ∗ ptsTo (a1 + 28#64) dqB [y28] ∗
     ptsTo (a0 + 29#64) dqA [x29] ∗ ptsTo (a1 + 29#64) dqB [y29] ∗
     ptsTo (a0 + 30#64) dqA [x30] ∗ ptsTo (a1 + 30#64) dqB [y30] ∗
     ptsTo (a0 + 31#64) dqA [x31] ∗ ptsTo (a1 + 31#64) dqB [y31] ∗ R) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
          GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints 16 .sysv)
        GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR allocaBase post
        5 [.i64 a1,
           .i64 ((if c21 then (1#32 : BitVec 32) else 0#32).zeroExtend 64),
           .i64 (if c0 then 1#64 else 0#64),
           .i64 (x25.zeroExtend 64),
           .i64 a0,
           .i64 ((if c22 then (1#32 : BitVec 32) else 0#32).zeroExtend 64)]
        tailPost := by
  have hchkBB := subtleCtEq_chkCall_bb pl
  have haddrBB : (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints 16 .sysv).symAddr 0 =
      pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" := rfl
  iStart as [#hbbCall [hb25 [ha26 [hb26 [ha27 [hb27 [ha28 [hb28 [ha29 [hb29 [ha30 [hb30 [ha31 [hb31 hR]]]]]]]]]]]]]]
  -- Block 5: 5 calls (bytes 25..29)
  iterate 5 (
    wp_steps_dag
    iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64])
  wp_steps_dag
  dsimp only [GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_ir_5]; wp_jump
  -- Block 6: 2 calls (bytes 30..31) + tailCall
  iterate 2 (
    wp_steps_dag
    iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64])
  wp_steps_dag
  wp_tail_call subtleBlackBoxU8CallSpec
  dsimp only [subtleBlackBoxU8CallSpec, CallSpec.fn1,
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR,
    CallSpec.a64, CallSpec.listGetD, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64, List.map]
  iSplitL []; · iPureIntro
  iSplitL []; · iPureIntro
  iIntros retVals %hr
  iModIntro
  iApply (hpost retVals ?_)
  · iFrame
  · set_option linter.unusedSimpArgs false in
    simp only [*, ir_trunc32_zext64_32, ir_trunc32_zext64_8, ir_zext64_zext32_8, ir_csinc_ne_bb,
      ir_and32_ite64, ir_and32_ite32, ir_trunc32_zext64_ite, ir_trunc32_ite64, ir_and32_imm1_bb,
      list_beq_cons, list_beq_nil, Bool.and_true, Bool.and_assoc]

private theorem subtleCtEq_from3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} (R : SepProp)
    {post tailPost : List VDec.IR.Val → SepProp}
    (a0 a1 v0 : BitVec 64) (dqA dqB : Dfrac) (c0 c21 c22 : Bool)
    (x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : BitVec 8)
    (hv0 : (v0.truncate 8).zeroExtend 64 = if c0 then 1#64 else 0#64)
    (hpost : ∀ retVals : List VDec.IR.Val,
      (CallSpec.listGetD (List.map VDec.V2.abiValOfVal retVals) 0 (.gpr 0#64)).as64 =
      (if (c22 && c21 && c0 &&
        ([x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31] ==
         [y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31]))
        then 1#64 else 0#64) →
      (ptsTo (a0 + 15#64) dqA [x15] ∗ ptsTo (a1 + 15#64) dqB [y15] ∗
       ptsTo (a0 + 16#64) dqA [x16, x17, x18, x19, x20, x21, x22, x23] ∗
       ptsTo (a1 + 16#64) dqB [y16, y17, y18, y19, y20, y21, y22, y23] ∗
       ptsTo (a0 + 24#64) dqA [x24, x25, x26, x27, x28, x29, x30, x31] ∗
       ptsTo (a1 + 24#64) dqB [y24, y25, y26, y27, y28, y29, y30, y31] ∗ R) ⊢ post retVals) :
    (FnSpecAt onExit
        (pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek")
        subtleBlackBoxU8CallSpec ∗
     ptsTo (a0 + 15#64) dqA [x15] ∗ ptsTo (a1 + 15#64) dqB [y15] ∗
     ptsTo (a0 + 16#64) dqA [x16, x17, x18, x19, x20, x21, x22, x23] ∗
     ptsTo (a1 + 16#64) dqB [y16, y17, y18, y19, y20, y21, y22, y23] ∗
     ptsTo (a0 + 24#64) dqA [x24, x25, x26, x27, x28, x29, x30, x31] ∗
     ptsTo (a1 + 24#64) dqB [y24, y25, y26, y27, y28, y29, y30, y31] ∗ R) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
          GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints 16 .sysv)
        GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR allocaBase post
        3 [.i64 v0, .i64 a0, .i64 a1,
           .i64 ((if c21 then (1#32 : BitVec 32) else 0#32).zeroExtend 64),
           .i64 ((if c22 then (1#32 : BitVec 32) else 0#32).zeroExtend 64)]
        tailPost := by
  have hchkBB := subtleCtEq_chkCall_bb pl
  have haddrBB : (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints 16 .sysv).symAddr 0 =
      pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" := rfl
  iStart as [#hbbCall [ha15 [hb15 [hA2 [hB2 [hA3 [hB3 hR]]]]]]]
  -- Byte 15 + Chunk 2 (bytes 16..23)
  iDestruct (ptsTo_bytes8_split_16 a0 dqA x16 x17 x18 x19 x20 x21 x22 x23) with [hA2] as
    [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 ha7]]]]]]]
  iDestruct (ptsTo_bytes8_split_16 a1 dqB y16 y17 y18 y19 y20 y21 y22 y23) with [hB2] as
    [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 [hb6 hb7]]]]]]]
  repeat (
    wp_steps_dag
    first
    | (iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
       dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64])
    | (dsimp only [GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_ir_3]; wp_jump))
  iDestruct (ptsTo_bytes8_join_16 a0 dqA x16 x17 x18 x19 x20 x21 x22 x23) with
    [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7] as hA2
  iDestruct (ptsTo_bytes8_join_16 a1 dqB y16 y17 y18 y19 y20 y21 y22 y23) with
    [hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7] as hB2
  -- Split Chunk 3 (bytes 24..31), execute byte 24 + load x25, then jump to Block 5
  iDestruct (ptsTo_bytes8_split_24 a0 dqA x24 x25 x26 x27 x28 x29 x30 x31) with [hA3] as
    [ha24 [ha25 [ha26 [ha27 [ha28 [ha29 [ha30 ha31]]]]]]]
  iDestruct (ptsTo_bytes8_split_24 a1 dqB y24 y25 y26 y27 y28 y29 y30 y31) with [hB3] as
    [hb24 [hb25 [hb26 [hb27 [hb28 [hb29 [hb30 hb31]]]]]]]
  wp_steps_dag
  iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  wp_steps_dag
  dsimp only [GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_ir_4]
  wp_jump
  set_option linter.unusedSimpArgs false in
  simp only [hv0, ir_trunc32_zext64_32, ir_trunc32_zext64_8, ir_zext64_zext32_8, ir_csinc_ne_bb,
    ir_and32_ite64, ir_and32_ite32, ir_trunc32_zext64_ite, ir_trunc32_ite64, Bool.and_assoc]
  iApply (subtleCtEq_from5
    (ptsTo (a0 + 15#64) dqA [x15] ∗ ptsTo (a1 + 15#64) dqB [y15] ∗
     ptsTo (a0 + 16#64) dqA [x16, x17, x18, x19, x20, x21, x22, x23] ∗
     ptsTo (a1 + 16#64) dqB [y16, y17, y18, y19, y20, y21, y22, y23] ∗
     ptsTo (a0 + 24#64) dqA [x24] ∗ ptsTo (a0 + 25#64) dqA [x25] ∗
     ptsTo (a1 + 24#64) dqB [y24] ∗ R)
    a0 a1 dqA dqB (x24 == y24)
    ((x22 == y22) && (x23 == y23))
    (c22 && (c21 && (c0 && (x15 == y15 && (x16 == y16 && (x17 == y17 &&
      (x18 == y18 && (x19 == y19 && (x20 == y20 && x21 == y21)))))))))
    x25 x26 x27 x28 x29 x30 x31 y25 y26 y27 y28 y29 y30 y31 (fun retVals hr => ?_))
  · iFrame
  · iStart as [hb25 [ha26 [hb26 [ha27 [hb27 [ha28 [hb28 [ha29 [hb29 [ha30 [hb30 [ha31 [hb31 [ha15 [hb15 [hA2 [hB2 [ha24 [ha25 [hb24 hR]]]]]]]]]]]]]]]]]]]]
    iDestruct (ptsTo_bytes8_join_24 a0 dqA x24 x25 x26 x27 x28 x29 x30 x31) with
      [ha24 ha25 ha26 ha27 ha28 ha29 ha30 ha31] as hA3
    iDestruct (ptsTo_bytes8_join_24 a1 dqB y24 y25 y26 y27 y28 y29 y30 y31) with
      [hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31] as hB3
    iApply (hpost retVals ?_)
    · iFrame
    · rw [hr]; congr 1
      simp only [list_beq_cons, list_beq_nil, Bool.and_true, Bool.and_assoc]

/-- Context-generic `AbiCallOk` contract for `<[u8] as subtle::ConstantTimeEq>::ct_eq` on
    32-byte slices (`crypto25519_dalek` atom), shared by `SubtleCtEq` and `Protocol.CoreCurve`. -/
theorem subtle_ct_eq_32_atom_ok_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl)
    (hven : ∀ off ∈ ctEqCallOffsets,
      pl.veneerAt
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id
        off = none)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
      ctx
      (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB) := by
  have hcov : ∀ r ∈
      rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ ctEqCallOffsets := by decide
  have hvenL : ctx ⊢ AtomVeneersLoaded
      rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl :=
    atomVeneersLoaded_of_offsets ctEqCallOffsets hcov hven
  have hbbV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek")
      subtleBlackBoxU8CallSpec := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => AtomSep.Entails.rfl) (fun rb rb' _ => ?_) hbb
    dsimp only [subtleBlackBoxU8Spec, subtleBlackBoxU8CallSpec, CallSpec.fn1]
    rw [c1_readArgs, c_readRets1]
    exact AtomSep.Entails.rfl
  have hv2 : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
      (subtleCtEq32CallSpec ptrA ptrB dqA dqB bsA bsB) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR
      (subtleCtEq32CallSpec ptrA ptrB dqA dqB bsA bsB)
      16 hcode hvenL
      GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_decompiled
      ?_
      (hstack := by dsimp only [subtleCtEq32CallSpec, CallSpec.fn2, CallSig.c,
        GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints])
      (hnonnull := by decide)
      (hchkShape := subtleCtEq_chkShape)
    have hchkBB := subtleCtEq_chkCall_bb pl
    have haddrBB : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
        GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints 16 .sysv).symAddr 0 =
        pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" := rfl
    dsimp only [subtleCtEq32CallSpec]
    v2_start as [#hctx [%hp [hA hB]]]
    rcases hp with ⟨rfl, rfl, hlenA, hlenB⟩
    iDestruct (hbbV2) with [#hctx] as #hbbCall
    rcases list_len32_expand hlenA with
      ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
       x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, rfl⟩
    rcases list_len32_expand hlenB with
      ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15,
       y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, rfl⟩
    iDestruct (AtomSep.Entails.of_eq (ptsTo_bytes32_chunks4 a0 dqA ..)) with [hA] as [hA0 [hA1 [hA2 hA3]]]
    iDestruct (AtomSep.Entails.of_eq (ptsTo_bytes32_chunks4 a1 dqB ..)) with [hB] as [hB0 [hB1 [hB2 hB3]]]
    clear hlenA hlenB hcov hvenL hcode hven hbb hbbV2
    -- Chunk 0 (bytes 0..7)
    iDestruct (ptsTo_bytes8_split a0 dqA x0 x1 x2 x3 x4 x5 x6 x7) with [hA0] as
      [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 ha7]]]]]]]
    iDestruct (ptsTo_bytes8_split a1 dqB y0 y1 y2 y3 y4 y5 y6 y7) with [hB0] as
      [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 [hb6 hb7]]]]]]]
    wp_steps_dag
    iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    repeat (
      wp_steps_dag
      first
      | (iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
         dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64])
      | (dsimp only [GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_ir_0,
           GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_ir_1]; wp_jump))
    iDestruct (ptsTo_bytes8_join a0 dqA x0 x1 x2 x3 x4 x5 x6 x7) with
      [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7] as hA0
    iDestruct (ptsTo_bytes8_join a1 dqB y0 y1 y2 y3 y4 y5 y6 y7) with
      [hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7] as hB0
    -- Chunk 1 (bytes 8..14, leaving byte 15 for subtleCtEq_from3)
    iDestruct (ptsTo_bytes8_split_8 a0 dqA x8 x9 x10 x11 x12 x13 x14 x15) with [hA1] as
      [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 ha7]]]]]]]
    iDestruct (ptsTo_bytes8_split_8 a1 dqB y8 y9 y10 y11 y12 y13 y14 y15) with [hB1] as
      [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 [hb6 hb7]]]]]]]
    repeat (
      wp_steps_dag
      first
      | (iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
         dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64])
      | (dsimp only [GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_ir_1]; wp_jump))
    wp_steps_dag
    dsimp only [GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_ir_2]
    wp_jump
    have hc0 : ((if Arm64.ConditionHolds .NE (AtomSep.subPState (x14.zeroExtend 32) (y14.zeroExtend 32)) then
          0#32 else 1#32).zeroExtend 64 |>.truncate 8 |>.zeroExtend 64) =
        if (x14 == y14) then 1#64 else 0#64 := ir_csinc_ne_bb x14 y14
    set_option linter.unusedSimpArgs false in
    simp only [ir_trunc32_zext64_32, ir_trunc32_zext64_8, ir_zext64_zext32_8, ir_csinc_ne_bb,
      ir_and32_ite64, ir_and32_ite32, ir_trunc32_zext64_ite, ir_trunc32_ite64, Bool.and_assoc]
    iApply (subtleCtEq_from3
      (ptsTo a0 dqA [x0, x1, x2, x3, x4, x5, x6, x7] ∗
       ptsTo a1 dqB [y0, y1, y2, y3, y4, y5, y6, y7] ∗
       ptsTo (a0 + 8#64) dqA [x8] ∗ ptsTo (a0 + 9#64) dqA [x9] ∗
       ptsTo (a0 + 10#64) dqA [x10] ∗ ptsTo (a0 + 11#64) dqA [x11] ∗
       ptsTo (a0 + 12#64) dqA [x12] ∗ ptsTo (a0 + 13#64) dqA [x13] ∗
       ptsTo (a0 + 14#64) dqA [x14] ∗
       ptsTo (a1 + 8#64) dqB [y8] ∗ ptsTo (a1 + 9#64) dqB [y9] ∗
       ptsTo (a1 + 10#64) dqB [y10] ∗ ptsTo (a1 + 11#64) dqB [y11] ∗
       ptsTo (a1 + 12#64) dqB [y12] ∗ ptsTo (a1 + 13#64) dqB [y13] ∗
       ptsTo (a1 + 14#64) dqB [y14])
      a0 a1 _ dqA dqB (x14 == y14)
      ((x11 == y11) && ((x12 == y12) && (x13 == y13)))
      (x0 == y0 && (x1 == y1 && (x2 == y2 && (x3 == y3 &&
        (x4 == y4 && (x5 == y5 && (x6 == y6 && (x7 == y7 &&
        (x8 == y8 && (x9 == y9 && x10 == y10))))))))))
      x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      hc0 (fun retVals hr => ?_))
    · iFrame
    · iStart as [ha15 [hb15 [hA2 [hB2 [hA3 [hB3 [hA0 [hB0 [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 hb6]]]]]]]]]]]]]]]]]]]]]
      iDestruct (ptsTo_bytes8_join_8 a0 dqA x8 x9 x10 x11 x12 x13 x14 x15) with
        [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha15] as hA1
      iDestruct (ptsTo_bytes8_join_8 a1 dqB y8 y9 y10 y11 y12 y13 y14 y15) with
        [hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb15] as hB1
      iSplitR []
      · iSplitL []
        · iPureIntro
          dsimp only [AtomSep.ABI.V2.AbiVal.as64] at hr
          rw [hr]; congr 1
          simp only [list_beq_cons, list_beq_nil, Bool.and_true, Bool.and_assoc]
        · rw [ptsTo_bytes32_chunks4 a0 dqA .., ptsTo_bytes32_chunks4 a1 dqB ..]; iFrame
      · iPureIntro
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => ?_) hv2
  · dsimp only [subtleCtEq32Spec, subtleCtEq32CallSpec, CallSpec.fn2]
    rw [c2_readArgs]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iStart as [%hp [hA hB]]
    rcases hp with ⟨hx0, hx1, hlA, hlB, _, _⟩
    iSplitL []; · iPureIntro; exact ⟨hx0, hx1, hlA, hlB⟩
    iFrame!
  · dsimp only [subtleCtEq32Spec, subtleCtEq32CallSpec, CallSpec.fn2]
    rw [c_readRets1]
    exact AtomSep.Entails.rfl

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
  refine subtle_ct_eq_32_atom_ok_ctx ptrA ptrB dqA dqB bsA bsB
    (AtomSep.sepConj_elim_left _ _) hven ?_
  rw [hsym]
  exact AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) (subtle_black_box_u8_atom_ok onExit pl)

end LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
