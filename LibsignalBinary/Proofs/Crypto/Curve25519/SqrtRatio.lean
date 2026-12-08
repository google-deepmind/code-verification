/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.Field51SqrtRatioIDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `FieldElement51::sqrt_ratio_i` (`SqrtRatio`)

Proves `0-sorry` `AbiCallOk` contracts `fe51_sqrt_ratio_i_ctx_ok` and `fe51_sqrt_ratio_i_atom_ok`
for `FieldElement51::sqrt_ratio_i` via `VDec` (`Field51SqrtRatioIDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails
  ptsTo ptsToUninit ptsToU8 ptsToU64 emp sepConj sepExists
  pers_dup sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VDec.IR (CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList
  CalleeAbiEnv calleeAbiEnv_8 calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  irFnOk_abi3 liftFnAtom_abi_sound_withMaxCalleeStack
)
open VerifiedLibraries.Common (p25519 fpNeg fpMul fpSq fpPow sqrtM1 natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51ToFp Fe51Wide Fe51Tight fe51SqrtM1
  fe51WeakReduce fe51Quot fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes packLimbs51ToBytes32
  fe51Zero fe51Sub fe51Sub_props fe51ToFp_zero fe51ToFp_sqrtM1 fe51SqrtM1_tight
  fe51ToFp_lt length_fe51Bytes ptsTo_fe51Bytes_eq
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym fe51ToBytesSym
  sqrtRatioICallOffsets Field51Placement Field51LoadedCtx
  subtleBlackBoxU8Spec subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  subtle_black_box_u8_atom_ok subtle_ct_eq_32_atom_ok fe51_to_bytes_atom_ok
  ptsToBytes32 ptsTo_bytes32_eq hwByte0_mask51 hwByte_shift_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  roData_fe51SqrtM1 roData_cst16_off140 p58_chain_eq iterFpSq_one
  sqrt_ratio_i_pure_spec fe51_is_negative_bit
  fe51Bytes_ptsToU128_lo fe51Bytes_ptsToU128_hi
  sub_bias1_0_and_mask51 sub_bias1_k_and_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (fe51SqrtRatioISpec SqrtRatioIPost)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
)
open GeneratedLean.VDec.Field51SqrtRatioIDecomp (
  field51SqrtRatioIMachCFG field51SqrtRatioIHints field51SqrtRatioIIR
  field51SqrtRatioI_decompiled field51SqrtRatioI_all64
)

set_option allowUnsafeReducibility true
attribute [local irreducible]
  p25519 fpNeg fpMul fpSq fpPow sqrtM1 iterFpSq fe51ToFp

/-! ## 1. Callee Environment, `.rodata`, & Local VDec Helpers -/

private def sqrtCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl field51SqrtRatioIMachCFG.symSigs [
    fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec,
    fun s => ∃ dst src dIn fe k, s = abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dIn fe k),
    fun s => ∃ dst src dIn fe, s = abiCallSpecSret 1 0 (fe51ToBytesSpec dst src dIn fe),
    fun s => ∃ dst pA pB dA dB a b, s = abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
    fun s => ∃ dst src dIn fe, s = abiCallSpec 2 0 (fe51Pow22501Spec dst src dIn fe),
    fun s => ∃ pA pB dA dB bsA bsB, s = abiCallSpec 2 1 (subtleCtEq32Spec pA pB dA dB bsA bsB),
    fun _ => False,
    fun _ => False
  ]

private theorem sqrt_relocs_mem :
    ∀ r ∈ rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ sqrtRatioICallOffsets := by decide

private theorem fe51_cells_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU64 ptr dq fe.l0 ∗ ptsToU64 (ptr + 8#64) dq fe.l1 ∗
       ptsToU64 (ptr + 16#64) dq fe.l2 ∗ ptsToU64 (ptr + 24#64) dq fe.l3 ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) :=
  ptsTo_fe51Bytes_eq ptr dq fe

private theorem fe51Bytes_ptsTo16_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsTo ptr dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (ptr + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) :=
  fe51Bytes_ptsToU128_lo ptr dq fe

private theorem fe51Bytes_ptsTo16_hi_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU64 ptr dq fe.l0 ∗
       ptsTo (ptr + 8#64) dq (Arm64.leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo (ptr + 24#64) dq (Arm64.leBytes128 (fe.l4 ++ fe.l3))) :=
  fe51Bytes_ptsToU128_hi ptr dq fe

private theorem bupd_fe51_uninit (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 := by
  have h := AtomSep.ptsTo_uninit_of_full p (fe51Bytes fe); rwa [length_fe51Bytes] at h

private theorem bupd_bytes_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  have h0 := AtomSep.ptsTo_uninit_of_full p bs
  rwa [h] at h0

private theorem trunc32_ushr51_eq (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (x >>> 51)) = x >>> 51 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  by_cases h32 : i < 32
  · simp [h32]
  · have hlt : x.toNat < 2 ^ (51 + i) :=
      Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h32, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

private theorem zext32_19_eq : BitVec.zeroExtend 64 (19#32 : BitVec 32) = 19#64 := rfl
private theorem zext32_trunc32_19_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (19#64 : BitVec 64)) = 19#64 := rfl
private theorem mod64_51_eq : (51 : Nat) % 64 = 51 := rfl
private theorem trunc8_trunc32 (x : BitVec 64) : (x.truncate 32).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private theorem trunc8_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private theorem trunc32_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem vdec64_byte6 (u0 u1 : BitVec 64) :
    (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
        ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8 =
      (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8 := by
  dsimp only [Arm64.evalBitfield]; apply BitVec.eq_of_getLsbD_eq; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51, show (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false from rfl]

private theorem vdec64_byte12 (u1 u2 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8 =
      (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

private theorem vdec64_byte19 (u2 u3 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8 =
      (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

private theorem vdec64_byte25 (u3 u4 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8 =
      (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

private theorem vdec64_byte31 (u4 : BitVec 64) :
    (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8 =
      ((u4 &&& mask51) >>> 44).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

private theorem ptsTo_bytes8_eq (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 p dq b0 ∗ ptsToU8 (p + 1#64) dq b1 ∗ ptsToU8 (p + 2#64) dq b2 ∗ ptsToU8 (p + 3#64) dq b3 ∗
     ptsToU8 (p + 4#64) dq b4 ∗ ptsToU8 (p + 5#64) dq b5 ∗ ptsToU8 (p + 6#64) dq b6 ∗ ptsToU8 (p + 7#64) dq b7) =
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h1 : ∀ (q : BitVec 64) (x : BitVec 8) (xs : List (BitVec 8)), xs.length + 1 ≤ 2 ^ 64 →
      ptsTo q dq (x :: xs) = (ptsToU8 q dq x ∗ ptsTo (q + 1#64) dq xs) := fun q x xs hlen =>
    AtomSep.ptsTo_append (addr := q) (dq := dq) (bs1 := [x]) (bs2 := xs) (by simpa [Nat.add_comm] using hlen)
  symm
  rw [h1 _ _ _ (by simp), h1 _ _ _ (by simp), h1 _ _ _ (by simp), h1 _ _ _ (by simp),
      h1 _ _ _ (by simp), h1 _ _ _ (by simp), h1 _ _ _ (by simp), h1 _ _ _ (by simp)]
  simp only [AtomSep.ptsTo_nil, AtomSep.sepConj_emp, BitVec.add_assoc]; rfl

private theorem fe51_to_bytes_ir_fold_join (p u0 u1 u2 u3 u4 : BitVec 64) :
    (ptsTo p .full [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
       (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
       (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
          ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
       (u1 >>> 5).truncate 8] ∗
     ptsTo (p + 8#64) .full [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8,
       (u1 >>> 37).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
       (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ∗
     ptsTo (p + 16#64) .full [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
       (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ∗
     ptsTo (p + 24#64) .full [(u3 >>> 39).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
       (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
       (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8]) =
    ptsTo p .full (packLimbs51ToBytes32
      ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩) := by
  have hj : ∀ (q : BitVec 64) (a b : List (BitVec 8)), a.length = 8 → b.length + 8 ≤ 2 ^ 64 →
      (ptsTo q .full a ∗ ptsTo (q + 8#64) .full b) = ptsTo q .full (a ++ b) := fun q a b ha hb => by
    have h := AtomSep.ptsTo_append (addr := q) (dq := .full) (bs1 := a) (bs2 := b) (by omega)
    rw [ha] at h; exact h.symm
  have h16 : p + 24#64 = p + 16#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h8 : p + 16#64 = p + 8#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16, hj (p + 16#64) _ _ rfl (by simp), h8, hj (p + 8#64) _ _ rfl (by simp),
      hj p _ _ rfl (by simp)]
  simp only [List.cons_append, List.nil_append]
  dsimp only [packLimbs51ToBytes32]
  rw [hwByte0_mask51 u0, hwByte_shift_mask51 u0 8 (by decide),
      hwByte_shift_mask51 u0 16 (by decide), hwByte_shift_mask51 u0 24 (by decide),
      hwByte_shift_mask51 u0 32 (by decide), hwByte_shift_mask51 u0 40 (by decide),
      vdec64_byte6 u0 u1, hwByte_shift_mask51 u1 5 (by decide),
      hwByte_shift_mask51 u1 13 (by decide), hwByte_shift_mask51 u1 21 (by decide),
      hwByte_shift_mask51 u1 29 (by decide), hwByte_shift_mask51 u1 37 (by decide),
      vdec64_byte12 u1 u2, hwByte_shift_mask51 u2 2 (by decide),
      hwByte_shift_mask51 u2 10 (by decide), hwByte_shift_mask51 u2 18 (by decide),
      hwByte_shift_mask51 u2 26 (by decide), hwByte_shift_mask51 u2 34 (by decide),
      hwByte_shift_mask51 u2 42 (by decide), vdec64_byte19 u2 u3,
      hwByte_shift_mask51 u3 7 (by decide), hwByte_shift_mask51 u3 15 (by decide),
      hwByte_shift_mask51 u3 23 (by decide), hwByte_shift_mask51 u3 31 (by decide),
      hwByte_shift_mask51 u3 39 (by decide), vdec64_byte25 u3 u4,
      hwByte_shift_mask51 u4 4 (by decide), hwByte_shift_mask51 u4 12 (by decide),
      hwByte_shift_mask51 u4 20 (by decide), hwByte_shift_mask51 u4 28 (by decide),
      hwByte_shift_mask51 u4 36 (by decide), vdec64_byte31 u4]

private theorem fe51_to_bytes_ir_q0 (p u0 u1 : BitVec 64) :
    (ptsToU8 p .full (u0.truncate 8) ∗ ptsToU8 (p + 1#64) .full ((u0 >>> 8).truncate 8) ∗
     ptsToU8 (p + 2#64) .full ((u0 >>> 16).truncate 8) ∗ ptsToU8 (p + 3#64) .full ((u0 >>> 24).truncate 8) ∗
     ptsToU8 (p + 4#64) .full ((u0 >>> 32).truncate 8) ∗ ptsToU8 (p + 5#64) .full ((u0 >>> 40).truncate 8) ∗
     ptsToU8 (p + 6#64) .full ((Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
       ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8) ∗
     ptsToU8 (p + 7#64) .full ((u1 >>> 5).truncate 8)) =
    ptsTo p .full [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
       (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
       (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
          ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
       (u1 >>> 5).truncate 8] := ptsTo_bytes8_eq ..

private theorem fe51_to_bytes_ir_q1 (p u1 u2 : BitVec 64) :
    (ptsToU8 (p + 8#64) .full ((u1 >>> 13).truncate 8) ∗ ptsToU8 (p + 9#64) .full ((u1 >>> 21).truncate 8) ∗
     ptsToU8 (p + 10#64) .full ((u1 >>> 29).truncate 8) ∗ ptsToU8 (p + 11#64) .full ((u1 >>> 37).truncate 8) ∗
     ptsToU8 (p + 12#64) .full (((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8) ∗
     ptsToU8 (p + 13#64) .full ((u2 >>> 2).truncate 8) ∗ ptsToU8 (p + 14#64) .full ((u2 >>> 10).truncate 8) ∗
     ptsToU8 (p + 15#64) .full ((u2 >>> 18).truncate 8)) =
    ptsTo (p + 8#64) .full [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8,
       (u1 >>> 37).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
       (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] := by
  have h := ptsTo_bytes8_eq (p + 8#64) .full
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h _ _ _ _ _ _ _ _

private theorem fe51_to_bytes_ir_q2 (p u2 u3 : BitVec 64) :
    (ptsToU8 (p + 16#64) .full ((u2 >>> 26).truncate 8) ∗ ptsToU8 (p + 17#64) .full ((u2 >>> 34).truncate 8) ∗
     ptsToU8 (p + 18#64) .full ((u2 >>> 42).truncate 8) ∗
     ptsToU8 (p + 19#64) .full (((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8) ∗
     ptsToU8 (p + 20#64) .full ((u3 >>> 7).truncate 8) ∗ ptsToU8 (p + 21#64) .full ((u3 >>> 15).truncate 8) ∗
     ptsToU8 (p + 22#64) .full ((u3 >>> 23).truncate 8) ∗ ptsToU8 (p + 23#64) .full ((u3 >>> 31).truncate 8)) =
    ptsTo (p + 16#64) .full [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
       (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] := by
  have h := ptsTo_bytes8_eq (p + 16#64) .full
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h _ _ _ _ _ _ _ _

private theorem fe51_to_bytes_ir_q3 (p u3 u4 : BitVec 64) :
    (ptsToU8 (p + 24#64) .full ((u3 >>> 39).truncate 8) ∗
     ptsToU8 (p + 25#64) .full (((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8) ∗
     ptsToU8 (p + 26#64) .full ((u4 >>> 4).truncate 8) ∗ ptsToU8 (p + 27#64) .full ((u4 >>> 12).truncate 8) ∗
     ptsToU8 (p + 28#64) .full ((u4 >>> 20).truncate 8) ∗ ptsToU8 (p + 29#64) .full ((u4 >>> 28).truncate 8) ∗
     ptsToU8 (p + 30#64) .full ((u4 >>> 36).truncate 8) ∗
     ptsToU8 (p + 31#64) .full ((Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8)) =
    ptsTo (p + 24#64) .full [(u3 >>> 39).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
       (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
       (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8] := by
  have h := ptsTo_bytes8_eq (p + 24#64) .full
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h _ _ _ _ _ _ _ _

private theorem len_natToLeBytes32 (n : Nat) : (natToLeBytes 32 n).length = 32 := by
  simp [natToLeBytes]

private theorem toNat_zeroExtend_64_128 (x : BitVec 64) :
    (x.zeroExtend 128).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv128_join_pair (hi lo : BitVec 64) :
    (lo.zeroExtend 128 ||| hi.zeroExtend 128 <<< 64 : BitVec 128) = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  by_cases h64 : k < 64
  · simp [h64]
  · simp [h64, show 64 ≤ k by omega, show k - 64 < 128 by omega]

private theorem bv128_mask64_bit (i : Nat) (hi : i < 128) :
    (0xffffffffffffffff#128 : BitVec 128).getLsbD i = decide (i < 64) := by
  rw [show (0xffffffffffffffff#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) from rfl,
      BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem bv64_getLsbD_ge (x : BitVec 64) (i : Nat) (hi : 64 ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))

private theorem bv128_lo_mask (x y : BitVec 64) :
    (x ++ y : BitVec 128) &&& 0xffffffffffffffff#128 = y.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_append, bv128_mask64_bit i hi,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · simp [h64, hi]
  · simp [h64, hi, bv64_getLsbD_ge y i (by omega)]

private theorem bv128_hi_mask (x y : BitVec 64) :
    ((x ++ y : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, bv128_mask64_bit i hi,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · simp [h64, hi, show ¬(64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  · simp [h64, hi, bv64_getLsbD_ge x i (by omega)]

private theorem vdec_dup2d (x : BitVec 64) :
    VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 = x ++ x := by
  have hev : VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 =
      ((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) |||
      (((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) <<< 64) := by
    simp [VDec.IR.evalSimdInsDupVecVal, VDec.IR.simdInsDupEsize,
          Arm64.mapSimdLanes, show List.range' 0 2 = [0, 1] from rfl]
  have hm : x.zeroExtend 128 &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by
    have h := bv128_lo_mask 0#64 x
    have hz : (0#64 ++ x : BitVec 128) = x.zeroExtend 128 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_append, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
      by_cases h64 : i < 64
      · simp [h64, hi]
      · simp [h64, hi, bv64_getLsbD_ge x i (by omega)]
    rwa [hz] at h
  rw [hev, hm, hm, bv128_join_pair]

private theorem vdec_umov_d1 (hi lo : BitVec 64) :
    VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) = hi := by
  have hev : VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) =
      (((hi ++ lo : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128).truncate 64 := by
    simp [VDec.IR.evalSimdInsDupGprVal, VDec.IR.simdInsDupEsize, VDec.IR.simdInsDupDstIdx, Arm64.getSimdLane]
  rw [hev, bv128_hi_mask]
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp [hi64, show i < 128 by omega]

private theorem vdec_fmov_d0 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi64]

private theorem vdec_simd_orr_self (v : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 v v 0#128 = v := by
  simp [VDec.IR.evalSimdThreeSameVal]

private theorem vdec_simd_bsl_zero (vn vm : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 vn vm 0#128 = vm := by
  simp [VDec.IR.evalSimdThreeSameVal]

private theorem vdec_simd_bsl_ones (vn vm : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 vn vm (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64) = vn := by
  have hall : (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 : BitVec 128) = BitVec.allOnes 128 := rfl
  rw [hall]; simp only [VDec.IR.evalSimdThreeSameVal, beq_self_eq_true, ↓reduceIte,
    BitVec.and_allOnes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem vdec_simd_bif_zero (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 vn 0#128 vd = vn := by
  simp only [VDec.IR.evalSimdThreeSameVal, beq_self_eq_true, ↓reduceIte,
    show ~~~(0#128 : BitVec 128) = BitVec.allOnes 128 from rfl, BitVec.and_allOnes]
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem vdec_simd_bif_ones (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 vn (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64) vd = vd := by
  have hall : (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 : BitVec 128) = BitVec.allOnes 128 := rfl
  rw [hall]; simp [VDec.IR.evalSimdThreeSameVal]

private theorem vdec_simd_and_pair (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      (a1 &&& b1) ++ (a0 &&& b0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [VDec.IR.evalSimdThreeSameVal, beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_and]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h64 : i < 64 <;> simp [h64]

private theorem vdec_simd_sub2d (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      (a1 - b1) ++ (a0 - b0) := by
  have hsub (x y : BitVec 64) :
      ((x.zeroExtend 128 - y.zeroExtend 128) &&& 0xffffffffffffffff#128) = (x - y).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_and, BitVec.toNat_sub, toNat_zeroExtend_64_128, BitVec.toNat_ofNat]
    rw [show 0xffffffffffffffff % 2 ^ 128 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hev : VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128) - ((b1 ++ b0 : BitVec 128) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) |||
      ((((((a1 ++ a0 : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128) - (((b1 ++ b0 : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) <<< 64) := by
    simp [VDec.IR.evalSimdThreeSameVal, Arm64.zipSimdLanes, show List.range' 0 2 = [0, 1] from rfl]
  rw [hev, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask, hsub, hsub, bv128_join_pair]

private theorem vdec_simd_usra51 (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (a1 ++ a0) (b1 ++ b0) =
      (b1 + (a1 >>> 51)) ++ (b0 + (a0 >>> 51)) := by
  have hev : VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (a1 ++ a0) (b1 ++ b0) =
      ((((b1 ++ b0 : BitVec 128) &&& 0xffffffffffffffff#128) +
        (BitVec.ofInt 128 (Int.ofNat (((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128).toNat) / 2251799813685248) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) |||
      (((((b1 ++ b0 : BitVec 128) >>> 64 &&& 0xffffffffffffffff#128) +
        (BitVec.ofInt 128 (Int.ofNat (((a1 ++ a0 : BitVec 128) >>> 64 &&& 0xffffffffffffffff#128).toNat) / 2251799813685248) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) <<< 64) := by
    simp [VDec.IR.evalSimdImmShiftVal, Arm64.zipSimdLanes,
          Arm64.simdLaneUInt, Arm64.intToSimdLane, Arm64.aslRShr,
          show List.range' 0 2 = [0, 1] from rfl, Nat.and_assoc]
  have hstep (x y : BitVec 64) :
      ((y.zeroExtend 128 + (BitVec.ofInt 128 (Int.ofNat x.toNat / 2251799813685248) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) =
        (y + (x >>> 51)).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_and, BitVec.toNat_add, toNat_zeroExtend_64_128, BitVec.toNat_ofNat,
      BitVec.toNat_ofInt]
    rw [show 0xffffffffffffffff % 2 ^ 128 = 2 ^ 64 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hdiv : Int.ofNat x.toNat / (2251799813685248 : Int) = Int.ofNat (x.toNat / 2 ^ 51) := rfl
    have hmod : Int.ofNat (x.toNat / 2 ^ 51) % Int.ofNat (2 ^ 128) = Int.ofNat (x.toNat / 2 ^ 51 % 2 ^ 128) := rfl
    rw [hdiv, show ((2 ^ 128 : Nat) : Int) = Int.ofNat (2 ^ 128) from rfl, hmod,
        show (Int.ofNat (x.toNat / 2 ^ 51 % 2 ^ 128)).toNat = x.toNat / 2 ^ 51 % 2 ^ 128 from rfl,
        Nat.mod_eq_of_lt (by omega : x.toNat / 2 ^ 51 < 2 ^ 128)]
    omega
  rw [hev, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask,
      toNat_zeroExtend_64_128, toNat_zeroExtend_64_128, hstep, hstep, bv128_join_pair]

private theorem ab_slot_bnd {base : BitVec 64} {total off sz : Nat}
    (hb : base.toNat + total ≤ Arm64.USER_VA_LIMIT) (ho : off + sz ≤ total := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bupd_u64_uninit (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  exact AtomSep.ptsTo_uninit_of_full p (Arm64.leBytes64 v)

private theorem bupd_u32_uninit (p : BitVec 64) (v : BitVec 32) :
    AtomSep.ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  exact AtomSep.ptsTo_uninit_of_full p (Arm64.leBytes32 v)

private theorem bupd_q_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Arm64.leBytes128 v) ⊢ |==> ptsToUninit p 16 := by
  exact AtomSep.ptsTo_uninit_of_full p (Arm64.leBytes128 v)

private theorem bsl_sel_bool (b : Bool) (a c : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 a c
      ((0#64 - (if b then 1#64 else 0#64)) ++ (0#64 - (if b then 1#64 else 0#64))) =
    if b then a else c := by
  cases b
  · change VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 a c 0#128 = c
    exact vdec_simd_bsl_zero a c
  · exact vdec_simd_bsl_ones a c

private theorem bif_sel_bool (b : Bool) (a c : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 a
      ((0#64 - (if b then 1#64 else 0#64)) ++ (0#64 - (if b then 1#64 else 0#64))) c =
    if b then c else a := by
  cases b
  · change VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 a 0#128 c = a
    exact vdec_simd_bif_zero a c
  · exact vdec_simd_bif_ones a c

private theorem bv64_sel_bool (b : Bool) (x y : BitVec 64) :
    ((x &&& (0#64 - (if b then 1#64 else 0#64))) ||| (y &&& ((if b then 1#64 else 0#64) - 1#64))) =
    if b then x else y := by
  cases b <;> simp [show (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
    show (0#64 - 0#64 : BitVec 64) = 0#64 from rfl,
    show (1#64 - 1#64 : BitVec 64) = 0#64 from rfl]

private theorem bool_or_bv64 (a b : Bool) :
    ((BitVec.truncate 32 (if a then 1#64 else 0#64) |||
      BitVec.truncate 32 (if b then 1#64 else 0#64)).zeroExtend 64) =
    if (a || b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> decide

private theorem bool_or_bv64_comm (a b : Bool) :
    ((BitVec.truncate 32 (if a then 1#64 else 0#64) |||
      (0#32 ||| BitVec.truncate 32 (if b then 1#64 else 0#64))).zeroExtend 64) =
    if (a || b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> decide

private theorem bool_or_bv64_w32 (a b : Bool) :
    (((0#32 ||| BitVec.truncate 32 (if a then 1#64 else 0#64)) |||
      BitVec.truncate 32 (if b then 1#64 else 0#64)).zeroExtend 64) =
    if (a || b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> decide

private theorem zext8_bool_bv64 (b : Bool) :
    ((if b then 1#64 else 0#64).truncate 8).zeroExtend 64 = if b then 1#64 else 0#64 := by
  cases b <;> decide

private theorem and_ff_bool_bv64 (b : Bool) :
    ((if b then 1#64 else 0#64) &&& 255#64) = if b then 1#64 else 0#64 := by
  cases b <;> decide

private theorem is_neg_bit_zext (x : BitVec 64) :
    ((x.truncate 32 &&& 1#32).zeroExtend 64) = (x &&& 1#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_and,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp [BitVec.getLsbD, Nat.testBit_succ]
    simp [hi, h1]

private theorem bias1_0_lit_eq :
    (18446744073709551312#64 &&& 281474976710655#64 ||| 1970324836974592#64 : BitVec 64) =
      0x0007fffffffffed0#64 := by decide

private theorem bias1_k_lit_eq :
    (0#64 ||| 2251799813685232#64 : BitVec 64) = 0x0007fffffffffff0#64 := by decide

private theorem simd_dup_cond_f : (!false && (1#4 == 7#4 || 1#4 == 5#4)) = false := rfl
private theorem simd_dup_cond_t : (!false && (1#4 == 1#4 || 1#4 == 3#4)) = true := rfl
private theorem simd_umov_cond_t : (!false && (7#4 == 7#4 || 7#4 == 5#4)) = true := rfl
private theorem val_as128_v128 (v : BitVec 128) : (VDec.IR.Val.v128 v).as128 = v := rfl
private theorem val_as64_i64 (v : BitVec 64) : (VDec.IR.Val.i64 v).as64 = v := rfl
private theorem val_as128_getD_nil : ([].getD 0 (VDec.IR.Val.v128 0#128)).as128 = 0#128 := rfl

private theorem ite_apply_bv128 {α : Type} (b : Bool) (x y : α) (f : α → BitVec 128) :
    (if b then f x else f y) = f (if b then x else y) := by cases b <;> rfl

private theorem ite_apply_bv64 {α : Type} (b : Bool) (x y : α) (f : α → BitVec 64) :
    (if b then f x else f y) = f (if b then x else y) := by cases b <;> rfl

private theorem ite_apply_nat {α : Type} (b : Bool) (x y : α) (f : α → Nat) :
    (if b then f x else f y) = f (if b then x else y) := by cases b <;> rfl

private theorem ite_fe51_tight (b : Bool) {x y : Fe51} (hx : Fe51Tight x) (hy : Fe51Tight y) :
    Fe51Tight (if b then x else y) := by cases b <;> assumption

private theorem trunc8_zext64_8 (x : BitVec 8) : (x.zeroExtend 64).truncate 8 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem trunc8_bool_bv64 (b : Bool) :
    BitVec.truncate 8 (if b = true then 1#64 else 0#64) = if b = true then 1#8 else 0#8 := by
  cases b <;> decide

private theorem join_uninit_8_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) = ptsToUninit p 16 :=
  (@AtomSep.ptsToUninit_add p 8 8 (by decide)).symm

private theorem join_uninit_16_16 (p : BitVec 64) :
    (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) = ptsToUninit p 32 :=
  (@AtomSep.ptsToUninit_add p 16 16 (by decide)).symm

private theorem fpSub_zero_eq_fpNeg (x : Nat) (hx : x < p25519) :
    VerifiedLibraries.Common.fpSub 0 x = fpNeg x := by
  unfold VerifiedLibraries.Common.fpSub fpNeg p25519 at *
  simp [Nat.mod_eq_of_lt hx]

private theorem roData_sqrt_ent (pl : LinkPlacement) :
    (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl ∗
     RODataAtomLoaded cst16_off140Atom pl) ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsTo (pl.atomAddr cst16_off140Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) := by
  refine Entails.trans (AtomSep.sepConj_mono (roData_fe51SqrtM1 pl) (roData_cst16_off140 pl)) ?_
  rw [AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; intro ⟨_, hb1⟩
  rw [AtomSep.sepConj_left_comm]
  apply pure_sepConj_elim_left; intro _
  refine pure_sepConj_intro_left (Nat.le_trans hb1 (by decide)) ?_
  dsimp only [AtomSep.ptsToU128]; sep_perm

private theorem sqrtM1_symAddr (pl : LinkPlacement) :
    (sqrtCallees pl).symAddr 6 = pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id := by
  simp [sqrtCallees, calleeEnvOfList, field51SqrtRatioIMachCFG, VDec.Lift.symAddrOfSigs,
        AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl

private theorem cst140_symAddr (pl : LinkPlacement) :
    (sqrtCallees pl).symAddr 7 = pl.atomAddr cst16_off140Atom.id := by
  simp [sqrtCallees, calleeEnvOfList, field51SqrtRatioIMachCFG, VDec.Lift.symAddrOfSigs,
        AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl

/-! ## 2. Public `AbiCallOk` Contracts (`fe51_sqrt_ratio_i_ctx_ok`, `fe51_sqrt_ratio_i_atom_ok`) -/

set_option maxHeartbeats 1600000 in
/-- Persistent-context `AbiCallOk` contract for `FieldElement51::sqrt_ratio_i`. -/
theorem fe51_sqrt_ratio_i_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (hven : ∀ off ∈ sqrtRatioICallOffsets, pl.veneerAt
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe))
    (htobytes_ok : ∀ dst src dIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
      ctx
      (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v) := by
  have hro_both : ctx ⊢
      RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl ∗
      RODataAtomLoaded cst16_off140Atom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (AtomSep.sepConj_mono hro_sqrt hro_cst140)
  have hdup : ctx ⊢ ctx ∗
      (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl ∗
       RODataAtomLoaded cst16_off140Atom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hro_both)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcallees : CalleeAbiEnv onExit
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
      pl ctx 1040 field51SqrtRatioIMachCFG.symSigs (sqrtCallees pl) field51SqrtRatioIMachCFG.sretSyms :=
    calleeAbiEnv_8
      (calleeEntryOk_abi rfl (fun r hr hk _ => hven r.offset (sqrt_relocs_mem r hr hk))
        (by rintro _ rfl; exact ⟨_, rfl, {}, by dsimp [subtleBlackBoxU8Spec]; decide, hbb_ok⟩))
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (sqrt_relocs_mem r hr hk))
        (by rintro _ ⟨dst, src, dIn, fe, k, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51Pow2kSpec]; decide, hpow2k_ok dst src dIn fe k⟩))
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (sqrt_relocs_mem r hr hk))
        (by rintro _ ⟨dst, src, dIn, fe, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51ToBytesSpec]; decide, htobytes_ok dst src dIn fe⟩))
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (sqrt_relocs_mem r hr hk))
        (by rintro _ ⟨dst, pA, pB, dA, dB, a, b, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51MulSpec]; decide, hmul_ok dst pA pB dA dB a b⟩))
      (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hven r.offset (sqrt_relocs_mem r hr hk))
        (by rintro _ ⟨dst, src, dIn, fe, rfl⟩
            exact ⟨_, rfl, {}, by dsimp [fe51Pow22501Spec]; decide, hpow22501_ok dst src dIn fe⟩))
      (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hven r.offset (sqrt_relocs_mem r hr hk))
        (by rintro _ ⟨pA, pB, dA, dB, bsA, bsB, rfl⟩
            exact ⟨_, rfl, {}, by dsimp [subtleCtEq32Spec]; decide, hct_eq_ok pA pB dA dB bsA bsB⟩))
      calleeEntryOk_data
      calleeEntryOk_data
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
    field51SqrtRatioIMachCFG field51SqrtRatioIHints field51SqrtRatioIIR
    (sqrtCallees pl)
    (AbiSpec.withPersCtx
      (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl ∗
       RODataAtomLoaded cst16_off140Atom pl)
      (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v))
    3 0 1040 hcode field51SqrtRatioI_decompiled field51SqrtRatioI_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, fe51SqrtRatioISpec]; decide) {} hcallees ?_
  apply irFnOk_abi3; intro ab a0 a1 a2
  have halloc : allocasUninit ab field51SqrtRatioIIR.allocas 0 = ptsToUninit (ab 0) 596 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, fe51SqrtRatioISpec]; rw [halloc]
  ir_sep_apply (roData_sqrt_ent pl)
  ir_pure_left hro_bnd
  ir_pure_left ⟨rfl, rfl, rfl, hu_w, hv_w, hout_bnd, hu_bnd, hv_bnd⟩
  refine IRReaches.conseq (P' := ptsToUninit (ab 0) 596 ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsTo (pl.atomAddr cst16_off140Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) ∗
      ptsToUninit a0 48 ∗ ptsTo a1 dqU (fe51Bytes u) ∗ ptsTo a2 dqV (fe51Bytes v))
    (by sep_cancel)
    (IRReaches.ptsToUninit_va_bound (len := 596) (by decide) fun hab => ?_)
  ir_alloca_split (ab 0) [204, 8, 40, 40, 40, 40, 40, 40, 40, 8, 40, 40, 16]
  -- B0: 12 field calls computing v2..check
  ir_enter; ir_steps
  ir_call (fe51Pow2kSpec (ab 0 + 500#64) a2 dqV v 1)
  rotate_left 1; exact ⟨rfl, rfl, rfl, by decide, by decide, hv_w, ab_slot_bnd hab (off := 500) (sz := 40), hv_bnd⟩
  ir_exists v2; ir_pure_left ⟨hv2_t, hv2_fp⟩; ir_steps
  ir_call (fe51MulSpec (ab 0 + 212#64) (ab 0 + 500#64) a2 .full dqV v2 v)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hv2_t.toWide, hv_w, ab_slot_bnd hab (off := 212) (sz := 40), ab_slot_bnd hab (off := 500) (sz := 40), hv_bnd⟩
  ir_exists v3; ir_pure_left ⟨hv3_t, hv3_fp⟩
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 500#64) v2); ir_steps
  ir_call (fe51Pow2kSpec (ab 0 + 500#64) (ab 0 + 212#64) .full v3 1)
  rotate_left 1; exact ⟨rfl, rfl, rfl, by decide, by decide, hv3_t.toWide, ab_slot_bnd hab (off := 500) (sz := 40), ab_slot_bnd hab (off := 212) (sz := 40)⟩
  ir_exists v6; ir_pure_left ⟨hv6_t, hv6_fp⟩; ir_steps
  ir_call (fe51MulSpec (ab 0 + 252#64) (ab 0 + 500#64) a2 .full dqV v6 v)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hv6_t.toWide, hv_w, ab_slot_bnd hab (off := 252) (sz := 40), ab_slot_bnd hab (off := 500) (sz := 40), hv_bnd⟩
  ir_exists v7; ir_pure_left ⟨hv7_t, hv7_fp⟩
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 500#64) v6); ir_steps
  ir_call (fe51MulSpec (ab 0 + 332#64) a1 (ab 0 + 212#64) dqU .full u v3)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hu_w, hv3_t.toWide, ab_slot_bnd hab (off := 332) (sz := 40), hu_bnd, ab_slot_bnd hab (off := 212) (sz := 40)⟩
  ir_exists uv3; ir_pure_left ⟨huv3_t, huv3_fp⟩; ir_steps
  ir_call (fe51MulSpec (ab 0 + 412#64) a1 (ab 0 + 252#64) dqU .full u v7)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hu_w, hv7_t.toWide, ab_slot_bnd hab (off := 412) (sz := 40), hu_bnd, ab_slot_bnd hab (off := 252) (sz := 40)⟩
  ir_exists uv7; ir_pure_left ⟨huv7_t, huv7_fp⟩
  ir_sep_rw [← @AtomSep.ptsToUninit_add (ab 0 + 500#64) 40 40 (by decide)]
  ir_steps
  ir_call (fe51Pow22501Spec (ab 0 + 500#64) (ab 0 + 412#64) .full uv7)
  rotate_left 1; exact ⟨rfl, rfl, huv7_t.toWide, ab_slot_bnd hab (off := 500) (sz := 80), ab_slot_bnd hab (off := 412) (sz := 40)⟩
  ir_exists t250; ir_exists t11; ir_pure_left ⟨ht250_t, _ht11_t, ht250_fp, _ht11_fp⟩
  ir_sep_rw [fe51Bytes_ptsTo16_eq (ab 0 + 500#64) .full t250]
  ir_alloca_split (ab 0 + 452#64) [32, 8]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_rw [← fe51Bytes_ptsTo16_eq (ab 0 + 500#64) .full t250,
    ← fe51Bytes_ptsTo16_eq (ab 0 + 452#64) .full t250]
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 500#64) t250)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 500#64 + 40#64) t11)
  ir_call (fe51Pow2kSpec (ab 0 + 500#64) (ab 0 + 452#64) .full t250 2)
  rotate_left 1; exact ⟨rfl, rfl, rfl, by decide, by decide, ht250_t.toWide, ab_slot_bnd hab (off := 500) (sz := 40), ab_slot_bnd hab (off := 452) (sz := 40)⟩
  ir_exists t252; ir_pure_left ⟨ht252_t, ht252_fp⟩; ir_steps
  ir_call (fe51MulSpec (ab 0 + 372#64) (ab 0 + 412#64) (ab 0 + 500#64) .full .full uv7 t252)
  rotate_left 1; exact ⟨rfl, rfl, rfl, huv7_t.toWide, ht252_t.toWide, ab_slot_bnd hab (off := 372) (sz := 40), ab_slot_bnd hab (off := 412) (sz := 40), ab_slot_bnd hab (off := 500) (sz := 40)⟩
  ir_exists p58; ir_pure_left ⟨hp58_t, hp58_fp⟩
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 412#64) uv7)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 452#64) t250)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 500#64) t252)
  ir_steps
  ir_call (fe51MulSpec (ab 0 + 292#64) (ab 0 + 332#64) (ab 0 + 372#64) .full .full uv3 p58)
  rotate_left 1; exact ⟨rfl, rfl, rfl, huv3_t.toWide, hp58_t.toWide, ab_slot_bnd hab (off := 292) (sz := 40), ab_slot_bnd hab (off := 332) (sz := 40), ab_slot_bnd hab (off := 372) (sz := 40)⟩
  ir_exists r0; ir_pure_left ⟨hr0_t, hr0_fp⟩
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 332#64) uv3)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 372#64) p58)
  ir_steps
  ir_call (fe51Pow2kSpec (ab 0 + 500#64) (ab 0 + 292#64) .full r0 1)
  rotate_left 1; exact ⟨rfl, rfl, rfl, by decide, by decide, hr0_t.toWide, ab_slot_bnd hab (off := 500) (sz := 40), ab_slot_bnd hab (off := 292) (sz := 40)⟩
  ir_exists r0_sq; ir_pure_left ⟨hr0_sq_t, hr0_sq_fp⟩; ir_steps
  ir_call (fe51MulSpec (ab 0 + 412#64) a2 (ab 0 + 500#64) dqV .full v r0_sq)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hv_w, hr0_sq_t.toWide, ab_slot_bnd hab (off := 412) (sz := 40), hv_bnd, ab_slot_bnd hab (off := 500) (sz := 40)⟩
  ir_exists check; ir_pure_left ⟨hchk_t, hchk_fp⟩
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 212#64) v3)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 252#64) v7)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 500#64) r0_sq)
  -- B0 tail .. B2: to_bytes(check) into 452..484 (and spills in 0..204), to_bytes(u) into 500..532, ct_eq -> c1
  ir_alloca_split (ab 0) [4, 16, 8, 16, 8, 16, 8, 16, 8, 4, 4, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4]
  ir_alloca_split (ab 0 + 452#64) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1, 8]
  ir_sep_rw [fe51_cells_eq (ab 0 + 412#64) .full check]
  ir_steps
  obtain ⟨cr, hcr_def⟩ : ∃ x, fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4 = x := ⟨_, rfl⟩
  obtain ⟨cq, hcq_def⟩ : ∃ x, fe51Quot cr = x := ⟨_, rfl⟩
  obtain ⟨cu0, hcu0_def⟩ : ∃ x, cr.l0 + cq * 19#64 = x := ⟨_, rfl⟩
  obtain ⟨cu1, hcu1_def⟩ : ∃ x, cr.l1 + (cu0 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨cu2, hcu2_def⟩ : ∃ x, cr.l2 + (cu1 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨cu3, hcu3_def⟩ : ∃ x, cr.l3 + (cu2 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨cu4, hcu4_def⟩ : ∃ x, cr.l4 + (cu3 >>> 51) = x := ⟨_, rfl⟩
  have hcr0 : (check.l0 &&& 2251799813685247#64) + (check.l4 >>> 51) * 19#64 = cr.l0 := by rw [← hcr_def]; rfl
  have hcr1 : (check.l1 &&& 2251799813685247#64) + check.l0 >>> 51 = cr.l1 := by rw [← hcr_def]; rfl
  have hcr2 : (check.l2 &&& 2251799813685247#64) + check.l1 >>> 51 = cr.l2 := by rw [← hcr_def]; rfl
  have hcr3 : (check.l3 &&& 2251799813685247#64) + check.l2 >>> 51 = cr.l3 := by rw [← hcr_def]; rfl
  have hcr4 : (check.l4 &&& 2251799813685247#64) + check.l3 >>> 51 = cr.l4 := by rw [← hcr_def]; rfl
  have hcq : (cr.l4 + (cr.l3 + (cr.l2 + (cr.l1 + (cr.l0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 = cq := by rw [← hcq_def]; rfl
  simp only [mod64_51_eq, trunc32_ushr51_eq, zext32_19_eq, hcr0, hcr1, hcr2, hcr3, hcr4]
  simp only [hcq, hcu0_def, hcu1_def, hcu2_def, hcu3_def, hcu4_def]
  ir_enter; ir_steps; ir_enter; ir_steps
  simp only [Nat.reduceMod, trunc8_zext64, trunc8_trunc32, trunc32_zext64]
  have hchk_bytes_eq : packLimbs51ToBytes32
      ⟨cu0 &&& mask51, cu1 &&& mask51, cu2 &&& mask51, cu3 &&& mask51, cu4 &&& mask51⟩ =
      fe51ToBytesPure check := by
    rw [← hcu4_def, ← hcu3_def, ← hcu2_def, ← hcu1_def, ← hcu0_def, ← hcq_def, ← hcr_def]; rfl
  ir_sep_rw [fe51_to_bytes_ir_q0 (ab 0 + 452#64) cu0 cu1,
    fe51_to_bytes_ir_q1 (ab 0 + 452#64) cu1 cu2,
    fe51_to_bytes_ir_q2 (ab 0 + 452#64) cu2 cu3,
    fe51_to_bytes_ir_q3 (ab 0 + 452#64) cu3 cu4,
    fe51_to_bytes_ir_fold_join (ab 0 + 452#64) cu0 cu1 cu2 cu3 cu4]
  rw [hchk_bytes_eq]
  ir_alloca_split (ab 0 + 500#64) [32, 8]
  ir_call (fe51ToBytesSpec (ab 0 + 500#64) a1 dqU u)
  rotate_left 1; exact ⟨rfl, rfl, hu_w, ab_slot_bnd hab (off := 500) (sz := 32), hu_bnd⟩
  ir_steps
  ir_call (subtleCtEq32Spec (ab 0 + 452#64) (ab 0 + 500#64) .full .full
    (fe51ToBytesPure check) (natToLeBytes 32 (fe51ToFp u))) with c1
  rotate_left 1
  exact ⟨rfl, rfl, by rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32],
    len_natToLeBytes32 _, ab_slot_bnd hab (off := 452) (sz := 32), ab_slot_bnd hab (off := 500) (sz := 32)⟩
  ir_pure_left hc1_eq
  ir_sep_apply (bupd_bytes_uninit (ab 0 + 452#64) (fe51ToBytesPure check) 32
    (by rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32]))
  ir_sep_apply (bupd_bytes_uninit (ab 0 + 500#64) (natToLeBytes 32 (fe51ToFp u)) 32 (len_natToLeBytes32 _))
  -- B2 tail .. B8: reload check_bytes to 452..484, compute neg_u & to_bytes(neg_u) to 500..532, ct_eq -> c2
  ir_alloca_split (ab 0 + 452#64) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  ir_alloca_split (ab 0 + 500#64) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  ir_sep_rw [fe51_cells_eq a1 dqU u]
  ir_steps; ir_enter; ir_steps; ir_enter; ir_steps; ir_enter; ir_steps
  -- Fold neg_u = fe51Sub fe51Zero u and its to_bytes limbs before B6..B8
  obtain ⟨nu, hnu_def⟩ : ∃ x, fe51Sub fe51Zero u = x := ⟨_, rfl⟩
  have hzero_w : Fe51Wide fe51Zero := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have ⟨hnu_t, hnu_fp⟩ : Fe51Tight nu ∧ fe51ToFp nu = VerifiedLibraries.Common.fpSub (fe51ToFp fe51Zero) (fe51ToFp u) := by
    rw [← hnu_def]; exact fe51Sub_props (a := fe51Zero) (b := u) hzero_w hu_w
  obtain ⟨nr, hnr_def⟩ : ∃ x, fe51WeakReduce nu.l0 nu.l1 nu.l2 nu.l3 nu.l4 = x := ⟨_, rfl⟩
  obtain ⟨nq, hnq_def⟩ : ∃ x, fe51Quot nr = x := ⟨_, rfl⟩
  obtain ⟨nu0, hnu0_def⟩ : ∃ x, nr.l0 + nq * 19#64 = x := ⟨_, rfl⟩
  obtain ⟨nu1, hnu1_def⟩ : ∃ x, nr.l1 + (nu0 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨nu2, hnu2_def⟩ : ∃ x, nr.l2 + (nu1 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨nu3, hnu3_def⟩ : ∃ x, nr.l3 + (nu2 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨nu4, hnu4_def⟩ : ∃ x, nr.l4 + (nu3 >>> 51) = x := ⟨_, rfl⟩
  have hbias0 : (18446744073709551312#64 &&& 281474976710655#64 ||| 35747322042253312#64 : BitVec 64) = bias16_0 := by decide
  have hbiask : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
  have hnu_l0 : (bias16_0 - u.l0 &&& 2251799813685247#64) + (bias16_k - u.l4) >>> 51 * 19#64 = nu.l0 := by
    rw [← hnu_def]; change (bias16_0 - u.l0 &&& mask51) + (bias16_k - u.l4) >>> 51 * 19#64 =
      (0#64 + bias16_0 - u.l0 &&& mask51) + (0#64 + bias16_k - u.l4) >>> 51 * 19#64; simp [BitVec.zero_add]
  have hnu_l1 : (bias16_k - u.l1 &&& 2251799813685247#64) + (bias16_0 - u.l0) >>> 51 = nu.l1 := by
    rw [← hnu_def]; change (bias16_k - u.l1 &&& mask51) + (bias16_0 - u.l0) >>> 51 =
      (0#64 + bias16_k - u.l1 &&& mask51) + (0#64 + bias16_0 - u.l0) >>> 51; simp [BitVec.zero_add]
  have hnu_l2 : (bias16_k - u.l2 &&& 2251799813685247#64) + (bias16_k - u.l1) >>> 51 = nu.l2 := by
    rw [← hnu_def]; change (bias16_k - u.l2 &&& mask51) + (bias16_k - u.l1) >>> 51 =
      (0#64 + bias16_k - u.l2 &&& mask51) + (0#64 + bias16_k - u.l1) >>> 51; simp [BitVec.zero_add]
  have hnu_l3 : (bias16_k - u.l3 &&& 2251799813685247#64) + (bias16_k - u.l2) >>> 51 = nu.l3 := by
    rw [← hnu_def]; change (bias16_k - u.l3 &&& mask51) + (bias16_k - u.l2) >>> 51 =
      (0#64 + bias16_k - u.l3 &&& mask51) + (0#64 + bias16_k - u.l2) >>> 51; simp [BitVec.zero_add]
  have hnu_l4 : (bias16_k - u.l4 &&& 2251799813685247#64) + (bias16_k - u.l3) >>> 51 = nu.l4 := by
    rw [← hnu_def]; change (bias16_k - u.l4 &&& mask51) + (bias16_k - u.l3) >>> 51 =
      (0#64 + bias16_k - u.l4 &&& mask51) + (0#64 + bias16_k - u.l3) >>> 51; simp [BitVec.zero_add]
  have hnr0 : (nu.l0 &&& 2251799813685247#64) + nu.l4 >>> 51 * 19#64 = nr.l0 := by rw [← hnr_def]; rfl
  have hnr1 : (nu.l1 &&& 2251799813685247#64) + nu.l0 >>> 51 = nr.l1 := by rw [← hnr_def]; rfl
  have hnr2 : (nu.l2 &&& 2251799813685247#64) + nu.l1 >>> 51 = nr.l2 := by rw [← hnr_def]; rfl
  have hnr3 : (nu.l3 &&& 2251799813685247#64) + nu.l2 >>> 51 = nr.l3 := by rw [← hnr_def]; rfl
  have hnr4 : (nu.l4 &&& 2251799813685247#64) + nu.l3 >>> 51 = nr.l4 := by rw [← hnr_def]; rfl
  have hnq : (nr.l4 + (nr.l3 + (nr.l2 + (nr.l1 + (nr.l0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 = nq := by rw [← hnq_def]; rfl
  simp only [mod64_51_eq, trunc32_ushr51_eq, zext32_19_eq, zext32_trunc32_19_eq, hbias0, hbiask,
    hnu_l0, hnu_l1, hnu_l2, hnu_l3, hnu_l4, hnr0, hnr1, hnr2, hnr3, hnr4]
  simp only [hnq, hnu0_def, hnu1_def, hnu2_def, hnu3_def]
  ir_enter; ir_steps; ir_enter; ir_steps; ir_enter; ir_steps
  simp only [Nat.reduceMod, trunc8_zext64, trunc8_trunc32, hnu4_def]
  have hnu_bytes_eq : packLimbs51ToBytes32
      ⟨nu0 &&& mask51, nu1 &&& mask51, nu2 &&& mask51, nu3 &&& mask51, nu4 &&& mask51⟩ =
      fe51ToBytesPure nu := by
    rw [← hnu4_def, ← hnu3_def, ← hnu2_def, ← hnu1_def, ← hnu0_def, ← hnq_def, ← hnr_def]; rfl
  ir_sep_rw [fe51_to_bytes_ir_q0 (ab 0 + 500#64) nu0 nu1,
    fe51_to_bytes_ir_q1 (ab 0 + 500#64) nu1 nu2,
    fe51_to_bytes_ir_q2 (ab 0 + 500#64) nu2 nu3,
    fe51_to_bytes_ir_q3 (ab 0 + 500#64) nu3 nu4,
    fe51_to_bytes_ir_fold_join (ab 0 + 500#64) nu0 nu1 nu2 nu3 nu4,
    fe51_to_bytes_ir_q0 (ab 0 + 452#64) cu0 cu1,
    fe51_to_bytes_ir_q1 (ab 0 + 452#64) cu1 cu2,
    fe51_to_bytes_ir_q2 (ab 0 + 452#64) cu2 cu3,
    fe51_to_bytes_ir_q3 (ab 0 + 452#64) cu3 cu4,
    fe51_to_bytes_ir_fold_join (ab 0 + 452#64) cu0 cu1 cu2 cu3 cu4]
  rw [hchk_bytes_eq, hnu_bytes_eq]
  ir_call (subtleCtEq32Spec (ab 0 + 452#64) (ab 0 + 500#64) .full .full
    (fe51ToBytesPure check) (fe51ToBytesPure nu)) with c2
  rotate_left 1
  exact ⟨rfl, rfl, by rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32],
    by rw [fe51ToBytesPure_eq_natToLeBytes hnu_t.toWide, len_natToLeBytes32],
    ab_slot_bnd hab (off := 452) (sz := 32), ab_slot_bnd hab (off := 500) (sz := 32)⟩
  ir_pure_left hc2_eq
  ir_sep_apply (bupd_bytes_uninit (ab 0 + 452#64) (fe51ToBytesPure check) 32
    (by rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32]))
  ir_sep_apply (bupd_bytes_uninit (ab 0 + 500#64) (fe51ToBytesPure nu) 32
    (by rw [fe51ToBytesPure_eq_natToLeBytes hnu_t.toWide, len_natToLeBytes32]))
  ir_sep_rw [← @AtomSep.ptsToUninit_add (ab 0 + 452#64) 32 8 (by decide)]
  ir_alloca_split (ab 0 + 500#64) [16, 16]
  ir_steps
  ir_sep_rw [← fe51_cells_eq (ab 0 + 500#64) .full nu]
  ir_call (fe51MulSpec (ab 0 + 452#64) (ab 0 + 500#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .full .discarded nu fe51SqrtM1)
  rotate_left 1
  exact ⟨rfl, rfl, sqrtM1_symAddr pl, hnu_t.toWide, fe51SqrtM1_tight.toWide,
    ab_slot_bnd hab (off := 452) (sz := 40), ab_slot_bnd hab (off := 500) (sz := 40), hro_bnd⟩
  ir_exists nui; ir_pure_left ⟨hnui_t, hnui_fp⟩
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 500#64) nu)
  -- B8 tail .. B11: to_bytes(check) into 332..364, to_bytes(nui) into 372..404, ct_eq -> c3, r1 = sqrt_m1 * r0
  ir_alloca_split (ab 0 + 332#64) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1, 8]
  ir_alloca_split (ab 0 + 372#64) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1, 8]
  ir_sep_rw [fe51_cells_eq (ab 0 + 452#64) .full nui]
  ir_steps
  obtain ⟨nir, hnir_def⟩ : ∃ x, fe51WeakReduce nui.l0 nui.l1 nui.l2 nui.l3 nui.l4 = x := ⟨_, rfl⟩
  obtain ⟨niq, hniq_def⟩ : ∃ x, fe51Quot nir = x := ⟨_, rfl⟩
  obtain ⟨niu0, hniu0_def⟩ : ∃ x, nir.l0 + niq * 19#64 = x := ⟨_, rfl⟩
  obtain ⟨niu1, hniu1_def⟩ : ∃ x, nir.l1 + (niu0 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨niu2, hniu2_def⟩ : ∃ x, nir.l2 + (niu1 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨niu3, hniu3_def⟩ : ∃ x, nir.l3 + (niu2 >>> 51) = x := ⟨_, rfl⟩
  obtain ⟨niu4, hniu4_def⟩ : ∃ x, nir.l4 + (niu3 >>> 51) = x := ⟨_, rfl⟩
  have hnir0 : (nui.l0 &&& 2251799813685247#64) + nui.l4 >>> 51 * 19#64 = nir.l0 := by rw [← hnir_def]; rfl
  have hnir1 : (nui.l1 &&& 2251799813685247#64) + nui.l0 >>> 51 = nir.l1 := by rw [← hnir_def]; rfl
  have hnir2 : (nui.l2 &&& 2251799813685247#64) + nui.l1 >>> 51 = nir.l2 := by rw [← hnir_def]; rfl
  have hnir3 : (nui.l3 &&& 2251799813685247#64) + nui.l2 >>> 51 = nir.l3 := by rw [← hnir_def]; rfl
  have hnir4 : (nui.l4 &&& 2251799813685247#64) + nui.l3 >>> 51 = nir.l4 := by rw [← hnir_def]; rfl
  have hniq : (nir.l4 + (nir.l3 + (nir.l2 + (nir.l1 + (nir.l0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 = niq := by rw [← hniq_def]; rfl
  simp only [mod64_51_eq, trunc32_ushr51_eq, zext32_19_eq, hcr0, hcr1, hcr2, hcr3, hcr4,
    hnir0, hnir1, hnir2, hnir3, hnir4]
  simp only [hcq, hcu0_def, hcu1_def, hcu2_def, hcu3_def, hcu4_def, hniq, hniu0_def]
  ir_enter; ir_steps; ir_enter; ir_steps; ir_enter; ir_steps
  simp only [Nat.reduceMod, trunc8_zext64, trunc8_trunc32, trunc32_zext64, hniu1_def, hniu2_def, hniu3_def, hniu4_def]
  have hnui_bytes_eq : packLimbs51ToBytes32
      ⟨niu0 &&& mask51, niu1 &&& mask51, niu2 &&& mask51, niu3 &&& mask51, niu4 &&& mask51⟩ =
      fe51ToBytesPure nui := by
    rw [← hniu4_def, ← hniu3_def, ← hniu2_def, ← hniu1_def, ← hniu0_def, ← hniq_def, ← hnir_def]; rfl
  ir_sep_rw [fe51_to_bytes_ir_q0 (ab 0 + 372#64) niu0 niu1,
    fe51_to_bytes_ir_q1 (ab 0 + 372#64) niu1 niu2,
    fe51_to_bytes_ir_q2 (ab 0 + 372#64) niu2 niu3,
    fe51_to_bytes_ir_q3 (ab 0 + 372#64) niu3 niu4,
    fe51_to_bytes_ir_fold_join (ab 0 + 372#64) niu0 niu1 niu2 niu3 niu4,
    fe51_to_bytes_ir_q0 (ab 0 + 332#64) cu0 cu1,
    fe51_to_bytes_ir_q1 (ab 0 + 332#64) cu1 cu2,
    fe51_to_bytes_ir_q2 (ab 0 + 332#64) cu2 cu3,
    fe51_to_bytes_ir_q3 (ab 0 + 332#64) cu3 cu4,
    fe51_to_bytes_ir_fold_join (ab 0 + 332#64) cu0 cu1 cu2 cu3 cu4]
  rw [hchk_bytes_eq, hnui_bytes_eq]
  ir_call (subtleCtEq32Spec (ab 0 + 332#64) (ab 0 + 372#64) .full .full
    (fe51ToBytesPure check) (fe51ToBytesPure nui)) with c3
  rotate_left 1
  exact ⟨rfl, rfl, by rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32],
    by rw [fe51ToBytesPure_eq_natToLeBytes hnui_t.toWide, len_natToLeBytes32],
    ab_slot_bnd hab (off := 332) (sz := 32), ab_slot_bnd hab (off := 372) (sz := 32)⟩
  ir_pure_left hc3_eq
  ir_steps
  ir_call (fe51MulSpec (ab 0 + 500#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) (ab 0 + 292#64) .discarded .full fe51SqrtM1 r0)
  rotate_left 1
  exact ⟨rfl, sqrtM1_symAddr pl, rfl, fe51SqrtM1_tight.toWide, hr0_t.toWide,
    ab_slot_bnd hab (off := 500) (sz := 40), hro_bnd, ab_slot_bnd hab (off := 292) (sz := 40)⟩
  ir_exists r1; ir_pure_left ⟨hr1_t, hr1_fp⟩
  -- B11: black_box(c3 || c2), SIMD select r_sel, is_negative(r_sel), conditional negate -> r_final, black_box(c2 || c1), store output
  obtain ⟨b1, hb1_def⟩ : ∃ x, (fe51ToBytesPure check == natToLeBytes 32 (fe51ToFp u)) = x := ⟨_, rfl⟩
  obtain ⟨b2, hb2_def⟩ : ∃ x, (fe51ToBytesPure check == fe51ToBytesPure nu) = x := ⟨_, rfl⟩
  obtain ⟨b3, hb3_def⟩ : ∃ x, (fe51ToBytesPure check == fe51ToBytesPure nui) = x := ⟨_, rfl⟩
  rw [hb1_def] at hc1_eq
  rw [hb2_def] at hc2_eq
  rw [hb3_def] at hc3_eq
  subst hc1_eq hc2_eq hc3_eq
  ir_steps
  simp only [trunc32_zext64, bool_or_bv64]
  ir_call subtleBlackBoxU8Spec with rotMask
  ir_pure_left hrot_eq; subst hrot_eq
  -- Prepare 132:16, 148:32, 180:16 as uninit for B11 Q spills
  ir_sep_apply (bupd_u64_uninit (ab 0 + 132#64) (cu0 >>> 32))
  ir_sep_apply (bupd_u64_uninit (ab 0 + 148#64) (cu2 >>> 42))
  ir_sep_apply (bupd_u64_uninit (ab 0 + 164#64) (cu2 >>> 2))
  ir_sep_apply (bupd_u64_uninit (ab 0 + 180#64) (cu0 >>> 8))
  ir_sep_rw [join_uninit_8_8 (ab 0 + 132#64), join_uninit_8_8 (ab 0 + 148#64),
    join_uninit_8_8 (ab 0 + 164#64), join_uninit_8_8 (ab 0 + 180#64),
    join_uninit_16_16 (ab 0 + 148#64)]
  -- Step loadQs at 300, 316, 524, 508 (using hi-split), then switch to lo-split for 500, 292, 308
  ir_sep_rw [fe51Bytes_ptsTo16_hi_eq (ab 0 + 292#64) .full r0,
    fe51Bytes_ptsTo16_hi_eq (ab 0 + 500#64) .full r1]
  ir_steps
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, zext8_bool_bv64,
    simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    vdec_dup2d, vdec_simd_orr_self, bsl_sel_bool]
  ir_sep_rw [← fe51Bytes_ptsTo16_hi_eq (ab 0 + 292#64) .full r0,
    ← fe51Bytes_ptsTo16_hi_eq (ab 0 + 500#64) .full r1,
    fe51Bytes_ptsTo16_eq (ab 0 + 292#64) .full r0,
    fe51Bytes_ptsTo16_eq (ab 0 + 500#64) .full r1]
  obtain ⟨r_sel, hrsel_def⟩ : ∃ x, (if (b3 || b2) then r1 else r0) = x := ⟨_, rfl⟩
  have hr_sel_t : Fe51Tight r_sel := by rw [← hrsel_def]; exact ite_fe51_tight (b3 || b2) hr1_t hr0_t
  have hsel10 : (if (b3 || b2) then r1.l1 ++ r1.l0 else r0.l1 ++ r0.l0) = r_sel.l1 ++ r_sel.l0 := by
    rw [← hrsel_def]; exact ite_apply_bv128 (b3 || b2) r1 r0 (fun x => x.l1 ++ x.l0)
  have hsel21 : (if (b3 || b2) then r1.l2 ++ r1.l1 else r0.l2 ++ r0.l1) = r_sel.l2 ++ r_sel.l1 := by
    rw [← hrsel_def]; exact ite_apply_bv128 (b3 || b2) r1 r0 (fun x => x.l2 ++ x.l1)
  have hsel32 : (if (b3 || b2) then r1.l3 ++ r1.l2 else r0.l3 ++ r0.l2) = r_sel.l3 ++ r_sel.l2 := by
    rw [← hrsel_def]; exact ite_apply_bv128 (b3 || b2) r1 r0 (fun x => x.l3 ++ x.l2)
  have hsel43 : (if (b3 || b2) then r1.l4 ++ r1.l3 else r0.l4 ++ r0.l3) = r_sel.l4 ++ r_sel.l3 := by
    rw [← hrsel_def]; exact ite_apply_bv128 (b3 || b2) r1 r0 (fun x => x.l4 ++ x.l3)
  -- Step loadPairQ 500, loadQ 292, storeQ 180; fold r_sel limbs before is_negative carry chain!
  ir_step_mem; ir_step_mem; ir_step_mem
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    simd_umov_cond_t, ↓reduceIte, List.getD_cons_zero,
    vdec_simd_orr_self, bsl_sel_bool, bif_sel_bool, hsel10, hsel21, hsel43,
    vdec_umov_d1, vdec_fmov_d0]
  -- Step storePairQ 148 and fold r_sel.l3/l4 before carry chain
  ir_step_mem
  simp only [mod64_51_eq, trunc32_ushr51_eq, zext32_trunc32_19_eq]
  -- Step loadQ 308, storeQ 132, and finish is_negative carry chain up to black_box(is_neg)
  ir_steps
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, bsl_sel_bool, hsel32,
    mod64_51_eq, is_neg_bit_zext]
  have hisneg := fe51_is_negative_bit hr_sel_t.toWide
  dsimp only [fe51WeakReduce, fe51Quot, mask51] at hisneg
  rw [hisneg]
  ir_call subtleBlackBoxU8Spec with negMask
  ir_pure_left hneg_eq; subst hneg_eq
  -- Prepare 292:40 as [8, 16, 16] for store X64 292, storeQ 316, storeQ 300
  ir_sep_rw [← fe51Bytes_ptsTo16_eq (ab 0 + 292#64) .full r0]
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 292#64) r0)
  ir_alloca_split (ab 0 + 292#64) [8, 16, 16]
  rw [← cst140_symAddr pl]
  -- Step loadPairQ 148, loadQ cst140, loadQ 180, loadQ 132, then fold before store X64 292
  ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    hbiask, vdec_dup2d]
  ir_steps
  obtain ⟨r_neg, hrneg_def⟩ : ∃ x, fe51Sub fe51Zero r_sel = x := ⟨_, rfl⟩
  have ⟨hr_neg_t, hr_neg_fp⟩ : Fe51Tight r_neg ∧ fe51ToFp r_neg = VerifiedLibraries.Common.fpSub (fe51ToFp fe51Zero) (fe51ToFp r_sel) := by
    rw [← hrneg_def]; exact fe51Sub_props (a := fe51Zero) (b := r_sel) hzero_w hr_sel_t.toWide
  obtain ⟨negb, hnegb_def⟩ : ∃ x, (fe51ToFp r_sel % 2 == 1) = x := ⟨_, rfl⟩
  obtain ⟨r_final, hrfin_def⟩ : ∃ x, (if negb then r_neg else r_sel) = x := ⟨_, rfl⟩
  have hr_fin_t : Fe51Tight r_final := by rw [← hrfin_def]; exact ite_fe51_tight negb hr_neg_t hr_sel_t
  have hneg_l0 : ((0x0007fffffffffed0#64 - r_sel.l0) &&& 2251799813685247#64) +
      (bias16_k - r_sel.l4) >>> 51 * 19#64 = r_neg.l0 := by
    rw [← hrneg_def]; have h0 := sub_bias1_0_and_mask51 r_sel.l0
    change ((0x0007fffffffffed0#64 - r_sel.l0) &&& mask51) + (bias16_k - r_sel.l4) >>> 51 * 19#64 =
      ((0#64 + bias16_0 - r_sel.l0) &&& mask51) + (0#64 + bias16_k - r_sel.l4) >>> 51 * 19#64
    rw [h0]; simp [BitVec.zero_add]
  have hneg_l1 : ((0x0007fffffffffff0#64 - r_sel.l1) &&& 2251799813685247#64) +
      (bias16_0 - r_sel.l0) >>> 51 = r_neg.l1 := by
    rw [← hrneg_def]; have h1 := sub_bias1_k_and_mask51 r_sel.l1
    change ((0x0007fffffffffff0#64 - r_sel.l1) &&& mask51) + (bias16_0 - r_sel.l0) >>> 51 =
      ((0#64 + bias16_k - r_sel.l1) &&& mask51) + (0#64 + bias16_0 - r_sel.l0) >>> 51
    rw [h1]; simp [BitVec.zero_add]
  have hneg_l2 : ((0x0007fffffffffff0#64 - r_sel.l2) &&& 2251799813685247#64) +
      (bias16_k - r_sel.l1) >>> 51 = r_neg.l2 := by
    rw [← hrneg_def]; have h2 := sub_bias1_k_and_mask51 r_sel.l2
    change ((0x0007fffffffffff0#64 - r_sel.l2) &&& mask51) + (bias16_k - r_sel.l1) >>> 51 =
      ((0#64 + bias16_k - r_sel.l2) &&& mask51) + (0#64 + bias16_k - r_sel.l1) >>> 51
    rw [h2]; simp [BitVec.zero_add]
  have hneg_l3 : ((0x0007fffffffffff0#64 - r_sel.l3) &&& 2251799813685247#64) +
      (bias16_k - r_sel.l2) >>> 51 = r_neg.l3 := by
    rw [← hrneg_def]; have h3 := sub_bias1_k_and_mask51 r_sel.l3
    change ((0x0007fffffffffff0#64 - r_sel.l3) &&& mask51) + (bias16_k - r_sel.l2) >>> 51 =
      ((0#64 + bias16_k - r_sel.l3) &&& mask51) + (0#64 + bias16_k - r_sel.l2) >>> 51
    rw [h3]; simp [BitVec.zero_add]
  have hneg_l4 : ((0x0007fffffffffff0#64 - r_sel.l4) &&& 2251799813685247#64) +
      (bias16_k - r_sel.l3) >>> 51 = r_neg.l4 := by
    rw [← hrneg_def]; have h4 := sub_bias1_k_and_mask51 r_sel.l4
    change ((0x0007fffffffffff0#64 - r_sel.l4) &&& mask51) + (bias16_k - r_sel.l3) >>> 51 =
      ((0#64 + bias16_k - r_sel.l4) &&& mask51) + (0#64 + bias16_k - r_sel.l3) >>> 51
    rw [h4]; simp [BitVec.zero_add]
  have hfin_l0 : (if (fe51ToFp r_sel % 2 == 1) = true then r_neg.l0 else r_sel.l0) = r_final.l0 := by
    rw [hnegb_def, ← hrfin_def]; exact ite_apply_bv64 negb r_neg r_sel Fe51.l0
  have hfin21 : (if (fe51ToFp r_sel % 2 == 1) = true then r_neg.l2 ++ r_neg.l1 else r_sel.l2 ++ r_sel.l1) = r_final.l2 ++ r_final.l1 := by
    rw [hnegb_def, ← hrfin_def]; exact ite_apply_bv128 negb r_neg r_sel (fun x => x.l2 ++ x.l1)
  have hfin43 : (if (fe51ToFp r_sel % 2 == 1) = true then r_neg.l4 ++ r_neg.l3 else r_sel.l4 ++ r_sel.l3) = r_final.l4 ++ r_final.l3 := by
    rw [hnegb_def, ← hrfin_def]; exact ite_apply_bv128 negb r_neg r_sel (fun x => x.l4 ++ x.l3)
  simp only [BitVec.ofNat_eq_ofNat, AtomSep.Pure.word128OfBytesLE_leBytes128, cst140_symAddr,
    simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    zext8_bool_bv64, and_ff_bool_bv64, bias1_0_lit_eq,
    vdec_dup2d, mod64_51_eq, trunc32_ushr51_eq, zext32_trunc32_19_eq,
    hneg_l0, bv64_sel_bool, hfin_l0, trunc32_zext64, bool_or_bv64]
  conv =>
    arg 5
    simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, cst140_symAddr,
      simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
      zext8_bool_bv64, and_ff_bool_bv64, hbiask, bias1_0_lit_eq,
      vdec_dup2d, vdec_simd_orr_self, vdec_simd_sub2d, vdec_simd_and_pair, vdec_simd_usra51,
      mod64_51_eq, trunc32_ushr51_eq, zext32_trunc32_19_eq,
      hneg_l1, hneg_l2, hneg_l3, hneg_l4,
      bsl_sel_bool, bif_sel_bool, hfin21, hfin43]
  ir_call subtleBlackBoxU8Spec with okMask
  ir_pure_left hok_eq; subst hok_eq
  ir_sep_rw [← fe51Bytes_ptsTo16_hi_eq (ab 0 + 292#64) .full r_final,
    fe51Bytes_ptsTo16_eq (ab 0 + 292#64) .full r_final]
  ir_alloca_split a0 [1, 7, 16, 16, 8]
  ir_steps; ir_enter; ir_step_mem; ir_step_mem
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, trunc8_bool_bv64, trunc8_zext64_8]
  ir_sep_rw [← fe51Bytes_ptsTo16_eq (a0 + 8#64) .full r_final,
    ← fe51Bytes_ptsTo16_eq (ab 0 + 292#64) .full r_final,
    ← fe51Bytes_ptsTo16_eq (ab 0 + 500#64) .full r1,
    ← fe51_cells_eq (ab 0 + 412#64) .full check,
    ← fe51_cells_eq (ab 0 + 452#64) .full nui,
    ← fe51_cells_eq a1 dqU u]
  -- Reclaim all alloca slots in ab 0 back to ptsToUninit (ab 0) 596
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 292#64) r_final)
  ir_sep_apply (bupd_bytes_uninit (ab 0 + 332#64) (fe51ToBytesPure check) 32
    (by rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32]))
  ir_sep_apply (bupd_bytes_uninit (ab 0 + 372#64) (fe51ToBytesPure nui) 32
    (by rw [fe51ToBytesPure_eq_natToLeBytes hnui_t.toWide, len_natToLeBytes32]))
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 412#64) check)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 452#64) nui)
  ir_sep_apply (bupd_fe51_uninit (ab 0 + 500#64) r1)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
  ir_alloca_reclaim (ab 0)
  ir_steps
  -- Close postcondition via sqrt_ratio_i_pure_spec
  have hpure : SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (b2 || b1) (fe51ToFp r_final) := by
    have hp := sqrt_ratio_i_pure_spec (fe51ToFp_lt u) (fe51ToFp_lt v)
    have hv3_eq : fe51ToFp v3 = fpMul (fpSq (fe51ToFp v)) (fe51ToFp v) := by
      rw [hv3_fp, hv2_fp, iterFpSq_one]
    have hv7_eq : fe51ToFp v7 = fpMul (fpSq (fe51ToFp v3)) (fe51ToFp v) := by
      rw [hv7_fp, hv6_fp, iterFpSq_one]
    have hp58_eq : fe51ToFp p58 = fpPow (fe51ToFp uv7) ((p25519 - 5) / 8) :=
      p58_chain_eq _ _ _ _ ht250_fp ht252_fp hp58_fp
    have hr0_eq : fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fe51ToFp v3)) (fpPow (fpMul (fe51ToFp u) (fe51ToFp v7)) ((p25519 - 5) / 8)) := by
      rw [hr0_fp, huv3_fp, hp58_eq, huv7_fp]
    have hchk_eq : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)) := by
      rw [hchk_fp, hr0_sq_fp, iterFpSq_one]
    have hnu_eq : fe51ToFp nu = fpNeg (fe51ToFp u) := by
      rw [hnu_fp, fe51ToFp_zero]; exact fpSub_zero_eq_fpNeg _ (fe51ToFp_lt u)
    have hnui_eq : fe51ToFp nui = fpMul (fpNeg (fe51ToFp u)) sqrtM1 := by
      rw [hnui_fp, hnu_eq, fe51ToFp_sqrtM1]
    have hr1_eq : fe51ToFp r1 = fpMul sqrtM1 (fe51ToFp r0) := by
      rw [hr1_fp, fe51ToFp_sqrtM1]
    have hb1 : b1 = (natToLeBytes 32 (fe51ToFp check) == natToLeBytes 32 (fe51ToFp u)) := by
      rw [← hb1_def, fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide]
    have hb2 : b2 = (natToLeBytes 32 (fe51ToFp check) == natToLeBytes 32 (fpNeg (fe51ToFp u))) := by
      rw [← hb2_def, fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide,
        fe51ToBytesPure_eq_natToLeBytes hnu_t.toWide, hnu_eq]
    have hb3 : b3 = (natToLeBytes 32 (fe51ToFp check) == natToLeBytes 32 (fpMul (fpNeg (fe51ToFp u)) sqrtM1)) := by
      rw [← hb3_def, fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide,
        fe51ToBytesPure_eq_natToLeBytes hnui_t.toWide, hnui_eq]
    have hrsel_eq : fe51ToFp r_sel = if (b3 || b2) then fpMul sqrtM1 (fe51ToFp r0) else fe51ToFp r0 := by
      rw [← hrsel_def, ← ite_apply_nat (b3 || b2) r1 r0 fe51ToFp, hr1_eq]
    have hrneg_eq : fe51ToFp r_neg = fpNeg (fe51ToFp r_sel) := by
      rw [hr_neg_fp, fe51ToFp_zero]; exact fpSub_zero_eq_fpNeg _ (fe51ToFp_lt r_sel)
    have hrfin_eq : fe51ToFp r_final = if (fe51ToFp r_sel % 2 == 1) then fpNeg (fe51ToFp r_sel) else fe51ToFp r_sel := by
      rw [← hrfin_def, ← ite_apply_nat negb r_neg r_sel fe51ToFp, hrneg_eq, ← hnegb_def]
    dsimp only at hp
    rw [hrfin_eq, hrsel_eq, hb1, hb2, hb3, hchk_eq, hr0_eq, hv7_eq, hv3_eq]
    exact hp
  dsimp only [VDec.Lift.abiCallPost]
  refine Entails.trans ?_
    (sepConj_mono_left _ (sepConj_mono_left _
      (Entails.trans
        (sepExists_intro (fun r =>
          ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (b2 || b1) (fe51ToFp r)⌝ ∗
          ptsToU8 a0 .full (if (b2 || b1) = true then 1#8 else 0#8) ∗
          ptsToUninit (a0 + 1#64) 7 ∗ ptsTo (a0 + 8#64) .full (fe51Bytes r)) r_final)
        (sepExists_intro (fun ok => sepExists fun r =>
          ⌜Fe51Tight r ∧ SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) ok (fe51ToFp r)⌝ ∗
          ptsToU8 a0 .full (if ok = true then 1#8 else 0#8) ∗
          ptsToUninit (a0 + 1#64) 7 ∗ ptsTo (a0 + 8#64) .full (fe51Bytes r)) (b2 || b1)))))
  refine Entails.trans ?_
    (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hr_fin_t, hpure⟩ Entails.rfl)))
  sep_cancel

/-- Concrete `Field51LoadedCtx` `AbiCallOk` contract for `FieldElement51::sqrt_ratio_i`. -/
theorem fe51_sqrt_ratio_i_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51)
    (hpl : Field51Placement pl)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec dst src dIn fe)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
      (Field51LoadedCtx pl)
      (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v) := by
  refine fe51_sqrt_ratio_i_ctx_ok (ctx := Field51LoadedCtx pl) outPtr uPtr vPtr dqU dqV u v
    (by dsimp only [Field51LoadedCtx]; sep_frame)
    (by dsimp only [Field51LoadedCtx]; sep_frame)
    (by dsimp only [Field51LoadedCtx]; sep_frame)
    hpl.ven_sqrt_ratio_i
    (fun dst pA pB dA dB a b =>
      AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (hmul_ok dst pA pB dA dB a b))
    (fun dst src dIn fe k =>
      AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (hpow2k_ok dst src dIn fe k))
    (fun dst src dIn fe =>
      AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (hpow22501_ok dst src dIn fe))
    (fun dst src dIn fe => by
      rw [hpl.sym_to_bytes]
      exact AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (fe51_to_bytes_atom_ok onExit pl dst src dIn fe))
    (fun pA pB dA dB bsA bsB =>
      AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB hpl.ven_ct_eq hpl.sym_black_box))
    (by
      rw [hpl.sym_black_box]
      exact AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (subtle_black_box_u8_atom_ok onExit pl))

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio
