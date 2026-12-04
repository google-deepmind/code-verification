/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec

/-!
# Verification of `MontgomeryPoint::{mul, mul_clamped}` (`MontgomeryLadder`)

Proves `0-sorry` `AbiCallOk` contracts for the RFC 7748 255-bit constant-time Kummer-line
Montgomery ladder (`<&MontgomeryPoint as Mul<&Scalar>>::mul` and `MontgomeryPoint::mul_clamped`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder

open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 emp sepExists Entails
  sepConj_mono_left sepConj_mono_right pers_dup ptsTo_append)
open Carbon.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul fpInv clampScalarBytes clampScalar leBytesToNat natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtomId
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom cst16_off880Atom)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 mask51 fe51Bytes fe51PtsTo
  ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide fe51Zero fe51Zero_tight fe51ToFp_zero fe51One
  fe51One_tight fe51ToFp_one fe51FromBytes fe51FromBytes_tight fe51ToFp_fe51FromBytes
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (decodeU255 montDiffAddAndDoublePure
  montLadderLoopPure x25519LadderPure x25519Pure MontProj51 montProj51Bytes MontProj51Wide
  MontProj51Valid ptsTo_montProj51Bytes_split roDataAtomLoaded_ptsTo_bounds montProjectiveAsAffineSym
  montDiffAddAndDoubleSym montgomeryMulSym montgomeryMulCallOffsets montProjectiveAsAffineSpec
  montProjectiveAsAffineSpec_frameX16 montProjectiveAsAffineSpec_frameX30 montDiffAddAndDoubleSpec
  montDiffAddAndDoubleSpec_frameX16 montDiffAddAndDoubleSpec_frameX30 montgomeryMulSpec
  montgomeryMulSpec_frameX16 montgomeryMulSpec_frameX30 montgomeryMulClampedSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok ptsToBytes32
  ptsTo_bytes32_eq list_len32_expand trunc8_zext64_trunc32)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (scalarBitsLeRevNthSpec
  scalarBitsLeRevNthSpec_frameX16 scalarBitsLeRevNthSpec_frameX30 scalar_bits_le_rev_nth_atom_ok)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (leBytesToNat_cons)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  scalarBitsLeRevNthSpec_frameX16 scalarBitsLeRevNthSpec_frameX30 montProjectiveAsAffineSpec_frameX16
  montProjectiveAsAffineSpec_frameX30 montDiffAddAndDoubleSpec_frameX16 montDiffAddAndDoubleSpec_frameX30
  montgomeryMulSpec_frameX16 montgomeryMulSpec_frameX30

/-! ## 1. Bitvector, Memory Layout, & Pure Kummer-Line Helpers -/

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R : SepProp} {rbExp : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rbExp → Reaches onExit pc (C ∗ regsOwn rbMid ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rbExp ∗ R) post := h rbExp rfl
private theorem with_roData_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64} (atom : ObjDataAtom) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 →
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 → Reaches onExit pc (ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢ (ctx ∗ RODataAtomLoaded atom pl ∗ R) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
    rw [Carbon.sepConj_assoc]; exact sepConj_mono_right ctx (sepConj_mono_left R hro)
  have hb := roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hnorel hlen
  refine Reaches.mono_pre hdup (Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_left R hb)) ?_)
  refine Reaches.mono_pre (show _ ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ (ctx ∗ R)) by sep_frame) ?_
  apply Reaches.pure_left; rintro ⟨hal, hbnd⟩; exact hk hal hbnd
private theorem sp_sub368_align {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (hb : 368 ≤ sp.toNat) :
    (sp - 368#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 368 ≤ sp.toNat; omega)]
  change (sp.toNat - 368) % 16 = 0; omega
private theorem sp_slot_bound {sp : BitVec 64} (off len : Nat) (hb : 368 ≤ sp.toNat) (hle : off + len ≤ 368) :
    ((sp - 368#64) + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt := sp.isLt; have hsub : (sp - 368#64).toNat = sp.toNat - 368 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 368 ≤ sp.toNat; omega)]; rfl
  simp only [BitVec.toNat_add, hsub, BitVec.toNat_ofNat]; omega

private theorem ptsToU128_pair64_eq (ptr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 ptr dq (hi ++ lo) = (ptsToU64 ptr dq lo ∗ ptsToU64 (ptr + 8#64) dq hi) := by
  have hex0 : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64; change (BitVec.extractLsb' 0 64 (hi ++ lo)).getLsbD i = lo.getLsbD i
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]
  have hex64 : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64; change (BitVec.extractLsb' 64 64 (hi ++ lo)).getLsbD i = hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64, show ¬(64 + i < 64) by omega]
  rw [Carbon.ptsToU128_split64 ptr, hex0, hex64]
private theorem ptsTo_pair64_eq_u128 (ptr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsTo ptr dq (Arm64.leBytes64 lo ++ Arm64.leBytes64 hi) = ptsToU128 ptr dq (hi ++ lo) := by
  rw [ptsTo_append (by rw [Carbon.Pure.leBytes64_length, Carbon.Pure.leBytes64_length]; decide),
      Carbon.Pure.leBytes64_length, ptsToU128_pair64_eq]; rfl
private theorem ptsTo_pair128_eq_u128 (ptr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) = (ptsToU128 ptr dq v0 ∗ ptsToU128 (ptr + 16#64) dq v1) := by
  rw [ptsTo_append (by rw [Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes128_length]; decide),
      Carbon.Pure.leBytes128_length]; rfl
private theorem ro_cst16_v0_eq : Arm64.word128OfBytesLE cst16_off880Atom.bytes 0 = 256#64 ++ 0#64 := by decide
private theorem ro_lanon_v1_eq :
    Arm64.word128OfBytesLE (Carbon.Pure.readSlice lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes 0 32) 16 = 0#128 := by decide
private theorem ro_lanon_v2_eq :
    Arm64.word128OfBytesLE (Carbon.Pure.readSlice lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes 0 32) 0 = 1#128 := by decide
private theorem ptsTo_iter256_eq (ptr : BitVec 64) :
    ptsTo ptr .full (Arm64.leBytes128 (256#64 ++ 0#64)) = (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 256#64) :=
  ptsToU128_pair64_eq ptr .full 0#64 256#64
private theorem bv64_add_sub_assoc (a b c : BitVec 64) : a + b - c = a + (b - c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
private theorem word64_readSlice_eq (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs off 8) 0 = Arm64.word64OfBytesLE bs off := by
  have hg (k : Nat) (hk : k < 8) : (Carbon.Pure.readSlice bs off 8).getD k 0#8 = bs.getD (off + k) 0#8 := by
    simp [Carbon.Pure.readSlice, List.getD_eq_getElem?_getD, hk, List.getElem?_drop]
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE; simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
  rw [hg 7 (by omega), hg 6 (by omega), hg 5 (by omega), hg 4 (by omega),
      hg 3 (by omega), hg 2 (by omega), hg 1 (by omega), hg 0 (by omega)]; rfl
private theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) = (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
      ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗ ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm
private theorem montProj51Bytes_ptsToU64_eq (ptr : BitVec 64) (dq : Dfrac) (pt : MontProj51) :
    ptsTo ptr dq (montProj51Bytes pt) =
      (ptsToU64 ptr dq pt.u.l0 ∗ ptsToU64 (ptr + 8#64) dq pt.u.l1 ∗
       ptsToU64 (ptr + 16#64) dq pt.u.l2 ∗ ptsToU64 (ptr + 24#64) dq pt.u.l3 ∗
       ptsToU64 (ptr + 32#64) dq pt.u.l4 ∗ ptsToU64 (ptr + 40#64) dq pt.w.l0 ∗
       ptsToU64 (ptr + 48#64) dq pt.w.l1 ∗ ptsToU64 (ptr + 56#64) dq pt.w.l2 ∗
       ptsToU64 (ptr + 64#64) dq pt.w.l3 ∗ ptsToU64 (ptr + 72#64) dq pt.w.l4) := by
  rw [ptsTo_montProj51Bytes_split, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm
private theorem montProj51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (pt : MontProj51) :
    ptsTo ptr dq (montProj51Bytes pt) =
      (ptsToU128 ptr dq (pt.u.l1 ++ pt.u.l0) ∗ ptsToU128 (ptr + 16#64) dq (pt.u.l3 ++ pt.u.l2) ∗
       ptsToU128 (ptr + 32#64) dq (pt.w.l0 ++ pt.u.l4) ∗ ptsToU128 (ptr + 48#64) dq (pt.w.l2 ++ pt.w.l1) ∗
       ptsToU128 (ptr + 64#64) dq (pt.w.l4 ++ pt.w.l3)) := by
  rw [montProj51Bytes_ptsToU64_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq,
      ptsToU128_pair64_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq]
  simp only [BitVec.add_assoc]; sep_perm

private def pack8LE (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) : BitVec 64 := c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0
private theorem leBytes64_pack8LE (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    Arm64.leBytes64 (pack8LE c0 c1 c2 c3 c4 c5 c6 c7) = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  simp only [Arm64.leBytes64, pack8LE, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> rfl)
private theorem ptsTo_list32_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
     c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8) :
    ptsTo ptr dq [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
                  c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] =
      (ptsToU128 ptr dq (pack8LE c8 c9 c10 c11 c12 c13 c14 c15 ++ pack8LE c0 c1 c2 c3 c4 c5 c6 c7) ∗
       ptsToU128 (ptr + 16#64) dq
         (pack8LE c24 c25 c26 c27 c28 c29 c30 c31 ++ pack8LE c16 c17 c18 c19 c20 c21 c22 c23)) := by
  rw [ptsToU128_pair64_eq, ptsToU128_pair64_eq]; unfold ptsToU64
  rw [leBytes64_pack8LE, leBytes64_pack8LE, leBytes64_pack8LE, leBytes64_pack8LE]
  have h16 : [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
              c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] =
      ([c0, c1, c2, c3, c4, c5, c6, c7] ++ [c8, c9, c10, c11, c12, c13, c14, c15]) ++
      ([c16, c17, c18, c19, c20, c21, c22, c23] ++ [c24, c25, c26, c27, c28, c29, c30, c31]) := rfl
  rw [h16, ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  change (ptsTo ptr dq _ ∗ ptsTo (ptr + 8#64) dq _) ∗
    (ptsTo (ptr + 16#64) dq _ ∗ ptsTo ((ptr + 16#64) + 8#64) dq _) = _; sep_perm
private theorem trunc8_zext64 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]
private theorem clamp_b0_and_rep (src : BitVec 64) :
    (src &&& 0x000000f8_000000f8#64).truncate 8 = (src.truncate 8 &&& 0xf8#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
private theorem clamp_b31_sym_eq (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
       BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)) = ((b &&& 0x7f#8) ||| 0x40#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
private theorem x25519Pure_eq_of_len32 {scalarBytes uBytes : List (BitVec 8)} (hsc : scalarBytes.length = 32) :
    natToLeBytes 32 (x25519LadderPure (leBytesToNat (clampScalarBytes scalarBytes)) (decodeU255 uBytes)) =
      x25519Pure scalarBytes uBytes := by unfold x25519Pure clampScalar; rw [List.take_of_length_le (by omega)]

private abbrev allOnes128 : BitVec 128 := 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff#128

private theorem ptsTo_split_at_idx (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hbnd : p.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i) dq [bs[i]'hi] ∗
      ptsTo (p + BitVec.ofNat 64 (i + 1)) dq (bs.drop (i + 1))) := by
  have hlen_take : (bs.take i).length = i := List.length_take_of_le (by omega)
  have h1 : bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv => lhs; rw [h1]
  rw [ptsTo_append (by rw [hlen_take, List.length_append, List.length_singleton, List.length_drop]; omega),
      hlen_take, ptsTo_append (by rw [List.length_singleton, List.length_drop]; omega)]
  have hadd : (p + BitVec.ofNat 64 i) + BitVec.ofNat 64 ([bs[i]'hi].length) = p + BitVec.ofNat 64 (i + 1) := by
    change (p + BitVec.ofNat 64 i) + 1#64 = p + BitVec.ofNat 64 (i + 1); rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (i % 2 ^ 64 + 1) % 2 ^ 64 = (i + 1) % 2 ^ 64; omega
  rw [hadd]
private theorem getElem_leBytesToNat_eq (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (bs[i]'hi).toNat = (leBytesToNat bs / 256 ^ i) % 256 := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b rest ih =>
    cases i with
    | zero => rw [List.getElem_cons_zero, leBytesToNat_cons, Nat.pow_zero, Nat.div_one]; have := b.isLt; omega
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      change (rest[j]'hj).toNat = (leBytesToNat (b :: rest) / 256 ^ (j + 1)) % 256
      rw [ih j hj, leBytesToNat_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have := b.isLt; rw [show (leBytesToNat rest * 256 + b.toNat) / 256 = leBytesToNat rest by omega]
private theorem bit_of_byte_eq_leBytesToNat {bs : List (BitVec 8)} {k : Nat}
    (hlen : bs.length = 32) (hk : k < 256) :
    ((bs[k / 8]'(by omega)).toNat / 2 ^ (k % 8)) % 2 = (leBytesToNat bs / 2 ^ k) % 2 := by
  rw [getElem_leBytesToNat_eq bs (k / 8) (by omega)]
  have hp8 : (256 : Nat) ^ (k / 8) = 2 ^ (8 * (k / 8)) := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have hmod : ∀ (m r : Nat), r < 8 → ((m % 256) / 2 ^ r) % 2 = (m / 2 ^ r) % 2 := by
    intro m r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hp8, hmod _ (k % 8) (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod k 8]
private theorem hwBitExtract_eq (b : BitVec 8) {r : Nat} (_hr : r < 8) :
    BitVec.setWidth 64 b >>> r &&& 1#64 = BitVec.ofNat 64 ((b.toNat / 2 ^ r) % 2) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hb := b.isLt; rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  change ((b.toNat / 2 ^ r) &&& 1) = ((b.toNat / 2 ^ r) % 2) % 2 ^ 64
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
private theorem shift32_lsr_and1_eq (b : BitVec 8) {r : Nat} (hr : r < 2 ^ 64) :
    BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 b >>> ((BitVec.truncate 32 (BitVec.ofNat 64 r &&& 7#64)).toNat % 32) &&& 1#32) =
      BitVec.setWidth 64 b >>> (r % 8) &&& 1#64 := by
  have hsh : (BitVec.truncate 32 (BitVec.ofNat 64 r &&& 7#64)).toNat % 32 = r % 8 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    change ((r % 2 ^ 64 &&& 7) % 4294967296) % 32 = r % 8
    rw [Nat.mod_eq_of_lt hr, show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hsh]; apply BitVec.eq_of_toNat_eq; have hb := b.isLt
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by
    change (b.toNat >>> (r % 8) &&& 1) < 2 ^ 64
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
private theorem bv64_sub1_ofNat {x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ 256) :
    BitVec.ofNat 64 x - 1#64 = BitVec.ofNat 64 (x - 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (2 ^ 64 - 1 + x % 2 ^ 64) % 2 ^ 64 = (x - 1) % 2 ^ 64; omega

private structure SimdD8_15Preserved (pre post : MachineRegs) : Prop where
  d8  : post.simd.v8.truncate 64  = pre.simd.v8.truncate 64  := by rfl
  d9  : post.simd.v9.truncate 64  = pre.simd.v9.truncate 64  := by rfl
  d10 : post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 := by rfl
  d11 : post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 := by rfl
  d12 : post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 := by rfl
  d13 : post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 := by rfl
  d14 : post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 := by rfl
  d15 : post.simd.v15.truncate 64 = pre.simd.v15.truncate 64 := by rfl

private theorem SimdD8_15Preserved.trans {a b c : MachineRegs}
    (h1 : SimdD8_15Preserved a b) (h2 : SimdD8_15Preserved b c) : SimdD8_15Preserved a c :=
  ⟨h2.d8.trans h1.d8, h2.d9.trans h1.d9, h2.d10.trans h1.d10, h2.d11.trans h1.d11,
   h2.d12.trans h1.d12, h2.d13.trans h1.d13, h2.d14.trans h1.d14, h2.d15.trans h1.d15⟩
private theorem SimdD8_15Preserved.of_csp {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    SimdD8_15Preserved a b :=
  ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩
private theorem SimdD8_15Preserved.chain_csp {orig pre mid post : MachineRegs}
    (h1 : SimdD8_15Preserved orig pre) (hcs : CalleeSavedPreserved mid post)
    (h2 : SimdD8_15Preserved pre mid := by exact {}) : SimdD8_15Preserved orig post :=
  (h1.trans h2).trans (of_csp hcs)

private theorem u1_toFp_eq_decodeU255 {uBytes : List (BitVec 8)} (hu : uBytes.length = 32) :
    fe51ToFp (fe51FromBytes uBytes) = decodeU255 uBytes % p25519 := by
  rw [fe51ToFp_fe51FromBytes hu]; unfold decodeU255; rw [List.take_of_length_le (by omega)]
private theorem montProj51Valid_init_P : MontProj51Valid ⟨fe51One, fe51Zero⟩ (1, 0) :=
  ⟨⟨fe51One_tight, fe51Zero_tight⟩, Prod.ext fe51ToFp_one fe51ToFp_zero⟩
private theorem montProj51Valid_init_Q (u1 : Fe51) (hu1 : Fe51Tight u1) :
    MontProj51Valid ⟨u1, fe51One⟩ (fe51ToFp u1, 1) := ⟨⟨hu1, fe51One_tight⟩, Prod.ext rfl fe51ToFp_one⟩
private theorem montLadderLoopPure_step (rem k u1Val : Nat) (x0 x1 : Nat × Nat) :
    let bit := (k / 2 ^ rem) % 2
    let dd := montDiffAddAndDoublePure u1Val (if bit == 1 then x1 else x0) (if bit == 1 then x0 else x1)
    montLadderLoopPure (rem + 1) k u1Val x0 x1 =
      montLadderLoopPure rem k u1Val (if bit == 1 then dd.2 else dd.1) (if bit == 1 then dd.1 else dd.2) := by
  dsimp only [montLadderLoopPure]; cases (k / 2 ^ rem) % 2 == 1 <;> rfl

/-! ## 2. `MontgomeryPoint::mul` Sub-Blocks & Inductive Loop (`montgomery_mul_atom_ok`) -/

private abbrev mulAtom :=
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
private abbrev bbAtom := rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev nthAtom :=
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom

private structure MulCalls (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) : Prop where
  bb100 : AbiCallOk onExit (pl.callTarget mulAtom.id 0x100
    (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false)) ctx subtleBlackBoxU8Spec
  bb244 : AbiCallOk onExit (pl.callTarget mulAtom.id 0x244
    (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false)) ctx subtleBlackBoxU8Spec
  dd : ∀ pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1, AbiCallOk onExit (pl.callTarget mulAtom.id 0x204
    (.sym "_RNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_double" false))
    ctx (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1)
  aff : ∀ dst self dSelf pt, AbiCallOk onExit (pl.callTarget mulAtom.id 0x29c
    (.sym "_RNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affine" false))
    ctx (montProjectiveAsAffineSpec dst self dSelf pt)

/-- Invariant stack slots in `[sp0 + 208 .. sp0 + 368)` untouched throughout the ladder loop. -/
private def mulSavedFrame (sp0 spill21 : BitVec 64) (rbOrig : MachineRegs) : SepProp :=
  ptsToUninit (sp0 + 208#64) 12 ∗ ptsToUninit (sp0 + 221#64) 3 ∗
  ptsToU64 (sp0 + 248#64) .full spill21 ∗ ptsToUninit (sp0 + 256#64) 16 ∗
  ptsTo (sp0 + 272#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
  ptsTo (sp0 + 288#64) .full (Arm64.leBytes64 rbOrig.x28 ++ Arm64.leBytes64 rbOrig.x27) ∗
  ptsTo (sp0 + 304#64) .full (Arm64.leBytes64 rbOrig.x26 ++ Arm64.leBytes64 rbOrig.x25) ∗
  ptsTo (sp0 + 320#64) .full (Arm64.leBytes64 rbOrig.x24 ++ Arm64.leBytes64 rbOrig.x23) ∗
  ptsTo (sp0 + 336#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
  ptsTo (sp0 + 352#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19)

private abbrev mulSwapPre (ctx R : SepProp) (rb rbOrig : MachineRegs) (u1 : Fe51) (ptP ptQ : MontProj51) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 368#64) 1312 ∗
  ptsTo ((rbOrig.sp - 368#64) + 8#64) .full (fe51Bytes u1) ∗
  ptsTo ((rbOrig.sp - 368#64) + 48#64) .full (montProj51Bytes ptP) ∗
  ptsTo ((rbOrig.sp - 368#64) + 128#64) .full (montProj51Bytes ptQ) ∗
  ptsToUninit ((rbOrig.sp - 368#64) + 220#64) 1 ∗ R

private abbrev mulLoopRest (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) (endIdx : Nat) (spill21 : BitVec 64) (rbOrig : MachineRegs) : SepProp :=
  ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes ∗
  ptsToU64 (rbOrig.sp - 368#64) .full outPtr ∗
  ptsToU64 ((rbOrig.sp - 368#64) + 224#64) .full scalarPtr ∗
  ptsToU64 ((rbOrig.sp - 368#64) + 232#64) .full 0#64 ∗
  ptsToU64 ((rbOrig.sp - 368#64) + 240#64) .full (BitVec.ofNat 64 endIdx) ∗
  mulSavedFrame (rbOrig.sp - 368#64) spill21 rbOrig

private abbrev mulLoopPre (ctx : SepProp) (rb rbOrig : MachineRegs)
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac) (uBytes scalarBytes : List (BitVec 8))
    (u1 : Fe51) (ptP ptQ : MontProj51) (endIdx : Nat) (spill21 : BitVec 64) : SepProp :=
  mulSwapPre ctx (mulLoopRest outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes endIdx spill21 rbOrig)
    rb rbOrig u1 ptP ptQ

private abbrev mulExitPost (rbOrig : MachineRegs) (outPtr uPtr scalarPtr : BitVec 64)
    (dqU dqSc : Dfrac) (uBytes scalarBytes : List (BitVec 8)) (res : Nat × Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ sepExists fun rb' =>
    ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ regsOwn rb' ∗ StackBelow rbOrig.sp 1680 ∗
    ptsTo outPtr .full (natToLeBytes 32 (fpMul res.1 (fpInv res.2))) ∗
    ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes

private theorem dup_v0_zero :
    (Arm64.mapSimdLanes true 64 0#128 fun _ =>
      BitVec.zeroExtend 128 (0#64 - BitVec.zeroExtend 64 (BitVec.truncate 8 0#64)) &&&
        18446744073709551615#128) = 0#128 := by
  unfold Arm64.mapSimdLanes; simp; rfl
private theorem dup_v0_ones :
    (Arm64.mapSimdLanes true 64 0#128 fun _ =>
      BitVec.zeroExtend 128 (0#64 - BitVec.zeroExtend 64 (BitVec.truncate 8 1#64)) &&&
        18446744073709551615#128) = allOnes128 := by
  unfold Arm64.mapSimdLanes; simp [allOnes128]; decide
private theorem neon_bif_zero (p q : BitVec 128) : XorOp.xor q (AndOp.and (XorOp.xor q p) (BitVec.not 0#128)) = p := by
  change q ^^^ ((q ^^^ p) &&& ~~~0#128) = p; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.not_false, Bool.and_true]; cases p.getLsbD i <;> cases q.getLsbD i <;> rfl
private theorem neon_bit_zero (p q : BitVec 128) : XorOp.xor p (AndOp.and (XorOp.xor p q) 0#128) = p := by
  change p ^^^ ((p ^^^ q) &&& 0#128) = p; simp
private theorem neon_bif_ones (p q : BitVec 128) : XorOp.xor q (AndOp.and (XorOp.xor q p) (BitVec.not allOnes128)) = q := by
  change q ^^^ ((q ^^^ p) &&& ~~~allOnes128) = q; rw [show allOnes128 = ~~~0#128 by decide]; simp
private theorem neon_bit_ones (p q : BitVec 128) : XorOp.xor p (AndOp.and (XorOp.xor p q) allOnes128) = q := by
  change p ^^^ ((p ^^^ q) &&& allOnes128) = q; rw [show allOnes128 = ~~~0#128 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.not_false, Bool.and_true]; cases p.getLsbD i <;> cases q.getLsbD i <;> rfl
private theorem neon_bsl_ones (p q : BitVec 128) : ((q ^^^ p) &&& allOnes128) ^^^ p = q := by
  rw [show allOnes128 = ~~~0#128 by decide]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.not_false, Bool.and_true]; cases p.getLsbD i <;> cases q.getLsbD i <;> rfl
private theorem step_mul_bif_bit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (off : Nat) (isBit : Bool) (rm rn rd : BitVec 5)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded mulAtom pl)
    (hoa : off % 4 = 0 := by decide) (hob : off + 4 ≤ mulAtom.bytes.length := by decide)
    (hnr : Carbon.ObjLink.relocSiteAt mulAtom.relocs off = none := by decide)
    (hal : Nat.max mulAtom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE mulAtom.bytes off) =
      some (.simdThreeSame true true (if isBit then 2#2 else 3#2) rm 3#5 rn rd) := by decide)
    (hcont : Reaches onExit (pl.atomAddr mulAtom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn (rb.writeVReg128 rd (rb.readVReg128 rd ^^^ ((rb.readVReg128 rd ^^^ rb.readVReg128 rn) &&&
        (if isBit then rb.readVReg128 rm else ~~~rb.readVReg128 rm)))) ∗ R) post) :
    Reaches onExit (pl.atomAddr mulAtom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have hpc : (pl.atomAddr mulAtom.id + BitVec.ofNat 64 off) + 4#64 = pl.atomAddr mulAtom.id + BitVec.ofNat 64 (off + 4) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Carbon.ObjLink.step_atom_pure_noReloc hcode hoa hob hnr hal hdec (by cases isBit <;> rfl) (hpc.symm ▸ hcont)
set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
/-- Exit block `+0x244 .. +0x2bc`: NEON `bif`/`bit`/`bsl` selection, `as_affine`, and return. -/
private theorem mul_exit_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac) (uBytes scalarBytes : List (BitVec 8))
    (u1 : Fe51) (ptP ptQ : MontProj51) (x0 x1 : Nat × Nat) (curBit endIdx : Nat) (spill21 : BitVec 64)
    (rbOrig rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mulAtom pl) (hc : MulCalls onExit pl ctx)
    (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64) (hsp_align : rbOrig.sp.toNat % 16 = 0)
    (hsp_bound : 368 ≤ rbOrig.sp.toNat) (hbit : curBit < 2)
    (hP : MontProj51Valid ptP (if curBit == 1 then x1 else x0))
    (hQ : MontProj51Valid ptQ (if curBit == 1 then x0 else x1))
    (hx0_reg : rb.x0 = BitVec.ofNat 64 curBit) (hx22 : rb.x22 = (rbOrig.sp - 368#64) + 128#64)
    (hx29 : rb.x29 = (rbOrig.sp - 368#64) + 272#64) (hsp : rb.sp = rbOrig.sp - 368#64)
    (hsimd : SimdD8_15Preserved rbOrig rb) :
    Reaches onExit (pl.atomAddr mulAtom.id + 0x244#64)
      (mulLoopPre ctx rb rbOrig outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes u1 ptP ptQ endIdx spill21)
      (mulExitPost rbOrig outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes x0) := by
  dsimp only [mulLoopPre, mulSwapPre, mulLoopRest, mulExitPost]
  have hsp'_align := sp_sub368_align hsp_align hsp_bound; have hsp'_bnd80 := sp_slot_bound 48 80 hsp_bound (by decide)
  have hafter_sel (ptSel : MontProj51) (hSel : MontProj51Valid ptSel x0) (rbSel : MachineRegs)
      (hSel_0 : rbSel.x0 = (rbOrig.sp - 368#64) + 48#64) (hSel_8 : rbSel.x8 = outPtr)
      (hSel_sp : rbSel.sp = rbOrig.sp - 368#64) (hSel_simd : SimdD8_15Preserved rbOrig rbSel) :
      Reaches onExit (pl.atomAddr mulAtom.id + 0x29c#64)
        (mulLoopPre ctx rbSel rbOrig outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes u1 ptSel ptQ endIdx spill21)
        (mulExitPost rbOrig outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes x0) := by
    dsimp only [mulLoopPre, mulSwapPre, mulLoopRest, mulExitPost]
    have hwideSel : MontProj51Wide ptSel := hSel.1.toWide
    have hfpSel : fpMul (fe51ToFp ptSel.u) (fpInv (fe51ToFp ptSel.w)) = fpMul x0.1 (fpInv x0.2) := by
      have hpure := hSel.2; unfold MontgomeryDefs.montProj51ToPure at hpure; rw [Prod.mk.injEq] at hpure; rw [hpure.1, hpure.2]
    have hrbSel : rbSel = { rbSel with x0 := (rbOrig.sp - 368#64) + 48#64, x8 := outPtr, sp := rbOrig.sp - 368#64 } := by
      cases rbSel; dsimp only at hSel_0 hSel_8 hSel_sp; subst hSel_0 hSel_8 hSel_sp; rfl
    rw [hrbSel]; sym_call (hc.aff outPtr ((rbOrig.sp - 368#64) + 48#64) .full ptSel)
    have hsimd2 : SimdD8_15Preserved rbOrig rb_ret := SimdD8_15Preserved.chain_csp hSel_simd hcs
    have hcsp_bridge : CalleeSavedPreserved rbOrig { rbOrig with simd := rb_ret.simd } :=
      { d8_eq := hsimd2.d8, d9_eq := hsimd2.d9, d10_eq := hsimd2.d10, d11_eq := hsimd2.d11,
        d12_eq := hsimd2.d12, d13_eq := hsimd2.d13, d14_eq := hsimd2.d14, d15_eq := hsimd2.d15 }
    unfold mulSavedFrame; rw [hfpSel]; sym_block
    rw [fe51Bytes_ptsToU128_eq, montProj51Bytes_ptsToU128_eq, montProj51Bytes_ptsToU128_eq]
    simp only [BitVec.add_assoc]; sym_stack_free; sym_ret
  have hrb0 : rb =
    { rb with
      x0 := BitVec.ofNat 64 curBit, x22 := (rbOrig.sp - 368#64) + 128#64,
      x29 := (rbOrig.sp - 368#64) + 272#64, sp := rbOrig.sp - 368#64 } := by
    cases rb; dsimp only at hx0_reg hx22 hx29 hsp; subst hx0_reg hx22 hx29 hsp; rfl
  rw [hrb0]; sym_call hc.bb244; sym_open_inv as ⟨hx0_1⟩
  have hsimd1 : SimdD8_15Preserved rbOrig rb_ret := SimdD8_15Preserved.chain_csp hsimd hcs
  rcases (show curBit = 0 ∨ curBit = 1 by omega) with rfl | rfl
  · rw [show rb_ret.x0 = 0#64 from hx0_1,
        montProj51Bytes_ptsToU128_eq ((rbOrig.sp - 368#64) + 48#64) .full ptP,
        montProj51Bytes_ptsToU128_eq ((rbOrig.sp - 368#64) + 128#64) .full ptQ]
    simp only [BitVec.add_assoc]; sym_block to 0x268; simp only [dup_v0_zero]
    refine step_mul_bif_bit 0x268 false 0#5 2#5 1#5 hcode (hcont := ?_)
    sym_block to 0x270; refine step_mul_bif_bit 0x270 true 0#5 4#5 3#5 hcode (hcont := ?_)
    sym_block to 0x278; refine step_mul_bif_bit 0x278 true 0#5 5#5 2#5 hcode (hcont := ?_)
    sym_block to 0x284; refine step_mul_bif_bit 0x284 true 0#5 7#5 6#5 hcode (hcont := ?_)
    sym_block to 0x29c; apply reaches_bind_regs; intro rbSel hSel
    refine Carbon.Reaches.bupd_left ?_ (hafter_sel ptP hP rbSel (by rw [hSel]) (by rw [hSel]) (by rw [hSel]) (hsimd1.trans (by rw [hSel]; exact {})))
    dsimp only [mulLoopPre, mulSwapPre, mulLoopRest]
    simp only [neon_bif_zero, neon_bit_zero, BitVec.and_zero, BitVec.zero_xor]
    rw [montProj51Bytes_ptsToU128_eq, montProj51Bytes_ptsToU128_eq]; simp only [BitVec.add_assoc]; sep_frame
  · rw [show rb_ret.x0 = 1#64 from hx0_1,
        montProj51Bytes_ptsToU128_eq ((rbOrig.sp - 368#64) + 48#64) .full ptP,
        montProj51Bytes_ptsToU128_eq ((rbOrig.sp - 368#64) + 128#64) .full ptQ]
    simp only [BitVec.add_assoc]; sym_block to 0x268; simp only [dup_v0_ones]
    refine step_mul_bif_bit 0x268 false 0#5 2#5 1#5 hcode (hcont := ?_)
    sym_block to 0x270; refine step_mul_bif_bit 0x270 true 0#5 4#5 3#5 hcode (hcont := ?_)
    sym_block to 0x278; refine step_mul_bif_bit 0x278 true 0#5 5#5 2#5 hcode (hcont := ?_)
    sym_block to 0x284; refine step_mul_bif_bit 0x284 true 0#5 7#5 6#5 hcode (hcont := ?_)
    sym_block to 0x29c; apply reaches_bind_regs; intro rbSel hSel
    refine Carbon.Reaches.bupd_left ?_ (hafter_sel ptQ hQ rbSel (by rw [hSel]) (by rw [hSel]) (by rw [hSel]) (hsimd1.trans (by rw [hSel]; exact {})))
    dsimp only [mulLoopPre, mulSwapPre, mulLoopRest]
    simp only [neon_bif_ones, neon_bit_ones, neon_bsl_ones]
    rw [montProj51Bytes_ptsToU128_eq, montProj51Bytes_ptsToU128_eq]; simp only [BitVec.add_assoc]; sep_frame

private theorem swap64_mask0 : (0#64 - BitVec.zeroExtend 64 (BitVec.truncate 8 0#64)) = 0#64 := rfl
private theorem swap64_1_p (p q : BitVec 64) :
    ((q ^^^ p) &&& (0#64 - BitVec.zeroExtend 64 (BitVec.truncate 8 1#64))) ^^^ p = q := by
  rw [show (0#64 - BitVec.zeroExtend 64 (BitVec.truncate 8 1#64)) = ~~~0#64 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.not_false, Bool.and_true]; cases p.getLsbD i <;> cases q.getLsbD i <;> rfl
private theorem swap64_1_q (p q : BitVec 64) :
    ((q ^^^ p) &&& (0#64 - BitVec.zeroExtend 64 (BitVec.truncate 8 1#64))) ^^^ q = p := by
  rw [show (0#64 - BitVec.zeroExtend 64 (BitVec.truncate 8 1#64)) = ~~~0#64 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.not_false, Bool.and_true]; cases p.getLsbD i <;> cases q.getLsbD i <;> rfl
set_option maxHeartbeats 800000 in
/-- Swap-and-step block `+0xfc .. +0x214` -> `+0xc4`: swaps `(ptP, ptQ)` by `curBit ^^^ prevBit`,
    calls `differential_add_and_double`, stores `curBit` to `[x29 - 0x34]`, and jumps to `+0xc4`. -/
private theorem mul_swap_and_dd_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (u1 : Fe51) (ptP ptQ : MontProj51) (x0 x1 : Nat × Nat) (prevBit curBit : Nat)
    (rbOrig rb : MachineRegs) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mulAtom pl) (hc : MulCalls onExit pl ctx)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 368 ≤ rbOrig.sp.toNat)
    (hu1_wide : Fe51Wide u1) (hprev : prevBit < 2) (hcur : curBit < 2)
    (hP : MontProj51Valid ptP (if prevBit == 1 then x1 else x0))
    (hQ : MontProj51Valid ptQ (if prevBit == 1 then x0 else x1))
    (hx0_reg : rb.x0 = BitVec.ofNat 64 prevBit) (hx20 : rb.x20 = 0#64) (hx21 : rb.x21 = 0#64)
    (hx22 : rb.x22 = (rbOrig.sp - 368#64) + 128#64) (hx23 : rb.x23 = BitVec.ofNat 64 curBit)
    (hx29 : rb.x29 = (rbOrig.sp - 368#64) + 272#64) (hsp : rb.sp = rbOrig.sp - 368#64)
    (hsimd : SimdD8_15Preserved rbOrig rb)
    (hcont : ∀ (ptP'' ptQ'' : MontProj51) (rbAfter : MachineRegs),
      let dd := montDiffAddAndDoublePure (fe51ToFp u1)
        (if curBit == 1 then x1 else x0) (if curBit == 1 then x0 else x1)
      let x0' := if curBit == 1 then dd.2 else dd.1
      let x1' := if curBit == 1 then dd.1 else dd.2
      MontProj51Valid ptP'' (if curBit == 1 then x1' else x0') →
      MontProj51Valid ptQ'' (if curBit == 1 then x0' else x1') →
      rbAfter.x0 = BitVec.ofNat 64 curBit → rbAfter.x20 = 0#64 → rbAfter.x21 = 0#64 →
      rbAfter.x22 = (rbOrig.sp - 368#64) + 128#64 →
      rbAfter.x29 = (rbOrig.sp - 368#64) + 272#64 → rbAfter.sp = rbOrig.sp - 368#64 →
      SimdD8_15Preserved rbOrig rbAfter →
      Reaches onExit (pl.atomAddr mulAtom.id + 0xc4#64)
        (mulSwapPre ctx R rbAfter rbOrig u1 ptP'' ptQ'') post) :
    Reaches onExit (pl.atomAddr mulAtom.id + 0xfc#64)
      (mulSwapPre ctx R rb rbOrig u1 ptP ptQ) post := by
  dsimp only [mulSwapPre]
  have hbnd_u1 := sp_slot_bound 8 40 hsp_bound (by decide)
  have hbnd_P := sp_slot_bound 48 80 hsp_bound (by decide); have hbnd_Q := sp_slot_bound 128 80 hsp_bound (by decide)
  have hafter_swap (ptP' ptQ' : MontProj51)
      (hP' : MontProj51Valid ptP' (if curBit == 1 then x1 else x0))
      (hQ' : MontProj51Valid ptQ' (if curBit == 1 then x0 else x1)) (rbSw : MachineRegs)
      (hSw_0 : rbSw.x0 = (rbOrig.sp - 368#64) + 48#64) (hSw_1 : rbSw.x1 = (rbOrig.sp - 368#64) + 128#64)
      (hSw_2 : rbSw.x2 = (rbOrig.sp - 368#64) + 8#64) (hSw_20 : rbSw.x20 = 0#64) (hSw_21 : rbSw.x21 = 0#64)
      (hSw_22 : rbSw.x22 = (rbOrig.sp - 368#64) + 128#64) (hSw_23 : rbSw.x23 = BitVec.ofNat 64 curBit)
      (hSw_29 : rbSw.x29 = (rbOrig.sp - 368#64) + 272#64) (hSw_sp : rbSw.sp = rbOrig.sp - 368#64)
      (hSw_simd : SimdD8_15Preserved rbOrig rbSw) :
      Reaches onExit (pl.atomAddr mulAtom.id + 0x204#64)
        (mulSwapPre ctx R rbSw rbOrig u1 ptP' ptQ') post := by
    dsimp only [mulSwapPre]; have hsp_sw := sp_sub368_align hsp_align hsp_bound
    let p0 := if curBit == 1 then x1 else x0; let p1 := if curBit == 1 then x0 else x1
    have hrbSw : rbSw = { rbSw with
        x0 := (rbOrig.sp - 368#64) + 48#64, x1 := (rbOrig.sp - 368#64) + 128#64,
        x2 := (rbOrig.sp - 368#64) + 8#64, x20 := 0#64, x21 := 0#64,
        x22 := (rbOrig.sp - 368#64) + 128#64, x23 := BitVec.ofNat 64 curBit,
        x29 := (rbOrig.sp - 368#64) + 272#64, sp := rbOrig.sp - 368#64 } := by
      cases rbSw; dsimp only at hSw_0 hSw_1 hSw_2 hSw_20 hSw_21 hSw_22 hSw_23 hSw_29 hSw_sp
      subst hSw_0 hSw_1 hSw_2 hSw_20 hSw_21 hSw_22 hSw_23 hSw_29 hSw_sp; rfl
    rw [hrbSw]; sym_call (hc.dd ((rbOrig.sp - 368#64) + 48#64) ((rbOrig.sp - 368#64) + 128#64)
      ((rbOrig.sp - 368#64) + 8#64) .full ptP' ptQ' p0 p1 u1)
    sym_open_inv as ⟨ptP'', ptQ'', hP'', hQ''⟩
    have hsimdDD : SimdD8_15Preserved rbOrig rb_ret := SimdD8_15Preserved.chain_csp hSw_simd hcs
    sym_block to 0xc4; let dd := montDiffAddAndDoublePure (fe51ToFp u1) p0 p1
    let x0' := if curBit == 1 then dd.2 else dd.1; let x1' := if curBit == 1 then dd.1 else dd.2
    have hdd1 : (if curBit == 1 then x1' else x0') = dd.1 := by dsimp only [x0', x1']; cases curBit == 1 <;> rfl
    have hdd2 : (if curBit == 1 then x0' else x1') = dd.2 := by dsimp only [x0', x1']; cases curBit == 1 <;> rfl
    apply reaches_bind_regs; intro rbAfter hafter
    refine Carbon.Reaches.bupd_left (by dsimp only [mulSwapPre]; sep_frame)
      (hcont ptP'' ptQ'' rbAfter (by rw [hdd1]; exact hP'') (by rw [hdd2]; exact hQ'')
        (by rw [hafter]; dsimp only; rcases (show curBit = 0 ∨ curBit = 1 by omega) with rfl | rfl <;> rfl)
        (by rw [hafter]) (by rw [hafter]) (by rw [hafter]) (by rw [hafter]) (by rw [hafter])
        (hsimdDD.trans (by rw [hafter]; exact {})))
  have hrb : rb = { rb with
      x0 := BitVec.ofNat 64 prevBit, x20 := 0#64, x21 := 0#64,
      x22 := (rbOrig.sp - 368#64) + 128#64, x23 := BitVec.ofNat 64 curBit,
      x29 := (rbOrig.sp - 368#64) + 272#64, sp := rbOrig.sp - 368#64 } := by
    cases rb; dsimp only at hx0_reg hx20 hx21 hx22 hx23 hx29 hsp
    subst hx0_reg hx20 hx21 hx22 hx23 hx29 hsp; rfl
  rw [hrb]; sym_block; sym_call hc.bb100; sym_open_inv as ⟨hx0_1⟩
  have hsimd1 : SimdD8_15Preserved rbOrig rb_ret := SimdD8_15Preserved.chain_csp hsimd hcs
  apply reaches_bind_regs; intro rb1 hrb1
  have h1_20 : rb1.x20 = 0#64 := (by rw [hrb1]); have h1_21 : rb1.x21 = 0#64 := (by rw [hrb1])
  have h1_22 : rb1.x22 = (rbOrig.sp - 368#64) + 128#64 := (by rw [hrb1])
  have h1_23 : rb1.x23 = BitVec.ofNat 64 curBit := (by rw [hrb1])
  have h1_29 : rb1.x29 = (rbOrig.sp - 368#64) + 272#64 := (by rw [hrb1])
  have h1_sp : rb1.sp = rbOrig.sp - 368#64 := (by rw [hrb1]); have h1_0_eq : rb1.x0 = rb_ret.x0 := (by rw [hrb1])
  have hsimd1' : SimdD8_15Preserved rbOrig rb1 := hsimd1.trans (by rw [hrb1]; exact {})
  have hswap0 (h1_0 : rb1.x0 = 0#64) (hP0 : MontProj51Valid ptP (if curBit == 1 then x1 else x0))
      (hQ0 : MontProj51Valid ptQ (if curBit == 1 then x0 else x1)) :
      Reaches onExit (pl.atomAddr mulAtom.id + 0x104#64) (mulSwapPre ctx R rb1 rbOrig u1 ptP ptQ) post := by
    dsimp only [mulSwapPre]; have hrb1' : rb1 = { rb1 with
        x0 := 0#64, x20 := 0#64, x21 := 0#64, x22 := (rbOrig.sp - 368#64) + 128#64,
        x23 := BitVec.ofNat 64 curBit, x29 := (rbOrig.sp - 368#64) + 272#64, sp := rbOrig.sp - 368#64 } := by
      cases rb1; dsimp only at h1_0 h1_20 h1_21 h1_22 h1_23 h1_29 h1_sp
      subst h1_0 h1_20 h1_21 h1_22 h1_23 h1_29 h1_sp; rfl
    rw [hrb1', montProj51Bytes_ptsToU64_eq, montProj51Bytes_ptsToU64_eq]; simp only [BitVec.add_assoc]
    sym_block to 0x204; apply reaches_bind_regs; intro rbSw hSw
    refine Reaches.mono_pre ?_ (hafter_swap ptP ptQ hP0 hQ0 rbSw (by rw [hSw]) (by rw [hSw]) (by rw [hSw])
      (by rw [hSw]) (by rw [hSw]) (by rw [hSw]) (by rw [hSw]) (by rw [hSw]) (by rw [hSw])
      (hsimd1'.trans (by rw [hSw]; exact {})))
    dsimp only [mulSwapPre]; rw [montProj51Bytes_ptsToU64_eq, montProj51Bytes_ptsToU64_eq]
    simp only [swap64_mask0, BitVec.and_zero, BitVec.zero_xor, BitVec.add_assoc]; sep_perm
  have hswap1 (h1_0 : rb1.x0 = 1#64) (hQ1 : MontProj51Valid ptQ (if curBit == 1 then x1 else x0))
      (hP1 : MontProj51Valid ptP (if curBit == 1 then x0 else x1)) :
      Reaches onExit (pl.atomAddr mulAtom.id + 0x104#64) (mulSwapPre ctx R rb1 rbOrig u1 ptP ptQ) post := by
    dsimp only [mulSwapPre]; have hrb1' : rb1 = { rb1 with
        x0 := 1#64, x20 := 0#64, x21 := 0#64, x22 := (rbOrig.sp - 368#64) + 128#64,
        x23 := BitVec.ofNat 64 curBit, x29 := (rbOrig.sp - 368#64) + 272#64, sp := rbOrig.sp - 368#64 } := by
      cases rb1; dsimp only at h1_0 h1_20 h1_21 h1_22 h1_23 h1_29 h1_sp
      subst h1_0 h1_20 h1_21 h1_22 h1_23 h1_29 h1_sp; rfl
    rw [hrb1', montProj51Bytes_ptsToU64_eq, montProj51Bytes_ptsToU64_eq]; simp only [BitVec.add_assoc]
    sym_block to 0x204; apply reaches_bind_regs; intro rbSw hSw
    refine Reaches.mono_pre ?_ (hafter_swap ptQ ptP hQ1 hP1 rbSw (by rw [hSw]) (by rw [hSw]) (by rw [hSw])
      (by rw [hSw]) (by rw [hSw]) (by rw [hSw]) (by rw [hSw]) (by rw [hSw]) (by rw [hSw])
      (hsimd1'.trans (by rw [hSw]; exact {})))
    dsimp only [mulSwapPre]; rw [montProj51Bytes_ptsToU64_eq, montProj51Bytes_ptsToU64_eq]
    simp only [swap64_1_p, swap64_1_q, BitVec.add_assoc]; sep_perm
  rcases (show prevBit = 0 ∨ prevBit = 1 by omega) with rfl | rfl <;>
    rcases (show curBit = 0 ∨ curBit = 1 by omega) with rfl | rfl
  · exact Reaches.mono_pre (by dsimp only [mulSwapPre]; sep_perm) (hswap0 (h1_0_eq.trans hx0_1) hP hQ)
  · exact Reaches.mono_pre (by dsimp only [mulSwapPre]; sep_perm) (hswap1 (h1_0_eq.trans hx0_1) hQ hP)
  · exact Reaches.mono_pre (by dsimp only [mulSwapPre]; sep_perm) (hswap1 (h1_0_eq.trans hx0_1) hQ hP)
  · exact Reaches.mono_pre (by dsimp only [mulSwapPre]; sep_perm) (hswap0 (h1_0_eq.trans hx0_1) hP hQ)

/-- Inductive 255-step Kummer ladder loop from `+0xfc` (`rem = 254` down to `0`). -/
private theorem mul_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rem : Nat) (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) (u1 : Fe51) (ptP ptQ : MontProj51)
    (x0 x1 : Nat × Nat) (prevBit : Nat) (spill21 : BitVec 64) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mulAtom pl) (hc : MulCalls onExit pl ctx)
    (hrem : rem ≤ 254) (hlenSc : scalarBytes.length = 32)
    (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64) (hsc_bnd : scalarPtr.toNat + 32 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 368 ≤ rbOrig.sp.toNat)
    (hu1_wide : Fe51Wide u1) (hprev : prevBit < 2)
    (hP : MontProj51Valid ptP (if prevBit == 1 then x1 else x0))
    (hQ : MontProj51Valid ptQ (if prevBit == 1 then x0 else x1))
    (hx0_reg : rb.x0 = BitVec.ofNat 64 prevBit) (hx20 : rb.x20 = 0#64) (hx21 : rb.x21 = 0#64)
    (hx22 : rb.x22 = (rbOrig.sp - 368#64) + 128#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 ((leBytesToNat scalarBytes / 2 ^ rem) % 2))
    (hx29 : rb.x29 = (rbOrig.sp - 368#64) + 272#64) (hsp : rb.sp = rbOrig.sp - 368#64)
    (hsimd : SimdD8_15Preserved rbOrig rb) :
    Reaches onExit (pl.atomAddr mulAtom.id + 0xfc#64)
      (mulLoopPre ctx rb rbOrig outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes u1 ptP ptQ rem spill21)
      (mulExitPost rbOrig outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes
        (montLadderLoopPure (rem + 1) (leBytesToNat scalarBytes) (fe51ToFp u1) x0 x1)) := by
  induction rem generalizing ptP ptQ x0 x1 prevBit rb with
  | zero =>
    let curBit := (leBytesToNat scalarBytes / 2 ^ 0) % 2
    have hcur : curBit < 2 := Nat.mod_lt _ (by omega)
    refine mul_swap_and_dd_reaches u1 ptP ptQ x0 x1 prevBit curBit rbOrig rb
      hcode hc hsp_align hsp_bound hu1_wide hprev hcur hP hQ hx0_reg hx20 hx21 hx22 hx23 hx29 hsp hsimd ?_
    intro ptP'' ptQ'' rbAfter dd x0' x1' hP'' hQ'' ha0 ha20 ha21 ha22 ha29 hasp hasimd
    dsimp only [mulSwapPre, mulLoopRest, mulExitPost]
    have hrbA : rbAfter =
      { rbAfter with
        x0 := BitVec.ofNat 64 curBit, x22 := (rbOrig.sp - 368#64) + 128#64,
        x29 := (rbOrig.sp - 368#64) + 272#64, sp := rbOrig.sp - 368#64 } := by
      cases rbAfter; dsimp only at ha0 ha22 ha29 hasp; subst ha0 ha22 ha29 hasp; rfl
    rw [hrbA]; sym_block to 0x244
    rw [montLadderLoopPure_step 0 (leBytesToNat scalarBytes) (fe51ToFp u1) x0 x1]; dsimp only [montLadderLoopPure]
    apply reaches_bind_regs; intro rbEx hEx
    refine Reaches.mono_pre (by dsimp only [mulLoopPre, mulSwapPre, mulLoopRest]; sep_perm)
      (mul_exit_reaches outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes u1 ptP'' ptQ''
        x0' x1' curBit 0 spill21 rbOrig rbEx hcode hc hout_bnd hsp_align hsp_bound hcur hP'' hQ''
        (by rw [hEx]) (by rw [hEx]) (by rw [hEx]) (by rw [hEx]) (hasimd.trans (by rw [hEx]; exact {})))
  | succ rem' ih =>
    let curBit := (leBytesToNat scalarBytes / 2 ^ (rem' + 1)) % 2
    have hcur : curBit < 2 := Nat.mod_lt _ (by omega)
    rw [montLadderLoopPure_step (rem' + 1) (leBytesToNat scalarBytes) (fe51ToFp u1) x0 x1]
    refine mul_swap_and_dd_reaches u1 ptP ptQ x0 x1 prevBit curBit rbOrig rb
      hcode hc hsp_align hsp_bound hu1_wide hprev hcur hP hQ hx0_reg hx20 hx21 hx22 hx23 hx29 hsp hsimd ?_
    intro ptP'' ptQ'' rbAfter dd x0' x1' hP'' hQ'' ha0 ha20 ha21 ha22 ha29 hasp hasimd
    dsimp only [mulSwapPre, mulLoopRest, mulExitPost]
    have hrbA : rbAfter =
      { rbAfter with
        x0 := BitVec.ofNat 64 curBit, x20 := 0#64, x21 := 0#64,
        x22 := (rbOrig.sp - 368#64) + 128#64, x29 := (rbOrig.sp - 368#64) + 272#64,
        sp := rbOrig.sp - 368#64 } := by
      cases rbAfter; dsimp only at ha0 ha20 ha21 ha22 ha29 hasp
      subst ha0 ha20 ha21 ha22 ha29 hasp; rfl
    rw [hrbA]; sym_block; sym_branch hb244
    · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at hb244; omega
    · sym_block; sym_branch hb2c0
      · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at hb2c0; omega
      · rw [bv64_sub1_ofNat (by omega) (by omega), show rem' + 1 - 1 = rem' by omega]
        have hlsr8 : BitVec.ofNat 64 rem' >>> 3 = BitVec.ofNat 64 (rem' / 8) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          change (rem' % 2 ^ 64) / 8 = (rem' / 8) % 2 ^ 64; omega
        rw [hlsr8, ptsTo_split_at_idx scalarPtr dqSc scalarBytes (rem' / 8) (by omega) (by rw [hlenSc]; exact hsc_bnd)]
        sym_block to 0xfc
        apply reaches_bind_regs; intro rbNext hNext
        have hx23_next : rbNext.x23 = BitVec.ofNat 64 ((leBytesToNat scalarBytes / 2 ^ rem') % 2) := by
          rw [hNext]; dsimp only
          exact (shift32_lsr_and1_eq (scalarBytes[rem' / 8]'(by omega)) (by omega)).trans
            ((hwBitExtract_eq _ (by omega)).trans (congrArg _ (bit_of_byte_eq_leBytesToNat hlenSc (by omega))))
        refine Reaches.mono_pre
          (by dsimp only [mulLoopPre, mulSwapPre, mulLoopRest]
              rw [ptsTo_split_at_idx scalarPtr dqSc scalarBytes (rem' / 8) (by omega) (by rw [hlenSc]; exact hsc_bnd)]
              sep_perm)
          (ih ptP'' ptQ'' x0' x1' curBit rbNext (by omega) hcur hP'' hQ''
            (by rw [hNext]) (by rw [hNext]) (by rw [hNext]) (by rw [hNext])
            hx23_next (by rw [hNext]) (by rw [hNext]) (hasimd.trans (by rw [hNext]; exact {})))

theorem montgomery_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hbb_code : ctx ⊢ CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
    (hnth_code : ctx ⊢ CodeAtomLoaded rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hro_cst : ctx ⊢ RODataAtomLoaded cst16_off880Atom pl)
    (hven : ∀ off ∈ montgomeryMulCallOffsets,
      pl.veneerAt rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
    (hdd_ok : ∀ pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1,
      AbiCallOk onExit (pl.symAddr montDiffAddAndDoubleSym) ctx
        (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1))
    (has_aff_ok : ∀ dst self dSelf pt,
      AbiCallOk onExit (pl.symAddr montProjectiveAsAffineSym) ctx
        (montProjectiveAsAffineSpec dst self dSelf pt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id)
      ctx
      (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes) := by
  have hbb_ctx : AbiCallOk onExit (pl.atomAddr bbAtom.id) ctx subtleBlackBoxU8Spec :=
    AbiCallOk.mono_ctx hbb_code (subtle_black_box_u8_atom_ok onExit pl)
  have hc : MulCalls onExit pl ctx :=
    { bb100 := by have hv := hven 0x100 (by decide); simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, subtleBlackBoxU8Sym] using hsym_bb ▸ hbb_ctx
      bb244 := by have hv := hven 0x244 (by decide); simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, subtleBlackBoxU8Sym] using hsym_bb ▸ hbb_ctx
      dd := fun pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1 => by have hv := hven 0x204 (by decide); simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, montDiffAddAndDoubleSym] using hdd_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1
      aff := fun dst self dSelf pt => by have hv := hven 0x29c (by decide); simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, montProjectiveAsAffineSym] using has_aff_ok dst self dSelf pt }
  have hcall_nth (iterPtr scP : BitVec 64) (dq0 dqBs : Dfrac) (sIdx eIdx n : Nat) (bs : List (BitVec 8)) :
      AbiCallOk onExit
        (pl.callTarget mulAtom.id 0x224
          (.atom rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtomId 0))
        ctx (scalarBitsLeRevNthSpec iterPtr scP dq0 dqBs sIdx eIdx n bs) := by
    have hv := hven 0x224 (by decide)
    have hid : nthAtom.id = rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtomId := by decide
    simpa [LinkPlacement.callTarget, hv, Carbon.ObjLink.LinkPlacement.targetBase_atom_zero, ← hid] using
      AbiCallOk.mono_ctx hnth_code (scalar_bits_le_rev_nth_atom_ok onExit pl iterPtr scP dq0 dqBs sIdx eIdx n bs)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [montgomeryMulSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hlenU, hlenSc, hout_bnd, hu_bnd, hsc_bnd⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hx1 hsp ⊢; subst x8 x0 x1
  let rbOrig : MachineRegs :=
    { x0 := uPtr, x1 := scalarPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7, x8 := outPtr,
      x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14, x15 := x15, x16 := x16, x17 := x17,
      x18 := x18, x19 := x19, x20 := x20, x21 := x21, x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26,
      x27 := x27, x28 := x28, x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
  refine with_roData_bounds lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom hro_one rfl (by decide) fun hal_one hbnd_one => ?_
  refine with_roData_bounds cst16_off880Atom hro_cst rfl (by decide) fun hal_cst hbnd_cst => ?_
  sym_stack_alloc 368; stack_frame split (sp - 368#64)
    [8, 16, 16, 8, 32, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 12, 1, 3, 8, 16, 8, 16, 16, 16, 16, 16, 16, 16]
  sym_block to 0x68; simp only [word64_readSlice_eq]; rw [ptsTo_pair64_eq_u128 ((sp - 368#64) + 8#64) .full]
  sym_block to 0x84; rw [ptsTo_pair64_eq_u128 ((sp - 368#64) + 24#64) .full]
  sym_block to 0x224; simp only [bv64_add_sub_assoc, ro_cst16_v0_eq, ro_lanon_v1_eq, ro_lanon_v2_eq]
  rw [ptsTo_pair128_eq_u128 ((sp - 368#64) + 48#64) .full, ptsTo_iter256_eq ((sp - 368#64) + 232#64)]; simp only [BitVec.add_assoc]
  have hsp0_align := sp_sub368_align hsp hsp_bound; have hiter_bnd := sp_slot_bound 224 24 hsp_bound (by decide)
  sym_call (hcall_nth ((sp - 368#64) + 224#64) scalarPtr .full dqSc 0 256 1 scalarBytes); sym_open_inv as ⟨hx0_nth⟩
  have hsimdNth : SimdD8_15Preserved rbOrig rb_ret := SimdD8_15Preserved.chain_csp (by exact {}) hcs
  let bit254 := (leBytesToNat scalarBytes / 2 ^ 254) % 2
  have hbit254 : bit254 < 2 := Nat.mod_lt _ (by omega)
  rw [show rb_ret.x0 = BitVec.ofNat 64 bit254 from hx0_nth]
  sym_block; sym_branch hbeq2
  · exfalso; rcases (show bit254 = 0 ∨ bit254 = 1 by omega) with hb | hb <;> simp [hb] at hbeq2
  · sym_block to 0xfc
    let u1 := fe51FromBytes uBytes
    have hu1_tight : Fe51Tight u1 := fe51FromBytes_tight uBytes
    have hu1_fp : fe51ToFp u1 = decodeU255 uBytes % p25519 := u1_toFp_eq_decodeU255 hlenU
    apply reaches_bind_regs; intro rbLoop hLoop
    have hx23_loop : rbLoop.x23 = BitVec.ofNat 64 bit254 := by
      rw [hLoop]; dsimp only []; rcases (show bit254 = 0 ∨ bit254 = 1 by omega) with hb | hb <;> rw [hb] <;> rfl
    have hladder_eq : x25519LadderPure (leBytesToNat scalarBytes) (decodeU255 uBytes) =
        let res := montLadderLoopPure 255 (leBytesToNat scalarBytes) (fe51ToFp u1) (1, 0) (fe51ToFp u1, 1)
        fpMul res.1 (fpInv res.2) := by unfold x25519LadderPure; rw [hu1_fp]
    rw [hladder_eq]
    refine Reaches.mono_pre ?_
      (mul_loop_reaches 254 outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes
        u1 ⟨fe51One, fe51Zero⟩ ⟨u1, fe51One⟩ (1, 0) (fe51ToFp u1, 1) 0 0#64 rbOrig rbLoop
        hcode hc (by omega) hlenSc hout_bnd hsc_bnd hsp hsp_bound
        hu1_tight.toWide (by omega) montProj51Valid_init_P (montProj51Valid_init_Q u1 hu1_tight)
        (by rw [hLoop]; rfl) (by rw [hLoop]) (by rw [hLoop]) (by rw [hLoop])
        hx23_loop (by rw [hLoop]) (by rw [hLoop]) (hsimdNth.trans (by rw [hLoop]; exact {})))
    dsimp only [mulLoopPre, mulSwapPre, mulLoopRest, mulExitPost]; unfold mulSavedFrame
    rw [fe51Bytes_ptsToU128_eq ((sp - 368#64) + 8#64),
        ptsTo_montProj51Bytes_split ((sp - 368#64) + 48#64),
        ptsTo_montProj51Bytes_split ((sp - 368#64) + 128#64),
        fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq]
    dsimp only [fe51One, fe51Zero, rbOrig]; unfold ptsToU128 ptsToU64
    simp only [BitVec.add_assoc,
      show (0#64 ++ 1#64 : BitVec 128) = 1#128 from rfl,
      show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl]; sep_frame

/-! ## 3. `MontgomeryPoint::mul_clamped` (`montgomery_mul_clamped_atom_ok`) -/

theorem montgomery_mul_clamped_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr scalarPtr : BitVec 64) (dqU : Dfrac)
    (uBytes scalarBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom pl)
    (hven : pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id 0x34 = none)
    (hmul_ok : ∀ dst uP scP dU dSc uBs scBs,
      AbiCallOk onExit (pl.symAddr montgomeryMulSym) ctx
        (montgomeryMulSpec dst uP scP dU dSc uBs scBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
      ctx
      (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes) := by
  have hcall_mul (dst uP scP : BitVec 64) (dU dSc : Dfrac) (uBs scBs : List (BitVec 8)) :
      AbiCallOk onExit
        (pl.callTarget
          rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id
          0x34 (.sym "_RNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mul" false))
        ctx (montgomeryMulSpec dst uP scP dU dSc uBs scBs) := by
    simpa [LinkPlacement.callTarget, hven, LinkPlacement.targetBase, montgomeryMulSym] using
      hmul_ok dst uP scP dU dSc uBs scBs
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [montgomeryMulClampedSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hlenU, hlenSc, hout_bnd, hu_bnd, hsc_bnd⟩
  have hx25519 := x25519Pure_eq_of_len32 (uBytes := uBytes) hlenSc
  rcases list_len32_expand hlenSc with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hx1 hsp; subst x8 x0 x1
  rw [ptsTo_bytes32_eq scalarPtr .full]; dsimp only [ptsToBytes32]
  sym_stack_alloc 48; stack_frame split (sp - 48#64) [32, 16]; sym_block to 0x28
  simp only [trunc8_zext64_trunc32, clamp_b31_sym_eq, clamp_b0_and_rep, trunc8_zext64]
  let clampedBs :=
    [(b0 &&& 0xf8#8), b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, ((b31 &&& 0x7f#8) ||| 0x40#8)]
  have hfold_sc : ptsTo scalarPtr .full clampedBs =
      ptsToBytes32 scalarPtr .full (b0 &&& 0xf8#8) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 ((b31 &&& 0x7f#8) ||| 0x40#8) :=
    ptsTo_bytes32_eq scalarPtr .full _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only [clampedBs, ptsToBytes32] at hfold_sc
  apply reaches_bind_regs; intro rbCl hCl
  refine Reaches.mono_pre
    (show _ ⊢ (ctx ∗ regsOwn rbCl ∗ StackBelow (sp - 48#64) 1680 ∗
        ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr .full clampedBs ∗
        ptsToUninit (sp - 48#64) 32 ∗
        ptsTo ((sp - 48#64) + 32#64) .full (Arm64.leBytes64 x29 ++ Arm64.leBytes64 x30)) by
      dsimp only [clampedBs]; rw [hfold_sc]; sep_perm) ?_
  dsimp only [clampedBs]; rw [hCl, ptsTo_list32_ptsToU128_eq scalarPtr .full]; sym_block
  apply reaches_bind_regs; intro rbCall hCall
  refine Reaches.mono_pre
    (show _ ⊢ (ctx ∗ regsOwn rbCall ∗ StackBelow (sp - 48#64) 1680 ∗
        ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗
        ptsTo scalarPtr .full clampedBs ∗ ptsTo (sp - 48#64) .full clampedBs ∗
        ptsTo ((sp - 48#64) + 32#64) .full (Arm64.leBytes64 x29 ++ Arm64.leBytes64 x30)) by
      have hlen128 (v : BitVec 128) : (Arm64.leBytes128 v).length = 16 := rfl
      dsimp only [clampedBs]
      rw [Carbon.ptsTo_append (addr := sp - 48#64) (by rw [hlen128, hlen128]; decide),
          hlen128, ptsTo_list32_ptsToU128_eq scalarPtr .full, ptsTo_list32_ptsToU128_eq (sp - 48#64) .full]
      unfold ptsToU128; sep_perm) ?_
  rw [hCall]; sym_call (hcall_mul outPtr uPtr (sp - 48#64) dqU .full uBytes clampedBs)
  sym_block; dsimp only [clampedBs]; sym_stack_free
  have hclamp_eq : clampedBs = clampScalarBytes
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := rfl
  dsimp only [clampedBs] at hclamp_eq; rw [hclamp_eq, hx25519]; sym_ret

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder
