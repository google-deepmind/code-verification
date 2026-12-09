/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.IR.SimdLib
import GeneratedLean.VDec.ScalarFromBytesWideDecomp

/-!
# Verification of `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide` (`ScalarWide`)

Proves `0-sorry` `AbiCallOk` specifications (`scalar_from_bytes_mod_order_wide_atom_ok`,
`scalar_from_bytes_mod_order_wide_sym_ok`, and `scalar_from_bytes_mod_order_wide_sym_stack_ok`)
for the 284-instruction wide 512-bit modular reduction
`<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide` via `ProofLib.VDec` `LowIR`
(`GeneratedLean.VDec.ScalarFromBytesWideDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_uninit_of_full ptsToUninit_add bupd_intro bupd_frame_l bupd_frame_r bupd_sepConj)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (leBytesToNat_cons)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Sym subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (Scalar52 pow2_260 rInvModL rInvModL_spec
  pow2_260_mod_L pow2_520_mod_L scalar52Val scalar52Bytes length_scalar52Bytes scalar52PtsTo
  ptsTo_scalar52Bytes_eq Scalar52Limbs52 Scalar52Bounded Scalar52Canonical scalar52RR scalar52RModL
  scalar52RR_canonical scalar52RModL_canonical mul_lt_pow2_260_edOrderL_of_canonical_right
  bv64_and_mask52_toNat uxtb_uxtb_eq condSubL_spec d2_sub_norm)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont (scalar52MontgomeryMulSpec
  scalar52_montgomery_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (lane64_zipSimdLanes_64
  append_zero64_ushr_trunc64 uzp1_tree_leBytes128 scalar52PackedList
  scalar52PackedList_eq_natToLeBytes32 scalar52_add_carry_spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Generated.Crypto (
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtomId
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom curve25519_dalek_cst16_off20Atom
  curve25519_dalek_cst16_off30Atom curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom
  curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom curve25519_dalek_cst16_off80Atom
  curve25519_dalek_cst16_off90Atom curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom)
open GeneratedLean.VDec.ScalarFromBytesWideDecomp (
  scalarFromBytesWideMachCFG scalarFromBytesWideHints scalarFromBytesWideIR
  scalarFromBytesWide_decompiled scalarFromBytesWide_all64 scalarFromBytesWide_noVen)
open VDec.IR (IRFn CalleeEnv IRCallSpec IRReaches Val allocasUninit wpOps
  wpOps_pure_left wpOps_bupd wpOps_call0 wpOps_call1
  evalSimdInsDupVecVal evalSimdThreeSameVal evalSimdPermuteVal
  evalSimdPermuteVal_uzp1_16b evalSimdPermuteVal_uzp1_8h evalSimdPermuteVal_uzp1_4s)
open VDec.Lift (calleeEnvOfList abiCallSpec abiCallSpecSret CalleeAbiEnv calleeAbiEnv_ofList
  calleeEntryOk_abi_target calleeEntryOk_data abiCallOk_conseq_ctx
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16 irFnOkWith_abiSret1)

/-! ## 1. Exported Symbol Name, Loaded Context, Placement, & `AbiSpec` -/

/-- Mangled symbol name for `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide`. -/
@[expose] def scalarFromBytesModOrderWideSym : String :=
  "_RNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wide"

/-- Persistent loaded `.text` (3 `CodeAtom`s) and `.rodata` (15 `ObjDataAtom`s) context for
    `Scalar::from_bytes_mod_order_wide`. -/
@[expose] def ScalarWideLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
  CodeAtomLoaded rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom pl ∗
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off0Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off10Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off20Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off30Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off40Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off50Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off60Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off70Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off80Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off90Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_offa0Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_offb0Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_offc0Atom pl

instance instSepPersistentScalarWideLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarWideLoadedCtx pl) := by
  unfold ScalarWideLoadedCtx; infer_instance

/-- Linker symbol and veneer placement invariants for `Scalar::from_bytes_mod_order_wide` and its
    callees (`Scalar52::montgomery_mul`, `subtle::black_box::<u8>`). -/
structure ScalarWidePlacement (pl : LinkPlacement) : Prop where
  sym_wide : pl.symAddr scalarFromBytesModOrderWideSym =
    pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id := by decide
  sym_mont_mul : pl.symAddr "_RNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mul" =
    pl.atomAddr rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id := by decide
  sym_black_box : pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
    pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide
  ven_wide_1f0 : pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x1f0 = none := by decide
  ven_wide_218 : pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x218 = none := by decide
  ven_wide_2dc : pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x2dc = none := by decide
  ven_mont_4a4 : pl.veneerAt rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id 0x4a4 = none := by decide

/-- Parameterized-stack AAPCS64 contract for `Scalar::from_bytes_mod_order_wide(in_x0, sret_x8)`. -/
@[expose] def scalarFromBytesModOrderWideStackSpec (stackNeed : Nat)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ bs.length = 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

/-- Exact-stack (`448`B = `192`B frame + `256`B `Scalar52::montgomery_mul`) AAPCS64 contract for
    `Scalar::from_bytes_mod_order_wide(in_x0, sret_x8)`. -/
@[expose] def scalarFromBytesModOrderWideSpec
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec :=
  scalarFromBytesModOrderWideStackSpec 448 inPtr sretPtr dq bs

/-! ## 2. Pure 64-Byte Unpacking, Modular Congruence, & NEON Packing Math -/

private theorem append_toNat {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).toNat = lo.toNat + hi.toNat * 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  change (hi ++ lo).getLsbD i = (lo.toNat + hi.toNat * 2 ^ n).testBit i
  rw [BitVec.getLsbD_append]
  by_cases hin : i < n
  · simp only [hin, ↓reduceIte]
    have ht := Nat.testBit_mod_two_pow (lo.toNat + hi.toNat * 2 ^ n) n i
    simp only [hin, decide_true, Bool.true_and] at ht
    rw [← ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt]; rfl
  · simp only [hin, ↓reduceIte]
    have hik : i = n + (i - n) := by omega
    conv => rhs; rw [hik, Nat.add_comm n (i - n), ← Nat.testBit_div_two_pow,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
    rfl

private theorem leBytesToNat_append (xs ys : List (BitVec 8)) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + leBytesToNat ys * 256 ^ xs.length := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons x xs ih =>
    simp only [List.cons_append, leBytesToNat_cons, ih, List.length_cons, Nat.pow_succ',
      Nat.add_mul, ← Nat.mul_assoc, Nat.mul_right_comm (leBytesToNat ys) 256]; omega

private theorem leBytes64_word64_of_len8 {xs : List (BitVec 8)} (h : xs.length = 8) :
    ∃ w : BitVec 64, xs = Arm64.leBytes64 w := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
  dsimp only [Arm64.leBytes64]; simp only [List.cons.injEq, and_true]
  refine ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩

private theorem exists_u64x8_of_len64 {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
      bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
        (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
        (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7)))))) := by
  have hd : ∀ (m n k : Nat), m + n = k → bs.drop m = (bs.drop m).take n ++ bs.drop k :=
    fun m n k h => by subst h; rw [← List.drop_drop, List.take_append_drop]
  obtain ⟨w0, hw0⟩ := leBytes64_word64_of_len8 (xs := bs.take 8) (by simp [hlen])
  obtain ⟨w1, hw1⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 8).take 8) (by simp [hlen])
  obtain ⟨w2, hw2⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 16).take 8) (by simp [hlen])
  obtain ⟨w3, hw3⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 24).take 8) (by simp [hlen])
  obtain ⟨w4, hw4⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 32).take 8) (by simp [hlen])
  obtain ⟨w5, hw5⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 40).take 8) (by simp [hlen])
  obtain ⟨w6, hw6⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 48).take 8) (by simp [hlen])
  obtain ⟨w7, hw7⟩ := leBytes64_word64_of_len8 (xs := bs.drop 56) (by simp [hlen])
  refine ⟨w0, w1, w2, w3, w4, w5, w6, w7, ?_⟩
  rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4, ← hw5, ← hw6, ← hw7,
      ← hd 48 8 56 rfl, ← hd 40 8 48 rfl, ← hd 32 8 40 rfl, ← hd 24 8 32 rfl,
      ← hd 16 8 24 rfl, ← hd 8 8 16 rfl, List.take_append_drop]

private def wideLoW64 (w0 w1 w2 w3 w4 : BitVec 64) : Scalar52 where
  l0 := w0 &&& 0x000f_ffff_ffff_ffff#64
  l1 := (((w1 ++ w0 : BitVec 128) >>> 52).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l2 := (((w2 ++ w1 : BitVec 128) >>> 40).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l3 := (((w3 ++ w2 : BitVec 128) >>> 28).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l4 := (((w4 ++ w3 : BitVec 128) >>> 16).truncate 64) &&& 0x000f_ffff_ffff_ffff#64

private def wideHiW64 (w4 w5 w6 w7 : BitVec 64) : Scalar52 where
  l0 := (w4 >>> 4) &&& 0x000f_ffff_ffff_ffff#64
  l1 := (((w5 ++ w4 : BitVec 128) >>> 56).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l2 := (((w6 ++ w5 : BitVec 128) >>> 44).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l3 := (((w7 ++ w6 : BitVec 128) >>> 32).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l4 := w7 >>> 20

private theorem mask52_lt (x : BitVec 64) : (x &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 := by
  rw [bv64_and_mask52_toNat]; exact Nat.mod_lt _ (by decide)

private theorem wideLoW64_limbs52 (w0 w1 w2 w3 w4 : BitVec 64) :
    Scalar52Limbs52 (wideLoW64 w0 w1 w2 w3 w4) :=
  ⟨mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _⟩

private theorem wideHiW64_bounded (w4 w5 w6 w7 : BitVec 64) :
    Scalar52Bounded (wideHiW64 w4 w5 w6 w7) := by
  refine ⟨mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, ?_⟩
  dsimp only [wideHiW64]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw7 := w7.isLt; have : (2 ^ 20 : Nat) = 1048576 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl⟩
  omega

private theorem leBytesToNat_leBytes64 (w : BitVec 64) :
    leBytesToNat (Arm64.leBytes64 w) = w.toNat := by
  have he : ∀ s : Nat, (BitVec.extractLsb' s 8 w).toNat = (w.toNat / 2 ^ s) % 256 := fun s => by
    have h : BitVec.extractLsb' s 8 w = BitVec.truncate 8 (w >>> s) := by bv_bits
    rw [h, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  dsimp only [Arm64.leBytes64]
  simp only [leBytesToNat_cons, show leBytesToNat [] = 0 from rfl, he]
  have hw := w.isLt
  have : (2 ^ 0 : Nat) = 1 ∧ (2 ^ 8 : Nat) = 256 ∧ (2 ^ 16 : Nat) = 65536 ∧
      (2 ^ 24 : Nat) = 16777216 ∧ (2 ^ 32 : Nat) = 4294967296 ∧ (2 ^ 40 : Nat) = 1099511627776 ∧
      (2 ^ 48 : Nat) = 281474976710656 ∧ (2 ^ 56 : Nat) = 72057594037927936 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  omega

private theorem extr_mask52_toNat (hi lo : BitVec 64) (sh : Nat) (hsh : 12 ≤ sh) (hle : sh ≤ 64) :
    ((((hi ++ lo : BitVec 128) >>> sh).truncate 64) &&& 0x000f_ffff_ffff_ffff#64).toNat =
      lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ (sh - 12)) * 2 ^ (64 - sh) := by
  rw [bv64_and_mask52_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, append_toNat]
  have hp64 : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← Nat.pow_add, show sh + (64 - sh) = 64 by omega]
  have hp52 : 2 ^ 52 = 2 ^ (64 - sh) * 2 ^ (sh - 12) := by rw [← Nat.pow_add, show (64 - sh) + (sh - 12) = 52 by omega]
  have hdiv : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ sh = lo.toNat / 2 ^ sh + hi.toNat * 2 ^ (64 - sh) := by
    rw [hp64, ← Nat.mul_assoc, Nat.mul_comm hi.toNat (2 ^ sh), Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos sh)]
  have hlt : lo.toNat / 2 ^ sh < 2 ^ (64 - sh) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh), Nat.mul_comm, ← hp64]; exact lo.isLt
  rw [hdiv, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), hp52]
  have hms : hi.toNat = hi.toNat % 2 ^ (sh - 12) + (hi.toNat / 2 ^ (sh - 12)) * 2 ^ (sh - 12) :=
    (Nat.mod_add_div' hi.toNat _).symm
  conv => lhs; rw [hms, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ (sh - 12)) (2 ^ (64 - sh)),
    ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by
    have hmul := Nat.mul_le_mul_right (2 ^ (64 - sh)) (Nat.succ_le_of_lt (Nat.mod_lt hi.toNat (Nat.two_pow_pos (sh - 12))))
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (sh - 12)) (2 ^ (64 - sh))] at hmul; omega)

private theorem leBytesToNat_leBytes64_x8_eq (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    leBytesToNat (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
      (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))) =
    scalar52Val (wideLoW64 w0 w1 w2 w3 w4) + scalar52Val (wideHiW64 w4 w5 w6 w7) * pow2_260 := by
  have hl : ∀ w : BitVec 64, (Arm64.leBytes64 w).length = 8 := fun _ => rfl
  simp only [leBytesToNat_append, leBytesToNat_leBytes64, hl]
  have hsplit : ∀ n a b : Nat, (n % 2 ^ a) * 2 ^ b + (n / 2 ^ a) * 2 ^ (a + b) = n * 2 ^ b := fun n a b => by
    rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div']
  have hlo : scalar52Val (wideLoW64 w0 w1 w2 w3 w4) =
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 + (w4.toNat % 16) * 2 ^ 256 := by
    unfold scalar52Val wideLoW64; dsimp only
    rw [bv64_and_mask52_toNat, extr_mask52_toNat w1 w0 52 (by omega) (by omega),
        extr_mask52_toNat w2 w1 40 (by omega) (by omega), extr_mask52_toNat w3 w2 28 (by omega) (by omega),
        extr_mask52_toNat w4 w3 16 (by omega) (by omega)]
    have d0 := Nat.mod_add_div' w0.toNat (2 ^ 52)
    have d1 := hsplit w1.toNat 40 64; have d2 := hsplit w2.toNat 28 128; have d3 := hsplit w3.toNat 16 192
    simp only [Nat.add_mul, Nat.mul_assoc, show (2 ^ 4 : Nat) = 16 from rfl,
      show (2 ^ 12 * 2 ^ 52 : Nat) = 2 ^ 64 by decide, show (2 ^ 24 * 2 ^ 104 : Nat) = 2 ^ 128 by decide,
      show (2 ^ 36 * 2 ^ 156 : Nat) = 2 ^ 192 by decide, show (2 ^ 48 * 2 ^ 208 : Nat) = 2 ^ 256 by decide]
    omega
  have hhi : scalar52Val (wideHiW64 w4 w5 w6 w7) =
      w4.toNat / 16 + w5.toNat * 2 ^ 60 + w6.toNat * 2 ^ 124 + w7.toNat * 2 ^ 188 := by
    unfold scalar52Val wideHiW64; dsimp only
    rw [bv64_and_mask52_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        extr_mask52_toNat w5 w4 56 (by omega) (by omega), extr_mask52_toNat w6 w5 44 (by omega) (by omega),
        extr_mask52_toNat w7 w6 32 (by omega) (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have d4 : (w4.toNat / 16) % 2 ^ 52 + (w4.toNat / 2 ^ 56) * 2 ^ 52 = w4.toNat / 16 := by
      rw [show w4.toNat / 2 ^ 56 = (w4.toNat / 16) / 2 ^ 52 by
        rw [Nat.div_div_eq_div_mul, show (16 * 2 ^ 52 : Nat) = 2 ^ 56 by decide]]
      exact Nat.mod_add_div' _ _
    have d5 := hsplit w5.toNat 44 60; have d6 := hsplit w6.toNat 32 124; have d7 := hsplit w7.toNat 20 188
    simp only [Nat.add_mul, Nat.mul_assoc, show (2 ^ 4 : Nat) = 16 from rfl,
      show (2 ^ 8 * 2 ^ 52 : Nat) = 2 ^ 60 by decide, show (2 ^ 20 * 2 ^ 104 : Nat) = 2 ^ 124 by decide,
      show (2 ^ 32 * 2 ^ 156 : Nat) = 2 ^ 188 by decide]
    omega
  rw [hlo, hhi]
  have hw4 : (w4.toNat % 16) * 2 ^ 256 + (w4.toNat / 16) * pow2_260 = w4.toNat * 2 ^ 256 := by
    rw [show pow2_260 = 16 * 2 ^ 256 by unfold pow2_260; decide, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div']
  simp only [Nat.add_mul, Nat.mul_assoc, show (256 ^ 8 : Nat) = 2 ^ 64 by decide,
    show (2 ^ 64 * 2 ^ 64 : Nat) = 2 ^ 128 by decide, show (2 ^ 64 * 2 ^ 128 : Nat) = 2 ^ 192 by decide,
    show (2 ^ 64 * 2 ^ 192 : Nat) = 2 ^ 256 by decide,
    show (2 ^ 60 * pow2_260 : Nat) = 2 ^ 64 * 2 ^ 256 by unfold pow2_260; decide,
    show (2 ^ 124 * pow2_260 : Nat) = 2 ^ 128 * 2 ^ 256 by unfold pow2_260; decide,
    show (2 ^ 188 * pow2_260 : Nat) = 2 ^ 192 * 2 ^ 256 by unfold pow2_260; decide] at hw4 ⊢
  omega

private theorem wide_mont_add_mod_eq {lo hi loRed hiRed out : Scalar52} {bs : List (BitVec 8)}
    (hbs : leBytesToNat bs = scalar52Val lo + scalar52Val hi * pow2_260)
    (hlo : scalar52Val loRed = (scalar52Val lo * scalar52Val scalar52RModL * rInvModL) % edOrderL)
    (hhi : scalar52Val hiRed = (scalar52Val hi * scalar52Val scalar52RR * rInvModL) % edOrderL)
    (hout : scalar52Val out = (scalar52Val loRed + scalar52Val hiRed) % edOrderL) :
    scalar52Val out = leBytesToNat bs % edOrderL := by
  have hlo_mod : scalar52Val loRed % edOrderL = scalar52Val lo % edOrderL := by
    rw [hlo, Nat.mod_mod, ← pow2_260_mod_L, ← Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod,
        Nat.mul_assoc, ← Nat.mul_mod_mod (scalar52Val lo), rInvModL_spec, Nat.mul_one]
  have hhi_mod : scalar52Val hiRed % edOrderL = (scalar52Val hi * pow2_260) % edOrderL := by
    rw [hhi, Nat.mod_mod, ← pow2_520_mod_L, ← Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    simp only [Nat.mul_assoc]
    rw [← Nat.mul_assoc (scalar52Val hi) pow2_260, ← Nat.mul_mod_mod (scalar52Val hi * pow2_260),
        rInvModL_spec, Nat.mul_one]
  rw [hout, Nat.add_mod, hlo_mod, hhi_mod, ← Nat.add_mod, ← hbs]

private theorem scalar52PackedList_unmasked_eq_natToLeBytes32
    {s0 s1 s2 s3 s4 : BitVec 64} {out : Scalar52} (hcan : Scalar52Canonical out)
    (hs0 : s0.toNat % 2 ^ 52 = out.l0.toNat) (hs1 : s1.toNat % 2 ^ 52 = out.l1.toNat)
    (hs2 : s2.toNat % 2 ^ 52 = out.l2.toNat) (hs3 : s3.toNat % 2 ^ 52 = out.l3.toNat)
    (hs4 : s4 = out.l4) :
    scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (scalar52Val out) := by
  have hmk : ∀ (s l : BitVec 64), s.toNat % 2 ^ 52 = l.toNat → s &&& 0x000f_ffff_ffff_ffff#64 = l :=
    fun s l h => BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, h])
  have hm0 := hmk s0 out.l0 hs0; have hm1 := hmk s1 out.l1 hs1
  have hm2 := hmk s2 out.l2 hs2; have hm3 := hmk s3 out.l3 hs3
  have ht : ∀ {s l : BitVec 64} (sh : Nat), s &&& 0x000f_ffff_ffff_ffff#64 = l → sh ≤ 44 →
      (s >>> sh).truncate 8 = (l >>> sh).truncate 8 := by
    intro s l sh heq hsh; subst heq; bv_bits
  have hs : ∀ {a0 l0 a1 l1 : BitVec 64}, a0 &&& 0x000f_ffff_ffff_ffff#64 = l0 →
      a1 &&& 0x000f_ffff_ffff_ffff#64 = l1 →
      (((a0 >>> 48 &&& 15#64) ||| (a1 <<< 4))).truncate 8 = (((l0 >>> 48 &&& 15#64) ||| (l1 <<< 4))).truncate 8 := by
    intro a0 l0 a1 l1 h0 h1; subst h0 h1; bv_bits
  rw [← scalar52PackedList_eq_natToLeBytes32 hcan.1]
  dsimp only [scalar52PackedList]
  rw [hs4, show s0.truncate 8 = out.l0.truncate 8 from by simpa using ht 0 hm0 (by omega),
      ht 8 hm0 (by omega), ht 16 hm0 (by omega), ht 24 hm0 (by omega), ht 32 hm0 (by omega), ht 40 hm0 (by omega),
      hs hm0 hm1, ht 4 hm1 (by omega), ht 12 hm1 (by omega), ht 20 hm1 (by omega), ht 28 hm1 (by omega),
      ht 36 hm1 (by omega), ht 44 hm1 (by omega),
      show s2.truncate 8 = out.l2.truncate 8 from by simpa using ht 0 hm2 (by omega),
      ht 8 hm2 (by omega), ht 16 hm2 (by omega), ht 24 hm2 (by omega), ht 32 hm2 (by omega), ht 40 hm2 (by omega),
      hs hm2 hm3, ht 4 hm3 (by omega), ht 12 hm3 (by omega), ht 20 hm3 (by omega), ht 28 hm3 (by omega),
      ht 36 hm3 (by omega), ht 44 hm3 (by omega)]

/-! ## 3. VDec SIMD & `.rodata` Helpers -/

private theorem lane64_append64_0 (hi lo : BitVec 64) : AtomSep.Pure.lane64 (hi ++ lo) 0 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane64 _ 0 k hk, Nat.zero_mul, Nat.zero_add, BitVec.getLsbD_append]; simp [hk]

private theorem lane64_append64_1 (hi lo : BitVec 64) : AtomSep.Pure.lane64 (hi ++ lo) 1 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane64 _ 1 k hk, Nat.one_mul, BitVec.getLsbD_append]
  simp [show ¬(64 + k < 64) by omega]

private theorem evalDup2d_eq (x : BitVec 64) :
    evalSimdInsDupVecVal true false 8#5 1#4 (0#64 ++ x) 0#128 = x ++ x := by
  rw [← ScalarPackBase.zext128_eq_append]
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [VDec.IR.lane64_evalSimdInsDupVecVal_dup_gpr (by decide) _ _ hi]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [lane64_append64_0]; bv_bits
  · rw [lane64_append64_1]; bv_bits

private theorem evalIns2d1_eq (x a1 a0 : BitVec 64) :
    evalSimdInsDupVecVal true false 24#5 3#4 (0#64 ++ x) (a1 ++ a0) = x ++ a0 := by
  rw [← ScalarPackBase.zext128_eq_append, VDec.IR.evalSimdInsDupVecVal_ins_gpr]
  change Arm64.setSimdLane (a1 ++ a0) 64 1 (x.zeroExtend 128) = x ++ a0
  dsimp only [Arm64.setSimdLane]
  have hm : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
  rw [hm]; bv_bits

private theorem evalUshl2d_eq (a1 a0 : BitVec 64) (c : BitVec 128) (sh1 sh0 : Nat)
    (h0 : ((0#64 ++ c.truncate 64 : BitVec 128).truncate 8).toInt = -(sh0 : Int) := by decide)
    (h1 : ((0#64 ++ (c >>> 64).truncate 64 : BitVec 128).truncate 8).toInt = -(sh1 : Int) := by decide)
    (hs0 : sh0 < 64 := by decide) (hs1 : sh1 < 64 := by decide) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) c 0#128 = (a1 >>> sh1) ++ (a0 >>> sh0) := by
  have hc : c = (c >>> 64).truncate 64 ++ c.truncate 64 := by bv_bits
  conv => lhs; rw [hc]
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  have hm : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
  have hl : ∀ (a k : BitVec 64) (sh : Nat), ((0#64 ++ k : BitVec 128).truncate 8).toInt = -(sh : Int) → sh < 64 →
      ((if ((0#64 ++ k : BitVec 128).truncate 8).toInt ≥ 0 then
          if ((0#64 ++ k : BitVec 128).truncate 8).toInt.toNat ≥ 64 then 0#128
          else ((0#64 ++ a : BitVec 128) <<< ((0#64 ++ k : BitVec 128).truncate 8).toInt.toNat) &&& 0xffffffffffffffff#128
        else
          if (-((0#64 ++ k : BitVec 128).truncate 8).toInt).toNat ≥ 64 then 0#128
          else (0#64 ++ a : BitVec 128) >>> (-((0#64 ++ k : BitVec 128).truncate 8).toInt).toNat).truncate 64) =
      a >>> sh := by
    intro a k sh hk hlt; rw [hk]
    by_cases hsh0 : sh = 0
    · subst hsh0
      have hz : (-((0 : Nat) : Int)) = 0 := rfl
      rw [hz]; simp only [ge_iff_le, Int.le_refl, ↓reduceIte, Int.toNat_zero, show ¬(64 ≤ 0) by omega,
        BitVec.shiftLeft_zero, BitVec.ushiftRight_zero]
      bv_bits
    · have hneg : ¬(-(sh : Int) ≥ 0) := by omega
      have hnat : (- -(sh : Int)).toNat = sh := by omega
      simp only [hneg, ↓reduceIte, hnat, show ¬(64 ≤ sh) by omega, append_zero64_ushr_trunc64]
  dsimp only [evalSimdThreeSameVal]
  have h64 : (8 <<< (3#2 : BitVec 2).toNat) = 64 := rfl
  simp only [show (8#5 == 3#5) = false from rfl, show ((3#2 == 3#2) && !true) = false from rfl,
    show (8#5 == 16#5) = false from rfl, show (8#5 == 17#5) = false from rfl,
    show (8#5 == 7#5) = false from rfl, show (8#5 == 6#5) = false from rfl,
    show (8#5 == 8#5) = true from rfl, Bool.false_eq_true, Bool.true_or, ↓reduceIte, h64, hm]
  rw [lane64_zipSimdLanes_64 a1 a0 ((c >>> 64).truncate 64) (c.truncate 64) _ hi]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [↓reduceIte, lane64_append64_0]; exact hl a0 _ sh0 h0 hs0
  · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, lane64_append64_1]; exact hl a1 _ sh1 h1 hs1

private theorem ushl_c0 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffffc0000000000000000#128 0#128 = (a1 >>> 4) ++ a0 := by simpa using evalUshl2d_eq a1 a0 _ 4 0
private theorem ushl_c10 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff0fffffffffffffff8#128 0#128 = (a1 >>> 16) ++ (a0 >>> 8) := evalUshl2d_eq a1 a0 _ 16 8
private theorem ushl_c20 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0x0000000000000000ffffffffffffffd4#128 0#128 = a1 ++ (a0 >>> 44) := by simpa using evalUshl2d_eq a1 a0 _ 0 44
private theorem ushl_c30 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffdcffffffffffffffe4#128 0#128 = (a1 >>> 36) ++ (a0 >>> 28) := evalUshl2d_eq a1 a0 _ 36 28
private theorem ushl_c40 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffecfffffffffffffff4#128 0#128 = (a1 >>> 20) ++ (a0 >>> 12) := evalUshl2d_eq a1 a0 _ 20 12
private theorem ushl_c50 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe8fffffffffffffff0#128 0#128 = (a1 >>> 24) ++ (a0 >>> 16) := evalUshl2d_eq a1 a0 _ 24 16
private theorem ushl_c60 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff80000000000000000#128 0#128 = (a1 >>> 8) ++ a0 := by simpa using evalUshl2d_eq a1 a0 _ 8 0
private theorem ushl_c70 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffd8ffffffffffffffe0#128 0#128 = (a1 >>> 40) ++ (a0 >>> 32) := evalUshl2d_eq a1 a0 _ 40 32
private theorem ushl_c80 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0x0000000000000000ffffffffffffffd8#128 0#128 = a1 ++ (a0 >>> 40) := by simpa using evalUshl2d_eq a1 a0 _ 0 40
private theorem ushl_c90 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe0ffffffffffffffe8#128 0#128 = (a1 >>> 32) ++ (a0 >>> 24) := evalUshl2d_eq a1 a0 _ 32 24
private theorem ushl_ca0 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe4ffffffffffffffec#128 0#128 = (a1 >>> 28) ++ (a0 >>> 20) := evalUshl2d_eq a1 a0 _ 28 20
private theorem ushl_cb0 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff4fffffffffffffffc#128 0#128 = (a1 >>> 12) ++ (a0 >>> 4) := evalUshl2d_eq a1 a0 _ 12 4
private theorem ushl_cc0 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffd4ffffffffffffffdc#128 0#128 = (a1 >>> 44) ++ (a0 >>> 36) := evalUshl2d_eq a1 a0 _ 44 36

private theorem wide_uzp1_trees_eq_packedList (s0 s1 s2 s3 s4 : BitVec 64) :
    let seam01 := ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))
    let seam23 := ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4))
    Arm64.leBytes128
      (AtomSep.Pure.simdUzp1_8
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s0 >>> 8) ++ s0) ((s0 >>> 24) ++ (s0 >>> 16)))
          (AtomSep.Pure.simdUzp1_32 ((s0 >>> 40) ++ (s0 >>> 32)) ((s1 >>> 4) ++ seam01)))
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s1 >>> 20) ++ (s1 >>> 12)) ((s1 >>> 36) ++ (s1 >>> 28)))
          (AtomSep.Pure.simdUzp1_32 (s2 ++ (s1 >>> 44)) ((s2 >>> 16) ++ (s2 >>> 8))))) ++
    Arm64.leBytes128
      (AtomSep.Pure.simdUzp1_8
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s2 >>> 32) ++ (s2 >>> 24)) (seam23 ++ (s2 >>> 40)))
          (AtomSep.Pure.simdUzp1_32 ((s3 >>> 12) ++ (s3 >>> 4)) ((s3 >>> 28) ++ (s3 >>> 20))))
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s3 >>> 44) ++ (s3 >>> 36)) ((s4 >>> 8) ++ s4))
          (AtomSep.Pure.simdUzp1_32 ((s4 >>> 24) ++ (s4 >>> 16)) ((s4 >>> 40) ++ (s4 >>> 32))))) =
    scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ := by
  intro seam01 seam23
  rw [uzp1_tree_leBytes128, uzp1_tree_leBytes128]
  simp only [lane64_append64_0, lane64_append64_1]; rfl

private theorem ro_u128 {pl : LinkPlacement} (a : ObjDataAtom) (v : BitVec 128)
    (hnorel : a.relocs = [] := by rfl) (hlen : a.bytes.length = a.size := by decide)
    (hb : a.bytes = Arm64.leBytes128 v := by decide) :
    RODataAtomLoaded a pl ⊢ ptsToU128 (pl.atomAddr a.id) .discarded v := by
  unfold ptsToU128; rw [← hb]; exact roDataAtomLoaded_noRelocs hnorel hlen

private theorem ro_s52 {pl : LinkPlacement} (a : ObjDataAtom) (s : Scalar52)
    (hnorel : a.relocs = [] := by rfl) (hlen : a.bytes.length = a.size := by decide)
    (hb : a.bytes = scalar52Bytes s := by decide) :
    RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded (scalar52Bytes s) := by
  rw [← hb]; exact roDataAtomLoaded_noRelocs hnorel hlen

private def wideRoPtsTo (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom.id) .discarded (scalar52Bytes scalar52RR) ∗
  ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom.id) .discarded (scalar52Bytes scalar52RModL) ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off0Atom.id) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off10Atom.id) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off20Atom.id) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off30Atom.id) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off40Atom.id) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off50Atom.id) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off60Atom.id) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off70Atom.id) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off80Atom.id) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off90Atom.id) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_offa0Atom.id) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_offb0Atom.id) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_offc0Atom.id) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem scalarWideLoadedCtx_roPtsTo (pl : LinkPlacement) :
    ScalarWideLoadedCtx pl ⊢ wideRoPtsTo pl := by
  unfold ScalarWideLoadedCtx wideRoPtsTo
  refine sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans ?_))
  refine sepConj_mono (ro_s52 _ _) (sepConj_mono (ro_s52 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (ro_u128 _ _))))))))))))))

private theorem ptsToU128_append64 (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 p dq (hi ++ lo) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := by
  have heq : Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
    dsimp only [Arm64.leBytes128]; congr 1 <;> (congr 1; bv_bits)
  dsimp only [ptsToU128, ptsToU64]
  rw [heq, AtomSep.ptsTo_append (by simp), show (Arm64.leBytes64 lo).length = 8 by rfl]

private theorem ptsTo_scalar52Bytes_q128 (p : BitVec 64) (dq : Dfrac) (s : Scalar52) :
    ptsTo p dq (scalar52Bytes s) =
      (ptsToU128 p dq (s.l1 ++ s.l0) ∗ ptsToU128 (p + 16#64) dq (s.l3 ++ s.l2) ∗ ptsToU64 (p + 32#64) dq s.l4) := by
  rw [ptsTo_scalar52Bytes_eq]; dsimp only [scalar52PtsTo]
  rw [ptsToU128_append64, ptsToU128_append64]; simp only [BitVec.add_assoc]
  apply Entails.antisymm <;> sep_cancel

private theorem ptsTo_scalar52Bytes_split64 (p : BitVec 64) (dq : Dfrac) (s : Scalar52) :
    ptsTo p dq (scalar52Bytes s) =
      (ptsToU64 p dq s.l0 ∗ ptsToU64 (p + 8#64) dq s.l1 ∗ ptsToU64 (p + 16#64) dq s.l2 ∗
       ptsToU64 (p + 24#64) dq s.l3 ∗ ptsToU64 (p + 32#64) dq s.l4) := by
  rw [ptsTo_scalar52Bytes_eq]; rfl

private theorem take1_drop_le64 (w : BitVec 64) (rest : List (BitVec 8)) (j : Nat) (hj : j < 8) :
    ((Arm64.leBytes64 w ++ rest).drop j).take 1 = [BitVec.extractLsb' (8 * j) 8 w] := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem take1_drop_le64_nil (w : BitVec 64) (j : Nat) (hj : j < 8) :
    ((Arm64.leBytes64 w).drop j).take 1 = [BitVec.extractLsb' (8 * j) 8 w] := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem drop7_le64 (w : BitVec 64) : (Arm64.leBytes64 w).drop 7 = [BitVec.extractLsb' 56 8 w] := rfl

private theorem take2_le64 (w : BitVec 64) (rest : List (BitVec 8)) :
    Arm64.word16OfBytesLE ((Arm64.leBytes64 w ++ rest).take 2) 0 = w.truncate 16 := by
  dsimp only [Arm64.leBytes64, List.cons_append, List.take, Arm64.word16OfBytesLE, List.getD]; bv_bits

private theorem take2_le64_nil (w : BitVec 64) :
    Arm64.word16OfBytesLE ((Arm64.leBytes64 w).take 2) 0 = w.truncate 16 := by
  dsimp only [Arm64.leBytes64, List.take, Arm64.word16OfBytesLE, List.getD]; bv_bits

private theorem take4_le64 (w : BitVec 64) (rest : List (BitVec 8)) :
    Arm64.word32OfBytesLE ((Arm64.leBytes64 w ++ rest).take 4) 0 = w.truncate 32 := by
  dsimp only [Arm64.leBytes64, List.cons_append, List.take, Arm64.word32OfBytesLE, List.getD]; bv_bits

private theorem bfm64_48_7_eq (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM dst src 48 7 =
      (dst &&& ~~~(0xff#64 <<< 16)) ||| ((src &&& 0xff#64) <<< 16) := by
  simp [Arm64.evalBitfield]

private theorem bfm64_24_7_eq (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM dst src 24 7 =
      (dst &&& ~~~(0xff#64 <<< 40)) ||| ((src &&& 0xff#64) <<< 40) := by
  simp [Arm64.evalBitfield]

private theorem ubfm64_48_51_eq (x : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM 0#64 x 48 51 = (x >>> 48) &&& 15#64 := by
  have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  have h2 : (51 : Nat) ≥ 48 := by decide
  simp [Arm64.evalBitfield, h1, h2]

private theorem ptsToU64_uninit (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, show (Arm64.leBytes64 v).length = 8 from rfl] using ptsTo_uninit_of_full p (Arm64.leBytes64 v)

private theorem ptsToU128_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 := by
  simpa [ptsToU128, show (Arm64.leBytes128 v).length = 16 from rfl] using ptsTo_uninit_of_full p (Arm64.leBytes128 v)

private theorem ptsTo_s52_q128_uninit (p : BitVec 64) (v0 v1 : BitVec 128) (v2 : BitVec 64) :
    (ptsToU128 p .full v0 ∗ ptsToU128 (p + 16#64) .full v1 ∗ ptsToU64 (p + 32#64) .full v2) ⊢
      |==> ptsToUninit p 40 := by
  have hs : ptsToUninit p 40 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
    change ptsToUninit p (16 + (16 + 8)) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  rw [hs]
  exact (sepConj_mono (ptsToU128_uninit _ _) (sepConj_mono (ptsToU128_uninit _ _) (ptsToU64_uninit _ _))).trans
    ((sepConj_mono_right _ (bupd_sepConj _ _)).trans (bupd_sepConj _ _))

private theorem take1_le64 (w : BitVec 64) (rest : List (BitVec 8)) :
    (Arm64.leBytes64 w ++ rest).take 1 = [BitVec.extractLsb' 0 8 w] := rfl

private theorem drop_le64_ge (w : BitVec 64) (rest : List (BitVec 8)) (k : Nat) (hk : 8 ≤ k) :
    (Arm64.leBytes64 w ++ rest).drop k = rest.drop (k - 8) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [Arm64.leBytes64]; exact hk), List.nil_append]; rfl

private theorem wide_limbs_eq {bs : List (BitVec 8)} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    (hbs_eq : bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
      (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))) :
    let b (k : Nat) : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((List.take 1 (List.drop k bs)).headD 0#8))
    let b63 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((List.drop 63 bs).headD 0#8))
    let u32 (k : Nat) : BitVec 64 := BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (List.take 4 (List.drop k bs)) 0)
    let u16 (k : Nat) : BitVec 32 := BitVec.zeroExtend 32 (Arm64.word16OfBytesLE (List.take 2 (List.drop k bs)) 0)
    (((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (List.take 4 bs) 0) |||
        b 4 <<< 32 ||| b 5 <<< (40 % 64) ||| b 6 <<< 48) &&& 4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l0) ∧
    ((BitVec.truncate 64 (((u32 8 ||| b 12 <<< 32) ++
        (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (List.take 4 bs) 0) |||
          b 4 <<< 32 ||| b 5 <<< (40 % 64) ||| b 6 <<< 48 ||| b 7 <<< 56)) >>> (52 % 64)) &&& 4503599627370495#64) =
      (wideLoW64 w0 w1 w2 w3 w4).l1) ∧
    ((BitVec.truncate 64 ((u32 16 ++ (b 13 <<< (40 % 64) ||| b 14 <<< 48 ||| b 15 <<< 56)) >>> (40 % 64)) &&&
        4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l2) ∧
    (BitVec.truncate 64 ((BitVec.zeroExtend 64 (u16 24) ++
        (b 21 <<< (40 % 64) ||| b 20 <<< 32 ||| b 22 <<< 48 ||| b 23 <<< 56 ||| u32 16)) >>> (28 % 64)) =
      (wideLoW64 w0 w1 w2 w3 w4).l3) ∧
    ((BitVec.truncate 64 ((b 32 ++
        (b 26 <<< 16 ||| b 27 <<< 24 ||| b 28 <<< 32 ||| b 29 <<< (40 % 64) ||| b 30 <<< 48 ||| b 31 <<< 56)) >>> 16) &&&
        4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l4) ∧
    (((b 38 <<< 48 ||| b 37 <<< (40 % 64) ||| b 32 |||
        (b 34 <<< 16 ||| b 33 <<< 8 ||| b 35 <<< 24 ||| b 36 <<< 32)) >>> 4) = (wideHiW64 w4 w5 w6 w7).l0) ∧
    ((BitVec.truncate 64 ((Arm64.evalBitfield .W64 .BFM (u32 40 ||| b 44 <<< 32) (b 45) 24 7 ++ b 39 <<< 56) >>> 56) &&&
        4503599627370495#64) = (wideHiW64 w4 w5 w6 w7).l1) ∧
    (BitVec.truncate 64 ((u32 48 ++ (b 47 <<< 56 ||| b 46 <<< 48 ||| b 45 <<< (40 % 64))) >>> (44 % 64)) =
      (wideHiW64 w4 w5 w6 w7).l2) ∧
    ((BitVec.truncate 64 ((BitVec.zeroExtend 64 (u16 56 ||| BitVec.truncate 32 (b 58 <<< 16)) ++
        (b 52 <<< 32 ||| b 53 <<< (40 % 64) ||| b 54 <<< 48 ||| b 55 <<< 56)) >>> 32) &&& 4503599627370495#64) =
      (wideHiW64 w4 w5 w6 w7).l3) ∧
    ((Arm64.evalBitfield .W64 .BFM
        (b 60 <<< 32 ||| b 59 <<< 24 ||| b 61 <<< (40 % 64) ||| b 62 <<< 48 ||| b63 <<< 56) (b 58) 48 7 >>> (20 % 64)) =
      (wideHiW64 w4 w5 w6 w7).l4) := by
  dsimp only [wideLoW64, wideHiW64]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp (discharger := decide) only [hbs_eq, drop_le64_ge, take1_drop_le64, take1_drop_le64_nil,
      take1_le64, drop7_le64, take2_le64, take2_le64_nil, take4_le64, bfm64_24_7_eq, bfm64_48_7_eq,
      List.drop_zero, List.headD_cons, Nat.reduceSub, Nat.reduceMod, Nat.reduceMul]
    bv_bits

/-! ## 4. Top-Level `AbiCallOk` Theorems (`atom_ok`, `sym_ok`, & `sym_stack_ok`) -/

set_option maxHeartbeats 800000 in
theorem scalar_from_bytes_mod_order_wide_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id)
      ctx (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs) := by
  let augSpec : AbiSpec :=
    { stackNeed := 448
      pre := fun rb => wideRoPtsTo pl ∗ (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs).pre rb
      post := (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs).post }
  refine abiCallOk_conseq_ctx (spec := augSpec) (Nat.le_refl _)
    (fun rb => sepConj_mono_left _ (hctx.trans (scalarWideLoadedCtx_roPtsTo pl)))
    (fun _ _ => Entails.rfl) ?_
  let callees : CalleeEnv := calleeEnvOfList pl scalarFromBytesWideMachCFG.symSigs
    [ fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec,
      fun s => ∃ o a b dqA dqB x y, s = abiCallSpec 3 0 (scalar52MontgomeryMulSpec o a b dqA dqB x y) ]
  have hnoVen : ∀ {sym}, ∀ r ∈ rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
      pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id r.offset = none :=
    fun {_} => scalarFromBytesWide_noVen pl (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
                                                rcases hoff with rfl | rfl | rfl
                                                · exact hpl.ven_wide_1f0
                                                · exact hpl.ven_wide_218
                                                · exact hpl.ven_wide_2dc)
  have hcallees : CalleeAbiEnv onExit
      rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ctx
      256 scalarFromBytesWideMachCFG.symSigs callees := by
    refine calleeAbiEnv_ofList fun idx P hget => ?_
    rcases idx with _ | _ | idx
    · cases hget
      exact calleeEntryOk_abi_target rfl hnoVen fun irSpec hir =>
        ⟨subtleBlackBoxU8Spec, hir, ⟨fun _ => rfl, fun _ _ => rfl⟩, by decide,
         by dsimp only [LinkPlacement.targetBase]; rw [hpl.sym_black_box]
            exact AbiCallOk.mono_ctx (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
              (subtle_black_box_u8_atom_ok onExit pl)⟩
    · cases hget
      exact calleeEntryOk_abi_target rfl hnoVen fun irSpec ⟨o, a, b, dqA, dqB, x, y, hir⟩ =>
        ⟨scalar52MontgomeryMulSpec o a b dqA dqB x y, hir, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl 256,
         by dsimp only [LinkPlacement.targetBase]; rw [BitVec.add_zero]
            exact AbiCallOk.mono_ctx (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
              (scalar52_montgomery_mul_atom_ok onExit pl o a b dqA dqB x y hpl.ven_mont_4a4 hpl.sym_black_box)⟩
    · simp at hget
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom
    scalarFromBytesWideMachCFG scalarFromBytesWideHints scalarFromBytesWideIR callees augSpec 1 0 256
    (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
    scalarFromBytesWide_decompiled scalarFromBytesWide_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
  apply irFnOkWith_abiSret1; intro ab sret a0 _hab
  dsimp only [augSpec, scalarFromBytesModOrderWideSpec, scalarFromBytesModOrderWideStackSpec,
    scalarFromBytesWideIR, allocasUninit]
  ir_enter
  apply wpOps.conseq (Q := ⌜a0 = inPtr ∧ sret = sretPtr ∧ bs.length = 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    (wideRoPtsTo pl ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ ptsToUninit (ab 0) 128)) (by sep_cancel)
  apply wpOps_pure_left; rintro ⟨ha0, hsret, hbs_len, _, _⟩; subst a0 sret
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hbs_eq⟩ := exists_u64x8_of_len64 hbs_len
  -- Split alloca 0 (128B) into lo(40B = 16+16+8) + pad(8B) + hi(40B = 16+16+8) + out(40B)
  have halloca_split : ptsToUninit (ab 0) 128 =
      (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
       ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 40) := by
    change ptsToUninit (ab 0) (16 + (16 + (8 + (8 + (16 + (16 + (8 + 40))))))) = _
    iterate 7 rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  apply wpOps.conseq (Q := wideRoPtsTo pl ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗
      ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
      ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 40)
    (by rw [halloca_split]; sep_cancel)
  ir_steps_slice
  -- Collapse the 10 unpacked limbs into `wideLoW64` (at `ab 0`) and `wideHiW64` (at `ab 0 + 48#64`).
  let loS := wideLoW64 w0 w1 w2 w3 w4
  let hiS := wideHiW64 w4 w5 w6 w7
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hh0, hh1, hh2, hh3, hh4⟩ := wide_limbs_eq hbs_eq
  dsimp only at hl0 hl1 hl2 hl3 hl4 hh0 hh1 hh2 hh3 hh4
  apply wpOps.conseq (Q :=
    ptsTo (ab 0) .full (scalar52Bytes loS) ∗ ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗
    ptsToUninit (ab 0 + 88#64) 40 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
    ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl)
    (by rw [ptsTo_scalar52Bytes_split64 (ab 0), ptsTo_scalar52Bytes_split64 (ab 0 + 48#64)]
        dsimp only [loS, hiS]
        rw [← hl0, ← hl1, ← hl2, ← hl3, ← hl4, ← hh0, ← hh1, ← hh2, ← hh3, ← hh4]
        simp only [BitVec.add_assoc]; sep_cancel)
  have hsym : ∀ (i : Nat) (id : AtomSep.ObjLink.AtomId),
      scalarFromBytesWideMachCFG.symSigs[i]? = some (.atom id 0, 0, 0) →
      callees.symAddr i = pl.atomAddr id := fun i id h => by
    simp [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, h, LinkPlacement.targetBase]
  -- Call 1: `Scalar52::montgomery_mul(ab 0 + 88, ab 0, &R_MOD_L)`
  have hlo_limbs := wideLoW64_limbs52 w0 w1 w2 w3 w4
  apply wpOps_call0 (spec := abiCallSpec 3 0 (scalar52MontgomeryMulSpec
      (ab 0 + 88#64) (ab 0) (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom.id)
      .full .discarded loS scalar52RModL))
    (R := ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
      ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl)
  · dsimp only [callees, calleeEnvOfList, VDec.Lift.calleePredAt]
    exact ⟨_, _, _, _, _, _, _, rfl⟩
  · dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, VDec.Lift.abiCallSpec]
    rw [VDec.Lift.abiCallPre_3, hsym 2 _ rfl]
    dsimp only [scalar52MontgomeryMulSpec, wideRoPtsTo]
    rw [AtomSep.sepConj_assoc]
    have hmul := mul_lt_pow2_260_edOrderL_of_canonical_right hlo_limbs scalar52RModL_canonical
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, hlo_limbs, scalar52RModL_canonical.1.toLimbs52, hmul⟩ ?_
    sep_cancel
  · dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, VDec.Lift.abiCallSpec]
    rw [VDec.Lift.abiCallPost_0]
    dsimp only [scalar52MontgomeryMulSpec]
    apply wpOps.conseq (Q := (sepExists fun loRed : Scalar52 =>
        ⌜Scalar52Canonical loRed ∧
          scalar52Val loRed = (scalar52Val loS * scalar52Val scalar52RModL * rInvModL) % edOrderL ∧
          (scalar52Val loRed * pow2_260) % edOrderL = (scalar52Val loS * scalar52Val scalar52RModL) % edOrderL⌝ ∗
        ptsTo (ab 0 + 88#64) .full (scalar52Bytes loRed)) ∗
      (ptsTo (ab 0) .full (scalar52Bytes loS) ∗ ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl))
      (by sep_cancel)
    apply VDec.IR.wpOps_exists_left_frame; intro loRed
    apply wpOps.conseq (Q := ⌜Scalar52Canonical loRed ∧
        scalar52Val loRed = (scalar52Val loS * scalar52Val scalar52RModL * rInvModL) % edOrderL ∧
        (scalar52Val loRed * pow2_260) % edOrderL = (scalar52Val loS * scalar52Val scalar52RModL) % edOrderL⌝ ∗
      (ptsToU128 (ab 0 + 88#64) .full (loRed.l1 ++ loRed.l0) ∗
       ptsToU128 (ab 0 + 104#64) .full (loRed.l3 ++ loRed.l2) ∗
       ptsToU64 (ab 0 + 120#64) .full loRed.l4 ∗
       ptsToU128 (ab 0) .full (loS.l1 ++ loS.l0) ∗
       ptsToU128 (ab 0 + 16#64) .full (loS.l3 ++ loS.l2) ∗
       ptsToU64 (ab 0 + 32#64) .full loS.l4 ∗
       ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl))
      (by rw [ptsTo_scalar52Bytes_q128 (ab 0 + 88#64), ptsTo_scalar52Bytes_q128 (ab 0)]
          simp only [BitVec.add_assoc]; sep_cancel)
    apply wpOps_pure_left; rintro ⟨hlo_can, hlo_rinv, _⟩
    -- Finish Block 0 loads & enter Block 1
    ir_steps
    ir_enter
    -- Free `ab 0 + 88` back to `ptsToUninit (ab 0 + 88) 40` for Call 2
    have hu := ptsTo_s52_q128_uninit (ab 0 + 88#64) (loRed.l1 ++ loRed.l0) (loRed.l3 ++ loRed.l2) loRed.l4
    simp only [BitVec.add_assoc, show (88#64 + 16#64 : BitVec 64) = 104#64 from rfl,
      show (88#64 + 32#64 : BitVec 64) = 120#64 from rfl] at hu
    ir_sep_rw [hu]
    ir_steps
    -- Call 2: `Scalar52::montgomery_mul(ab 0 + 88, ab 0 + 48, &RR)`
    have hhi_limbs := (wideHiW64_bounded w4 w5 w6 w7).toLimbs52
    apply wpOps_call0 (spec := abiCallSpec 3 0 (scalar52MontgomeryMulSpec
        (ab 0 + 88#64) (ab 0 + 48#64) (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom.id)
        .full .discarded hiS scalar52RR))
      (R := ptsToU128 (ab 0) .full (loRed.l1 ++ loRed.l0) ∗
        ptsToU128 (ab 0 + 16#64) .full (loRed.l3 ++ loRed.l2) ∗
        ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
        ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl)
    · dsimp only [callees, calleeEnvOfList, VDec.Lift.calleePredAt]
      exact ⟨_, _, _, _, _, _, _, rfl⟩
    · dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, VDec.Lift.abiCallSpec]
      rw [VDec.Lift.abiCallPre_3, hsym 3 _ rfl]
      dsimp only [scalar52MontgomeryMulSpec, wideRoPtsTo]
      rw [AtomSep.sepConj_assoc]
      have hmul := mul_lt_pow2_260_edOrderL_of_canonical_right hhi_limbs scalar52RR_canonical
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, hhi_limbs, scalar52RR_canonical.1.toLimbs52, hmul⟩ ?_
      sep_cancel
    · dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, VDec.Lift.abiCallSpec]
      rw [VDec.Lift.abiCallPost_0]
      dsimp only [scalar52MontgomeryMulSpec]
      apply wpOps.conseq (Q := (sepExists fun hiRed : Scalar52 =>
          ⌜Scalar52Canonical hiRed ∧
            scalar52Val hiRed = (scalar52Val hiS * scalar52Val scalar52RR * rInvModL) % edOrderL ∧
            (scalar52Val hiRed * pow2_260) % edOrderL = (scalar52Val hiS * scalar52Val scalar52RR) % edOrderL⌝ ∗
          ptsTo (ab 0 + 88#64) .full (scalar52Bytes hiRed)) ∗
        (ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗
         ptsToU128 (ab 0) .full (loRed.l1 ++ loRed.l0) ∗
         ptsToU128 (ab 0 + 16#64) .full (loRed.l3 ++ loRed.l2) ∗
         ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
         ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl))
        (by sep_cancel)
      apply VDec.IR.wpOps_exists_left_frame; intro hiRed
      apply wpOps.conseq (Q := ⌜Scalar52Canonical hiRed ∧
          scalar52Val hiRed = (scalar52Val hiS * scalar52Val scalar52RR * rInvModL) % edOrderL ∧
          (scalar52Val hiRed * pow2_260) % edOrderL = (scalar52Val hiS * scalar52Val scalar52RR) % edOrderL⌝ ∗
        (ptsToU128 (ab 0 + 88#64) .full (hiRed.l1 ++ hiRed.l0) ∗
         ptsToU128 (ab 0 + 104#64) .full (hiRed.l3 ++ hiRed.l2) ∗
         ptsToU64 (ab 0 + 120#64) .full hiRed.l4 ∗
         ptsToU128 (ab 0 + 48#64) .full (hiS.l1 ++ hiS.l0) ∗
         ptsToU128 (ab 0 + 64#64) .full (hiS.l3 ++ hiS.l2) ∗
         ptsToU64 (ab 0 + 80#64) .full hiS.l4 ∗
         ptsToU64 (ab 0) .full loRed.l0 ∗ ptsToU64 (ab 0 + 8#64) .full loRed.l1 ∗
         ptsToU64 (ab 0 + 16#64) .full loRed.l2 ∗ ptsToU64 (ab 0 + 24#64) .full loRed.l3 ∗
         ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
         ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl))
        (by rw [ptsTo_scalar52Bytes_q128 (ab 0 + 88#64), ptsTo_scalar52Bytes_q128 (ab 0 + 48#64),
                ptsToU128_append64 (ab 0), ptsToU128_append64 (ab 0 + 16#64)]
            simp only [BitVec.add_assoc]; sep_cancel)
      apply wpOps_pure_left; rintro ⟨hhi_can, hhi_rinv, _⟩
      -- Step loads/stores of `hiRed` + `loRed` up to `black_box` (split `ab 0 + 48` and `ab 0 + 64` after Q stores)
      ir_steps
      ir_sep_rw [ptsToU128_append64 (ab 0 + 48#64)]
      ir_steps
      ir_sep_rw [ptsToU128_append64 (ab 0 + 64#64)]
      ir_steps
      -- Call 3: `subtle::black_box::<u8>`
      ir_call (abiCallSpec 1 1 subtleBlackBoxU8Spec) with bbRet
      rotate_left; · rfl
      apply wpOps_pure_left; intro hbb
      -- Expose the 13 `.rodata.cst16` vectors keyed by `callees.symAddr 4..16` and split `sretPtr` (16+16)
      have hro_sym : wideRoPtsTo pl ⊢
          ptsToU128 (callees.symAddr 4) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
          ptsToU128 (callees.symAddr 5) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
          ptsToU128 (callees.symAddr 6) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
          ptsToU128 (callees.symAddr 7) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
          ptsToU128 (callees.symAddr 8) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
          ptsToU128 (callees.symAddr 9) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
          ptsToU128 (callees.symAddr 10) .discarded 0xfffffffffffffff80000000000000000#128 ∗
          ptsToU128 (callees.symAddr 11) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
          ptsToU128 (callees.symAddr 12) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
          ptsToU128 (callees.symAddr 13) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
          ptsToU128 (callees.symAddr 14) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
          ptsToU128 (callees.symAddr 15) .discarded 0xffffffffffffffd4ffffffffffffffdc#128 ∗
          ptsToU128 (callees.symAddr 16) .discarded 0xfffffffffffffff4fffffffffffffffc#128 := by
        rw [hsym 4 _ rfl, hsym 5 _ rfl, hsym 6 _ rfl, hsym 7 _ rfl, hsym 8 _ rfl,
            hsym 9 _ rfl, hsym 10 _ rfl, hsym 11 _ rfl, hsym 12 _ rfl, hsym 13 _ rfl,
            hsym 14 _ rfl, hsym 15 _ rfl, hsym 16 _ rfl]
        unfold wideRoPtsTo; sep_cancel
      have hsret_split : ptsToUninit sretPtr 32 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16) := by
        change ptsToUninit sretPtr (16 + 16) = _; rw [ptsToUninit_add (by decide)]
      have hfree_ab :
          (ptsToU64 (ab 0) .full loRed.l0 ∗ ptsToU64 (ab 0 + 8#64) .full loRed.l1 ∗
           ptsToU64 (ab 0 + 16#64) .full loRed.l2 ∗ ptsToU64 (ab 0 + 24#64) .full loRed.l3 ∗
           ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
           ptsToU64 (ab 0 + 48#64) .full hiRed.l0 ∗ ptsToU64 (ab 0 + 48#64 + 8#64) .full hiRed.l1 ∗
           ptsToU64 (ab 0 + 64#64) .full hiRed.l2 ∗ ptsToU64 (ab 0 + 64#64 + 8#64) .full hiRed.l3 ∗
           ptsToU64 (ab 0 + 80#64) .full hiRed.l4 ∗
           ptsToU128 (ab 0 + 88#64) .full (hiRed.l1 ++ hiRed.l0) ∗
           ptsToU128 (ab 0 + 104#64) .full (hiRed.l3 ++ hiRed.l2) ∗
           ptsToU64 (ab 0 + 120#64) .full hiRed.l4) ⊢ |==> ptsToUninit (ab 0) 128 := by
        have h128 : ptsToUninit (ab 0) 128 =
            (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
             ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
             ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 48#64 + 8#64) 8 ∗
             ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 64#64 + 8#64) 8 ∗
             ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 16 ∗
             ptsToUninit (ab 0 + 104#64) 16 ∗ ptsToUninit (ab 0 + 120#64) 8) := by
          change ptsToUninit (ab 0) (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (16 + (16 + 8))))))))))))) = _
          iterate 13 rw [ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc]; rfl
        rw [h128]
        refine (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU64_uninit _ _)
          (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU64_uninit _ _)
          (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (bupd_intro _)
          (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU64_uninit _ _)
          (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU64_uninit _ _)
          (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU128_uninit _ _)
          (sepConj_mono (ptsToU128_uninit _ _) (ptsToU64_uninit _ _)))))))))))))).trans ?_
        iterate 13 refine (sepConj_mono_right _ ?_).trans (bupd_sepConj _ _)
        exact Entails.rfl
      ir_sep_rw [hro_sym, hsret_split, hfree_ab]
      ir_steps
      ir_enter
      ir_steps
      rw [VDec.Lift.abiCallPostSret_0]; dsimp only
      -- Prove the 32 written bytes equal `natToLeBytes 32 (leBytesToNat bs % edOrderL)`
      have hmerge : ∀ (v0 v1 : BitVec 128),
          ptsTo sretPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (sretPtr + 16#64) .full (Arm64.leBytes128 v1) =
          ptsTo sretPtr .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) := fun v0 v1 => by
        rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes128 v0).length = 16 by rfl]
      have hcNeg0 : ((((11283#64 &&& 18446744069414649855#64 ||| 2735341568#64) &&& 18446462603027808255#64 |||
          172507361443840#64) &&& 281474976710655#64 ||| 18445899648779419648#64) : BitVec 64) = 0xfffd9ce5a30a2c13#64 := rfl
      have hcNeg1 : ((((39551#64 &&& 18446744069414649855#64 ||| 2251423744#64) &&& 18446462603027808255#64 |||
          23983097380864#64) &&& 281474976710655#64 ||| 18442803424035602432#64) : BitVec 64) = 0xfff215d086329a7f#64 := rfl
      have hcL0 : ((((54253#64 &&& 18446744069414649855#64 ||| 1559560192#64) &&& 18446462603027808255#64 |||
          108963320299520#64) &&& 281474976710655#64 ||| 562949953421312#64) : BitVec 64) = 0x2631a5cf5d3ed#64 := rfl
      have hcL1 : ((((25985#64 &&& 18446744069414649855#64 ||| 2043478016#64) &&& 18446462603027808255#64 |||
          257487584362496#64) &&& 281474976710655#64 ||| 3659174697238528#64) : BitVec 64) = 0xdea2f79cd6581#64 := rfl
      have hcL2 : BitVec.zeroExtend 64 ((57081#32 &&& 65535#32) ||| 1310720#32) = 0x14def9#64 := rfl
      -- Compute `u = loRed + hiRed` via `scalar52_add_carry_spec`
      let t0 := loRed.l0 + hiRed.l0
      let t1 := hiRed.l1 + (t0 >>> 52) + loRed.l1
      let t2 := loRed.l2 + hiRed.l2 + (t1 >>> 52)
      let t3 := loRed.l3 + hiRed.l3 + (t2 >>> 52)
      let t4 := loRed.l4 + hiRed.l4 + (t3 >>> 52)
      let u : Scalar52 := ⟨t0 &&& 0x000f_ffff_ffff_ffff#64, t1 &&& 0x000f_ffff_ffff_ffff#64,
        t2 &&& 0x000f_ffff_ffff_ffff#64, t3 &&& 0x000f_ffff_ffff_ffff#64, t4 &&& 0x000f_ffff_ffff_ffff#64⟩
      have hbv_add : ∀ a b : BitVec 64, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat :=
        fun a b h => by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
      have hsr52 : ∀ x : BitVec 64, (x >>> 52).toNat = x.toNat / 2 ^ 52 :=
        fun x => by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hloB := hlo_can.1; have hhiB := hhi_can.1
      have ht0_n : t0.toNat = loRed.l0.toNat + hiRed.l0.toNat := hbv_add _ _ (by have := hloB.1; have := hhiB.1; omega)
      have ht1_n : t1.toNat = loRed.l1.toNat + hiRed.l1.toNat + (t0 >>> 52).toNat := by
        have h1 : (hiRed.l1 + (t0 >>> 52)).toNat = hiRed.l1.toNat + (t0 >>> 52).toNat :=
          hbv_add _ _ (by rw [hsr52]; have := hhiB.2.1; have := t0.isLt; omega)
        have h2 := hbv_add (hiRed.l1 + (t0 >>> 52)) loRed.l1 (by rw [h1, hsr52]; have := hloB.2.1; have := hhiB.2.1; have := t0.isLt; omega)
        dsimp only [t1]; omega
      have ht2_n : t2.toNat = loRed.l2.toNat + hiRed.l2.toNat + (t1 >>> 52).toNat := by
        have h1 : (loRed.l2 + hiRed.l2).toNat = loRed.l2.toNat + hiRed.l2.toNat :=
          hbv_add _ _ (by have := hloB.2.2.1; have := hhiB.2.2.1; omega)
        have h2 := hbv_add (loRed.l2 + hiRed.l2) (t1 >>> 52) (by rw [h1, hsr52]; have := hloB.2.2.1; have := hhiB.2.2.1; have := t1.isLt; omega)
        dsimp only [t2]; rw [h2, h1]
      have ht3_n : t3.toNat = loRed.l3.toNat + hiRed.l3.toNat + (t2 >>> 52).toNat := by
        have h1 : (loRed.l3 + hiRed.l3).toNat = loRed.l3.toNat + hiRed.l3.toNat :=
          hbv_add _ _ (by have := hloB.2.2.2.1; have := hhiB.2.2.2.1; omega)
        have h2 := hbv_add (loRed.l3 + hiRed.l3) (t2 >>> 52) (by rw [h1, hsr52]; have := hloB.2.2.2.1; have := hhiB.2.2.2.1; have := t2.isLt; omega)
        dsimp only [t3]; rw [h2, h1]
      have ht4_n : t4.toNat = loRed.l4.toNat + hiRed.l4.toNat + (t3 >>> 52).toNat := by
        have h1 : (loRed.l4 + hiRed.l4).toNat = loRed.l4.toNat + hiRed.l4.toNat :=
          hbv_add _ _ (by have := hloB.2.2.2.2; have := hhiB.2.2.2.2; omega)
        have h2 := hbv_add (loRed.l4 + hiRed.l4) (t3 >>> 52) (by rw [h1, hsr52]; have := hloB.2.2.2.2; have := hhiB.2.2.2.2; have := t3.isLt; omega)
        dsimp only [t4]; rw [h2, h1]
      obtain ⟨hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt⟩ := scalar52_add_carry_spec hloB hhiB hlo_can.2 hhi_can.2
        ht0_n ht1_n ht2_n ht3_n ht4_n
      dsimp only [Scalar52Base.mask52] at hu0 hu1 hu2 hu3 hu4 hu_val hu_lt
      -- Compute `d = u - L` and `out = d + mask & L` via `condSubL_spec`
      let d0 := u.l0 + 0xfffd9ce5a30a2c13#64
      let d1 := (u.l1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
      let d2 := (u.l2 + d1.sshiftRight 63) - 1363968#64 - 3833#64
      let d3 := u.l3 + d2.sshiftRight 63
      let d4 := (u.l4 + d3.sshiftRight 63) + 0xfffff00000000000#64
      let d : Scalar52 := ⟨d0, d1, d2, d3, d4⟩
      have hd2_eq : d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 := d2_sub_norm _
      have hbb' : bbRet = ((d.l4 >>> 63).truncate 8).zeroExtend 64 := by
        simpa only [d, d0, d1, d2, d3, d4, u, t0, t1, t2, t3, t4, hcNeg0, hcNeg1,
          show (52 % 64) = 52 from rfl, show (63 % 64) = 63 from rfl] using hbb
      have hbb_t8 : BitVec.zeroExtend 64 (BitVec.truncate 8 bbRet) = ((d.l4 >>> 63).truncate 8).zeroExtend 64 := by
        rw [hbb']; exact uxtb_uxtb_eq _
      let mask := 0#64 - ((d.l4 >>> 63).truncate 8).zeroExtend 64
      let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d.l0 &&& 0x000f_ffff_ffff_ffff#64)
      let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)) + (s0 >>> 52)
      let s2 := ((mask &&& 0x14def9#64) + (d.l2 &&& 0x000f_ffff_ffff_ffff#64)) + (s1 >>> 52)
      let s3 := (d.l3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52)
      let s4 := (d.l4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
      let out : Scalar52 := ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
        s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
      obtain ⟨hcan, hout_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
        hu0 hu1 hu2 hu3 hu4 hu_lt rfl rfl hd2_eq rfl rfl rfl rfl rfl rfl rfl (BitVec.add_comm _ _)
        (by dsimp only [s1]; rw [BitVec.add_assoc, BitVec.add_comm _ (s0 >>> 52), ← BitVec.add_assoc])
        (by dsimp only [s2]; rw [BitVec.add_comm (mask &&& 0x14def9#64) _]) rfl rfl (out := out) rfl
      have hle_split : leBytesToNat bs = scalar52Val loS + scalar52Val hiS * pow2_260 := by
        rw [hbs_eq]; exact leBytesToNat_leBytes64_x8_eq w0 w1 w2 w3 w4 w5 w6 w7
      have hout_val := wide_mont_add_mod_eq hle_split hlo_rinv hhi_rinv (by rw [hout_mod, ← hu_val])
      have hpack : scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (leBytesToNat bs % edOrderL) := by
        rw [← hout_val]; exact scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4
      -- Reduce the NEON `dup`/`ins`/`ushl.2d`/`uzp1` tree in `sretPtr` to `scalar52PackedList ⟨s0, s1, s2, s3, s4⟩`
      have hpack_ent : ∀ (v0 v1 : BitVec 128) (R : SepProp),
          (R ⊢ ptsTo inPtr dq bs ∗ ptsToUninit (ab 0) 128) →
          Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1 = natToLeBytes 32 (leBytesToNat bs % edOrderL) →
          ptsTo sretPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (sretPtr + 16#64) .full (Arm64.leBytes128 v1) ∗ R ⊢
          (ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))) ∗
            ptsToUninit (ab 0) 128 ∗ emp := by
        intro v0 v1 R hR hv
        rw [← AtomSep.sepConj_assoc, hmerge, hv]
        exact (AtomSep.sepConj_mono_right _ hR).trans (by sep_cancel)
      apply hpack_ent
      · sep_cancel
      rw [← hpack, ← wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4]
      simp +zetaDelta +zetaHave only [
        show (!false && (1#4 == 7#4 || 1#4 == 5#4)) = false from rfl,
        show (!false && (3#4 == 7#4 || 3#4 == 5#4)) = false from rfl,
        show (!false && (1#4 == 1#4 || 1#4 == 3#4)) = true from rfl,
        show (!false && (3#4 == 1#4 || 3#4 == 3#4)) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
        evalSimdPermuteVal_uzp1_16b, evalSimdPermuteVal_uzp1_8h, evalSimdPermuteVal_uzp1_4s,
        evalDup2d_eq, evalIns2d1_eq, ScalarPackBase.zext128_eq_append,
        ushl_c0, ushl_c10, ushl_c20, ushl_c30, ushl_c40, ushl_c50, ushl_c60,
        ushl_c70, ushl_c80, ushl_c90, ushl_ca0, ushl_cb0, ushl_cc0,
        ubfm64_48_51_eq, hcNeg0, hcNeg1, hcL0, hcL1, hcL2, hbb_t8,
        show (52 % 64) = 52 from rfl, show (63 % 64) = 63 from rfl]

/-- Symbol-addressed `AbiCallOk` (`stackNeed = 448`) for `Scalar::from_bytes_mod_order_wide`. -/
theorem scalar_from_bytes_mod_order_wide_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs) :=
  hpl.sym_wide.symm ▸ scalar_from_bytes_mod_order_wide_atom_ok hpl hctx inPtr sretPtr dq bs

/-- Stack-relaxed symbol-addressed `AbiCallOk` (`448 ≤ stackNeed`, e.g. `4096` for `Protocol`). -/
theorem scalar_from_bytes_mod_order_wide_sym_stack_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    {stackNeed : Nat} (hstack : 448 ≤ stackNeed)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarFromBytesModOrderWideStackSpec stackNeed inPtr sretPtr dq bs) := by
  intro rb cap hsp hle
  exact scalar_from_bytes_mod_order_wide_sym_ok hpl hctx inPtr sretPtr dq bs rb cap hsp
    (Nat.le_trans hstack hle)

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide
