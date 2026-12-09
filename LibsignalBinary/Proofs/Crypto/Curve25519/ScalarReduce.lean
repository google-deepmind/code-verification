/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Focus
import GeneratedLean.VDec.ScalarReduceDecomp
meta import ProofLib.VDec.IR.Tactics

/-!
# Verification of `Scalar::reduce` & `Scalar::from_bytes_mod_order` (`ScalarReduce`)

Proves `0-sorry` `AbiCallOk` and symbol-addressed contracts for
`<curve25519_dalek::scalar::Scalar>::reduce` (`435` instructions: 32-byte unpacking, specialized
CIOS Montgomery multiplication by `R mod edOrderL`, constant-time `u - edOrderL` selection via
`subtle::black_box::<u8>`, and 13-constant AdvSIMD `ushl` + `uzp1` byte packing) via `ProofLib.VDec`
`LowIR`, and `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order` (`3`-instruction tail-call
wrapper), plus `scalar_from_bytes_mod_order_uninit_ok` matching
`Protocol.DefsSpecsCrypto.scalarModCallSpec` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  CalleeSavedPreserved regsOwn StackBelow ptsTo ptsToUninit ptsToU128 emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_mono
  bupd_frame_l bupd_sepExists stackFrame_ptsTo_to_uninit_len step_atom_tail_jump26_conseq)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded RelocSite
  relocSiteAt roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (leBytesToNat_cons)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val Scalar52Bounded Scalar52Canonical
  scalar52RModL scalar52RModL_canonical rInvModL rInvModL_spec pow2_260_mod_L
  mul_lt_pow2_260_edOrderL_of_canonical_right
  pair128 pair128_mul_umulh pair128_adds_adc pair128_adds_adc_cross pair128_ubfx20_lsl44
  pair128_extr52_lsr52 extr52_toNat_of_lt pair128_eq_mod52_add_div52
  bv64_and_mask52_toNat montgomery_limb_zero_mod52
  cios_montgomery_mod_spec condSubL_spec montgomery_out_eq_mod d2_sub_norm uxtb_uxtb_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  uzp1_tree_leBytes128 lane64_zipSimdLanes_64 append_zero64_ushr_trunc64
  scalar52PackedList scalar52PackedList_eq_natToLeBytes32
  lsl52_sub_eq_mul_mask52 lsl44_sub_eq_mul_mask44)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom
  cst16_off400Atom cst16_off410Atom cst16_off420Atom cst16_off430Atom
  cst16_off440Atom cst16_off450Atom cst16_off460Atom cst16_off470Atom
  cst16_off480Atom cst16_off490Atom cst16_off4a0Atom cst16_off4b0Atom
  cst16_off4c0Atom)
open GeneratedLean.VDec.ScalarReduceDecomp (
  scalarReduceMachCFG scalarReduceHints scalarReduceIR
  scalarReduce_ir_0 scalarReduce_ir_1 scalarReduce_ir_2
  scalarReduce_decompiled scalarReduce_all64 scalarReduce_noVen)
open VDec.IR (IRFn BasicBlock CalleeEnv AllocaId BlockId Val PureOp Op IRReaches wpOps wpTerm
  evalPureOp envGetList envGet allocasUninit wpOps_pure_intro_eq wpOps_pure_left
  wpOps_load8_u32_byte_dq wpOps_load16_u32_slice wpOps_load32_u32_slice wpOps_load64_slice
  evalSimdInsDupVecVal evalSimdThreeSameVal
  evalSimdPermuteVal_uzp1_16b evalSimdPermuteVal_uzp1_8h evalSimdPermuteVal_uzp1_4s)
open VDec.Lift (calleeEnvOfList abiCallSpec CalleeAbiEnv calleeAbiEnv_ofList calleeEntryOk_abi_target
  abiCallOk_conseq_ctx liftFnAtom_abi_sound_withMaxCalleeStack irFnOk_abi2)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

/-! ## 1. Exported Symbol Names, Placement, Loaded Context, & `AbiSpec`s -/

/-- Mangled symbol name for `<curve25519_dalek::scalar::Scalar>::reduce`. -/
@[expose] def scalarReduceSym : String :=
  "_RNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduce"

/-- Mangled symbol name for `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order`. -/
@[expose] def scalarFromBytesModOrderSym : String :=
  "_RNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_order"

/-- Static symbol-to-atom and veneer-absence placement conditions for `Scalar::reduce` and
    `Scalar::from_bytes_mod_order`. -/
structure ScalarReducePlacement (pl : LinkPlacement) : Prop where
  sym_black_box :
    pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by
    decide
  sym_reduce :
    pl.symAddr scalarReduceSym =
      pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id := by
    decide
  sym_from_bytes_mod_order :
    pl.symAddr scalarFromBytesModOrderSym =
      pl.atomAddr
        rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id := by
    decide
  ven_reduce :
    pl.veneerAt rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id 0x554 =
      none := by
    decide
  ven_from_bytes_mod_order :
    pl.veneerAt
      rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id 0x8 =
      none := by
    decide

/-- Persistent loaded `.text` and `.rodata.cst16` context for `Scalar::reduce` and
    `Scalar::from_bytes_mod_order`. -/
@[expose] def ScalarReduceLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
  CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl ∗
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  RODataAtomLoaded cst16_off400Atom pl ∗ RODataAtomLoaded cst16_off410Atom pl ∗
  RODataAtomLoaded cst16_off420Atom pl ∗ RODataAtomLoaded cst16_off430Atom pl ∗
  RODataAtomLoaded cst16_off440Atom pl ∗ RODataAtomLoaded cst16_off450Atom pl ∗
  RODataAtomLoaded cst16_off460Atom pl ∗ RODataAtomLoaded cst16_off470Atom pl ∗
  RODataAtomLoaded cst16_off480Atom pl ∗ RODataAtomLoaded cst16_off490Atom pl ∗
  RODataAtomLoaded cst16_off4a0Atom pl ∗ RODataAtomLoaded cst16_off4b0Atom pl ∗
  RODataAtomLoaded cst16_off4c0Atom pl

instance instSepPersistentScalarReduceLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarReduceLoadedCtx pl) := by
  unfold ScalarReduceLoadedCtx
  infer_instance

/-- AAPCS64 contract for `<Scalar>::reduce(out_x0, in_x1)`:
    reads 32 bytes `bs` from `inPtr` (preserving `ptsTo inPtr dq bs`) and writes the canonical
    32-byte little-endian encoding of `leBytesToNat bs % edOrderL` to `outPtr`. -/
@[expose] def scalarReduceSpec (outPtr inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr ∧ bs.length = 32 ∧
      inPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq bs ∗ ptsToUninit outPtr 32
  post := fun _ _ =>
    ptsTo inPtr dq bs ∗ ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

/-- AAPCS64 `x8`-sret contract for `<Scalar>::from_bytes_mod_order(in_x0, sret_x8)`:
    reads 32 bytes `bs` from `inPtr` (preserving `ptsTo inPtr dq bs`) and writes the canonical
    32-byte little-endian encoding of `leBytesToNat bs % edOrderL` to `sretPtr`. -/
@[expose] def scalarFromBytesModOrderSpec (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ bs.length = 32 ∧
      inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

#derive_abi_frames scalarFromBytesModOrderSpec

/-- By-value `x0` consumption contract (`ptsTo inPtr .full bs -> ptsToUninit inPtr 32`),
    definitionally matching `Protocol.DefsSpecsCrypto.scalarModCallSpec`. -/
@[expose] def scalarFromBytesModOrderUninitSpec (stackNeed : Nat)
    (inPtr sretPtr : BitVec 64) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr .full bs ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToUninit inPtr 32 ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

/-! ## 2. Pure 32-Byte Unpacking, CIOS Helpers, & NEON Byte-Packing -/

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
      ← Nat.mul_assoc, Nat.mul_right_comm (leBytesToNat ys) 256]; omega

private theorem leBytes64_word64_of_len8 {xs : List (BitVec 8)} (h : xs.length = 8) :
    ∃ w : BitVec 64, xs = Arm64.leBytes64 w := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
  dsimp only [Arm64.leBytes64]; simp only [List.cons.injEq, and_true]
  refine ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩

private theorem exists_u64x4_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3)) := by
  have hd : ∀ (m n k : Nat), m + n = k → bs.drop m = (bs.drop m).take n ++ bs.drop k :=
    fun m n k h => by subst h; rw [← List.drop_drop, List.take_append_drop]
  obtain ⟨w0, hw0⟩ := leBytes64_word64_of_len8 (xs := bs.take 8) (by simp [hlen])
  obtain ⟨w1, hw1⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 8).take 8) (by simp [hlen])
  obtain ⟨w2, hw2⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 16).take 8) (by simp [hlen])
  obtain ⟨w3, hw3⟩ := leBytes64_word64_of_len8 (xs := bs.drop 24) (by simp [hlen])
  refine ⟨w0, w1, w2, w3, ?_⟩
  rw [← hw0, ← hw1, ← hw2, ← hw3, ← hd 16 8 24 rfl, ← hd 8 8 16 rfl, List.take_append_drop]

private def redLimbsW64 (w0 w1 w2 w3 : BitVec 64) : Scalar52 where
  l0 := w0 &&& 0x000f_ffff_ffff_ffff#64
  l1 := (((w1 ++ w0 : BitVec 128) >>> 52).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l2 := (((w2 ++ w1 : BitVec 128) >>> 40).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l3 := (((w3 ++ w2 : BitVec 128) >>> 28).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l4 := w3 >>> 16

private theorem mask52_lt (x : BitVec 64) : (x &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 := by
  rw [bv64_and_mask52_toNat]; exact Nat.mod_lt _ (by decide)

private theorem redLimbsW64_bounded (w0 w1 w2 w3 : BitVec 64) :
    Scalar52Bounded (redLimbsW64 w0 w1 w2 w3) := by
  refine ⟨mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, ?_⟩
  dsimp only [redLimbsW64]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw3 := w3.isLt; have : (2 ^ 16 : Nat) = 65536 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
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

private theorem leBytesToNat_leBytes64_x4_eq (w0 w1 w2 w3 : BitVec 64) :
    leBytesToNat (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))) =
    scalar52Val (redLimbsW64 w0 w1 w2 w3) := by
  have hl : ∀ w : BitVec 64, (Arm64.leBytes64 w).length = 8 := fun _ => rfl
  simp only [leBytesToNat_append, leBytesToNat_leBytes64, hl]
  have hsplit : ∀ n a b : Nat, (n % 2 ^ a) * 2 ^ b + (n / 2 ^ a) * 2 ^ (a + b) = n * 2 ^ b := fun n a b => by
    rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div']
  unfold scalar52Val redLimbsW64; dsimp only
  rw [bv64_and_mask52_toNat, extr_mask52_toNat w1 w0 52 (by omega) (by omega),
      extr_mask52_toNat w2 w1 40 (by omega) (by omega), extr_mask52_toNat w3 w2 28 (by omega) (by omega),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have d0 := Nat.mod_add_div' w0.toNat (2 ^ 52)
  have d1 := hsplit w1.toNat 40 64; have d2 := hsplit w2.toNat 28 128; have d3 := hsplit w3.toNat 16 192
  simp only [Nat.add_mul, Nat.mul_assoc, show (256 ^ 8 : Nat) = 2 ^ 64 by decide,
    show (2 ^ 64 * 2 ^ 64 : Nat) = 2 ^ 128 by decide, show (2 ^ 64 * 2 ^ 128 : Nat) = 2 ^ 192 by decide,
    show (2 ^ 12 * 2 ^ 52 : Nat) = 2 ^ 64 by decide]
  omega

private theorem reduce_out_eq_mod {a out : Scalar52} (hcan : Scalar52Canonical out)
    (hmod : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * scalar52Val scalar52RModL) % edOrderL) :
    scalar52Val out = scalar52Val a % edOrderL := by
  have hmod' : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * pow2_260) % edOrderL := by
    rw [hmod, ← pow2_260_mod_L, Nat.mul_mod_mod]
  obtain ⟨hrinv, _⟩ := montgomery_out_eq_mod hcan hmod'
  rw [hrinv, Nat.mul_assoc, ← Nat.mul_mod_mod (scalar52Val a), rInvModL_spec, Nat.mul_one]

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
      (s >>> sh).truncate 8 = (l >>> sh).truncate 8 := by intro s l sh heq _; subst heq; bv_bits
  have hs : ∀ {a0 l0 a1 l1 : BitVec 64}, a0 &&& 0x000f_ffff_ffff_ffff#64 = l0 →
      a1 &&& 0x000f_ffff_ffff_ffff#64 = l1 →
      (((a0 >>> 48 &&& 15#64) ||| (a1 <<< 4))).truncate 8 = (((l0 >>> 48 &&& 15#64) ||| (l1 <<< 4))).truncate 8 := by
    intro a0 l0 a1 l1 h0 h1; subst h0 h1; bv_bits
  rw [← scalar52PackedList_eq_natToLeBytes32 hcan.1]; dsimp only [scalar52PackedList]
  rw [hs4, show s0.truncate 8 = out.l0.truncate 8 from by simpa using ht 0 hm0 (by omega),
      ht 8 hm0 (by omega), ht 16 hm0 (by omega), ht 24 hm0 (by omega), ht 32 hm0 (by omega), ht 40 hm0 (by omega),
      hs hm0 hm1, ht 4 hm1 (by omega), ht 12 hm1 (by omega), ht 20 hm1 (by omega), ht 28 hm1 (by omega),
      ht 36 hm1 (by omega), ht 44 hm1 (by omega),
      show s2.truncate 8 = out.l2.truncate 8 from by simpa using ht 0 hm2 (by omega),
      ht 8 hm2 (by omega), ht 16 hm2 (by omega), ht 24 hm2 (by omega), ht 32 hm2 (by omega), ht 40 hm2 (by omega),
      hs hm2 hm3, ht 4 hm3 (by omega), ht 12 hm3 (by omega), ht 20 hm3 (by omega), ht 28 hm3 (by omega),
      ht 36 hm3 (by omega), ht 44 hm3 (by omega)]

private theorem pair128_mul_const_lt {hi lo x c : BitVec 64} {cN : Nat}
    (hx : x.toNat < 2 ^ 52)
    (hhi : hi = ((x.zeroExtend 128 * c.zeroExtend 128) >>> 64).truncate 64) (hlo : lo = x * c)
    (hc : c.toNat = cN := by decide) (hcb : cN < 2 ^ 52 := by decide) :
    pair128 hi lo = x.toNat * cN ∧ x.toNat * cN < 2 ^ 104 :=
  ⟨by subst hhi; subst hlo; rw [pair128_mul_umulh, hc],
   calc x.toNat * cN < 2 ^ 52 * 2 ^ 52 := Nat.mul_lt_mul_of_lt_of_lt hx hcb
     _ = 2 ^ 104 := by decide⟩

private theorem pair128_ubfx20_lsl44_lt {hi lo n w : BitVec 64}
    (hn : n = w &&& 0x000f_ffff_ffff_ffff#64)
    (hhi : hi = (w >>> 20) &&& 0xffff_ffff#64) (hlo : lo = w <<< 44) :
    pair128 hi lo = n.toNat * 0x100000000000 ∧ n.toNat * 0x100000000000 < 2 ^ 104 := by
  have hlt : n.toNat < 2 ^ 52 := by rw [hn]; exact mask52_lt _
  refine ⟨by rw [hhi, hlo, hn]; exact pair128_ubfx20_lsl44 w, ?_⟩
  calc n.toNat * 0x100000000000 < 2 ^ 52 * 2 ^ 52 := Nat.mul_lt_mul_of_lt_of_lt hlt (by omega)
    _ = 2 ^ 104 := by decide

private theorem adc_step_lt {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B M1 M2 : Nat}
    (h1 : pair128 hi1 lo1 = A) (h2 : pair128 hi2 lo2 = B)
    (hb1 : A < M1) (hb2 : B < M2) (hm : M1 + M2 ≤ 2 ^ 128 := by decide)
    (hs : hi = AtomSep.adcVal hi1 hi2 (AtomSep.addPState lo1 lo2).c) (hl : lo = lo1 + lo2) :
    pair128 hi lo = A + B ∧ A + B < M1 + M2 := by
  have hlt : A + B < M1 + M2 := Nat.add_lt_add hb1 hb2
  refine ⟨?_, hlt⟩; subst hs; subst hl; rw [← h1, ← h2]
  exact pair128_adds_adc hi1 lo1 hi2 lo2 (by rw [h1, h2]; exact Nat.lt_of_lt_of_le hlt hm)

private theorem adc_step_cross_lt {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B M1 M2 : Nat}
    (h1 : pair128 hi2 lo1 = A) (h2 : pair128 hi1 lo2 = B)
    (hb1 : A < M1) (hb2 : B < M2) (hm : M1 + M2 ≤ 2 ^ 128 := by decide)
    (hs : hi = AtomSep.adcVal hi1 hi2 (AtomSep.addPState lo1 lo2).c) (hl : lo = lo1 + lo2) :
    pair128 hi lo = A + B ∧ A + B < M1 + M2 := by
  have hlt : A + B < M1 + M2 := Nat.add_lt_add hb1 hb2
  refine ⟨?_, hlt⟩; subst hs; subst hl; rw [← h1, ← h2]
  exact pair128_adds_adc_cross hi1 lo1 hi2 lo2 (by rw [h1, h2]; exact Nat.lt_of_lt_of_le hlt hm)

private theorem mont_div52_col {hi0 lo0 hiS loS qhi qlo n w : BitVec 64} {A M1 M2 : Nat}
    (hA : pair128 hi0 lo0 = A) (hn : n = w &&& 0x000f_ffff_ffff_ffff#64) (hw : w = lo0 * 0x51da312547e1b#64)
    (hqhi : qhi = hiS >>> 52) (hqlo : qlo = ((hiS ++ loS : BitVec 128) >>> 52).truncate 64)
    (hS : pair128 hiS loS = n.toNat * 0x2631a5cf5d3ed + A)
    (hb1 : A < M1) (hb2 : n.toNat * 0x2631a5cf5d3ed < M2) (hm : M1 + M2 ≤ 2 ^ 108 := by decide) :
    pair128 qhi qlo * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ pair128 qhi qlo < 2 ^ 56 := by
  subst hqhi; subst hqlo
  have hmod := montgomery_limb_zero_mod52 hi0 lo0
  have hsum : pair128 hiS loS =
      pair128 hi0 lo0 + ((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    rw [hA, ← hw, ← hn]; omega
  have heq : pair128 (hiS >>> 52) (((hiS ++ loS : BitVec 128) >>> 52).truncate 64) * 2 ^ 52 =
      A + n.toNat * 0x2631a5cf5d3ed := by
    rw [pair128_extr52_lsr52, hsum, hA, ← hw, ← hn]; omega
  exact ⟨heq, by have := Nat.add_lt_add hb1 hb2; omega⟩

private theorem mont_div52_col0 {hi0 lo0 hiS loS qlo n w : BitVec 64} {A M1 M2 : Nat}
    (hA : pair128 hi0 lo0 = A) (hn : n = w &&& 0x000f_ffff_ffff_ffff#64) (hw : w = lo0 * 0x51da312547e1b#64)
    (hqlo : qlo = ((hiS ++ loS : BitVec 128) >>> 52).truncate 64)
    (hS : pair128 hiS loS = n.toNat * 0x2631a5cf5d3ed + A)
    (hb1 : A < M1) (hb2 : n.toNat * 0x2631a5cf5d3ed < M2) (hm : M1 + M2 ≤ 2 ^ 108 := by decide) :
    pair128 0#64 qlo * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ pair128 0#64 qlo < 2 ^ 56 := by
  have ⟨heq, hlt⟩ := mont_div52_col hA hn hw rfl hqlo hS hb1 hb2 hm
  have hhi0 : hiS >>> 52 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hp : pair128 hiS loS < 2 ^ 108 := by have := Nat.add_lt_add hb1 hb2; omega
    unfold pair128 at hp; omega
  rw [hhi0] at heq hlt; exact ⟨heq, hlt⟩

private theorem split52_col {hi lo u qhi qlo : BitVec 64} {A M : Nat}
    (hA : pair128 hi lo = A) (hu : u = lo &&& 0x000f_ffff_ffff_ffff#64)
    (hqhi : qhi = hi >>> 52) (hqlo : qlo = ((hi ++ lo : BitVec 128) >>> 52).truncate 64)
    (hb : A < M) (hm : M ≤ 2 ^ 108 := by decide) :
    u.toNat + pair128 qhi qlo * 2 ^ 52 = A ∧ pair128 qhi qlo < 2 ^ 56 := by
  have heq : u.toNat + pair128 qhi qlo * 2 ^ 52 = A := by
    subst hu; subst hqhi; subst hqlo
    rw [pair128_extr52_lsr52, ← pair128_eq_mod52_add_div52, hA]
  exact ⟨heq, by omega⟩

private theorem pair128_split52_last {hi lo u3 u4 : BitVec 64}
    (hu3 : u3 = lo &&& 0x000f_ffff_ffff_ffff#64)
    (hu4 : u4 = ((hi ++ lo : BitVec 128) >>> 52).truncate 64)
    (hbnd : pair128 hi lo < 2 ^ 116) : u3.toNat + u4.toNat * 2 ^ 52 = pair128 hi lo := by
  subst hu3; subst hu4; rw [extr52_toNat_of_lt hi lo hbnd, ← pair128_eq_mod52_add_div52]

/-! ## 3. VDec SIMD, `.rodata.cst16`, & Straight-Line `LowIR` Pure-Op Binder -/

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
        BitVec.shiftLeft_zero, BitVec.ushiftRight_zero]; bv_bits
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

private theorem ushl_c400 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffffc0000000000000000#128 0#128 = (a1 >>> 4) ++ a0 := by simpa using evalUshl2d_eq a1 a0 _ 4 0
private theorem ushl_c410 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0x0000000000000000ffffffffffffffd4#128 0#128 = a1 ++ (a0 >>> 44) := by simpa using evalUshl2d_eq a1 a0 _ 0 44
private theorem ushl_c420 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff0fffffffffffffff8#128 0#128 = (a1 >>> 16) ++ (a0 >>> 8) := evalUshl2d_eq a1 a0 _ 16 8
private theorem ushl_c430 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffdcffffffffffffffe4#128 0#128 = (a1 >>> 36) ++ (a0 >>> 28) := evalUshl2d_eq a1 a0 _ 36 28
private theorem ushl_c440 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffecfffffffffffffff4#128 0#128 = (a1 >>> 20) ++ (a0 >>> 12) := evalUshl2d_eq a1 a0 _ 20 12
private theorem ushl_c450 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe8fffffffffffffff0#128 0#128 = (a1 >>> 24) ++ (a0 >>> 16) := evalUshl2d_eq a1 a0 _ 24 16
private theorem ushl_c460 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff80000000000000000#128 0#128 = (a1 >>> 8) ++ a0 := by simpa using evalUshl2d_eq a1 a0 _ 8 0
private theorem ushl_c470 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffd8ffffffffffffffe0#128 0#128 = (a1 >>> 40) ++ (a0 >>> 32) := evalUshl2d_eq a1 a0 _ 40 32
private theorem ushl_c480 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0x0000000000000000ffffffffffffffd8#128 0#128 = a1 ++ (a0 >>> 40) := by simpa using evalUshl2d_eq a1 a0 _ 0 40
private theorem ushl_c490 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe0ffffffffffffffe8#128 0#128 = (a1 >>> 32) ++ (a0 >>> 24) := evalUshl2d_eq a1 a0 _ 32 24
private theorem ushl_c4a0 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe4ffffffffffffffec#128 0#128 = (a1 >>> 28) ++ (a0 >>> 20) := evalUshl2d_eq a1 a0 _ 28 20
private theorem ushl_c4b0 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff4fffffffffffffffc#128 0#128 = (a1 >>> 12) ++ (a0 >>> 4) := evalUshl2d_eq a1 a0 _ 12 4
private theorem ushl_c4c0 (a1 a0 : BitVec 64) : evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffd4ffffffffffffffdc#128 0#128 = (a1 >>> 44) ++ (a0 >>> 36) := evalUshl2d_eq a1 a0 _ 44 36

private theorem reduce_uzp1_trees_eq_packedList (s0 s1 s2 s3 s4 : BitVec 64) :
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

private def reduceRoPtsTo (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off400Atom.id) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off410Atom.id) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off420Atom.id) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off430Atom.id) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off440Atom.id) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off450Atom.id) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off460Atom.id) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off470Atom.id) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off480Atom.id) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off490Atom.id) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off4a0Atom.id) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (pl.atomAddr cst16_off4b0Atom.id) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (pl.atomAddr cst16_off4c0Atom.id) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem scalarReduceLoadedCtx_roPtsTo (pl : LinkPlacement) :
    ScalarReduceLoadedCtx pl ⊢ reduceRoPtsTo pl := by
  unfold ScalarReduceLoadedCtx reduceRoPtsTo
  refine sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans ?_))
  refine sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (ro_u128 _ _))))))))))))

private theorem irReaches_step_env {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args env : List Val} {P : SepProp} {blk : BasicBlock}
    (hblk : fn.blocks[bid]? = some blk) (henv : args.reverse = env)
    (h : wpOps callees ab blk.ops env P
      (fun e Q => wpTerm callees
        (fun nextBid nextArgs P' => IRReaches fn callees ab post nextBid nextArgs P' tailPost)
        (fun rv Q' => Q' ⊢ post rv) blk.term e Q fn.allocas ab (fun rv Q' => Q' ⊢ tailPost rv))) :
    IRReaches fn callees ab post bid args P tailPost := by
  subst henv; exact IRReaches.step hblk h

private theorem wpOps_pure_bind64 {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {op : PureOp} {args : List Nat} {rest : List Op} {env : List Val}
    {P : SepProp} {k : List Val → SepProp → Prop} {rhs : BitVec 64}
    (heq : evalPureOp callees.symAddr ab op (envGetList env args) = .i64 rhs)
    (h : ∀ v : BitVec 64, v = rhs → wpOps callees ab rest (.i64 v :: env) P k) :
    wpOps callees ab (.pure op args :: rest) env P k :=
  wpOps_pure_intro_eq heq (h rhs rfl)

private theorem wpOps_pure_val {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {op : PureOp} {args : List Nat} {rest : List Op} {env : List Val}
    {P : SepProp} {k : List Val → SepProp → Prop} {v : Val}
    (heq : evalPureOp callees.symAddr ab op (envGetList env args) = v)
    (h : wpOps callees ab rest (v :: env) P k) :
    wpOps callees ab (.pure op args :: rest) env P k :=
  wpOps_pure_intro_eq heq h

private theorem ubfm64_20_51_eq (x : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM 0#64 x 20 51 = (x >>> 20) &&& 0xffff_ffff#64 := by
  have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  have h2 : (51 : Nat) ≥ 20 := by decide
  simp [Arm64.evalBitfield, h1, h2]

private theorem ubfm64_48_51_eq (x : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM 0#64 x 48 51 = (x >>> 48) &&& 15#64 := by
  have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  have h2 : (51 : Nat) ≥ 48 := by decide
  simp [Arm64.evalBitfield, h1, h2]

private theorem csinc64_cc_eq_adcVal (a : BitVec 64) (f : Arm64.PState) :
    (if Arm64.ConditionHolds .CC f then a else a + 1#64) = AtomSep.adcVal a 0#64 f.c := by
  cases f; rename_i _ _ c _
  cases c
  · simp [Arm64.ConditionHolds, AtomSep.adcVal, AtomSep.AddWithCarry]
  · simp only [Arm64.ConditionHolds, Bool.not_true, Bool.false_eq_true, ↓reduceIte, AtomSep.adcVal, AtomSep.AddWithCarry]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

private theorem eq_i64_of_eq {a b : BitVec 64} (h : a = b) : Val.i64 a = Val.i64 b := congrArg Val.i64 h
private theorem eq_i32_of_eq {a b : BitVec 32} (h : a = b) : Val.i32 a = Val.i32 b := congrArg Val.i32 h
private theorem bv64_zero_or (x : BitVec 64) : 0#64 ||| x = x := BitVec.zero_or
private theorem bv64_and_lit (a b c : BitVec 64) (h : (a &&& b == c) = true) : a &&& b = c := beq_iff_eq.mp h
private theorem bv64_or_lit (a b c : BitVec 64) (h : (a ||| b == c) = true) : a ||| b = c := beq_iff_eq.mp h
private theorem bv32_and_lit (a b c : BitVec 32) (h : (a &&& b == c) = true) : a &&& b = c := beq_iff_eq.mp h
private theorem bv32_or_lit (a b c : BitVec 32) (h : (a ||| b == c) = true) : a ||| b = c := beq_iff_eq.mp h
private theorem bv_zext32_lit (a : BitVec 32) (c : BitVec 64)
    (h : (a.zeroExtend 64 == c) = true) : a.zeroExtend 64 = c := beq_iff_eq.mp h

open Lean Meta Elab Tactic

private meta partial def getNatLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e => if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1) else none

private meta def getBvLit? (w : Nat) (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if (e.isAppOfArity ``BitVec.ofNat 2 && getNatLit? (e.getArg! 0) == some w) || e.isAppOfArity ``OfNat.ofNat 3 then
    (getNatLit? (e.getArg! 1)).map (· % (2 ^ w)) else none

private meta partial def flattenEnv (e : Expr) : List Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.cons 3 then e.getArg! 1 :: flattenEnv (e.getArg! 2)
  else if e.isAppOfArity ``List.reverse 2 then (flattenEnv (e.getArg! 1)).reverse else []

private meta partial def getNatList? (e : Expr) : Option (List Nat) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    match getNatLit? (e.getArg! 1), getNatList? (e.getArg! 2) with
    | some n, some r => some (n :: r) | _, _ => none
  else none

private meta partial def unfoldLets (e : Expr) : Expr :=
  match e.cleanupAnnotations with
  | .letE _ _ v b _ => unfoldLets (b.instantiate1 (unfoldLets v))
  | .app f a => .app (unfoldLets f) (unfoldLets a)
  | e => e

private meta def mkBv (w n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
private meta def mkRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty e
private meta def mkTrueRefl : Expr := mkRefl (mkConst ``Bool) (mkConst ``Bool.true)

private meta def stepBindPureOne (bTag idx : Nat) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if !gTy.isAppOfArity ``VDec.IR.wpOps 6 then return false
  let callees := gTy.getArg! 0; let ab := gTy.getArg! 1
  let ops := (gTy.getArg! 2).cleanupAnnotations
  let env := gTy.getArg! 3; let P := gTy.getArg! 4; let k := gTy.getArg! 5
  if !ops.isAppOfArity ``List.cons 3 then return false
  let op := (ops.getArg! 1).cleanupAnnotations; let rest := ops.getArg! 2
  if !op.isAppOfArity ``VDec.IR.Op.pure 2 then return false
  let po := (op.getArg! 0).cleanupAnnotations; let argsE := op.getArg! 1
  let some idxs := getNatList? argsE | return false
  let envList := flattenEnv env; let vals := idxs.map fun i => envList[i]!
  let valTy := mkConst ``VDec.IR.Val; let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let mkCons (v : Expr) := mkApp3 (mkConst ``List.cons [0]) valTy v env
  let finishVal (v heq : Expr) : TacticM Bool := do
    let next ← mkFreshExprSyntheticOpaqueMVar (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest (mkCons v) P k)
    g.assign (mkAppN (mkConst ``wpOps_pure_val) #[callees, ab, po, argsE, rest, env, P, k, v, heq, next])
    setGoals [next.mvarId!]; return true
  let finishBind64 (rhs heq : Expr) : TacticM Bool := do
    let vName := Name.mkSimple s!"v{bTag}_{idx}"; let hvName := Name.mkSimple s!"hv{bTag}_{idx}"
    let nextTy ← withLocalDeclD vName bv64Ty fun v =>
      withLocalDeclD hvName (mkApp3 (mkConst ``Eq [1]) bv64Ty v rhs) fun hv =>
        mkForallFVars #[v, hv] (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest
          (mkCons (mkApp (mkConst ``VDec.IR.Val.i64) v)) P k)
    let next ← mkFreshExprSyntheticOpaqueMVar nextTy
    g.assign (mkAppN (mkConst ``wpOps_pure_bind64) #[callees, ab, po, argsE, rest, env, P, k, rhs, heq, next])
    let (_, g') ← next.mvarId!.introN 2 [vName, hvName]; setGoals [g']; return true
  let un (ctor fallback : Name) (v : Expr) : Expr :=
    let vc := v.cleanupAnnotations; if vc.isAppOfArity ctor 1 then vc.appArg! else mkApp (mkConst fallback) v
  let un64 := un ``VDec.IR.Val.i64 ``VDec.IR.Val.as64
  let un32 := un ``VDec.IR.Val.i32 ``VDec.IR.Val.as32
  let foldLit (w : Nat) (valCtor eqLem litLem opName : Name) (fn : Nat → Nat → Nat) (a b : Expr) : TacticM (Option Bool) := do
    let (some an, some bn) := (getBvLit? w a, getBvLit? w b) | return none
    let c := mkBv w (fn an bn)
    return some (← finishVal (mkApp (mkConst valCtor) c)
      (mkApp3 (mkConst eqLem) (← mkAppM opName #[a, b]) c (mkApp4 (mkConst litLem) a b c mkTrueRefl)))
  if po.isAppOfArity ``VDec.IR.PureOp.const64 1 then
    let v := mkApp (mkConst ``VDec.IR.Val.i64) po.appArg!; return ← finishVal v (mkRefl valTy v)
  if po.isAppOfArity ``VDec.IR.PureOp.const32 1 then
    let v := mkApp (mkConst ``VDec.IR.Val.i32) po.appArg!; return ← finishVal v (mkRefl valTy v)
  if po.isConstOf ``VDec.IR.PureOp.and64 then
    let a := un64 vals[0]!; let b := un64 vals[1]!
    if let some r ← foldLit 64 ``VDec.IR.Val.i64 ``eq_i64_of_eq ``bv64_and_lit ``HAnd.hAnd (· &&& ·) a b then return r
    let rhs ← mkAppM ``HAnd.hAnd #[a, b]; return ← finishBind64 rhs (mkRefl valTy (mkApp (mkConst ``VDec.IR.Val.i64) rhs))
  if po.isConstOf ``VDec.IR.PureOp.or64 then
    let a := un64 vals[0]!; let b := un64 vals[1]!
    if let some r ← foldLit 64 ``VDec.IR.Val.i64 ``eq_i64_of_eq ``bv64_or_lit ``HOr.hOr (· ||| ·) a b then return r
    if getBvLit? 64 a == some 0 then
      return ← finishVal (mkApp (mkConst ``VDec.IR.Val.i64) b)
        (mkApp3 (mkConst ``eq_i64_of_eq) (← mkAppM ``HOr.hOr #[a, b]) b (mkApp (mkConst ``bv64_zero_or) b))
    let rhs ← mkAppM ``HOr.hOr #[a, b]; return ← finishBind64 rhs (mkRefl valTy (mkApp (mkConst ``VDec.IR.Val.i64) rhs))
  if po.isConstOf ``VDec.IR.PureOp.and32 then
    if let some r ← foldLit 32 ``VDec.IR.Val.i32 ``eq_i32_of_eq ``bv32_and_lit ``HAnd.hAnd (· &&& ·) (un32 vals[0]!) (un32 vals[1]!) then return r
  if po.isConstOf ``VDec.IR.PureOp.or32 then
    if let some r ← foldLit 32 ``VDec.IR.Val.i32 ``eq_i32_of_eq ``bv32_or_lit ``HOr.hOr (· ||| ·) (un32 vals[0]!) (un32 vals[1]!) then return r
  if po.isConstOf ``VDec.IR.PureOp.zext32to64 then
    let a := un32 vals[0]!
    if let some an := getBvLit? 32 a then
      let c := mkBv 64 an
      return ← finishVal (mkApp (mkConst ``VDec.IR.Val.i64) c)
        (mkApp3 (mkConst ``eq_i64_of_eq) (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) a) c
          (mkApp3 (mkConst ``bv_zext32_lit) a c mkTrueRefl))
    let rhs := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) a
    return ← finishBind64 rhs (mkRefl valTy (mkApp (mkConst ``VDec.IR.Val.i64) rhs))
  if po.isConstOf ``VDec.IR.PureOp.trunc64to32 then
    let v := mkApp (mkConst ``VDec.IR.Val.i32) (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) (un64 vals[0]!))
    return ← finishVal v (mkRefl valTy v)
  if po.isConstOf ``VDec.IR.PureOp.addFlags64 then
    let v := mkApp (mkConst ``VDec.IR.Val.flags) (mkApp3 (mkConst ``AtomSep.addPState) (mkNatLit 64) (un64 vals[0]!) (un64 vals[1]!))
    return ← finishVal v (mkRefl valTy v)
  if po.isAppOfArity ``VDec.IR.PureOp.ubfm64 2 && getNatLit? (po.getArg! 0) == some 20 && getNatLit? (po.getArg! 1) == some 51 then
    let x := un64 vals[0]!
    let lhs := mkAppN (mkConst ``Arm64.evalBitfield)
      #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.BitfieldOp.UBFM, mkBv 64 0, x, mkNatLit 20, mkNatLit 51]
    let rhs ← mkAppM ``HAnd.hAnd #[← mkAppM ``HShiftRight.hShiftRight #[x, mkNatLit 20], mkBv 64 0xffffffff]
    return ← finishBind64 rhs (mkApp3 (mkConst ``eq_i64_of_eq) lhs rhs (mkApp (mkConst ``ubfm64_20_51_eq) x))
  if po.isAppOfArity ``VDec.IR.PureOp.csinc64 1 && (po.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.CondCode.CC then
    let a := un64 vals[0]!; let ps := un ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags vals[2]!
    let lhs := mkAppN (mkConst ``ite [1])
      #[bv64Ty, mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``Arm64.ConditionHolds) (mkConst ``Arm64.CondCode.CC) ps) (mkConst ``Bool.true),
        mkApp2 (mkConst ``instDecidableEqBool) (mkApp2 (mkConst ``Arm64.ConditionHolds) (mkConst ``Arm64.CondCode.CC) ps) (mkConst ``Bool.true),
        a, ← mkAppM ``HAdd.hAdd #[a, mkBv 64 1]]
    let rhs := mkApp4 (mkConst ``AtomSep.adcVal) (mkNatLit 64) a (mkBv 64 0) (mkApp (mkConst ``Arm64.PState.c) ps)
    return ← finishBind64 rhs (mkApp3 (mkConst ``eq_i64_of_eq) lhs rhs (mkApp2 (mkConst ``csinc64_cc_eq_adcVal) a ps))
  let rhs? : Option Expr ←
    if po.isConstOf ``VDec.IR.PureOp.add64 then pure (some (← mkAppM ``HAdd.hAdd #[un64 vals[0]!, un64 vals[1]!]))
    else if po.isConstOf ``VDec.IR.PureOp.sub64 then pure (some (← mkAppM ``HSub.hSub #[un64 vals[0]!, un64 vals[1]!]))
    else if po.isConstOf ``VDec.IR.PureOp.mul64 then pure (some (← mkAppM ``HMul.hMul #[un64 vals[0]!, un64 vals[1]!]))
    else if po.isConstOf ``VDec.IR.PureOp.umulh then
      let p ← mkAppM ``HMul.hMul #[mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) (un64 vals[0]!),
                                   mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) (un64 vals[1]!)]
      pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64) (← mkAppM ``HShiftRight.hShiftRight #[p, mkNatLit 64])))
    else if po.isConstOf ``VDec.IR.PureOp.adc64 then
      let ps := un ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags vals[2]!
      pure (some (mkApp4 (mkConst ``AtomSep.adcVal) (mkNatLit 64) (un64 vals[0]!) (un64 vals[1]!) (mkApp (mkConst ``Arm64.PState.c) ps)))
    else if po.isAppOfArity ``VDec.IR.PureOp.extr64 1 then
      let app ← mkAppM ``HAppend.hAppend #[un64 vals[0]!, un64 vals[1]!]
      pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64)
        (← mkAppM ``HShiftRight.hShiftRight #[app, mkNatLit ((getNatLit? po.appArg!).get! % 64)])))
    else if po.isAppOfArity ``VDec.IR.PureOp.lsr64Imm 1 then
      pure (some (← mkAppM ``HShiftRight.hShiftRight #[un64 vals[0]!, mkNatLit ((getNatLit? po.appArg!).get! % 64)]))
    else if po.isAppOfArity ``VDec.IR.PureOp.shl64Imm 1 then
      pure (some (← mkAppM ``HShiftLeft.hShiftLeft #[un64 vals[0]!, mkNatLit ((getNatLit? po.appArg!).get! % 64)]))
    else if po.isAppOfArity ``VDec.IR.PureOp.asr64Imm 1 then
      pure (some (mkApp3 (mkConst ``BitVec.sshiftRight) (mkNatLit 64) (un64 vals[0]!) (mkNatLit ((getNatLit? po.appArg!).get! % 64))))
    else if po.isConstOf ``VDec.IR.PureOp.zext8to64 then
      pure (some (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 8) (mkNatLit 64)
        (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 8) (un64 vals[0]!))))
    else pure none
  if let some rhs := rhs? then return ← finishBind64 rhs (mkRefl valTy (mkApp (mkConst ``VDec.IR.Val.i64) rhs))
  return false

local elab "ir_enter_rev " blkId:ident : tactic => withMainContext do
  let g ← getMainGoal
  let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let (fn, callees, ab, post, tailPost, bidE, args, P) ←
    if gTy.isAppOfArity ``VDec.IR.IRReaches 8 then
      pure (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3,
            gTy.getArg! 7, gTy.getArg! 4, gTy.getArg! 5, gTy.getArg! 6)
    else if gTy.isAppOfArity ``VDec.IR.IRReachesCore 8 then
      pure (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3,
            gTy.getArg! 4, gTy.getArg! 5, gTy.getArg! 6, gTy.getArg! 7)
    else
      throwError "ir_enter_rev: expected IRReaches or IRReachesCore goal, got {gTy}"
  let valTy := mkConst ``VDec.IR.Val
  let listValTy := mkApp (mkConst ``List [0]) valTy
  let sepPropTy := mkConst ``AtomSep.SepProp
  let envE := (flattenEnv args).reverse.foldr (fun v acc => mkApp3 (mkConst ``List.cons [0]) valTy v acc)
    (mkApp (mkConst ``List.nil [0]) valTy)
  let blkConst := mkConst (← resolveGlobalConstNoOverload blkId)
  let blkVal := unfoldLets (← getConstInfo blkConst.constName!).value!
  let onJ ← withLocalDeclD `nextBid (mkConst ``VDec.IR.BlockId) fun nextBid =>
    withLocalDeclD `nextArgs listValTy fun nextArgs =>
    withLocalDeclD `P' sepPropTy fun P' =>
      mkLambdaFVars #[nextBid, nextArgs, P']
        (mkAppN (mkConst ``VDec.IR.IRReaches) #[fn, callees, ab, post, nextBid, nextArgs, P', tailPost])
  let onR ← withLocalDeclD `rv listValTy fun rv =>
    withLocalDeclD `Q sepPropTy fun Q =>
      mkLambdaFVars #[rv, Q] (mkApp2 (mkConst ``AtomSep.Entails) Q (mkApp post rv))
  let onTailR ← withLocalDeclD `rv listValTy fun rv =>
    withLocalDeclD `Q sepPropTy fun Q =>
      mkLambdaFVars #[rv, Q] (mkApp2 (mkConst ``AtomSep.Entails) Q (mkApp tailPost rv))
  let fnAllocas := mkApp (mkConst ``VDec.IR.IRFn.allocas) fn
  let k ← withLocalDeclD `e listValTy fun e =>
    withLocalDeclD `Q sepPropTy fun Q =>
      mkLambdaFVars #[e, Q]
        (mkAppN (mkConst ``VDec.IR.wpTerm) #[callees, onJ, onR, blkVal.getArg! 2, e, Q, fnAllocas, ab, onTailR])
  let hblk := mkRefl (mkApp (mkConst ``Option [0]) (mkConst ``VDec.IR.BasicBlock))
    (mkApp2 (mkConst ``Option.some [0]) (mkConst ``VDec.IR.BasicBlock) blkConst)
  let next ← mkFreshExprSyntheticOpaqueMVar (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab (blkVal.getArg! 1) envE P k)
  g.assign (mkAppN (mkConst ``irReaches_step_env)
    #[fn, callees, ab, post, tailPost, bidE, args, envE, P, blkConst, hblk, mkRefl listValTy envE, next])
  setGoals [next.mvarId!]

local elab "ir_bind_pure " bTag:num startIdx:num : tactic => do
  let mut idx := startIdx.getNat; let b := bTag.getNat
  for _ in [0:300] do
    if !(← stepBindPureOne b idx) then break
    idx := idx + 1

private theorem wpOps_load8_val {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 8}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length) (hval : bs[off]'hoff = v)
    (hnext : wpOps callees ab rest (.i32 (v.zeroExtend 32) :: env) (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.load .B8 false false addrIdx :: rest) env (ptsTo base dq bs ∗ R) k :=
  wpOps_load8_u32_byte_dq Entails.rfl haddr hoff (by rw [hval]; exact hnext)

private theorem wpOps_load16_val {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat} {v : BitVec 16}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 (2 * idx))
    (hbnd : 2 * idx + 2 ≤ bs.length) (hval : Arm64.word16OfBytesLE bs (2 * idx) = v)
    (hnext : wpOps callees ab rest (.i32 (v.zeroExtend 32) :: env) (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.load .H16 false false addrIdx :: rest) env (ptsTo base dq bs ∗ R) k :=
  wpOps_load16_u32_slice Entails.rfl haddr hbnd (by rw [hval]; exact hnext)

private theorem slice_x4_leBytes {w0 w1 w2 w3 : BitVec 64} :
    let bs := Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))
    AtomSep.Pure.readSlice bs 0 4 = Arm64.leBytes32 (w0.truncate 32) ∧
    AtomSep.Pure.readSlice bs 8 4 = Arm64.leBytes32 (w1.truncate 32) ∧
    AtomSep.Pure.readSlice bs 16 8 = Arm64.leBytes64 w2 ∧
    AtomSep.Pure.readSlice bs 26 4 = Arm64.leBytes32 ((w3 >>> 16).truncate 32) ∧
    Arm64.word16OfBytesLE bs 24 = w3.truncate 16 := by
  dsimp only [AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.leBytes32, Arm64.word16OfBytesLE]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.drop, List.take, List.getD, List.cons.injEq, and_true] <;>
    first | bv_bits | refine ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩ | rfl

private theorem red_limbs_eq (w0 w1 w2 w3 : BitVec 64) :
    let z8 (b : BitVec 8) : BitVec 64 := (b.zeroExtend 32).zeroExtend 64
    let lo0 := (w0.truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 32 8 w0) <<< 32 |||
      z8 (BitVec.extractLsb' 40 8 w0) <<< 40 ||| z8 (BitVec.extractLsb' 48 8 w0) <<< 48
    (lo0 &&& 0xfffffffffffff#64 = (redLimbsW64 w0 w1 w2 w3).l0) ∧
    ((((((w1.truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 32 8 w1) <<< 32) ++
        (lo0 ||| z8 (BitVec.extractLsb' 56 8 w0) <<< 56)) >>> 52).truncate 64) = (redLimbsW64 w0 w1 w2 w3).l1) ∧
    (((((w2.truncate 32).zeroExtend 64 ++
        (z8 (BitVec.extractLsb' 40 8 w1) <<< 40 ||| z8 (BitVec.extractLsb' 48 8 w1) <<< 48 |||
         z8 (BitVec.extractLsb' 56 8 w1) <<< 56)) >>> 40).truncate 64 &&& 0xfffffffffffff#64) = (redLimbsW64 w0 w1 w2 w3).l2) ∧
    (((((w3.truncate 16).zeroExtend 32).zeroExtend 64 ++
        ((w2.truncate 32).zeroExtend 64 ||| ((w2 >>> 32).truncate 32).zeroExtend 64 <<< 32)) >>> 28).truncate 64 =
      (redLimbsW64 w0 w1 w2 w3).l3) ∧
    ((((w3 >>> 16).truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 48 8 w3) <<< 32 |||
      z8 (BitVec.extractLsb' 56 8 w3) <<< 40) = (redLimbsW64 w0 w1 w2 w3).l4) := by
  dsimp only [redLimbsW64]; refine ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩

private theorem shl_trunc32_mask52 (w : BitVec 64) :
    ((w.truncate 32).zeroExtend 64 <<< 52 = (w &&& 0xfffffffffffff#64) <<< 52) ∧
    ((w.truncate 32).zeroExtend 64 <<< 44 = (w &&& 0xfffffffffffff#64) <<< 44) := ⟨by bv_bits, by bv_bits⟩

private theorem shl_mask52 (x : BitVec 64) :
    (x <<< 52 = (x &&& 0xfffffffffffff#64) <<< 52) ∧
    (x <<< 44 = (x &&& 0xfffffffffffff#64) <<< 44) := ⟨by bv_bits, by bv_bits⟩

private theorem shl_trunc32_ushr16 (w : BitVec 64) :
    (((w >>> 16).truncate 32).zeroExtend 64 <<< 52 = (w >>> 16) <<< 52) ∧
    (((w >>> 16).truncate 32).zeroExtend 64 <<< 44 = (w >>> 16) <<< 44) := ⟨by bv_bits, by bv_bits⟩

/-! ## 4. Top-Level `AbiCallOk` Theorems (`Scalar::reduce` & `Scalar::from_bytes_mod_order`) -/

set_option maxHeartbeats 800000 in
/-- Atom-addressed `AbiCallOk` contract for `<Scalar>::reduce` via `ProofLib.VDec` `LowIR`. -/
theorem scalar_reduce_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id)
      (ScalarReduceLoadedCtx pl)
      (scalarReduceSpec outPtr inPtr dq bs) := by
  let augSpec : AbiSpec :=
    { stackNeed := 192
      pre := fun rb => reduceRoPtsTo pl ∗ (scalarReduceSpec outPtr inPtr dq bs).pre rb
      post := (scalarReduceSpec outPtr inPtr dq bs).post }
  refine abiCallOk_conseq_ctx (spec := augSpec) (Nat.le_refl _)
    (fun _ => sepConj_mono_left _ (scalarReduceLoadedCtx_roPtsTo pl)) (fun _ _ => Entails.rfl) ?_
  let callees : CalleeEnv := calleeEnvOfList pl scalarReduceMachCFG.symSigs
    [fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec]
  have hnoVen : ∀ {sym}, ∀ r ∈ rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
      pl.veneerAt rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id r.offset = none :=
    fun {_} => scalarReduce_noVen pl (by intro off hoff; simp at hoff; subst hoff; exact hpl.ven_reduce)
  have hcallees : CalleeAbiEnv onExit
      rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl
      (ScalarReduceLoadedCtx pl) 16 scalarReduceMachCFG.symSigs callees := by
    refine calleeAbiEnv_ofList fun idx P hget => ?_
    rcases idx with _ | idx
    · cases hget
      exact calleeEntryOk_abi_target rfl hnoVen fun irSpec hir =>
        ⟨subtleBlackBoxU8Spec, hir, ⟨fun _ => rfl, fun _ _ => rfl⟩, by decide,
         by dsimp only [LinkPlacement.targetBase]
            change AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) _ _
            rw [hpl.sym_black_box]
            exact AbiCallOk.mono_ctx (by unfold ScalarReduceLoadedCtx; sep_cancel)
              (subtle_black_box_u8_atom_ok onExit pl)⟩
    · simp at hget
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
    scalarReduceMachCFG scalarReduceHints scalarReduceIR callees augSpec 2 0 16
    (by unfold ScalarReduceLoadedCtx; sep_cancel)
    scalarReduce_decompiled scalarReduce_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
  apply irFnOk_abi2; intro ab a0 a1
  dsimp only [augSpec, scalarReduceSpec, IRFn.allocas, IRFn.entry, allocasUninit]
  ir_enter_rev scalarReduce_ir_0
  apply wpOps.conseq (Q := ⌜a0 = outPtr ∧ a1 = inPtr ∧ bs.length = 32 ∧
      inPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    (ptsTo inPtr dq bs ∗ ptsToUninit outPtr 32 ∗ reduceRoPtsTo pl)) (by sep_cancel)
  apply wpOps_pure_left; rintro ⟨ha0, ha1, hbs_len, _, _⟩; subst a0 a1
  obtain ⟨w0, w1, w2, w3, hbs_eq⟩ := exists_u64x4_of_len32 hbs_len
  obtain ⟨hs0, hs8, hs16, hs26, hw24⟩ := slice_x4_leBytes (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3)
  have hbyte : ∀ (i : Nat) (hi : i < bs.length),
      bs[i]'hi =
        if i < 8 then BitVec.extractLsb' (8 * i) 8 w0
        else if i < 16 then BitVec.extractLsb' (8 * (i - 8)) 8 w1
        else if i < 24 then BitVec.extractLsb' (8 * (i - 16)) 8 w2
        else BitVec.extractLsb' (8 * (i - 24)) 8 w3 := by
    intro i hi; subst hbs_eq
    have hi32 : i < 32 := by simpa [Arm64.leBytes64] using hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- Block 0: 15 loads of `bs` interleaved with limb unpacking & initial CIOS partial products
  refine wpOps_load32_u32_slice (off := 0) (v := w0.truncate 32) Entails.rfl (by simp [envGet]) (by omega) (hbs_eq ▸ hs0) ?_
  ir_bind_pure 0 1
  refine wpOps_load8_val (off := 4) (v := BitVec.extractLsb' 32 8 w0) hv0_2 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 4
  refine wpOps_load8_val (off := 5) (v := BitVec.extractLsb' 40 8 w0) hv0_6 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 8
  refine wpOps_load8_val (off := 6) (v := BitVec.extractLsb' 48 8 w0) hv0_9 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 11
  refine wpOps_load8_val (off := 12) (v := BitVec.extractLsb' 32 8 w1) hv0_24 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 26
  refine wpOps_load32_u32_slice (off := 26) (v := (w3 >>> 16).truncate 32) Entails.rfl hv0_52 (by omega) (hbs_eq ▸ hs26) ?_
  ir_bind_pure 0 54
  refine wpOps_load32_u32_slice (off := 8) (v := w1.truncate 32) Entails.rfl hv0_58 (by omega) (hbs_eq ▸ hs8) ?_
  ir_bind_pure 0 60
  refine wpOps_load8_val (off := 7) (v := BitVec.extractLsb' 56 8 w0) hv0_78 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 80
  refine wpOps_load8_val (off := 13) (v := BitVec.extractLsb' 40 8 w1) hv0_90 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 92
  refine wpOps_load8_val (off := 14) (v := BitVec.extractLsb' 48 8 w1) hv0_101 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 103
  refine wpOps_load8_val (off := 15) (v := BitVec.extractLsb' 56 8 w1) hv0_104 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 106
  refine wpOps_load64_slice (off := 16) (v := w2) Entails.rfl hv0_116 (by omega) (hbs_eq ▸ hs16) ?_
  ir_bind_pure 0 118
  refine wpOps_load16_val (idx := 12) (v := w3.truncate 16) hv0_132 (by omega) (hbs_eq ▸ hw24) ?_
  ir_bind_pure 0 134
  refine wpOps_load8_val (off := 30) (v := BitVec.extractLsb' 48 8 w3) hv0_137 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 139
  refine wpOps_load8_val (off := 31) (v := BitVec.extractLsb' 56 8 w3) hv0_140 (by omega) (by rw [hbyte]; rfl) ?_
  ir_bind_pure 0 142
  apply wpOps.nil; dsimp only [VDec.IR.wpTerm, envGetList, envGet, List.map]
  -- Block 1: pure CIOS columns 0..4
  ir_enter_rev scalarReduce_ir_1; ir_bind_pure 1 0
  apply wpOps.nil; dsimp only [VDec.IR.wpTerm, envGetList, envGet, List.map]
  -- Block 2: CIOS columns 4..8, `u - L`, `black_box`, `L` add, & first 7 `.rodata.cst16` loads
  ir_enter_rev scalarReduce_ir_2; ir_bind_pure 2 0
  ir_call (abiCallSpec 1 1 subtleBlackBoxU8Spec) with bbRet
  rotate_left; · rfl
  apply wpOps_pure_left; intro hbb
  have hsym : ∀ (i : Nat) (id : AtomSep.ObjLink.AtomId),
      scalarReduceMachCFG.symSigs[i]? = some (.atom id 0, 0, 0) →
      callees.symAddr i = pl.atomAddr id := fun i id h => by
    simp [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, h, LinkPlacement.targetBase]
  have hro_sym : reduceRoPtsTo pl ⊢
      ptsToU128 (callees.symAddr 1) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
      ptsToU128 (callees.symAddr 2) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
      ptsToU128 (callees.symAddr 3) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
      ptsToU128 (callees.symAddr 4) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
      ptsToU128 (callees.symAddr 5) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
      ptsToU128 (callees.symAddr 6) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
      ptsToU128 (callees.symAddr 7) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
      ptsToU128 (callees.symAddr 8) .discarded 0xfffffffffffffff80000000000000000#128 ∗
      ptsToU128 (callees.symAddr 9) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
      ptsToU128 (callees.symAddr 10) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
      ptsToU128 (callees.symAddr 11) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
      ptsToU128 (callees.symAddr 12) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
      ptsToU128 (callees.symAddr 13) .discarded 0xffffffffffffffd4ffffffffffffffdc#128 := by
    rw [hsym 1 _ rfl, hsym 2 _ rfl, hsym 3 _ rfl, hsym 4 _ rfl, hsym 5 _ rfl, hsym 6 _ rfl, hsym 7 _ rfl,
        hsym 8 _ rfl, hsym 9 _ rfl, hsym 10 _ rfl, hsym 11 _ rfl, hsym 12 _ rfl, hsym 13 _ rfl]
    unfold reduceRoPtsTo; sep_cancel
  have hout_split : ptsToUninit outPtr 32 = (ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 16) := by
    change ptsToUninit outPtr (16 + 16) = _; rw [AtomSep.ptsToUninit_add (by decide)]
  ir_sep_rw [hro_sym, hout_split]
  ir_steps
  -- Block 3: remaining 6 `.rodata.cst16` loads, NEON `ushl.2d` + `uzp1` tree, `.storePairQ` to `outPtr`
  ir_enter
  ir_steps
  rw [VDec.Lift.abiCallPost_0]; dsimp only
  -- Pure math: unpacked limbs, 9-column CIOS against `scalar52RModL`, `condSubL_spec`, & NEON packing
  let a : Scalar52 := redLimbsW64 w0 w1 w2 w3
  have ha_bnd : Scalar52Bounded a := redLimbsW64_bounded w0 w1 w2 w3
  obtain ⟨hrl0, hrl1, hrl2, hrl3, hrl4⟩ := red_limbs_eq w0 w1 w2 w3
  have ha0_eq : v0_67 = a.l0 := by
    rw [hv0_67, hv0_56, hv0_55, hv0_54, hv0_34, hv0_33, hv0_32, hv0_18, hv0_17, hv0_16, hv0_15]; exact hrl0
  have ha1_eq : v0_84 = a.l1 := by
    rw [hv0_84, hv0_82, hv0_81, hv0_80, hv0_71, hv0_70, hv0_69, hv0_68,
        hv0_56, hv0_55, hv0_54, hv0_34, hv0_33, hv0_32, hv0_18, hv0_17, hv0_16, hv0_15]; exact hrl1
  have ha2_eq : v0_143 = a.l2 := by
    rw [hv0_143, hv0_126, hv0_125, hv0_114, hv0_113, hv0_112, hv0_109, hv0_108, hv0_107, hv0_94, hv0_93]; exact hrl2
  have ha3_eq : v0_135 = a.l3 := by
    rw [hv0_135, hv0_134, hv0_130, hv0_129, hv0_128, hv0_127, hv0_119]; exact hrl3
  have ha4_eq : v0_155 = a.l4 := by
    rw [hv0_155, hv0_154, hv0_153, hv0_147, hv0_146, hv0_145, hv0_144]; exact hrl4
  have hl0 := ha_bnd.1; have hl1 := ha_bnd.2.1; have hl2 := ha_bnd.2.2.1; have hl3 := ha_bnd.2.2.2.1
  have hl4 : a.l4.toNat < 2 ^ 52 := Nat.lt_trans ha_bnd.2.2.2.2 (by decide)
  -- Partial products `a.li * R_j` (using `lsl52_sub_eq_mul_mask52` / `lsl44_sub_eq_mul_mask44`)
  have hR0 : (0xf48bd6721e6ed#64 : BitVec 64).toNat = scalar52RModL.l0.toNat := by decide
  have hR1 : (0x3bab5ac67e45a#64 : BitVec 64).toNat = scalar52RModL.l1.toNat := by decide
  have hR2 : (0xfffffeb35e51b#64 : BitVec 64).toNat = scalar52RModL.l2.toNat := by decide
  have hR3 : (0xfffffffffffff#64 : BitVec 64).toNat = scalar52RModL.l3.toNat := by decide
  have hR4 : (0xfffffffffff#64 : BitVec 64).toNat = scalar52RModL.l4.toNat := by decide
  have hL0 : (0x2631a5cf5d3ed#64 : BitVec 64).toNat = 0x2631a5cf5d3ed := by decide
  have hL1 : (0xdea2f79cd6581#64 : BitVec 64).toNat = 0xdea2f79cd6581 := by decide
  have hL2 : (0x14def9#64 : BitVec 64).toNat = 0x14def9 := by decide
  have hm03_lo : v0_166 = a.l0 * 0xfffffffffffff#64 := by rw [hv0_166, hv0_163, hv0_162, ha0_eq, (shl_trunc32_mask52 w0).1]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm04_lo : v0_197 = a.l0 * 0xfffffffffff#64 := by rw [hv0_197, hv0_165, hv0_164, ha0_eq, (shl_trunc32_mask52 w0).2]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have hm13_lo : v0_198 = a.l1 * 0xfffffffffffff#64 := by rw [hv0_198, hv0_185, ha1_eq]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm14_lo : v0_208 = a.l1 * 0xfffffffffff#64 := by rw [hv0_208, hv0_200, ha1_eq]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have hm23_lo : v0_209 = a.l2 * 0xfffffffffffff#64 := by rw [hv0_209, hv0_201, (shl_mask52 v0_126).1, ← hv0_143, ha2_eq]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm24_lo : v1_2 = a.l2 * 0xfffffffffff#64 := by rw [hv1_2, hv0_218, (shl_mask52 v0_126).2, ← hv0_143, ha2_eq]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have hm33_lo : v1_3 = a.l3 * 0xfffffffffffff#64 := by rw [hv1_3, hv0_205, ha3_eq]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm34_lo : v1_28 = a.l3 * 0xfffffffffff#64 := by rw [hv1_28, hv1_9, ha3_eq]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have hm43_lo : v1_29 = a.l4 * 0xfffffffffffff#64 := by rw [hv1_29, hv1_11, hv0_231, ha4_eq, (shl_trunc32_ushr16 w3).1]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm44_lo : v2_88 = a.l4 * 0xfffffffffff#64 := by rw [hv2_88, hv2_77, hv0_64, ha4_eq, (shl_trunc32_ushr16 w3).2]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have ⟨hp00, b00⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_72) (ha0_eq ▸ hv0_75) hR0; have ⟨hp01, b01⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_73) (ha0_eq ▸ hv0_74) hR1
  have ⟨hp02, b02⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_83) (ha0_eq ▸ hv0_85) hR2; have ⟨hp03, b03⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_76) hm03_lo hR3
  have ⟨hp04, b04⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_160) hm04_lo hR4; have ⟨hp10, b10⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_86) (ha1_eq ▸ hv0_87) hR0
  have ⟨hp11, b11⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_92) (ha1_eq ▸ hv0_88) hR1; have ⟨hp12, b12⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_99) (ha1_eq ▸ hv0_97) hR2
  have ⟨hp13, b13⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_106) hm13_lo hR3; have ⟨hp14, b14⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_161) hm14_lo hR4
  have ⟨hp20, b20⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv1_90) (ha2_eq ▸ hv1_87) hR0; have ⟨hp21, b21⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv0_148) (ha2_eq ▸ hv0_149) hR1
  have ⟨hp22, b22⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv1_102) (ha2_eq ▸ hv1_73) hR2; have ⟨hp23, b23⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv0_167) hm23_lo hR3
  have ⟨hp24, b24⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv0_175) hm24_lo hR4; have ⟨hp30, b30⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv0_152) (ha3_eq ▸ hv0_159) hR0
  have ⟨hp31, b31⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv1_129) (ha3_eq ▸ hv1_146) hR1; have ⟨hp32, b32⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv0_206) (ha3_eq ▸ hv0_196) hR2
  have ⟨hp33, b33⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv0_170) hm33_lo hR3; have ⟨hp34, b34⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv1_4) hm34_lo hR4
  have ⟨hp40, b40⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv1_161) (ha4_eq ▸ hv1_156) hR0; have ⟨hp41, b41⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv2_0) (ha4_eq ▸ hv1_190) hR1
  have ⟨hp42, b42⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv0_225) (ha4_eq ▸ hv0_211) hR2; have ⟨hp43, b43⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv0_171) hm43_lo hR3
  have ⟨hp44, b44⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv2_74) hm44_lo hR4
  -- Pre-sums across diagonals
  have ⟨hs1, bs1⟩ := adc_step_lt hp10 hp01 b10 b01 (by decide) hv0_98 hv0_95
  have ⟨hs2, bs2⟩ := adc_step_lt hp11 hp02 b11 b02 (by decide) hv0_121 hv0_110
  have ⟨hs3a, bs3a⟩ := adc_step_lt hp12 hp03 b12 b03 (by decide) hv0_176 hv0_168
  have ⟨hs3b, bs3b⟩ := adc_step_lt hs3a hp21 bs3a b21 (by decide) hv0_184 hv0_178
  have ⟨hs3, bs3⟩ := adc_step_lt hs3b hp30 bs3b b30 (by decide) hv0_202 hv0_194
  have ⟨hs4, bs4⟩ := adc_step_lt hp13 hp04 b13 b04 (by decide) hv0_207 hv0_203
  have ⟨hs5a, bs5a⟩ := adc_step_lt hp23 hp14 b23 b14 (by decide) hv0_230 hv0_216
  have ⟨hs5, bs5⟩ := adc_step_lt hs5a hp32 bs5a b32 (by decide) hv1_5 hv1_0
  have ⟨hs6a, bs6a⟩ := adc_step_lt hp33 hp24 b33 b24 (by decide) hv1_20 hv1_7
  have ⟨hs6, bs6⟩ := adc_step_lt hs6a hp42 bs6a b42 (by decide) hv1_31 hv1_21
  have ⟨hs7, bs7⟩ := adc_step_lt hp43 hp34 b43 b34 (by decide) hv1_34 hv1_32
  -- Col 0
  have hn0_lt : v0_224.toNat < 2 ^ 52 := by rw [hv0_224]; exact mask52_lt _
  have ⟨hm00, bm00⟩ := pair128_mul_const_lt hn0_lt hv1_23 hv1_10 hL0
  have ⟨hc0, _⟩ := adc_step_lt hm00 hp00 bm00 b00 (by decide) hv1_40 hv1_35
  have ⟨he0, hq0_lt⟩ := mont_div52_col0 hp00 hv0_224 hv0_199 hv1_49 hc0 b00 bm00
  -- Col 1
  have ⟨hm01, bm01⟩ := pair128_mul_const_lt hn0_lt hv1_37 hv1_30 hL1
  have ⟨hc1a, bc1a⟩ := adc_step_lt hs1 hm01 bs1 bm01 (by decide) hv1_74 hv1_58
  have ⟨hc1b, bc1b⟩ := adc_step_lt hc1a (rfl : pair128 0#64 v1_49 = _) bc1a hq0_lt (by decide) hv1_78 hv1_75
  have hn1_lt : v1_84.toNat < 2 ^ 52 := by rw [hv1_84]; exact mask52_lt _
  have ⟨hm10, bm10⟩ := pair128_mul_const_lt hn1_lt hv1_86 hv1_85 hL0
  have ⟨hc1, _⟩ := adc_step_lt hm10 hc1b bm10 bc1b (by decide) hv1_91 hv1_88
  have ⟨he1, hq1_lt⟩ := mont_div52_col hc1b hv1_84 hv1_77 hv1_99 hv1_98 hc1 bc1b bm10
  -- Col 2
  have ⟨hm02, bm02⟩ := pair128_mul_const_lt hn0_lt hv1_82 hv1_80 hL2
  have ⟨hm11, bm11⟩ := pair128_mul_const_lt hn1_lt hv1_100 hv1_94 hL1
  have ⟨hc2a, bc2a⟩ := adc_step_lt hs2 hm02 bs2 bm02 (by decide) hv1_95 hv1_92
  have ⟨hc2b, bc2b⟩ := adc_step_lt hc2a hp20 bc2a b20 (by decide) hv1_101 hv1_96
  have ⟨hc2c, bc2c⟩ := adc_step_lt hc2b hm11 bc2b bm11 (by decide) hv1_118 hv1_104
  have ⟨hc2d, bc2d⟩ := adc_step_lt hc2c (rfl : pair128 v1_99 v1_98 = _) bc2c hq1_lt (by decide) hv1_126 hv1_119
  have hn2_lt : v1_131.toNat < 2 ^ 52 := by rw [hv1_131]; exact mask52_lt _
  have ⟨hm20, bm20⟩ := pair128_mul_const_lt hn2_lt hv1_133 hv1_132 hL0
  have ⟨hc2, _⟩ := adc_step_lt hm20 hc2d bm20 bc2d (by decide) hv1_138 hv1_135
  have ⟨he2, hq2_lt⟩ := mont_div52_col hc2d hv1_131 hv1_125 hv1_140 hv1_139 hc2 bc2d bm20
  -- Col 3
  have ⟨hm12, bm12⟩ := pair128_mul_const_lt hn1_lt hv1_113 hv1_128 hL2
  have ⟨hm21, bm21⟩ := pair128_mul_const_lt hn2_lt hv1_137 hv1_134 hL1
  have ⟨hc3a, bc3a⟩ := adc_step_lt hs3 hm12 bs3 bm12 (by decide) hv1_145 hv1_143
  have ⟨hc3b, bc3b⟩ := adc_step_lt hc3a hm21 bc3a bm21 (by decide) hv1_149 hv1_147
  have ⟨hc3c, bc3c⟩ := adc_step_lt hc3b (rfl : pair128 v1_140 v1_139 = _) bc3b hq2_lt (by decide) hv1_153 hv1_150
  have hn3_lt : v1_158.toNat < 2 ^ 52 := by rw [hv1_158]; exact mask52_lt _
  have ⟨hm30, bm30⟩ := pair128_mul_const_lt hn3_lt hv1_160 hv1_159 hL0
  have ⟨hc3, _⟩ := adc_step_lt hm30 hc3c bm30 bc3c (by decide) hv1_165 hv1_162
  have ⟨he3, hq3_lt⟩ := mont_div52_col hc3c hv1_158 hv1_152 hv1_167 hv1_166 hc3 bc3c bm30
  -- Col 4
  have ⟨hm04, bm04⟩ := pair128_ubfx20_lsl44_lt hv0_224 hv1_171 hv1_168
  have ⟨hm22, bm22⟩ := pair128_mul_const_lt hn2_lt hv1_142 hv1_155 hL2
  have ⟨hm31, bm31⟩ := pair128_mul_const_lt hn3_lt hv1_175 hv1_164 hL1
  have ⟨hc4a, bc4a⟩ := adc_step_lt hs4 hm04 bs4 bm04 (by decide) hv1_172 hv1_169
  have ⟨hc4b, bc4b⟩ := adc_step_lt hc4a hp22 bc4a b22 (by decide) hv1_176 hv1_173
  have ⟨hc4c, bc4c⟩ := adc_step_lt hc4b hp31 bc4b b31 (by decide) hv1_179 hv1_177
  have ⟨hc4d, bc4d⟩ := adc_step_lt hc4c hp40 bc4c b40 (by decide) hv1_184 hv1_180
  have ⟨hc4e, bc4e⟩ := adc_step_lt hc4d hm22 bc4d bm22 (by decide) hv1_187 hv1_185
  have ⟨hc4f, bc4f⟩ := adc_step_lt hc4e hm31 bc4e bm31 (by decide) hv1_191 hv1_188
  have ⟨hc4g, bc4g⟩ := adc_step_lt hc4f (rfl : pair128 v1_167 v1_166 = _) bc4f hq3_lt (by decide) hv1_195 hv1_192
  have hn4_lt : v2_3.toNat < 2 ^ 52 := by rw [hv2_3]; exact mask52_lt _
  have ⟨hm40, bm40⟩ := pair128_mul_const_lt hn4_lt hv2_5 hv2_4 hL0
  have ⟨hc4, _⟩ := adc_step_lt hm40 hc4g bm40 bc4g (by decide) hv2_10 hv2_7
  have ⟨he4, hq4_lt⟩ := mont_div52_col hc4g hv2_3 hv1_194 hv2_16 hv2_15 hc4 bc4g bm40
  -- Col 5
  have ⟨hm14, bm14⟩ := pair128_ubfx20_lsl44_lt hv1_84 hv2_11 hv2_12
  have ⟨hm32, bm32⟩ := pair128_mul_const_lt hn3_lt hv2_1 hv1_183 hL2
  have ⟨hm41, bm41⟩ := pair128_mul_const_lt hn4_lt hv2_9 hv2_6 hL1
  have ⟨hc5a, bc5a⟩ := adc_step_lt hs5 hm14 bs5 bm14 (by decide) hv2_17 hv2_13
  have ⟨hc5b, bc5b⟩ := adc_step_lt hc5a hp41 bc5a b41 (by decide) hv2_21 hv2_18
  have ⟨hc5c, bc5c⟩ := adc_step_lt hc5b hm32 bc5b bm32 (by decide) hv2_24 hv2_22
  have ⟨hc5d, bc5d⟩ := adc_step_lt hc5c hm41 bc5c bm41 (by decide) hv2_28 hv2_25
  have ⟨hc5e, bc5e⟩ := adc_step_lt hc5d (rfl : pair128 v2_16 v2_15 = _) bc5d hq4_lt (by decide) hv2_32 hv2_29
  have ⟨he5, hq5_lt⟩ := split52_col hc5e hv2_41 hv2_37 hv2_36 bc5e
  -- Col 6
  have ⟨hm24, bm24⟩ := pair128_ubfx20_lsl44_lt hv1_131 hv2_31 hv2_33
  have ⟨hm42, bm42⟩ := pair128_mul_const_lt hn4_lt hv2_27 hv2_20 hL2
  have ⟨hc6a, bc6a⟩ := adc_step_lt hs6 hm24 bs6 bm24 (by decide) hv2_38 hv2_34
  have ⟨hc6b, bc6b⟩ := adc_step_lt hc6a hm42 bc6a bm42 (by decide) hv2_48 hv2_42
  have ⟨hc6c, bc6c⟩ := adc_step_lt hc6b (rfl : pair128 v2_37 v2_36 = _) bc6b hq5_lt (by decide) hv2_55 hv2_49
  have ⟨he6, hq6_lt⟩ := split52_col hc6c hv2_69 hv2_66 hv2_65 bc6c
  -- Col 7
  have ⟨hm34, bm34⟩ := pair128_ubfx20_lsl44_lt hv1_158 hv2_56 hv2_57
  have ⟨hc7a, bc7a⟩ := adc_step_lt hs7 hm34 bs7 bm34 (by decide) hv2_64 hv2_58
  have ⟨hc7b, bc7b⟩ := adc_step_lt hc7a (rfl : pair128 v2_66 v2_65 = _) bc7a hq6_lt (by decide) hv2_75 hv2_70
  have ⟨he7, hq7_lt⟩ := split52_col hc7b hv2_99 hv2_103 hv2_100 bc7b
  -- Col 8
  have ⟨hm44, bm44⟩ := pair128_ubfx20_lsl44_lt hv2_3 hv2_96 hv2_93
  have ⟨hc8a, bc8a⟩ := adc_step_cross_lt hp44 hm44 b44 bm44 (by decide) hv2_104 hv2_94
  have ⟨hc8b, bc8b⟩ := adc_step_lt hc8a (rfl : pair128 v2_103 v2_100 = _) bc8a hq7_lt (by decide) hv2_111 hv2_105
  have he8 : v2_113.toNat + v2_116.toNat * 2 ^ 52 =
      a.l4.toNat * scalar52RModL.l4.toNat + v2_3.toNat * 0x100000000000 + pair128 v2_103 v2_100 := by
    rw [pair128_split52_last hv2_113 hv2_116 (Nat.lt_of_lt_of_le (hc8b.symm ▸ bc8b) (by decide)), hc8b]
  -- CIOS modular reduction + `condSubL_spec` + NEON byte-packing
  have hab_lt := mul_lt_pow2_260_edOrderL_of_canonical_right ha_bnd.toLimbs52 scalar52RModL_canonical
  have ⟨hu4_lt, hU_lt, hU_mod⟩ := cios_montgomery_mod_spec (a := a) (b := scalar52RModL)
    (u0 := v2_41) (u1 := v2_69) (u2 := v2_99)
    hn0_lt hn1_lt hn2_lt hn3_lt hn4_lt hab_lt he0 he1
    (by rw [he2]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
    (by rw [he3]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
    (by rw [he4]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
    (by rw [he5]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
    (by rw [he6]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
    he7 he8
  have hu0_lt : v2_41.toNat < 2 ^ 52 := by rw [hv2_41]; exact mask52_lt _
  have hu1_lt : v2_69.toNat < 2 ^ 52 := by rw [hv2_69]; exact mask52_lt _
  have hu2_lt : v2_99.toNat < 2 ^ 52 := by rw [hv2_99]; exact mask52_lt _
  have hu3_lt : v2_113.toNat < 2 ^ 52 := by rw [hv2_113]; exact mask52_lt _
  have hd1 : v2_97 = (v2_69 + v2_67.sshiftRight 63) + 0xfff215d086329a7f#64 := by rw [hv2_97, hv2_73, hv2_72]
  have hd2 : v2_115 = (v2_99 + v2_97.sshiftRight 63) + 0xffffffffffeb2107#64 := by
    rw [hv2_115, hv2_110, hv2_102, hv2_101]; exact d2_sub_norm _
  have hd3 : v2_121 = v2_113 + v2_115.sshiftRight 63 := by rw [hv2_121, hv2_120]
  have hd4 : v2_128 = (v2_116 + v2_121.sshiftRight 63) + 0xfffff00000000000#64 := by rw [hv2_128, hv2_125, hv2_124]
  have hbb_t8 : BitVec.zeroExtend 64 (BitVec.truncate 8 bbRet) = ((v2_128 >>> 63).truncate 8).zeroExtend 64 := by
    rw [hbb, hv2_129, uxtb_uxtb_eq]
  let mask := 0#64 - ((v2_128 >>> 63).truncate 8).zeroExtend 64
  let s0 := v2_83 + (mask &&& 0x2631a5cf5d3ed#64)
  let s1 := (mask &&& 0xdea2f79cd6581#64) + (s0 >>> 52) + v2_108
  let s2 := (v2_123 + (mask &&& 0x14def9#64)) + (s1 >>> 52)
  let s3 := v2_127 + (s2 >>> 52)
  let s4 := (v2_128 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
  let out : Scalar52 := ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
    s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  obtain ⟨hcan, hval_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
    hu0_lt hu1_lt hu2_lt hu3_lt hu4_lt hU_lt
    hv2_67 hd1 hd2 hd3 hd4 hv2_83 hv2_108 hv2_123 hv2_127 rfl rfl rfl rfl rfl rfl (out := out) rfl
  have hout_mod : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * scalar52Val scalar52RModL) % edOrderL := by
    rw [hval_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hU_mod]
  have hout_val : scalar52Val out = leBytesToNat bs % edOrderL := by
    rw [reduce_out_eq_mod hcan hout_mod, hbs_eq, leBytesToNat_leBytes64_x4_eq]
  have hpack : scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (leBytesToNat bs % edOrderL) := by
    rw [← hout_val]; exact scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4
  have hmerge : ∀ (v0 v1 : BitVec 128),
      ptsTo outPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (outPtr + 16#64) .full (Arm64.leBytes128 v1) =
      ptsTo outPtr .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) := fun v0 v1 => by
    rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes128 v0).length = 16 by rfl]
  have hpack_ent : ∀ (v0 v1 : BitVec 128) (R : SepProp),
      (R ⊢ ptsTo inPtr dq bs) →
      Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1 = natToLeBytes 32 (leBytesToNat bs % edOrderL) →
      ptsTo outPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (outPtr + 16#64) .full (Arm64.leBytes128 v1) ∗ R ⊢
      (ptsTo inPtr dq bs ∗ ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))) ∗ emp := by
    intro v0 v1 R hR hv
    rw [← AtomSep.sepConj_assoc, hmerge, hv]
    exact (AtomSep.sepConj_mono_right _ hR).trans (by sep_cancel)
  apply hpack_ent
  · sep_cancel
  rw [← hpack, ← reduce_uzp1_trees_eq_packedList s0 s1 s2 s3 s4]
  simp +zetaDelta +zetaHave only [
    show (!false && (1#4 == 7#4 || 1#4 == 5#4)) = false from rfl,
    show (!false && (3#4 == 7#4 || 3#4 == 5#4)) = false from rfl,
    show (!false && (1#4 == 1#4 || 1#4 == 3#4)) = true from rfl,
    show (!false && (3#4 == 1#4 || 3#4 == 3#4)) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    evalSimdPermuteVal_uzp1_16b, evalSimdPermuteVal_uzp1_8h, evalSimdPermuteVal_uzp1_4s,
    evalDup2d_eq, evalIns2d1_eq, ScalarPackBase.zext128_eq_append,
    ushl_c400, ushl_c410, ushl_c420, ushl_c430, ushl_c440, ushl_c450, ushl_c460,
    ushl_c470, ushl_c480, ushl_c490, ushl_c4a0, ushl_c4b0, ushl_c4c0,
    ubfm64_48_51_eq, hbb_t8, show (52 % 64) = 52 from rfl]

/-- Symbol-addressed `AbiCallOk` contract for `<Scalar>::reduce`. -/
theorem scalar_reduce_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit (pl.symAddr scalarReduceSym)
      (ScalarReduceLoadedCtx pl)
      (scalarReduceSpec outPtr inPtr dq bs) := by
  rw [hpl.sym_reduce]
  exact scalar_reduce_atom_ok onExit pl outPtr inPtr dq bs hpl

/-- Atom-addressed `AbiCallOk` contract for `<Scalar>::from_bytes_mod_order` (`mov x1, x0; mov x0, x8; b Scalar::reduce`). -/
theorem scalar_from_bytes_mod_order_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id)
      (ScalarReduceLoadedCtx pl) (scalarFromBytesModOrderSpec inPtr sretPtr dq bs) := by
  let r : RelocSite :=
    { offset := 8, kind := .jump26, addend := 0,
      target := .atom rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id 0 }
  have hrel : relocSiteAt
      rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.relocs 8 = some r := rfl
  have hcall : AbiCallOk onExit
      (pl.callTarget rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id 8 r.target)
      (ScalarReduceLoadedCtx pl) (scalarReduceSpec sretPtr inPtr dq bs) := by
    unfold LinkPlacement.callTarget LinkPlacement.targetBase; rw [hpl.ven_from_bytes_mod_order]
    dsimp only [r]; rw [BitVec.add_zero]; exact scalar_reduce_atom_ok onExit pl sretPtr inPtr dq bs hpl
  have hcode : ScalarReduceLoadedCtx pl ⊢
      CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl := by
    dsimp only [ScalarReduceLoadedCtx]; sep_frame
  intro rb0 cap hsp hcap; dsimp only [scalarFromBytesModOrderSpec]
  sym_open_inv as ⟨hx0, hx8, hlen, hin_bnd, hsret_bnd⟩
  have hdup : ScalarReduceLoadedCtx pl ⊢ ScalarReduceLoadedCtx pl ∗
      CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup (ScalarReduceLoadedCtx pl))) (AtomSep.sepConj_mono_right _ hcode)
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ hdup) ?_
  rcases rb0 with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, rpstate, rfpsr,
    ⟨rv0, rv1, rv2, rv3, rv4, rv5, rv6, rv7, rv8, rv9, rv10, rv11, rv12, rv13, rv14, rv15,
     rv16, rv17, rv18, rv19, rv20, rv21, rv22, rv23, rv24, rv25, rv26, rv27, rv28, rv29, rv30, rv31⟩⟩
  dsimp only at hx0 hx8 hsp; subst rx0 rx8; sym_block to 0x8
  generalize hrb1 : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb1
  have hrb1_x0 : rb1.x0 = sretPtr := by rw [← hrb1]
  have hrb1_x1 : rb1.x1 = inPtr := by rw [← hrb1]
  have hrb1_sp : rb1.sp = rsp := by rw [← hrb1]
  have hpre :
      (ScalarReduceLoadedCtx pl ∗ regsOwn rb1 ∗
        CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl ∗
        StackBelow rsp cap ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32) ⊢
      (ScalarReduceLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
        (scalarReduceSpec sretPtr inPtr dq bs).pre rb1 ∗
        CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl) := by
    rw [hrb1_sp]; dsimp only [scalarReduceSpec]
    have hpure : (ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32) ⊢
        (⌜rb1.x0 = sretPtr ∧ rb1.x1 = inPtr ∧ bs.length = 32 ∧
            inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32) :=
      AtomSep.pure_sepConj_intro_left ⟨hrb1_x0, hrb1_x1, hlen, hin_bnd, hsret_bnd⟩ Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢ ScalarReduceLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow rsp cap ∗
      (ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32) ∗
      CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl) ?_
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hpure)))
  refine Reaches.mono_pre hpre ?_
  have hx30_eq : rb1.x30 = rx30 := by rw [← hrb1]
  have hcs0 : CalleeSavedPreserved
      (MachineRegs.mk inPtr rx1 rx2 rx3 rx4 rx5 rx6 rx7 sretPtr rx9 rx10 rx11 rx12 rx13
        rx14 rx15 rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp rpstate rfpsr
        ⟨rv0, rv1, rv2, rv3, rv4, rv5, rv6, rv7, rv8, rv9, rv10, rv11, rv12, rv13, rv14, rv15,
         rv16, rv17, rv18, rv19, rv20, rv21, rv22, rv23, rv24, rv25, rv26, rv27, rv28, rv29, rv30, rv31⟩) rb1 := by
    rw [← hrb1]; constructor <;> rfl
  have hsp1 : rb1.sp.toNat % 16 = 0 := by rw [hrb1_sp]; exact hsp
  exact step_atom_tail_jump26_conseq (off := 8) (r := r)
    hcode hrel rfl rfl rfl (by decide) (by decide) hx30_eq hcs0 hsp1 hcap hcall
    (fun _ _ => by rw [hrb1_sp]; dsimp only [scalarReduceSpec]; sep_cancel)

/-- Symbol-addressed `AbiCallOk` contract for `<Scalar>::from_bytes_mod_order`. -/
theorem scalar_from_bytes_mod_order_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym)
      (ScalarReduceLoadedCtx pl)
      (scalarFromBytesModOrderSpec inPtr sretPtr dq bs) := by
  rw [hpl.sym_from_bytes_mod_order]
  exact scalar_from_bytes_mod_order_atom_ok onExit pl inPtr sretPtr dq bs hpl

/-- Generic postcondition weakening from `scalarFromBytesModOrderSpec ... .full` to
    `scalarFromBytesModOrderUninitSpec` via `AtomSep.stackFrame_ptsTo_to_uninit_len`. -/
theorem scalar_from_bytes_mod_order_uninit_of_ok {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    (stackNeed : Nat) (inPtr sretPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) (hstack : 192 ≤ stackNeed := by decide)
    (hok : AbiCallOk onExit entry ctx (scalarFromBytesModOrderSpec inPtr sretPtr .full bs)) :
    AbiCallOk onExit entry ctx (scalarFromBytesModOrderUninitSpec stackNeed inPtr sretPtr bs) := by
  intro rb cap hsp hle
  dsimp only [scalarFromBytesModOrderUninitSpec]
  sym_open_inv as ⟨hx0, hx8, hin_bnd, hsret_bnd⟩
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo inPtr .full bs ∗ ptsToUninit sretPtr 32) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (scalarFromBytesModOrderSpec inPtr sretPtr .full bs).pre rb) := by
    dsimp only [scalarFromBytesModOrderSpec]
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
    exact AtomSep.pure_sepConj_intro_left ⟨hx0, hx8, hlen, hin_bnd, hsret_bnd⟩ Entails.rfl
  apply Reaches.bupd_post
  refine Reaches.mono_pre hpre (Reaches.mono_post ?_ (hok rb cap hsp (Nat.le_trans hstack hle)))
  intro pc'
  dsimp only [scalarFromBytesModOrderSpec]
  have huninit : ptsTo inPtr .full bs ⊢ |==> ptsToUninit inPtr 32 :=
    stackFrame_ptsTo_to_uninit_len hlen
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_sepExists _))
  refine sepExists_mono fun rb' => ?_
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
  exact sepConj_mono_right _ (Entails.trans (AtomSep.sepConj_mono_left _ huninit) (AtomSep.bupd_frame_r _ _))

/-- Direct symbol-addressed `scalarModCallSpec`-compatible contract for `<Scalar>::from_bytes_mod_order`. -/
theorem scalar_from_bytes_mod_order_uninit_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stackNeed : Nat) (inPtr sretPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) (hstack : 192 ≤ stackNeed := by decide)
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym)
      (ScalarReduceLoadedCtx pl)
      (scalarFromBytesModOrderUninitSpec stackNeed inPtr sretPtr bs) :=
  scalar_from_bytes_mod_order_uninit_of_ok stackNeed inPtr sretPtr bs hlen hstack
    (scalar_from_bytes_mod_order_sym_ok onExit pl inPtr sretPtr .full bs hpl)

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce
