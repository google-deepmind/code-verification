/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import GeneratedLean.VDec.C25519V5ScalarReduceDecomp
import GeneratedLean.VDec.C25519V5ScalarFromBytesModOrderDecomp

/-!
# Verification of `Scalar::reduce` & `Scalar::from_bytes_mod_order` (`ScalarReduce`)

Proves `0-sorry` `AbiCallOk` and symbol-addressed contracts for
`<curve25519_dalek::scalar::Scalar>::reduce` (`435` instructions) and
`<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order` (`3`-instruction tail-call wrapper)
via ProofLib V5 (`MidProg`), plus `scalar_from_bytes_mod_order_uninit_ok` matching
`Protocol.DefsSpecsCrypto.scalarModCallSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  CalleeSavedPreserved regsOwn StackBelow ptsTo ptsToUninit ptsToU128 emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right sepExists_mono
  bupd_frame_l bupd_sepExists stackFrame_ptsTo_to_uninit_len)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId Val Op Term evalBinOp evalOvfPred evalAdc wpOps wpBlockTerm envGetList)
open ProofLib.Core.V5 (wpProgCall)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64AtomCalleeDesc Arm64DataRefDesc
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith)
open ProofLib.Arm64.V5 (Arm64ExtCallee abiCallOk_of_midFn_ext_sret_first
  arm64ProgLinked_midFn_ext abiCallOk_of_wpProgCall_gpr aapcs64GprVals matchGprList)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val Scalar52Bounded Scalar52Canonical
  scalar52RModL scalar52RModL_canonical rInvModL_spec pow2_260_mod_L
  mul_lt_pow2_260_edOrderL_of_canonical_right
  pair128 mask52_lt pair128_ubfx20_lsl44_lt
  mont_div52_col mont_div52_col0 split52_col pair128_split52_last
  cios_montgomery_mod_spec condSubL_spec montgomery_out_eq_mod uxtb_uxtb_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  ro_u128 exists_u64x4_of_len32 wideLoW64 wideLoW64_zero_l4 wideLoW64_zero_bounded
  leBytesToNat_leBytes64_x4_eq wide_uzp1_trees_eq_packedList
  scalar52PackedList scalar52PackedList_unmasked_eq_natToLeBytes32
  lsl52_sub_eq_mul_mask52 lsl44_sub_eq_mul_mask44
  dup2d_eq_append symUshlOp
  ushl2d_sym_4_0 ushl2d_sym_0_44 ushl2d_sym_16_8 ushl2d_sym_36_28
  ushl2d_sym_20_12 ushl2d_sym_24_16 ushl2d_sym_8_0 ushl2d_sym_40_32
  ushl2d_sym_0_40 ushl2d_sym_32_24 ushl2d_sym_28_20 ushl2d_sym_12_4 ushl2d_sym_44_36)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom
  cst16_off400Atom cst16_off410Atom cst16_off420Atom cst16_off430Atom
  cst16_off440Atom cst16_off450Atom cst16_off460Atom cst16_off470Atom
  cst16_off480Atom cst16_off490Atom cst16_off4a0Atom cst16_off4b0Atom
  cst16_off4c0Atom)
open GeneratedLean.VDec.C25519V5ScalarReduceDecomp (
  c25519ScalarReduce_cc c25519ScalarReduce_ccTable c25519ScalarReduce_hints c25519ScalarReduce_l1
  c25519ScalarReduce_atom_ok c25519ScalarReduce_no_tpidr)
open GeneratedLean.VDec.C25519V5ScalarFromBytesModOrderDecomp (
  c25519ScalarFromBytesModOrder_cc c25519ScalarFromBytesModOrder_ccTable
  c25519ScalarFromBytesModOrder_hints c25519ScalarFromBytesModOrder_l1
  c25519ScalarFromBytesModOrder_atom_ok c25519ScalarFromBytesModOrder_no_tpidr)
open scoped LibsignalBinary.Proofs.Common.FastSep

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
  unfold ScalarReduceLoadedCtx; infer_instance

/-- AAPCS64 contract for `<Scalar>::reduce(out_x0, in_x1)`. -/
@[expose] def scalarReduceSpec (outPtr inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr ∧ bs.length = 32 ∧
      inPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq bs ∗ ptsToUninit outPtr 32
  post := fun _ _ =>
    ptsTo inPtr dq bs ∗ ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

/-- AAPCS64 `x8`-sret contract for `<Scalar>::from_bytes_mod_order(in_x0, sret_x8)`. -/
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

/-! ## 2. Local `.rodata`, Byte-Unpacking, & Post-Reduction Helpers -/

private theorem reduce_out_eq_mod {a out : Scalar52} (hcan : Scalar52Canonical out)
    (hmod : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val a * scalar52Val scalar52RModL) % edOrderL) :
    scalar52Val out = scalar52Val a % edOrderL := by
  have hmod' : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * pow2_260) % edOrderL := by
    rw [hmod, ← pow2_260_mod_L, Nat.mul_mod_mod]
  obtain ⟨hrinv, _⟩ := montgomery_out_eq_mod hcan hmod'
  rw [hrinv, Nat.mul_assoc, ← Nat.mul_mod_mod (scalar52Val a), rInvModL_spec, Nat.mul_one]

private abbrev redAtom :=
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
private abbrev fromBytesAtom :=
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom
private abbrev bbAtom :=
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom

private def reduceRoSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 1  => pl.atomAddr cst16_off400Atom.id
  | 2  => pl.atomAddr cst16_off410Atom.id
  | 3  => pl.atomAddr cst16_off420Atom.id
  | 4  => pl.atomAddr cst16_off430Atom.id
  | 5  => pl.atomAddr cst16_off440Atom.id
  | 6  => pl.atomAddr cst16_off490Atom.id
  | 7  => pl.atomAddr cst16_off450Atom.id
  | 8  => pl.atomAddr cst16_off460Atom.id
  | 9  => pl.atomAddr cst16_off480Atom.id
  | 10 => pl.atomAddr cst16_off470Atom.id
  | 11 => pl.atomAddr cst16_off4a0Atom.id
  | 12 => pl.atomAddr cst16_off4b0Atom.id
  | 13 => pl.atomAddr cst16_off4c0Atom.id
  | _  => 0#64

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

private theorem extr52_eq_or (hi lo : BitVec 64) :
    (lo >>> 52) ||| (hi <<< 12) = ((hi ++ lo : BitVec 128) >>> 52).truncate 64 := by
  bv_bits

private theorem v5_pair128_mul_const_lt {hi lo x c : BitVec 64} {cN : Nat}
    (hx : x.toNat < 2 ^ 52)
    (hhi : hi = evalBinOp .mulhU .w64 x c) (hlo : lo = x * c)
    (hc : c.toNat = cN := by decide +kernel) (hcLt : cN < 2 ^ 52 := by decide +kernel) :
    pair128 hi lo = x.toNat * cN ∧ x.toNat * cN < 2 ^ 104 := by
  subst hc
  have hprod : x.toNat * c.toNat < 2 ^ 104 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx hcLt) (by decide +kernel)
  have hdiv : (x.toNat * c.toNat) / 2 ^ 64 < 2 ^ 64 := by omega
  refine ⟨?_, hprod⟩
  rw [hhi, hlo]
  dsimp only [pair128, evalBinOp]
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mod_eq_of_lt hdiv]
  have := Nat.div_add_mod (x.toNat * c.toNat) (2 ^ 64)
  omega

private theorem v5_adc_nat {P hi1 lo1 hi2 lo2 : Nat}
    (hlo1 : lo1 < P) (hlo2 : lo2 < P) (h1P : 1 < P)
    (hsum : hi1 * P + lo1 + (hi2 * P + lo2) < P * P) :
    (if P ≤ lo1 + lo2 then ((hi1 + hi2) % P + 1 % P) % P else ((hi1 + hi2) % P + 0 % P) % P) * P +
      (lo1 + lo2) % P =
    (hi1 * P + lo1) + (hi2 * P + lo2) := by
  by_cases hc : P ≤ lo1 + lo2
  · simp only [hc, ↓reduceIte]
    have hcarry : hi1 + hi2 + 1 < P := by
      have hm : (hi1 + hi2 + 1) * P ≤ hi1 * P + lo1 + (hi2 * P + lo2) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm hsum)
    rw [Nat.mod_eq_of_lt h1P, Nat.mod_eq_of_lt (by omega : hi1 + hi2 < P),
      Nat.mod_eq_of_lt hcarry, Nat.mod_eq_sub_mod hc,
      Nat.mod_eq_of_lt (by omega : lo1 + lo2 - P < P),
      Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  · simp only [hc, ↓reduceIte]
    have hcarry : hi1 + hi2 < P := by
      have hm : (hi1 + hi2) * P ≤ hi1 * P + lo1 + (hi2 * P + lo2) := by
        rw [Nat.add_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm hsum)
    rw [Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hcarry, Nat.mod_eq_of_lt hcarry,
      Nat.mod_eq_of_lt (by omega : lo1 + lo2 < P), Nat.add_mul]
    omega

private theorem v5_adc_step_lt {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B M1 M2 : Nat}
    (h1 : pair128 hi1 lo1 = A) (h2 : pair128 hi2 lo2 = B)
    (hb1 : A < M1) (hb2 : B < M2) (hm : M1 + M2 ≤ 2 ^ 128 := by decide +kernel)
    (hhi : hi = evalAdc .w64 hi1 hi2 (evalOvfPred .addU .w64 lo1 lo2))
    (hlo : lo = lo1 + lo2) :
    pair128 hi lo = A + B ∧ A + B < M1 + M2 := by
  have hAB : A + B < M1 + M2 := Nat.add_lt_add hb1 hb2
  have hsum : pair128 hi1 lo1 + pair128 hi2 lo2 < 2 ^ 64 * 2 ^ 64 := by
    rw [h1, h2]; exact Nat.lt_of_lt_of_le hAB hm
  refine ⟨?_, hAB⟩
  rw [hhi, hlo, ← h1, ← h2]
  dsimp only [pair128, evalAdc, evalOvfPred, ProofLib.V4.W.bits] at hsum ⊢
  have hres := v5_adc_nat lo1.isLt lo2.isLt (by decide) hsum
  by_cases hc : 2 ^ 64 ≤ lo1.toNat + lo2.toNat
  · simp only [hc, decide_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat] at hres ⊢
    exact hres
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat] at hres ⊢
    exact hres

private theorem v5_adc_step_cross_lt {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B M1 M2 : Nat}
    (h1 : pair128 hi2 lo1 = A) (h2 : pair128 hi1 lo2 = B)
    (hb1 : A < M1) (hb2 : B < M2) (hm : M1 + M2 ≤ 2 ^ 128 := by decide +kernel)
    (hhi : hi = evalAdc .w64 hi1 hi2 (evalOvfPred .addU .w64 lo1 lo2))
    (hlo : lo = lo1 + lo2) :
    pair128 hi lo = A + B ∧ A + B < M1 + M2 := by
  have hswap : pair128 hi1 lo1 + pair128 hi2 lo2 = A + B := by
    rw [← h1, ← h2]; dsimp only [pair128]; omega
  have ⟨heq, _⟩ := v5_adc_step_lt (A := pair128 hi1 lo1) (B := pair128 hi2 lo2) rfl rfl
    (M1 := pair128 hi1 lo1 + 1) (M2 := pair128 hi2 lo2 + 1) (by omega) (by omega) (hm := by omega) hhi hlo
  exact ⟨by omega, by omega⟩

private theorem v5_cinc_step_lt {hi lo hi1 lo1 c : BitVec 64} {A C M1 M2 : Nat}
    (h1 : pair128 hi1 lo1 = A) (hc : c.toNat = C)
    (hb1 : A < M1) (hb2 : C < M2) (hm : M1 + M2 ≤ 2 ^ 128 := by decide +kernel)
    (hhi : hi = if !evalOvfPred .addU .w64 lo1 c then hi1 else hi1 + 1#64)
    (hlo : lo = lo1 + c) :
    pair128 hi lo = A + C ∧ A + C < M1 + M2 := by
  have h2 : pair128 0#64 c = C := by dsimp only [pair128]; rw [BitVec.toNat_ofNat]; omega
  refine v5_adc_step_lt h1 h2 hb1 hb2 hm ?_ hlo
  rw [hhi]; dsimp only [evalAdc, evalOvfPred, ProofLib.V4.W.bits]
  by_cases h : 2 ^ 64 ≤ lo1.toNat + c.toNat
  · simp only [h, decide_true, Bool.not_true, ↓reduceIte, BitVec.add_zero]; rfl
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte, BitVec.add_zero]; exact (BitVec.add_zero hi1).symm

private theorem v5_mont_div52_col0 {hi0 lo0 hiS loS qlo n w : BitVec 64} {A M1 M2 : Nat}
    (hA : pair128 hi0 lo0 = A) (hn : n = w &&& 0x000f_ffff_ffff_ffff#64)
    (hw : w = lo0 * 0x51da312547e1b#64) (hqlo : qlo = (loS >>> 52) ||| (hiS <<< 12))
    (hS : pair128 hiS loS = n.toNat * 0x2631a5cf5d3ed + A)
    (hb1 : A < M1) (hb2 : n.toNat * 0x2631a5cf5d3ed < M2) (hm : M1 + M2 ≤ 2 ^ 108 := by decide +kernel) :
    pair128 0#64 qlo * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ pair128 0#64 qlo < 2 ^ 56 :=
  mont_div52_col0 hA hn hw (hqlo.trans (extr52_eq_or hiS loS)) hS hb1 hb2 hm

private theorem v5_mont_div52_col {hi0 lo0 hiS loS qhi qlo n w : BitVec 64} {A M1 M2 : Nat}
    (hA : pair128 hi0 lo0 = A) (hn : n = w &&& 0x000f_ffff_ffff_ffff#64)
    (hw : w = lo0 * 0x51da312547e1b#64) (hqhi : qhi = hiS >>> 52)
    (hqlo : qlo = (loS >>> 52) ||| (hiS <<< 12))
    (hS : pair128 hiS loS = n.toNat * 0x2631a5cf5d3ed + A)
    (hb1 : A < M1) (hb2 : n.toNat * 0x2631a5cf5d3ed < M2) (hm : M1 + M2 ≤ 2 ^ 108 := by decide +kernel) :
    pair128 qhi qlo * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ pair128 qhi qlo < 2 ^ 56 :=
  mont_div52_col hA hn hw hqhi (hqlo.trans (extr52_eq_or hiS loS)) hS hb1 hb2 hm

private theorem v5_split52_col {hi lo u qhi qlo : BitVec 64} {A M : Nat}
    (hA : pair128 hi lo = A) (hu : u = lo &&& 0x000f_ffff_ffff_ffff#64)
    (hqhi : qhi = hi >>> 52) (hqlo : qlo = (lo >>> 52) ||| (hi <<< 12))
    (hb : A < M) (hm : M ≤ 2 ^ 108 := by decide +kernel) :
    u.toNat + pair128 qhi qlo * 2 ^ 52 = A ∧ pair128 qhi qlo < 2 ^ 56 :=
  split52_col hA hu hqhi (hqlo.trans (extr52_eq_or hi lo)) hb hm

private theorem v5_pair128_split52_last {hi lo u3 u4 : BitVec 64}
    (hu3 : u3 = lo &&& 0x000f_ffff_ffff_ffff#64)
    (hu4 : u4 = (lo >>> 52) ||| (hi <<< 12))
    (hbnd : pair128 hi lo < 2 ^ 116) :
    u3.toNat + u4.toNat * 2 ^ 52 = pair128 hi lo :=
  pair128_split52_last hu3 (hu4.trans (extr52_eq_or hi lo)) hbnd

private def inBytesSplit (p : BitVec 64) (dq : Dfrac) (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  ptsTo p dq (Arm64.leBytes32 (w0.truncate 32)) ∗
  ptsTo (p + 4#64) dq [BitVec.extractLsb' 32 8 w0] ∗
  ptsTo (p + 5#64) dq [BitVec.extractLsb' 40 8 w0] ∗
  ptsTo (p + 6#64) dq [BitVec.extractLsb' 48 8 w0] ∗
  ptsTo (p + 7#64) dq [BitVec.extractLsb' 56 8 w0] ∗
  ptsTo (p + 8#64) dq (Arm64.leBytes32 (w1.truncate 32)) ∗
  ptsTo (p + 12#64) dq [BitVec.extractLsb' 32 8 w1] ∗
  ptsTo (p + 13#64) dq [BitVec.extractLsb' 40 8 w1] ∗
  ptsTo (p + 14#64) dq [BitVec.extractLsb' 48 8 w1] ∗
  ptsTo (p + 15#64) dq [BitVec.extractLsb' 56 8 w1] ∗
  ptsTo (p + 16#64) dq (Arm64.leBytes32 (w2.truncate 32)) ∗
  ptsTo (p + 20#64) dq (Arm64.leBytes32 ((w2 >>> 32).truncate 32)) ∗
  ptsTo (p + 24#64) dq (Arm64.leBytes16 (w3.truncate 16)) ∗
  ptsTo (p + 26#64) dq (Arm64.leBytes32 ((w3 >>> 16).truncate 32)) ∗
  ptsTo (p + 30#64) dq [BitVec.extractLsb' 48 8 w3] ∗
  ptsTo (p + 31#64) dq [BitVec.extractLsb' 56 8 w3]

private theorem leBytes64_split_4_1x4 (w : BitVec 64) :
    Arm64.leBytes64 w =
      Arm64.leBytes32 (w.truncate 32) ++
      ([BitVec.extractLsb' 32 8 w] ++ ([BitVec.extractLsb' 40 8 w] ++
       ([BitVec.extractLsb' 48 8 w] ++ [BitVec.extractLsb' 56 8 w]))) := by
  dsimp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  exact ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩

private theorem leBytes64_split_4_4 (w : BitVec 64) :
    Arm64.leBytes64 w =
      Arm64.leBytes32 (w.truncate 32) ++ Arm64.leBytes32 ((w >>> 32).truncate 32) := by
  dsimp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  exact ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩

private theorem leBytes64_split_2_4_1x2 (w : BitVec 64) :
    Arm64.leBytes64 w =
      Arm64.leBytes16 (w.truncate 16) ++
      (Arm64.leBytes32 ((w >>> 16).truncate 32) ++
       ([BitVec.extractLsb' 48 8 w] ++ [BitVec.extractLsb' 56 8 w])) := by
  dsimp only [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  exact ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩

private theorem ptsTo_inBytes_eq {p : BitVec 64} {dq : Dfrac} (w0 w1 w2 w3 : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))) =
      inBytesSplit p dq w0 w1 w2 w3 := by
  dsimp only [inBytesSplit]
  rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes64 w0).length = 8 by rfl]
  rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes64 w1).length = 8 by rfl]
  rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes64 w2).length = 8 by rfl]
  rw [leBytes64_split_4_1x4 w0, leBytes64_split_4_1x4 w1,
      leBytes64_split_4_4 w2, leBytes64_split_2_4_1x2 w3]
  repeat rw [AtomSep.ptsTo_append (by simp)]
  simp only [show ∀ x, (Arm64.leBytes32 x).length = 4 from fun _ => rfl,
    show ∀ x, (Arm64.leBytes16 x).length = 2 from fun _ => rfl,
    List.length_singleton, BitVec.add_assoc,
    show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 1#64 = 7#64 from rfl, show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl,
    show (12#64 : BitVec 64) + 1#64 = 13#64 from rfl, show (13#64 : BitVec 64) + 1#64 = 14#64 from rfl,
    show (14#64 : BitVec 64) + 1#64 = 15#64 from rfl, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 4#64 = 20#64 from rfl, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 2#64 = 26#64 from rfl, show (26#64 : BitVec 64) + 4#64 = 30#64 from rfl,
    show (30#64 : BitVec 64) + 1#64 = 31#64 from rfl, AtomSep.sepConj_assoc]

private theorem red_limbs_eq (w0 w1 w2 w3 : BitVec 64) :
    let z8 (b : BitVec 8) : BitVec 64 := b.zeroExtend 64
    let lo0 := (w0.truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 32 8 w0) <<< 32 |||
      z8 (BitVec.extractLsb' 40 8 w0) <<< 40 ||| z8 (BitVec.extractLsb' 48 8 w0) <<< 48
    (lo0 &&& 0xfffffffffffff#64 = (wideLoW64 w0 w1 w2 w3 0#64).l0) ∧
    (((lo0 ||| z8 (BitVec.extractLsb' 56 8 w0) <<< 56) >>> 52) |||
      (((w1.truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 32 8 w1) <<< 32) <<< 12) =
      (wideLoW64 w0 w1 w2 w3 0#64).l1) ∧
    ((((z8 (BitVec.extractLsb' 40 8 w1) <<< 40 ||| z8 (BitVec.extractLsb' 48 8 w1) <<< 48 |||
        z8 (BitVec.extractLsb' 56 8 w1) <<< 56) >>> 40) |||
      ((w2.truncate 32).zeroExtend 64 <<< 24)) &&& 0xfffffffffffff#64 =
      (wideLoW64 w0 w1 w2 w3 0#64).l2) ∧
    (((((w2.truncate 32).zeroExtend 64 ||| ((w2 >>> 32).truncate 32).zeroExtend 64 <<< 32) >>> 28) |||
      ((w3.truncate 16).zeroExtend 64 <<< 36)) =
      (wideLoW64 w0 w1 w2 w3 0#64).l3) ∧
    ((((w3 >>> 16).truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 48 8 w3) <<< 32 |||
      z8 (BitVec.extractLsb' 56 8 w3) <<< 40) = (wideLoW64 w0 w1 w2 w3 0#64).l4) := by
  intro z8 lo0
  have hw0 : lo0 ||| z8 (BitVec.extractLsb' 56 8 w0) <<< 56 = w0 := by dsimp only [lo0, z8]; bv_bits
  have hw1_40 : (w1.truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 32 8 w1) <<< 32 =
      w1 &&& 0xffffffffff#64 := by dsimp only [z8]; bv_bits
  have hw1_hi : z8 (BitVec.extractLsb' 40 8 w1) <<< 40 ||| z8 (BitVec.extractLsb' 48 8 w1) <<< 48 |||
      z8 (BitVec.extractLsb' 56 8 w1) <<< 56 = w1 &&& 0xffffff0000000000#64 := by dsimp only [z8]; bv_bits
  have hw2 : (w2.truncate 32).zeroExtend 64 ||| ((w2 >>> 32).truncate 32).zeroExtend 64 <<< 32 = w2 := by bv_bits
  rw [wideLoW64_zero_l4]; dsimp only [wideLoW64]
  refine ⟨by dsimp only [lo0, z8]; bv_bits, ?_, ?_, ?_, by dsimp only [z8]; bv_bits⟩
  · rw [hw0, hw1_40]; bv_bits
  · rw [hw1_hi]; bv_bits
  · rw [hw2]; bv_bits

private theorem shl_trunc32_mask52 (w : BitVec 64) :
    ((w.truncate 32).zeroExtend 64 <<< 52 = (w &&& 0xfffffffffffff#64) <<< 52) ∧
    ((w.truncate 32).zeroExtend 64 <<< 44 = (w &&& 0xfffffffffffff#64) <<< 44) := ⟨by bv_bits, by bv_bits⟩

private theorem shl_mask52 (x : BitVec 64) :
    (x <<< 52 = (x &&& 0xfffffffffffff#64) <<< 52) ∧
    (x <<< 44 = (x &&& 0xfffffffffffff#64) <<< 44) := ⟨by bv_bits, by bv_bits⟩

private theorem shl_trunc32_ushr16 (w : BitVec 64) :
    (((w >>> 16).truncate 32).zeroExtend 64 <<< 52 = (w >>> 16) <<< 52) ∧
    (((w >>> 16).truncate 32).zeroExtend 64 <<< 44 = (w >>> 16) <<< 44) := ⟨by bv_bits, by bv_bits⟩

private theorem pack_pair128_ent {outPtr inPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {v0 v1 : BitVec 128} {R : SepProp}
    (hR : R ⊢ ptsTo inPtr dq bs)
    (hv : Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1 = natToLeBytes 32 (leBytesToNat bs % edOrderL)) :
    ptsTo outPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (outPtr + 16#64) .full (Arm64.leBytes128 v1) ∗ R ⊢
      (ptsTo inPtr dq bs ∗ ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))) ∗ emp := by
  have hmerge : ptsTo outPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (outPtr + 16#64) .full (Arm64.leBytes128 v1) =
      ptsTo outPtr .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) := by
    rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes128 v0).length = 16 by rfl]
  rw [← AtomSep.sepConj_assoc, hmerge, hv]
  exact (sepConj_mono_right _ hR).trans (by sep_cancel)

@[local prog_isa_raw 5249] private theorem wpOps_isaRaw_dup2d {A : ProofLib.V4.V4Arch SepProp}
    [ProofLib.Arm64.V5.HasArm64Raw A] {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp} {xn : BitVec 64}
    (hIns : ProofLib.V4.envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (xn ++ xn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 5249 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (by decide +kernel) (by decide +kernel)
    rfl hIns ?_ hCont
  have hkey : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 5249 = some (.insDup true false 8#5 1#4) := by
    decide +kernel
  have hkind : ProofLib.Arm64.V4.simdInsDupKind? true false 8#5 1#4 = some .dupGpr := by
    decide +kernel
  have hesz : ProofLib.Arm64.V4.simdInsDupEsize 8#5 = 64 := by decide +kernel
  dsimp only [ProofLib.Arm64.V4.arm64RawSimdEval]
  rw [hkey]; dsimp only; rw [hkind, hesz, dup2d_eq_append]

@[local prog_isa_raw 5507] private theorem wpOps_isaRaw_ins2d_1 {A : ProofLib.V4.V4Arch SepProp}
    [ProofLib.Arm64.V5.HasArm64Raw A] {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp} {vd : BitVec 128} {xn : BitVec 64}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vd, .int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (xn ++ vd.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 5507 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (by decide +kernel) (by decide +kernel)
    rfl hIns ?_ hCont
  have hkey : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 5507 = some (.insDup true false 24#5 3#4) := by
    decide +kernel
  have hkind : ProofLib.Arm64.V4.simdInsDupKind? true false 24#5 3#4 = some .insGpr := by
    decide +kernel
  have hesz : ProofLib.Arm64.V4.simdInsDupEsize 24#5 = 64 := by decide +kernel
  have hidx : ProofLib.Arm64.V4.simdInsDupDstIdx 24#5 = 1 := by decide +kernel
  dsimp only [ProofLib.Arm64.V4.arm64RawSimdEval]
  rw [hkey]; dsimp only; rw [hkind, hesz, hidx]
  have hmask : (1#128 <<< 64) - 1#128 = 0xffffffffffffffff#128 := by decide +kernel
  have hbv : (vd &&& ~~~((0xffffffffffffffff#128 : BitVec 128) <<< (1 * 64))) |||
      ((xn.zeroExtend 128 &&& 0xffffffffffffffff#128) <<< (1 * 64)) = xn ++ vd.truncate 64 := by
    bv_bits
  rw [hmask, hbv]

@[local prog_isa_raw 1000] private theorem wpOps_isaRaw_ushl2d {A : ProofLib.V4.V4Arch SepProp}
    [ProofLib.Arm64.V5.HasArm64Raw A] {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp} {vn vm : BitVec 128}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (Arm64.zipSimdLanes true 64 vn vm symUshlOp) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 1000 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (by decide +kernel) (by decide +kernel)
    rfl hIns ?_ hCont
  have hkey : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 1000 = some (.threeSame true true 3#2 8#5) := by
    decide +kernel
  have hv : ProofLib.Arm64.V4.simdThreeSameValid true true 3#2 8#5 = true := by decide +kernel
  have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd true 3#2 8#5 = false := by decide +kernel
  dsimp only [ProofLib.Arm64.V4.arm64RawSimdEval]
  rw [hkey]; dsimp only; rw [hv, hr]
  dsimp only [ProofLib.Arm64.V4.evalSimdThreeSameVal]
  rfl

private theorem trunc64_append64 (hi lo : BitVec 64) : (hi ++ lo).truncate 64 = lo := by bv_bits
private theorem trunc64_zext128 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by bv_bits

private theorem redAtom_veneers (pl : LinkPlacement) (hpl : ScalarReducePlacement pl) :
    ScalarReduceLoadedCtx pl ⊢ AtomVeneersLoaded redAtom pl := by
  refine (by sep_cancel : ScalarReduceLoadedCtx pl ⊢ emp).trans (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
  have hall : (redAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || r.offset == 0x554) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h1 | h2
    · simp [h1]
    · simp [h2]
  simp only [hk, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  rw [h]; exact hpl.ven_reduce

private theorem fromBytesAtom_veneers (pl : LinkPlacement) (hpl : ScalarReducePlacement pl) :
    ScalarReduceLoadedCtx pl ⊢ AtomVeneersLoaded fromBytesAtom pl := by
  refine (by sep_cancel : ScalarReduceLoadedCtx pl ⊢ emp).trans (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
  have hall : (fromBytesAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || r.offset == 0x8) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h1 | h2
    · simp [h1]
    · simp [h2]
  simp only [hk, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  rw [h]; exact hpl.ven_from_bytes_mod_order

local macro "gen_mul" hi:ident lo:ident h:ident b:ident hx:term:arg hC:term:arg x:term:arg c:term:arg : tactic =>
  `(tactic| (
    generalize hhi_m : evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 $x $c = $hi
    generalize hlo_m : $x * $c = $lo
    have ⟨$h, $b⟩ := v5_pair128_mul_const_lt $hx hhi_m.symm hlo_m.symm $hC))

local macro "gen_adc" hi:ident lo:ident h:ident b:ident h1:term:arg h2:term:arg b1:term:arg b2:term:arg hi1:term:arg hi2:term:arg lo1:term:arg lo2:term:arg : tactic =>
  `(tactic| (
    generalize hhi_a : evalAdc ProofLib.V4.W.w64 $hi1 $hi2 (evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 $lo1 $lo2) = $hi
    generalize hlo_a : $lo1 + $lo2 = $lo
    have ⟨$h, $b⟩ := v5_adc_step_lt $h1 $h2 $b1 $b2 (by decide +kernel) hhi_a.symm hlo_a.symm))

local macro "gen_mont_mul" wn:ident n:ident hweq:ident hneq:ident hnlt:ident chi:ident clo:ident hc:ident bm:ident hcd:term:arg bcd:term:arg cdhi:term:arg cdlo:term:arg : tactic =>
  `(tactic| (
    generalize $hweq : $cdlo * 1439961107955227#64 = $wn
    generalize $hneq : $wn &&& 4503599627370495#64 = $n
    have $hnlt : ($n).toNat < 2 ^ 52 := $hneq ▸ mask52_lt _
    have ⟨hm_i0, $bm⟩ := v5_pair128_mul_const_lt (c := 671914833335277#64) (cN := 0x2631a5cf5d3ed) $hnlt rfl rfl
    generalize hchi_m : evalAdc ProofLib.V4.W.w64 (evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 $n 671914833335277#64) $cdhi
      (evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 ($n * 671914833335277#64) $cdlo) = $chi
    generalize hclo_m : $n * 671914833335277#64 + $cdlo = $clo
    have ⟨$hc, _⟩ := v5_adc_step_lt hm_i0 $hcd $bm $bcd (by decide +kernel) hchi_m.symm hclo_m.symm))

local macro "gen_div52" qhi:ident qlo:ident he:ident hqlt:ident hcd:term:arg hneq:term:arg hweq:term:arg hc:term:arg bcd:term:arg bm:term:arg chi:term:arg clo:term:arg : tactic =>
  `(tactic| (
    generalize hqhi_d : $chi >>> 52 = $qhi
    generalize hqlo_d : $clo >>> 52 ||| $chi <<< 12 = $qlo
    have ⟨$he, $hqlt⟩ := v5_mont_div52_col $hcd ($hneq).symm ($hweq).symm hqhi_d.symm hqlo_d.symm $hc $bcd $bm))

local macro "gen_split52" u:ident qhi:ident qlo:ident ult:ident he:ident hqlt:ident hc:term:arg bc:term:arg chi:term:arg clo:term:arg : tactic =>
  `(tactic| (
    generalize hu_s : $clo &&& 4503599627370495#64 = $u
    generalize hqhi_s : $chi >>> 52 = $qhi
    generalize hqlo_s : $clo >>> 52 ||| $chi <<< 12 = $qlo
    have $ult : ($u).toNat < 2 ^ 52 := hu_s ▸ mask52_lt _
    have ⟨$he, $hqlt⟩ := v5_split52_col $hc hu_s.symm hqhi_s.symm hqlo_s.symm $bc))

/-! ## 3. Per-Block Helpers & Top-Level `AbiCallOk` Theorems (`Scalar::reduce` & `Scalar::from_bytes_mod_order`) -/

private theorem hR0_val : (4302102966953709#64 : BitVec 64).toNat = scalar52RModL.l0.toNat := by decide +kernel
private theorem hR1_val : (1049714374468698#64 : BitVec 64).toNat = scalar52RModL.l1.toNat := by decide +kernel
private theorem hR2_val : (4503599278581019#64 : BitVec 64).toNat = scalar52RModL.l2.toNat := by decide +kernel
private theorem hR3_val : (4503599627370495#64 : BitVec 64).toNat = scalar52RModL.l3.toNat := by decide +kernel
private theorem hR4_val : (17592186044415#64 : BitVec 64).toNat = scalar52RModL.l4.toNat := by decide +kernel
private theorem hL0_val : (671914833335277#64 : BitVec 64).toNat = 671914833335277 := by decide +kernel
private theorem hL1_val : (3916664325105025#64 : BitVec 64).toNat = 3916664325105025 := by decide +kernel
private theorem hL2_val : (1367801#64 : BitVec 64).toNat = 1367801 := by decide +kernel

private def reduceBbCallee (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    Arm64ExtCallee onExit (ScalarReduceLoadedCtx pl) c25519ScalarReduce_ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.atomAddr bbAtom.id)
    (fun _ => emp)
    (fun xs rs => match xs, rs with
      | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝
      | _, _ => emp)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx (by unfold ScalarReduceLoadedCtx; sep_cancel) (subtle_black_box_u8_atom_ok onExit pl))
    (by decide +kernel)

private theorem reduce_blk5_6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {a0 a1 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {a : Scalar52}
    {v0 v1 v2 v3 v4 v5 v6 v7 w3_16 : BitVec 64}
    {u0 c6_hi c6_lo q6_hi q6_lo c7a_hi c7a_lo w_n4 n4 : BitVec 64}
    {q5N n2N n3N : Nat}
    (hl4 : a.l4.toNat < 2 ^ 52) (hu0_lt : u0.toNat < 2 ^ 52)
    (hn4_eq : w_n4 &&& 4503599627370495#64 = n4)
    (hq6_hi_eq : c6_hi >>> 52 = q6_hi) (hq6_lo_eq : c6_lo >>> 52 ||| c6_hi <<< 12 = q6_lo)
    (hc6 : pair128 c6_hi c6_lo =
      a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
        a.l4.toNat * scalar52RModL.l2.toNat + n2N * 17592186044416 + n4.toNat * 1367801 + q5N)
    (bc6 : a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
        a.l4.toNat * scalar52RModL.l2.toNat + n2N * 17592186044416 + n4.toNat * 1367801 + q5N <
      2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 56)
    (hc7a : pair128 c7a_hi c7a_lo =
      a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat + n3N * 17592186044416)
    (bc7a : a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat + n3N * 17592186044416 <
      2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hw3_mul : w3_16 <<< 44 - a.l4 = a.l4 * 17592186044415#64)
    (hbs_val : leBytesToNat bs = scalar52Val a)
    (hCios : ∀ {u1 u2 u3 u4 : BitVec 64} {q6 q7 : Nat},
      u1.toNat + q6 * 2 ^ 52 =
        a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
          a.l4.toNat * scalar52RModL.l2.toNat + n2N * 17592186044416 + n4.toNat * 1367801 + q5N →
      u2.toNat + q7 * 2 ^ 52 =
        a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat +
          n3N * 17592186044416 + q6 →
      u3.toNat + u4.toNat * 2 ^ 52 =
        a.l4.toNat * scalar52RModL.l4.toNat + n4.toNat * 17592186044416 + q7 →
      u4.toNat < 2 ^ 46 ∧ scalar52Val ⟨u0, u1, u2, u3, u4⟩ < 2 * edOrderL ∧
      (scalar52Val ⟨u0, u1, u2, u3, u4⟩ * pow2_260) % edOrderL =
        (scalar52Val a * scalar52Val scalar52RModL) % edOrderL) :
    let callees := [reduceBbCallee onExit pl]
    ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 v0) ∗
      ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 v1) ∗
        ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 v2) ∗
          ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 v3) ∗
            ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v4) ∗
              ptsTo (ab 0) .full (AsmCore.leBytes64 v5) ∗
                ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 v6) ∗
                  ptsTo (ab 0 + 56#64) .full (AsmCore.leBytes64 v7) ∗
                    ptsTo (ab 0 + 72#64) .full (AsmCore.leBytes64 a0) ∗
                      ptsTo (ab 0 + 64#64) .full (AsmCore.leBytes64 w3_16) ∗
                        (ScalarReduceLoadedCtx pl ∗ ptsTo a1 dq bs ∗ ptsToUninit a0 32) ∗
                          ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ emp ⊢
    wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased
        (Arm64ExtCallee.progOf 14 0 c25519ScalarReduce_l1
          (ProofLib.Arm64.V4.FrameChunksAbLayout c25519ScalarReduce_hints.frameSize c25519ScalarReduce_hints.chunks))
        (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) {} fun o _ => onExit o)
      .erased (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) {}
      c25519ScalarReduce_l1 ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarReduce_l1.allocas ab ∗
        matchGprList 0 rets fun _ => ptsTo a1 dq bs ∗ ptsTo a0 .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))))
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarReduce_l1.allocas ab ∗
        matchGprList 0 rets fun _ => ptsTo a1 dq bs ∗ ptsTo a0 .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))))
      (fun o _ => onExit o) 5
      [Val.int .w64 (evalAdc .w64 c7a_hi q6_hi (evalOvfPred .addU .w64 c7a_lo q6_lo)),
       Val.int .w64 (w3_16 <<< 44 - a.l4 + w_n4 <<< 44),
       Val.int .w64 ((c6_lo &&& 4503599627370495#64) + (u0 + 18446072158876216339#64).sshiftRight 63),
       Val.int .w64 3916664325105025#64,
       Val.int .w64 (u0 + 18446072158876216339#64 &&& 4503599627370495#64),
       Val.int .w64 1367801#64, Val.int .w64 (ab 0 + 80#64),
       Val.bool (evalOvfPred .addU .w64 (w3_16 <<< 44 - a.l4) (w_n4 <<< 44)),
       Val.int .w64 18442827409384446591#64, Val.int .w64 (c7a_lo + q6_lo),
       Val.int .w64 (evalBinOp .mulhU .w64 a.l4 17592186044415#64),
       Val.int .w64 671914833335277#64, Val.int .w64 w_n4] := by
  intro callees
  -- Block 5: finish Col 8 + d0..d4 up to subtle::black_box call
  prog_enter; prog_pure_n 60
  generalize hu1_eq : c6_lo &&& 4503599627370495#64 = u1
  have hu1_lt : u1.toNat < 2 ^ 52 := hu1_eq ▸ mask52_lt _
  have ⟨he6, hq6_lt⟩ := v5_split52_col hc6 hu1_eq.symm hq6_hi_eq.symm hq6_lo_eq.symm bc6
  gen_adc c7_hi c7_lo hc7 bc7 hc7a (rfl : pair128 q6_hi q6_lo = _) bc7a hq6_lt c7a_hi q6_hi c7a_lo q6_lo
  gen_split52 u2 q7_hi q7_lo hu2_lt he7 hq7_lt hc7 bc7 c7_hi c7_lo
  generalize hp44_lo_eq : w3_16 <<< 44 - a.l4 = p44_lo
  have hp44_lo_mul : p44_lo = a.l4 * 17592186044415#64 := hp44_lo_eq ▸ hw3_mul
  have ⟨hp44, b44⟩ := v5_pair128_mul_const_lt hl4 rfl hp44_lo_mul hR4_val
  have ⟨hm44, bm44⟩ := pair128_ubfx20_lsl44_lt hn4_eq.symm rfl rfl
  generalize hc8a_hi_eq : evalAdc ProofLib.V4.W.w64 (w_n4 >>> 20 &&& 4294967295#64)
    (evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 a.l4 17592186044415#64)
    (evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 p44_lo (w_n4 <<< 44)) = c8a_hi
  generalize hc8a_lo_eq : p44_lo + w_n4 <<< 44 = c8a_lo
  have ⟨hc8a, bc8a⟩ := v5_adc_step_cross_lt hp44 hm44 b44 bm44 (by decide +kernel) hc8a_hi_eq.symm hc8a_lo_eq.symm
  gen_adc c8_hi c8_lo hc8 bc8 hc8a (rfl : pair128 q7_hi q7_lo = _) bc8a hq7_lt c8a_hi q7_hi c8a_lo q7_lo
  generalize hu3_eq : c8_lo &&& 4503599627370495#64 = u3
  generalize hu4_eq : c8_lo >>> 52 ||| c8_hi <<< 12 = u4
  have hu3_lt : u3.toNat < 2 ^ 52 := hu3_eq ▸ mask52_lt _
  have he8 : u3.toNat + u4.toNat * 2 ^ 52 =
      a.l4.toNat * scalar52RModL.l4.toNat + n4.toNat * 17592186044416 + pair128 q7_hi q7_lo := by
    have h1 := v5_pair128_split52_last hu3_eq.symm hu4_eq.symm
      (by rw [hc8]; exact Nat.lt_of_lt_of_le bc8 (by decide +kernel))
    rw [hc8] at h1; exact h1
  have ⟨hu4_lt, hU_lt, hU_mod⟩ := hCios he6 he7 he8
  generalize hd0_eq : u0 + 18446072158876216339#64 = d0
  generalize hd1_eq : u1 + d0.sshiftRight 63 + 18442827409384446591#64 = d1
  generalize hd2_eq : u2 + d1.sshiftRight 63 - 1367801#64 = d2
  generalize hd3_eq : u3 + d2.sshiftRight 63 = d3
  generalize hd4_eq : u4 + d3.sshiftRight 63 + 18446726481523507200#64 = d4
  generalize hr0_eq : d0 &&& 4503599627370495#64 = r0; generalize hr1_eq : d1 &&& 4503599627370495#64 = r1
  generalize hr2_eq : d2 &&& 4503599627370495#64 = r2; generalize hr3_eq : d3 &&& 4503599627370495#64 = r3
  -- Call subtle::black_box
  prog_ext_call! => bbRet
  apply AtomSep.pure_sepConj_elim_left; intro hbb
  -- Materialize the 13 .rodata shift constants and split output buffer
  sep_apply (scalarReduceLoadedCtx_roPtsTo pl)
  dsimp only [reduceRoPtsTo, ptsToU128]
  have hOutSplit : ptsToUninit a0 32 =
      (ptsToUninit a0 16 ∗ ptsToUninit (a0 + 16#64) 16) :=
    AtomSep.ptsToUninit_add (addr := a0) (m := 16) (n := 16) (by decide +kernel)
  rw [hOutSplit]
  have hRo : ∀ k : ProofLib.V4.SymId, k ≠ 14 → k ≠ 0 →
      (ProofLib.Core.V5.progArch arm64V4Arch ProofLib.V4.LeakModel.erased
        (Arm64ExtCallee.progOf 14 0 c25519ScalarReduce_l1
          (ProofLib.Arm64.V4.FrameChunksAbLayout c25519ScalarReduce_hints.frameSize c25519ScalarReduce_hints.chunks))
        (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl))
        { } (fun o _ => onExit o)).symAddr
      (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) k =
      reduceRoSymAddr pl k := by
    intro k hk14 hk0
    change (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)).symAddr k = _
    rw [Arm64ExtCallee.envCtxOf_symAddr]
    unfold Arm64ExtCallee.symAddrOf
    dsimp only [callees, reduceBbCallee, Arm64ExtCallee.ofAbiCallOk, List.foldr]
    simp only [beq_iff_eq, hk14, hk0, ↓reduceIte]
  have hro1 : _ = pl.atomAddr cst16_off400Atom.id := hRo 1 (by decide) (by decide)
  have hro2 : _ = pl.atomAddr cst16_off410Atom.id := hRo 2 (by decide) (by decide)
  have hro3 : _ = pl.atomAddr cst16_off420Atom.id := hRo 3 (by decide) (by decide)
  have hro4 : _ = pl.atomAddr cst16_off430Atom.id := hRo 4 (by decide) (by decide)
  have hro5 : _ = pl.atomAddr cst16_off440Atom.id := hRo 5 (by decide) (by decide)
  have hro6 : _ = pl.atomAddr cst16_off490Atom.id := hRo 6 (by decide) (by decide)
  have hro7 : _ = pl.atomAddr cst16_off450Atom.id := hRo 7 (by decide) (by decide)
  have hro8 : _ = pl.atomAddr cst16_off460Atom.id := hRo 8 (by decide) (by decide)
  have hro9 : _ = pl.atomAddr cst16_off480Atom.id := hRo 9 (by decide) (by decide)
  have hro10 : _ = pl.atomAddr cst16_off470Atom.id := hRo 10 (by decide) (by decide)
  have hro11 : _ = pl.atomAddr cst16_off4a0Atom.id := hRo 11 (by decide) (by decide)
  have hro12 : _ = pl.atomAddr cst16_off4b0Atom.id := hRo 12 (by decide) (by decide)
  have hro13 : _ = pl.atomAddr cst16_off4c0Atom.id := hRo 13 (by decide) (by decide)
  -- Step Block 5 post-call (.rodata loads, s0..s4, initial NEON) -> Block 6
  prog_pure_n 60
  generalize hmask_eq : 0#64 - (bbRet.truncate 8).zeroExtend 64 = mask
  rw [hro1]; prog_load; prog_pure_n 60
  rw [hro3]; prog_load; prog_pure_n 60
  rw [hro2]; prog_load; prog_pure_n 60
  rw [hro4]; prog_load; prog_pure_n 60
  generalize hs0_eq : r0 + (mask &&& 671914833335277#64) = s0
  rw [hro5]; prog_load; prog_pure_n 60
  prog_isa_raw; prog_pure_n 60
  generalize hs1_eq : (mask &&& 3916664325105025#64) + (s0 >>> 52) + r1 = s1
  rw [hro6]; prog_load; prog_pure_n 60
  generalize hs2_eq : r2 + (mask &&& 1367801#64) + (s1 >>> 52) = s2
  prog_isa_raw; prog_pure_n 60
  generalize hs3_eq : r3 + (s2 >>> 52) = s3
  prog_isa_raw; prog_pure_n 60
  prog_isa_raw; prog_isa_raw; prog_isa_raw; prog_isa_raw; prog_pure_n 60
  generalize hs4_eq : d4 + (mask &&& 17592186044416#64) + (s3 >>> 52) = s4
  prog_isa_raw; prog_pure_n 60
  rw [hro7]; prog_load; prog_pure_n 60
  prog_isa_raw
  -- Enters Block 6 and steps through all remaining NEON ops and stores (using `hro8..hro13`)
  prog_steps_block
  -- Reclaim stack frame and close 32-byte NEON output postcondition
  dsimp only [matchGprList, Val.encodeLE, Val.as128]
  prog_reclaim
  have hmask_spec : mask = 0#64 - (((d4 >>> 63).truncate 8).zeroExtend 64) := by
    rw [← hmask_eq, hbb, uxtb_uxtb_eq]
  have hd2_spec : d2 = (u2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64 := by
    rw [← hd2_eq]; bv_solve
  have ⟨hcan, hout_val, hs0_m, hs1_m, hs2_m, hs3_m, hs4_m⟩ :=
    condSubL_spec hu0_lt hu1_lt hu2_lt hu3_lt hu4_lt hU_lt
      hd0_eq.symm hd1_eq.symm hd2_spec hd3_eq.symm hd4_eq.symm
      hr0_eq.symm hr1_eq.symm hr2_eq.symm hr3_eq.symm
      hmask_spec hs0_eq.symm hs1_eq.symm hs2_eq.symm hs3_eq.symm hs4_eq.symm
      (hout_def := rfl)
  have hout_mod : scalar52Val
      ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
       s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64,
       s4 &&& 0x000f_ffff_ffff_ffff#64⟩ = leBytesToNat bs % edOrderL := by
    rw [hbs_val]
    exact reduce_out_eq_mod hcan (by rw [hout_val, Nat.mod_mul_mod]; exact hU_mod)
  have hpacked : scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ =
      natToLeBytes 32 (leBytesToNat bs % edOrderL) := by
    rw [scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0_m hs1_m hs2_m hs3_m hs4_m,
      hout_mod]
  simp only [trunc64_append64, trunc64_zext128,
    ushl2d_sym_4_0, ushl2d_sym_0_44, ushl2d_sym_16_8, ushl2d_sym_36_28,
    ushl2d_sym_20_12, ushl2d_sym_24_16, ushl2d_sym_8_0, ushl2d_sym_40_32,
    ushl2d_sym_0_40, ushl2d_sym_32_24, ushl2d_sym_28_20, ushl2d_sym_12_4,
    ushl2d_sym_44_36,
    AtomSep.evalSimdPermuteVal_uzp1_16b, AtomSep.evalSimdPermuteVal_uzp1_8h,
    AtomSep.evalSimdPermuteVal_uzp1_4s]
  have htrees := (wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4).trans hpacked
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo (a0 + 16#64) _ _),
    AtomSep.sepConj_assoc]
  exact (pack_pair128_ent (by sep_cancel) htrees).trans (by sep_cancel)

private theorem reduce_blk4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {a0 a1 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {a : Scalar52}
    {s5_hi s5_lo s6_hi s6_lo s7_hi s7_lo v3 v4 v5 v6 v7 w3_16 : BitVec 64}
    {p41_lo m32_lo c4f_hi c4f_lo q3_hi q3_lo w_n1 w_n2 w_n3 n1 n2 n3 : BitVec 64}
    {n0N : Nat}
    (hl4 : a.l4.toNat < 2 ^ 52)
    (hn1_eq : w_n1 &&& 4503599627370495#64 = n1)
    (hn2_eq : w_n2 &&& 4503599627370495#64 = n2)
    (hn3_eq : w_n3 &&& 4503599627370495#64 = n3) (hn3_lt : n3.toNat < 2 ^ 52)
    (hp41_lo_eq : a.l4 * 1049714374468698#64 = p41_lo)
    (hm32_lo_eq : n3 * 1367801#64 = m32_lo)
    (hq3_lt : pair128 q3_hi q3_lo < 2 ^ 56)
    (hc4f : pair128 c4f_hi c4f_lo =
      a.l1.toNat * scalar52RModL.l3.toNat + a.l0.toNat * scalar52RModL.l4.toNat +
        n0N * 17592186044416 + a.l2.toNat * scalar52RModL.l2.toNat +
        a.l3.toNat * scalar52RModL.l1.toNat + a.l4.toNat * scalar52RModL.l0.toNat +
        n2.toNat * 1367801 + n3.toNat * 3916664325105025)
    (bc4f : a.l1.toNat * scalar52RModL.l3.toNat + a.l0.toNat * scalar52RModL.l4.toNat +
        n0N * 17592186044416 + a.l2.toNat * scalar52RModL.l2.toNat +
        a.l3.toNat * scalar52RModL.l1.toNat + a.l4.toNat * scalar52RModL.l0.toNat +
        n2.toNat * 1367801 + n3.toNat * 3916664325105025 <
      2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hs5 : pair128 s5_hi s5_lo =
      a.l2.toNat * scalar52RModL.l3.toNat + a.l1.toNat * scalar52RModL.l4.toNat +
        a.l3.toNat * scalar52RModL.l2.toNat)
    (bs5 : a.l2.toNat * scalar52RModL.l3.toNat + a.l1.toNat * scalar52RModL.l4.toNat +
        a.l3.toNat * scalar52RModL.l2.toNat < 2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hs6 : pair128 s6_hi s6_lo =
      a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
        a.l4.toNat * scalar52RModL.l2.toNat)
    (bs6 : a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
        a.l4.toNat * scalar52RModL.l2.toNat < 2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hs7 : pair128 s7_hi s7_lo =
      a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat)
    (bs7 : a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat < 2 ^ 104 + 2 ^ 104)
    (hw3_mul : w3_16 <<< 44 - a.l4 = a.l4 * 17592186044415#64)
    (hbs_val : leBytesToNat bs = scalar52Val a)
    (hCios : ∀ {n4 u0 u1 u2 u3 u4 : BitVec 64} {q4 q5 q6 q7 : Nat},
      n4.toNat < 2 ^ 52 →
      q4 * 2 ^ 52 =
        a.l1.toNat * scalar52RModL.l3.toNat + a.l0.toNat * scalar52RModL.l4.toNat +
          n0N * 17592186044416 + a.l2.toNat * scalar52RModL.l2.toNat +
          a.l3.toNat * scalar52RModL.l1.toNat + a.l4.toNat * scalar52RModL.l0.toNat +
          n2.toNat * 1367801 + n3.toNat * 3916664325105025 + pair128 q3_hi q3_lo +
          n4.toNat * 671914833335277 →
      u0.toNat + q5 * 2 ^ 52 =
        a.l2.toNat * scalar52RModL.l3.toNat + a.l1.toNat * scalar52RModL.l4.toNat +
          a.l3.toNat * scalar52RModL.l2.toNat + n1.toNat * 17592186044416 +
          a.l4.toNat * scalar52RModL.l1.toNat + n3.toNat * 1367801 +
          n4.toNat * 3916664325105025 + q4 →
      u1.toNat + q6 * 2 ^ 52 =
        a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
          a.l4.toNat * scalar52RModL.l2.toNat + n2.toNat * 17592186044416 +
          n4.toNat * 1367801 + q5 →
      u2.toNat + q7 * 2 ^ 52 =
        a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat +
          n3.toNat * 17592186044416 + q6 →
      u3.toNat + u4.toNat * 2 ^ 52 =
        a.l4.toNat * scalar52RModL.l4.toNat + n4.toNat * 17592186044416 + q7 →
      u4.toNat < 2 ^ 46 ∧ scalar52Val ⟨u0, u1, u2, u3, u4⟩ < 2 * edOrderL ∧
      (scalar52Val ⟨u0, u1, u2, u3, u4⟩ * pow2_260) % edOrderL =
        (scalar52Val a * scalar52Val scalar52RModL) % edOrderL) :
    let callees := [reduceBbCallee onExit pl]
    ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 s5_hi) ∗
      ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 s6_lo) ∗
        ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 s5_lo) ∗
          ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 v3) ∗
            ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v4) ∗
              ptsTo (ab 0) .full (AsmCore.leBytes64 v5) ∗
                ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 v6) ∗
                  ptsTo (ab 0 + 56#64) .full (AsmCore.leBytes64 v7) ∗
                    ptsTo (ab 0 + 72#64) .full (AsmCore.leBytes64 a0) ∗
                      ptsTo (ab 0 + 64#64) .full (AsmCore.leBytes64 w3_16) ∗
                        (ScalarReduceLoadedCtx pl ∗ ptsTo a1 dq bs ∗ ptsToUninit a0 32) ∗
                          ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ emp ⊢
    wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased
        (Arm64ExtCallee.progOf 14 0 c25519ScalarReduce_l1
          (ProofLib.Arm64.V4.FrameChunksAbLayout c25519ScalarReduce_hints.frameSize c25519ScalarReduce_hints.chunks))
        (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) {} fun o _ => onExit o)
      .erased (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) {}
      c25519ScalarReduce_l1 ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarReduce_l1.allocas ab ∗
        matchGprList 0 rets fun _ => ptsTo a1 dq bs ∗ ptsTo a0 .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))))
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarReduce_l1.allocas ab ∗
        matchGprList 0 rets fun _ => ptsTo a1 dq bs ∗ ptsTo a0 .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))))
      (fun o _ => onExit o) 4
      [Val.int .w64 p41_lo, Val.int .w64 1049714374468698#64, Val.int .w64 m32_lo,
       Val.int .w64 c4f_hi, Val.int .w64 q3_lo, Val.int .w64 a.l4,
       Val.int .w64 w_n2, Val.int .w64 s7_lo, Val.int .w64 3916664325105025#64,
       Val.int .w64 n3, Val.int .w64 1367801#64, Val.int .w64 17592186044415#64,
       Val.int .w64 1439961107955227#64, Val.int .w64 (ab 0 + 80#64),
       Val.int .w64 q3_hi, Val.int .w64 s7_hi, Val.int .w64 w_n3,
       Val.int .w64 s6_hi, Val.int .w64 w_n1, Val.int .w64 671914833335277#64,
       Val.int .w64 c4f_lo] := by
  intro callees
  -- Block 4: Col 4g..4 -> load s5_lo -> load s5_hi
  prog_enter; prog_pure_n 60; prog_load; prog_pure_n 60
  gen_adc c4g_hi c4g_lo hc4g bc4g hc4f (rfl : pair128 q3_hi q3_lo = _) bc4f hq3_lt c4f_hi q3_hi c4f_lo q3_lo
  gen_mont_mul w_n4 n4 hw_n4_eq hn4_eq hn4_lt c4_hi c4_lo hc4 bm40 hc4g bc4g c4g_hi c4g_lo
  generalize hp41_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l4.toNat * (1049714374468698#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p41_hi
  have ⟨hp41, b41⟩ := v5_pair128_mul_const_lt hl4 hp41_hi_eq.symm hp41_lo_eq.symm hR1_val
  generalize hm32_hi_eq : evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 n3 1367801#64 = m32_hi
  have ⟨hm32, bm32⟩ := v5_pair128_mul_const_lt hn3_lt hm32_hi_eq.symm hm32_lo_eq.symm hL2_val
  gen_mul m41_hi m41_lo hm41 bm41 hn4_lt hL1_val n4 3916664325105025#64
  -- Block 4: Col 5 -> load s6_lo
  prog_load; prog_pure_n 60
  gen_div52 q4_hi q4_lo he4 hq4_lt hc4g hn4_eq hw_n4_eq hc4 bc4g bm40 c4_hi c4_lo
  have ⟨hm14, bm14⟩ := pair128_ubfx20_lsl44_lt hn1_eq.symm rfl rfl
  gen_adc c5a_hi c5a_lo hc5a bc5a hs5 hm14 bs5 bm14 s5_hi (w_n1 >>> 20 &&& 4294967295#64) s5_lo (w_n1 <<< 44)
  gen_adc c5b_hi c5b_lo hc5b bc5b hc5a hp41 bc5a b41 c5a_hi p41_hi c5a_lo p41_lo
  gen_adc c5c_hi c5c_lo hc5c bc5c hc5b hm32 bc5b bm32 c5b_hi m32_hi c5b_lo m32_lo
  gen_adc c5d_hi c5d_lo hc5d bc5d hc5c hm41 bc5c bm41 c5c_hi m41_hi c5c_lo m41_lo
  gen_adc c5_hi c5_lo hc5 bc5 hc5d (rfl : pair128 q4_hi q4_lo = _) bc5d hq4_lt c5d_hi q4_hi c5d_lo q4_lo
  gen_mul m42_hi m42_lo hm42 bm42 hn4_lt hL2_val n4 1367801#64
  -- Block 4: Col 6..7 -> load w3_16 -> Block 5
  prog_load; prog_pure_n 100
  gen_split52 u0 q5_hi q5_lo hu0_lt he5 hq5_lt hc5 bc5 c5_hi c5_lo
  have ⟨hm24, bm24⟩ := pair128_ubfx20_lsl44_lt hn2_eq.symm rfl rfl
  gen_adc c6a_hi c6a_lo hc6a bc6a hs6 hm24 bs6 bm24 s6_hi (w_n2 >>> 20 &&& 4294967295#64) s6_lo (w_n2 <<< 44)
  gen_adc c6b_hi c6b_lo hc6b bc6b hc6a hm42 bc6a bm42 c6a_hi m42_hi c6a_lo m42_lo
  gen_adc c6_hi c6_lo hc6 bc6 hc6b (rfl : pair128 q5_hi q5_lo = _) bc6b hq5_lt c6b_hi q5_hi c6b_lo q5_lo
  generalize hq6_hi_eq : c6_hi >>> 52 = q6_hi
  generalize hq6_lo_eq : c6_lo >>> 52 ||| c6_hi <<< 12 = q6_lo
  have ⟨hm34, bm34⟩ := pair128_ubfx20_lsl44_lt hn3_eq.symm rfl rfl
  gen_adc c7a_hi c7a_lo hc7a bc7a hs7 hm34 bs7 bm34 s7_hi (w_n3 >>> 20 &&& 4294967295#64) s7_lo (w_n3 <<< 44)
  prog_load; prog_steps_block
  exact reduce_blk5_6_ok hl4 hu0_lt hn4_eq hq6_hi_eq hq6_lo_eq hc6 bc6 hc7a bc7a hw3_mul hbs_val
    (fun he6 he7 he8 => hCios hn4_lt he4 he5 he6 he7 he8)

private theorem reduce_blk3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {a0 a1 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {a : Scalar52}
    {s3_hi s3_lo s4_hi s4_lo s5_hi s5_lo s6_hi s6_lo s7_hi s7_lo v5 v6 v7 w3_16 : BitVec 64}
    {c1_hi c1_lo c1b_hi c1b_lo c2a_hi c2a_lo c2b_lo p20_hi p22_lo m11_lo q1_lo w_n0 w_n1 n0 n1 : BitVec 64}
    {c2b_c : Bool} {q0N : Nat}
    (hl2 : a.l2.toNat < 2 ^ 52) (hl3 : a.l3.toNat < 2 ^ 52) (hl4 : a.l4.toNat < 2 ^ 52)
    (hn0_eq : w_n0 &&& 4503599627370495#64 = n0)
    (hw_n1_eq : c1b_lo * 1439961107955227#64 = w_n1)
    (hn1_eq : w_n1 &&& 4503599627370495#64 = n1) (hn1_lt : n1.toNat < 2 ^ 52)
    (hq1_lo_eq : c1_lo >>> 52 ||| c1_hi <<< 12 = q1_lo)
    (hc1b : pair128 c1b_hi c1b_lo =
      a.l1.toNat * scalar52RModL.l0.toNat + a.l0.toNat * scalar52RModL.l1.toNat +
        n0.toNat * 3916664325105025 + q0N)
    (bc1b : a.l1.toNat * scalar52RModL.l0.toNat + a.l0.toNat * scalar52RModL.l1.toNat +
        n0.toNat * 3916664325105025 + q0N < 2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 56)
    (hc1 : pair128 c1_hi c1_lo =
      n1.toNat * 671914833335277 +
        (a.l1.toNat * scalar52RModL.l0.toNat + a.l0.toNat * scalar52RModL.l1.toNat +
          n0.toNat * 3916664325105025 + q0N))
    (bm10 : n1.toNat * 671914833335277 < 2 ^ 104)
    (hc2a : pair128 c2a_hi c2a_lo =
      a.l1.toNat * scalar52RModL.l1.toNat + a.l0.toNat * scalar52RModL.l2.toNat + n0.toNat * 1367801)
    (bc2a : a.l1.toNat * scalar52RModL.l1.toNat + a.l0.toNat * scalar52RModL.l2.toNat + n0.toNat * 1367801 <
      2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hp20 : pair128 p20_hi (a.l2 * 4302102966953709#64) = a.l2.toNat * scalar52RModL.l0.toNat)
    (b20 : a.l2.toNat * scalar52RModL.l0.toNat < 2 ^ 104)
    (hc2b_lo_eq : c2a_lo + a.l2 * 4302102966953709#64 = c2b_lo)
    (hc2b_c_eq : evalOvfPred .addU .w64 c2a_lo (a.l2 * 4302102966953709#64) = c2b_c)
    (hm11_lo_eq : n1 * 3916664325105025#64 = m11_lo)
    (hp22_lo_eq : a.l2 * 4503599278581019#64 = p22_lo)
    (hs3 : pair128 s3_hi s3_lo =
      a.l1.toNat * scalar52RModL.l2.toNat + a.l0.toNat * scalar52RModL.l3.toNat +
        a.l2.toNat * scalar52RModL.l1.toNat + a.l3.toNat * scalar52RModL.l0.toNat)
    (bs3 : a.l1.toNat * scalar52RModL.l2.toNat + a.l0.toNat * scalar52RModL.l3.toNat +
        a.l2.toNat * scalar52RModL.l1.toNat + a.l3.toNat * scalar52RModL.l0.toNat <
      2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hs4 : pair128 s4_hi s4_lo =
      a.l1.toNat * scalar52RModL.l3.toNat + a.l0.toNat * scalar52RModL.l4.toNat)
    (bs4 : a.l1.toNat * scalar52RModL.l3.toNat + a.l0.toNat * scalar52RModL.l4.toNat < 2 ^ 104 + 2 ^ 104)
    (hs5 : pair128 s5_hi s5_lo =
      a.l2.toNat * scalar52RModL.l3.toNat + a.l1.toNat * scalar52RModL.l4.toNat +
        a.l3.toNat * scalar52RModL.l2.toNat)
    (bs5 : a.l2.toNat * scalar52RModL.l3.toNat + a.l1.toNat * scalar52RModL.l4.toNat +
        a.l3.toNat * scalar52RModL.l2.toNat < 2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hs6 : pair128 s6_hi s6_lo =
      a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
        a.l4.toNat * scalar52RModL.l2.toNat)
    (bs6 : a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
        a.l4.toNat * scalar52RModL.l2.toNat < 2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hs7 : pair128 s7_hi s7_lo =
      a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat)
    (bs7 : a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat < 2 ^ 104 + 2 ^ 104)
    (hw3_mul : w3_16 <<< 44 - a.l4 = a.l4 * 17592186044415#64)
    (hbs_val : leBytesToNat bs = scalar52Val a)
    (hCios : ∀ {n2 n3 n4 u0 u1 u2 u3 u4 : BitVec 64} {q1 q2 q3 q4 q5 q6 q7 : Nat},
      n2.toNat < 2 ^ 52 → n3.toNat < 2 ^ 52 → n4.toNat < 2 ^ 52 →
      q1 * 2 ^ 52 =
        a.l1.toNat * scalar52RModL.l0.toNat + a.l0.toNat * scalar52RModL.l1.toNat +
          n0.toNat * 3916664325105025 + q0N + n1.toNat * 671914833335277 →
      q2 * 2 ^ 52 =
        a.l1.toNat * scalar52RModL.l1.toNat + a.l0.toNat * scalar52RModL.l2.toNat +
          n0.toNat * 1367801 + a.l2.toNat * scalar52RModL.l0.toNat +
          n1.toNat * 3916664325105025 + q1 + n2.toNat * 671914833335277 →
      q3 * 2 ^ 52 =
        a.l1.toNat * scalar52RModL.l2.toNat + a.l0.toNat * scalar52RModL.l3.toNat +
          a.l2.toNat * scalar52RModL.l1.toNat + a.l3.toNat * scalar52RModL.l0.toNat +
          n1.toNat * 1367801 + n2.toNat * 3916664325105025 + q2 + n3.toNat * 671914833335277 →
      q4 * 2 ^ 52 =
        a.l1.toNat * scalar52RModL.l3.toNat + a.l0.toNat * scalar52RModL.l4.toNat +
          n0.toNat * 17592186044416 + a.l2.toNat * scalar52RModL.l2.toNat +
          a.l3.toNat * scalar52RModL.l1.toNat + a.l4.toNat * scalar52RModL.l0.toNat +
          n2.toNat * 1367801 + n3.toNat * 3916664325105025 + q3 + n4.toNat * 671914833335277 →
      u0.toNat + q5 * 2 ^ 52 =
        a.l2.toNat * scalar52RModL.l3.toNat + a.l1.toNat * scalar52RModL.l4.toNat +
          a.l3.toNat * scalar52RModL.l2.toNat + n1.toNat * 17592186044416 +
          a.l4.toNat * scalar52RModL.l1.toNat + n3.toNat * 1367801 +
          n4.toNat * 3916664325105025 + q4 →
      u1.toNat + q6 * 2 ^ 52 =
        a.l3.toNat * scalar52RModL.l3.toNat + a.l2.toNat * scalar52RModL.l4.toNat +
          a.l4.toNat * scalar52RModL.l2.toNat + n2.toNat * 17592186044416 +
          n4.toNat * 1367801 + q5 →
      u2.toNat + q7 * 2 ^ 52 =
        a.l4.toNat * scalar52RModL.l3.toNat + a.l3.toNat * scalar52RModL.l4.toNat +
          n3.toNat * 17592186044416 + q6 →
      u3.toNat + u4.toNat * 2 ^ 52 =
        a.l4.toNat * scalar52RModL.l4.toNat + n4.toNat * 17592186044416 + q7 →
      u4.toNat < 2 ^ 46 ∧ scalar52Val ⟨u0, u1, u2, u3, u4⟩ < 2 * edOrderL ∧
      (scalar52Val ⟨u0, u1, u2, u3, u4⟩ * pow2_260) % edOrderL =
        (scalar52Val a * scalar52Val scalar52RModL) % edOrderL) :
    let callees := [reduceBbCallee onExit pl]
    ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 s5_hi) ∗
      ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 s6_lo) ∗
        ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 s5_lo) ∗
          ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 s4_lo) ∗
            ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s3_lo) ∗
              ptsTo (ab 0) .full (AsmCore.leBytes64 v5) ∗
                ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 v6) ∗
                  ptsTo (ab 0 + 56#64) .full (AsmCore.leBytes64 v7) ∗
                    ptsTo (ab 0 + 72#64) .full (AsmCore.leBytes64 a0) ∗
                      ptsTo (ab 0 + 64#64) .full (AsmCore.leBytes64 w3_16) ∗
                        (ScalarReduceLoadedCtx pl ∗ ptsTo a1 dq bs ∗ ptsToUninit a0 32) ∗
                          ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ emp ⊢
    wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased
        (Arm64ExtCallee.progOf 14 0 c25519ScalarReduce_l1
          (ProofLib.Arm64.V4.FrameChunksAbLayout c25519ScalarReduce_hints.frameSize c25519ScalarReduce_hints.chunks))
        (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) {} fun o _ => onExit o)
      .erased (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) {}
      c25519ScalarReduce_l1 ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarReduce_l1.allocas ab ∗
        matchGprList 0 rets fun _ => ptsTo a1 dq bs ∗ ptsTo a0 .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))))
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarReduce_l1.allocas ab ∗
        matchGprList 0 rets fun _ => ptsTo a1 dq bs ∗ ptsTo a0 .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))))
      (fun o _ => onExit o) 3
      [Val.int .w64 a.l2, Val.int .w64 c1_hi, Val.int .w64 c2b_lo,
       Val.int .w64 4503599278581019#64, Val.int .w64 w_n0, Val.int .w64 c2a_hi,
       Val.int .w64 a.l4, Val.int .w64 p20_hi, Val.int .w64 p22_lo,
       Val.int .w64 s7_lo, Val.int .w64 3916664325105025#64,
       Val.int .w64 1367801#64, Val.int .w64 17592186044415#64,
       Val.int .w64 s3_hi, Val.int .w64 m11_lo, Val.int .w64 (ab 0 + 80#64),
       Val.int .w64 s4_hi, Val.bool c2b_c, Val.int .w64 q1_lo, Val.int .w64 n1,
       Val.int .w64 s7_hi, Val.int .w64 a.l3, Val.int .w64 s6_hi,
       Val.int .w64 w_n1, Val.int .w64 671914833335277#64,
       Val.int .w64 4302102966953709#64, Val.int .w64 1439961107955227#64] := by
  intro callees
  -- Block 3: Col 2
  prog_enter
  prog_pure_n 60
  generalize hq1_hi_eq : c1_hi >>> 52 = q1_hi
  have ⟨he1, hq1_lt⟩ := v5_mont_div52_col hc1b hn1_eq.symm hw_n1_eq.symm hq1_hi_eq.symm hq1_lo_eq.symm hc1 bc1b bm10
  generalize hc2b_hi_eq : evalAdc ProofLib.V4.W.w64 c2a_hi p20_hi c2b_c = c2b_hi
  have ⟨hc2b, bc2b⟩ := v5_adc_step_lt hc2a hp20 bc2a b20 (by decide +kernel) (hc2b_c_eq ▸ hc2b_hi_eq.symm) hc2b_lo_eq.symm
  generalize hm11_hi_eq : evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 n1 3916664325105025#64 = m11_hi
  have ⟨hm11, bm11⟩ := v5_pair128_mul_const_lt hn1_lt hm11_hi_eq.symm hm11_lo_eq.symm hL1_val
  gen_adc c2c_hi c2c_lo hc2c bc2c hc2b hm11 bc2b bm11 c2b_hi m11_hi c2b_lo m11_lo
  gen_adc c2d_hi c2d_lo hc2d bc2d hc2c (rfl : pair128 q1_hi q1_lo = _) bc2c hq1_lt c2c_hi q1_hi c2c_lo q1_lo
  gen_mont_mul w_n2 n2 hw_n2_eq hn2_eq hn2_lt c2_hi c2_lo hc2 bm20 hc2d bc2d c2d_hi c2d_lo
  gen_mul m12_hi m12_lo hm12 bm12 hn1_lt hL2_val n1 1367801#64
  gen_mul m21_hi m21_lo hm21 bm21 hn2_lt hL1_val n2 3916664325105025#64
  generalize hp22_hi_eq : evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 a.l2 4503599278581019#64 = p22_hi
  have ⟨hp22, b22⟩ := v5_pair128_mul_const_lt hl2 hp22_hi_eq.symm hp22_lo_eq.symm hR2_val
  generalize hp31_hi_eq : evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 a.l3 1049714374468698#64 = p31_hi
  -- Block 3: Col 3
  prog_load; prog_pure_n 60
  gen_div52 q2_hi q2_lo he2 hq2_lt hc2d hn2_eq hw_n2_eq hc2 bc2d bm20 c2_hi c2_lo
  gen_adc c3a_hi c3a_lo hc3a bc3a hs3 hm12 bs3 bm12 s3_hi m12_hi s3_lo m12_lo
  gen_adc c3b_hi c3b_lo hc3b bc3b hc3a hm21 bc3a bm21 c3a_hi m21_hi c3a_lo m21_lo
  gen_adc c3c_hi c3c_lo hc3c bc3c hc3b (rfl : pair128 q2_hi q2_lo = _) bc3b hq2_lt c3b_hi q2_hi c3b_lo q2_lo
  gen_mont_mul w_n3 n3 hw_n3_eq hn3_eq hn3_lt c3_hi c3_lo hc3 bm30 hc3c bc3c c3c_hi c3c_lo
  gen_mul m22_hi m22_lo hm22 bm22 hn2_lt hL2_val n2 1367801#64
  generalize hm31_lo_eq : n3 * 3916664325105025#64 = m31_lo
  generalize hp31_lo_eq : a.l3 * 1049714374468698#64 = p31_lo
  have ⟨hp31, b31⟩ := v5_pair128_mul_const_lt hl3 hp31_hi_eq.symm hp31_lo_eq.symm hR1_val
  gen_mul p40_hi p40_lo hp40 b40 hl4 hR0_val a.l4 4302102966953709#64
  -- Block 3: Col 4a..4f -> Block 4
  prog_load; prog_steps_block
  gen_div52 q3_hi q3_lo he3 hq3_lt hc3c hn3_eq hw_n3_eq hc3 bc3c bm30 c3_hi c3_lo
  have ⟨hm04, bm04⟩ := pair128_ubfx20_lsl44_lt hn0_eq.symm rfl rfl
  have ⟨hm31, bm31⟩ := v5_pair128_mul_const_lt hn3_lt rfl hm31_lo_eq.symm hL1_val
  gen_adc c4a_hi c4a_lo hc4a bc4a hs4 hm04 bs4 bm04 s4_hi (w_n0 >>> 20 &&& 4294967295#64) s4_lo (w_n0 <<< 44)
  gen_adc c4b_hi c4b_lo hc4b bc4b hc4a hp22 bc4a b22 c4a_hi p22_hi c4a_lo p22_lo
  gen_adc c4c_hi c4c_lo hc4c bc4c hc4b hp31 bc4b b31 c4b_hi p31_hi c4b_lo p31_lo
  gen_adc c4d_hi c4d_lo hc4d bc4d hc4c hp40 bc4c b40 c4c_hi p40_hi c4c_lo p40_lo
  gen_adc c4e_hi c4e_lo hc4e bc4e hc4d hm22 bc4d bm22 c4d_hi m22_hi c4d_lo m22_lo
  gen_adc c4f_hi c4f_lo hc4f bc4f hc4e hm31 bc4e bm31 c4e_hi (evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 n3 3916664325105025#64) c4e_lo m31_lo
  generalize hp41_lo_eq : a.l4 * 1049714374468698#64 = p41_lo
  generalize hm32_lo_eq : n3 * 1367801#64 = m32_lo
  exact reduce_blk4_ok hl4 hn1_eq hn2_eq hn3_eq hn3_lt hp41_lo_eq hm32_lo_eq hq3_lt hc4f bc4f
    hs5 bs5 hs6 bs6 hs7 bs7 hw3_mul hbs_val
    (fun hn4_lt he4 he5 he6 he7 he8 => hCios hn2_lt hn3_lt hn4_lt he1 he2 he3 he4 he5 he6 he7 he8)

private theorem reduce_blk2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {a0 a1 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {a : Scalar52}
    {s1_hi s1_lo s2_hi s2_lo s3_hi s3_lo s4_hi s4_lo v3 v4 v7 w3_16 : BitVec 64}
    {p00_hi p00_lo p14_hi p23_hi p24_hi p32_hi p32_lo p33_hi p42_lo p43_hi s5a_lo w_n0 n0 : BitVec 64}
    {s5a_c : Bool}
    (ha_bnd : Scalar52Bounded a) (hl2 : a.l2.toNat < 2 ^ 52) (hl3 : a.l3.toNat < 2 ^ 52) (hl4 : a.l4.toNat < 2 ^ 52)
    (hp00 : pair128 p00_hi p00_lo = a.l0.toNat * scalar52RModL.l0.toNat)
    (b00 : a.l0.toNat * scalar52RModL.l0.toNat < 2 ^ 104)
    (hs1 : pair128 s1_hi s1_lo =
      a.l1.toNat * scalar52RModL.l0.toNat + a.l0.toNat * scalar52RModL.l1.toNat)
    (bs1 : a.l1.toNat * scalar52RModL.l0.toNat + a.l0.toNat * scalar52RModL.l1.toNat < 2 ^ 104 + 2 ^ 104)
    (hs2 : pair128 s2_hi s2_lo =
      a.l1.toNat * scalar52RModL.l1.toNat + a.l0.toNat * scalar52RModL.l2.toNat)
    (bs2 : a.l1.toNat * scalar52RModL.l1.toNat + a.l0.toNat * scalar52RModL.l2.toNat < 2 ^ 104 + 2 ^ 104)
    (hp14 : pair128 p14_hi (a.l1 * 17592186044415#64) = a.l1.toNat * scalar52RModL.l4.toNat)
    (b14 : a.l1.toNat * scalar52RModL.l4.toNat < 2 ^ 104)
    (hp23 : pair128 p23_hi (a.l2 * 4503599627370495#64) = a.l2.toNat * scalar52RModL.l3.toNat)
    (b23 : a.l2.toNat * scalar52RModL.l3.toNat < 2 ^ 104)
    (hp24_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l2.toNat * (17592186044415#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p24_hi)
    (hp32 : pair128 p32_hi p32_lo = a.l3.toNat * scalar52RModL.l2.toNat)
    (b32 : a.l3.toNat * scalar52RModL.l2.toNat < 2 ^ 104)
    (hp33_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l3.toNat * (4503599627370495#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p33_hi)
    (hp42_lo_eq : a.l4 * 4503599278581019#64 = p42_lo)
    (hp43_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l4.toNat * (4503599627370495#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p43_hi)
    (hs3 : pair128 s3_hi s3_lo =
      a.l1.toNat * scalar52RModL.l2.toNat + a.l0.toNat * scalar52RModL.l3.toNat +
        a.l2.toNat * scalar52RModL.l1.toNat + a.l3.toNat * scalar52RModL.l0.toNat)
    (bs3 : a.l1.toNat * scalar52RModL.l2.toNat + a.l0.toNat * scalar52RModL.l3.toNat +
        a.l2.toNat * scalar52RModL.l1.toNat + a.l3.toNat * scalar52RModL.l0.toNat <
      2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104)
    (hs4 : pair128 s4_hi s4_lo =
      a.l1.toNat * scalar52RModL.l3.toNat + a.l0.toNat * scalar52RModL.l4.toNat)
    (bs4 : a.l1.toNat * scalar52RModL.l3.toNat + a.l0.toNat * scalar52RModL.l4.toNat < 2 ^ 104 + 2 ^ 104)
    (hs5a_lo_eq : a.l2 * 4503599627370495#64 + a.l1 * 17592186044415#64 = s5a_lo)
    (hs5a_c_eq : evalOvfPred .addU .w64 (a.l2 * 4503599627370495#64) (a.l1 * 17592186044415#64) = s5a_c)
    (hw_n0_eq : p00_lo * 1439961107955227#64 = w_n0)
    (hn0_eq : w_n0 &&& 4503599627370495#64 = n0) (hn0_lt : n0.toNat < 2 ^ 52)
    (hw3_52 : w3_16 <<< 52 = a.l4 <<< 52)
    (hw3_mul : w3_16 <<< 44 - a.l4 = a.l4 * 17592186044415#64)
    (hbs_val : leBytesToNat bs = scalar52Val a) :
    let callees := [reduceBbCallee onExit pl]
    ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 s4_lo)) ∗
      ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 s3_lo)) ∗
        ptsTo (ab 0) .full (AsmCore.leBytes64 s2_lo) ∗
          ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 v3) ∗
            ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 v4) ∗
              ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 p00_lo) ∗
                ptsTo (ab 0 + 56#64) .full (AsmCore.leBytes64 p00_hi) ∗
                  ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 v7) ∗
                    ptsTo (ab 0 + 72#64) .full (AsmCore.leBytes64 a0) ∗
                      ptsTo (ab 0 + 64#64) .full (AsmCore.leBytes64 w3_16) ∗
                        (ScalarReduceLoadedCtx pl ∗ ptsTo a1 dq bs ∗ ptsToUninit a0 32) ∗
                          ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ emp ⊢
    wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased
        (Arm64ExtCallee.progOf 14 0 c25519ScalarReduce_l1
          (ProofLib.Arm64.V4.FrameChunksAbLayout c25519ScalarReduce_hints.frameSize c25519ScalarReduce_hints.chunks))
        (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) {} fun o _ => onExit o)
      .erased (Arm64ExtCallee.envCtxOf 14 (pl.atomAddr redAtom.id) callees (reduceRoSymAddr pl)) {}
      c25519ScalarReduce_l1 ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarReduce_l1.allocas ab ∗
        matchGprList 0 rets fun _ => ptsTo a1 dq bs ∗ ptsTo a0 .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))))
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarReduce_l1.allocas ab ∗
        matchGprList 0 rets fun _ => ptsTo a1 dq bs ∗ ptsTo a0 .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))))
      (fun o _ => onExit o) 2
      [Val.int .w64 a.l2, Val.int .w64 p43_hi, Val.int .w64 4503599278581019#64,
       Val.int .w64 w_n0, Val.int .w64 s1_hi, Val.int .w64 p00_lo,
       Val.int .w64 a.l4, Val.int .w64 p14_hi, Val.int .w64 w3_16,
       Val.int .w64 (a.l2 <<< 44), Val.int .w64 (a.l3 <<< 52),
       Val.int .w64 p24_hi, Val.int .w64 s1_lo, Val.int .w64 17592186044415#64,
       Val.int .w64 s3_hi, Val.int .w64 s2_hi, Val.int .w64 (ab 0 + 80#64),
       Val.int .w64 s4_hi, Val.bool s5a_c, Val.int .w64 n0, Val.int .w64 p33_hi,
       Val.int .w64 s5a_lo, Val.int .w64 a.l3, Val.int .w64 p32_lo,
       Val.int .w64 p32_hi, Val.int .w64 108964879913965#64, Val.int .w64 p23_hi,
       Val.int .w64 p42_lo] := by
  intro callees
  -- Block 2
  prog_steps_block
  rw [hw3_52, lsl52_sub_eq_mul_mask52 a.l3 _ rfl, lsl44_sub_eq_mul_mask44 a.l2 _ rfl,
    lsl52_sub_eq_mul_mask52 a.l4 _ rfl, lsl44_sub_eq_mul_mask44 a.l3 _ rfl]
  have ⟨hp24, b24⟩ := v5_pair128_mul_const_lt hl2 hp24_hi_eq.symm rfl hR4_val
  have ⟨hp33, b33⟩ := v5_pair128_mul_const_lt hl3 hp33_hi_eq.symm rfl hR3_val
  have ⟨hp34, b34⟩ := v5_pair128_mul_const_lt hl3 rfl rfl hR4_val
  have ⟨hp42, b42⟩ := v5_pair128_mul_const_lt hl4 rfl hp42_lo_eq.symm hR2_val
  have ⟨hp43, b43⟩ := v5_pair128_mul_const_lt hl4 hp43_hi_eq.symm rfl hR3_val
  have ⟨hs5a, bs5a⟩ := v5_adc_step_lt (hi := evalAdc ProofLib.V4.W.w64 p23_hi p14_hi s5a_c)
    hp23 hp14 b23 b14 (by decide +kernel) (by rw [hs5a_c_eq]) hs5a_lo_eq.symm
  gen_adc s5_hi s5_lo hs5 bs5 hs5a hp32 bs5a b32 (evalAdc ProofLib.V4.W.w64 p23_hi p14_hi s5a_c) p32_hi s5a_lo p32_lo
  gen_adc s6a_hi s6a_lo hs6a bs6a hp33 hp24 b33 b24 p33_hi p24_hi (a.l3 * 4503599627370495#64) (a.l2 * 17592186044415#64)
  gen_adc s6_hi s6_lo hs6 bs6 hs6a hp42 bs6a b42 s6a_hi (BitVec.ofNat ProofLib.V4.W.w64.bits (a.l4.toNat * (4503599278581019#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) s6a_lo p42_lo
  gen_adc s7_hi s7_lo hs7 bs7 hp43 hp34 b43 b34 p43_hi (BitVec.ofNat ProofLib.V4.W.w64.bits (a.l3.toNat * (17592186044415#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) (a.l4 * 4503599627370495#64) (a.l3 * 17592186044415#64)
  -- Col 0
  have ⟨hm00, bm00⟩ := v5_pair128_mul_const_lt hn0_lt rfl rfl hL0_val
  gen_adc c0_hi c0_lo hc0 bc0 hm00 hp00 bm00 b00 (BitVec.ofNat ProofLib.V4.W.w64.bits (n0.toNat * (671914833335277#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) p00_hi (n0 * 671914833335277#64) p00_lo
  generalize hq0_eq : c0_lo >>> 52 ||| c0_hi <<< 12 = q0
  have ⟨he0, hq0_lt⟩ := v5_mont_div52_col0 hp00 hn0_eq.symm hw_n0_eq.symm hq0_eq.symm hc0 b00 bm00
  have hq0_lt' : q0.toNat < 2 ^ 56 := by dsimp only [pair128] at hq0_lt; omega
  -- Col 1
  have ⟨hm01, bm01⟩ := v5_pair128_mul_const_lt hn0_lt rfl rfl hL1_val
  gen_adc c1a_hi c1a_lo hc1a bc1a hs1 hm01 bs1 bm01 s1_hi (BitVec.ofNat ProofLib.V4.W.w64.bits (n0.toNat * (3916664325105025#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) s1_lo (n0 * 3916664325105025#64)
  generalize hc1b_hi_eq : (if (!evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 c1a_lo q0) = true then c1a_hi else c1a_hi + 1#64) = c1b_hi
  generalize hc1b_lo_eq : c1a_lo + q0 = c1b_lo
  have ⟨hc1b, bc1b⟩ := v5_cinc_step_lt hc1a rfl bc1a hq0_lt' (by decide +kernel) hc1b_hi_eq.symm hc1b_lo_eq.symm
  generalize hw_n1_eq : c1b_lo * 1439961107955227#64 = w_n1
  generalize hn1_eq : w_n1 &&& 4503599627370495#64 = n1
  have hn1_lt : n1.toNat < 2 ^ 52 := hn1_eq ▸ mask52_lt _
  have ⟨hm10, bm10⟩ := v5_pair128_mul_const_lt hn1_lt rfl rfl hL0_val
  gen_adc c1_hi c1_lo hc1 bc1 hm10 hc1b bm10 bc1b (BitVec.ofNat ProofLib.V4.W.w64.bits (n1.toNat * (671914833335277#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) c1b_hi (n1 * 671914833335277#64) c1b_lo
  generalize hq1_lo_eq : c1_lo >>> 52 ||| c1_hi <<< 12 = q1_lo
  -- Col 2 partial
  have ⟨hm02, bm02⟩ := v5_pair128_mul_const_lt hn0_lt rfl rfl hL2_val
  gen_adc c2a_hi c2a_lo hc2a bc2a hs2 hm02 bs2 bm02 s2_hi (BitVec.ofNat ProofLib.V4.W.w64.bits (n0.toNat * (1367801#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) s2_lo (n0 * 1367801#64)
  generalize hp20_hi_eq : evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 a.l2 4302102966953709#64 = p20_hi
  have ⟨hp20, b20⟩ := v5_pair128_mul_const_lt hl2 hp20_hi_eq.symm rfl hR0_val
  generalize hc2b_lo_eq : c2a_lo + a.l2 * 4302102966953709#64 = c2b_lo
  generalize hc2b_c_eq : evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 c2a_lo (a.l2 * 4302102966953709#64) = c2b_c
  generalize hm11_lo_eq : n1 * 3916664325105025#64 = m11_lo
  generalize hp22_lo_eq : a.l2 * 4503599278581019#64 = p22_lo
  have hq0_p : pair128 0#64 q0 = q0.toNat := by dsimp only [pair128]; simp
  exact reduce_blk3_ok hl2 hl3 hl4 hn0_eq hw_n1_eq hn1_eq hn1_lt hq1_lo_eq
    hc1b bc1b hc1 bm10 hc2a bc2a hp20 b20 hc2b_lo_eq hc2b_c_eq hm11_lo_eq hp22_lo_eq
    hs3 bs3 hs4 bs4 hs5 bs5 hs6 bs6 hs7 bs7 hw3_mul hbs_val
    (fun hn2_lt hn3_lt hn4_lt he1 he2 he3 he4 he5 he6 he7 he8 =>
      cios_montgomery_mod_spec hn0_lt hn1_lt hn2_lt hn3_lt hn4_lt
        (mul_lt_pow2_260_edOrderL_of_canonical_right ha_bnd.toLimbs52 scalar52RModL_canonical)
        he0 (by rw [he1, hq0_p])
        (he2.trans (by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]))
        (he3.trans (by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]))
        (he4.trans (by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]))
        (he5.trans (by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]))
        (he6.trans (by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]))
        (he7.trans (by simp only [Nat.add_assoc, Nat.add_comm]))
        he8)

set_option maxHeartbeats 400000 in
/-- Atom-addressed `AbiCallOk` contract for `<Scalar>::reduce` via ProofLib V5 (`MidProg`). -/
theorem scalar_reduce_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id)
      (ScalarReduceLoadedCtx pl)
      (scalarReduceSpec outPtr inPtr dq bs) := by
  let callees := [reduceBbCallee onExit pl]
  have hEntryCc : c25519ScalarReduce_ccTable.lookup 0 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false) := by
    decide +kernel
  have hLinked := arm64ProgLinked_midFn_ext (entrySym := 14) (entryCcId := 0)
    (entryAddr := pl.atomAddr redAtom.id) (entryStack := 192)
    (fn := c25519ScalarReduce_l1) (callees := callees) (extraSymAddr := reduceRoSymAddr pl)
    hEntryCc
    (by dsimp only [List.map, callees, reduceBbCallee, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (by dsimp only [List.map, callees, reduceBbCallee, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (fun envCtx hSym _ _ hEnvCalls =>
      arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit redAtom pl (ScalarReduceLoadedCtx pl)
        c25519ScalarReduce_ccTable c25519ScalarReduce_cc c25519ScalarReduce_hints
        c25519ScalarReduce_l1 envCtx 16
        (fun d => Arm64ExtCallee.stackOf 14 192 callees d.sym)
        rfl (fun _ h => h)
        (by unfold ScalarReduceLoadedCtx; sep_cancel)
        (redAtom_veneers pl hpl)
        c25519ScalarReduce_atom_ok c25519ScalarReduce_no_tpidr
        (fun d hd => by
          dsimp only [c25519ScalarReduce_hints] at hd
          rcases List.mem_singleton.mp hd with rfl
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          dsimp only [c25519ScalarReduce_hints] at hd
          rcases List.mem_singleton.mp hd with rfl
          refine ⟨rfl, rfl, ?_⟩
          have hbb := hpl.sym_black_box
          dsimp only [subtleBlackBoxU8Sym] at hbb
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
            Arm64ExtCallee.symAddrOf, callees, reduceBbCallee, Arm64ExtCallee.ofAbiCallOk,
            List.foldr, beq_self_eq_true, ↓reduceIte]
          exact hbb)
        (hDataRefs := fun d hd => by
          rw [hSym]
          dsimp only [c25519ScalarReduce_hints] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [Arm64ExtCallee.symAddrOf, callees, reduceBbCallee, Arm64ExtCallee.ofAbiCallOk,
              List.foldr, reduceRoSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase];
             simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)))
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 14)
    (abiSpec := scalarReduceSpec outPtr inPtr dq bs) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by dsimp only [Arm64ExtCallee.stackOf, callees, reduceBbCallee, Arm64ExtCallee.ofAbiCallOk,
          List.foldr, scalarReduceSpec]; exact Nat.le_refl 192)
    (fun xs => match xs with
      | [a0, a1] =>
          ⌜a0 = outPtr ∧ a1 = inPtr ∧ bs.length = 32 ∧
            inPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo inPtr dq bs ∗ ptsToUninit outPtr 32
      | _ => ⌜False⌝)
    (fun _ _ => ptsTo inPtr dq bs ∗ ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL)))
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [a0, a1] =>
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜a0 = outPtr ∧ a1 = inPtr ∧ bs.length = 32 ∧
              inPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
            (ScalarReduceLoadedCtx pl ∗ ptsTo inPtr dq bs ∗ ptsToUninit outPtr 32)) ?_
          refine AtomSep.pure_sepConj_elim_left ?_
          rintro ⟨rfl, rfl, hlen, hin, hout⟩
          obtain ⟨w0, w1, w2, w3, hbs_eq⟩ := exists_u64x4_of_len32 hlen
          obtain ⟨hrl0, hrl1, hrl2, hrl3, hrl4⟩ := red_limbs_eq w0 w1 w2 w3
          dsimp only at hrl0 hrl1 hrl2 hrl3 hrl4
          generalize ha_eq : wideLoW64 w0 w1 w2 w3 0#64 = a at hrl0 hrl1 hrl2 hrl3 hrl4
          have ha_bnd : Scalar52Bounded a := ha_eq ▸ wideLoW64_zero_bounded w0 w1 w2 w3
          have hl0 := ha_bnd.1; have hl1 := ha_bnd.2.1; have hl2 := ha_bnd.2.2.1; have hl3 := ha_bnd.2.2.2.1
          have hl4 : a.l4.toNat < 2 ^ 52 := Nat.lt_trans ha_bnd.2.2.2.2 (by decide +kernel)
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
            (Entails.of_eq (by rw [hbs_eq, ptsTo_inBytes_eq w0 w1 w2 w3])))) ?_
          dsimp only [inBytesSplit]
          prog_inline
          intro ab _
          prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
          -- Block 0
          prog_steps_block
          rw [hrl0, hrl1]
          generalize hp00_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l0.toNat * (4302102966953709#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p00_hi
          generalize hp00_lo_eq : a.l0 * 4302102966953709#64 = p00_lo
          generalize hp01_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l0.toNat * (1049714374468698#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p01_hi
          generalize hp02_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l0.toNat * (4503599278581019#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p02_hi
          generalize hp02_lo_eq : a.l0 * 4503599278581019#64 = p02_lo
          generalize hp03_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l0.toNat * (4503599627370495#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p03_hi
          generalize hp10_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l1.toNat * (4302102966953709#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p10_hi
          generalize hp11_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l1.toNat * (1049714374468698#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p11_hi
          generalize hp12_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l1.toNat * (4503599278581019#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p12_hi
          generalize hp12_lo_eq : a.l1 * 4503599278581019#64 = p12_lo
          generalize hp13_hi_eq : evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64 a.l1 4503599627370495#64 = p13_hi
          generalize hs1_hi_eq : evalAdc ProofLib.V4.W.w64 p10_hi p01_hi (evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 (a.l1 * 4302102966953709#64) (a.l0 * 1049714374468698#64)) = s1_hi
          generalize hs1_lo_eq : a.l1 * 4302102966953709#64 + a.l0 * 1049714374468698#64 = s1_lo
          generalize hs2_lo_eq : a.l1 * 1049714374468698#64 + p02_lo = s2_lo
          generalize hs2_c_eq : evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 (a.l1 * 1049714374468698#64) p02_lo = s2_c
          have ⟨hp00, b00⟩ := v5_pair128_mul_const_lt hl0 hp00_hi_eq.symm hp00_lo_eq.symm hR0_val
          have ⟨hp01, b01⟩ := v5_pair128_mul_const_lt hl0 hp01_hi_eq.symm rfl hR1_val
          have ⟨hp02, b02⟩ := v5_pair128_mul_const_lt hl0 hp02_hi_eq.symm hp02_lo_eq.symm hR2_val
          have ⟨hp10, b10⟩ := v5_pair128_mul_const_lt hl1 hp10_hi_eq.symm rfl hR0_val
          have ⟨hp11, b11⟩ := v5_pair128_mul_const_lt hl1 hp11_hi_eq.symm rfl hR1_val
          have ⟨hp12, b12⟩ := v5_pair128_mul_const_lt hl1 hp12_hi_eq.symm hp12_lo_eq.symm hR2_val
          have ⟨hs1, bs1⟩ := v5_adc_step_lt hp10 hp01 b10 b01 (by decide +kernel) hs1_hi_eq.symm hs1_lo_eq.symm
          -- Block 1
          prog_steps_block
          have hraw2_52 : (((BitVec.zeroExtend 64 (BitVec.extractLsb' 40 8 w1) <<< 40 |||
              BitVec.zeroExtend 64 (BitVec.extractLsb' 48 8 w1) <<< 48 |||
              BitVec.zeroExtend 64 (BitVec.extractLsb' 56 8 w1) <<< 56) >>> 40 |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 w2) <<< 24) <<< 52) = a.l2 <<< 52 := by
            rw [← hrl2]; exact (shl_mask52 _).1
          have hraw2_44 : (((BitVec.zeroExtend 64 (BitVec.extractLsb' 40 8 w1) <<< 40 |||
              BitVec.zeroExtend 64 (BitVec.extractLsb' 48 8 w1) <<< 48 |||
              BitVec.zeroExtend 64 (BitVec.extractLsb' 56 8 w1) <<< 56) >>> 40 |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 w2) <<< 24) <<< 44) = a.l2 <<< 44 := by
            rw [← hrl2]; exact (shl_mask52 _).2
          have hw0_52 : BitVec.zeroExtend 64 (BitVec.truncate 32 w0) <<< 52 = a.l0 <<< 52 := by
            rw [← ha_eq]; dsimp only [wideLoW64]; exact (shl_trunc32_mask52 w0).1
          have hw0_44 : BitVec.zeroExtend 64 (BitVec.truncate 32 w0) <<< 44 = a.l0 <<< 44 := by
            rw [← ha_eq]; dsimp only [wideLoW64]; exact (shl_trunc32_mask52 w0).2
          rw [hrl2, hrl3, hrl4, hraw2_52, hraw2_44, hw0_52, hw0_44,
            lsl52_sub_eq_mul_mask52 a.l0 _ rfl, lsl44_sub_eq_mul_mask44 a.l0 _ rfl,
            lsl52_sub_eq_mul_mask52 a.l1 _ rfl, lsl44_sub_eq_mul_mask44 a.l1 _ rfl,
            lsl52_sub_eq_mul_mask52 a.l2 _ rfl]
          -- Re-merge the 16 input-byte atoms back into `ptsTo a1 dq bs` for Blocks 2..6
          have hmerge : inBytesSplit a1 dq w0 w1 w2 w3 = ptsTo a1 dq bs := by
            rw [hbs_eq, ptsTo_inBytes_eq w0 w1 w2 w3]
          dsimp only [inBytesSplit] at hmerge
          rw [hmerge]
          generalize hs2_hi_eq : evalAdc ProofLib.V4.W.w64 p11_hi p02_hi s2_c = s2_hi
          have ⟨hs2, bs2⟩ := v5_adc_step_lt hp11 hp02 b11 b02 (by decide +kernel) (hs2_c_eq ▸ hs2_hi_eq.symm) hs2_lo_eq.symm
          have ⟨hp03, b03⟩ := v5_pair128_mul_const_lt hl0 hp03_hi_eq.symm rfl hR3_val
          have ⟨hp04, b04⟩ := v5_pair128_mul_const_lt hl0 rfl rfl hR4_val
          have ⟨hp13, b13⟩ := v5_pair128_mul_const_lt hl1 hp13_hi_eq.symm rfl hR3_val
          generalize hp14_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l1.toNat * (17592186044415#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p14_hi
          have ⟨hp14, b14⟩ := v5_pair128_mul_const_lt hl1 hp14_hi_eq.symm rfl hR4_val
          have ⟨hp21, b21⟩ := v5_pair128_mul_const_lt hl2 rfl rfl hR1_val
          generalize hp23_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l2.toNat * (4503599627370495#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p23_hi
          have ⟨hp23, b23⟩ := v5_pair128_mul_const_lt hl2 hp23_hi_eq.symm rfl hR3_val
          generalize hp24_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l2.toNat * (17592186044415#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p24_hi
          have ⟨hp30, b30⟩ := v5_pair128_mul_const_lt hl3 rfl rfl hR0_val
          gen_mul p32_hi p32_lo hp32 b32 hl3 hR2_val a.l3 4503599278581019#64
          generalize hp33_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l3.toNat * (4503599627370495#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p33_hi
          generalize hp42_lo_eq : a.l4 * 4503599278581019#64 = p42_lo
          generalize hp43_hi_eq : BitVec.ofNat ProofLib.V4.W.w64.bits (a.l4.toNat * (4503599627370495#64).toNat / 2 ^ ProofLib.V4.W.w64.bits) = p43_hi
          gen_adc s3a_hi s3a_lo hs3a bs3a hp12 hp03 b12 b03 p12_hi p03_hi p12_lo (a.l0 * 4503599627370495#64)
          gen_adc s3b_hi s3b_lo hs3b bs3b hs3a hp21 bs3a b21 s3a_hi (BitVec.ofNat ProofLib.V4.W.w64.bits (a.l2.toNat * (1049714374468698#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) s3a_lo (a.l2 * 1049714374468698#64)
          gen_adc s3_hi s3_lo hs3 bs3 hs3b hp30 bs3b b30 s3b_hi (BitVec.ofNat ProofLib.V4.W.w64.bits (a.l3.toNat * (4302102966953709#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) s3b_lo (a.l3 * 4302102966953709#64)
          gen_adc s4_hi s4_lo hs4 bs4 hp13 hp04 b13 b04 p13_hi (BitVec.ofNat ProofLib.V4.W.w64.bits (a.l0.toNat * (17592186044415#64).toNat / 2 ^ ProofLib.V4.W.w64.bits)) (a.l1 * 4503599627370495#64) (a.l0 * 17592186044415#64)
          generalize hs5a_lo_eq : a.l2 * 4503599627370495#64 + a.l1 * 17592186044415#64 = s5a_lo
          generalize hs5a_c_eq : evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 (a.l2 * 4503599627370495#64) (a.l1 * 17592186044415#64) = s5a_c
          generalize hw_n0_eq : p00_lo * 1439961107955227#64 = w_n0
          generalize hn0_eq : w_n0 &&& 4503599627370495#64 = n0
          have hn0_lt : n0.toNat < 2 ^ 52 := hn0_eq ▸ mask52_lt _
          -- Block 2 -> Block 6
          have hw3_52 : BitVec.zeroExtend 64 (BitVec.truncate 32 (w3 >>> 16)) <<< 52 = a.l4 <<< 52 := by
            rw [← ha_eq, wideLoW64_zero_l4]; exact (shl_trunc32_ushr16 w3).1
          have hw3_mul : BitVec.zeroExtend 64 (BitVec.truncate 32 (w3 >>> 16)) <<< 44 - a.l4 = a.l4 * 17592186044415#64 := by
            rw [(shl_trunc32_ushr16 w3).2, ← wideLoW64_zero_l4 w0 w1 w2 w3, ha_eq]
            exact lsl44_sub_eq_mul_mask44 a.l4 a.l4 rfl
          have hbs_val : leBytesToNat bs = scalar52Val a := by
            rw [hbs_eq, leBytesToNat_leBytes64_x4_eq, ha_eq]
          exact reduce_blk2_ok ha_bnd hl2 hl3 hl4 hp00 b00 hs1 bs1 hs2 bs2 hp14 b14 hp23 b23
            hp24_hi_eq hp32 b32 hp33_hi_eq hp42_lo_eq hp43_hi_eq hs3 bs3 hs4 bs4
            hs5a_lo_eq hs5a_c_eq hw_n0_eq hn0_eq hn0_lt hw3_52 hw3_mul hbs_val)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, reduceBbCallee,
    Arm64ExtCallee.ofAbiCallOk] using hRes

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
  let redCallee : Arm64ExtCallee onExit (ScalarReduceLoadedCtx pl) c25519ScalarFromBytesModOrder_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 2 0 (pl.atomAddr redAtom.id)
      (fun xs => match xs with
        | [a0, a1] =>
            ⌜a0 = sretPtr ∧ a1 = inPtr ∧ bs.length = 32 ∧
              inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
            ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32
        | _ => ⌜False⌝)
      (fun _ _ => ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL)))
      (fun _ => Entails.rfl)
      (fun _ _ => Entails.rfl)
      (scalar_reduce_atom_ok onExit pl sretPtr inPtr dq bs hpl)
      (by decide +kernel)
  refine abiCallOk_of_midFn_ext_sret_first 1 0 1 c25519ScalarFromBytesModOrder_l1 [redCallee] 192
    (fun sret xs => match xs with
      | [a0] =>
          ⌜a0 = inPtr ∧ sret = sretPtr ∧ bs.length = 32 ∧
            inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ => ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL)))
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit fromBytesAtom pl (ScalarReduceLoadedCtx pl)
        c25519ScalarFromBytesModOrder_ccTable c25519ScalarFromBytesModOrder_cc
        c25519ScalarFromBytesModOrder_hints c25519ScalarFromBytesModOrder_l1 envCtx 192
        (fun d => Arm64ExtCallee.stackOf 1 192 [redCallee] d.sym)
        rfl (fun _ h => h)
        (by unfold ScalarReduceLoadedCtx; sep_cancel)
        (fromBytesAtom_veneers pl hpl)
        c25519ScalarFromBytesModOrder_atom_ok c25519ScalarFromBytesModOrder_no_tpidr
        (fun d hd => by
          dsimp only [c25519ScalarFromBytesModOrder_hints] at hd
          rcases List.mem_singleton.mp hd with rfl
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          dsimp only [c25519ScalarFromBytesModOrder_hints] at hd
          rcases List.mem_singleton.mp hd with rfl
          refine ⟨rfl, rfl, ?_⟩
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
            Arm64ExtCallee.symAddrOf, redCallee, Arm64ExtCallee.ofAbiCallOk,
            List.foldr, beq_self_eq_true, ↓reduceIte]; rfl))
    (fun sret xs hLen => by
      match xs with
      | [a0] =>
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜a0 = inPtr ∧ sret = sretPtr ∧ bs.length = 32 ∧
              inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
            (ScalarReduceLoadedCtx pl ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32)) ?_
          refine AtomSep.pure_sepConj_elim_left ?_
          rintro ⟨rfl, rfl, hlen, hin, hsret⟩
          prog_inline
          intro ab _
          prog_steps
          prog_ext_call! => _
          dsimp only [matchGprList]; sep_cancel)
    (by decide +kernel) rfl (Nat.le_refl 192)
    (by dsimp only [List.map, redCallee, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (by dsimp only [List.map, redCallee, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)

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
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (AtomSep.pure_sepConj_intro_left ⟨hx0, hx8, hlen, hin_bnd, hsret_bnd⟩ Entails.rfl)))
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
  exact sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ huninit) (AtomSep.bupd_frame_r _ _))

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
