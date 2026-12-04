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
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage1
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage2

/-!
# Verification of `Scalar::reduce` & `Scalar::from_bytes_mod_order` (`ScalarReduce`)

Proves `0-sorry` `AbiCallOk` and symbol-addressed contracts for
`<curve25519_dalek::scalar::Scalar>::reduce` (`435` instructions: 32-byte unpacking, specialized
CIOS Montgomery multiplication by `R mod edOrderL`, constant-time `u - edOrderL` selection via
`subtle::black_box::<u8>`, and 13-constant AdvSIMD `ushl` + `uzp1` byte packing) and
`<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order` (`3`-instruction tail-call wrapper),
plus `scalar_from_bytes_mod_order_uninit_ok` matching `Protocol.DefsSpecsCrypto.scalarModCallSpec`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches ReachesAt Entails
  CalleeSavedPreserved regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
  sepConj_mono_right sepExists_mono bupd_frame_l bupd_sepExists
  stackFrame_ptsTo_to_uninit_len step_atom_tail_jump26_conseq)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded RelocSite relocSiteAt)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  list_len32_expand subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val Scalar52Canonical scalar52RModL
  uxtb_uxtb_eq condSubL_spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  with_roData_u128 uzp1_tree_leBytes128 dup2d_eq_append dup2d_eq_append_simp
  zext128_eq_append ins2d_1_append ins2d_1_append_zext
  lane64_zipSimdLanes_64 append_zero64_ushr_trunc64
  scalar52PackedList scalar52PackedList_eq_natToLeBytes32
  limbsFromBytes32 scalar52Val_limbsFromBytes32)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage1 (
  apply_chunk close_chunk ex_intro ptsTo_pair64_split bv64_ofFin_eq_ofNat bv128_ofFin_eq_ofNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage2 (
  reduce_out_eq_mod reduce_to_black_box_reaches)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom
  cst16_off400Atom cst16_off410Atom cst16_off420Atom cst16_off430Atom
  cst16_off440Atom cst16_off450Atom cst16_off460Atom cst16_off470Atom
  cst16_off480Atom cst16_off490Atom cst16_off4a0Atom cst16_off4b0Atom
  cst16_off4c0Atom)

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

theorem scalarReduceSpec_frameX16 (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (scalarReduceSpec outPtr inPtr dq bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem scalarReduceSpec_frameX30 (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (scalarReduceSpec outPtr inPtr dq bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

theorem scalarFromBytesModOrderSpec_frameX16 (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    (scalarFromBytesModOrderSpec inPtr sretPtr dq bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem scalarFromBytesModOrderSpec_frameX30 (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    (scalarFromBytesModOrderSpec inPtr sretPtr dq bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

/-! ## 2. AdvSIMD `ushl` + `uzp1` Byte-Packing & Mask-52 Lemmas -/

private theorem cst400_eq : 0xfffffffffffffffc0000000000000000#128 = (0xfffffffffffffffc#64 ++ 0#64) := id rfl
private theorem cst410_eq : 0x0000000000000000ffffffffffffffd4#128 = (0#64 ++ 0xffffffffffffffd4#64) := id rfl
private theorem cst420_eq : 0xfffffffffffffff0fffffffffffffff8#128 = (0xfffffffffffffff0#64 ++ 0xfffffffffffffff8#64) := id rfl
private theorem cst430_eq : 0xffffffffffffffdcffffffffffffffe4#128 = (0xffffffffffffffdc#64 ++ 0xffffffffffffffe4#64) := id rfl
private theorem cst440_eq : 0xffffffffffffffecfffffffffffffff4#128 = (0xffffffffffffffec#64 ++ 0xfffffffffffffff4#64) := id rfl
private theorem cst450_eq : 0xffffffffffffffe8fffffffffffffff0#128 = (0xffffffffffffffe8#64 ++ 0xfffffffffffffff0#64) := id rfl
private theorem cst460_eq : 0xfffffffffffffff80000000000000000#128 = (0xfffffffffffffff8#64 ++ 0#64) := id rfl
private theorem cst470_eq : 0xffffffffffffffd8ffffffffffffffe0#128 = (0xffffffffffffffd8#64 ++ 0xffffffffffffffe0#64) := id rfl
private theorem cst480_eq : 0x0000000000000000ffffffffffffffd8#128 = (0#64 ++ 0xffffffffffffffd8#64) := id rfl
private theorem cst490_eq : 0xffffffffffffffe0ffffffffffffffe8#128 = (0xffffffffffffffe0#64 ++ 0xffffffffffffffe8#64) := id rfl
private theorem cst4a0_eq : 0xffffffffffffffe4ffffffffffffffec#128 = (0xffffffffffffffe4#64 ++ 0xffffffffffffffec#64) := id rfl
private theorem cst4b0_eq : 0xfffffffffffffff4fffffffffffffffc#128 = (0xfffffffffffffff4#64 ++ 0xfffffffffffffffc#64) := id rfl
private theorem cst4c0_eq : 0xffffffffffffffd4ffffffffffffffdc#128 = (0xffffffffffffffd4#64 ++ 0xffffffffffffffdc#64) := id rfl

private theorem ubfx_48_4_norm' (x : BitVec 64) :
    (x >>> 48 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) = (x >>> 48 &&& 15#64) := id rfl

private theorem dup2d_append_zero (x : BitVec 64) :
    Arm64.mapSimdLanes true 64 0#128 (fun _ => (0#64 ++ x) &&& 0xffffffffffffffff#128) = (x ++ x) := by
  rw [← zext128_eq_append x]; exact dup2d_eq_append_simp x

private abbrev ushl2d (v c : BitVec 128) : BitVec 128 :=
  Arm64.zipSimdLanes true 64 v c fun a b =>
    if 0 ≤ (b.truncate 8).toInt then
      if 64 ≤ (b.truncate 8).toInt.toNat then 0#128
      else a <<< (b.truncate 8).toInt.toNat &&& 0xffffffffffffffff#128
    else
      if 64 ≤ (-(b.truncate 8).toInt).toNat then 0#128
      else a >>> (-(b.truncate 8).toInt).toNat

private theorem sh0_eq : (BitVec.truncate 8 (0#64 ++ 0#64)).toInt.toNat = 0 := by decide
private theorem sh4_eq : (-(BitVec.truncate 8 (0#64 ++ 0xfffffffffffffffc#64)).toInt).toNat = 4 := by decide
private theorem sh8_eq : (-(BitVec.truncate 8 (0#64 ++ 0xfffffffffffffff8#64)).toInt).toNat = 8 := by decide
private theorem sh12_eq : (-(BitVec.truncate 8 (0#64 ++ 0xfffffffffffffff4#64)).toInt).toNat = 12 := by decide
private theorem sh16_eq : (-(BitVec.truncate 8 (0#64 ++ 0xfffffffffffffff0#64)).toInt).toNat = 16 := by decide
private theorem sh20_eq : (-(BitVec.truncate 8 (0#64 ++ 0xffffffffffffffec#64)).toInt).toNat = 20 := by decide
private theorem sh24_eq : (-(BitVec.truncate 8 (0#64 ++ 0xffffffffffffffe8#64)).toInt).toNat = 24 := by decide
private theorem sh28_eq : (-(BitVec.truncate 8 (0#64 ++ 0xffffffffffffffe4#64)).toInt).toNat = 28 := by decide
private theorem sh32_eq : (-(BitVec.truncate 8 (0#64 ++ 0xffffffffffffffe0#64)).toInt).toNat = 32 := by decide
private theorem sh36_eq : (-(BitVec.truncate 8 (0#64 ++ 0xffffffffffffffdc#64)).toInt).toNat = 36 := by decide
private theorem sh40_eq : (-(BitVec.truncate 8 (0#64 ++ 0xffffffffffffffd8#64)).toInt).toNat = 40 := by decide
private theorem sh44_eq : (-(BitVec.truncate 8 (0#64 ++ 0xffffffffffffffd4#64)).toInt).toNat = 44 := by decide

private theorem trunc64_mask64_append0 (x : BitVec 64) :
    ((0#64 ++ x : BitVec 128) &&& 0xffffffffffffffff#128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm : (0xffffffffffffffff#128).getLsbD k = true := by
    have hall : ∀ i : Fin 64, (0xffffffffffffffff#128).getLsbD i.val = true := by decide
    exact hall ⟨k, hk⟩
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hm,
      BitVec.getLsbD_append]
  simp [hk]

private theorem trunc8_ushr_mask52_eq (x : BitVec 64) {sh : Nat} (hsh : sh ≤ 44) :
    (x >>> sh).truncate 8 = ((x &&& 0x000f_ffff_ffff_ffff#64) >>> sh).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm : (0x000f_ffff_ffff_ffff#64).getLsbD (sh + k) = true := by
    have hall : ∀ i : Fin 52, (0x000f_ffff_ffff_ffff#64).getLsbD i.val = true := by decide
    exact hall ⟨sh + k, by omega⟩
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hm]
  simp [hk]

private theorem trunc8_mask52_eq (x : BitVec 64) :
    x.truncate 8 = (x &&& 0x000f_ffff_ffff_ffff#64).truncate 8 := by
  simpa using trunc8_ushr_mask52_eq x (sh := 0) (by decide)

private theorem seam_mask52_eq (x y : BitVec 64) :
    (((x >>> 48 &&& 15#64) ||| (y <<< 4))).truncate 8 =
      (((((x &&& 0x000f_ffff_ffff_ffff#64) >>> 48) &&& 15#64) |||
        ((y &&& 0x000f_ffff_ffff_ffff#64) <<< 4))).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hall : ∀ i : Fin 52, (0x000f_ffff_ffff_ffff#64).getLsbD i.val = true := by decide
  have h15 : (15#64).getLsbD k = decide (k < 4) := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_and, h15]
  by_cases hk4 : k < 4
  · simp [hk, hk4, hall ⟨48 + k, by omega⟩]
  · simp [hk, hk4, hall ⟨k - 4, by omega⟩]

/-! ## 3. Post-`black_box` Epilogue (`0x558 -> 0x6cc`): Conditional Add `L` & NEON Packing -/

private abbrev rawPackedBytes (s0 s1 s2 s3 s4 : BitVec 64) : List (BitVec 8) :=
  [s0.truncate 8, (s0 >>> 8).truncate 8, (s0 >>> 16).truncate 8,
   (s0 >>> 24).truncate 8, (s0 >>> 32).truncate 8, (s0 >>> 40).truncate 8,
   (((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))).truncate 8,
   (s1 >>> 4).truncate 8, (s1 >>> 12).truncate 8, (s1 >>> 20).truncate 8,
   (s1 >>> 28).truncate 8, (s1 >>> 36).truncate 8, (s1 >>> 44).truncate 8,
   s2.truncate 8, (s2 >>> 8).truncate 8, (s2 >>> 16).truncate 8,
   (s2 >>> 24).truncate 8, (s2 >>> 32).truncate 8, (s2 >>> 40).truncate 8,
   (((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4))).truncate 8,
   (s3 >>> 4).truncate 8, (s3 >>> 12).truncate 8, (s3 >>> 20).truncate 8,
   (s3 >>> 28).truncate 8, (s3 >>> 36).truncate 8, (s3 >>> 44).truncate 8,
   s4.truncate 8, (s4 >>> 8).truncate 8, (s4 >>> 16).truncate 8,
   (s4 >>> 24).truncate 8, (s4 >>> 32).truncate 8, (s4 >>> 40).truncate 8]

private abbrev cst16PtsTo1 (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off400Atom.id) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off410Atom.id) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off420Atom.id) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off430Atom.id) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off440Atom.id) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off450Atom.id) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off490Atom.id) .discarded 0xffffffffffffffe0ffffffffffffffe8#128

private abbrev cst16PtsTo2 (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off460Atom.id) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off470Atom.id) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off480Atom.id) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off4a0Atom.id) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (pl.atomAddr cst16_off4b0Atom.id) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (pl.atomAddr cst16_off4c0Atom.id) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem close_chunk_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre : SepProp} {R : MachineRegs → SepProp} (rb : MachineRegs) (hR : Pre ⊢ R rb) :
    ReachesAt onExit pc pc Pre (sepExists R) :=
  Reaches.mono_post (fun _ => Carbon.sepConj_mono_right _ (Entails.trans hR (Carbon.sepExists_intro R rb)))
    (Reaches.refl onExit pc Pre)

private theorem reduce_pack_bytes_eq {a u d : Scalar52} {s0 s1 s2 s3 s4 : BitVec 64}
    (hu0 : u.l0.toNat < 2 ^ 52) (hu1 : u.l1.toNat < 2 ^ 52) (hu2 : u.l2.toNat < 2 ^ 52)
    (hu3 : u.l3.toNat < 2 ^ 52) (hu4 : u.l4.toNat < 2 ^ 46) (hU : scalar52Val u < 2 * edOrderL)
    (hmod : (scalar52Val u * pow2_260) % edOrderL = (scalar52Val a * scalar52Val scalar52RModL) % edOrderL)
    (hd0 : d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64) (hd1 : d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64)
    (hd2 : d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64) (hd3 : d.l3 = u.l3 + d.l2.sshiftRight 63)
    (hd4 : d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64)
    (hs0 : s0 = (d.l0 &&& 0x000f_ffff_ffff_ffff#64) + ((0#64 - ((d.l4 >>> 63).truncate 8).zeroExtend 64) &&& 0x2631a5cf5d3ed#64))
    (hs1 : s1 = ((0#64 - ((d.l4 >>> 63).truncate 8).zeroExtend 64) &&& 0xdea2f79cd6581#64) + (s0 >>> 52) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64))
    (hs2 : s2 = ((d.l2 &&& 0x000f_ffff_ffff_ffff#64) + ((0#64 - ((d.l4 >>> 63).truncate 8).zeroExtend 64) &&& 0x14def9#64)) + (s1 >>> 52))
    (hs3 : s3 = (d.l3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52))
    (hs4 : s4 = (d.l4 + ((0#64 - ((d.l4 >>> 63).truncate 8).zeroExtend 64) &&& 0x100000000000#64)) + (s3 >>> 52)) :
    rawPackedBytes s0 s1 s2 s3 s4 = natToLeBytes 32 (scalar52Val a % edOrderL) := by
  let out : Scalar52 :=
    ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
     s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  obtain ⟨hcan, hout_eq, _, _, _, _, _⟩ :=
    condSubL_spec hu0 hu1 hu2 hu3 hu4 hU hd0 hd1 hd2 hd3 hd4 rfl rfl rfl rfl (hmask := rfl)
      (hs0_def := hs0) (hs1_def := hs1) (hs2_def := hs2) (hs3_def := hs3) (hs4_def := hs4) (out := out) rfl
  have hout_val : scalar52Val out = scalar52Val a % edOrderL :=
    reduce_out_eq_mod hcan (by rw [hout_eq, Nat.mod_mul_mod, hmod])
  dsimp only [rawPackedBytes]
  rw [← hout_val, ← scalar52PackedList_eq_natToLeBytes32 hcan.1]
  dsimp only [scalar52PackedList, out]
  rw [trunc8_mask52_eq s0, trunc8_ushr_mask52_eq s0 (by decide), trunc8_ushr_mask52_eq s0 (by decide),
      trunc8_ushr_mask52_eq s0 (by decide), trunc8_ushr_mask52_eq s0 (by decide), trunc8_ushr_mask52_eq s0 (by decide),
      seam_mask52_eq s0 s1, trunc8_ushr_mask52_eq s1 (by decide), trunc8_ushr_mask52_eq s1 (by decide),
      trunc8_ushr_mask52_eq s1 (by decide), trunc8_ushr_mask52_eq s1 (by decide),
      trunc8_ushr_mask52_eq s1 (by decide), trunc8_ushr_mask52_eq s1 (by decide),
      trunc8_mask52_eq s2, trunc8_ushr_mask52_eq s2 (by decide), trunc8_ushr_mask52_eq s2 (by decide),
      trunc8_ushr_mask52_eq s2 (by decide), trunc8_ushr_mask52_eq s2 (by decide), trunc8_ushr_mask52_eq s2 (by decide),
      seam_mask52_eq s2 s3, trunc8_ushr_mask52_eq s3 (by decide), trunc8_ushr_mask52_eq s3 (by decide),
      trunc8_ushr_mask52_eq s3 (by decide), trunc8_ushr_mask52_eq s3 (by decide),
      trunc8_ushr_mask52_eq s3 (by decide), trunc8_ushr_mask52_eq s3 (by decide),
      trunc8_mask52_eq s4, trunc8_ushr_mask52_eq s4 (by decide), trunc8_ushr_mask52_eq s4 (by decide),
      trunc8_ushr_mask52_eq s4 (by decide), trunc8_ushr_mask52_eq s4 (by decide), trunc8_ushr_mask52_eq s4 (by decide)]

set_option maxHeartbeats 400000 in
private theorem reduce_epilogue1_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a u d : Scalar52)
    (hc400 : (pl.atomAddr cst16_off400Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off400Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc410 : (pl.atomAddr cst16_off410Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off410Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc420 : (pl.atomAddr cst16_off420Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off420Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc430 : (pl.atomAddr cst16_off430Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off430Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc440 : (pl.atomAddr cst16_off440Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off440Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc450 : (pl.atomAddr cst16_off450Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off450Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc490 : (pl.atomAddr cst16_off490Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off490Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr0 : rb.x0 = ((d.l4 >>> 63).truncate 8).zeroExtend 64)
    (hr19 : rb.x19 = 0xdea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr21 : rb.x21 = d.l0 &&& 0x000f_ffff_ffff_ffff#64) (hr22 : rb.x22 = 0x14def9#64) (hr23 : rb.x23 = d.l4)
    (hr24 : rb.x24 = d.l3 &&& 0x000f_ffff_ffff_ffff#64) (hr25 : rb.x25 = d.l1 &&& 0x000f_ffff_ffff_ffff#64)
    (hr26 : rb.x26 = d.l2 &&& 0x000f_ffff_ffff_ffff#64)
    (hu0 : u.l0.toNat < 2 ^ 52) (hu1 : u.l1.toNat < 2 ^ 52) (hu2 : u.l2.toNat < 2 ^ 52)
    (hu3 : u.l3.toNat < 2 ^ 52) (hu4 : u.l4.toNat < 2 ^ 46) (hU : scalar52Val u < 2 * edOrderL)
    (hmod : (scalar52Val u * pow2_260) % edOrderL = (scalar52Val a * scalar52Val scalar52RModL) % edOrderL)
    (hd0 : d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64) (hd1 : d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64)
    (hd2 : d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64) (hd3 : d.l3 = u.l3 + d.l2.sshiftRight 63)
    (hd4 : d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x558#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x5f8#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗ cst16PtsTo1 pl)
      (sepExists fun (rb1 : MachineRegs) => sepExists fun (s0 : BitVec 64) => sepExists fun (s1 : BitVec 64) =>
        sepExists fun (s2 : BitVec 64) => sepExists fun (s3 : BitVec 64) => sepExists fun (s4 : BitVec 64) =>
        ⌜rawPackedBytes s0 s1 s2 s3 s4 = natToLeBytes 32 (scalar52Val a % edOrderL) ∧
          rb1.sp = sp - 176#64 ∧ rb1.x29 = sp - 176#64 + 80#64 ∧
          rb1.x8 = s4 ∧ rb1.x9 = s3 ∧ rb1.x10 = ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)) ∧
          rb1.simd.v0 = (0xfffffffffffffffc#64 ++ 0#64) ∧ rb1.simd.v1 = (0#64 ++ 0xffffffffffffffd4#64) ∧
          rb1.simd.v2 = (0xfffffffffffffff0#64 ++ 0xfffffffffffffff8#64) ∧
          rb1.simd.v3 = ushl2d (s1 ++ s1) (0xffffffffffffffdc#64 ++ 0xffffffffffffffe4#64) ∧
          rb1.simd.v4 = ushl2d (s1 ++ s1) (0xffffffffffffffec#64 ++ 0xfffffffffffffff4#64) ∧
          rb1.simd.v5 = (s2 ++ s1) ∧ rb1.simd.v6 = (0xffffffffffffffe0#64 ++ 0xffffffffffffffe8#64) ∧
          rb1.simd.v7 = (s0 ++ s0) ∧ rb1.simd.v8 = rb.simd.v8 ∧ rb1.simd.v9 = rb.simd.v9 ∧
          rb1.simd.v10 = rb.simd.v10 ∧ rb1.simd.v11 = rb.simd.v11 ∧ rb1.simd.v12 = rb.simd.v12 ∧
          rb1.simd.v13 = rb.simd.v13 ∧ rb1.simd.v14 = rb.simd.v14 ∧ rb1.simd.v15 = rb.simd.v15 ∧
          rb1.simd.v16 = (s1 ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))) ∧ rb1.simd.v17 = (s2 ++ s2) ∧
          rb1.simd.v18 = (0xffffffffffffffe8#64 ++ 0xfffffffffffffff0#64)⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb1 ∗ cst16PtsTo1 pl) := by
  dsimp only [ReachesAt, cst16PtsTo1]
  rcases hc400 with ⟨_, _⟩; rcases hc410 with ⟨_, _⟩; rcases hc420 with ⟨_, _⟩; rcases hc430 with ⟨_, _⟩
  rcases hc440 with ⟨_, _⟩; rcases hc450 with ⟨_, _⟩; rcases hc490 with ⟨_, _⟩
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx0 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26
  sym_block to 0x568; simp only [uxtb_uxtb_eq]; sym_block to 0x590
  generalize hs0 : (d.l0 &&& 0x000f_ffff_ffff_ffff#64) + _ = s0
  sym_block to 0x5b8; generalize hs1 : (_ + (s0 >>> 52) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)) = s1
  sym_block to 0x5c8; generalize hs2 : (((d.l2 &&& 0x000f_ffff_ffff_ffff#64) + _) + (s1 >>> 52)) = s2
  sym_block to 0x5d4; generalize hs3 : ((d.l3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52)) = s3
  sym_block to 0x5f4; generalize hs4 : ((d.l4 + _) + (s3 >>> 52)) = s4
  sym_block to 0x5f8
  (conv in (regsOwn _) =>
    simp only [cst400_eq, cst410_eq, cst420_eq, cst430_eq, cst440_eq, cst450_eq, cst490_eq,
      ubfx_48_4_norm', dup2d_eq_append, dup2d_eq_append_simp, dup2d_append_zero, zext128_eq_append,
      ins2d_1_append, ins2d_1_append_zext, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  have hpack_eq := reduce_pack_bytes_eq hu0 hu1 hu2 hu3 hu4 hU hmod hd0 hd1 hd2 hd3 hd4
    hs0.symm hs1.symm hs2.symm hs3.symm hs4.symm
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine ex_intro s0 ?_; refine ex_intro s1 ?_; refine ex_intro s2 ?_; refine ex_intro s3 ?_; refine ex_intro s4 ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨hpack_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem reduce_epilogue2_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp s0 s1 s2 s3 s4 : BitVec 64)
    (hc460 : (pl.atomAddr cst16_off460Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off460Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc470 : (pl.atomAddr cst16_off470Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off470Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc480 : (pl.atomAddr cst16_off480Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off480Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc4a0 : (pl.atomAddr cst16_off4a0Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off4a0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc4b0 : (pl.atomAddr cst16_off4b0Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off4b0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hc4c0 : (pl.atomAddr cst16_off4c0Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off4c0Atom.id).toNat + 16 ≤ 2 ^ 48)
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr8 : rb.x8 = s4) (hr9 : rb.x9 = s3) (hr10 : rb.x10 = ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)))
    (hv0 : rb.simd.v0 = (0xfffffffffffffffc#64 ++ 0#64)) (hv1 : rb.simd.v1 = (0#64 ++ 0xffffffffffffffd4#64))
    (hv2 : rb.simd.v2 = (0xfffffffffffffff0#64 ++ 0xfffffffffffffff8#64))
    (hv3 : rb.simd.v3 = ushl2d (s1 ++ s1) (0xffffffffffffffdc#64 ++ 0xffffffffffffffe4#64))
    (hv4 : rb.simd.v4 = ushl2d (s1 ++ s1) (0xffffffffffffffec#64 ++ 0xfffffffffffffff4#64))
    (hv5 : rb.simd.v5 = (s2 ++ s1)) (hv6 : rb.simd.v6 = (0xffffffffffffffe0#64 ++ 0xffffffffffffffe8#64))
    (hv7 : rb.simd.v7 = (s0 ++ s0)) (hv16 : rb.simd.v16 = (s1 ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))))
    (hv17 : rb.simd.v17 = (s2 ++ s2)) (hv18 : rb.simd.v18 = (0xffffffffffffffe8#64 ++ 0xfffffffffffffff0#64)) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x5f8#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x66c#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗ cst16PtsTo2 pl)
      (sepExists fun (rb2 : MachineRegs) =>
        ⌜rb2.sp = sp - 176#64 ∧ rb2.x29 = sp - 176#64 + 80#64 ∧
          rb2.simd.v0 = ushl2d (s1 ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))) (0xfffffffffffffffc#64 ++ 0#64) ∧
          rb2.simd.v1 = ushl2d (s2 ++ s1) (0#64 ++ 0xffffffffffffffd4#64) ∧
          rb2.simd.v2 = ushl2d (s2 ++ s2) (0xfffffffffffffff0#64 ++ 0xfffffffffffffff8#64) ∧
          rb2.simd.v3 = ushl2d (s1 ++ s1) (0xffffffffffffffdc#64 ++ 0xffffffffffffffe4#64) ∧
          rb2.simd.v4 = ushl2d (s1 ++ s1) (0xffffffffffffffec#64 ++ 0xfffffffffffffff4#64) ∧
          rb2.simd.v5 = ushl2d (((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)) ++ s2) (0#64 ++ 0xffffffffffffffd8#64) ∧
          rb2.simd.v6 = ushl2d (s2 ++ s2) (0xffffffffffffffe0#64 ++ 0xffffffffffffffe8#64) ∧
          rb2.simd.v7 = ushl2d (s0 ++ s0) (0xffffffffffffffd8#64 ++ 0xffffffffffffffe0#64) ∧
          rb2.simd.v8 = rb.simd.v8 ∧ rb2.simd.v9 = rb.simd.v9 ∧ rb2.simd.v10 = rb.simd.v10 ∧
          rb2.simd.v11 = rb.simd.v11 ∧ rb2.simd.v12 = rb.simd.v12 ∧ rb2.simd.v13 = rb.simd.v13 ∧
          rb2.simd.v14 = rb.simd.v14 ∧ rb2.simd.v15 = rb.simd.v15 ∧
          rb2.simd.v16 = ushl2d (s0 ++ s0) (0xffffffffffffffe8#64 ++ 0xfffffffffffffff0#64) ∧
          rb2.simd.v17 = ushl2d (s3 ++ s3) (0xffffffffffffffe4#64 ++ 0xffffffffffffffec#64) ∧
          rb2.simd.v18 = ushl2d (s4 ++ s4) (0xffffffffffffffe8#64 ++ 0xfffffffffffffff0#64) ∧
          rb2.simd.v19 = ushl2d (s4 ++ s4) (0xfffffffffffffff8#64 ++ 0#64) ∧
          rb2.simd.v20 = ushl2d (s4 ++ s4) (0xffffffffffffffd8#64 ++ 0xffffffffffffffe0#64) ∧
          rb2.simd.v21 = ushl2d (s0 ++ s0) (0xfffffffffffffff8#64 ++ 0#64) ∧
          rb2.simd.v22 = ushl2d (s3 ++ s3) (0xfffffffffffffff4#64 ++ 0xfffffffffffffffc#64) ∧
          rb2.simd.v23 = ushl2d (s3 ++ s3) (0xffffffffffffffd4#64 ++ 0xffffffffffffffdc#64)⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb2 ∗ cst16PtsTo2 pl) := by
  dsimp only [ReachesAt, cst16PtsTo2]
  rcases hc460 with ⟨_, _⟩; rcases hc470 with ⟨_, _⟩; rcases hc480 with ⟨_, _⟩
  rcases hc4a0 with ⟨_, _⟩; rcases hc4b0 with ⟨_, _⟩; rcases hc4c0 with ⟨_, _⟩
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  rcases simd with ⟨sv0, sv1, sv2, sv3, sv4, sv5, sv6, sv7, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15,
    sv16, sv17, sv18, sv19, sv20, sv21, sv22, sv23, sv24, sv25, sv26, sv27, sv28, sv29, sv30, sv31⟩
  dsimp only at *; subst rsp rx29 rx8 rx9 rx10 sv0 sv1 sv2 sv3 sv4 sv5 sv6 sv7 sv16 sv17 sv18
  sym_block to 0x644
  (conv in (regsOwn _) =>
    simp only [cst460_eq, cst470_eq, cst480_eq, cst4a0_eq, cst4b0_eq, cst4c0_eq,
      dup2d_eq_append, dup2d_eq_append_simp, dup2d_append_zero, zext128_eq_append,
      ins2d_1_append, ins2d_1_append_zext, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  sym_block to 0x66c
  (conv in (regsOwn _) =>
    simp only [cst430_eq, cst440_eq, cst450_eq, cst460_eq, cst470_eq, cst480_eq, cst4a0_eq, cst4b0_eq, cst4c0_eq,
      cst400_eq, cst410_eq, cst420_eq, cst490_eq,
      dup2d_eq_append, dup2d_eq_append_simp, dup2d_append_zero, zext128_eq_append,
      ins2d_1_append, ins2d_1_append_zext, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem reduce_epilogue3_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp outPtr s0 s1 s2 s3 s4 : BitVec 64) (a : Scalar52)
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat) (_hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    {x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64}
    (hpack_eq : rawPackedBytes s0 s1 s2 s3 s4 = natToLeBytes 32 (scalar52Val a % edOrderL))
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hv0 : rb.simd.v0 = ushl2d (s1 ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))) (0xfffffffffffffffc#64 ++ 0#64))
    (hv1 : rb.simd.v1 = ushl2d (s2 ++ s1) (0#64 ++ 0xffffffffffffffd4#64))
    (hv2 : rb.simd.v2 = ushl2d (s2 ++ s2) (0xfffffffffffffff0#64 ++ 0xfffffffffffffff8#64))
    (hv3 : rb.simd.v3 = ushl2d (s1 ++ s1) (0xffffffffffffffdc#64 ++ 0xffffffffffffffe4#64))
    (hv4 : rb.simd.v4 = ushl2d (s1 ++ s1) (0xffffffffffffffec#64 ++ 0xfffffffffffffff4#64))
    (hv5 : rb.simd.v5 = ushl2d (((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)) ++ s2) (0#64 ++ 0xffffffffffffffd8#64))
    (hv6 : rb.simd.v6 = ushl2d (s2 ++ s2) (0xffffffffffffffe0#64 ++ 0xffffffffffffffe8#64))
    (hv7 : rb.simd.v7 = ushl2d (s0 ++ s0) (0xffffffffffffffd8#64 ++ 0xffffffffffffffe0#64))
    (hv16 : rb.simd.v16 = ushl2d (s0 ++ s0) (0xffffffffffffffe8#64 ++ 0xfffffffffffffff0#64))
    (hv17 : rb.simd.v17 = ushl2d (s3 ++ s3) (0xffffffffffffffe4#64 ++ 0xffffffffffffffec#64))
    (hv18 : rb.simd.v18 = ushl2d (s4 ++ s4) (0xffffffffffffffe8#64 ++ 0xfffffffffffffff0#64))
    (hv19 : rb.simd.v19 = ushl2d (s4 ++ s4) (0xfffffffffffffff8#64 ++ 0#64))
    (hv20 : rb.simd.v20 = ushl2d (s4 ++ s4) (0xffffffffffffffd8#64 ++ 0xffffffffffffffe0#64))
    (hv21 : rb.simd.v21 = ushl2d (s0 ++ s0) (0xfffffffffffffff8#64 ++ 0#64))
    (hv22 : rb.simd.v22 = ushl2d (s3 ++ s3) (0xfffffffffffffff4#64 ++ 0xfffffffffffffffc#64))
    (hv23 : rb.simd.v23 = ushl2d (s3 ++ s3) (0xffffffffffffffd4#64 ++ 0xffffffffffffffdc#64)) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x66c#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x6c8#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗ ptsToUninit outPtr 32 ∗
        ptsToU64 (sp - 176#64 + 72#64) .full outPtr ∗
        ptsToU64 (sp - 176#64 + 80#64) .full x29 ∗ ptsToU64 (sp - 176#64 + 88#64) .full x30 ∗
        ptsToU64 (sp - 176#64 + 96#64) .full x28 ∗ ptsToU64 (sp - 176#64 + 104#64) .full x27 ∗
        ptsToU64 (sp - 176#64 + 112#64) .full x26 ∗ ptsToU64 (sp - 176#64 + 120#64) .full x25 ∗
        ptsToU64 (sp - 176#64 + 128#64) .full x24 ∗ ptsToU64 (sp - 176#64 + 136#64) .full x23 ∗
        ptsToU64 (sp - 176#64 + 144#64) .full x22 ∗ ptsToU64 (sp - 176#64 + 152#64) .full x21 ∗
        ptsToU64 (sp - 176#64 + 160#64) .full x20 ∗ ptsToU64 (sp - 176#64 + 168#64) .full x19)
      (sepExists fun (rb' : MachineRegs) =>
        ⌜rb'.sp = sp ∧ rb'.x29 = x29 ∧ rb'.x30 = x30 ∧
          rb'.x19 = x19 ∧ rb'.x20 = x20 ∧ rb'.x21 = x21 ∧ rb'.x22 = x22 ∧ rb'.x23 = x23 ∧
          rb'.x24 = x24 ∧ rb'.x25 = x25 ∧ rb'.x26 = x26 ∧ rb'.x27 = x27 ∧ rb'.x28 = x28 ∧
          rb'.simd.v8 = rb.simd.v8 ∧ rb'.simd.v9 = rb.simd.v9 ∧
          rb'.simd.v10 = rb.simd.v10 ∧ rb'.simd.v11 = rb.simd.v11 ∧
          rb'.simd.v12 = rb.simd.v12 ∧ rb'.simd.v13 = rb.simd.v13 ∧
          rb'.simd.v14 = rb.simd.v14 ∧ rb'.simd.v15 = rb.simd.v15⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗ ptsTo outPtr .full (natToLeBytes 32 (scalar52Val a % edOrderL)) ∗
        ptsToU64 (sp - 176#64 + 72#64) .full outPtr ∗
        ptsToU64 (sp - 176#64 + 80#64) .full x29 ∗ ptsToU64 (sp - 176#64 + 88#64) .full x30 ∗
        ptsToU64 (sp - 176#64 + 96#64) .full x28 ∗ ptsToU64 (sp - 176#64 + 104#64) .full x27 ∗
        ptsToU64 (sp - 176#64 + 112#64) .full x26 ∗ ptsToU64 (sp - 176#64 + 120#64) .full x25 ∗
        ptsToU64 (sp - 176#64 + 128#64) .full x24 ∗ ptsToU64 (sp - 176#64 + 136#64) .full x23 ∗
        ptsToU64 (sp - 176#64 + 144#64) .full x22 ∗ ptsToU64 (sp - 176#64 + 152#64) .full x21 ∗
        ptsToU64 (sp - 176#64 + 160#64) .full x20 ∗ ptsToU64 (sp - 176#64 + 168#64) .full x19) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  rcases simd with ⟨sv0, sv1, sv2, sv3, sv4, sv5, sv6, sv7, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15,
    sv16, sv17, sv18, sv19, sv20, sv21, sv22, sv23, sv24, sv25, sv26, sv27, sv28, sv29, sv30, sv31⟩
  dsimp only at *; subst rsp rx29 sv0 sv1 sv2 sv3 sv4 sv5 sv6 sv7 sv16 sv17 sv18 sv19 sv20 sv21 sv22 sv23
  sym_block to 0x6ac; sym_block to 0x6c8
  (conv in (ptsTo outPtr .full _) =>
    dsimp only [ushl2d]
    simp (config := { decide := true }) only [
      Carbon.evalSimdPermuteVal_uzp1_16b, Carbon.evalSimdPermuteVal_uzp1_8h,
      Carbon.evalSimdPermuteVal_uzp1_4s, uzp1_tree_leBytes128,
      cst400_eq, cst410_eq, cst420_eq, cst430_eq, cst440_eq, cst450_eq, cst460_eq,
      cst470_eq, cst480_eq, cst490_eq, cst4a0_eq, cst4b0_eq, cst4c0_eq,
      bv128_ofFin_eq_ofNat, List.cons_append, List.nil_append, lane64_zipSimdLanes_64,
      ↓reduceIte, sh0_eq, sh4_eq, sh8_eq, sh12_eq, sh16_eq, sh20_eq, sh24_eq,
      sh28_eq, sh32_eq, sh36_eq, sh40_eq, sh44_eq,
      BitVec.shiftLeft_zero, trunc64_mask64_append0, append_zero64_ushr_trunc64])
  dsimp only [rawPackedBytes] at hpack_eq; rw [hpack_eq]
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem reduce_epilogue_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl)
    (hro400 : ctx ⊢ RODataAtomLoaded cst16_off400Atom pl) (hro410 : ctx ⊢ RODataAtomLoaded cst16_off410Atom pl)
    (hro420 : ctx ⊢ RODataAtomLoaded cst16_off420Atom pl) (hro430 : ctx ⊢ RODataAtomLoaded cst16_off430Atom pl)
    (hro440 : ctx ⊢ RODataAtomLoaded cst16_off440Atom pl) (hro450 : ctx ⊢ RODataAtomLoaded cst16_off450Atom pl)
    (hro460 : ctx ⊢ RODataAtomLoaded cst16_off460Atom pl) (hro470 : ctx ⊢ RODataAtomLoaded cst16_off470Atom pl)
    (hro480 : ctx ⊢ RODataAtomLoaded cst16_off480Atom pl) (hro490 : ctx ⊢ RODataAtomLoaded cst16_off490Atom pl)
    (hro4a0 : ctx ⊢ RODataAtomLoaded cst16_off4a0Atom pl) (hro4b0 : ctx ⊢ RODataAtomLoaded cst16_off4b0Atom pl)
    (hro4c0 : ctx ⊢ RODataAtomLoaded cst16_off4c0Atom pl)
    (rb : MachineRegs) (sp outPtr : BitVec 64) (a u d : Scalar52)
    (hsp : sp.toNat % 16 = 0) (hsp_bound : 176 ≤ sp.toNat) (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    {x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64}
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr0 : rb.x0 = ((d.l4 >>> 63).truncate 8).zeroExtend 64)
    (hr19 : rb.x19 = 0xdea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr21 : rb.x21 = d.l0 &&& 0x000f_ffff_ffff_ffff#64) (hr22 : rb.x22 = 0x14def9#64) (hr23 : rb.x23 = d.l4)
    (hr24 : rb.x24 = d.l3 &&& 0x000f_ffff_ffff_ffff#64) (hr25 : rb.x25 = d.l1 &&& 0x000f_ffff_ffff_ffff#64)
    (hr26 : rb.x26 = d.l2 &&& 0x000f_ffff_ffff_ffff#64)
    (hu0 : u.l0.toNat < 2 ^ 52) (hu1 : u.l1.toNat < 2 ^ 52) (hu2 : u.l2.toNat < 2 ^ 52)
    (hu3 : u.l3.toNat < 2 ^ 52) (hu4 : u.l4.toNat < 2 ^ 46) (hU : scalar52Val u < 2 * edOrderL)
    (hmod : (scalar52Val u * pow2_260) % edOrderL = (scalar52Val a * scalar52Val scalar52RModL) % edOrderL)
    (hd0 : d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64) (hd1 : d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64)
    (hd2 : d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64) (hd3 : d.l3 = u.l3 + d.l2.sshiftRight 63)
    (hd4 : d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x558#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x6c8#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit outPtr 32 ∗
        ptsToU64 (sp - 176#64 + 72#64) .full outPtr ∗
        ptsToU64 (sp - 176#64 + 80#64) .full x29 ∗ ptsToU64 (sp - 176#64 + 88#64) .full x30 ∗
        ptsToU64 (sp - 176#64 + 96#64) .full x28 ∗ ptsToU64 (sp - 176#64 + 104#64) .full x27 ∗
        ptsToU64 (sp - 176#64 + 112#64) .full x26 ∗ ptsToU64 (sp - 176#64 + 120#64) .full x25 ∗
        ptsToU64 (sp - 176#64 + 128#64) .full x24 ∗ ptsToU64 (sp - 176#64 + 136#64) .full x23 ∗
        ptsToU64 (sp - 176#64 + 144#64) .full x22 ∗ ptsToU64 (sp - 176#64 + 152#64) .full x21 ∗
        ptsToU64 (sp - 176#64 + 160#64) .full x20 ∗ ptsToU64 (sp - 176#64 + 168#64) .full x19)
      (sepExists fun (rb' : MachineRegs) =>
        ⌜rb'.sp = sp ∧ rb'.x29 = x29 ∧ rb'.x30 = x30 ∧
          rb'.x19 = x19 ∧ rb'.x20 = x20 ∧ rb'.x21 = x21 ∧ rb'.x22 = x22 ∧ rb'.x23 = x23 ∧
          rb'.x24 = x24 ∧ rb'.x25 = x25 ∧ rb'.x26 = x26 ∧ rb'.x27 = x27 ∧ rb'.x28 = x28 ∧
          rb'.simd.v8 = rb.simd.v8 ∧ rb'.simd.v9 = rb.simd.v9 ∧
          rb'.simd.v10 = rb.simd.v10 ∧ rb'.simd.v11 = rb.simd.v11 ∧
          rb'.simd.v12 = rb.simd.v12 ∧ rb'.simd.v13 = rb.simd.v13 ∧
          rb'.simd.v14 = rb.simd.v14 ∧ rb'.simd.v15 = rb.simd.v15⌝ ∗
        ctx ∗ regsOwn rb' ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        cst16PtsTo1 pl ∗ cst16PtsTo2 pl ∗
        ptsTo outPtr .full (natToLeBytes 32 (scalar52Val a % edOrderL)) ∗
        ptsToU64 (sp - 176#64 + 72#64) .full outPtr ∗
        ptsToU64 (sp - 176#64 + 80#64) .full x29 ∗ ptsToU64 (sp - 176#64 + 88#64) .full x30 ∗
        ptsToU64 (sp - 176#64 + 96#64) .full x28 ∗ ptsToU64 (sp - 176#64 + 104#64) .full x27 ∗
        ptsToU64 (sp - 176#64 + 112#64) .full x26 ∗ ptsToU64 (sp - 176#64 + 120#64) .full x25 ∗
        ptsToU64 (sp - 176#64 + 128#64) .full x24 ∗ ptsToU64 (sp - 176#64 + 136#64) .full x23 ∗
        ptsToU64 (sp - 176#64 + 144#64) .full x22 ∗ ptsToU64 (sp - 176#64 + 152#64) .full x21 ∗
        ptsToU64 (sp - 176#64 + 160#64) .full x20 ∗ ptsToU64 (sp - 176#64 + 168#64) .full x19) := by
  dsimp only [ReachesAt]
  refine with_roData_u128 cst16_off400Atom 0xfffffffffffffffc0000000000000000#128 hro400 (hk := fun a40 b40 => ?_)
  refine with_roData_u128 cst16_off410Atom 0x0000000000000000ffffffffffffffd4#128 hro410 (hk := fun a41 b41 => ?_)
  refine with_roData_u128 cst16_off420Atom 0xfffffffffffffff0fffffffffffffff8#128 hro420 (hk := fun a42 b42 => ?_)
  refine with_roData_u128 cst16_off430Atom 0xffffffffffffffdcffffffffffffffe4#128 hro430 (hk := fun a43 b43 => ?_)
  refine with_roData_u128 cst16_off440Atom 0xffffffffffffffecfffffffffffffff4#128 hro440 (hk := fun a44 b44 => ?_)
  refine with_roData_u128 cst16_off450Atom 0xffffffffffffffe8fffffffffffffff0#128 hro450 (hk := fun a45 b45 => ?_)
  refine with_roData_u128 cst16_off460Atom 0xfffffffffffffff80000000000000000#128 hro460 (hk := fun a46 b46 => ?_)
  refine with_roData_u128 cst16_off470Atom 0xffffffffffffffd8ffffffffffffffe0#128 hro470 (hk := fun a47 b47 => ?_)
  refine with_roData_u128 cst16_off480Atom 0x0000000000000000ffffffffffffffd8#128 hro480 (hk := fun a48 b48 => ?_)
  refine with_roData_u128 cst16_off490Atom 0xffffffffffffffe0ffffffffffffffe8#128 hro490 (hk := fun a49 b49 => ?_)
  refine with_roData_u128 cst16_off4a0Atom 0xffffffffffffffe4ffffffffffffffec#128 hro4a0 (hk := fun a4a b4a => ?_)
  refine with_roData_u128 cst16_off4b0Atom 0xfffffffffffffff4fffffffffffffffc#128 hro4b0 (hk := fun a4b b4b => ?_)
  refine with_roData_u128 cst16_off4c0Atom 0xffffffffffffffd4ffffffffffffffdc#128 hro4c0 (hk := fun a4c b4c => ?_)
  have hdup_code : ctx ⊢ ctx ∗ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl :=
    Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (Carbon.sepConj_mono_right ctx hcode)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ hdup_code) ?_
  refine apply_chunk
    (reduce_epilogue1_reaches onExit pl rb sp a u d
      ⟨a40, b40⟩ ⟨a41, b41⟩ ⟨a42, b42⟩ ⟨a43, b43⟩ ⟨a44, b44⟩ ⟨a45, b45⟩ ⟨a49, b49⟩
      hr_sp hr_x29 hr0 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26
      hu0 hu1 hu2 hu3 hu4 hU hmod hd0 hd1 hd2 hd3 hd4)
    (by dsimp only [cst16PtsTo1]; sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb1, s0, s1, s2, s3, s4,
    hpack_eq, h1_sp, h1_x29, h1_x8, h1_x9, h1_x10,
    h1_v0, h1_v1, h1_v2, h1_v3, h1_v4, h1_v5, h1_v6, h1_v7,
    h1_v8, h1_v9, h1_v10, h1_v11, h1_v12, h1_v13, h1_v14, h1_v15,
    h1_v16, h1_v17, h1_v18⟩
  refine apply_chunk
    (reduce_epilogue2_reaches onExit pl rb1 sp s0 s1 s2 s3 s4
      ⟨a46, b46⟩ ⟨a47, b47⟩ ⟨a48, b48⟩ ⟨a4a, b4a⟩ ⟨a4b, b4b⟩ ⟨a4c, b4c⟩
      h1_sp h1_x29 h1_x8 h1_x9 h1_x10
      h1_v0 h1_v1 h1_v2 h1_v3 h1_v4 h1_v5 h1_v6 h1_v7 h1_v16 h1_v17 h1_v18)
    (by dsimp only [cst16PtsTo2]; sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb2, h2_sp, h2_x29,
    h2_v0, h2_v1, h2_v2, h2_v3, h2_v4, h2_v5, h2_v6, h2_v7,
    h2_v8, h2_v9, h2_v10, h2_v11, h2_v12, h2_v13, h2_v14, h2_v15,
    h2_v16, h2_v17, h2_v18, h2_v19, h2_v20, h2_v21, h2_v22, h2_v23⟩
  refine apply_chunk
    (reduce_epilogue3_reaches onExit pl rb2 sp outPtr s0 s1 s2 s3 s4 a
      hsp hsp_bound hout_bnd hpack_eq h2_sp h2_x29
      h2_v0 h2_v1 h2_v2 h2_v3 h2_v4 h2_v5 h2_v6 h2_v7
      h2_v16 h2_v17 h2_v18 h2_v19 h2_v20 h2_v21 h2_v22 h2_v23)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb', h_sp, h_29, h_30, h_19, h_20, h_21, h_22, h_23, h_24, h_25, h_26, h_27, h_28,
    h_v8, h_v9, h_v10, h_v11, h_v12, h_v13, h_v14, h_v15⟩
  refine close_chunk_rb rb' ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨h_sp, h_29, h_30, h_19, h_20, h_21, h_22, h_23, h_24, h_25, h_26, h_27, h_28,
    h_v8.trans (h2_v8.trans h1_v8), h_v9.trans (h2_v9.trans h1_v9),
    h_v10.trans (h2_v10.trans h1_v10), h_v11.trans (h2_v11.trans h1_v11),
    h_v12.trans (h2_v12.trans h1_v12), h_v13.trans (h2_v13.trans h1_v13),
    h_v14.trans (h2_v14.trans h1_v14), h_v15.trans (h2_v15.trans h1_v15)⟩

/-! ## 4. Top-Level `AbiCallOk` & Symbol Contracts for `reduce` & `from_bytes_mod_order` -/

set_option maxHeartbeats 400000 in
/-- Atom-addressed `AbiCallOk` contract for `<Scalar>::reduce`. -/
theorem scalar_reduce_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id)
      (ScalarReduceLoadedCtx pl)
      (scalarReduceSpec outPtr inPtr dq bs) := by
  have hbb : AbiCallOk onExit
      (pl.callTarget rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id
        0x554 (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      (ScalarReduceLoadedCtx pl)
      subtleBlackBoxU8Spec := by
    have hsym' : pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
        pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id :=
      hpl.sym_black_box
    simpa [LinkPlacement.callTarget, hpl.ven_reduce, LinkPlacement.targetBase, hsym'] using
      AbiCallOk.mono_ctx (by dsimp only [ScalarReduceLoadedCtx]; sep_frame)
        (subtle_black_box_u8_atom_ok onExit pl)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [scalarReduceSpec]
  sym_open_inv as ⟨hx0, hx1, hlen, hin_bnd, hout_bnd⟩
  rcases list_len32_expand hlen with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hsp; subst x0 x1
  have hcode : ScalarReduceLoadedCtx pl ⊢
      CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl := by
    dsimp only [ScalarReduceLoadedCtx]; sep_frame
  have hdup_code : ScalarReduceLoadedCtx pl ⊢
      ScalarReduceLoadedCtx pl ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl :=
    Entails.trans (Entails.of_eq (Carbon.pers_dup (ScalarReduceLoadedCtx pl)))
      (Carbon.sepConj_mono_right _ hcode)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ hdup_code) ?_
  sym_stack_alloc 176
  have hsp176 : 176 ≤ sp.toNat := by omega
  stack_frame split (sp - 176#64) [8, 16, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  sym_block to 0x01c
  simp only [ptsTo_pair64_split, BitVec.add_assoc]
  generalize hrb0 : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb0
  refine apply_chunk (reduce_to_black_box_reaches onExit pl rb0 sp outPtr inPtr dq
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    hsp hsp176 hin_bnd (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]))
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  have hrb0_simd : rb0.simd = simd := by rw [← hrb0]
  clear hrb0
  sym_open_inv as ⟨rb_pre, u, d, st0, st8, st16, st24, st32, st40, st48, st56, st64,
    hp_sp, hp_29, hp_simd, hp_0, hp_19, hp_20, hp_21, hp_22, hp_23, hp_24, hp_25, hp_26,
    hu0, hu1, hu2, hu3, hu4, hU, hmod, hd0, hd1, hd2, hd3, hd4⟩
  rcases rb_pre with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13,
    bx14, bx15, bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28, bx29, bx30, bsp, bpstate, bfpsr, bsimd⟩
  dsimp only at hp_sp hp_29 hp_simd hp_0 hp_19 hp_20 hp_21 hp_22 hp_23 hp_24 hp_25 hp_26
  subst bsp bx29 bsimd bx0 bx19 bx20 bx21 bx22 bx23 bx24 bx25 bx26
  rw [hrb0_simd] at *
  sym_call hbb
  sym_open_inv as ⟨hx0_bb⟩; rw [hx0_bb]
  generalize hrb_bb : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_bb
  refine apply_chunk (reduce_epilogue_reaches onExit pl (ctx := ScalarReduceLoadedCtx pl) hcode
    (by dsimp only [ScalarReduceLoadedCtx]; sep_frame) (by dsimp only [ScalarReduceLoadedCtx]; sep_frame)
    (by dsimp only [ScalarReduceLoadedCtx]; sep_frame) (by dsimp only [ScalarReduceLoadedCtx]; sep_frame)
    (by dsimp only [ScalarReduceLoadedCtx]; sep_frame) (by dsimp only [ScalarReduceLoadedCtx]; sep_frame)
    (by dsimp only [ScalarReduceLoadedCtx]; sep_frame) (by dsimp only [ScalarReduceLoadedCtx]; sep_frame)
    (by dsimp only [ScalarReduceLoadedCtx]; sep_frame) (by dsimp only [ScalarReduceLoadedCtx]; sep_frame)
    (by dsimp only [ScalarReduceLoadedCtx]; sep_frame) (by dsimp only [ScalarReduceLoadedCtx]; sep_frame)
    (by dsimp only [ScalarReduceLoadedCtx]; sep_frame) rb_bb sp outPtr
    (limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)
    u d hsp hsp176 hout_bnd
    (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb])
    (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb])
    (by rw [← hrb_bb]) hu0 hu1 hu2 hu3 hu4 hU hmod hd0 hd1 hd2 hd3 hd4)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb_end, hend_sp, hend_29, hend_30,
    hend_19, hend_20, hend_21, hend_22, hend_23, hend_24, hend_25, hend_26, hend_27, hend_28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  rw [scalar52Val_limbsFromBytes32]
  rcases rb_end with ⟨ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9, ex10, ex11, ex12, ex13,
    ex14, ex15, ex16, ex17, ex18, ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27, ex28, ex29, ex30, esp, epstate, efpsr,
    ⟨ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15,
     ev16, ev17, ev18, ev19, ev20, ev21, ev22, ev23, ev24, ev25, ev26, ev27, ev28, ev29, ev30, ev31⟩⟩
  rw [← hrb_bb] at hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15
  dsimp only at *
  subst esp ex29 ex30 ex19 ex20 ex21 ex22 ex23 ex24 ex25 ex26 ex27 ex28 ev8 ev9 ev10 ev11 ev12 ev13 ev14 ev15
  sym_stack_free
  sym_ret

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
    Entails.trans (Entails.of_eq (Carbon.pers_dup (ScalarReduceLoadedCtx pl))) (Carbon.sepConj_mono_right _ hcode)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ hdup) ?_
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
      Carbon.pure_sepConj_intro_left ⟨hrb1_x0, hrb1_x1, hlen, hin_bnd, hsret_bnd⟩ Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢ ScalarReduceLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow rsp cap ∗
      (ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32) ∗
      CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl) ?_
    exact Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ hpure)))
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
    `scalarFromBytesModOrderUninitSpec` via `Carbon.stackFrame_ptsTo_to_uninit_len`. -/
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
    refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_))
    exact Carbon.pure_sepConj_intro_left ⟨hx0, hx8, hlen, hin_bnd, hsret_bnd⟩ Entails.rfl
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
  exact sepConj_mono_right _ (Entails.trans (Carbon.sepConj_mono_left _ huninit) (Carbon.bupd_frame_r _ _))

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
