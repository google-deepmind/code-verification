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
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWideBase

/-!
# Verification of `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide` (`ScalarWide`)

Proves `0-sorry` `AbiCallOk` specifications (`scalar_from_bytes_mod_order_wide_atom_ok`,
`scalar_from_bytes_mod_order_wide_sym_ok`, and `scalar_from_bytes_mod_order_wide_sym_stack_ok`)
for the 284-instruction wide 512-bit modular reduction
`<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide

open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  Reaches ReachesAt regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128
  ptsTo_uninit_of_full sepExists emp Entails)
open Carbon.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  relocSiteAt step_atom_call26_frameX30)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Sym
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (Scalar52 pow2_260 rInvModL
  scalar52Val scalar52Bytes length_scalar52Bytes scalar52PtsTo ptsTo_scalar52Bytes_eq
  Scalar52Limbs52 Scalar52Bounded Scalar52Canonical scalar52RR scalar52RModL
  scalar52RR_canonical scalar52RModL_canonical mul_lt_pow2_260_edOrderL_of_canonical_right
  uxtb_uxtb_eq condSubL_spec d2_sub_norm)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont (scalar52MontgomeryMulSpec
  scalar52MontgomeryMulSpec_frameX16 scalar52MontgomeryMulSpec_frameX30
  scalar52_montgomery_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (with_roData_u128 with_roData_scalar52
  dup2d_eq_append zext128_eq_append ins2d_1_append ubfx_48_4_norm
  append_zero64_ushr_trunc64 scalar52PackedList scalar52_add_carry_spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWideBase (exists_u64x8_of_len64
  ptsTo_leBytes64_x8 wideLoW64 wideHiW64 wideLoW64_limbs52 wideHiW64_bounded
  leBytesToNat_leBytes64_x8_eq hwWide_lo_l0 hwWide_lo_l1 hwWide_lo_l2 hwWide_lo_l3 hwWide_lo_l4
  hwWide_hi_l0 hwWide_hi_l1 hwWide_hi_l2 hwWide_hi_l3 hwWide_hi_l4 wide_mont_add_mod_eq
  scalar52PackedList_unmasked_eq_natToLeBytes32 ushl2d_const_eq wide_uzp1_trees_eq_packedList)
open LibsignalBinary.Generated.Crypto (
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom curve25519_dalek_cst16_off20Atom
  curve25519_dalek_cst16_off30Atom curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom
  curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom curve25519_dalek_cst16_off80Atom
  curve25519_dalek_cst16_off90Atom curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom)

attribute [local simp]
  scalar52MontgomeryMulSpec_frameX16 scalar52MontgomeryMulSpec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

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

theorem scalarFromBytesModOrderWideStackSpec_frameX16 (stackNeed : Nat) (inPtr sretPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) : (scalarFromBytesModOrderWideStackSpec stackNeed inPtr sretPtr dq bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem scalarFromBytesModOrderWideStackSpec_frameX30 (stackNeed : Nat) (inPtr sretPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) : (scalarFromBytesModOrderWideStackSpec stackNeed inPtr sretPtr dq bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem scalarFromBytesModOrderWideSpec_frameX16 (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem scalarFromBytesModOrderWideSpec_frameX30 (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Private Memory, `UpperCS`, & Chunk Framing Helpers -/

private structure UpperCS (a b : MachineRegs) : Prop where
  x25_eq : b.x25 = a.x25 := by rfl
  x26_eq : b.x26 = a.x26 := by rfl
  x27_eq : b.x27 = a.x27 := by rfl
  x28_eq : b.x28 = a.x28 := by rfl
  d8_eq : b.simd.v8.truncate 64 = a.simd.v8.truncate 64 := by rfl
  d9_eq : b.simd.v9.truncate 64 = a.simd.v9.truncate 64 := by rfl
  d10_eq : b.simd.v10.truncate 64 = a.simd.v10.truncate 64 := by rfl
  d11_eq : b.simd.v11.truncate 64 = a.simd.v11.truncate 64 := by rfl
  d12_eq : b.simd.v12.truncate 64 = a.simd.v12.truncate 64 := by rfl
  d13_eq : b.simd.v13.truncate 64 = a.simd.v13.truncate 64 := by rfl
  d14_eq : b.simd.v14.truncate 64 = a.simd.v14.truncate 64 := by rfl
  d15_eq : b.simd.v15.truncate 64 = a.simd.v15.truncate 64 := by rfl

private theorem UpperCS.trans {a b c : MachineRegs} (h1 : UpperCS a b) (h2 : UpperCS b c) : UpperCS a c :=
  { x25_eq := h2.x25_eq.trans h1.x25_eq, x26_eq := h2.x26_eq.trans h1.x26_eq,
    x27_eq := h2.x27_eq.trans h1.x27_eq, x28_eq := h2.x28_eq.trans h1.x28_eq,
    d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq,
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq,
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq,
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }

private theorem UpperCS.of_calleeSaved {a b : MachineRegs} (h : CalleeSavedPreserved a b) : UpperCS a b :=
  { x25_eq := h.x25_eq, x26_eq := h.x26_eq, x27_eq := h.x27_eq, x28_eq := h.x28_eq,
    d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq,
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }

private theorem UpperCS.to_calleeSaved {a b : MachineRegs} (h : UpperCS a b)
    (h19 : b.x19 = a.x19) (h20 : b.x20 = a.x20) (h21 : b.x21 = a.x21) (h22 : b.x22 = a.x22)
    (h23 : b.x23 = a.x23) (h24 : b.x24 = a.x24) (h29 : b.x29 = a.x29) (hsp : b.sp = a.sp) :
    CalleeSavedPreserved a b :=
  { x19_eq := h19, x20_eq := h20, x21_eq := h21, x22_eq := h22, x23_eq := h23, x24_eq := h24,
    x25_eq := h.x25_eq, x26_eq := h.x26_eq, x27_eq := h.x27_eq, x28_eq := h.x28_eq,
    x29_eq := h29, sp_eq := hsp, d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq,
    d11_eq := h.d11_eq, d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }

private theorem apply_chunk {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64}
    {P Q F Cur : SepProp} {post : BitVec 64 → SepProp} (hchunk : ReachesAt onExit pc midPc P Q)
    (hsplit : Cur ⊢ P ∗ F) (hcont : Reaches onExit midPc (Q ∗ F) post) : Reaches onExit pc Cur post :=
  ReachesAt.to_reaches (ReachesAt.conseq hsplit Carbon.Entails.rfl (ReachesAt.frame F hchunk)) hcont

private theorem close_chunk_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre : SepProp} {R : MachineRegs → SepProp} (rb : MachineRegs) (hR : Pre ⊢ R rb) :
    ReachesAt onExit pc pc Pre (sepExists R) :=
  Reaches.mono_post (fun _ => Carbon.sepConj_mono_right _ (Carbon.Entails.trans hR (Carbon.sepExists_intro R rb)))
    (Reaches.refl onExit pc Pre)

private theorem close_chunk {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {R : MachineRegs → SepProp}
    (hR : (ctx ∗ regsOwn rb ∗ rest) ⊢ R rb) : ReachesAt onExit pc pc (ctx ∗ regsOwn rb ∗ rest) (sepExists R) :=
  close_chunk_rb rb hR

private theorem len_leBytes64 (v : BitVec 64) : (Arm64.leBytes64 v).length = 8 := by simp [Arm64.leBytes64]
private theorem len_leBytes128 (v : BitVec 128) : (Arm64.leBytes128 v).length = 16 := by simp [Arm64.leBytes128]
private theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 x ++ Arm64.leBytes64 y) = (ptsToU64 p dq x ∗ ptsToU64 (p + 8#64) dq y) := by
  rw [Carbon.ptsTo_append (by simp), len_leBytes64]; rfl
private theorem ptsTo_pair128_split (p : BitVec 64) (dq : Dfrac) (x y : BitVec 128) :
    ptsTo p dq (Arm64.leBytes128 x ++ Arm64.leBytes128 y) = (ptsToU128 p dq x ∗ ptsToU128 (p + 16#64) dq y) := by
  rw [Carbon.ptsTo_append (by simp), len_leBytes128]; rfl
private theorem leBytes128_append64 (hi lo : BitVec 64) :
    Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
  have hlo : BitVec.extractLsb' 0 64 (hi ++ lo) = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hk, Nat.zero_add]; simp [hk]
  have hhi : BitVec.extractLsb' 64 64 (hi ++ lo) = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hk]
    simp [show ¬(64 + k < 64) by omega, show 64 + k - 64 = k by omega]
  dsimp only [Arm64.leBytes128]; rw [hlo, hhi]
private theorem ptsTo_leBytes128_split64 (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsTo p dq (Arm64.leBytes128 (hi ++ lo)) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := by
  rw [leBytes128_append64, ptsTo_pair64_split]
private theorem ptsTo_scalar52Bytes_q128 (p : BitVec 64) (dq : Dfrac) (s : Scalar52) :
    ptsTo p dq (scalar52Bytes s) =
      (ptsToU128 p dq (s.l1 ++ s.l0) ∗ ptsToU128 (p + 16#64) dq (s.l3 ++ s.l2) ∗ ptsToU64 (p + 32#64) dq s.l4) := by
  rw [ptsTo_scalar52Bytes_eq]; dsimp only [scalar52PtsTo, ptsToU128]
  rw [ptsTo_leBytes128_split64, ptsTo_leBytes128_split64]; simp only [BitVec.add_assoc]
  apply Carbon.Entails.antisymm <;> sep_cancel
private theorem ptsToUninit_40_q128 (p : BitVec 64) :
    ptsToUninit p 40 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
  change ptsToUninit p (16 + (16 + 8)) = _
  rw [Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide)]; simp [BitVec.add_assoc]
private theorem ptsToUninit_40_u64 (p : BitVec 64) :
    ptsToUninit p 40 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8) := by
  change ptsToUninit p (8 + (8 + (8 + (8 + 8)))) = _; iterate 4 rw [Carbon.ptsToUninit_add (by decide)]
  simp [BitVec.add_assoc]
private theorem ptsToUninit_64_u64 (p : BitVec 64) :
    ptsToUninit p 64 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
      ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8) := by
  change ptsToUninit p (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) = _; iterate 7 rw [Carbon.ptsToUninit_add (by decide)]
  simp [BitVec.add_assoc]

private theorem append_zero64_mask64_trunc64 (x : BitVec 64) :
    (((0#64 ++ x : BitVec 128) <<< 0) &&& 18446744073709551615#128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm : ∀ i : Fin 64, (18446744073709551615#128).getLsbD i.val = true := by decide
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.shiftLeft_zero, BitVec.getLsbD_append, decide_eq_true hk]
  simp only [hk, ↓reduceIte, hm ⟨k, hk⟩, Bool.and_true, Bool.true_and]

private abbrev ushlLane64 (a c : BitVec 64) : BitVec 64 :=
  (if 0 ≤ (BitVec.truncate 8 (0#64 ++ c)).toInt then
    if 64 ≤ (BitVec.truncate 8 (0#64 ++ c)).toInt.toNat then 0#128
    else (0#64 ++ a) <<< (BitVec.truncate 8 (0#64 ++ c)).toInt.toNat &&& 18446744073709551615#128
  else if 64 ≤ (-(BitVec.truncate 8 (0#64 ++ c)).toInt).toNat then 0#128
    else (0#64 ++ a) >>> (-(BitVec.truncate 8 (0#64 ++ c)).toInt).toNat).truncate 64

private abbrev NegShOk (c : BitVec 64) (sh : Nat) : Prop :=
  ¬(0 ≤ (BitVec.truncate 8 (0#64 ++ c)).toInt) ∧ ¬(64 ≤ (-(BitVec.truncate 8 (0#64 ++ c)).toInt).toNat) ∧
    (-(BitVec.truncate 8 (0#64 ++ c)).toInt).toNat = sh
private theorem ushlLane64_neg (a c : BitVec 64) (sh : Nat) (h : NegShOk c sh := by decide) :
    ushlLane64 a c = a >>> sh := by
  rcases h with ⟨h1, h2, h3⟩; dsimp only [ushlLane64]; simp only [h1, h2, ↓reduceIte]; rw [h3, append_zero64_ushr_trunc64]
private theorem ushlLane64_zero (a : BitVec 64) : ushlLane64 a 0#64 = a := by
  have h : 0 ≤ (BitVec.truncate 8 (0#64 ++ 0#64)).toInt ∧ ¬(64 ≤ (BitVec.truncate 8 (0#64 ++ 0#64)).toInt.toNat) ∧
      (BitVec.truncate 8 (0#64 ++ 0#64)).toInt.toNat = 0 := by decide
  dsimp only [ushlLane64]; simp only [h.1, h.2.1, ↓reduceIte]; rw [h.2.2, append_zero64_mask64_trunc64]
private theorem ushl2d_eq (a1 a0 c1 c0 : BitVec 64) (c : BitVec 128) (r1 r0 : BitVec 64)
    (h1 : ushlLane64 a1 c1 = r1) (h0 : ushlLane64 a0 c0 = r0) (hc : c = c1 ++ c0 := by decide) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) c
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 64 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 18446744073709551615#128
        else if 64 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
          else a >>> (-(BitVec.truncate 8 b).toInt).toNat) = r1 ++ r0 :=
  ushl2d_const_eq a1 a0 c1 c0 c r1 r0 hc h0 h1
private theorem w13_14def9 : BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 57081#64) &&& 18446744069414649855#64 ||| 1310720#64)) = 0x14def9#64 := by decide
private theorem sp_off88 (sp : BitVec 64) : sp - 192#64 + 128#64 - 40#64 = sp - 192#64 + 88#64 := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
private theorem dup2d_append_zero (x : BitVec 64) :
    Arm64.mapSimdLanes true 64 0#128 (fun _ => (0#64 ++ x : BitVec 128) &&& 0xffffffffffffffff#128) = x ++ x := by
  rw [← zext128_eq_append]; exact dup2d_eq_append x

/-! ## 3. Chunk 1 (`0x018 -> 0x1f0`): 512-Bit Unpacking into `lo` & `hi` -/

set_option maxHeartbeats 400000 in
private theorem wide_unpack_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 192 ≤ sp.toNat) (_hin_bnd : inPtr.toNat + 64 ≤ 2 ^ 64)
    (_hro17 : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom.id).toNat + 40 ≤ 2 ^ 48)
    (hr_sp : rb.sp = sp - 192#64) (hr_x29 : rb.x29 = sp - 192#64 + 128#64)
    (hr0 : rb.x0 = inPtr) (hr8 : rb.x8 = sretPtr) :
    ReachesAt onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x018#64)
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x1f0#64)
      (CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb ∗ ptsToU64 inPtr dq w0 ∗ ptsToU64 (inPtr + 8#64) dq w1 ∗
        ptsToU64 (inPtr + 16#64) dq w2 ∗ ptsToU64 (inPtr + 24#64) dq w3 ∗
        ptsToU64 (inPtr + 32#64) dq w4 ∗ ptsToU64 (inPtr + 40#64) dq w5 ∗
        ptsToU64 (inPtr + 48#64) dq w6 ∗ ptsToU64 (inPtr + 56#64) dq w7 ∗
        ptsToUninit (sp - 192#64) 16 ∗ ptsToUninit (sp - 192#64 + 16#64) 16 ∗
        ptsToUninit (sp - 192#64 + 32#64) 8 ∗ ptsToUninit (sp - 192#64 + 48#64) 16 ∗
        ptsToUninit (sp - 192#64 + 64#64) 16 ∗ ptsToUninit (sp - 192#64 + 80#64) 8)
      (sepExists fun rb1 : MachineRegs =>
        ⌜rb1.sp = sp - 192#64 ∧ rb1.x29 = sp - 192#64 + 128#64 ∧ rb1.x19 = sretPtr ∧
          rb1.x0 = sp - 192#64 + 88#64 ∧ rb1.x1 = sp - 192#64 ∧
          rb1.x2 = pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom.id ∧ UpperCS rb rb1⌝ ∗
        CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb1 ∗
        ptsTo inPtr dq (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
          (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
          (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))) ∗
        ptsTo (sp - 192#64) .full (scalar52Bytes (wideLoW64 w0 w1 w2 w3 w4)) ∗
        ptsTo (sp - 192#64 + 48#64) .full (scalar52Bytes (wideHiW64 w4 w5 w6 w7))) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with x0 := inPtr, x8 := sretPtr, x29 := sp - 192#64 + 128#64, sp := sp - 192#64 } := by
    cases rb; dsimp only at *; subst hr_sp hr_x29 hr0 hr8; rfl
  rw [hrb]
  sym_chunk_steps (chunk := 16, latch := false) to 0x1f0
  rw [hwWide_lo_l0 w0 w1 w2 w3 w4, hwWide_lo_l1 w0 w1 w2 w3 w4,
      hwWide_lo_l2 w0 w1 w2 w3 w4, hwWide_lo_l3 w0 w1 w2 w3 w4, hwWide_lo_l4 w0 w1 w2 w3 w4,
      hwWide_hi_l0 w4 w5 w6 w7, hwWide_hi_l1 w4 w5 w6 w7,
      hwWide_hi_l2 w4 w5 w6 w7, hwWide_hi_l3 w4 w5 w6 w7, hwWide_hi_l4 w4 w5 w6 w7]
  simp only [ptsTo_pair64_split, BitVec.add_assoc, sp_off88]
  refine close_chunk ?_
  refine Carbon.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [ptsTo_leBytes64_x8, ptsTo_scalar52Bytes_eq (sp - 192#64),
      ptsTo_scalar52Bytes_eq (sp - 192#64 + 48#64)]
  dsimp only [scalar52PtsTo, ptsToU64]; simp only [BitVec.add_assoc]; sep_cancel

/-! ## 4. Chunk 2 (`0x1f4 -> 0x218`): Copy `loRed` & Setup `hi * R^2` Call -/

set_option maxHeartbeats 400000 in
private theorem wide_inter_mont_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (lo loRed : Scalar52)
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 192 ≤ sp.toNat)
    (_hro16 : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom.id).toNat + 40 ≤ 2 ^ 48)
    (hr_sp : rb.sp = sp - 192#64) (hr_x29 : rb.x29 = sp - 192#64 + 128#64) (hr19 : rb.x19 = sretPtr) :
    ReachesAt onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x1f4#64)
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x218#64)
      (CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb ∗ ptsTo (sp - 192#64) .full (scalar52Bytes lo) ∗
        ptsTo (sp - 192#64 + 88#64) .full (scalar52Bytes loRed))
      (sepExists fun rb2 : MachineRegs =>
        ⌜rb2.sp = sp - 192#64 ∧ rb2.x29 = sp - 192#64 + 128#64 ∧ rb2.x19 = sretPtr ∧
          rb2.x0 = sp - 192#64 + 88#64 ∧ rb2.x1 = sp - 192#64 + 48#64 ∧
          rb2.x2 = pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom.id ∧ UpperCS rb rb2⌝ ∗
        CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb2 ∗ ptsTo (sp - 192#64) .full (scalar52Bytes loRed) ∗
        ptsToUninit (sp - 192#64 + 88#64) 40) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with x19 := sretPtr, x29 := sp - 192#64 + 128#64, sp := sp - 192#64 } := by
    cases rb; dsimp only at *; subst hr_sp hr_x29 hr19; rfl
  rw [hrb]; sep_rw [ptsTo_uninit_of_full (sp - 192#64) (scalar52Bytes lo)]
  rw [length_scalar52Bytes lo, ptsTo_scalar52Bytes_q128 (sp - 192#64 + 88#64)]
  stack_frame split (sp - 192#64) [32, 8]; sym_block to 0x218; dsimp only [ptsToU128, ptsToU64]
  sep_rw [ptsTo_uninit_of_full (sp - 192#64 + 88#64) (Arm64.leBytes128 (loRed.l1 ++ loRed.l0)),
          ptsTo_uninit_of_full (sp - 192#64 + 88#64 + 16#64) (Arm64.leBytes128 (loRed.l3 ++ loRed.l2)),
          ptsTo_uninit_of_full (sp - 192#64 + 88#64 + 32#64) (Arm64.leBytes64 loRed.l4)]
  simp only [sp_off88, ptsTo_pair128_split, len_leBytes128, len_leBytes64]
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Carbon.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [ptsTo_scalar52Bytes_q128 (sp - 192#64), ptsToUninit_40_q128 (sp - 192#64 + 88#64)]
  dsimp only [ptsToU128, ptsToU64]; simp only [BitVec.add_assoc]; sep_cancel

/-! ## 5. Chunk 3 (`0x21c -> 0x2dc`): `loRed + hiRed` & Conditional Subtract `u - L` -/

set_option maxHeartbeats 400000 in
private theorem wide_add_sub_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (hi loRed hiRed : Scalar52)
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 192 ≤ sp.toNat)
    (hlo_can : Scalar52Canonical loRed) (hhi_can : Scalar52Canonical hiRed)
    (hr_sp : rb.sp = sp - 192#64) (hr_x29 : rb.x29 = sp - 192#64 + 128#64) (hr19 : rb.x19 = sretPtr) :
    ReachesAt onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x21c#64)
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x2dc#64)
      (CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb ∗ ptsTo (sp - 192#64) .full (scalar52Bytes loRed) ∗
        ptsTo (sp - 192#64 + 48#64) .full (scalar52Bytes hi) ∗
        ptsTo (sp - 192#64 + 88#64) .full (scalar52Bytes hiRed))
      (sepExists fun rb3 : MachineRegs => sepExists fun u : Scalar52 => sepExists fun d : Scalar52 =>
        ⌜rb3.sp = sp - 192#64 ∧ rb3.x29 = sp - 192#64 + 128#64 ∧ rb3.x19 = sretPtr ∧
          rb3.x0 = d.l4 >>> 63 ∧ rb3.x20 = d.l4 ∧
          rb3.x21 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧ rb3.x22 = d.l2 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb3.x23 = d.l0 &&& 0x000f_ffff_ffff_ffff#64 ∧ rb3.x24 = d.l1 &&& 0x000f_ffff_ffff_ffff#64 ∧
          UpperCS rb rb3 ∧
          u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧
          u.l3.toNat < 2 ^ 52 ∧ u.l4.toNat < 2 ^ 46 ∧
          scalar52Val u = scalar52Val loRed + scalar52Val hiRed ∧ scalar52Val u < 2 * edOrderL ∧
          d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64 ∧
          d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
          d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
          d.l3 = u.l3 + d.l2.sshiftRight 63 ∧
          d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64⌝ ∗
        CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb3 ∗ ptsToUninit (sp - 192#64) 40 ∗
        ptsToUninit (sp - 192#64 + 48#64) 40 ∗ ptsToUninit (sp - 192#64 + 88#64) 40) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with x19 := sretPtr, x29 := sp - 192#64 + 128#64, sp := sp - 192#64 } := by
    cases rb; dsimp only at *; subst hr_sp hr_x29 hr19; rfl
  rw [hrb]
  sep_rw [ptsTo_uninit_of_full (sp - 192#64 + 48#64) (scalar52Bytes hi)]
  rw [length_scalar52Bytes hi, ptsTo_scalar52Bytes_eq (sp - 192#64),
      ptsTo_scalar52Bytes_q128 (sp - 192#64 + 88#64)]
  dsimp only [scalar52PtsTo]
  stack_frame split (sp - 192#64 + 48#64) [16, 16, 8]
  sym_block to 0x234; simp only [ptsTo_leBytes128_split64]
  sym_block to 0x258; simp only [ptsTo_leBytes128_split64]
  sym_block to 0x2dc; simp only [d2_sub_norm]; dsimp only [ptsToU128, ptsToU64]
  sep_rw [ptsTo_uninit_of_full (sp - 192#64) (Arm64.leBytes64 loRed.l0), ptsTo_uninit_of_full (sp - 192#64 + 8#64) (Arm64.leBytes64 loRed.l1),
          ptsTo_uninit_of_full (sp - 192#64 + 16#64) (Arm64.leBytes64 loRed.l2), ptsTo_uninit_of_full (sp - 192#64 + 24#64) (Arm64.leBytes64 loRed.l3),
          ptsTo_uninit_of_full (sp - 192#64 + 32#64) (Arm64.leBytes64 loRed.l4), ptsTo_uninit_of_full (sp - 192#64 + 48#64) (Arm64.leBytes64 hiRed.l0),
          ptsTo_uninit_of_full (sp - 192#64 + 48#64 + 8#64) (Arm64.leBytes64 hiRed.l1), ptsTo_uninit_of_full (sp - 192#64 + 64#64) (Arm64.leBytes64 hiRed.l2),
          ptsTo_uninit_of_full (sp - 192#64 + 64#64 + 8#64) (Arm64.leBytes64 hiRed.l3), ptsTo_uninit_of_full (sp - 192#64 + 80#64) (Arm64.leBytes64 hiRed.l4),
          ptsTo_uninit_of_full (sp - 192#64 + 88#64) (Arm64.leBytes128 (hiRed.l1 ++ hiRed.l0)),
          ptsTo_uninit_of_full (sp - 192#64 + 88#64 + 16#64) (Arm64.leBytes128 (hiRed.l3 ++ hiRed.l2)),
          ptsTo_uninit_of_full (sp - 192#64 + 88#64 + 32#64) (Arm64.leBytes64 hiRed.l4)]
  simp only [len_leBytes128, len_leBytes64]
  let t0 := loRed.l0 + hiRed.l0; let t1 := (hiRed.l1 + (t0 >>> 52)) + loRed.l1
  let t2 := (loRed.l2 + hiRed.l2) + (t1 >>> 52); let t3 := (loRed.l3 + hiRed.l3) + (t2 >>> 52)
  let t4 := (loRed.l4 + hiRed.l4) + (t3 >>> 52)
  have hp52 : (2 ^ 52 : Nat) = 4503599627370496 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl⟩
  rcases hlo_can with ⟨⟨hlo0, hlo1, hlo2, hlo3, hlo4⟩, hloL⟩
  rcases hhi_can with ⟨⟨hhi0, hhi1, hhi2, hhi3, hhi4⟩, hhiL⟩
  have ht0 : t0.toNat = loRed.l0.toNat + hiRed.l0.toNat := BitVec.toNat_add_of_lt (by omega)
  have ht0_shr : (t0 >>> 52).toNat < 4 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have ht1 : t1.toNat = loRed.l1.toNat + hiRed.l1.toNat + (t0 >>> 52).toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by omega)]; omega), BitVec.toNat_add_of_lt (by omega)]; omega
  have ht1_shr : (t1 >>> 52).toNat < 4 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have ht2 : t2.toNat = loRed.l2.toNat + hiRed.l2.toNat + (t1 >>> 52).toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by omega)]; omega), BitVec.toNat_add_of_lt (by omega)]
  have ht2_shr : (t2 >>> 52).toNat < 4 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have ht3 : t3.toNat = loRed.l3.toNat + hiRed.l3.toNat + (t2 >>> 52).toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by omega)]; omega), BitVec.toNat_add_of_lt (by omega)]
  have ht3_shr : (t3 >>> 52).toNat < 4 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have ht4 : t4.toNat = loRed.l4.toNat + hiRed.l4.toNat + (t3 >>> 52).toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by omega)]; omega), BitVec.toNat_add_of_lt (by omega)]
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt⟩ := scalar52_add_carry_spec
    ⟨hlo0, hlo1, hlo2, hlo3, hlo4⟩ ⟨hhi0, hhi1, hhi2, hhi3, hhi4⟩ hloL hhiL ht0 ht1 ht2 ht3 ht4
  let u : Scalar52 := ⟨t0 &&& 0x000f_ffff_ffff_ffff#64, t1 &&& 0x000f_ffff_ffff_ffff#64,
    t2 &&& 0x000f_ffff_ffff_ffff#64, t3 &&& 0x000f_ffff_ffff_ffff#64, t4 &&& 0x000f_ffff_ffff_ffff#64⟩
  let d0 := u.l0 + 0xfffd9ce5a30a2c13#64; let d1 := (u.l1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
  let d2 := (u.l2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64; let d3 := u.l3 + d2.sshiftRight 63
  let d : Scalar52 := ⟨d0, d1, d2, d3, (u.l4 + d3.sshiftRight 63) + 0xfffff00000000000#64⟩
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Carbon.Entails.trans ?_ (Carbon.sepExists_intro _ u)
  refine Carbon.Entails.trans ?_ (Carbon.sepExists_intro _ d)
  refine Carbon.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {},
    hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, rfl, rfl, rfl, rfl, rfl⟩ ?_
  rw [ptsToUninit_40_u64 (sp - 192#64), ptsToUninit_40_u64 (sp - 192#64 + 48#64), ptsToUninit_40_q128 (sp - 192#64 + 88#64)]
  simp only [BitVec.add_assoc]; sep_cancel

/-! ## 6. Chunks 4a, 4b, 4c (`0x2e0 -> 0x46c`): Masked Select, AdvSIMD Pack, & Epilogue -/

private def Ro16Ok (pl : LinkPlacement) (a : ObjDataAtom) : Prop :=
  (pl.atomAddr a.id).toNat % 16 = 0 ∧ (pl.atomAddr a.id).toNat + 16 ≤ 2 ^ 48

private abbrev cst16PtsTo1 (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off0Atom.id) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off10Atom.id) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off20Atom.id) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off30Atom.id) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off40Atom.id) .discarded 0xffffffffffffffecfffffffffffffff4#128

private abbrev cst16PtsTo2 (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off50Atom.id) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off60Atom.id) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off70Atom.id) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off80Atom.id) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_off90Atom.id) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_offa0Atom.id) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_offb0Atom.id) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (pl.atomAddr curve25519_dalek_cst16_offc0Atom.id) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

set_option maxHeartbeats 400000 in
private theorem wide_pack1_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (d : Scalar52)
    (hc0 : Ro16Ok pl curve25519_dalek_cst16_off0Atom) (hc1 : Ro16Ok pl curve25519_dalek_cst16_off10Atom)
    (hc2 : Ro16Ok pl curve25519_dalek_cst16_off20Atom) (hc3 : Ro16Ok pl curve25519_dalek_cst16_off30Atom)
    (hc4 : Ro16Ok pl curve25519_dalek_cst16_off40Atom)
    (hr_sp : rb.sp = sp - 192#64) (hr19 : rb.x19 = sretPtr)
    (hr0 : rb.x0 = ((d.l4 >>> 63).truncate 8).zeroExtend 64) (hr20 : rb.x20 = d.l4)
    (hr21 : rb.x21 = d.l3 &&& 0x000f_ffff_ffff_ffff#64) (hr22 : rb.x22 = d.l2 &&& 0x000f_ffff_ffff_ffff#64)
    (hr23 : rb.x23 = d.l0 &&& 0x000f_ffff_ffff_ffff#64) (hr24 : rb.x24 = d.l1 &&& 0x000f_ffff_ffff_ffff#64) :
    let mask := 0#64 - (((d.l4 >>> 63).truncate 8).zeroExtend 64)
    let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d.l0 &&& 0x000f_ffff_ffff_ffff#64)
    let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)) + (s0 >>> 52)
    let seam01 := (s0 >>> 48 &&& 15#64) ||| (s1 <<< 4); let d4_add := d.l4 + (mask &&& 0x100000000000#64)
    let s2 := ((mask &&& 0x14def9#64) + (d.l2 &&& 0x000f_ffff_ffff_ffff#64)) + (s1 >>> 52)
    ReachesAt onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x2e0#64)
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x374#64)
      (CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb ∗ cst16PtsTo1 pl)
      (sepExists fun rb4a : MachineRegs =>
        ⌜rb4a.sp = sp - 192#64 ∧ rb4a.x19 = sretPtr ∧ rb4a.x8 = d4_add ∧ rb4a.x9 = s0 ∧ rb4a.x10 = s1 ∧
          rb4a.x11 = seam01 ∧ rb4a.x12 = s2 ∧ rb4a.x21 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb4a.simd.v0 = 0xffffffffffffffdcffffffffffffffe4#128 ∧ rb4a.simd.v1 = 0xffffffffffffffecfffffffffffffff4#128 ∧
          rb4a.simd.v2 = 0xfffffffffffffffc0000000000000000#128 ∧ rb4a.simd.v3 = 0xfffffffffffffff0fffffffffffffff8#128 ∧
          rb4a.simd.v4 = 0x0000000000000000ffffffffffffffd4#128 ∧ rb4a.simd.v5 = s1 ++ s1 ∧
          rb4a.simd.v6 = 0#64 ++ seam01 ∧ rb4a.simd.v18 = s0 ++ s0 ∧ UpperCS rb rb4a⌝ ∗
        CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb4a ∗ cst16PtsTo1 pl) := by
  intro mask s0 s1 seam01 d4_add s2; dsimp only [ReachesAt, cst16PtsTo1]
  rcases hc0 with ⟨_, _⟩; rcases hc1 with ⟨_, _⟩; rcases hc2 with ⟨_, _⟩; rcases hc3 with ⟨_, _⟩; rcases hc4 with ⟨_, _⟩
  have hrb : rb = { rb with
      x0 := ((d.l4 >>> 63).truncate 8).zeroExtend 64, x19 := sretPtr, x20 := d.l4,
      x21 := d.l3 &&& 0x000f_ffff_ffff_ffff#64, x22 := d.l2 &&& 0x000f_ffff_ffff_ffff#64,
      x23 := d.l0 &&& 0x000f_ffff_ffff_ffff#64, x24 := d.l1 &&& 0x000f_ffff_ffff_ffff#64, sp := sp - 192#64 } := by
    cases rb; dsimp only at *; subst hr_sp hr19 hr0 hr20 hr21 hr22 hr23 hr24; rfl
  rw [hrb]; sym_chunk_steps (chunk := 16, latch := false) to 0x374
  simp only [uxtb_uxtb_eq, w13_14def9, ubfx_48_4_norm, dup2d_append_zero, zext128_eq_append]
  refine close_chunk (Carbon.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩ (by sep_cancel))

set_option maxHeartbeats 400000 in
private theorem wide_pack2_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr s0 s1 seam01 s2 r3 d4_add : BitVec 64)
    (hc5 : Ro16Ok pl curve25519_dalek_cst16_off50Atom) (hc6 : Ro16Ok pl curve25519_dalek_cst16_off60Atom)
    (hc7 : Ro16Ok pl curve25519_dalek_cst16_off70Atom) (hc8 : Ro16Ok pl curve25519_dalek_cst16_off80Atom)
    (hc9 : Ro16Ok pl curve25519_dalek_cst16_off90Atom) (hca : Ro16Ok pl curve25519_dalek_cst16_offa0Atom)
    (hcb : Ro16Ok pl curve25519_dalek_cst16_offb0Atom) (hcc : Ro16Ok pl curve25519_dalek_cst16_offc0Atom)
    (hr_sp : rb.sp = sp - 192#64) (hr19 : rb.x19 = sretPtr)
    (hr8 : rb.x8 = d4_add) (hr9 : rb.x9 = s0) (hr10 : rb.x10 = s1)
    (hr11 : rb.x11 = seam01) (hr12 : rb.x12 = s2) (hr21 : rb.x21 = r3)
    (hv0 : rb.simd.v0 = 0xffffffffffffffdcffffffffffffffe4#128) (hv1 : rb.simd.v1 = 0xffffffffffffffecfffffffffffffff4#128)
    (hv2 : rb.simd.v2 = 0xfffffffffffffffc0000000000000000#128) (hv3 : rb.simd.v3 = 0xfffffffffffffff0fffffffffffffff8#128)
    (hv4 : rb.simd.v4 = 0x0000000000000000ffffffffffffffd4#128)
    (hv5 : rb.simd.v5 = s1 ++ s1) (hv6 : rb.simd.v6 = 0#64 ++ seam01) (hv18 : rb.simd.v18 = s0 ++ s0) :
    let s3 := r3 + (s2 >>> 52); let seam23 := (s2 >>> 48 &&& 15#64) ||| (s3 <<< 4); let s4 := d4_add + (s3 >>> 52)
    ReachesAt onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x374#64)
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x41c#64)
      (CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb ∗ cst16PtsTo2 pl)
      (sepExists fun rb4b : MachineRegs =>
        ⌜rb4b.sp = sp - 192#64 ∧ rb4b.x19 = sretPtr ∧
          rb4b.simd.v0 = (s1 >>> 36) ++ (s1 >>> 28) ∧ rb4b.simd.v1 = (s1 >>> 20) ++ (s1 >>> 12) ∧
          rb4b.simd.v2 = (s1 >>> 4) ++ seam01 ∧ rb4b.simd.v3 = (s2 >>> 16) ++ (s2 >>> 8) ∧
          rb4b.simd.v4 = s2 ++ (s1 >>> 44) ∧ rb4b.simd.v5 = (s4 >>> 8) ++ s4 ∧
          rb4b.simd.v6 = (s4 >>> 40) ++ (s4 >>> 32) ∧ rb4b.simd.v7 = seam23 ++ (s2 >>> 40) ∧
          rb4b.simd.v16 = (s4 >>> 24) ++ (s4 >>> 16) ∧ rb4b.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24) ∧
          rb4b.simd.v18 = (s0 >>> 40) ++ (s0 >>> 32) ∧ rb4b.simd.v19 = (s0 >>> 24) ++ (s0 >>> 16) ∧
          rb4b.simd.v20 = (s0 >>> 8) ++ s0 ∧ rb4b.simd.v22 = (s3 >>> 44) ++ (s3 >>> 36) ∧
          rb4b.simd.v23 = (s3 >>> 12) ++ (s3 >>> 4) ∧ rb4b.simd.v24 = (s3 >>> 28) ++ (s3 >>> 20) ∧
          UpperCS rb rb4b⌝ ∗
        CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb4b ∗ cst16PtsTo2 pl) := by
  intro s3 seam23 s4; dsimp only [ReachesAt, cst16PtsTo2]
  rcases hc5 with ⟨_, _⟩; rcases hc6 with ⟨_, _⟩; rcases hc7 with ⟨_, _⟩; rcases hc8 with ⟨_, _⟩
  rcases hc9 with ⟨_, _⟩; rcases hca with ⟨_, _⟩; rcases hcb with ⟨_, _⟩; rcases hcc with ⟨_, _⟩
  have hrb : rb = { rb with
      sp := sp - 192#64, x8 := d4_add, x9 := s0, x10 := s1, x11 := seam01, x12 := s2,
      x19 := sretPtr, x21 := r3,
      simd := { rb.simd with
        v0 := 0xffffffffffffffdcffffffffffffffe4#128, v1 := 0xffffffffffffffecfffffffffffffff4#128,
        v2 := 0xfffffffffffffffc0000000000000000#128, v3 := 0xfffffffffffffff0fffffffffffffff8#128,
        v4 := 0x0000000000000000ffffffffffffffd4#128,
        v5 := s1 ++ s1, v6 := 0#64 ++ seam01, v18 := s0 ++ s0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    rcases simd; dsimp only at *
    subst hr_sp hr19 hr8 hr9 hr10 hr11 hr12 hr21 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv18; rfl
  rw [hrb]
  sym_chunk_steps (chunk := 16, latch := false) to 0x41c
  simp only [dup2d_append_zero, zext128_eq_append, ins2d_1_append, ubfx_48_4_norm]
  rw [ushl2d_eq s1 s1 0xffffffffffffffdc#64 0xffffffffffffffe4#64 0xffffffffffffffdcffffffffffffffe4#128 _ _ (ushlLane64_neg _ _ 36) (ushlLane64_neg _ _ 28),
      ushl2d_eq s1 s1 0xffffffffffffffec#64 0xfffffffffffffff4#64 0xffffffffffffffecfffffffffffffff4#128 _ _ (ushlLane64_neg _ _ 20) (ushlLane64_neg _ _ 12),
      ushl2d_eq s1 seam01 0xfffffffffffffffc#64 0#64 0xfffffffffffffffc0000000000000000#128 _ _ (ushlLane64_neg _ _ 4) (ushlLane64_zero _),
      ushl2d_eq s2 s2 0xfffffffffffffff0#64 0xfffffffffffffff8#64 0xfffffffffffffff0fffffffffffffff8#128 _ _ (ushlLane64_neg _ _ 16) (ushlLane64_neg _ _ 8),
      ushl2d_eq s2 s1 0#64 0xffffffffffffffd4#64 0x0000000000000000ffffffffffffffd4#128 _ _ (ushlLane64_zero _) (ushlLane64_neg _ _ 44),
      ushl2d_eq s4 s4 0xfffffffffffffff8#64 0#64 0xfffffffffffffff80000000000000000#128 _ _ (ushlLane64_neg _ _ 8) (ushlLane64_zero _),
      ushl2d_eq s4 s4 0xffffffffffffffd8#64 0xffffffffffffffe0#64 0xffffffffffffffd8ffffffffffffffe0#128 _ _ (ushlLane64_neg _ _ 40) (ushlLane64_neg _ _ 32),
      ushl2d_eq seam23 s2 0#64 0xffffffffffffffd8#64 0x0000000000000000ffffffffffffffd8#128 _ _ (ushlLane64_zero _) (ushlLane64_neg _ _ 40),
      ushl2d_eq s4 s4 0xffffffffffffffe8#64 0xfffffffffffffff0#64 0xffffffffffffffe8fffffffffffffff0#128 _ _ (ushlLane64_neg _ _ 24) (ushlLane64_neg _ _ 16),
      ushl2d_eq s2 s2 0xffffffffffffffe0#64 0xffffffffffffffe8#64 0xffffffffffffffe0ffffffffffffffe8#128 _ _ (ushlLane64_neg _ _ 32) (ushlLane64_neg _ _ 24),
      ushl2d_eq s0 s0 0xffffffffffffffd8#64 0xffffffffffffffe0#64 0xffffffffffffffd8ffffffffffffffe0#128 _ _ (ushlLane64_neg _ _ 40) (ushlLane64_neg _ _ 32),
      ushl2d_eq s0 s0 0xffffffffffffffe8#64 0xfffffffffffffff0#64 0xffffffffffffffe8fffffffffffffff0#128 _ _ (ushlLane64_neg _ _ 24) (ushlLane64_neg _ _ 16),
      ushl2d_eq s0 s0 0xfffffffffffffff8#64 0#64 0xfffffffffffffff80000000000000000#128 _ _ (ushlLane64_neg _ _ 8) (ushlLane64_zero _),
      ushl2d_eq s3 s3 0xffffffffffffffd4#64 0xffffffffffffffdc#64 0xffffffffffffffd4ffffffffffffffdc#128 _ _ (ushlLane64_neg _ _ 44) (ushlLane64_neg _ _ 36),
      ushl2d_eq s3 s3 0xfffffffffffffff4#64 0xfffffffffffffffc#64 0xfffffffffffffff4fffffffffffffffc#128 _ _ (ushlLane64_neg _ _ 12) (ushlLane64_neg _ _ 4),
      ushl2d_eq s3 s3 0xffffffffffffffe4#64 0xffffffffffffffec#64 0xffffffffffffffe4ffffffffffffffec#128 _ _ (ushlLane64_neg _ _ 28) (ushlLane64_neg _ _ 20)]
  refine close_chunk ?_
  exact Carbon.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩
    (by sep_cancel)

set_option maxHeartbeats 400000 in
private theorem wide_epilogue_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr s0 s1 s2 s3 s4 : BitVec 64)
    {x19 x20 x21 x22 x23 x24 x29 x30 : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 192 ≤ sp.toNat) (_hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 192#64) (hr19 : rb.x19 = sretPtr)
    (hv0 : rb.simd.v0 = (s1 >>> 36) ++ (s1 >>> 28)) (hv1 : rb.simd.v1 = (s1 >>> 20) ++ (s1 >>> 12))
    (hv2 : rb.simd.v2 = (s1 >>> 4) ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)))
    (hv3 : rb.simd.v3 = (s2 >>> 16) ++ (s2 >>> 8)) (hv4 : rb.simd.v4 = s2 ++ (s1 >>> 44))
    (hv5 : rb.simd.v5 = (s4 >>> 8) ++ s4) (hv6 : rb.simd.v6 = (s4 >>> 40) ++ (s4 >>> 32))
    (hv7 : rb.simd.v7 = (((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4))) ++ (s2 >>> 40))
    (hv16 : rb.simd.v16 = (s4 >>> 24) ++ (s4 >>> 16)) (hv17 : rb.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24))
    (hv18 : rb.simd.v18 = (s0 >>> 40) ++ (s0 >>> 32)) (hv19 : rb.simd.v19 = (s0 >>> 24) ++ (s0 >>> 16))
    (hv20 : rb.simd.v20 = (s0 >>> 8) ++ s0) (hv22 : rb.simd.v22 = (s3 >>> 44) ++ (s3 >>> 36))
    (hv23 : rb.simd.v23 = (s3 >>> 12) ++ (s3 >>> 4)) (hv24 : rb.simd.v24 = (s3 >>> 28) ++ (s3 >>> 20)) :
    ReachesAt onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x41c#64)
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + 0x46c#64)
      (CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb ∗ ptsToUninit sretPtr 32 ∗
        ptsToU64 (sp - 192#64 + 128#64) .full x29 ∗ ptsToU64 (sp - 192#64 + 136#64) .full x30 ∗
        ptsToU64 (sp - 192#64 + 144#64) .full x24 ∗ ptsToU64 (sp - 192#64 + 152#64) .full x23 ∗
        ptsToU64 (sp - 192#64 + 160#64) .full x22 ∗ ptsToU64 (sp - 192#64 + 168#64) .full x21 ∗
        ptsToU64 (sp - 192#64 + 176#64) .full x20 ∗ ptsToU64 (sp - 192#64 + 184#64) .full x19)
      (sepExists fun rb_end : MachineRegs =>
        ⌜rb_end.sp = sp ∧ rb_end.x29 = x29 ∧ rb_end.x30 = x30 ∧ rb_end.x19 = x19 ∧ rb_end.x20 = x20 ∧
          rb_end.x21 = x21 ∧ rb_end.x22 = x22 ∧ rb_end.x23 = x23 ∧ rb_end.x24 = x24 ∧ UpperCS rb rb_end⌝ ∗
        CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
        regsOwn rb_end ∗ ptsTo sretPtr .full (scalar52PackedList ⟨s0, s1, s2, s3, s4⟩) ∗
        ptsToUninit (sp - 192#64 + 128#64) 64) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with sp := sp - 192#64, x19 := sretPtr, simd := { rb.simd with
        v0 := (s1 >>> 36) ++ (s1 >>> 28), v1 := (s1 >>> 20) ++ (s1 >>> 12),
        v2 := (s1 >>> 4) ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)), v3 := (s2 >>> 16) ++ (s2 >>> 8),
        v4 := s2 ++ (s1 >>> 44), v5 := (s4 >>> 8) ++ s4, v6 := (s4 >>> 40) ++ (s4 >>> 32),
        v7 := (((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4))) ++ (s2 >>> 40),
        v16 := (s4 >>> 24) ++ (s4 >>> 16), v17 := (s2 >>> 32) ++ (s2 >>> 24),
        v18 := (s0 >>> 40) ++ (s0 >>> 32), v19 := (s0 >>> 24) ++ (s0 >>> 16),
        v20 := (s0 >>> 8) ++ s0, v22 := (s3 >>> 44) ++ (s3 >>> 36),
        v23 := (s3 >>> 12) ++ (s3 >>> 4), v24 := (s3 >>> 28) ++ (s3 >>> 20) } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    rcases simd; dsimp only at *
    subst hr_sp hr19 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv22 hv23 hv24; rfl
  rw [hrb]; sym_chunk_steps (chunk := 16, latch := true) to 0x46c; dsimp only [ptsToU64]
  sep_rw [ptsTo_uninit_of_full (sp - 192#64 + 128#64) (Arm64.leBytes64 x29), ptsTo_uninit_of_full (sp - 192#64 + 136#64) (Arm64.leBytes64 x30),
          ptsTo_uninit_of_full (sp - 192#64 + 144#64) (Arm64.leBytes64 x24), ptsTo_uninit_of_full (sp - 192#64 + 152#64) (Arm64.leBytes64 x23),
          ptsTo_uninit_of_full (sp - 192#64 + 160#64) (Arm64.leBytes64 x22), ptsTo_uninit_of_full (sp - 192#64 + 168#64) (Arm64.leBytes64 x21),
          ptsTo_uninit_of_full (sp - 192#64 + 176#64) (Arm64.leBytes64 x20), ptsTo_uninit_of_full (sp - 192#64 + 184#64) (Arm64.leBytes64 x19)]
  simp only [len_leBytes64, Carbon.evalSimdPermuteVal_uzp1_16b,
    Carbon.evalSimdPermuteVal_uzp1_8h, Carbon.evalSimdPermuteVal_uzp1_4s]
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Carbon.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [← wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4, ptsToUninit_64_u64 (sp - 192#64 + 128#64)]
  simp only [BitVec.add_assoc]; sep_cancel

/-! ## 7. Top-Level `AbiCallOk` Theorems (`atom_ok`, `sym_ok`, & `sym_stack_ok`) -/

private theorem load_ro {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    (a : ObjDataAtom) (h : ScalarWideLoadedCtx pl ⊢ RODataAtomLoaded a pl := by unfold ScalarWideLoadedCtx; sep_cancel) :
    ctx ⊢ RODataAtomLoaded a pl := Entails.trans hctx h

private theorem sp_sub192_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (_hbnd : 192 ≤ sp.toNat) :
    (sp - 192#64).toNat % 16 = 0 := by
  have := sp.isLt; have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [BitVec.toNat_sub]; change (2 ^ 64 - 192 + sp.toNat) % 2 ^ 64 % 16 = 0; omega

private theorem call_mont_mul {onExit : ProcessOutcome → Prop} {ctx Pre R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (off : Nat) (nextOff : BitVec 64) {rb : MachineRegs} {spSub : BitVec 64}
    {post : BitVec 64 → SepProp} (outP aP bP : BitVec 64) (dA dB : Dfrac) (a b : Scalar52)
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    (hven : pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id off = none)
    (hrel : relocSiteAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.relocs off =
      some { offset := off, kind := .call26,
             target := .atom Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtomId 0,
             addend := 0 } := by rfl)
    (hw0 : (Arm64.word32OfBytesLE rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by rfl)
    (hnext : BitVec.ofNat 64 off + 4#64 = nextOff := by rfl)
    (hsp_eq : rb.sp = spSub) (hsp_al : spSub.toNat % 16 = 0)
    (hx0 : rb.x0 = outP) (hx1 : rb.x1 = aP) (hx2 : rb.x2 = bP)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hmul : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
    (hpre : Pre ⊢ ctx ∗ regsOwn rb ∗ StackBelow spSub 256 ∗
      (ptsToUninit outP 40 ∗ ptsTo aP dA (scalar52Bytes a) ∗ ptsTo bP dB (scalar52Bytes b)) ∗ R)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit
        (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + nextOff)
        (ctx ∗ regsOwn rb' ∗ StackBelow spSub 256 ∗
          ((sepExists fun out : Scalar52 =>
              ⌜Scalar52Canonical out ∧ scalar52Val out = (scalar52Val a * scalar52Val b * rInvModL) % edOrderL ∧
                (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
              ptsTo outP .full (scalar52Bytes out)) ∗
            ptsTo aP dA (scalar52Bytes a) ∗ ptsTo bP dB (scalar52Bytes b)) ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id + BitVec.ofNat 64 off)
      Pre post := by
  have hc_wide : ctx ⊢ CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl :=
    Entails.trans hctx (by unfold ScalarWideLoadedCtx; sep_cancel)
  have hc_mont : ctx ⊢ CodeAtomLoaded rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom pl ∗
      CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl :=
    Entails.trans hctx (by unfold ScalarWideLoadedCtx; sep_cancel)
  have hid : rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id =
      Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtomId := rfl
  have hok : AbiCallOk onExit
      (pl.callTarget rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id off
        (.atom Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtomId 0))
      ctx (scalar52MontgomeryMulSpec outP aP bP dA dB a b) := by
    have h := AbiCallOk.mono_ctx hc_mont
      (scalar52_montgomery_mul_atom_ok onExit pl outP aP bP dA dB a b hpl.ven_mont_4a4 hpl.sym_black_box)
    rw [hid] at h; simpa [LinkPlacement.callTarget, hven, LinkPlacement.targetBase] using h
  have hpre' : Pre ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp 256 ∗
      (scalar52MontgomeryMulSpec outP aP bP dA dB a b).pre rb ∗ R := by
    rw [hsp_eq]; refine Entails.trans hpre ?_; dsimp only [scalar52MontgomeryMulSpec]
    exact Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _
      (Carbon.sepConj_mono_left _ (Carbon.pure_sepConj_intro_left ⟨hx0, hx1, hx2, ha, hb, hmul⟩ Entails.rfl))))
  refine Reaches.mono_pre hpre' (step_atom_call26_frameX30
    (scalar52MontgomeryMulSpec_frameX30 outP aP bP dA dB a b) hc_wide hrel rfl rfl rfl hw0 rfl
    (hsp_eq ▸ hsp_al) (Nat.le_refl 256) hok fun rb' hcs => ?_)
  rw [BitVec.add_assoc, hnext, hsp_eq]; exact hcont rb' hcs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem scalar_from_bytes_mod_order_wide_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id)
      ctx (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs) := by
  have hc_wide : ctx ⊢ CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl :=
    Entails.trans hctx (by unfold ScalarWideLoadedCtx; sep_cancel)
  have hc_bb : ctx ⊢ CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl :=
    Entails.trans hctx (by unfold ScalarWideLoadedCtx; sep_cancel)
  have hbb_2dc : AbiCallOk onExit
      (pl.callTarget rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x2dc
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec := by
    simpa [LinkPlacement.callTarget, hpl.ven_wide_2dc, LinkPlacement.targetBase, hpl.sym_black_box] using
      AbiCallOk.mono_ctx hc_bb (subtle_black_box_u8_atom_ok onExit pl)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [scalarFromBytesModOrderWideSpec, scalarFromBytesModOrderWideStackSpec]
  sym_open_inv as ⟨hx0, hx8, hbs_len, hin_bnd, hsret_bnd⟩
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hbs_eq⟩ := exists_u64x8_of_len64 hbs_len; subst hbs_eq
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx8 hsp; subst x0 x8
  let rbInit : MachineRegs :=
    { x0 := inPtr, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7, x8 := sretPtr,
      x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14, x15 := x15, x16 := x16,
      x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21, x22 := x22, x23 := x23, x24 := x24,
      x25 := x25, x26 := x26, x27 := x27, x28 := x28, x29 := x29, x30 := x30, sp := sp,
      pstate := pstate, fpsr := fpsr, simd := simd }
  have hdup_code : ctx ⊢ ctx ∗ CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl :=
    Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (Carbon.sepConj_mono_right ctx hc_wide)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ hdup_code) ?_
  rw [ptsTo_leBytes64_x8 inPtr dq w0 w1 w2 w3 w4 w5 w6 w7]
  sym_stack_alloc 192; dsimp only at hsp_bound
  have hsp192 := sp_sub192_mod16 hsp hsp_bound
  stack_frame split (sp - 192#64) [16, 16, 8, 8, 16, 16, 8, 40, 16, 16, 16, 16]
  sym_block to 0x018; simp only [ptsTo_pair64_split, BitVec.add_assoc]
  generalize hrb0 : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb0
  have hup0 : UpperCS rbInit rb0 := by rw [← hrb0]; exact {}
  refine with_roData_scalar52 lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom scalar52RModL (load_ro hctx _)
    (hk := fun _hal17 hbnd17 => ?_)
  refine with_roData_scalar52 lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom scalar52RR (load_ro hctx _)
    (hk := fun _hal16 hbnd16 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off0Atom 0xfffffffffffffffc0000000000000000#128 (load_ro hctx _) (hk := fun ha0 hb0 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off10Atom 0xfffffffffffffff0fffffffffffffff8#128 (load_ro hctx _) (hk := fun ha1 hb1 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off20Atom 0x0000000000000000ffffffffffffffd4#128 (load_ro hctx _) (hk := fun ha2 hb2 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off30Atom 0xffffffffffffffdcffffffffffffffe4#128 (load_ro hctx _) (hk := fun ha3 hb3 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off40Atom 0xffffffffffffffecfffffffffffffff4#128 (load_ro hctx _) (hk := fun ha4 hb4 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off50Atom 0xffffffffffffffe8fffffffffffffff0#128 (load_ro hctx _) (hk := fun ha5 hb5 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off60Atom 0xfffffffffffffff80000000000000000#128 (load_ro hctx _) (hk := fun ha6 hb6 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off70Atom 0xffffffffffffffd8ffffffffffffffe0#128 (load_ro hctx _) (hk := fun ha7 hb7 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off80Atom 0x0000000000000000ffffffffffffffd8#128 (load_ro hctx _) (hk := fun ha8 hb8 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_off90Atom 0xffffffffffffffe0ffffffffffffffe8#128 (load_ro hctx _) (hk := fun ha9 hb9 => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_offa0Atom 0xffffffffffffffe4ffffffffffffffec#128 (load_ro hctx _) (hk := fun haa hba => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_offb0Atom 0xfffffffffffffff4fffffffffffffffc#128 (load_ro hctx _) (hk := fun hab hbb => ?_)
  refine with_roData_u128 curve25519_dalek_cst16_offc0Atom 0xffffffffffffffd4ffffffffffffffdc#128 (load_ro hctx _) (hk := fun hac hbc => ?_)
  refine apply_chunk (wide_unpack_reaches onExit pl rb0 sp inPtr sretPtr dq w0 w1 w2 w3 w4 w5 w6 w7
    hsp hsp_bound hin_bnd hbnd17 (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]))
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  clear hrb0
  sym_open_inv as ⟨rb1, h1_sp, h1_29, h1_19, h1_0, h1_1, h1_2, hup1⟩
  have hup01 := UpperCS.trans hup0 hup1; clear hup0 hup1
  have hle_split := leBytesToNat_leBytes64_x8_eq w0 w1 w2 w3 w4 w5 w6 w7
  have hlo_limbs := wideLoW64_limbs52 w0 w1 w2 w3 w4
  refine call_mont_mul 0x1f0 0x1f4#64 (sp - 192#64 + 88#64) (sp - 192#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom.id) .full .discarded
    (wideLoW64 w0 w1 w2 w3 w4) scalar52RModL hpl hctx hpl.ven_wide_1f0 rfl rfl rfl
    h1_sp hsp192 h1_0 h1_1 h1_2 hlo_limbs scalar52RModL_canonical.1.toLimbs52
    (mul_lt_pow2_260_edOrderL_of_canonical_right hlo_limbs scalar52RModL_canonical)
    (by sep_cancel; exact Entails.rfl) fun rb_c1 hcs1 => ?_
  have hup02 := UpperCS.trans hup01 (UpperCS.of_calleeSaved hcs1); clear hup01
  sym_open_inv as ⟨loRed, hlo_can, hlo_rinv, _hlo_mod⟩
  refine apply_chunk (wide_inter_mont_reaches onExit pl rb_c1 sp sretPtr (wideLoW64 w0 w1 w2 w3 w4) loRed
    hsp hsp_bound hbnd16 (hcs1.sp_eq.trans h1_sp) (hcs1.x29_eq.trans h1_29) (hcs1.x19_eq.trans h1_19))
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  clear hcs1 h1_sp h1_29 h1_19 h1_0 h1_1 h1_2
  sym_open_inv as ⟨rb2, h2_sp, h2_29, h2_19, h2_0, h2_1, h2_2, hup2⟩
  have hup03 := UpperCS.trans hup02 hup2; clear hup02 hup2
  have hhi_limbs := (wideHiW64_bounded w4 w5 w6 w7).toLimbs52
  refine call_mont_mul 0x218 0x21c#64 (sp - 192#64 + 88#64) (sp - 192#64 + 48#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom.id) .full .discarded
    (wideHiW64 w4 w5 w6 w7) scalar52RR hpl hctx hpl.ven_wide_218 rfl rfl rfl
    h2_sp hsp192 h2_0 h2_1 h2_2 hhi_limbs scalar52RR_canonical.1.toLimbs52
    (mul_lt_pow2_260_edOrderL_of_canonical_right hhi_limbs scalar52RR_canonical)
    (by sep_cancel; exact Entails.rfl) fun rb_c2 hcs2 => ?_
  have hup04 := UpperCS.trans hup03 (UpperCS.of_calleeSaved hcs2); clear hup03
  sym_open_inv as ⟨hiRed, hhi_can, hhi_rinv, _hhi_mod⟩
  refine apply_chunk (wide_add_sub_reaches onExit pl rb_c2 sp sretPtr (wideHiW64 w4 w5 w6 w7) loRed hiRed
    hsp hsp_bound hlo_can hhi_can (hcs2.sp_eq.trans h2_sp) (hcs2.x29_eq.trans h2_29) (hcs2.x19_eq.trans h2_19))
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  clear hcs2 h2_sp h2_29 h2_19 h2_0 h2_1 h2_2
  sym_open_inv as ⟨rb3, u, d, h3_sp, h3_29, h3_19, h3_0, h3_20, h3_21, h3_22, h3_23, h3_24, hup3,
    hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, hd0, hd1, hd2, hd3, hd4⟩
  have hup05 := UpperCS.trans hup04 hup3; clear hup04 hup3
  rcases rb3 with ⟨bx0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bx19, bx20, bx21, bx22, bx23, bx24, _, _, _, _, bx29, _, bsp, _, _, _⟩
  dsimp only at h3_sp h3_29 h3_19 h3_0 h3_20 h3_21 h3_22 h3_23 h3_24
  subst bsp bx29 bx19 bx0 bx20 bx21 bx22 bx23 bx24
  sym_call hbb_2dc
  have hup_bb := UpperCS.of_calleeSaved ‹CalleeSavedPreserved _ _›; clear ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_bb⟩; rw [hx0_bb]
  generalize hrb_c3 : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_c3
  have hup06 : UpperCS rbInit rb_c3 := by
    rw [← hrb_c3]; exact
      { x25_eq := hup05.x25_eq, x26_eq := hup05.x26_eq, x27_eq := hup05.x27_eq, x28_eq := hup05.x28_eq,
        d8_eq := hup_bb.d8_eq.trans hup05.d8_eq, d9_eq := hup_bb.d9_eq.trans hup05.d9_eq,
        d10_eq := hup_bb.d10_eq.trans hup05.d10_eq, d11_eq := hup_bb.d11_eq.trans hup05.d11_eq,
        d12_eq := hup_bb.d12_eq.trans hup05.d12_eq, d13_eq := hup_bb.d13_eq.trans hup05.d13_eq,
        d14_eq := hup_bb.d14_eq.trans hup05.d14_eq, d15_eq := hup_bb.d15_eq.trans hup05.d15_eq }
  clear hup05 hup_bb
  refine apply_chunk (wide_pack1_reaches onExit pl rb_c3 sp sretPtr d
    ⟨ha0, hb0⟩ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ ⟨ha3, hb3⟩ ⟨ha4, hb4⟩
    (by rw [← hrb_c3]) (by rw [← hrb_c3]) (by rw [← hrb_c3]) (by rw [← hrb_c3])
    (by rw [← hrb_c3]) (by rw [← hrb_c3]) (by rw [← hrb_c3]) (by rw [← hrb_c3]))
    (by dsimp only [cst16PtsTo1]; sep_cancel; exact Carbon.Entails.rfl) ?_
  clear hrb_c3
  sym_open_inv as ⟨rb4a, h4a_sp, h4a_19, h4a_8, h4a_9, h4a_10, h4a_11, h4a_12, h4a_21,
    hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv18, hup4a⟩
  have hup07 := UpperCS.trans hup06 hup4a; clear hup06 hup4a
  refine apply_chunk (wide_pack2_reaches onExit pl rb4a sp sretPtr _ _ _ _ _ _
    ⟨ha5, hb5⟩ ⟨ha6, hb6⟩ ⟨ha7, hb7⟩ ⟨ha8, hb8⟩ ⟨ha9, hb9⟩ ⟨haa, hba⟩ ⟨hab, hbb⟩ ⟨hac, hbc⟩
    h4a_sp h4a_19 h4a_8 h4a_9 h4a_10 h4a_11 h4a_12 h4a_21 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv18)
    (by dsimp only [cst16PtsTo2]; sep_cancel; exact Carbon.Entails.rfl) ?_
  clear h4a_sp h4a_19 h4a_8 h4a_9 h4a_10 h4a_11 h4a_12 h4a_21 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv18
  sym_open_inv as ⟨rb4b, h4b_sp, h4b_19, gw0, gw1, gw2, gw3, gw4, gw5, gw6, gw7,
    gw16, gw17, gw18, gw19, gw20, gw22, gw23, gw24, hup4b⟩
  have hup08 := UpperCS.trans hup07 hup4b; clear hup07 hup4b
  refine apply_chunk (wide_epilogue_reaches onExit pl rb4b sp sretPtr _ _ _ _ _
    hsp hsp_bound hsret_bnd h4b_sp h4b_19 gw0 gw1 gw2 gw3 gw4 gw5 gw6 gw7
    gw16 gw17 gw18 gw19 gw20 gw22 gw23 gw24)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  clear h4b_sp h4b_19 gw0 gw1 gw2 gw3 gw4 gw5 gw6 gw7 gw16 gw17 gw18 gw19 gw20 gw22 gw23 gw24
  sym_open_inv as ⟨rb_end, he_sp, he_29, he_30, he_19, he_20, he_21, he_22, he_23, he_24, hup_end⟩
  have hup_all := UpperCS.trans hup08 hup_end; clear hup08 hup_end
  let mask := 0#64 - (((d.l4 >>> 63).truncate 8).zeroExtend 64)
  let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d.l0 &&& 0x000f_ffff_ffff_ffff#64)
  let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)) + (s0 >>> 52)
  let s2 := ((mask &&& 0x14def9#64) + (d.l2 &&& 0x000f_ffff_ffff_ffff#64)) + (s1 >>> 52)
  let s3 := (d.l3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52); let s4 := (d.l4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
  let out : Scalar52 := ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
    s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  obtain ⟨hcan, hout_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
    hu0 hu1 hu2 hu3 hu4 hu_lt hd0 hd1 hd2 hd3 hd4 rfl rfl rfl rfl rfl (BitVec.add_comm _ _)
    (by dsimp only [s1]; rw [BitVec.add_assoc, BitVec.add_comm _ (s0 >>> 52), ← BitVec.add_assoc])
    (by dsimp only [s2]; rw [BitVec.add_comm (mask &&& 0x14def9#64) _]) rfl rfl (out := out) rfl
  have hout_val := wide_mont_add_mod_eq hle_split hlo_rinv hhi_rinv (by rw [hout_mod, ← hu_val])
  rw [scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4, hout_val]
  have hcs_final : CalleeSavedPreserved rbInit rb_end :=
    hup_all.to_calleeSaved he_19 he_20 he_21 he_22 he_23 he_24 he_29 he_sp
  rcases rb_end with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27, ex28, ex29, ex30, esp, _, _, _⟩
  rcases hcs_final with ⟨_, _, _, _, _, _, hex25, hex26, hex27, hex28, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only at he_sp he_29 he_30 he_19 he_20 he_21 he_22 he_23 he_24 hex25 hex26 hex27 hex28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  subst esp ex29 ex30 ex19 ex20 ex21 ex22 ex23 ex24 ex25 ex26 ex27 ex28
  stack_frame join (sp - 192#64); sym_stack_free
  rw [ptsTo_leBytes64_x8 inPtr dq w0 w1 w2 w3 w4 w5 w6 w7]; sym_ret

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
