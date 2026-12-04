/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarUnpack
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWideBase
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq

/-!
# Verification of `<&Scalar as Add>::add` & `<Scalar as Add>::add` (`ScalarAdd`)

Defines `scalarRefAddSym`, `scalarValAddSym`, `ScalarAddPlacement`, `ScalarAddLoadedCtx`,
the AAPCS64 `x8`-sret specification `scalarAddSpec` (`x0 = aPtr`, `x1 = bPtr`, `x8 = sretPtr`,
`stackNeed := 128`, computing `natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL)`),
and proves `AbiCallOk` contracts for both `<&Scalar as Add>::add` (`204` instructions:
32-byte hardware unpacking of `a` & `b`, 5-limb carry-propagated addition `u = a + b`,
constant-time conditional subtraction `u - edOrderL` via `subtle::black_box::<u8>`, and
13-constant AdvSIMD `ushl` + `uzp1` byte packing) and `<Scalar as Add>::add` (`1`-instruction
tail-jump wrapper).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches ReachesAt
  SepProp SepPersistent emp ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_uninit_of_full
  regsOwn sepExists step_atom_tail_jump26_conseq
)
open Carbon.ObjLink (AtomId CodeAtom LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open CryptoGames.XEdDSA (realScalarAdd)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 Scalar52Bounded scalar52Val bv64_and_mask52_toNat uxtb_uxtb_eq condSubL_spec d2_sub_norm
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  with_roData_u128 dup2d_eq_append zext128_eq_append ins2d_1_append ubfx_48_4_norm
  append_zero64_ushr_trunc64 scalar52PackedList limbsFromBytes32 limbsFromBytes32_bounded
  scalar52Val_limbsFromBytes32 scalar52_add_carry_spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarUnpack (
  hwUnpack_l0 hwUnpack_l1 hwUnpack_l2 hwUnpack_l3 hwUnpack_l4
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWideBase (
  scalar52PackedList_unmasked_eq_natToLeBytes32 ushl2d_const_eq wide_uzp1_trees_eq_packedList
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  list_len32_expand subtle_black_box_u8_atom_ok
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs7_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3addAtom
  rNvXsz_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3addAtom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom
  curve25519_dalek_cst16_off20Atom curve25519_dalek_cst16_off30Atom
  curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom
  curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom
  curve25519_dalek_cst16_off80Atom curve25519_dalek_cst16_off90Atom
  curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom
  cst16_off6e0Atom cst16_off6f0Atom cst16_off700Atom cst16_off710Atom
  cst16_off720Atom cst16_off730Atom cst16_off740Atom cst16_off750Atom
  cst16_off760Atom cst16_off770Atom cst16_off780Atom cst16_off790Atom
  cst16_off7a0Atom
)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

/-! ## 1. Symbols, Atoms, `SHF_MERGE` Table, Placement, & Loaded Context -/

/-- Mangled symbol of `<&Scalar as core::ops::arith::Add>::add`. -/
@[expose] def scalarRefAddSym : String :=
  "_RNvXs7_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3add"

/-- Mangled symbol of `<Scalar as core::ops::arith::Add>::add`. -/
@[expose] def scalarValAddSym : String :=
  "_RNvXsz_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3add"

abbrev scalarRefAddAtom : CodeAtom :=
  rNvXs7_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3addAtom

abbrev scalarValAddAtom : CodeAtom :=
  rNvXsz_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3addAtom

/-- Co-located `SHF_MERGE` `.rodata.cst16` `(secondary, primary)` pairs for `<&Scalar as Add>::add`
(`13/13` byte-identical reuse of `ScalarWideLoadedCtx`). -/
@[expose] def scalarAddRoMergePairs : List (AtomId × AtomId) :=
  [(cst16_off6e0Atom.id, curve25519_dalek_cst16_off0Atom.id),
   (cst16_off6f0Atom.id, curve25519_dalek_cst16_off10Atom.id),
   (cst16_off700Atom.id, curve25519_dalek_cst16_off20Atom.id),
   (cst16_off710Atom.id, curve25519_dalek_cst16_off30Atom.id),
   (cst16_off720Atom.id, curve25519_dalek_cst16_off40Atom.id),
   (cst16_off730Atom.id, curve25519_dalek_cst16_off50Atom.id),
   (cst16_off740Atom.id, curve25519_dalek_cst16_off60Atom.id),
   (cst16_off750Atom.id, curve25519_dalek_cst16_off70Atom.id),
   (cst16_off760Atom.id, curve25519_dalek_cst16_off80Atom.id),
   (cst16_off770Atom.id, curve25519_dalek_cst16_off90Atom.id),
   (cst16_off780Atom.id, curve25519_dalek_cst16_offa0Atom.id),
   (cst16_off790Atom.id, curve25519_dalek_cst16_offb0Atom.id),
   (cst16_off7a0Atom.id, curve25519_dalek_cst16_offc0Atom.id)]

/-- Static placement invariants for `<&Scalar as Add>::add` and `<Scalar as Add>::add`. -/
structure ScalarAddPlacement (pl : LinkPlacement) : Prop where
  sym_ref_add : pl.symAddr scalarRefAddSym = pl.atomAddr scalarRefAddAtom.id := by decide
  sym_val_add : pl.symAddr scalarValAddSym = pl.atomAddr scalarValAddAtom.id := by decide
  sym_black_box :
    pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by
    decide
  ven_ref_add : pl.veneerAt scalarRefAddAtom.id 0x01a0 = none := by decide
  ven_val_add : pl.veneerAt scalarValAddAtom.id 0x0000 = none := by decide

/-- Persistent loaded code and `.rodata.cst16` context for `<&Scalar as Add>::add` and
`<Scalar as Add>::add`. -/
@[expose] def ScalarAddLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scalarRefAddAtom pl ∗
  CodeAtomLoaded scalarValAddAtom pl ∗
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  RODataAtomLoaded cst16_off6e0Atom pl ∗ RODataAtomLoaded cst16_off6f0Atom pl ∗
  RODataAtomLoaded cst16_off700Atom pl ∗ RODataAtomLoaded cst16_off710Atom pl ∗
  RODataAtomLoaded cst16_off720Atom pl ∗ RODataAtomLoaded cst16_off730Atom pl ∗
  RODataAtomLoaded cst16_off740Atom pl ∗ RODataAtomLoaded cst16_off750Atom pl ∗
  RODataAtomLoaded cst16_off760Atom pl ∗ RODataAtomLoaded cst16_off770Atom pl ∗
  RODataAtomLoaded cst16_off780Atom pl ∗ RODataAtomLoaded cst16_off790Atom pl ∗
  RODataAtomLoaded cst16_off7a0Atom pl

instance instSepPersistentScalarAddLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarAddLoadedCtx pl) := by
  unfold ScalarAddLoadedCtx; infer_instance

/-! ## 2. AAPCS64 Specification (`scalarAddSpec`) & `realScalarAdd` Bridge -/

/-- AAPCS64 `x8`-sret contract for `<&Scalar as Add>::add(a @ x0, b @ x1, sret @ x8)` and
`<Scalar as Add>::add`: given canonical 32-byte scalars `a, b < edOrderL`, writes
`natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL)` to `sretPtr` (`stackNeed := 128`). -/
@[expose] def scalarAddSpec (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0 = aPtr ∧ rb.x1 = bPtr ∧ rb.x8 = sretPtr ∧
      a.length = 32 ∧ b.length = 32 ∧
      leBytesToNat a < edOrderL ∧ leBytesToNat b < edOrderL ∧
      aPtr.toNat + 32 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗
    ptsTo sretPtr .full (natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL))

@[simp] theorem scalarAddSpec_frameX16 (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) :
    (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem scalarAddSpec_frameX30 (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) :
    (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Pure bridge relating `scalarAddSpec`'s output bytes to `CryptoGames.XEdDSA.realScalarAdd`. -/
theorem realScalarAdd_eq_natToLeBytes {a b : List (BitVec 8)}
    (ha : a.length = 32) (hb : b.length = 32) :
    (realScalarAdd (a.map UInt8.ofBitVec) (b.map UInt8.ofBitVec)).map UInt8.toBitVec =
      natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL) := by
  have hvec (xs : List (BitVec 8)) (hxs : xs.length = 32) :
      (CryptoGames.XEdDSA.u8Vec 32 (xs.map UInt8.ofBitVec)).toList = xs := by
    change List.take 32 ((xs.map UInt8.ofBitVec).map UInt8.toBitVec ++ List.replicate 32 0#8) = xs
    rw [List.map_map]
    have hmap : ∀ ys : List (BitVec 8), ys.map (UInt8.toBitVec ∘ UInt8.ofBitVec) = ys := fun ys => by
      induction ys with
      | nil => rfl
      | cons x rest ih => simp [Function.comp, ih]
    rw [hmap xs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  unfold realScalarAdd
  rw [hvec a ha, hvec b hb, List.map_map]
  induction (natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL)) with
  | nil => rfl
  | cons x rest ih => simp [Function.comp, ih]

/-! ## 3. Private Memory, `UpperCS`, AdvSIMD, & Chunk Framing Helpers -/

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

private theorem UpperCS.trans {a b c : MachineRegs} (h1 : UpperCS a b) (h2 : UpperCS b c) :
    UpperCS a c :=
  { x25_eq := h2.x25_eq.trans h1.x25_eq, x26_eq := h2.x26_eq.trans h1.x26_eq,
    x27_eq := h2.x27_eq.trans h1.x27_eq, x28_eq := h2.x28_eq.trans h1.x28_eq,
    d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq,
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq,
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq,
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }

private theorem UpperCS.of_calleeSaved {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    UpperCS a b :=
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
    d11_eq := h.d11_eq, d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq,
    d15_eq := h.d15_eq }

private theorem apply_chunk {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64}
    {P Q F Cur : SepProp} {post : BitVec 64 → SepProp} (hchunk : ReachesAt onExit pc midPc P Q)
    (hsplit : Cur ⊢ P ∗ F) (hcont : Reaches onExit midPc (Q ∗ F) post) : Reaches onExit pc Cur post :=
  ReachesAt.to_reaches (ReachesAt.conseq hsplit Entails.rfl (ReachesAt.frame F hchunk)) hcont

private theorem close_chunk_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre : SepProp} {R : MachineRegs → SepProp} (rb : MachineRegs) (hR : Pre ⊢ R rb) :
    ReachesAt onExit pc pc Pre (sepExists R) :=
  Reaches.mono_post
    (fun _ => Carbon.sepConj_mono_right _ (Entails.trans hR (Carbon.sepExists_intro R rb)))
    (Reaches.refl onExit pc Pre)

private theorem close_chunk {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {R : MachineRegs → SepProp}
    (hR : (ctx ∗ regsOwn rb ∗ rest) ⊢ R rb) :
    ReachesAt onExit pc pc (ctx ∗ regsOwn rb ∗ rest) (sepExists R) :=
  close_chunk_rb rb hR

private theorem len_leBytes64 (v : BitVec 64) : (Arm64.leBytes64 v).length = 8 := by
  simp [Arm64.leBytes64]

private theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 x ++ Arm64.leBytes64 y) =
      (ptsToU64 p dq x ∗ ptsToU64 (p + 8#64) dq y) := by
  rw [Carbon.ptsTo_append (by simp), len_leBytes64]; rfl

private theorem ptsToUninit_64_u64 (p : BitVec 64) :
    ptsToUninit p 64 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
      ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8) := by
  change ptsToUninit p (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) = _
  iterate 7 rw [Carbon.ptsToUninit_add (by decide)]
  simp [BitVec.add_assoc]

private theorem word32_4 (a b c d : BitVec 8) :
    Arm64.word32OfBytesLE [a, b, c, d] 0 = d ++ c ++ b ++ a := rfl

private theorem word32_8_0 (a b c d e f g h : BitVec 8) :
    Arm64.word32OfBytesLE [a, b, c, d, e, f, g, h] 0 = d ++ c ++ b ++ a := rfl

private theorem word32_8_4 (a b c d e f g h : BitVec 8) :
    Arm64.word32OfBytesLE [a, b, c, d, e, f, g, h] 4 = h ++ g ++ f ++ e := rfl

private theorem word16_2 (a b : BitVec 8) :
    Arm64.word16OfBytesLE [a, b] 0 = b ++ a := rfl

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
  ¬(0 ≤ (BitVec.truncate 8 (0#64 ++ c)).toInt) ∧
  ¬(64 ≤ (-(BitVec.truncate 8 (0#64 ++ c)).toInt).toNat) ∧
  (-(BitVec.truncate 8 (0#64 ++ c)).toInt).toNat = sh

private theorem ushlLane64_neg (a c : BitVec 64) (sh : Nat) (h : NegShOk c sh := by decide) :
    ushlLane64 a c = a >>> sh := by
  rcases h with ⟨h1, h2, h3⟩; dsimp only [ushlLane64]; simp only [h1, h2, ↓reduceIte]
  rw [h3, append_zero64_ushr_trunc64]

private theorem ushlLane64_zero (a : BitVec 64) : ushlLane64 a 0#64 = a := by
  have h : 0 ≤ (BitVec.truncate 8 (0#64 ++ 0#64)).toInt ∧
      ¬(64 ≤ (BitVec.truncate 8 (0#64 ++ 0#64)).toInt.toNat) ∧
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
    (BitVec.zeroExtend 64 (BitVec.truncate 32 57081#64) &&& 18446744069414649855#64 |||
      1310720#64)) = 0x14def9#64 := by decide

private theorem dup2d_append_zero (x : BitVec 64) :
    Arm64.mapSimdLanes true 64 0#128 (fun _ => (0#64 ++ x : BitVec 128) &&& 0xffffffffffffffff#128) =
      x ++ x := by
  rw [← zext128_eq_append]; exact dup2d_eq_append x

private def Ro16Ok (pl : LinkPlacement) (a : ObjDataAtom) : Prop :=
  (pl.atomAddr a.id).toNat % 16 = 0 ∧ (pl.atomAddr a.id).toNat + 16 ≤ 2 ^ 48

private abbrev cst16PtsTo1 (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off6e0Atom.id) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off6f0Atom.id) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off700Atom.id) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off710Atom.id) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off720Atom.id) .discarded 0xffffffffffffffecfffffffffffffff4#128

private abbrev cst16PtsTo2 (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off730Atom.id) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off740Atom.id) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off750Atom.id) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off760Atom.id) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off770Atom.id) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off780Atom.id) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (pl.atomAddr cst16_off790Atom.id) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (pl.atomAddr cst16_off7a0Atom.id) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

/-! ## 4. Chunk 1 (`0x018 -> 0x1a0`): 32-Byte Unpack, Carry Add, & Conditional Subtract `u - L` -/

set_option maxHeartbeats 400000 in
private theorem add_unpack1a_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (_ha_bnd : aPtr.toNat + 32 ≤ 2 ^ 64) (_hb_bnd : bPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 64#64) (hr_x29 : rb.x29 = sp - 64#64)
    (hr0 : rb.x0 = aPtr) (hr1 : rb.x1 = bPtr) (hr19 : rb.x19 = sretPtr) :
    let x11a := ((((a3 ++ a2 ++ a1 ++ a0).zeroExtend 64 ||| (a4.zeroExtend 64 <<< 32)) |||
      (a5.zeroExtend 64 <<< 40)) ||| (a6.zeroExtend 64 <<< 48))
    let x16a := ((((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64) ++
      (((a13.zeroExtend 64 <<< 40) ||| (a14.zeroExtend 64 <<< 48)) |||
        (a15.zeroExtend 64 <<< 56)) : BitVec 128) >>> 40).truncate 64
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x018#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x094#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗
        ptsTo aPtr dqA [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] ∗
        ptsTo bPtr dqB [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
      (sepExists fun rbA : MachineRegs =>
        ⌜rbA.sp = sp - 64#64 ∧ rbA.x29 = sp - 64#64 ∧ rbA.x1 = bPtr ∧ rbA.x19 = sretPtr ∧
          rbA.x3 = (a25 ++ a24).zeroExtend 64 ∧
          rbA.x8 = a31.zeroExtend 64 ∧
          rbA.x9 = ((a29 ++ a28 ++ a27 ++ a26).zeroExtend 64 ||| (a30.zeroExtend 64 <<< 32)) ∧
          rbA.x10 = ((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64 |||
            ((a23 ++ a22 ++ a21 ++ a20).zeroExtend 64 <<< 32)) ∧
          rbA.x11 = x11a ∧
          rbA.x12 = (x11a ||| (a7.zeroExtend 64 <<< 56)) ∧
          rbA.x13 = ((a11 ++ a10 ++ a9 ++ a8).zeroExtend 64 ||| (a12.zeroExtend 64 <<< 32)) ∧
          rbA.x14 = (((b3 ++ b2 ++ b1 ++ b0).zeroExtend 64 ||| (b4.zeroExtend 64 <<< 32)) |||
            (b5.zeroExtend 64 <<< 40)) ∧
          rbA.x16 = x16a ∧
          UpperCS rb rbA⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rbA ∗
        ptsTo aPtr dqA [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] ∗
        ptsTo bPtr dqB [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  intro x11a x16a; dsimp only [ReachesAt]
  have hrb : rb = { rb with x0 := aPtr, x1 := bPtr, x19 := sretPtr, x29 := sp - 64#64, sp := sp - 64#64 } := by
    cases rb; dsimp only at *; subst hr_sp hr_x29 hr0 hr1 hr19; rfl
  rw [hrb]
  sym_block to 0x05c
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
    simp only [word32_4, word32_8_0, word32_8_4])
  sym_block to 0x094
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
    simp only [word32_4, word16_2])
  refine close_chunk ?_
  exact Carbon.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩
    (by sep_cancel)

set_option maxHeartbeats 400000 in
private theorem add_unpack1b_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp bPtr sretPtr : BitVec 64) (dqB : Dfrac)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (_hb_bnd : bPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 64#64) (hr_x29 : rb.x29 = sp - 64#64)
    (hr1 : rb.x1 = bPtr) (hr19 : rb.x19 = sretPtr)
    (hr3 : rb.x3 = (a25 ++ a24).zeroExtend 64)
    (hr8 : rb.x8 = a31.zeroExtend 64)
    (hr9 : rb.x9 = ((a29 ++ a28 ++ a27 ++ a26).zeroExtend 64 ||| (a30.zeroExtend 64 <<< 32)))
    (hr10 : rb.x10 = ((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64 |||
      ((a23 ++ a22 ++ a21 ++ a20).zeroExtend 64 <<< 32)))
    (hr11 : rb.x11 = ((((a3 ++ a2 ++ a1 ++ a0).zeroExtend 64 ||| (a4.zeroExtend 64 <<< 32)) |||
      (a5.zeroExtend 64 <<< 40)) ||| (a6.zeroExtend 64 <<< 48)))
    (hr12 : rb.x12 = (((((a3 ++ a2 ++ a1 ++ a0).zeroExtend 64 ||| (a4.zeroExtend 64 <<< 32)) |||
      (a5.zeroExtend 64 <<< 40)) ||| (a6.zeroExtend 64 <<< 48)) ||| (a7.zeroExtend 64 <<< 56)))
    (hr13 : rb.x13 = ((a11 ++ a10 ++ a9 ++ a8).zeroExtend 64 ||| (a12.zeroExtend 64 <<< 32)))
    (hr14 : rb.x14 = (((b3 ++ b2 ++ b1 ++ b0).zeroExtend 64 ||| (b4.zeroExtend 64 <<< 32)) |||
      (b5.zeroExtend 64 <<< 40)))
    (hr16 : rb.x16 = ((((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64) ++
      (((a13.zeroExtend 64 <<< 40) ||| (a14.zeroExtend 64 <<< 48)) |||
        (a15.zeroExtend 64 <<< 56)) : BitVec 128) >>> 40).truncate 64) :
    let a := limbsFromBytes32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                              a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    let b := limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                              b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    let t0 := b.l0 + a.l0
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x094#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x0e4#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗
        ptsTo bPtr dqB [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
      (sepExists fun rbM : MachineRegs =>
        ⌜rbM.sp = sp - 64#64 ∧ rbM.x29 = sp - 64#64 ∧ rbM.x1 = bPtr ∧ rbM.x19 = sretPtr ∧
          rbM.x3 = (a25 ++ a24).zeroExtend 64 ∧
          rbM.x8 = a31.zeroExtend 64 ∧
          rbM.x9 = ((a29 ++ a28 ++ a27 ++ a26).zeroExtend 64 ||| (a30.zeroExtend 64 <<< 32)) ∧
          rbM.x10 = ((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64 |||
            ((a23 ++ a22 ++ a21 ++ a20).zeroExtend 64 <<< 32)) ∧
          rbM.x11 = t0 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rbM.x12 = a.l1 + (t0 >>> 52) ∧
          rbM.x13 = a.l2 ∧
          rbM.x15 = b.l1 ∧
          rbM.x17 = ((b13.zeroExtend 64 <<< 40) ||| (b14.zeroExtend 64 <<< 48)) ∧
          rbM.x18 = b15.zeroExtend 64 ∧
          UpperCS rb rbM⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rbM ∗
        ptsTo bPtr dqB [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  intro a b t0; dsimp only [ReachesAt]
  have hrb : rb = { rb with
      sp := sp - 64#64, x29 := sp - 64#64, x1 := bPtr, x19 := sretPtr,
      x3 := (a25 ++ a24).zeroExtend 64, x8 := a31.zeroExtend 64,
      x9 := ((a29 ++ a28 ++ a27 ++ a26).zeroExtend 64 ||| (a30.zeroExtend 64 <<< 32)),
      x10 := ((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64 |||
        ((a23 ++ a22 ++ a21 ++ a20).zeroExtend 64 <<< 32)),
      x11 := ((((a3 ++ a2 ++ a1 ++ a0).zeroExtend 64 ||| (a4.zeroExtend 64 <<< 32)) |||
        (a5.zeroExtend 64 <<< 40)) ||| (a6.zeroExtend 64 <<< 48)),
      x12 := (((((a3 ++ a2 ++ a1 ++ a0).zeroExtend 64 ||| (a4.zeroExtend 64 <<< 32)) |||
        (a5.zeroExtend 64 <<< 40)) ||| (a6.zeroExtend 64 <<< 48)) ||| (a7.zeroExtend 64 <<< 56)),
      x13 := ((a11 ++ a10 ++ a9 ++ a8).zeroExtend 64 ||| (a12.zeroExtend 64 <<< 32)),
      x14 := (((b3 ++ b2 ++ b1 ++ b0).zeroExtend 64 ||| (b4.zeroExtend 64 <<< 32)) |||
        (b5.zeroExtend 64 <<< 40)),
      x16 := ((((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64) ++
        (((a13.zeroExtend 64 <<< 40) ||| (a14.zeroExtend 64 <<< 48)) |||
          (a15.zeroExtend 64 <<< 56)) : BitVec 128) >>> 40).truncate 64 } := by
    cases rb; dsimp only at *
    subst hr_sp hr_x29 hr1 hr19 hr3 hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr16; rfl
  rw [hrb]
  have ha_l0 := (hwUnpack_l0 a0 a1 a2 a3 a4 a5 a6).1
  have ha_l1 := (hwUnpack_l1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).1
  have ha_l2 := (hwUnpack_l2 a13 a14 a15 a16 a17 a18 a19).1
  have hb_l0 := (hwUnpack_l0 b0 b1 b2 b3 b4 b5 b6).1
  have hb_l1 := (hwUnpack_l1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12).1
  sym_block to 0x0cc
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
    simp only [word32_4]
    rw [show _ &&& 4503599627370495#64 = a.l0 from ha_l0,
        show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = a.l1 from ha_l1,
        show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 40) &&& 4503599627370495#64 = a.l2 from ha_l2,
        show _ &&& 4503599627370495#64 = b.l0 from hb_l0])
  sym_block to 0x0e4
  (conv in (regsOwn _) =>
    rw [show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = b.l1 from hb_l1])
  refine close_chunk ?_
  exact Carbon.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩
    (by sep_cancel)

set_option maxHeartbeats 400000 in
private theorem add_unpack2_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp bPtr sretPtr : BitVec 64) (dqB : Dfrac)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (haL : leBytesToNat [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                         a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] < edOrderL)
    (hbL : leBytesToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] < edOrderL)
    (_hb_bnd : bPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 64#64) (hr_x29 : rb.x29 = sp - 64#64)
    (hr1 : rb.x1 = bPtr) (hr19 : rb.x19 = sretPtr)
    (hr3 : rb.x3 = (a25 ++ a24).zeroExtend 64)
    (hr8 : rb.x8 = a31.zeroExtend 64)
    (hr9 : rb.x9 = ((a29 ++ a28 ++ a27 ++ a26).zeroExtend 64 ||| (a30.zeroExtend 64 <<< 32)))
    (hr10 : rb.x10 = ((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64 |||
      ((a23 ++ a22 ++ a21 ++ a20).zeroExtend 64 <<< 32)))
    (hr11 : rb.x11 =
      ((limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                         b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31).l0 +
       (limbsFromBytes32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                         a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31).l0) &&&
      0x000f_ffff_ffff_ffff#64)
    (hr12 : rb.x12 =
      (limbsFromBytes32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                        a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31).l1 +
      (((limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                          b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31).l0 +
        (limbsFromBytes32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                          a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31).l0) >>> 52))
    (hr13 : rb.x13 =
      (limbsFromBytes32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                        a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31).l2)
    (hr15 : rb.x15 =
      (limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                        b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31).l1)
    (hr17 : rb.x17 = ((b13.zeroExtend 64 <<< 40) ||| (b14.zeroExtend 64 <<< 48)))
    (hr18 : rb.x18 = b15.zeroExtend 64) :
    let a := limbsFromBytes32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                              a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    let b := limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                              b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x0e4#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x1a0#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗
        ptsTo bPtr dqB [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
      (sepExists fun rb1 : MachineRegs => sepExists fun u : Scalar52 => sepExists fun d : Scalar52 =>
        ⌜rb1.sp = sp - 64#64 ∧ rb1.x29 = sp - 64#64 ∧ rb1.x19 = sretPtr ∧
          rb1.x0 = d.l4 >>> 63 ∧ rb1.x20 = d.l4 ∧
          rb1.x21 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb1.x22 = d.l2 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb1.x23 = d.l0 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb1.x24 = d.l1 &&& 0x000f_ffff_ffff_ffff#64 ∧
          UpperCS rb rb1 ∧
          u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧
          u.l3.toNat < 2 ^ 52 ∧ u.l4.toNat < 2 ^ 46 ∧
          scalar52Val u = scalar52Val a + scalar52Val b ∧ scalar52Val u < 2 * edOrderL ∧
          d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64 ∧
          d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
          d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
          d.l3 = u.l3 + d.l2.sshiftRight 63 ∧
          d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb1 ∗
        ptsTo bPtr dqB [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  intro a b; dsimp only [ReachesAt]
  let t0 := b.l0 + a.l0
  have hrb : rb = { rb with
      sp := sp - 64#64, x29 := sp - 64#64, x1 := bPtr, x19 := sretPtr,
      x3 := (a25 ++ a24).zeroExtend 64, x8 := a31.zeroExtend 64,
      x9 := ((a29 ++ a28 ++ a27 ++ a26).zeroExtend 64 ||| (a30.zeroExtend 64 <<< 32)),
      x10 := ((a19 ++ a18 ++ a17 ++ a16).zeroExtend 64 |||
        ((a23 ++ a22 ++ a21 ++ a20).zeroExtend 64 <<< 32)),
      x11 := t0 &&& 0x000f_ffff_ffff_ffff#64, x12 := a.l1 + (t0 >>> 52),
      x13 := a.l2, x15 := b.l1,
      x17 := ((b13.zeroExtend 64 <<< 40) ||| (b14.zeroExtend 64 <<< 48)),
      x18 := b15.zeroExtend 64 } := by
    cases rb; dsimp only at *
    subst hr_sp hr_x29 hr1 hr19 hr3 hr8 hr9 hr10 hr11 hr12 hr13 hr15 hr17 hr18; rfl
  rw [hrb]
  have ha_l3 := (hwUnpack_l3 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25).1
  have ha_l4 := (hwUnpack_l4 a26 a27 a28 a29 a30 a31).1
  have hb_l2 := (hwUnpack_l2 b13 b14 b15 b16 b17 b18 b19).1
  have hb_l3 := (hwUnpack_l3 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25).1
  have hb_l4 := (hwUnpack_l4 b26 b27 b28 b29 b30 b31).1
  sym_block to 0x120
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
    simp only [word32_4, word32_8_0, word32_8_4]
    rw [show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 28) = a.l3 from ha_l3,
        show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 40) &&& 4503599627370495#64 = b.l2 from hb_l2])
  sym_block to 0x160
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
    simp only [word32_4, word32_8_0, word32_8_4, word16_2]
    rw [show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 28) = b.l3 from hb_l3,
        show (((_ : BitVec 64) ||| (a30.zeroExtend 64 <<< 32)) ||| (a31.zeroExtend 64 <<< 40)) = a.l4 from ha_l4,
        show (((_ : BitVec 64) ||| (b30.zeroExtend 64 <<< 32)) ||| (b31.zeroExtend 64 <<< 40)) = b.l4 from hb_l4])
  sym_block to 0x1a0
  simp only [d2_sub_norm]
  let t1 := (a.l1 + (t0 >>> 52)) + b.l1
  let t2 := (a.l2 + (t1 >>> 52)) + b.l2
  let t3 := (a.l3 + (t2 >>> 52)) + b.l3
  let t4 := (a.l4 + b.l4) + (t3 >>> 52)
  have ha_bnd' : Scalar52Bounded a := limbsFromBytes32_bounded a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
  have hb_bnd' : Scalar52Bounded b := limbsFromBytes32_bounded b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  have haL' : scalar52Val a < edOrderL := by rw [scalar52Val_limbsFromBytes32]; exact haL
  have hbL' : scalar52Val b < edOrderL := by rw [scalar52Val_limbsFromBytes32]; exact hbL
  rcases ha_bnd' with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb_bnd' with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have hp52 : (2 ^ 52 : Nat) = 4503599627370496 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl⟩
  have ht0 : t0.toNat = a.l0.toNat + b.l0.toNat := by
    rw [BitVec.toNat_add_of_lt (by omega)]; omega
  have ht0_shr : (t0 >>> 52).toNat < 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have ht1 : t1.toNat = a.l1.toNat + b.l1.toNat + (t0 >>> 52).toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by omega)]; omega),
        BitVec.toNat_add_of_lt (by omega)]; omega
  have ht1_shr : (t1 >>> 52).toNat < 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have ht2 : t2.toNat = a.l2.toNat + b.l2.toNat + (t1 >>> 52).toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by omega)]; omega),
        BitVec.toNat_add_of_lt (by omega)]; omega
  have ht2_shr : (t2 >>> 52).toNat < 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have ht3 : t3.toNat = a.l3.toNat + b.l3.toNat + (t2 >>> 52).toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by omega)]; omega),
        BitVec.toNat_add_of_lt (by omega)]; omega
  have ht3_shr : (t3 >>> 52).toNat < 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have ht4 : t4.toNat = a.l4.toNat + b.l4.toNat + (t3 >>> 52).toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by omega)]; omega),
        BitVec.toNat_add_of_lt (by omega)]
  have ht4_mask : t4 &&& 0x000f_ffff_ffff_ffff#64 = t4 := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_and_mask52_toNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt⟩ := scalar52_add_carry_spec
    ⟨ha0, ha1, ha2, ha3, ha4⟩ ⟨hb0, hb1, hb2, hb3, hb4⟩ haL' hbL' ht0 ht1 ht2 ht3 ht4
  let u : Scalar52 := ⟨t0 &&& 0x000f_ffff_ffff_ffff#64, t1 &&& 0x000f_ffff_ffff_ffff#64,
    t2 &&& 0x000f_ffff_ffff_ffff#64, t3 &&& 0x000f_ffff_ffff_ffff#64, t4 &&& 0x000f_ffff_ffff_ffff#64⟩
  let d0 := u.l0 + 0xfffd9ce5a30a2c13#64
  let d1 := (u.l1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
  let d2 := (u.l2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64
  let d3 := u.l3 + d2.sshiftRight 63
  let d : Scalar52 := ⟨d0, d1, d2, d3, (u.l4 + d3.sshiftRight 63) + 0xfffff00000000000#64⟩
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Entails.trans ?_ (Carbon.sepExists_intro _ u)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ d)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, {},
    hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [d, u]; rw [ht4_mask]
  · dsimp only [d, u]; rw [ht4_mask]

private theorem add_unpack_sub_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (haL : leBytesToNat [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                         a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] < edOrderL)
    (hbL : leBytesToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] < edOrderL)
    (ha_bnd : aPtr.toNat + 32 ≤ 2 ^ 64) (hb_bnd : bPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 64#64) (hr_x29 : rb.x29 = sp - 64#64)
    (hr0 : rb.x0 = aPtr) (hr1 : rb.x1 = bPtr) (hr19 : rb.x19 = sretPtr) :
    let a := limbsFromBytes32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                              a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    let b := limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                              b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x018#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x1a0#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗
        ptsTo aPtr dqA [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] ∗
        ptsTo bPtr dqB [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
      (sepExists fun rb1 : MachineRegs => sepExists fun u : Scalar52 => sepExists fun d : Scalar52 =>
        ⌜rb1.sp = sp - 64#64 ∧ rb1.x29 = sp - 64#64 ∧ rb1.x19 = sretPtr ∧
          rb1.x0 = d.l4 >>> 63 ∧ rb1.x20 = d.l4 ∧
          rb1.x21 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb1.x22 = d.l2 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb1.x23 = d.l0 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb1.x24 = d.l1 &&& 0x000f_ffff_ffff_ffff#64 ∧
          UpperCS rb rb1 ∧
          u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧
          u.l3.toNat < 2 ^ 52 ∧ u.l4.toNat < 2 ^ 46 ∧
          scalar52Val u = scalar52Val a + scalar52Val b ∧ scalar52Val u < 2 * edOrderL ∧
          d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64 ∧
          d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
          d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
          d.l3 = u.l3 + d.l2.sshiftRight 63 ∧
          d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb1 ∗
        ptsTo aPtr dqA [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] ∗
        ptsTo bPtr dqB [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  intro a b; dsimp only [ReachesAt]
  refine apply_chunk (add_unpack1a_reaches onExit pl rb sp aPtr bPtr sretPtr dqA dqB
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    ha_bnd hb_bnd hr_sp hr_x29 hr0 hr1 hr19)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨rbA, hA_sp, hA_29, hA_1, hA_19, hA_3, hA_8, hA_9, hA_10, hA_11, hA_12,
    hA_13, hA_14, hA_16, hupA⟩
  refine apply_chunk (add_unpack1b_reaches onExit pl rbA sp bPtr sretPtr dqB
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    hb_bnd hA_sp hA_29 hA_1 hA_19 hA_3 hA_8 hA_9 hA_10 hA_11 hA_12 hA_13 hA_14 hA_16)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨rbM, hM_sp, hM_29, hM_1, hM_19, hM_3, hM_8, hM_9, hM_10, hM_11, hM_12,
    hM_13, hM_15, hM_17, hM_18, hupM⟩
  refine apply_chunk (add_unpack2_reaches onExit pl rbM sp bPtr sretPtr dqB
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    haL hbL hb_bnd hM_sp hM_29 hM_1 hM_19 hM_3 hM_8 hM_9 hM_10 hM_11 hM_12
    hM_13 hM_15 hM_17 hM_18)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨rb1, u, d, h1_sp, h1_29, h1_19, h1_0, h1_20, h1_21, h1_22, h1_23, h1_24, hup1,
    hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, hd0, hd1, hd2, hd3, hd4⟩
  refine close_chunk_rb rb1 ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ u)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ d)
  exact Carbon.pure_sepConj_intro_left
    ⟨h1_sp, h1_29, h1_19, h1_0, h1_20, h1_21, h1_22, h1_23, h1_24,
      UpperCS.trans (UpperCS.trans hupA hupM) hup1,
      hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, hd0, hd1, hd2, hd3, hd4⟩
    (by sep_cancel)

/-! ## 5. Chunks 2, 3, 4 (`0x1a4 -> 0x32c`): Masked Select, AdvSIMD Pack, & Epilogue -/

set_option maxHeartbeats 400000 in
private theorem add_pack1_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (d : Scalar52)
    (hc0 : Ro16Ok pl cst16_off6e0Atom) (hc1 : Ro16Ok pl cst16_off6f0Atom)
    (hc2 : Ro16Ok pl cst16_off700Atom) (hc3 : Ro16Ok pl cst16_off710Atom)
    (hc4 : Ro16Ok pl cst16_off720Atom)
    (hr_sp : rb.sp = sp - 64#64) (hr19 : rb.x19 = sretPtr)
    (hr0 : rb.x0 = ((d.l4 >>> 63).truncate 8).zeroExtend 64) (hr20 : rb.x20 = d.l4)
    (hr21 : rb.x21 = d.l3 &&& 0x000f_ffff_ffff_ffff#64) (hr22 : rb.x22 = d.l2 &&& 0x000f_ffff_ffff_ffff#64)
    (hr23 : rb.x23 = d.l0 &&& 0x000f_ffff_ffff_ffff#64) (hr24 : rb.x24 = d.l1 &&& 0x000f_ffff_ffff_ffff#64) :
    let mask := 0#64 - (((d.l4 >>> 63).truncate 8).zeroExtend 64)
    let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d.l0 &&& 0x000f_ffff_ffff_ffff#64)
    let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)) + (s0 >>> 52)
    let seam01 := (s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)
    let d4_add := d.l4 + (mask &&& 0x100000000000#64)
    let s2 := ((d.l2 &&& 0x000f_ffff_ffff_ffff#64) + (mask &&& 0x14def9#64)) + (s1 >>> 52)
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x1a4#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x238#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗ cst16PtsTo1 pl)
      (sepExists fun rb2a : MachineRegs =>
        ⌜rb2a.sp = sp - 64#64 ∧ rb2a.x19 = sretPtr ∧ rb2a.x8 = d4_add ∧ rb2a.x9 = s0 ∧
          rb2a.x10 = s1 ∧ rb2a.x11 = seam01 ∧ rb2a.x12 = s2 ∧
          rb2a.x21 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb2a.simd.v0 = 0xffffffffffffffdcffffffffffffffe4#128 ∧
          rb2a.simd.v1 = 0xffffffffffffffecfffffffffffffff4#128 ∧
          rb2a.simd.v2 = 0xfffffffffffffffc0000000000000000#128 ∧
          rb2a.simd.v3 = 0xfffffffffffffff0fffffffffffffff8#128 ∧
          rb2a.simd.v4 = 0x0000000000000000ffffffffffffffd4#128 ∧
          rb2a.simd.v5 = s1 ++ s1 ∧ rb2a.simd.v6 = 0#64 ++ seam01 ∧
          rb2a.simd.v18 = s0 ++ s0 ∧ UpperCS rb rb2a⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb2a ∗ cst16PtsTo1 pl) := by
  intro mask s0 s1 seam01 d4_add s2; dsimp only [ReachesAt, cst16PtsTo1]
  rcases hc0 with ⟨_, _⟩; rcases hc1 with ⟨_, _⟩; rcases hc2 with ⟨_, _⟩
  rcases hc3 with ⟨_, _⟩; rcases hc4 with ⟨_, _⟩
  have hrb : rb = { rb with
      x0 := ((d.l4 >>> 63).truncate 8).zeroExtend 64, x19 := sretPtr, x20 := d.l4,
      x21 := d.l3 &&& 0x000f_ffff_ffff_ffff#64, x22 := d.l2 &&& 0x000f_ffff_ffff_ffff#64,
      x23 := d.l0 &&& 0x000f_ffff_ffff_ffff#64, x24 := d.l1 &&& 0x000f_ffff_ffff_ffff#64,
      sp := sp - 64#64 } := by
    cases rb; dsimp only at *; subst hr_sp hr19 hr0 hr20 hr21 hr22 hr23 hr24; rfl
  rw [hrb]; sym_chunk_steps (chunk := 16, latch := false) to 0x238
  simp only [uxtb_uxtb_eq, w13_14def9, ubfx_48_4_norm, dup2d_append_zero, zext128_eq_append]
  refine close_chunk (Carbon.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩
    (by sep_cancel))

set_option maxHeartbeats 400000 in
private theorem add_pack2_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr s0 s1 seam01 s2 r3 d4_add : BitVec 64)
    (hc5 : Ro16Ok pl cst16_off730Atom) (hc6 : Ro16Ok pl cst16_off740Atom)
    (hc7 : Ro16Ok pl cst16_off750Atom) (hc8 : Ro16Ok pl cst16_off760Atom)
    (hc9 : Ro16Ok pl cst16_off770Atom) (hca : Ro16Ok pl cst16_off780Atom)
    (hcb : Ro16Ok pl cst16_off790Atom) (hcc : Ro16Ok pl cst16_off7a0Atom)
    (hr_sp : rb.sp = sp - 64#64) (hr19 : rb.x19 = sretPtr)
    (hr8 : rb.x8 = d4_add) (hr9 : rb.x9 = s0) (hr10 : rb.x10 = s1)
    (hr11 : rb.x11 = seam01) (hr12 : rb.x12 = s2) (hr21 : rb.x21 = r3)
    (hv0 : rb.simd.v0 = 0xffffffffffffffdcffffffffffffffe4#128)
    (hv1 : rb.simd.v1 = 0xffffffffffffffecfffffffffffffff4#128)
    (hv2 : rb.simd.v2 = 0xfffffffffffffffc0000000000000000#128)
    (hv3 : rb.simd.v3 = 0xfffffffffffffff0fffffffffffffff8#128)
    (hv4 : rb.simd.v4 = 0x0000000000000000ffffffffffffffd4#128)
    (hv5 : rb.simd.v5 = s1 ++ s1) (hv6 : rb.simd.v6 = 0#64 ++ seam01)
    (hv18 : rb.simd.v18 = s0 ++ s0) :
    let s3 := r3 + (s2 >>> 52)
    let seam23 := (s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)
    let s4 := d4_add + (s3 >>> 52)
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x238#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x2e0#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗ cst16PtsTo2 pl)
      (sepExists fun rb2b : MachineRegs =>
        ⌜rb2b.sp = sp - 64#64 ∧ rb2b.x19 = sretPtr ∧
          rb2b.simd.v0 = (s1 >>> 36) ++ (s1 >>> 28) ∧ rb2b.simd.v1 = (s1 >>> 20) ++ (s1 >>> 12) ∧
          rb2b.simd.v2 = (s1 >>> 4) ++ seam01 ∧ rb2b.simd.v3 = (s2 >>> 16) ++ (s2 >>> 8) ∧
          rb2b.simd.v4 = s2 ++ (s1 >>> 44) ∧ rb2b.simd.v5 = (s4 >>> 8) ++ s4 ∧
          rb2b.simd.v6 = (s4 >>> 40) ++ (s4 >>> 32) ∧ rb2b.simd.v7 = seam23 ++ (s2 >>> 40) ∧
          rb2b.simd.v16 = (s4 >>> 24) ++ (s4 >>> 16) ∧ rb2b.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24) ∧
          rb2b.simd.v18 = (s0 >>> 40) ++ (s0 >>> 32) ∧ rb2b.simd.v19 = (s0 >>> 24) ++ (s0 >>> 16) ∧
          rb2b.simd.v20 = (s0 >>> 8) ++ s0 ∧ rb2b.simd.v22 = (s3 >>> 44) ++ (s3 >>> 36) ∧
          rb2b.simd.v23 = (s3 >>> 12) ++ (s3 >>> 4) ∧ rb2b.simd.v24 = (s3 >>> 28) ++ (s3 >>> 20) ∧
          UpperCS rb rb2b⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb2b ∗ cst16PtsTo2 pl) := by
  intro s3 seam23 s4; dsimp only [ReachesAt, cst16PtsTo2]
  rcases hc5 with ⟨_, _⟩; rcases hc6 with ⟨_, _⟩; rcases hc7 with ⟨_, _⟩; rcases hc8 with ⟨_, _⟩
  rcases hc9 with ⟨_, _⟩; rcases hca with ⟨_, _⟩; rcases hcb with ⟨_, _⟩; rcases hcc with ⟨_, _⟩
  have hrb : rb = { rb with
      sp := sp - 64#64, x8 := d4_add, x9 := s0, x10 := s1, x11 := seam01, x12 := s2,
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
  sym_chunk_steps (chunk := 16, latch := false) to 0x2e0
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
private theorem add_epilogue_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr s0 s1 s2 s3 s4 : BitVec 64)
    {x19 x20 x21 x22 x23 x24 x29 x30 : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 64 ≤ sp.toNat) (_hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 64#64) (hr19 : rb.x19 = sretPtr)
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
      (pl.atomAddr scalarRefAddAtom.id + 0x2e0#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x32c#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗ ptsToUninit sretPtr 32 ∗
        ptsToU64 (sp - 64#64) .full x29 ∗ ptsToU64 (sp - 64#64 + 8#64) .full x30 ∗
        ptsToU64 (sp - 64#64 + 16#64) .full x24 ∗ ptsToU64 (sp - 64#64 + 24#64) .full x23 ∗
        ptsToU64 (sp - 64#64 + 32#64) .full x22 ∗ ptsToU64 (sp - 64#64 + 40#64) .full x21 ∗
        ptsToU64 (sp - 64#64 + 48#64) .full x20 ∗ ptsToU64 (sp - 64#64 + 56#64) .full x19)
      (sepExists fun rb_end : MachineRegs =>
        ⌜rb_end.sp = sp ∧ rb_end.x29 = x29 ∧ rb_end.x30 = x30 ∧ rb_end.x19 = x19 ∧ rb_end.x20 = x20 ∧
          rb_end.x21 = x21 ∧ rb_end.x22 = x22 ∧ rb_end.x23 = x23 ∧ rb_end.x24 = x24 ∧ UpperCS rb rb_end⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb_end ∗
        ptsTo sretPtr .full (scalar52PackedList ⟨s0, s1, s2, s3, s4⟩) ∗
        ptsToUninit (sp - 64#64) 64) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with sp := sp - 64#64, x19 := sretPtr, simd := { rb.simd with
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
  rw [hrb]; sym_chunk_steps (chunk := 16, latch := true) to 0x32c; dsimp only [ptsToU64]
  sep_rw [ptsTo_uninit_of_full (sp - 64#64) (Arm64.leBytes64 x29),
          ptsTo_uninit_of_full (sp - 64#64 + 8#64) (Arm64.leBytes64 x30),
          ptsTo_uninit_of_full (sp - 64#64 + 16#64) (Arm64.leBytes64 x24),
          ptsTo_uninit_of_full (sp - 64#64 + 24#64) (Arm64.leBytes64 x23),
          ptsTo_uninit_of_full (sp - 64#64 + 32#64) (Arm64.leBytes64 x22),
          ptsTo_uninit_of_full (sp - 64#64 + 40#64) (Arm64.leBytes64 x21),
          ptsTo_uninit_of_full (sp - 64#64 + 48#64) (Arm64.leBytes64 x20),
          ptsTo_uninit_of_full (sp - 64#64 + 56#64) (Arm64.leBytes64 x19)]
  simp only [len_leBytes64, Carbon.evalSimdPermuteVal_uzp1_16b,
    Carbon.evalSimdPermuteVal_uzp1_8h, Carbon.evalSimdPermuteVal_uzp1_4s]
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Carbon.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [← wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4, ptsToUninit_64_u64 (sp - 64#64)]
  sep_cancel

/-! ## 6. Contracts -/

private theorem load_ro {pl : LinkPlacement} (a : ObjDataAtom)
    (h : ScalarAddLoadedCtx pl ⊢ RODataAtomLoaded a pl := by unfold ScalarAddLoadedCtx; sep_cancel) :
    ScalarAddLoadedCtx pl ⊢ RODataAtomLoaded a pl := h

set_option maxHeartbeats 400000 in
/-- Atom-addressed `AbiCallOk` contract for `<&Scalar as Add>::add`. -/
theorem scalar_ref_add_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarRefAddAtom.id)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hc_add : ScalarAddLoadedCtx pl ⊢ CodeAtomLoaded scalarRefAddAtom pl := by
    unfold ScalarAddLoadedCtx; sep_cancel
  have hc_bb : ScalarAddLoadedCtx pl ⊢
      CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl := by
    unfold ScalarAddLoadedCtx; sep_cancel
  have hbb_1a0 : AbiCallOk onExit
      (pl.callTarget scalarRefAddAtom.id 0x1a0
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      (ScalarAddLoadedCtx pl) subtleBlackBoxU8Spec := by
    have hsym' : pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
        pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id :=
      _hpl.sym_black_box
    simpa [LinkPlacement.callTarget, _hpl.ven_ref_add, LinkPlacement.targetBase, hsym'] using
      AbiCallOk.mono_ctx hc_bb (subtle_black_box_u8_atom_ok onExit pl)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [scalarAddSpec]
  sym_open_inv as ⟨hx0, hx1, hx8, ha_len, hb_len, haL, hbL, ha_bnd, hb_bnd, hsret_bnd⟩
  rcases list_len32_expand ha_len with
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, rfl⟩
  rcases list_len32_expand hb_len with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hx8 hsp; subst x0 x1 x8
  let rbInit : MachineRegs :=
    { x0 := aPtr, x1 := bPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
      x8 := sretPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
      x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
      x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
      x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
  have hdup_code : ScalarAddLoadedCtx pl ⊢
      ScalarAddLoadedCtx pl ∗ CodeAtomLoaded scalarRefAddAtom pl :=
    Entails.trans (Entails.of_eq (Carbon.pers_dup (ScalarAddLoadedCtx pl)))
      (Carbon.sepConj_mono_right _ hc_add)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ hdup_code) ?_
  sym_stack_alloc 64; dsimp only at hsp_bound
  have hsp64 : 64 ≤ sp.toNat := by omega
  stack_frame split (sp - 64#64) [16, 16, 16, 16]
  sym_block to 0x018; simp only [ptsTo_pair64_split, BitVec.add_assoc]
  generalize hrb0 : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb0
  have hup0 : UpperCS rbInit rb0 := by rw [← hrb0]; exact {}
  refine with_roData_u128 cst16_off6e0Atom 0xfffffffffffffffc0000000000000000#128 (load_ro _) (hk := fun ha0 hb0 => ?_)
  refine with_roData_u128 cst16_off6f0Atom 0xfffffffffffffff0fffffffffffffff8#128 (load_ro _) (hk := fun ha1 hb1 => ?_)
  refine with_roData_u128 cst16_off700Atom 0x0000000000000000ffffffffffffffd4#128 (load_ro _) (hk := fun ha2 hb2 => ?_)
  refine with_roData_u128 cst16_off710Atom 0xffffffffffffffdcffffffffffffffe4#128 (load_ro _) (hk := fun ha3 hb3 => ?_)
  refine with_roData_u128 cst16_off720Atom 0xffffffffffffffecfffffffffffffff4#128 (load_ro _) (hk := fun ha4 hb4 => ?_)
  refine with_roData_u128 cst16_off730Atom 0xffffffffffffffe8fffffffffffffff0#128 (load_ro _) (hk := fun ha5 hb5 => ?_)
  refine with_roData_u128 cst16_off740Atom 0xfffffffffffffff80000000000000000#128 (load_ro _) (hk := fun ha6 hb6 => ?_)
  refine with_roData_u128 cst16_off750Atom 0xffffffffffffffd8ffffffffffffffe0#128 (load_ro _) (hk := fun ha7 hb7 => ?_)
  refine with_roData_u128 cst16_off760Atom 0x0000000000000000ffffffffffffffd8#128 (load_ro _) (hk := fun ha8 hb8 => ?_)
  refine with_roData_u128 cst16_off770Atom 0xffffffffffffffe0ffffffffffffffe8#128 (load_ro _) (hk := fun ha9 hb9 => ?_)
  refine with_roData_u128 cst16_off780Atom 0xffffffffffffffe4ffffffffffffffec#128 (load_ro _) (hk := fun haa hba => ?_)
  refine with_roData_u128 cst16_off790Atom 0xfffffffffffffff4fffffffffffffffc#128 (load_ro _) (hk := fun hab hbb => ?_)
  refine with_roData_u128 cst16_off7a0Atom 0xffffffffffffffd4ffffffffffffffdc#128 (load_ro _) (hk := fun hac hbc => ?_)
  refine apply_chunk (add_unpack_sub_reaches onExit pl rb0 sp aPtr bPtr sretPtr dqA dqB
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    haL hbL ha_bnd hb_bnd
    (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]))
    (by sep_cancel; exact Entails.rfl) ?_
  clear hrb0
  sym_open_inv as ⟨rb1, u, d, h1_sp, h1_29, h1_19, h1_0, h1_20, h1_21, h1_22, h1_23, h1_24, hup1,
    hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, hd0, hd1, hd2, hd3, hd4⟩
  have hup01 := UpperCS.trans hup0 hup1; clear hup0 hup1
  rcases rb1 with ⟨bx0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bx19, bx20, bx21, bx22, bx23, bx24, _, _, _, _, bx29, _, bsp, _, _, _⟩
  dsimp only at h1_sp h1_29 h1_19 h1_0 h1_20 h1_21 h1_22 h1_23 h1_24
  subst bsp bx29 bx19 bx0 bx20 bx21 bx22 bx23 bx24
  sym_call hbb_1a0
  have hup_bb := UpperCS.of_calleeSaved ‹CalleeSavedPreserved _ _›; clear ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_bb⟩; rw [hx0_bb]
  generalize hrb_bb : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_bb
  have hup02 : UpperCS rbInit rb_bb := by
    rw [← hrb_bb]; exact
      { x25_eq := hup01.x25_eq, x26_eq := hup01.x26_eq, x27_eq := hup01.x27_eq, x28_eq := hup01.x28_eq,
        d8_eq := hup_bb.d8_eq.trans hup01.d8_eq, d9_eq := hup_bb.d9_eq.trans hup01.d9_eq,
        d10_eq := hup_bb.d10_eq.trans hup01.d10_eq, d11_eq := hup_bb.d11_eq.trans hup01.d11_eq,
        d12_eq := hup_bb.d12_eq.trans hup01.d12_eq, d13_eq := hup_bb.d13_eq.trans hup01.d13_eq,
        d14_eq := hup_bb.d14_eq.trans hup01.d14_eq, d15_eq := hup_bb.d15_eq.trans hup01.d15_eq }
  clear hup01 hup_bb
  refine apply_chunk (add_pack1_reaches onExit pl rb_bb sp sretPtr d
    ⟨ha0, hb0⟩ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ ⟨ha3, hb3⟩ ⟨ha4, hb4⟩
    (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb])
    (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]))
    (by dsimp only [cst16PtsTo1]; sep_cancel; exact Entails.rfl) ?_
  clear hrb_bb
  sym_open_inv as ⟨rb2a, h2a_sp, h2a_19, h2a_8, h2a_9, h2a_10, h2a_11, h2a_12, h2a_21,
    hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv18, hup2a⟩
  have hup03 := UpperCS.trans hup02 hup2a; clear hup02 hup2a
  refine apply_chunk (add_pack2_reaches onExit pl rb2a sp sretPtr _ _ _ _ _ _
    ⟨ha5, hb5⟩ ⟨ha6, hb6⟩ ⟨ha7, hb7⟩ ⟨ha8, hb8⟩ ⟨ha9, hb9⟩ ⟨haa, hba⟩ ⟨hab, hbb⟩ ⟨hac, hbc⟩
    h2a_sp h2a_19 h2a_8 h2a_9 h2a_10 h2a_11 h2a_12 h2a_21 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv18)
    (by dsimp only [cst16PtsTo2]; sep_cancel; exact Entails.rfl) ?_
  clear h2a_sp h2a_19 h2a_8 h2a_9 h2a_10 h2a_11 h2a_12 h2a_21 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv18
  sym_open_inv as ⟨rb2b, h2b_sp, h2b_19, gw0, gw1, gw2, gw3, gw4, gw5, gw6, gw7,
    gw16, gw17, gw18, gw19, gw20, gw22, gw23, gw24, hup2b⟩
  have hup04 := UpperCS.trans hup03 hup2b; clear hup03 hup2b
  refine apply_chunk (add_epilogue_reaches onExit pl rb2b sp sretPtr _ _ _ _ _
    hsp hsp64 hsret_bnd h2b_sp h2b_19 gw0 gw1 gw2 gw3 gw4 gw5 gw6 gw7
    gw16 gw17 gw18 gw19 gw20 gw22 gw23 gw24)
    (by sep_cancel; exact Entails.rfl) ?_
  clear h2b_sp h2b_19 gw0 gw1 gw2 gw3 gw4 gw5 gw6 gw7 gw16 gw17 gw18 gw19 gw20 gw22 gw23 gw24
  sym_open_inv as ⟨rb_end, he_sp, he_29, he_30, he_19, he_20, he_21, he_22, he_23, he_24, hup_end⟩
  have hup_all := UpperCS.trans hup04 hup_end; clear hup04 hup_end
  let mask := 0#64 - (((d.l4 >>> 63).truncate 8).zeroExtend 64)
  let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d.l0 &&& 0x000f_ffff_ffff_ffff#64)
  let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)) + (s0 >>> 52)
  let s2 := ((d.l2 &&& 0x000f_ffff_ffff_ffff#64) + (mask &&& 0x14def9#64)) + (s1 >>> 52)
  let s3 := (d.l3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52)
  let s4 := (d.l4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
  let out : Scalar52 := ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
    s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64,
    s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  obtain ⟨hcan, hout_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
    hu0 hu1 hu2 hu3 hu4 hu_lt hd0 hd1 hd2 hd3 hd4 rfl rfl rfl rfl rfl (BitVec.add_comm _ _)
    (by dsimp only [s1]; rw [BitVec.add_assoc, BitVec.add_comm _ (s0 >>> 52), ← BitVec.add_assoc])
    rfl rfl rfl (out := out) rfl
  rw [scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4, hout_mod, hu_val,
      scalar52Val_limbsFromBytes32, scalar52Val_limbsFromBytes32]
  have hcs_final : CalleeSavedPreserved rbInit rb_end :=
    hup_all.to_calleeSaved he_19 he_20 he_21 he_22 he_23 he_24 he_29 he_sp
  rcases rb_end with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27, ex28, ex29, ex30, esp, _, _, _⟩
  rcases hcs_final with ⟨_, _, _, _, _, _, hex25, hex26, hex27, hex28, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only [rbInit] at he_sp he_29 he_30 he_19 he_20 he_21 he_22 he_23 he_24 hex25 hex26 hex27 hex28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  subst esp ex29 ex30 ex19 ex20 ex21 ex22 ex23 ex24 ex25 ex26 ex27 ex28
  sym_stack_free
  sym_ret

/-- Symbol-addressed `<&Scalar as Add>::add` contract (`0-sorry` wrapper). -/
theorem scalar_ref_add_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarRefAddSym)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_ref_add]
  exact scalar_ref_add_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

/-- `0-sorry` 1-instruction tail-jump contract for `<Scalar as Add>::add` (`b <&Scalar as Add>::add`). -/
theorem scalar_val_add_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarValAddAtom.id)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hcode : ScalarAddLoadedCtx pl ⊢ CodeAtomLoaded scalarValAddAtom pl := by
    unfold ScalarAddLoadedCtx; sep_cancel
  have htarget :
      pl.callTarget scalarValAddAtom.id 0 (.sym scalarRefAddSym false) =
        pl.symAddr scalarRefAddSym := by
    simp [LinkPlacement.callTarget, hpl.ven_val_add, LinkPlacement.targetBase]
  have hcallee :
      AbiCallOk onExit (pl.callTarget scalarValAddAtom.id 0 (.sym scalarRefAddSym false))
        (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) :=
    htarget ▸ scalar_ref_add_sym_ok hpl aPtr bPtr sretPtr dqA dqB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  rw [← BitVec.add_zero (pl.atomAddr scalarValAddAtom.id)]
  refine Reaches.mono_pre
    (P' := ScalarAddLoadedCtx pl ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp 128 ∗
      (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b).pre rb ∗ emp)
    (by dsimp only [scalarAddSpec]; sep_perm) ?_
  refine step_atom_tail_jump26_conseq (atom := scalarValAddAtom) (off := 0)
    (r := { offset := 0, kind := .jump26, target := .sym scalarRefAddSym false, addend := 0 })
    (rb0 := rb) (rb := rb) (cap := 128) (spec := scalarAddSpec aPtr bPtr sretPtr dqA dqB a b)
    (R := emp) hcode (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl
    {} hsp (Nat.le_refl 128) hcallee ?_
  intro _ _
  dsimp only [scalarAddSpec]
  sep_perm

/-- Symbol-addressed `<Scalar as Add>::add` contract (`0-sorry` wrapper). -/
theorem scalar_val_add_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarValAddSym)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_val_add]
  exact scalar_val_add_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd
