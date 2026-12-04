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
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWideBase

/-!
# Verification of `<&Scalar as Mul>::mul` & `<Scalar as Mul>::mul` (`ScalarMul`)

Defines `scalarRefMulSym`, `scalarValMulSym`, `ScalarMulPlacement`, `ScalarMulLoadedCtx`,
the AAPCS64 `x8`-sret specification `scalarMulSpec` (`x0 = aPtr`, `x1 = bPtr`, `x8 = sretPtr`,
`stackNeed := 512`, computing `natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL)`),
and `AbiCallOk` contracts for `<&Scalar as Mul>::mul` (`156` instructions: unpack 32-byte scalars
`a, b` as `4 × u64` words into `wideLoW64 _ _ _ _ 0`, call `Scalar52::mul` at `+0x130`, repack
canonical 5×52-bit limbs to 32 bytes via 13-constant AdvSIMD `ushl.2d` + `uzp1` tree) and the
1-instruction tail-jump `<Scalar as Mul>::mul`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches ReachesAt
  SepProp SepPersistent StackBelow emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  ptsTo_uninit_of_full regsOwn sepExists step_atom_tail_jump26_conseq
)
open Carbon.ObjLink (
  AtomId CodeAtom LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  relocSiteAt step_atom_call26_frameX30
)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open CryptoGames.XEdDSA (realScalarMul)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val scalar52Bytes length_scalar52Bytes scalar52PtsTo
  ptsTo_scalar52Bytes_eq Scalar52Limbs52 Scalar52Bounded Scalar52Canonical
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulAtom Scalar52MulPlacement Scalar52MulLoadedCtx
  scalar52MulSpec scalar52MulSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul (scalar52_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  with_roData_u128 zext128_eq_append dup2d_lane0_append dup2d_lane1_append
  ins2d_1_append ins2d_1_append_zext zip1_2d_append ext128_8_append
  append_zero64_ushr_trunc64 scalar52PackedList scalar52PackedList_eq_natToLeBytes32
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWideBase (
  exists_u64x8_of_len64 leBytesToNat_append leBytesToNat_leBytes64_x8_eq
  wideLoW64 wideHiW64 wideLoW64_limbs52 hwWide_lo_l0
  ushl2d_const_eq wide_uzp1_trees_eq_packedList
)
open LibsignalBinary.Generated.Crypto (
  rNvXs5_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvXsv_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom
  curve25519_dalek_cst16_off20Atom curve25519_dalek_cst16_off30Atom
  curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom
  curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom
  curve25519_dalek_cst16_off80Atom curve25519_dalek_cst16_off90Atom
  curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom
  cst16_off5f0Atom cst16_off600Atom cst16_off610Atom cst16_off620Atom
  cst16_off630Atom cst16_off640Atom cst16_off650Atom cst16_off660Atom
  cst16_off670Atom cst16_off680Atom cst16_off690Atom cst16_off6a0Atom
  cst16_off6b0Atom
)

/-! ## 1. Symbols, Atoms, `SHF_MERGE` Table, Placement, & Loaded Context -/

/-- Mangled symbol of `<&Scalar as core::ops::arith::Mul>::mul`. -/
@[expose] def scalarRefMulSym : String :=
  "_RNvXs5_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"

/-- Mangled symbol of `<Scalar as core::ops::arith::Mul>::mul`. -/
@[expose] def scalarValMulSym : String :=
  "_RNvXsv_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"

abbrev scalarRefMulAtom : CodeAtom :=
  rNvXs5_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom

abbrev scalarValMulAtom : CodeAtom :=
  rNvXsv_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom

/-- Co-located `SHF_MERGE` `.rodata.cst16` `(secondary, primary)` pairs for `<&Scalar as Mul>::mul`
(`13/13` byte-identical reuse of `ScalarWideLoadedCtx`). -/
@[expose] def scalarMulRoMergePairs : List (AtomId × AtomId) :=
  [(cst16_off5f0Atom.id, curve25519_dalek_cst16_off50Atom.id),
   (cst16_off600Atom.id, curve25519_dalek_cst16_off60Atom.id),
   (cst16_off610Atom.id, curve25519_dalek_cst16_off0Atom.id),
   (cst16_off620Atom.id, curve25519_dalek_cst16_off70Atom.id),
   (cst16_off630Atom.id, curve25519_dalek_cst16_off10Atom.id),
   (cst16_off640Atom.id, curve25519_dalek_cst16_off20Atom.id),
   (cst16_off650Atom.id, curve25519_dalek_cst16_off30Atom.id),
   (cst16_off660Atom.id, curve25519_dalek_cst16_off40Atom.id),
   (cst16_off670Atom.id, curve25519_dalek_cst16_off80Atom.id),
   (cst16_off680Atom.id, curve25519_dalek_cst16_off90Atom.id),
   (cst16_off690Atom.id, curve25519_dalek_cst16_offa0Atom.id),
   (cst16_off6a0Atom.id, curve25519_dalek_cst16_offb0Atom.id),
   (cst16_off6b0Atom.id, curve25519_dalek_cst16_offc0Atom.id)]

/-- Static placement invariants for `<&Scalar as Mul>::mul` and `<Scalar as Mul>::mul`. -/
structure ScalarMulPlacement (pl : LinkPlacement) : Prop where
  sym_ref_mul : pl.symAddr scalarRefMulSym = pl.atomAddr scalarRefMulAtom.id := by decide
  sym_val_mul : pl.symAddr scalarValMulSym = pl.atomAddr scalarValMulAtom.id := by decide
  scalar52Mul : Scalar52MulPlacement pl := by exact {}
  ven_ref_mul : pl.veneerAt scalarRefMulAtom.id 0x0130 = none := by decide
  ven_val_mul : pl.veneerAt scalarValMulAtom.id 0x0000 = none := by decide

/-- Persistent loaded code and `.rodata.cst16` context for `<&Scalar as Mul>::mul` and
`<Scalar as Mul>::mul`. -/
@[expose] def ScalarMulLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scalarRefMulAtom pl ∗
  CodeAtomLoaded scalarValMulAtom pl ∗
  Scalar52MulLoadedCtx pl ∗
  RODataAtomLoaded cst16_off5f0Atom pl ∗ RODataAtomLoaded cst16_off600Atom pl ∗
  RODataAtomLoaded cst16_off610Atom pl ∗ RODataAtomLoaded cst16_off620Atom pl ∗
  RODataAtomLoaded cst16_off630Atom pl ∗ RODataAtomLoaded cst16_off640Atom pl ∗
  RODataAtomLoaded cst16_off650Atom pl ∗ RODataAtomLoaded cst16_off660Atom pl ∗
  RODataAtomLoaded cst16_off670Atom pl ∗ RODataAtomLoaded cst16_off680Atom pl ∗
  RODataAtomLoaded cst16_off690Atom pl ∗ RODataAtomLoaded cst16_off6a0Atom pl ∗
  RODataAtomLoaded cst16_off6b0Atom pl

instance instSepPersistentScalarMulLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarMulLoadedCtx pl) := by
  unfold ScalarMulLoadedCtx; infer_instance

/-! ## 2. AAPCS64 Specification (`scalarMulSpec`) & `realScalarMul` Bridge -/

/-- AAPCS64 `x8`-sret contract for `<&Scalar as Mul>::mul(a @ x0, b @ x1, sret @ x8)` and
`<Scalar as Mul>::mul`: given canonical 32-byte scalars `a, b < edOrderL`, writes
`natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL)` to `sretPtr` (`stackNeed := 512`). -/
@[expose] def scalarMulSpec (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) : AbiSpec where
  stackNeed := 512
  pre := fun rb =>
    ⌜rb.x0 = aPtr ∧ rb.x1 = bPtr ∧ rb.x8 = sretPtr ∧
      a.length = 32 ∧ b.length = 32 ∧
      leBytesToNat a < edOrderL ∧ leBytesToNat b < edOrderL ∧
      aPtr.toNat + 32 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗
    ptsTo sretPtr .full (natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL))

@[simp] theorem scalarMulSpec_frameX16 (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) :
    (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem scalarMulSpec_frameX30 (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) :
    (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Pure bridge relating `scalarMulSpec`'s output bytes to `CryptoGames.XEdDSA.realScalarMul`. -/
theorem realScalarMul_eq_natToLeBytes {a b : List (BitVec 8)}
    (ha : a.length = 32) (hb : b.length = 32) :
    (realScalarMul (a.map UInt8.ofBitVec) (b.map UInt8.ofBitVec)).map UInt8.toBitVec =
      natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL) := by
  have hvec (xs : List (BitVec 8)) (hxs : xs.length = 32) :
      (CryptoGames.XEdDSA.u8Vec 32 (xs.map UInt8.ofBitVec)).toList = xs := by
    change List.take 32 ((xs.map UInt8.ofBitVec).map UInt8.toBitVec ++ List.replicate 32 0#8) = xs
    rw [List.map_map]
    have hmap : ∀ ys : List (BitVec 8), ys.map (UInt8.toBitVec ∘ UInt8.ofBitVec) = ys := fun ys => by
      induction ys with
      | nil => rfl
      | cons x rest ih => simp [Function.comp, ih]
    rw [hmap xs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  unfold realScalarMul
  rw [hvec a ha, hvec b hb, List.map_map]
  induction (natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL)) with
  | nil => rfl
  | cons x rest ih => simp [Function.comp, ih]

/-! ## 3. Private Framing, Unpacking, & AdvSIMD Packing Helpers -/

private structure UpperCS (a b : MachineRegs) : Prop where
  x20_eq : b.x20 = a.x20 := by rfl
  x21_eq : b.x21 = a.x21 := by rfl
  x22_eq : b.x22 = a.x22 := by rfl
  x23_eq : b.x23 = a.x23 := by rfl
  x24_eq : b.x24 = a.x24 := by rfl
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
  { x20_eq := h2.x20_eq.trans h1.x20_eq, x21_eq := h2.x21_eq.trans h1.x21_eq,
    x22_eq := h2.x22_eq.trans h1.x22_eq, x23_eq := h2.x23_eq.trans h1.x23_eq,
    x24_eq := h2.x24_eq.trans h1.x24_eq, x25_eq := h2.x25_eq.trans h1.x25_eq,
    x26_eq := h2.x26_eq.trans h1.x26_eq, x27_eq := h2.x27_eq.trans h1.x27_eq,
    x28_eq := h2.x28_eq.trans h1.x28_eq, d8_eq := h2.d8_eq.trans h1.d8_eq,
    d9_eq := h2.d9_eq.trans h1.d9_eq, d10_eq := h2.d10_eq.trans h1.d10_eq,
    d11_eq := h2.d11_eq.trans h1.d11_eq, d12_eq := h2.d12_eq.trans h1.d12_eq,
    d13_eq := h2.d13_eq.trans h1.d13_eq, d14_eq := h2.d14_eq.trans h1.d14_eq,
    d15_eq := h2.d15_eq.trans h1.d15_eq }

private theorem UpperCS.of_calleeSaved {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    UpperCS a b :=
  { x20_eq := h.x20_eq, x21_eq := h.x21_eq, x22_eq := h.x22_eq, x23_eq := h.x23_eq,
    x24_eq := h.x24_eq, x25_eq := h.x25_eq, x26_eq := h.x26_eq, x27_eq := h.x27_eq,
    x28_eq := h.x28_eq, d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq,
    d11_eq := h.d11_eq, d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq,
    d15_eq := h.d15_eq }

private theorem UpperCS.to_calleeSaved {a b : MachineRegs} (h : UpperCS a b)
    (h19 : b.x19 = a.x19) (h29 : b.x29 = a.x29) (hsp : b.sp = a.sp) :
    CalleeSavedPreserved a b :=
  { x19_eq := h19, x20_eq := h.x20_eq, x21_eq := h.x21_eq, x22_eq := h.x22_eq,
    x23_eq := h.x23_eq, x24_eq := h.x24_eq, x25_eq := h.x25_eq, x26_eq := h.x26_eq,
    x27_eq := h.x27_eq, x28_eq := h.x28_eq, x29_eq := h29, sp_eq := hsp,
    d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq,
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }

private theorem apply_chunk {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64}
    {P Q F Cur : SepProp} {post : BitVec 64 → SepProp} (hchunk : ReachesAt onExit pc midPc P Q)
    (hsplit : Cur ⊢ P ∗ F) (hcont : Reaches onExit midPc (Q ∗ F) post) : Reaches onExit pc Cur post :=
  ReachesAt.to_reaches (ReachesAt.conseq hsplit Carbon.Entails.rfl (ReachesAt.frame F hchunk)) hcont

private theorem close_chunk_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre : SepProp} {R : MachineRegs → SepProp} (rb : MachineRegs) (hR : Pre ⊢ R rb) :
    ReachesAt onExit pc pc Pre (sepExists R) :=
  Reaches.mono_post
    (fun _ => Carbon.sepConj_mono_right _ (Carbon.Entails.trans hR (Carbon.sepExists_intro R rb)))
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

private theorem ptsToUninit_24_u64 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  change ptsToUninit p (8 + (8 + 8)) = _
  rw [Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide)]
  simp [BitVec.add_assoc]

private theorem word16_2 (a b : BitVec 8) :
    Arm64.word16OfBytesLE [a, b] 0 = b ++ a := rfl

private theorem sp_sub160_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (_hbnd : 160 ≤ sp.toNat) :
    (sp - 160#64).toNat % 16 = 0 := by
  have := sp.isLt
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 160 + sp.toNat) % 2 ^ 64 % 16 = 0
  omega

private theorem sp160_x29_sub40 (sp : BitVec 64) :
    sp - 160#64 + 128#64 - 40#64 = sp - 160#64 + 88#64 := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem limb52_top16_eq_and15 {v : BitVec 64} (hv : v.toNat < 2 ^ 52) :
    ((BitVec.extractLsb' 56 8 v ++ BitVec.extractLsb' 48 8 v : BitVec 16).zeroExtend 64) =
      (v >>> 48 &&& 15#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h15 : (15#64).getLsbD k = decide (k < 4) := by
    have hall : ∀ i : Fin 64, (15#64).getLsbD i.val = decide (i.val < 4) := by decide
    exact hall ⟨k, hk⟩
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, h15,
      BitVec.getLsbD_ushiftRight]
  by_cases hk16 : k < 16
  · simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    by_cases hk4 : k < 4
    · simp only [show k < 8 by omega, ↓reduceIte, hk4, decide_true, Bool.and_true, Bool.true_and,
        BitVec.getLsbD_extractLsb']
    · simp only [hk4, decide_false, Bool.and_false]
      by_cases hk8 : k < 8
      · simp only [hk8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
      · simp only [hk8, ↓reduceIte, BitVec.getLsbD_extractLsb', show k - 8 < 8 by omega,
          decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
  · simp only [hk, decide_true, Bool.true_and, show ¬(k < 4) by omega, decide_false, Bool.and_false]
    exact BitVec.getLsbD_of_ge (BitVec.extractLsb' 56 8 v ++ BitVec.extractLsb' 48 8 v : BitVec 16) k (by omega)

private theorem readSlice_scalar52_word64_8 (out : Scalar52) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice (scalar52Bytes out) 8 8) 0 = out.l1 := by
  have hslice : Carbon.Pure.readSlice (scalar52Bytes out) 8 8 = Arm64.leBytes64 out.l1 := rfl
  rw [hslice, Carbon.word64OfBytesLE_leBytes64]

private theorem readSlice_scalar52_word64_24 (out : Scalar52) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice (scalar52Bytes out) 24 8) 0 = out.l3 := by
  have hslice : Carbon.Pure.readSlice (scalar52Bytes out) 24 8 = Arm64.leBytes64 out.l3 := rfl
  rw [hslice, Carbon.word64OfBytesLE_leBytes64]

private theorem readSlice_scalar52_half_6 (out : Scalar52) (h0 : out.l0.toNat < 2 ^ 52) :
    (Arm64.word16OfBytesLE (Carbon.Pure.readSlice (scalar52Bytes out) 6 2) 0).zeroExtend 64 =
      (out.l0 >>> 48 &&& 15#64) := by
  have hslice : Carbon.Pure.readSlice (scalar52Bytes out) 6 2 =
      [BitVec.extractLsb' 48 8 out.l0, BitVec.extractLsb' 56 8 out.l0] := rfl
  rw [hslice, word16_2]
  exact limb52_top16_eq_and15 h0

private theorem readSlice_scalar52_half_22 (out : Scalar52) (h2 : out.l2.toNat < 2 ^ 52) :
    (Arm64.word16OfBytesLE (Carbon.Pure.readSlice (scalar52Bytes out) 22 2) 0).zeroExtend 64 =
      (out.l2 >>> 48 &&& 15#64) := by
  have hslice : Carbon.Pure.readSlice (scalar52Bytes out) 22 2 =
      [BitVec.extractLsb' 48 8 out.l2, BitVec.extractLsb' 56 8 out.l2] := rfl
  rw [hslice, word16_2]
  exact limb52_top16_eq_and15 h2

private theorem readSlice_scalar52_word128_0 (out : Scalar52) :
    Arm64.word128OfBytesLE (Carbon.Pure.readSlice (scalar52Bytes out) 0 32) 0 =
      (out.l1 ++ out.l0) := by
  have hslice : Carbon.Pure.readSlice (scalar52Bytes out) 0 32 =
      Arm64.leBytes64 out.l0 ++ (Arm64.leBytes64 out.l1 ++
        (Arm64.leBytes64 out.l2 ++ Arm64.leBytes64 out.l3)) := rfl
  rw [hslice, Carbon.word128OfBytesLE_leBytes64_append_leBytes64_append]

private theorem readSlice_scalar52_word128_16 (out : Scalar52) :
    Arm64.word128OfBytesLE (Carbon.Pure.readSlice (scalar52Bytes out) 0 32) 16 =
      (out.l3 ++ out.l2) := by
  have hslice : Carbon.Pure.readSlice (scalar52Bytes out) 0 32 =
      Arm64.leBytes64 out.l0 ++ Arm64.leBytes64 out.l1 ++
        Arm64.leBytes64 out.l2 ++ Arm64.leBytes64 out.l3 := rfl
  rw [hslice]
  have h1 : (Arm64.leBytes64 out.l0 ++ Arm64.leBytes64 out.l1 ++
      Arm64.leBytes64 out.l2 ++ Arm64.leBytes64 out.l3) =
      Arm64.leBytes128 (out.l1 ++ out.l0) ++ (Arm64.leBytes64 out.l2 ++ Arm64.leBytes64 out.l3) := by
    have hlo : BitVec.extractLsb' 0 64 (out.l1 ++ out.l0) = out.l0 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hk, Nat.zero_add]; simp [hk]
    have hhi : BitVec.extractLsb' 64 64 (out.l1 ++ out.l0) = out.l1 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hk]
      simp [show ¬(64 + k < 64) by omega, show 64 + k - 64 = k by omega]
    dsimp only [Arm64.leBytes128]; rw [hlo, hhi]; simp [List.append_assoc]
  rw [h1, Carbon.word128OfBytesLE_append_leBytes128_sixteen,
      Carbon.word128OfBytesLE_leBytes64_append_leBytes64]

private theorem readSlice_scalar52_word128_24 (out : Scalar52) :
    Arm64.word128OfBytesLE (Carbon.Pure.readSlice (scalar52Bytes out) 24 16) 0 =
      (out.l4 ++ out.l3) := by
  have hslice : Carbon.Pure.readSlice (scalar52Bytes out) 24 16 =
      Arm64.leBytes64 out.l3 ++ Arm64.leBytes64 out.l4 := rfl
  rw [hslice, Carbon.word128OfBytesLE_leBytes64_append_leBytes64]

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
  rcases h with ⟨h1, h2, h3⟩; dsimp only [ushlLane64]
  simp only [h1, h2, ↓reduceIte]; rw [h3, append_zero64_ushr_trunc64]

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

private def Ro16Ok (pl : LinkPlacement) (a : ObjDataAtom) : Prop :=
  (pl.atomAddr a.id).toNat % 16 = 0 ∧ (pl.atomAddr a.id).toNat + 16 ≤ 2 ^ 48

private theorem exists_u64x4_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, heq⟩ :=
    exists_u64x8_of_len64 (bs := bs ++ List.replicate 32 0#8) (by simp [hlen])
  refine ⟨w0, w1, w2, w3, ?_⟩
  have htake := congrArg (List.take 32) heq
  have h1 : (bs ++ List.replicate 32 0#8).take 32 = bs := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h2 : (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
      (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))).take 32 =
      Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3)) := rfl
  rw [h1, h2] at htake
  exact htake

private theorem ptsTo_leBytes64_x4 (ptr : BitVec 64) (dq : Dfrac) (w0 w1 w2 w3 : BitVec 64) :
    ptsTo ptr dq (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))) =
      (ptsToU64 ptr dq w0 ∗ ptsToU64 (ptr + 8#64) dq w1 ∗
       ptsToU64 (ptr + 16#64) dq w2 ∗ ptsToU64 (ptr + 24#64) dq w3) := by
  dsimp only [ptsToU64]
  rw [Carbon.ptsTo_append (by simp), len_leBytes64,
      Carbon.ptsTo_append (by simp), len_leBytes64,
      Carbon.ptsTo_append (by simp), len_leBytes64]
  simp only [BitVec.add_assoc]; rfl

private theorem leBytesToNat_leBytes64_x4_eq (w0 w1 w2 w3 : BitVec 64) :
    leBytesToNat (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))) =
      scalar52Val (wideLoW64 w0 w1 w2 w3 0#64) := by
  have h8 := leBytesToNat_leBytes64_x8_eq w0 w1 w2 w3 0#64 0#64 0#64 0#64
  have hz : leBytesToNat (Arm64.leBytes64 0#64 ++ (Arm64.leBytes64 0#64 ++
      (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64))) = 0 := by decide
  have hhi : scalar52Val (wideHiW64 0#64 0#64 0#64 0#64) = 0 := by decide
  rw [show Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 0#64 ++ (Arm64.leBytes64 0#64 ++
      (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64)))))) =
      (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))) ++
      (Arm64.leBytes64 0#64 ++ (Arm64.leBytes64 0#64 ++ (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64))) by
    simp [List.append_assoc]] at h8
  rw [leBytesToNat_append, hz, hhi] at h8
  omega

private theorem leBytes64_getD_bit (w : BitVec 64) (i k : Nat) (hi : i < 8) (hk : k < 8) :
    ((Carbon.Pure.readSlice (Arm64.leBytes64 w) i 1).getD 0 0#8).getLsbD k = w.getLsbD (8 * i + k) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Carbon.Pure.readSlice, Arm64.leBytes64, List.drop, List.take, List.getD,
      List.getElem?_cons_zero, Option.getD_some, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]

private theorem word32_readSlice0_bit (w : BitVec 64) (k : Nat) (hk : k < 32) :
    (Arm64.word32OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 w) 0 4) 0).getLsbD k = w.getLsbD k := by
  simp only [Carbon.Pure.readSlice, Arm64.leBytes64, List.drop, List.take, Arm64.word32OfBytesLE, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h8 : k < 8
  · simp [h8]
  · by_cases h16 : k < 16
    · simp only [h8, ↓reduceIte, show k - 8 < 8 by omega, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      congr 1; omega
    · by_cases h24 : k < 24
      · simp only [h8, show ¬(k - 8 < 8) by omega, ↓reduceIte, show k - 8 - 8 < 8 by omega,
          BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        congr 1; omega
      · simp only [h8, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, ↓reduceIte,
          BitVec.getLsbD_extractLsb', show k - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]
        congr 1; omega

private theorem word32_raw0_bit (w : BitVec 64) (k : Nat) (hk : k < 32) :
    (Arm64.word32OfBytesLE (Arm64.leBytes64 w) 0).getLsbD k = w.getLsbD k := by
  simpa [Carbon.Pure.readSlice, Arm64.leBytes64, Arm64.word32OfBytesLE] using word32_readSlice0_bit w k hk

private theorem word32_raw4_bit (w : BitVec 64) (k : Nat) (hk : k < 32) :
    (Arm64.word32OfBytesLE (Arm64.leBytes64 w) 4).getLsbD k = w.getLsbD (32 + k) := by
  simp only [Arm64.leBytes64, Arm64.word32OfBytesLE, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h8 : k < 8
  · simp [h8]
  · by_cases h16 : k < 16
    · simp only [h8, ↓reduceIte, show k - 8 < 8 by omega, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      congr 1; omega
    · by_cases h24 : k < 24
      · simp only [h8, show ¬(k - 8 < 8) by omega, ↓reduceIte, show k - 8 - 8 < 8 by omega,
          BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        congr 1; omega
      · simp only [h8, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, ↓reduceIte,
          BitVec.getLsbD_extractLsb', show k - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]
        congr 1; omega

private theorem word32_readSlice2_bit (w : BitVec 64) (k : Nat) (hk : k < 32) :
    (Arm64.word32OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 w) 2 4) 0).getLsbD k = w.getLsbD (16 + k) := by
  simp only [Carbon.Pure.readSlice, Arm64.leBytes64, List.drop, List.take, Arm64.word32OfBytesLE, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h8 : k < 8
  · simp [h8]
  · by_cases h16 : k < 16
    · simp only [h8, ↓reduceIte, show k - 8 < 8 by omega, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      congr 1; omega
    · by_cases h24 : k < 24
      · simp only [h8, show ¬(k - 8 < 8) by omega, ↓reduceIte, show k - 8 - 8 < 8 by omega,
          BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        congr 1; omega
      · simp only [h8, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, ↓reduceIte,
          BitVec.getLsbD_extractLsb', show k - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]
        congr 1; omega

private theorem word16_readSlice0_bit (w : BitVec 64) (k : Nat) (hk : k < 16) :
    (Arm64.word16OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 w) 0 2) 0).getLsbD k = w.getLsbD k := by
  simp only [Carbon.Pure.readSlice, Arm64.leBytes64, List.drop, List.take, Arm64.word16OfBytesLE, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [BitVec.getLsbD_append]
  by_cases h8 : k < 8
  · simp [h8]
  · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', show k - 8 < 8 by omega, decide_true, Bool.true_and]
    congr 1; omega

private theorem mask52_bit (k : Nat) (hk : k < 64) :
    (0x000f_ffff_ffff_ffff#64).getLsbD k = decide (k < 52) := by
  have hall : ∀ i : Fin 64, (0x000f_ffff_ffff_ffff#64).getLsbD i.val = decide (i.val < 52) := by decide
  exact hall ⟨k, hk⟩

private theorem zext8_sh_bit_hi (w : BitVec 64) (i sh k : Nat) (hi : i < 8) (hk : k < 64)
    (hlo : sh ≤ k) (hhi : k < sh + 8) :
    (BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w) i 1).getD 0 0#8) <<< sh).getLsbD k =
      w.getLsbD (8 * i + (k - sh)) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [hk, decide_true, show ¬(k < sh) by omega, decide_false, Bool.not_false, Bool.and_true,
    Bool.true_and, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    show k - sh < 64 by omega, leBytes64_getD_bit w i (k - sh) hi (by omega)]

private theorem zext8_sh_bit_lo (w : BitVec 64) (i sh k : Nat) (hk : k < 64)
    (hout : k < sh ∨ sh + 8 ≤ k) :
    (BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w) i 1).getD 0 0#8) <<< sh).getLsbD k =
      false := by
  rw [BitVec.getLsbD_shiftLeft]
  rcases hout with hlt | hge
  · simp [hlt]
  · simp only [hk, decide_true, show ¬(k < sh) by omega, decide_false, Bool.not_false, Bool.and_true,
      Bool.true_and, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show k - sh < 64 by omega]
    exact BitVec.getLsbD_of_ge ((Carbon.Pure.readSlice (Arm64.leBytes64 w) i 1).getD 0 0#8) (k - sh) (by omega)

private theorem hwMul_l1 (w0 w1 w2 w3 : BitVec 64) :
    BitVec.truncate 64
      (((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 w1) 0 4) 0) |||
         BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w1) 4 1).getD 0 0#8) <<< 32) ++
        (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 w0) 0 4) 0) |||
         BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w0) 4 1).getD 0 0#8) <<< 32 |||
         BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w0) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w0) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w0) 7 1).getD 0 0#8) <<< 56)) >>> 52) =
      (wideLoW64 w0 w1 w2 w3 0#64).l1 := by
  dsimp only [wideLoW64]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, mask52_bit k hk, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [hk, decide_true, Bool.true_and]
  by_cases h12 : k < 12
  · simp only [show 52 + k < 64 by omega, show k < 52 by omega, ↓reduceIte, decide_true, Bool.and_true,
      BitVec.getLsbD_or]
    by_cases h4 : k < 4
    · rw [zext8_sh_bit_lo w0 4 32 (52 + k) (by omega) (by omega),
          zext8_sh_bit_lo w0 5 40 (52 + k) (by omega) (by omega),
          zext8_sh_bit_hi w0 6 48 (52 + k) (by omega) (by omega) (by omega) (by omega),
          zext8_sh_bit_lo w0 7 56 (52 + k) (by omega) (by omega)]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show 52 + k < 64 by omega,
        decide_true, Bool.true_and, BitVec.getLsbD_of_ge (Arm64.word32OfBytesLE _ 0) (52 + k) (by omega),
        Bool.false_or, Bool.or_false]
      congr 1; omega
    · rw [zext8_sh_bit_lo w0 4 32 (52 + k) (by omega) (by omega),
          zext8_sh_bit_lo w0 5 40 (52 + k) (by omega) (by omega),
          zext8_sh_bit_lo w0 6 48 (52 + k) (by omega) (by omega),
          zext8_sh_bit_hi w0 7 56 (52 + k) (by omega) (by omega) (by omega) (by omega)]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show 52 + k < 64 by omega,
        decide_true, Bool.true_and, BitVec.getLsbD_of_ge (Arm64.word32OfBytesLE _ 0) (52 + k) (by omega),
        Bool.false_or]
      congr 1; omega
  · simp only [show ¬(52 + k < 64) by omega, ↓reduceIte, BitVec.getLsbD_or]
    by_cases h44 : k < 44
    · rw [zext8_sh_bit_lo w1 4 32 (52 + k - 64) (by omega) (by omega)]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show 52 + k - 64 < 64 by omega,
        show k < 52 by omega, decide_true, Bool.true_and, Bool.and_true, Bool.or_false,
        word32_readSlice0_bit w1 (52 + k - 64) (by omega)]
    · by_cases h52 : k < 52
      · rw [zext8_sh_bit_hi w1 4 32 (52 + k - 64) (by omega) (by omega) (by omega) (by omega)]
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show 52 + k - 64 < 64 by omega,
          h52, decide_true, Bool.true_and, Bool.and_true,
          BitVec.getLsbD_of_ge (Arm64.word32OfBytesLE _ 0) (52 + k - 64) (by omega), Bool.false_or]
        congr 1; omega
      · rw [zext8_sh_bit_lo w1 4 32 (52 + k - 64) (by omega) (by omega)]
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show 52 + k - 64 < 64 by omega,
          h52, decide_true, decide_false, Bool.and_false, Bool.or_false,
          BitVec.getLsbD_of_ge (Arm64.word32OfBytesLE _ 0) (52 + k - 64) (by omega)]

private theorem hwMul_l2 (w0 w1 w2 w3 : BitVec 64) :
    (BitVec.truncate 64
      ((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Arm64.leBytes64 w2) 0) ++
        (BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w1) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w1) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w1) 7 1).getD 0 0#8) <<< 56)) >>> 40) &&&
      4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 0#64).l2 := by
  dsimp only [wideLoW64]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, mask52_bit k hk]
  by_cases h52 : k < 52
  · simp only [h52, decide_true, Bool.and_true, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      hk, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    by_cases h24 : k < 24
    · simp only [show 40 + k < 64 by omega, ↓reduceIte, BitVec.getLsbD_or]
      by_cases h8 : k < 8
      · rw [zext8_sh_bit_hi w1 5 40 (40 + k) (by omega) (by omega) (by omega) (by omega),
            zext8_sh_bit_lo w1 6 48 (40 + k) (by omega) (by omega),
            zext8_sh_bit_lo w1 7 56 (40 + k) (by omega) (by omega)]
        simp only [Bool.or_false]; congr 1; omega
      · by_cases h16 : k < 16
        · rw [zext8_sh_bit_lo w1 5 40 (40 + k) (by omega) (by omega),
              zext8_sh_bit_hi w1 6 48 (40 + k) (by omega) (by omega) (by omega) (by omega),
              zext8_sh_bit_lo w1 7 56 (40 + k) (by omega) (by omega)]
          simp only [Bool.false_or, Bool.or_false]; congr 1; omega
        · rw [zext8_sh_bit_lo w1 5 40 (40 + k) (by omega) (by omega),
              zext8_sh_bit_lo w1 6 48 (40 + k) (by omega) (by omega),
              zext8_sh_bit_hi w1 7 56 (40 + k) (by omega) (by omega) (by omega) (by omega)]
          simp only [Bool.false_or]; congr 1; omega
    · simp only [show ¬(40 + k < 64) by omega, ↓reduceIte,
        show 40 + k - 64 < 64 by omega, decide_true, Bool.true_and]
      rw [word32_raw0_bit w2 (40 + k - 64) (by omega)]
  · simp [h52]

private theorem hwMul_l3 (w0 w1 w2 w3 : BitVec 64) :
    BitVec.truncate 64
      ((BitVec.zeroExtend 64 (Arm64.word16OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 w3) 0 2) 0) ++
        (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Arm64.leBytes64 w2) 0) |||
         BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Arm64.leBytes64 w2) 4) <<< 32)) >>> 28) =
      (wideLoW64 w0 w1 w2 w3 0#64).l3 := by
  dsimp only [wideLoW64]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, mask52_bit k hk, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [hk, decide_true, Bool.true_and]
  by_cases h36 : k < 36
  · simp only [show 28 + k < 64 by omega, show k < 52 by omega, ↓reduceIte, decide_true, Bool.and_true,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases h4 : k < 4
    · simp only [show 28 + k < 32 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
        Bool.true_and, word32_raw0_bit w2 (28 + k) (by omega)]
    · simp only [show ¬(28 + k < 32) by omega, decide_false, Bool.not_false, Bool.true_and,
        BitVec.getLsbD_of_ge (Arm64.word32OfBytesLE _ 0) (28 + k) (by omega), Bool.false_or,
        show 28 + k - 32 < 64 by omega, decide_true, word32_raw4_bit w2 (28 + k - 32) (by omega)]
      congr 1; omega
  · simp only [show ¬(28 + k < 64) by omega, ↓reduceIte, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, show 28 + k - 64 < 64 by omega, decide_true, Bool.true_and]
    by_cases h52 : k < 52
    · simp only [h52, decide_true, Bool.and_true, word16_readSlice0_bit w3 (28 + k - 64) (by omega)]
    · simp only [h52, decide_false, Bool.and_false,
        BitVec.getLsbD_of_ge (Arm64.word16OfBytesLE _ 0) (28 + k - 64) (by omega)]

private theorem hwMul_l4 (w0 w1 w2 w3 : BitVec 64) :
    (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 w3) 2 4) 0) |||
     BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w3) 6 1).getD 0 0#8) <<< 32 |||
     BitVec.zeroExtend 64 ((Carbon.Pure.readSlice (Arm64.leBytes64 w3) 7 1).getD 0 0#8) <<< 40) =
      (wideLoW64 w0 w1 w2 w3 0#64).l4 := by
  dsimp only [wideLoW64]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, mask52_bit k hk, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_or]
  simp only [hk, decide_true, Bool.true_and]
  by_cases h32 : k < 32
  · rw [zext8_sh_bit_lo w3 6 32 k hk (by omega), zext8_sh_bit_lo w3 7 40 k hk (by omega)]
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hk,
      show 16 + k < 64 by omega, show k < 52 by omega, ↓reduceIte, decide_true, Bool.true_and,
      Bool.and_true, Bool.or_false, word32_readSlice2_bit w3 k h32]
  · by_cases h40 : k < 40
    · rw [zext8_sh_bit_hi w3 6 32 k (by omega) hk (by omega) (by omega),
          zext8_sh_bit_lo w3 7 40 k hk (by omega)]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hk,
        show 16 + k < 64 by omega, show k < 52 by omega, ↓reduceIte, decide_true, Bool.true_and,
        Bool.and_true, BitVec.getLsbD_of_ge (Arm64.word32OfBytesLE _ 0) k (by omega),
        Bool.false_or, Bool.or_false]
      congr 1; omega
    · by_cases h48 : k < 48
      · rw [zext8_sh_bit_lo w3 6 32 k hk (by omega),
            zext8_sh_bit_hi w3 7 40 k (by omega) hk (by omega) (by omega)]
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hk,
          show 16 + k < 64 by omega, show k < 52 by omega, ↓reduceIte, decide_true, Bool.true_and,
          Bool.and_true, BitVec.getLsbD_of_ge (Arm64.word32OfBytesLE _ 0) k (by omega), Bool.false_or]
        congr 1; omega
      · rw [zext8_sh_bit_lo w3 6 32 k hk (by omega), zext8_sh_bit_lo w3 7 40 k hk (by omega)]
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hk,
          show ¬(16 + k < 64) by omega, ↓reduceIte, decide_true, Bool.true_and, Bool.or_false,
          BitVec.getLsbD_of_ge (Arm64.word32OfBytesLE _ 0) k (by omega), BitVec.getLsbD_zero, Bool.false_and]

/-! ## 4. Chunk 1 (`0x010 -> 0x130`): 32-Byte Unpacking of `a` and `b` -/

set_option maxHeartbeats 400000 in
private theorem mul_unpack_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 160 ≤ sp.toNat)
    (_ha_bnd : aPtr.toNat + 32 ≤ 2 ^ 64) (_hb_bnd : bPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 160#64) (hr29 : rb.x29 = sp - 160#64 + 128#64)
    (hr0 : rb.x0 = aPtr) (hr1 : rb.x1 = bPtr) (hr8 : rb.x8 = sretPtr) :
    ReachesAt onExit
      (pl.atomAddr scalarRefMulAtom.id + 0x010#64)
      (pl.atomAddr scalarRefMulAtom.id + 0x130#64)
      (CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb ∗
        ptsToUninit (sp - 160#64 + 48#64) 16 ∗ ptsToUninit (sp - 160#64 + 64#64) 16 ∗
        ptsToUninit (sp - 160#64 + 80#64) 8 ∗
        ptsToUninit (sp - 160#64 + 88#64) 16 ∗ ptsToUninit (sp - 160#64 + 104#64) 16 ∗
        ptsToUninit (sp - 160#64 + 120#64) 8 ∗
        ptsToU64 aPtr dqA a0 ∗ ptsToU64 (aPtr + 8#64) dqA a1 ∗
        ptsToU64 (aPtr + 16#64) dqA a2 ∗ ptsToU64 (aPtr + 24#64) dqA a3 ∗
        ptsToU64 bPtr dqB b0 ∗ ptsToU64 (bPtr + 8#64) dqB b1 ∗
        ptsToU64 (bPtr + 16#64) dqB b2 ∗ ptsToU64 (bPtr + 24#64) dqB b3)
      (sepExists fun rb1 : MachineRegs =>
        ⌜rb1.sp = sp - 160#64 ∧ rb1.x29 = sp - 160#64 + 128#64 ∧ rb1.x19 = sretPtr ∧
          rb1.x0 = sp - 160#64 ∧ rb1.x1 = sp - 160#64 + 48#64 ∧ rb1.x2 = sp - 160#64 + 88#64 ∧
          UpperCS rb rb1⌝ ∗
        CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb1 ∗
        ptsTo (sp - 160#64 + 48#64) .full (scalar52Bytes (wideLoW64 a0 a1 a2 a3 0#64)) ∗
        ptsTo (sp - 160#64 + 88#64) .full (scalar52Bytes (wideLoW64 b0 b1 b2 b3 0#64)) ∗
        ptsTo aPtr dqA (Arm64.leBytes64 a0 ++ (Arm64.leBytes64 a1 ++ (Arm64.leBytes64 a2 ++ Arm64.leBytes64 a3))) ∗
        ptsTo bPtr dqB (Arm64.leBytes64 b0 ++ (Arm64.leBytes64 b1 ++ (Arm64.leBytes64 b2 ++ Arm64.leBytes64 b3)))) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with
      sp := sp - 160#64, x29 := sp - 160#64 + 128#64, x0 := aPtr, x1 := bPtr, x8 := sretPtr } := by
    cases rb; dsimp only at *; subst hr_sp hr29 hr0 hr1 hr8; rfl
  rw [hrb]
  sym_chunk_steps (chunk := 16, latch := false) to 0x130
  rw [hwWide_lo_l0 a0 a1 a2 a3 0#64, hwMul_l1 a0 a1 a2 a3, hwMul_l2 a0 a1 a2 a3,
      hwMul_l3 a0 a1 a2 a3, hwMul_l4 a0 a1 a2 a3,
      hwWide_lo_l0 b0 b1 b2 b3 0#64, hwMul_l1 b0 b1 b2 b3, hwMul_l2 b0 b1 b2 b3,
      hwMul_l3 b0 b1 b2 b3, hwMul_l4 b0 b1 b2 b3]
  simp only [ptsTo_pair64_split, sp160_x29_sub40, BitVec.add_assoc]
  refine close_chunk ?_
  refine Carbon.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [ptsTo_leBytes64_x4, ptsTo_leBytes64_x4, ptsTo_scalar52Bytes_eq, ptsTo_scalar52Bytes_eq]
  dsimp only [scalar52PtsTo, ptsToU64]; simp only [BitVec.add_assoc]
  sep_cancel

/-! ## 5. Chunk 2 (`0x134 -> 0x224`): Load Canonical `out` & 13-Constant AdvSIMD `ushl.2d` -/

private abbrev cst16PtsTo (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off5f0Atom.id) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off600Atom.id) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off610Atom.id) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off620Atom.id) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off630Atom.id) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off640Atom.id) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off650Atom.id) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off660Atom.id) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off670Atom.id) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off680Atom.id) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off690Atom.id) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (pl.atomAddr cst16_off6a0Atom.id) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (pl.atomAddr cst16_off6b0Atom.id) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

set_option maxHeartbeats 400000 in
private theorem mul_pack_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (out : Scalar52)
    (hout : Scalar52Canonical out)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 160 ≤ sp.toNat)
    (hc5f : Ro16Ok pl cst16_off5f0Atom) (hc60 : Ro16Ok pl cst16_off600Atom)
    (hc61 : Ro16Ok pl cst16_off610Atom) (hc62 : Ro16Ok pl cst16_off620Atom)
    (hc63 : Ro16Ok pl cst16_off630Atom) (hc64 : Ro16Ok pl cst16_off640Atom)
    (hc65 : Ro16Ok pl cst16_off650Atom) (hc66 : Ro16Ok pl cst16_off660Atom)
    (hc67 : Ro16Ok pl cst16_off670Atom) (hc68 : Ro16Ok pl cst16_off680Atom)
    (hc69 : Ro16Ok pl cst16_off690Atom) (hc6a : Ro16Ok pl cst16_off6a0Atom)
    (hc6b : Ro16Ok pl cst16_off6b0Atom)
    (hr_sp : rb.sp = sp - 160#64) (hr19 : rb.x19 = sretPtr) :
    let s0 := out.l0; let s1 := out.l1; let s2 := out.l2; let s3 := out.l3; let s4 := out.l4
    let seam01 := (s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)
    let seam23 := (s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)
    ReachesAt onExit
      (pl.atomAddr scalarRefMulAtom.id + 0x134#64)
      (pl.atomAddr scalarRefMulAtom.id + 0x224#64)
      (CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb ∗
        ptsTo (sp - 160#64) .full (scalar52Bytes out) ∗ cst16PtsTo pl)
      (sepExists fun rb2 : MachineRegs =>
        ⌜rb2.sp = sp - 160#64 ∧ rb2.x19 = sretPtr ∧
          rb2.simd.v0 = (s4 >>> 24) ++ (s4 >>> 16) ∧
          rb2.simd.v1 = (s4 >>> 8) ++ s4 ∧
          rb2.simd.v2 = seam23 ++ (s2 >>> 40) ∧
          rb2.simd.v3 = (s0 >>> 40) ++ (s0 >>> 32) ∧
          rb2.simd.v4 = (s1 >>> 20) ++ (s1 >>> 12) ∧
          rb2.simd.v5 = (s1 >>> 4) ++ seam01 ∧
          rb2.simd.v6 = (s2 >>> 16) ++ (s2 >>> 8) ∧
          rb2.simd.v7 = s2 ++ (s1 >>> 44) ∧
          rb2.simd.v16 = (s4 >>> 40) ++ (s4 >>> 32) ∧
          rb2.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24) ∧
          rb2.simd.v18 = (s3 >>> 28) ++ (s3 >>> 20) ∧
          rb2.simd.v19 = (s3 >>> 12) ++ (s3 >>> 4) ∧
          rb2.simd.v20 = (s1 >>> 36) ++ (s1 >>> 28) ∧
          rb2.simd.v21 = (s3 >>> 44) ++ (s3 >>> 36) ∧
          rb2.simd.v23 = (s0 >>> 24) ++ (s0 >>> 16) ∧
          rb2.simd.v24 = (s0 >>> 8) ++ s0 ∧
          UpperCS rb rb2⌝ ∗
        CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb2 ∗
        ptsTo (sp - 160#64) .full (scalar52Bytes out) ∗ cst16PtsTo pl) := by
  intro s0 s1 s2 s3 s4 seam01 seam23; dsimp only [ReachesAt, cst16PtsTo]
  rcases hc5f with ⟨_, _⟩; rcases hc60 with ⟨_, _⟩; rcases hc61 with ⟨_, _⟩
  rcases hc62 with ⟨_, _⟩; rcases hc63 with ⟨_, _⟩; rcases hc64 with ⟨_, _⟩
  rcases hc65 with ⟨_, _⟩; rcases hc66 with ⟨_, _⟩; rcases hc67 with ⟨_, _⟩
  rcases hc68 with ⟨_, _⟩; rcases hc69 with ⟨_, _⟩; rcases hc6a with ⟨_, _⟩
  rcases hc6b with ⟨_, _⟩
  have hrb : rb = { rb with sp := sp - 160#64, x19 := sretPtr } := by
    cases rb; dsimp only at *; subst hr_sp hr19; rfl
  rw [hrb]
  have _ : (scalar52Bytes out).length = 40 := length_scalar52Bytes out
  sym_chunk_steps (chunk := 16, latch := false) to 0x160
  rw [readSlice_scalar52_word64_8 out, readSlice_scalar52_half_6 out hout.1.1,
      readSlice_scalar52_word128_0 out, readSlice_scalar52_word128_16 out,
      readSlice_scalar52_word64_24 out, readSlice_scalar52_half_22 out hout.1.2.2.1,
      readSlice_scalar52_word128_24 out]
  sym_chunk_steps (chunk := 16, latch := false) to 0x224
  simp only [Carbon.evalSimdPermuteVal_zip1_2d, dup2d_lane0_append, dup2d_lane1_append,
    ins2d_1_append, zext128_eq_append, zip1_2d_append]
  rw [ext128_8_append s1 s1 seam01 s0]
  rw [ushl2d_eq s2 s2 0xfffffffffffffff0#64 0xfffffffffffffff8#64 0xfffffffffffffff0fffffffffffffff8#128 _ _ (ushlLane64_neg _ _ 16) (ushlLane64_neg _ _ 8),
      ushl2d_eq s2 s1 0#64 0xffffffffffffffd4#64 0x0000000000000000ffffffffffffffd4#128 _ _ (ushlLane64_zero _) (ushlLane64_neg _ _ 44),
      ushl2d_eq s1 seam01 0xfffffffffffffffc#64 0#64 0xfffffffffffffffc0000000000000000#128 _ _ (ushlLane64_neg _ _ 4) (ushlLane64_zero _),
      ushl2d_eq s1 s1 0xffffffffffffffdc#64 0xffffffffffffffe4#64 0xffffffffffffffdcffffffffffffffe4#128 _ _ (ushlLane64_neg _ _ 36) (ushlLane64_neg _ _ 28),
      ushl2d_eq s1 s1 0xffffffffffffffec#64 0xfffffffffffffff4#64 0xffffffffffffffecfffffffffffffff4#128 _ _ (ushlLane64_neg _ _ 20) (ushlLane64_neg _ _ 12),
      ushl2d_eq seam23 s2 0#64 0xffffffffffffffd8#64 0x0000000000000000ffffffffffffffd8#128 _ _ (ushlLane64_zero _) (ushlLane64_neg _ _ 40),
      ushl2d_eq s2 s2 0xffffffffffffffe0#64 0xffffffffffffffe8#64 0xffffffffffffffe0ffffffffffffffe8#128 _ _ (ushlLane64_neg _ _ 32) (ushlLane64_neg _ _ 24),
      ushl2d_eq s0 s0 0xffffffffffffffe8#64 0xfffffffffffffff0#64 0xffffffffffffffe8fffffffffffffff0#128 _ _ (ushlLane64_neg _ _ 24) (ushlLane64_neg _ _ 16),
      ushl2d_eq s0 s0 0xfffffffffffffff8#64 0#64 0xfffffffffffffff80000000000000000#128 _ _ (ushlLane64_neg _ _ 8) (ushlLane64_zero _),
      ushl2d_eq s0 s0 0xffffffffffffffd8#64 0xffffffffffffffe0#64 0xffffffffffffffd8ffffffffffffffe0#128 _ _ (ushlLane64_neg _ _ 40) (ushlLane64_neg _ _ 32),
      ushl2d_eq s4 s4 0xfffffffffffffff8#64 0#64 0xfffffffffffffff80000000000000000#128 _ _ (ushlLane64_neg _ _ 8) (ushlLane64_zero _),
      ushl2d_eq s4 s4 0xffffffffffffffd8#64 0xffffffffffffffe0#64 0xffffffffffffffd8ffffffffffffffe0#128 _ _ (ushlLane64_neg _ _ 40) (ushlLane64_neg _ _ 32),
      ushl2d_eq s4 s4 0xffffffffffffffe8#64 0xfffffffffffffff0#64 0xffffffffffffffe8fffffffffffffff0#128 _ _ (ushlLane64_neg _ _ 24) (ushlLane64_neg _ _ 16),
      ushl2d_eq s3 s3 0xffffffffffffffe4#64 0xffffffffffffffec#64 0xffffffffffffffe4ffffffffffffffec#128 _ _ (ushlLane64_neg _ _ 28) (ushlLane64_neg _ _ 20),
      ushl2d_eq s3 s3 0xfffffffffffffff4#64 0xfffffffffffffffc#64 0xfffffffffffffff4fffffffffffffffc#128 _ _ (ushlLane64_neg _ _ 12) (ushlLane64_neg _ _ 4),
      ushl2d_eq s3 s3 0xffffffffffffffd4#64 0xffffffffffffffdc#64 0xffffffffffffffd4ffffffffffffffdc#128 _ _ (ushlLane64_neg _ _ 44) (ushlLane64_neg _ _ 36)]
  refine close_chunk ?_
  exact Carbon.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩
    (by sep_cancel)

/-! ## 6. Chunk 3 (`0x224 -> 0x26c`): AdvSIMD `uzp1` Tree, Store `sret`, & Epilogue -/

set_option maxHeartbeats 400000 in
private theorem mul_epilogue_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (s0 s1 s2 s3 s4 : BitVec 64)
    {x19 x29 x30 : BitVec 64}
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 160 ≤ sp.toNat) (_hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 160#64) (hr19 : rb.x19 = sretPtr)
    (hv0 : rb.simd.v0 = (s4 >>> 24) ++ (s4 >>> 16))
    (hv1 : rb.simd.v1 = (s4 >>> 8) ++ s4)
    (hv2 : rb.simd.v2 = ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)) ++ (s2 >>> 40))
    (hv3 : rb.simd.v3 = (s0 >>> 40) ++ (s0 >>> 32))
    (hv4 : rb.simd.v4 = (s1 >>> 20) ++ (s1 >>> 12))
    (hv5 : rb.simd.v5 = (s1 >>> 4) ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)))
    (hv6 : rb.simd.v6 = (s2 >>> 16) ++ (s2 >>> 8))
    (hv7 : rb.simd.v7 = s2 ++ (s1 >>> 44))
    (hv16 : rb.simd.v16 = (s4 >>> 40) ++ (s4 >>> 32))
    (hv17 : rb.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24))
    (hv18 : rb.simd.v18 = (s3 >>> 28) ++ (s3 >>> 20))
    (hv19 : rb.simd.v19 = (s3 >>> 12) ++ (s3 >>> 4))
    (hv20 : rb.simd.v20 = (s1 >>> 36) ++ (s1 >>> 28))
    (hv21 : rb.simd.v21 = (s3 >>> 44) ++ (s3 >>> 36))
    (hv23 : rb.simd.v23 = (s0 >>> 24) ++ (s0 >>> 16))
    (hv24 : rb.simd.v24 = (s0 >>> 8) ++ s0) :
    ReachesAt onExit
      (pl.atomAddr scalarRefMulAtom.id + 0x224#64)
      (pl.atomAddr scalarRefMulAtom.id + 0x26c#64)
      (CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb ∗ ptsToUninit sretPtr 32 ∗
        ptsToU64 (sp - 160#64 + 128#64) .full x29 ∗
        ptsToU64 (sp - 160#64 + 136#64) .full x30 ∗
        ptsToU64 (sp - 160#64 + 144#64) .full x19)
      (sepExists fun rb_end : MachineRegs =>
        ⌜rb_end.sp = sp ∧ rb_end.x29 = x29 ∧ rb_end.x30 = x30 ∧ rb_end.x19 = x19 ∧
          UpperCS rb rb_end⌝ ∗
        CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb_end ∗
        ptsTo sretPtr .full (scalar52PackedList ⟨s0, s1, s2, s3, s4⟩) ∗
        ptsToUninit (sp - 160#64 + 128#64) 24) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with
      sp := sp - 160#64, x19 := sretPtr,
      simd := { rb.simd with
        v0 := (s4 >>> 24) ++ (s4 >>> 16), v1 := (s4 >>> 8) ++ s4,
        v2 := ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)) ++ (s2 >>> 40),
        v3 := (s0 >>> 40) ++ (s0 >>> 32), v4 := (s1 >>> 20) ++ (s1 >>> 12),
        v5 := (s1 >>> 4) ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)),
        v6 := (s2 >>> 16) ++ (s2 >>> 8), v7 := s2 ++ (s1 >>> 44),
        v16 := (s4 >>> 40) ++ (s4 >>> 32), v17 := (s2 >>> 32) ++ (s2 >>> 24),
        v18 := (s3 >>> 28) ++ (s3 >>> 20), v19 := (s3 >>> 12) ++ (s3 >>> 4),
        v20 := (s1 >>> 36) ++ (s1 >>> 28), v21 := (s3 >>> 44) ++ (s3 >>> 36),
        v23 := (s0 >>> 24) ++ (s0 >>> 16), v24 := (s0 >>> 8) ++ s0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    rcases simd; dsimp only at *
    subst hr_sp hr19 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv21 hv23 hv24; rfl
  rw [hrb]
  sym_chunk_steps (chunk := 16, latch := true) to 0x26c
  dsimp only [ptsToU64]
  sep_rw [ptsTo_uninit_of_full (sp - 160#64 + 128#64) (Arm64.leBytes64 x29),
          ptsTo_uninit_of_full (sp - 160#64 + 136#64) (Arm64.leBytes64 x30),
          ptsTo_uninit_of_full (sp - 160#64 + 144#64) (Arm64.leBytes64 x19)]
  simp only [len_leBytes64, Carbon.evalSimdPermuteVal_uzp1_16b,
    Carbon.evalSimdPermuteVal_uzp1_8h, Carbon.evalSimdPermuteVal_uzp1_4s]
  generalize hrb_out : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Carbon.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [← wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4, ptsToUninit_24_u64 (sp - 160#64 + 128#64)]
  simp only [BitVec.add_assoc]; sep_cancel

/-! ## 7. Contracts -/

private theorem load_ro {pl : LinkPlacement} (a : ObjDataAtom)
    (h : ScalarMulLoadedCtx pl ⊢ RODataAtomLoaded a pl := by unfold ScalarMulLoadedCtx; sep_cancel) :
    ScalarMulLoadedCtx pl ⊢ RODataAtomLoaded a pl := h

private theorem call_scalar52_mul {onExit : ProcessOutcome → Prop} {Pre R : SepProp}
    {pl : LinkPlacement} {rb : MachineRegs} {spSub : BitVec 64}
    {post : BitVec 64 → SepProp} (outP aP bP : BitVec 64) (a b : Scalar52)
    (hpl : ScalarMulPlacement pl)
    (hrel : relocSiteAt scalarRefMulAtom.relocs 0x130 =
      some { offset := 0x130, kind := .call26,
             target := .atom Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtomId 0,
             addend := 0 } := by rfl)
    (hw0 : (Arm64.word32OfBytesLE scalarRefMulAtom.bytes 0x130) &&& 0xfc000000#32 = 0x94000000#32 := by rfl)
    (hsp_eq : rb.sp = spSub) (hsp_al : spSub.toNat % 16 = 0)
    (hx0 : rb.x0 = outP) (hx1 : rb.x1 = aP) (hx2 : rb.x2 = bP)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hmul : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
    (hpre : Pre ⊢ ScalarMulLoadedCtx pl ∗ regsOwn rb ∗ StackBelow spSub 352 ∗
      (ptsToUninit outP 40 ∗ ptsTo aP .full (scalar52Bytes a) ∗ ptsTo bP .full (scalar52Bytes b)) ∗ R)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr scalarRefMulAtom.id + 0x134#64)
        (ScalarMulLoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spSub 352 ∗
          ((sepExists fun out : Scalar52 =>
              ⌜Scalar52Canonical out ∧
                scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
              ptsTo outP .full (scalar52Bytes out)) ∗
            ptsTo aP .full (scalar52Bytes a) ∗ ptsTo bP .full (scalar52Bytes b)) ∗ R) post) :
    Reaches onExit (pl.atomAddr scalarRefMulAtom.id + 0x130#64) Pre post := by
  have hc_ref : ScalarMulLoadedCtx pl ⊢ CodeAtomLoaded scalarRefMulAtom pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have hc_s52 : ScalarMulLoadedCtx pl ⊢ Scalar52MulLoadedCtx pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have hid : scalar52MulAtom.id =
      Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtomId := rfl
  have hok : AbiCallOk onExit
      (pl.callTarget scalarRefMulAtom.id 0x130
        (.atom Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtomId 0))
      (ScalarMulLoadedCtx pl) (scalar52MulSpec outP aP bP .full .full a b) := by
    have h := AbiCallOk.mono_ctx hc_s52
      (scalar52_mul_atom_ok (onExit := onExit) hpl.scalar52Mul outP aP bP .full .full a b)
    rw [hid] at h
    simpa [LinkPlacement.callTarget, hpl.ven_ref_mul, LinkPlacement.targetBase] using h
  have hpre' : Pre ⊢ ScalarMulLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 352 ∗
      (scalar52MulSpec outP aP bP .full .full a b).pre rb ∗ R := by
    rw [hsp_eq]; refine Entails.trans hpre ?_; dsimp only [scalar52MulSpec]
    exact Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _
      (Carbon.sepConj_mono_left _ (Carbon.pure_sepConj_intro_left ⟨hx0, hx1, hx2, ha, hb, hmul⟩ Entails.rfl))))
  refine Reaches.mono_pre hpre' (step_atom_call26_frameX30
    (scalar52MulSpec_frameX30 outP aP bP .full .full a b) hc_ref hrel rfl rfl rfl hw0 rfl
    (hsp_eq ▸ hsp_al) (by decide : 288 ≤ 352) hok fun rb' hcs => ?_)
  rw [BitVec.add_assoc, show (0x130#64 : BitVec 64) + 4#64 = 0x134#64 by rfl, hsp_eq]
  exact hcont rb' hcs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
/-- Atom-addressed `AbiCallOk` contract for `<&Scalar as Mul>::mul`. -/
theorem scalar_ref_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarRefMulAtom.id)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hc_ref : ScalarMulLoadedCtx pl ⊢ CodeAtomLoaded scalarRefMulAtom pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [scalarMulSpec]
  sym_open_inv as ⟨hx0, hx1, hx8, ha_len, hb_len, ha_lt, hb_lt, ha_bnd, hb_bnd, hsret_bnd⟩
  obtain ⟨a0, a1, a2, a3, ha_eq⟩ := exists_u64x4_of_len32 ha_len; subst ha_eq
  obtain ⟨b0, b1, b2, b3, hb_eq⟩ := exists_u64x4_of_len32 hb_len; subst hb_eq
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hx8 hsp; subst x0 x1 x8
  let rbInit : MachineRegs :=
    { x0 := aPtr, x1 := bPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7, x8 := sretPtr,
      x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14, x15 := x15, x16 := x16,
      x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21, x22 := x22, x23 := x23, x24 := x24,
      x25 := x25, x26 := x26, x27 := x27, x28 := x28, x29 := x29, x30 := x30, sp := sp,
      pstate := pstate, fpsr := fpsr, simd := simd }
  have hdup_code : ScalarMulLoadedCtx pl ⊢ ScalarMulLoadedCtx pl ∗ CodeAtomLoaded scalarRefMulAtom pl :=
    Entails.trans (Entails.of_eq (Carbon.pers_dup (ScalarMulLoadedCtx pl))) (Carbon.sepConj_mono_right _ hc_ref)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ hdup_code) ?_
  rw [ptsTo_leBytes64_x4 aPtr dqA a0 a1 a2 a3, ptsTo_leBytes64_x4 bPtr dqB b0 b1 b2 b3]
  sym_stack_alloc 160; dsimp only at hsp_bound
  have hsp160 := sp_sub160_mod16 hsp hsp_bound
  stack_frame split (sp - 160#64) [40, 8, 16, 16, 8, 16, 16, 8, 16, 8, 8]
  sym_block to 0x010; simp only [ptsTo_pair64_split, BitVec.add_assoc]
  generalize hrb0 : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb0
  have hup0 : UpperCS rbInit rb0 := by rw [← hrb0]; exact {}
  refine with_roData_u128 cst16_off5f0Atom 0xffffffffffffffe8fffffffffffffff0#128 (load_ro _) (hk := fun ha5f hb5f => ?_)
  refine with_roData_u128 cst16_off600Atom 0xfffffffffffffff80000000000000000#128 (load_ro _) (hk := fun ha60 hb60 => ?_)
  refine with_roData_u128 cst16_off610Atom 0xfffffffffffffffc0000000000000000#128 (load_ro _) (hk := fun ha61 hb61 => ?_)
  refine with_roData_u128 cst16_off620Atom 0xffffffffffffffd8ffffffffffffffe0#128 (load_ro _) (hk := fun ha62 hb62 => ?_)
  refine with_roData_u128 cst16_off630Atom 0xfffffffffffffff0fffffffffffffff8#128 (load_ro _) (hk := fun ha63 hb63 => ?_)
  refine with_roData_u128 cst16_off640Atom 0x0000000000000000ffffffffffffffd4#128 (load_ro _) (hk := fun ha64 hb64 => ?_)
  refine with_roData_u128 cst16_off650Atom 0xffffffffffffffdcffffffffffffffe4#128 (load_ro _) (hk := fun ha65 hb65 => ?_)
  refine with_roData_u128 cst16_off660Atom 0xffffffffffffffecfffffffffffffff4#128 (load_ro _) (hk := fun ha66 hb66 => ?_)
  refine with_roData_u128 cst16_off670Atom 0x0000000000000000ffffffffffffffd8#128 (load_ro _) (hk := fun ha67 hb67 => ?_)
  refine with_roData_u128 cst16_off680Atom 0xffffffffffffffe0ffffffffffffffe8#128 (load_ro _) (hk := fun ha68 hb68 => ?_)
  refine with_roData_u128 cst16_off690Atom 0xffffffffffffffe4ffffffffffffffec#128 (load_ro _) (hk := fun ha69 hb69 => ?_)
  refine with_roData_u128 cst16_off6a0Atom 0xfffffffffffffff4fffffffffffffffc#128 (load_ro _) (hk := fun ha6a hb6a => ?_)
  refine with_roData_u128 cst16_off6b0Atom 0xffffffffffffffd4ffffffffffffffdc#128 (load_ro _) (hk := fun ha6b hb6b => ?_)
  refine apply_chunk (mul_unpack_reaches onExit pl rb0 sp aPtr bPtr sretPtr dqA dqB
    a0 a1 a2 a3 b0 b1 b2 b3 hsp hsp_bound ha_bnd hb_bnd
    (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]))
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  clear hrb0
  sym_open_inv as ⟨rb1, h1_sp, h1_29, h1_19, h1_0, h1_1, h1_2, hup1⟩
  have hup01 := UpperCS.trans hup0 hup1; clear hup0 hup1
  have ha_val := leBytesToNat_leBytes64_x4_eq a0 a1 a2 a3
  have hb_val := leBytesToNat_leBytes64_x4_eq b0 b1 b2 b3
  have hL_lt : edOrderL < pow2_260 := by unfold edOrderL pow2_260; decide
  have hmul_lt : scalar52Val (wideLoW64 a0 a1 a2 a3 0#64) * scalar52Val (wideLoW64 b0 b1 b2 b3 0#64) <
      pow2_260 * edOrderL :=
    Nat.mul_lt_mul'' (Nat.lt_trans (ha_val ▸ ha_lt) hL_lt) (hb_val ▸ hb_lt)
  refine call_scalar52_mul (sp - 160#64) (sp - 160#64 + 48#64) (sp - 160#64 + 88#64)
    (wideLoW64 a0 a1 a2 a3 0#64) (wideLoW64 b0 b1 b2 b3 0#64) _hpl rfl rfl
    h1_sp hsp160 h1_0 h1_1 h1_2
    (wideLoW64_limbs52 a0 a1 a2 a3 0#64) (wideLoW64_limbs52 b0 b1 b2 b3 0#64) hmul_lt
    (by sep_cancel; exact Entails.rfl) fun rb_c hcs => ?_
  have hup02 := UpperCS.trans hup01 (UpperCS.of_calleeSaved hcs); clear hup01
  sym_open_inv as ⟨out, hout_can, hout_val⟩
  refine apply_chunk (mul_pack_reaches onExit pl rb_c sp sretPtr out hout_can hsp hsp_bound
    ⟨ha5f, hb5f⟩ ⟨ha60, hb60⟩ ⟨ha61, hb61⟩ ⟨ha62, hb62⟩ ⟨ha63, hb63⟩ ⟨ha64, hb64⟩
    ⟨ha65, hb65⟩ ⟨ha66, hb66⟩ ⟨ha67, hb67⟩ ⟨ha68, hb68⟩ ⟨ha69, hb69⟩ ⟨ha6a, hb6a⟩ ⟨ha6b, hb6b⟩
    (hcs.sp_eq.trans h1_sp) (hcs.x19_eq.trans h1_19))
    (by dsimp only [cst16PtsTo]; sep_cancel; exact Carbon.Entails.rfl) ?_
  clear hcs h1_sp h1_29 h1_19 h1_0 h1_1 h1_2
  sym_open_inv as ⟨rb2, h2_sp, h2_19, gv0, gv1, gv2, gv3, gv4, gv5, gv6, gv7,
    gv16, gv17, gv18, gv19, gv20, gv21, gv23, gv24, hup2⟩
  have hup03 := UpperCS.trans hup02 hup2; clear hup02 hup2
  refine apply_chunk (mul_epilogue_reaches onExit pl rb2 sp sretPtr
    out.l0 out.l1 out.l2 out.l3 out.l4 hsp hsp_bound hsret_bnd
    h2_sp h2_19 gv0 gv1 gv2 gv3 gv4 gv5 gv6 gv7 gv16 gv17 gv18 gv19 gv20 gv21 gv23 gv24)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  clear h2_sp h2_19 gv0 gv1 gv2 gv3 gv4 gv5 gv6 gv7 gv16 gv17 gv18 gv19 gv20 gv21 gv23 gv24
  sym_open_inv as ⟨rb_end, he_sp, he_29, he_30, he_19, hup_end⟩
  have hup_all := UpperCS.trans hup03 hup_end; clear hup03 hup_end
  have hpack_eq : scalar52PackedList out =
      natToLeBytes 32 ((leBytesToNat (Arm64.leBytes64 a0 ++ (Arm64.leBytes64 a1 ++
        (Arm64.leBytes64 a2 ++ Arm64.leBytes64 a3))) *
        leBytesToNat (Arm64.leBytes64 b0 ++ (Arm64.leBytes64 b1 ++
        (Arm64.leBytes64 b2 ++ Arm64.leBytes64 b3)))) % edOrderL) := by
    rw [scalar52PackedList_eq_natToLeBytes32 hout_can.1, hout_val, ha_val, hb_val]
  rw [hpack_eq]
  have hcs_final : CalleeSavedPreserved rbInit rb_end :=
    hup_all.to_calleeSaved he_19 he_29 he_sp
  rcases rb_end with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27, ex28, ex29, ex30, esp, _, _, _⟩
  rcases hcs_final with ⟨_, hex20, hex21, hex22, hex23, hex24, hex25, hex26, hex27, hex28,
    _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only [rbInit] at he_sp he_29 he_30 he_19 hex20 hex21 hex22 hex23 hex24 hex25 hex26 hex27 hex28
  dsimp only [rbInit] at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  subst esp ex29 ex30 ex19 ex20 ex21 ex22 ex23 ex24 ex25 ex26 ex27 ex28
  sep_rw [ptsTo_uninit_of_full (sp - 160#64) (scalar52Bytes out),
          ptsTo_uninit_of_full (sp - 160#64 + 48#64) (scalar52Bytes (wideLoW64 a0 a1 a2 a3 0#64)),
          ptsTo_uninit_of_full (sp - 160#64 + 88#64) (scalar52Bytes (wideLoW64 b0 b1 b2 b3 0#64))]
  simp only [length_scalar52Bytes]
  stack_frame join (sp - 160#64); sym_stack_free
  rw [ptsTo_leBytes64_x4 aPtr dqA a0 a1 a2 a3, ptsTo_leBytes64_x4 bPtr dqB b0 b1 b2 b3]
  sym_ret

/-- Symbol-addressed `<&Scalar as Mul>::mul` contract (`0-sorry` wrapper). -/
theorem scalar_ref_mul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarRefMulSym)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_ref_mul]
  exact scalar_ref_mul_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

/-- `0-sorry` 1-instruction tail-jump contract for `<Scalar as Mul>::mul` (`b <&Scalar as Mul>::mul`). -/
theorem scalar_val_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarValMulAtom.id)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hcode : ScalarMulLoadedCtx pl ⊢ CodeAtomLoaded scalarValMulAtom pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have htarget :
      pl.callTarget scalarValMulAtom.id 0 (.sym scalarRefMulSym false) =
        pl.symAddr scalarRefMulSym := by
    simp [LinkPlacement.callTarget, hpl.ven_val_mul, LinkPlacement.targetBase]
  have hcallee :
      AbiCallOk onExit (pl.callTarget scalarValMulAtom.id 0 (.sym scalarRefMulSym false))
        (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) :=
    htarget ▸ scalar_ref_mul_sym_ok hpl aPtr bPtr sretPtr dqA dqB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  rw [← BitVec.add_zero (pl.atomAddr scalarValMulAtom.id)]
  refine Reaches.mono_pre
    (P' := ScalarMulLoadedCtx pl ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp 512 ∗
      (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b).pre rb ∗ emp)
    (by dsimp only [scalarMulSpec]; sep_perm) ?_
  refine step_atom_tail_jump26_conseq (atom := scalarValMulAtom) (off := 0)
    (r := { offset := 0, kind := .jump26, target := .sym scalarRefMulSym false, addend := 0 })
    (rb0 := rb) (rb := rb) (cap := 512) (spec := scalarMulSpec aPtr bPtr sretPtr dqA dqB a b)
    (R := emp) hcode (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl
    {} hsp (Nat.le_refl 512) hcallee ?_
  intro _ _
  dsimp only [scalarMulSpec]
  sep_perm

/-- Symbol-addressed `<Scalar as Mul>::mul` contract (`0-sorry` wrapper). -/
theorem scalar_val_mul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarValMulSym)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_val_mul]
  exact scalar_val_mul_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul
