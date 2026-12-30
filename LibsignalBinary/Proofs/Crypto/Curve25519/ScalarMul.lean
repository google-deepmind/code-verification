/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.C25519V5ScalarRefMulDecomp
import GeneratedLean.VDec.C25519V5ScalarValMulDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase

/-!
# Verification of `<&Scalar as Mul>::mul` & `<Scalar as Mul>::mul` (`ScalarMul`)

Defines `scalarRefMulSym`, `scalarValMulSym`, `ScalarMulPlacement`, `ScalarMulLoadedCtx`,
the AAPCS64 `x8`-sret specification `scalarMulSpec` (`x0 = aPtr`, `x1 = bPtr`, `x8 = sretPtr`,
`stackNeed := 512`, computing `natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL)`),
and ProofLib V5 (`MidProg` / `wpBlockTerm`) `AbiCallOk` contracts for `<&Scalar as Mul>::mul`
(`C25519V5ScalarRefMulDecomp`: unpack 32-byte scalars `a, b` into `Scalar52`, call `Scalar52::mul`,
repack canonical 5×52-bit limbs to 32 bytes via 13-constant AdvSIMD `ushl.2d` + `uzp1` tree) and
the 1-instruction tail-jump `<Scalar as Mul>::mul` (`C25519V5ScalarValMulDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails MachineRegs SepProp SepPersistent
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit sepExists
)
open AtomSep.ObjLink (
  AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.C25519V5ScalarRefMulDecomp (
  c25519ScalarRefMul_cc c25519ScalarRefMul_ccTable c25519ScalarRefMul_hints
  c25519ScalarRefMul_l2 c25519ScalarRefMul_lowerSoundWith
)
open GeneratedLean.VDec.C25519V5ScalarValMulDecomp (
  c25519ScalarValMul_ccTable c25519ScalarValMul_hints
  c25519ScalarValMul_l2 c25519ScalarValMul_lowerSoundWith
)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val scalar52Bytes length_scalar52Bytes scalar52PtsTo
  ptsTo_scalar52Bytes_eq Scalar52Limbs52 Scalar52Canonical bv64_and_mask52_toNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulAtom Scalar52MulPlacement Scalar52MulLoadedCtx scalar52MulSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul (scalar52_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  roData_u128_ent dup2d_lane0_append dup2d_lane1_append
  zip1_2d_append ext128_8_append
  ushl2d_sym_4_0 ushl2d_sym_0_44 ushl2d_sym_16_8 ushl2d_sym_36_28 ushl2d_sym_20_12
  ushl2d_sym_24_16 ushl2d_sym_8_0 ushl2d_sym_40_32 ushl2d_sym_0_40 ushl2d_sym_32_24
  ushl2d_sym_28_20 ushl2d_sym_12_4 ushl2d_sym_44_36
  scalar52PackedList wide_uzp1_trees_eq_packedList scalar52PackedList_eq_natToLeBytes32
  exists_u64x4_of_len32
  wideLoW64 wideLoW64_limbs52 leBytesToNat_leBytes64_x4_eq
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

/-! ## 2. AAPCS64 Specification (`scalarMulSpec`) -/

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

/-! ## 3. Private V5 Helpers: Unpack, `.rodata.cst16`, SIMD Steppers, & Callee Spec -/

private theorem list_getElem_eq_getD (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    bs[i] = bs.getD i 0#8 := by
  simp [hi]

private theorem unpack32_l0 (bs : List (BitVec 8)) (h : bs.length = 32) :
    ((BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 0) |||
        BitVec.zeroExtend 64 (bs[4]'(by omega)) <<< 32 |||
        BitVec.zeroExtend 64 (bs[5]'(by omega)) <<< 40 |||
        BitVec.zeroExtend 64 (bs[6]'(by omega)) <<< 48) &&& 4503599627370495#64) =
      (wideLoW64 (AsmCore.word64OfBytesLE bs 0) (AsmCore.word64OfBytesLE bs 8)
        (AsmCore.word64OfBytesLE bs 16) (AsmCore.word64OfBytesLE bs 24) 0#64).l0 := by
  dsimp only [wideLoW64, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  simp only [list_getElem_eq_getD, Nat.reduceAdd]
  bv_solve

private theorem bv128_shr_trunc64_28 (hi lo : BitVec 64) :
    BitVec.truncate 64 ((hi ++ lo : BitVec 128) >>> 28) = (lo >>> 28) ||| (hi <<< 36) := by
  bv_bits

private theorem unpack32_l1 (bs : List (BitVec 8)) (h : bs.length = 32) :
    ((BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 0) |||
        BitVec.zeroExtend 64 (bs[4]'(by omega)) <<< 32 |||
        BitVec.zeroExtend 64 (bs[5]'(by omega)) <<< 40 |||
        BitVec.zeroExtend 64 (bs[6]'(by omega)) <<< 48 |||
        BitVec.zeroExtend 64 (bs[7]'(by omega)) <<< 56) >>> 52 |||
      (BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 8) |||
        BitVec.zeroExtend 64 (bs[12]'(by omega)) <<< 32) <<< 12) =
      (wideLoW64 (AsmCore.word64OfBytesLE bs 0) (AsmCore.word64OfBytesLE bs 8)
        (AsmCore.word64OfBytesLE bs 16) (AsmCore.word64OfBytesLE bs 24) 0#64).l1 := by
  dsimp only [wideLoW64, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  simp only [list_getElem_eq_getD, Nat.reduceAdd]; bv_solve

private theorem unpack32_l2 (bs : List (BitVec 8)) (h : bs.length = 32) :
    (((BitVec.zeroExtend 64 (bs[13]'(by omega)) <<< 40 |||
        BitVec.zeroExtend 64 (bs[14]'(by omega)) <<< 48 |||
        BitVec.zeroExtend 64 (bs[15]'(by omega)) <<< 56) >>> 40 |||
      BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 16) <<< 24) &&& 4503599627370495#64) =
      (wideLoW64 (AsmCore.word64OfBytesLE bs 0) (AsmCore.word64OfBytesLE bs 8)
        (AsmCore.word64OfBytesLE bs 16) (AsmCore.word64OfBytesLE bs 24) 0#64).l2 := by
  dsimp only [wideLoW64, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  simp only [list_getElem_eq_getD, Nat.reduceAdd]; bv_solve

private theorem unpack32_l3 (bs : List (BitVec 8)) :
    ((BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 16) |||
        BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 20) <<< 32) >>> 28 |||
      BitVec.zeroExtend 64 (AsmCore.word16OfBytesLE bs 24) <<< 36) =
      (wideLoW64 (AsmCore.word64OfBytesLE bs 0) (AsmCore.word64OfBytesLE bs 8)
        (AsmCore.word64OfBytesLE bs 16) (AsmCore.word64OfBytesLE bs 24) 0#64).l3 := by
  dsimp only [wideLoW64]; rw [bv128_shr_trunc64_28]
  dsimp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, AsmCore.word16OfBytesLE]
  simp only [Nat.reduceAdd]; bv_solve

private theorem unpack32_l4 (bs : List (BitVec 8)) (h : bs.length = 32) :
    (BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 26) |||
      BitVec.zeroExtend 64 (bs[30]'(by omega)) <<< 32 |||
      BitVec.zeroExtend 64 (bs[31]'(by omega)) <<< 40) =
      (wideLoW64 (AsmCore.word64OfBytesLE bs 0) (AsmCore.word64OfBytesLE bs 8)
        (AsmCore.word64OfBytesLE bs 16) (AsmCore.word64OfBytesLE bs 24) 0#64).l4 := by
  dsimp only [wideLoW64, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  simp only [list_getElem_eq_getD, Nat.reduceAdd]; bv_solve

private theorem leBytesToNat_eq_wideLoW64 (bs : List (BitVec 8)) (h : bs.length = 32) :
    leBytesToNat bs =
      scalar52Val (wideLoW64 (AsmCore.word64OfBytesLE bs 0) (AsmCore.word64OfBytesLE bs 8)
        (AsmCore.word64OfBytesLE bs 16) (AsmCore.word64OfBytesLE bs 24) 0#64) := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ := exists_u64x4_of_len32 h
  have hW : ∀ (k : Nat) (w : BitVec 64),
      (k = 0 ∧ w = w0 ∨ k = 8 ∧ w = w1 ∨ k = 16 ∧ w = w2 ∨ k = 24 ∧ w = w3) →
      AsmCore.word64OfBytesLE (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++
        (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))) k = w := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    · dsimp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, Arm64.leBytes64,
        List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      bv_bits
  rw [hW 0 w0 (Or.inl ⟨rfl, rfl⟩), hW 8 w1 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hW 16 w2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hW 24 w3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
  exact leBytesToNat_leBytes64_x4_eq w0 w1 w2 w3

private theorem ptsTo_scalar52_pack_off (p off : BitVec 64) (s : Scalar52) :
    (ptsTo (p + off) .full (Arm64.leBytes64 s.l0) ∗
     ptsTo (p + (off + 8#64)) .full (Arm64.leBytes64 s.l1) ∗
     ptsTo (p + (off + 16#64)) .full (Arm64.leBytes64 s.l2) ∗
     ptsTo (p + (off + 24#64)) .full (Arm64.leBytes64 s.l3) ∗
     ptsTo (p + (off + 32#64)) .full (Arm64.leBytes64 s.l4)) ⊢
    ptsTo (p + off) .full (scalar52Bytes s) := by
  rw [ptsTo_scalar52Bytes_eq]; dsimp only [scalar52PtsTo, ptsToU64]
  simp only [BitVec.add_assoc]; exact Entails.rfl

private theorem ptsTo_leBytes128_pair (p : BitVec 64) (lo hi : BitVec 128) :
    (ptsTo p .full (AsmCore.leBytes128 lo) ∗ ptsTo (p + 16#64) .full (AsmCore.leBytes128 hi)) ⊢
    ptsTo p .full (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi) := by
  rw [AtomSep.ptsTo_append (by rw [leBytes128_len_eq, leBytes128_len_eq]; decide +kernel),
      leBytes128_len_eq]
  exact Entails.rfl

private theorem sret_uzp1_pack (p : BitVec 64) (out : Scalar52) (hout : Scalar52Canonical out)
    (lo hi : BitVec 128)
    (hEq : Arm64.leBytes128 lo ++ Arm64.leBytes128 hi = scalar52PackedList out) :
    (ptsTo p .full (Arm64.leBytes128 lo) ∗ ptsTo (p + 16#64) .full (Arm64.leBytes128 hi)) ⊢
    ptsTo p .full (natToLeBytes 32 (scalar52Val out)) := by
  refine Entails.trans (ptsTo_leBytes128_pair p lo hi) ?_
  rw [hEq, scalar52PackedList_eq_natToLeBytes32 hout.1]; exact Entails.rfl

private theorem scalar52_alloca_reclaim (p : BitVec 64) (s0 s1 s2 : Scalar52) :
    (ptsTo p .full (scalar52Bytes s0) ∗ ptsToUninit (p + 40#64) 8 ∗
     ptsTo (p + 48#64) .full (scalar52Bytes s1) ∗ ptsTo (p + 88#64) .full (scalar52Bytes s2)) ⊢
    |==> ptsToUninit p 128 := by
  have h0 : ptsTo p .full (scalar52Bytes s0) ⊢ |==> ptsToUninit p 40 := by
    simpa only [length_scalar52Bytes] using AtomSep.ptsTo_uninit_of_full p (scalar52Bytes s0)
  have h1 : ptsTo (p + 48#64) .full (scalar52Bytes s1) ⊢ |==> ptsToUninit (p + 48#64) 40 := by
    simpa only [length_scalar52Bytes] using AtomSep.ptsTo_uninit_of_full (p + 48#64) (scalar52Bytes s1)
  have h2 : ptsTo (p + 88#64) .full (scalar52Bytes s2) ⊢ |==> ptsToUninit (p + 88#64) 40 := by
    simpa only [length_scalar52Bytes] using AtomSep.ptsTo_uninit_of_full (p + 88#64) (scalar52Bytes s2)
  have hjoin :
      (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 40 ∗ ptsToUninit (p + 88#64) 40) = ptsToUninit p 128 := by
    change _ = ptsToUninit p (40 + (8 + (40 + 40)))
    rw [AtomSep.ptsToUninit_add (by decide +kernel),
        AtomSep.ptsToUninit_add (by decide +kernel),
        AtomSep.ptsToUninit_add (by decide +kernel)]
    simp only [BitVec.add_assoc]
    rfl
  have hall := ProofLib.Arm64.V5.bupd_pair h0
    (ProofLib.Arm64.V5.bupd_pair (AtomSep.bupd_intro (ptsToUninit (p + 40#64) 8))
      (ProofLib.Arm64.V5.bupd_pair h1 h2))
  rw [hjoin] at hall
  exact hall

private theorem limb52_top16_eq_and15 {v : BitVec 64} (hv : v.toNat < 2 ^ 52) :
    ((BitVec.extractLsb' 56 8 v ++ BitVec.extractLsb' 48 8 v : BitVec 16).zeroExtend 64) =
      (v >>> 48 &&& 15#64) := by
  have hm : v = v &&& 0x000f_ffff_ffff_ffff#64 :=
    BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, Nat.mod_eq_of_lt hv])
  conv => lhs; rw [hm]
  bv_bits

private theorem s52_w64_8 (out : Scalar52) : AsmCore.word64OfBytesLE (scalar52Bytes out) 8 = out.l1 := by
  dsimp only [scalar52Bytes, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, Arm64.leBytes64,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; bv_bits

private theorem s52_w64_24 (out : Scalar52) : AsmCore.word64OfBytesLE (scalar52Bytes out) 24 = out.l3 := by
  dsimp only [scalar52Bytes, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, Arm64.leBytes64,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; bv_bits

private theorem s52_w16_6 (out : Scalar52) (h0 : out.l0.toNat < 2 ^ 52) :
    (AsmCore.word16OfBytesLE (scalar52Bytes out) 6).zeroExtend 64 = (out.l0 >>> 48 &&& 15#64) := by
  dsimp only [scalar52Bytes, AsmCore.word16OfBytesLE, Arm64.leBytes64,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact limb52_top16_eq_and15 h0

private theorem s52_w16_22 (out : Scalar52) (h2 : out.l2.toNat < 2 ^ 52) :
    (AsmCore.word16OfBytesLE (scalar52Bytes out) 22).zeroExtend 64 = (out.l2 >>> 48 &&& 15#64) := by
  dsimp only [scalar52Bytes, AsmCore.word16OfBytesLE, Arm64.leBytes64,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact limb52_top16_eq_and15 h2

private theorem s52_w128_0 (out : Scalar52) :
    AsmCore.word128OfBytesLE ((scalar52Bytes out).drop 0 |>.take 16) 0 = (out.l1 ++ out.l0) := by
  dsimp only [scalar52Bytes, AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    Arm64.leBytes64, List.cons_append, List.nil_append, List.drop, List.take, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; bv_bits

private theorem s52_w128_16 (out : Scalar52) :
    AsmCore.word128OfBytesLE ((scalar52Bytes out).drop 16 |>.take 16) 0 = (out.l3 ++ out.l2) := by
  dsimp only [scalar52Bytes, AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    Arm64.leBytes64, List.cons_append, List.nil_append, List.drop, List.take, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; bv_bits

private theorem s52_w128_24 (out : Scalar52) :
    AsmCore.word128OfBytesLE ((scalar52Bytes out).drop 24 |>.take 16) 0 = (out.l4 ++ out.l3) := by
  dsimp only [scalar52Bytes, AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    Arm64.leBytes64, List.cons_append, List.nil_append, List.drop, List.take, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; bv_bits

private theorem simdEval_dup2d_0 (vn : BitVec 128) :
    arm64RawSimdEval 0x1480 [.v128 vn] = some [.v128 (vn.truncate 64 ++ vn.truncate 64)] := by
  have h : AsmCore.mapSimdLanes true 64 0#128 (fun _ => AsmCore.getSimdLane vn 64 0) =
      vn.truncate 64 ++ vn.truncate 64 := by
    have hsplit : vn = vn.extractLsb' 64 64 ++ vn.truncate 64 := by bv_bits
    conv => lhs; rw [hsplit]
    exact dup2d_lane0_append _ _
  change some [Val.v128 (AsmCore.mapSimdLanes true 64 0#128 (fun _ => AsmCore.getSimdLane vn 64 0))] = _
  rw [h]

private theorem simdEval_dup2d_1 (vn : BitVec 128) :
    arm64RawSimdEval 0x1580 [.v128 vn] = some [.v128 (vn.extractLsb' 64 64 ++ vn.extractLsb' 64 64)] := by
  have h : AsmCore.mapSimdLanes true 64 0#128 (fun _ => AsmCore.getSimdLane vn 64 1) =
      vn.extractLsb' 64 64 ++ vn.extractLsb' 64 64 := by
    have hsplit : vn = vn.extractLsb' 64 64 ++ vn.truncate 64 := by bv_bits
    conv => lhs; rw [hsplit]
    exact dup2d_lane1_append _ _
  change some [Val.v128 (AsmCore.mapSimdLanes true 64 0#128 (fun _ => AsmCore.getSimdLane vn 64 1))] = _
  rw [h]

private theorem simdEval_ins2d_1 (vd : BitVec 128) (xn : BitVec 64) :
    arm64RawSimdEval 0x1583 [.v128 vd, .int .w64 xn] = some [.v128 (xn ++ vd.truncate 64)] := by
  have hmask : (1#128 <<< 64 - 1#128 : BitVec 128) = 0xffffffffffffffff#128 := by decide +kernel
  have h : ((vd &&& (1#128 <<< 64 - 1#128)) ||| ((xn.zeroExtend 128 &&& (1#128 <<< 64 - 1#128)) <<< 64)) =
      xn ++ vd.truncate 64 := by rw [hmask]; bv_bits
  change some [Val.v128 ((vd &&& (1#128 <<< 64 - 1#128)) ||| ((xn.zeroExtend 128 &&& (1#128 <<< 64 - 1#128)) <<< 64))] = _
  rw [h]

@[local prog_isa_raw 0x3e8]
private theorem wpOps_isaRaw_ushl2d {A : ProofLib.V4.V4Arch SepProp} [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp} {vn vm : BitVec 128}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (AsmCore.zipSimdLanes true 64 vn vm ScalarPackBase.symUshlOp) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x3e8 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (eff := .pureDet) (timing := .ditSafe)
    (retTys := [.v128]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns rfl hCont

@[local prog_isa_raw 0x858]
private theorem wpOps_isaRaw_ext8 {A : ProofLib.V4.V4Arch SepProp} [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp} {vn vm : BitVec 128}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (((vm ++ vn : BitVec 256) >>> 64).truncate 128) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x858 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (eff := .pureDet) (timing := .ditSafe)
    (retTys := [.v128]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns rfl hCont

@[local prog_isa_raw 0x1480]
private theorem wpOps_isaRaw_dup2d_0 {A : ProofLib.V4.V4Arch SepProp} [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp} {vn : BitVec 128}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (vn.truncate 64 ++ vn.truncate 64) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1480 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (eff := .pureDet) (timing := .ditSafe)
    (retTys := [.v128]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (simdEval_dup2d_0 vn) hCont

@[local prog_isa_raw 0x1580]
private theorem wpOps_isaRaw_dup2d_1 {A : ProofLib.V4.V4Arch SepProp} [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp} {vn : BitVec 128}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (vn.extractLsb' 64 64 ++ vn.extractLsb' 64 64) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1580 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (eff := .pureDet) (timing := .ditSafe)
    (retTys := [.v128]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (simdEval_dup2d_1 vn) hCont

@[local prog_isa_raw 0x1583]
private theorem wpOps_isaRaw_ins2d_1 {A : ProofLib.V4.V4Arch SepProp} [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp} {vd : BitVec 128} {xn : BitVec 64}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vd, .int .w64 xn])
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (xn ++ vd.truncate 64) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1583 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (eff := .pureDet) (timing := .ditSafe)
    (retTys := [.v128]) (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (simdEval_ins2d_1 vd xn) hCont

private theorem bv128_trunc64_append (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).truncate 64 = lo := by bv_bits
private theorem bv128_extract64_append (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by bv_bits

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

private theorem drop_pure {P A : SepProp} {p : Prop} (h : P ⊢ ⌜p⌝ ∗ A) : P ⊢ A :=
  Entails.trans h (AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl)

private theorem sep_pull_pure {A B : SepProp} {p : Prop} :
    A ∗ (⌜p⌝ ∗ B) ⊢ ⌜p⌝ ∗ (A ∗ B) := by
  sep_perm

private theorem sep_elim_exists_pure {α : Sort _} {P : α → Prop} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, P x → (Φ x ∗ R) ⊢ Q) : ((sepExists fun x => ⌜P x⌝ ∗ Φ x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun x => ?_
  rw [AtomSep.sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left (h x)

private theorem alloca_pull_bound {ab : ProofLib.V4.AllocaId → BitVec 64} {R Q : SepProp}
    (h : (ab 0).toNat + 128 ≤ 2 ^ 64 → (ptsToUninit (ab 0) 128 ∗ R) ⊢ Q) :
    (R ∗ midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519ScalarRefMul_l2.allocas ab) ⊢ Q := by
  rw [show c25519ScalarRefMul_l2.allocas = [{ size := 128, align := 16 }] by decide +kernel]
  dsimp only [midAllocaRes, midAllocaResAux, AtomSep.IPM.instIpmLogicAtomSep]
  refine Entails.trans (by sep_perm :
    R ∗ (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ AtomSep.emp) ⊢
    ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 128 ∗ R)) ?_
  exact AtomSep.pure_sepConj_elim_left h

private theorem mul_ro_ptsTo (pl : LinkPlacement) :
    ScalarMulLoadedCtx pl ⊢ cst16PtsTo pl := by
  have h :
      (RODataAtomLoaded cst16_off5f0Atom pl ∗ RODataAtomLoaded cst16_off600Atom pl ∗
       RODataAtomLoaded cst16_off610Atom pl ∗ RODataAtomLoaded cst16_off620Atom pl ∗
       RODataAtomLoaded cst16_off630Atom pl ∗ RODataAtomLoaded cst16_off640Atom pl ∗
       RODataAtomLoaded cst16_off650Atom pl ∗ RODataAtomLoaded cst16_off660Atom pl ∗
       RODataAtomLoaded cst16_off670Atom pl ∗ RODataAtomLoaded cst16_off680Atom pl ∗
       RODataAtomLoaded cst16_off690Atom pl ∗ RODataAtomLoaded cst16_off6a0Atom pl ∗
       RODataAtomLoaded cst16_off6b0Atom pl) ⊢ cst16PtsTo pl :=
    AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off5f0Atom 0xffffffffffffffe8fffffffffffffff0#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off600Atom 0xfffffffffffffff80000000000000000#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off610Atom 0xfffffffffffffffc0000000000000000#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off620Atom 0xffffffffffffffd8ffffffffffffffe0#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off630Atom 0xfffffffffffffff0fffffffffffffff8#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off640Atom 0x0000000000000000ffffffffffffffd4#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off650Atom 0xffffffffffffffdcffffffffffffffe4#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off660Atom 0xffffffffffffffecfffffffffffffff4#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off670Atom 0x0000000000000000ffffffffffffffd8#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off680Atom 0xffffffffffffffe0ffffffffffffffe8#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off690Atom 0xffffffffffffffe4ffffffffffffffec#128))
    (AtomSep.sepConj_mono (drop_pure (roData_u128_ent (pl := pl) cst16_off6a0Atom 0xfffffffffffffff4fffffffffffffffc#128))
                          (drop_pure (roData_u128_ent (pl := pl) cst16_off6b0Atom 0xffffffffffffffd4ffffffffffffffdc#128)))))))))))))
  refine Entails.trans ?_ h
  unfold ScalarMulLoadedCtx; sep_cancel

private def scalarRefMulRoAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 1  => pl.atomAddr cst16_off5f0Atom.id
  | 2  => pl.atomAddr cst16_off600Atom.id
  | 3  => pl.atomAddr cst16_off610Atom.id
  | 4  => pl.atomAddr cst16_off620Atom.id
  | 5  => pl.atomAddr cst16_off630Atom.id
  | 6  => pl.atomAddr cst16_off640Atom.id
  | 7  => pl.atomAddr cst16_off650Atom.id
  | 8  => pl.atomAddr cst16_off660Atom.id
  | 9  => pl.atomAddr cst16_off670Atom.id
  | 10 => pl.atomAddr cst16_off680Atom.id
  | 11 => pl.atomAddr cst16_off690Atom.id
  | 12 => pl.atomAddr cst16_off6a0Atom.id
  | 13 => pl.atomAddr cst16_off6b0Atom.id
  | _  => 0#64

private theorem ref_mul_reloc_offs :
    ∀ r ∈ scalarRefMulAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x0130 := by
  decide +kernel

private theorem val_mul_reloc_offs :
    ∀ r ∈ scalarValMulAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x0000 := by
  decide +kernel

private def scalar52MulDynSpec (a b : Scalar52) : AbiSpec where
  stackNeed := 288
  pre := fun rb => (scalar52MulSpec rb.x0 rb.x1 rb.x2 .full .full a b).pre rb
  post := fun rb rb' => (scalar52MulSpec rb.x0 rb.x1 rb.x2 .full .full a b).post rb rb'

private theorem scalar52_mul_dyn_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Scalar52MulPlacement pl) (a b : Scalar52) :
    AbiCallOk onExit (pl.atomAddr scalar52MulAtom.id)
      (Scalar52MulLoadedCtx pl) (scalar52MulDynSpec a b) :=
  fun rb cap hsp hcap =>
    scalar52_mul_atom_ok hpl rb.x0 rb.x1 rb.x2 .full .full a b rb cap hsp hcap

private def scalar52MulPreFn (a b : Scalar52) : List (BitVec 64) → SepProp
  | [outP, aP, bP] =>
      ⌜Scalar52Limbs52 a ∧ Scalar52Limbs52 b ∧
        scalar52Val a * scalar52Val b < pow2_260 * edOrderL⌝ ∗
      ptsToUninit outP 40 ∗ ptsTo aP .full (scalar52Bytes a) ∗ ptsTo bP .full (scalar52Bytes b)
  | _ => ⌜False⌝

private def scalar52MulPostFn (a b : Scalar52) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [outP, aP, bP], _ =>
      (sepExists fun out : Scalar52 =>
        ⌜Scalar52Canonical out ∧
          scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
        ptsTo outP .full (scalar52Bytes out)) ∗
      ptsTo aP .full (scalar52Bytes a) ∗ ptsTo bP .full (scalar52Bytes b)
  | _, _ => ⌜False⌝

private def scalarMulPreFn (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp
  | x8, [x0, x1] =>
      ⌜x0 = aPtr ∧ x1 = bPtr ∧ x8 = sretPtr ∧
        a.length = 32 ∧ b.length = 32 ∧
        leBytesToNat a < edOrderL ∧ leBytesToNat b < edOrderL ∧
        aPtr.toNat + 32 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗ ptsToUninit sretPtr 32
  | _, _ => ⌜False⌝

private def scalarMulPostFn (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗
    ptsTo sretPtr .full (natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL))

/-! ## 4. Contracts -/

/-- Atom-addressed `AbiCallOk` contract for `<&Scalar as Mul>::mul`. -/
theorem scalar_ref_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarRefMulAtom.id)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  let a52 : Scalar52 :=
    wideLoW64 (Arm64.word64OfBytesLE a 0) (Arm64.word64OfBytesLE a 8)
      (Arm64.word64OfBytesLE a 16) (Arm64.word64OfBytesLE a 24) 0#64
  let b52 : Scalar52 :=
    wideLoW64 (Arm64.word64OfBytesLE b 0) (Arm64.word64OfBytesLE b 8)
      (Arm64.word64OfBytesLE b 16) (Arm64.word64OfBytesLE b 24) 0#64
  have hc_ref : ScalarMulLoadedCtx pl ⊢ CodeAtomLoaded scalarRefMulAtom pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have hc_s52 : ScalarMulLoadedCtx pl ⊢ Scalar52MulLoadedCtx pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have hven : ScalarMulLoadedCtx pl ⊢ AtomVeneersLoaded scalarRefMulAtom pl :=
    Entails.trans (by sep_cancel : ScalarMulLoadedCtx pl ⊢ emp)
      (atomVeneersLoaded_of_relocs fun r hr hk => by
        rw [ref_mul_reloc_offs r hr hk]; exact _hpl.ven_ref_mul)
  have hmul_ok : AbiCallOk onExit (pl.atomAddr scalar52MulAtom.id)
      (ScalarMulLoadedCtx pl) (scalar52MulDynSpec a52 b52) :=
    AbiCallOk.mono_ctx hc_s52 (scalar52_mul_dyn_ok _hpl.scalar52Mul a52 b52)
  let callees : List (Arm64ExtCallee onExit (ScalarMulLoadedCtx pl) c25519ScalarRefMul_ccTable .sysv) :=
    [Arm64ExtCallee.ofAbiCallOk 0 1 3 0 (pl.atomAddr scalar52MulAtom.id)
      (scalar52MulPreFn a52 b52) (scalar52MulPostFn a52 b52)
      (fun rb => by
        dsimp only [scalar52MulPreFn, scalar52MulDynSpec, scalar52MulSpec, aapcs64GprVals]
        exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
          AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, h1, h2, h3⟩ Entails.rfl)
      (fun rb rb' => by
        dsimp only [scalar52MulPostFn, scalar52MulDynSpec, scalar52MulSpec, aapcs64GprVals]
        exact Entails.rfl)
      hmul_ok (hCc := by decide +kernel)]
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 14) (entryCcId := 0) (entryAddr := pl.atomAddr scalarRefMulAtom.id)
    (entryStack := c25519ScalarRefMul_hints.frameSize + 288)
    (cc := c25519ScalarRefMul_cc) (fn := c25519ScalarRefMul_l2)
    (abPred := FrameChunksAbLayout c25519ScalarRefMul_hints.frameSize c25519ScalarRefMul_hints.chunks)
    (callees := callees) (extraSymAddr := scalarRefMulRoAddr pl)
    (hEntryCc := by decide +kernel)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (fun envCtx hSym _hInd _hCc hEnvCalls =>
      c25519ScalarRefMul_lowerSoundWith onExit pl (ScalarMulLoadedCtx pl) envCtx 288
        (fun d => Arm64ExtCallee.stackOf 14 (c25519ScalarRefMul_hints.frameSize + 288) callees d.sym)
        hc_ref hven
        (by intro d hd; simp only [c25519ScalarRefMul_hints, List.mem_singleton] at hd; subst hd
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk, scalar52MulDynSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; simp only [c25519ScalarRefMul_hints, List.mem_singleton] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk]
          rfl))
        (by intro d hd; rw [hSym]
            simp only [c25519ScalarRefMul_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (change _ + 0#64 = _; simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, scalarRefMulRoAddr]; rfl)))
  have hRes := abiCallOk_of_wpProgCall_sret_first
    (sym := 14) (ccId := 0) (cc := c25519ScalarRefMul_cc) (nArgs := 2) (tp := 0#64)
    (abiSpec := scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
    (by simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
          c25519ScalarRefMul_hints, scalarMulSpec])
    (scalarMulPreFn aPtr bPtr sretPtr dqA dqB a b)
    (scalarMulPostFn aPtr bPtr sretPtr dqA dqB a b)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun x8 xs hLen => by
      match xs with
      | [x0, x1] =>
        dsimp only [scalarMulPreFn]
        refine Entails.trans sep_pull_pure ?_
        refine AtomSep.pure_sepConj_elim_left fun
          ⟨hx0, hx1, hx8, ha_len, hb_len, ha_lt, hb_lt, _ha_bnd, _hb_bnd, _hsret_bnd⟩ => ?_
        subst hx0 hx1 hx8
        refine Entails.trans
          (AtomSep.sepConj_mono_left _ (mul_ro_ptsTo pl)) ?_
        prog_inline; intro ab _
        refine alloca_pull_bound fun hab_bnd => ?_
        prog_alloca_split (ab 0) into [40, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
        prog_enter
        prog_steps_block
        simp only [MemW.bytes, val_decodeLE_w16_slice, val_decodeLE_w32_slice,
          evalCorePureOp_zext, evalCorePureOp_bin_or, evalCorePureOp_bin_and,
          evalCorePureOp_bin_shl, evalCorePureOp_bin_lshr, Val.encodeLE, W.bits,
          show (12#64 : BitVec 64).toNat % 64 = 12 by decide +kernel,
          show (24#64 : BitVec 64).toNat % 64 = 24 by decide +kernel,
          show (28#64 : BitVec 64).toNat % 64 = 28 by decide +kernel,
          show (32#64 : BitVec 64).toNat % 64 = 32 by decide +kernel,
          show (36#64 : BitVec 64).toNat % 64 = 36 by decide +kernel,
          show (52#64 : BitVec 64).toNat % 64 = 52 by decide +kernel]
        prog_enter
        prog_steps_block
        simp only [Val.encodeLE,
          unpack32_l0 a ha_len, unpack32_l1 a ha_len, unpack32_l2 a ha_len,
          unpack32_l3 a, unpack32_l4 a ha_len,
          unpack32_l0 b hb_len, unpack32_l1 b hb_len, unpack32_l2 b hb_len,
          unpack32_l3 b, unpack32_l4 b hb_len]
        refine Entails.trans
          (Entails.trans (by sep_perm)
            (AtomSep.sepConj_mono (ptsTo_scalar52_pack_off (ab 0) 48#64 a52)
              (AtomSep.sepConj_mono (ptsTo_scalar52_pack_off (ab 0) 88#64 b52)
                (Entails.rfl (P := ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                  cst16PtsTo pl ∗ ptsTo x0 dqA a ∗ ptsTo x1 dqB b ∗ ptsToUninit x8 32))))) ?_
        have ha_val := leBytesToNat_eq_wideLoW64 a ha_len
        have hb_val := leBytesToNat_eq_wideLoW64 b hb_len
        have hL_lt : edOrderL < pow2_260 := by unfold edOrderL pow2_260; decide +kernel
        have hmul_lt : scalar52Val a52 * scalar52Val b52 < pow2_260 * edOrderL :=
          Nat.mul_lt_mul'' (Nat.lt_trans (ha_val ▸ ha_lt) hL_lt) (hb_val ▸ hb_lt)
        prog_ext_call! => _
        · exact ⟨wideLoW64_limbs52 _ _ _ _ _, wideLoW64_limbs52 _ _ _ _ _, hmul_lt⟩
        rw [AtomSep.sepConj_assoc]
        refine sep_elim_exists_pure fun out ⟨hout_can, hout_val⟩ => ?_
        dsimp only [cst16PtsTo]
        have _ : (scalar52Bytes out).length = 40 := length_scalar52Bytes out
        prog_steps_block
        simp only [val_decodeLE_w16_slice, val_decodeLE_w64_slice, dite_true, W.bits,
          show (4#64 : BitVec 64).toNat % 64 = 4 by decide +kernel,
          s52_w64_8, s52_w64_24, s52_w16_6 out hout_can.1.1,
          s52_w16_22 out hout_can.1.2.2.1, s52_w128_0, s52_w128_16, s52_w128_24,
          bv128_trunc64_append, bv128_extract64_append,
          AtomSep.evalSimdPermuteVal_zip1_2d, zip1_2d_append, ext128_8_append,
          ushl2d_sym_16_8, ushl2d_sym_0_44, ushl2d_sym_4_0, ushl2d_sym_36_28,
          ushl2d_sym_20_12, ushl2d_sym_0_40, ushl2d_sym_32_24]
        prog_alloca_split x8 into [16, 16]
        prog_enter
        prog_steps_block
        simp only [Val.encodeLE, Val.as128,
          ushl2d_sym_24_16, ushl2d_sym_8_0, ushl2d_sym_40_32, ushl2d_sym_28_20,
          ushl2d_sym_12_4, ushl2d_sym_44_36,
          AtomSep.evalSimdPermuteVal_uzp1_16b, AtomSep.evalSimdPermuteVal_uzp1_8h,
          AtomSep.evalSimdPermuteVal_uzp1_4s]
        have hSret := sret_uzp1_pack x8 out hout_can _ _
          (wide_uzp1_trees_eq_packedList out.l0 out.l1 out.l2 out.l3 out.l4)
        rw [hout_val, ← ha_val, ← hb_val] at hSret
        refine Entails.trans ?_
          (Entails.trans
            (ProofLib.Arm64.V5.bupd_pair (scalar52_alloca_reclaim (ab 0) out a52 b52)
              (AtomSep.bupd_intro
                (ptsTo x8 .full (natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL)) ∗
                  ptsTo x0 dqA a ∗ ptsTo x1 dqB b)))
            (AtomSep.bupd_mono ?_))
        · refine Entails.trans ?_
            (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hSret Entails.rfl))
          sep_cancel
        · rw [show c25519ScalarRefMul_l2.allocas = [{ size := 128, align := 16 }] by decide +kernel]
          dsimp only [midAllocaRes, midAllocaResAux, AtomSep.IPM.instIpmLogicAtomSep,
            matchGprList, scalarMulPostFn]
          refine Entails.trans
            (AtomSep.pure_sepConj_intro_left hab_bnd Entails.rfl) ?_
          sep_perm)
    (by simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk, c25519ScalarRefMul_hints]; rfl)
    (by omega)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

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
  have hc_val : ScalarMulLoadedCtx pl ⊢ CodeAtomLoaded scalarValMulAtom pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have hven : ScalarMulLoadedCtx pl ⊢ AtomVeneersLoaded scalarValMulAtom pl :=
    Entails.trans (by sep_cancel : ScalarMulLoadedCtx pl ⊢ emp)
      (atomVeneersLoaded_of_relocs fun r hr hk => by
        rw [val_mul_reloc_offs r hr hk]; exact hpl.ven_val_mul)
  let callees : List (Arm64ExtCallee onExit (ScalarMulLoadedCtx pl) c25519ScalarValMul_ccTable .sysv) :=
    [Arm64ExtCallee.ofAbiCallOkSret 0 1 2 (pl.symAddr scalarRefMulSym)
      (scalarMulPreFn aPtr bPtr sretPtr dqA dqB a b)
      (scalarMulPostFn aPtr bPtr sretPtr dqA dqB a b)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (scalar_ref_mul_sym_ok hpl aPtr bPtr sretPtr dqA dqB a b)
      (hCc := by decide +kernel)]
  exact abiCallOk_of_midFn_ext_sret_first (ccTable := c25519ScalarValMul_ccTable)
    1 0 2 c25519ScalarValMul_l2 callees 512
    (scalarMulPreFn aPtr bPtr sretPtr dqA dqB a b)
    (scalarMulPostFn aPtr bPtr sretPtr dqA dqB a b)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _hSym _hInd _hCc hEnvCalls =>
      c25519ScalarValMul_lowerSoundWith onExit pl (ScalarMulLoadedCtx pl) envCtx 512
        (fun d => Arm64ExtCallee.stackOf 1 512 callees d.sym)
        hc_val hven
        (by intro d hd; simp only [c25519ScalarValMul_hints, List.mem_singleton] at hd; subst hd
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOkSret, scalarMulSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; simp only [c25519ScalarValMul_hints, List.mem_singleton] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOkSret, scalarRefMulSym])))
    (fun x8 xs hLen => by
      match xs with
      | [x0, x1] =>
        prog_inline; intro ab _
        prog_enter
        dsimp only [wpOps]
        refine arm64WpProgTerm_tailCall_ext_noFrame (by rfl) (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
        · change ScalarMulLoadedCtx pl ∗ scalarMulPreFn aPtr bPtr sretPtr dqA dqB a b x8 [x0, x1] ⊢
            scalarMulPreFn aPtr bPtr sretPtr dqA dqB a b x8 [x0, x1]
          sep_cancel
        · intro rets
          change matchGprList 0 rets (fun _ => scalarMulPostFn aPtr bPtr sretPtr dqA dqB a b x8 [x0, x1]) ⊢
            matchGprList 0 rets (fun _ => scalarMulPostFn aPtr bPtr sretPtr dqA dqB a b x8 [x0, x1])
          exact Entails.rfl)
    (hEntryCc := by decide +kernel)
    (hSig := rfl)
    (hStack := Nat.le_refl 512)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOkSret]; decide +kernel)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOkSret]; decide +kernel)

/-- Symbol-addressed `<Scalar as Mul>::mul` contract (`0-sorry` wrapper). -/
theorem scalar_val_mul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarValMulSym)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_val_mul]
  exact scalar_val_mul_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul
