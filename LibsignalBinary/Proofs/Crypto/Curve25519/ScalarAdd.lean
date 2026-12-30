/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import ProofLib.Arm64.V5
import GeneratedLean.VDec.C25519V5ScalarRefAddDecomp
import GeneratedLean.VDec.C25519V5ScalarValAddDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq

/-!
# Verification of `<&Scalar as Add>::add` & `<Scalar as Add>::add` (`ScalarAdd`)

Defines `scalarRefAddSym`, `scalarValAddSym`, `ScalarAddPlacement`, `ScalarAddLoadedCtx`,
the AAPCS64 `x8`-sret specification `scalarAddSpec` (`x0 = aPtr`, `x1 = bPtr`, `x8 = sretPtr`,
`stackNeed := 128`, computing `natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL)`),
and proves `AbiCallOk` contracts for both `<&Scalar as Add>::add` (`204` instructions:
32-byte unpacking of `a` & `b`, 5-limb carry-propagated addition `u = a + b`,
constant-time conditional subtraction `u - edOrderL` via `subtle::black_box::<u8>`, and
13-constant AdvSIMD `ushl` + `uzp1` byte packing) and `<Scalar as Add>::add` (`1`-instruction
tail-jump wrapper), using ProofLib V5 (`MidProg`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails MachineRegs SepProp SepPersistent emp
  ptsTo ptsToU128 ptsToUninit
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open ProofLib.V4 (AllocaId BlockId SymId Val wpBlockTerm)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee aapcs64GprVals abiCallOk_of_midFn_ext_sret_first
  abiCallOk_of_wpProgCall_sret_first arm64ProgLinked_midFn_ext
)
open GeneratedLean.VDec.C25519V5ScalarRefAddDecomp (
  c25519ScalarRefAdd_cc c25519ScalarRefAdd_ccTable c25519ScalarRefAdd_hints
  c25519ScalarRefAdd_l2 c25519ScalarRefAdd_lowerSoundWith
)
open GeneratedLean.VDec.C25519V5ScalarValAddDecomp (
  c25519ScalarValAdd_ccTable c25519ScalarValAdd_hints
  c25519ScalarValAdd_l2 c25519ScalarValAdd_lowerSoundWith
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 mask52 scalar52Val uxtb_uxtb_eq condSubL_spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  roData_u128_ent dup2d_append_zero zext128_eq_append ins2d_1_append
  ushl2d_sym_4_0 ushl2d_sym_0_44 ushl2d_sym_16_8 ushl2d_sym_36_28 ushl2d_sym_20_12
  ushl2d_sym_24_16 ushl2d_sym_8_0 ushl2d_sym_40_32 ushl2d_sym_0_40 ushl2d_sym_32_24
  ushl2d_sym_28_20 ushl2d_sym_12_4 ushl2d_sym_44_36
  scalar52PackedList wide_uzp1_trees_eq_packedList scalar52PackedList_unmasked_eq_natToLeBytes32
  exists_u64x4_of_len32 wideLoW64 wideLoW64_zero_bounded leBytesToNat_leBytes64_x4_eq
  scalar52_add_limbs_spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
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

/-! ## 2. AAPCS64 Specification (`scalarAddSpec`) -/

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

#derive_abi_frames scalarAddSpec

/-! ## 3. Private V5 Linking, `.rodata.cst16`, & Helper Lemmas -/

private def scalarAddDataSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 1  => pl.atomAddr cst16_off6e0Atom.id
  | 2  => pl.atomAddr cst16_off6f0Atom.id
  | 3  => pl.atomAddr cst16_off700Atom.id
  | 4  => pl.atomAddr cst16_off710Atom.id
  | 5  => pl.atomAddr cst16_off720Atom.id
  | 6  => pl.atomAddr cst16_off730Atom.id
  | 7  => pl.atomAddr cst16_off740Atom.id
  | 8  => pl.atomAddr cst16_off770Atom.id
  | 9  => pl.atomAddr cst16_off760Atom.id
  | 10 => pl.atomAddr cst16_off750Atom.id
  | 11 => pl.atomAddr cst16_off780Atom.id
  | 12 => pl.atomAddr cst16_off7a0Atom.id
  | 13 => pl.atomAddr cst16_off790Atom.id
  | _  => 0#64

private def cst16PtsTo1 (addr : SymId → BitVec 64) : SepProp :=
  ptsToU128 (addr 1) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (addr 2) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (addr 3) .discarded 0x0000000000000000ffffffffffffffd4#128

private def cst16PtsTo2 (addr : SymId → BitVec 64) : SepProp :=
  ptsToU128 (addr 4) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (addr 5) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (addr 6) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (addr 7) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (addr 10) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (addr 9) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (addr 8) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (addr 11) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (addr 13) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (addr 12) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem ro_u128_drop {pl : LinkPlacement} (atom : AtomSep.ObjLink.ObjDataAtom)
    (val : BitVec 128) (hnorel : atom.relocs = [] := by decide +kernel)
    (hlen : atom.bytes.length = atom.size := by decide +kernel)
    (haln : Nat.max atom.align 1 = 16 := by decide +kernel)
    (hsz : atom.size = 16 := by decide +kernel)
    (hb : atom.bytes = Arm64.leBytes128 val := by decide +kernel) :
    RODataAtomLoaded atom pl ⊢ ptsToU128 (pl.atomAddr atom.id) .discarded val :=
  Entails.trans (roData_u128_ent atom val hnorel hlen haln hsz hb)
    (AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl)

private theorem add_ro_ptsTo (pl : LinkPlacement) (addr : SymId → BitVec 64)
    (haddr : ∀ s, 1 ≤ s → s ≤ 13 → addr s = scalarAddDataSymAddr pl s) :
    ScalarAddLoadedCtx pl ⊢ cst16PtsTo1 addr ∗ cst16PtsTo2 addr := by
  have hall :=
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off6e0Atom 0xfffffffffffffffc0000000000000000#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off6f0Atom 0xfffffffffffffff0fffffffffffffff8#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off700Atom 0x0000000000000000ffffffffffffffd4#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off710Atom 0xffffffffffffffdcffffffffffffffe4#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off720Atom 0xffffffffffffffecfffffffffffffff4#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off730Atom 0xffffffffffffffe8fffffffffffffff0#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off740Atom 0xfffffffffffffff80000000000000000#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off750Atom 0xffffffffffffffd8ffffffffffffffe0#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off760Atom 0x0000000000000000ffffffffffffffd8#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off770Atom 0xffffffffffffffe0ffffffffffffffe8#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off780Atom 0xffffffffffffffe4ffffffffffffffec#128) <|
    AtomSep.sepConj_mono (ro_u128_drop (pl := pl) cst16_off790Atom 0xfffffffffffffff4fffffffffffffffc#128) <|
    ro_u128_drop (pl := pl) cst16_off7a0Atom 0xffffffffffffffd4ffffffffffffffdc#128
  refine Entails.trans (by unfold ScalarAddLoadedCtx; sep_cancel) (Entails.trans hall ?_)
  unfold cst16PtsTo1 cst16PtsTo2
  have h (s : SymId) (h1 : 1 ≤ s := by decide +kernel) (h2 : s ≤ 13 := by decide +kernel) := haddr s h1 h2
  rw [h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13]
  dsimp only [scalarAddDataSymAddr]; sep_perm

private theorem single_veneer_loaded {pl : LinkPlacement} (atom : CodeAtom) (off : Nat)
    (hven : pl.veneerAt atom.id off = none)
    (honly : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = off := by decide +kernel) :
    ScalarAddLoadedCtx pl ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel : ScalarAddLoadedCtx pl ⊢ emp)
    (atomVeneersLoaded_of_relocs fun r hr hkind => by rw [honly r hr hkind]; exact hven)

private def scalarAddPreFn (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun sret xs =>
    ⌜xs = [aPtr, bPtr] ∧ sret = sretPtr ∧
      a.length = 32 ∧ b.length = 32 ∧
      leBytesToNat a < edOrderL ∧ leBytesToNat b < edOrderL ∧
      aPtr.toNat + 32 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗ ptsToUninit sretPtr 32

private def scalarAddPostFn (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗
    ptsTo sretPtr .full (natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL))

private def bbPreFn : List (BitVec 64) → SepProp := fun _ => emp

private def bbPostFn : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun xs rs =>
    match xs, rs with
    | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝
    | _, _ => ⌜False⌝

private theorem scalarAdd_pre_to_fn {aPtr bPtr sretPtr : BitVec 64} {dqA dqB : Dfrac}
    {a b : List (BitVec 8)} (rb : MachineRegs) :
    (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b).pre rb ⊢
      scalarAddPreFn aPtr bPtr sretPtr dqA dqB a b rb.x8 (aapcs64GprVals 2 rb) := by
  dsimp only [scalarAddSpec, scalarAddPreFn, aapcs64GprVals]
  refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h8, rest⟩ => ?_
  exact AtomSep.pure_sepConj_intro_left ⟨by simp [h0, h1], h8, rest⟩ Entails.rfl

private theorem scalarAdd_fn_to_pre {aPtr bPtr sretPtr : BitVec 64} {dqA dqB : Dfrac}
    {a b : List (BitVec 8)} (rb : MachineRegs) :
    scalarAddPreFn aPtr bPtr sretPtr dqA dqB a b rb.x8 (aapcs64GprVals 2 rb) ⊢
      (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b).pre rb := by
  dsimp only [scalarAddSpec, scalarAddPreFn, aapcs64GprVals]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, h8, rest⟩ => ?_
  injection hxs with h0 htl; injection htl with h1 _
  exact AtomSep.pure_sepConj_intro_left ⟨h0, h1, h8, rest⟩ Entails.rfl

/-! ## 4. Block-Modular V5 Proofs for `c25519ScalarRefAdd_l2` -/

private theorem ins2d_1_v5_mask (a1 a0 x : BitVec 64) :
    (((a1 ++ a0 : BitVec 128) &&& ~~~(18446744073709551615#128 <<< 64)) |||
      (((0#64 ++ x : BitVec 128) &&& 18446744073709551615#128) <<< 64)) = x ++ a0 := by
  change (((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128) |||
    (((0#64 ++ x : BitVec 128) &&& 0xffffffffffffffff#128) <<< 64)) = x ++ a0
  exact ins2d_1_append a1 a0 x

private theorem ushl2d_v5_q : ((1000 - 512) / 256 == 1) = true := rfl
private theorem ushl2d_v5_u : ((1000 - 512) / 128 % 2 == 1) = true := rfl
private theorem ushl2d_v5_es : (8 <<< (BitVec.ofNat 2 ((1000 - 512) / 32 % 4)).toNat) = 64 := rfl
private theorem ushl2d_v5_mask : (1#128 <<< 64 - 1#128) = 18446744073709551615#128 := rfl

private theorem sub_14def9_eq (x : BitVec 64) :
    x - 1367801#64 = x + 0xffffffffffeb2107#64 := by
  bv_solve

private theorem ushl2d_have_eq (vn vm : BitVec 128) :
    AsmCore.zipSimdLanes true 64 vn vm
      (fun a b =>
        have shByte := BitVec.truncate 8 b
        have shInt := shByte.toInt
        if 0 ≤ shInt then
          have amt := shInt.toNat
          if 64 ≤ amt then 0#128 else a <<< amt &&& 18446744073709551615#128
        else
          have amt := (-shInt).toNat
          if 64 ≤ amt then 0#128 else a >>> amt) =
    AsmCore.zipSimdLanes true 64 vn vm ScalarPackBase.symUshlOp := rfl

private abbrev le64x4 (w0 w1 w2 w3 : BitVec 64) : List (BitVec 8) :=
  Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))

private theorem v5Unpack32_l0 (bs : List (BitVec 8)) {w0 w1 w2 w3 : BitVec 64}
    (hbs : bs = le64x4 w0 w1 w2 w3) (hlen : bs.length = 32) :
    (((BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 0) |||
        BitVec.zeroExtend 64 (bs[4]'(by omega)) <<< 32) |||
        BitVec.zeroExtend 64 (bs[5]'(by omega)) <<< 40) |||
        BitVec.zeroExtend 64 (bs[6]'(by omega)) <<< 48) &&& 4503599627370495#64 =
      (wideLoW64 w0 w1 w2 w3 0#64).l0 := by
  subst hbs
  simp only [le64x4, wideLoW64, Arm64.leBytes64, AsmCore.word32OfBytesLE, List.cons_append,
    List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, Option.getD]
  bv_bits

private theorem v5Unpack32_l1 (bs : List (BitVec 8)) {w0 w1 w2 w3 : BitVec 64}
    (hbs : bs = le64x4 w0 w1 w2 w3) (hlen : bs.length = 32) :
    (((((BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 0) |||
        BitVec.zeroExtend 64 (bs[4]'(by omega)) <<< 32) |||
        BitVec.zeroExtend 64 (bs[5]'(by omega)) <<< 40) |||
        BitVec.zeroExtend 64 (bs[6]'(by omega)) <<< 48) |||
        BitVec.zeroExtend 64 (bs[7]'(by omega)) <<< 56) >>> 52) |||
      ((BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 8) |||
        BitVec.zeroExtend 64 (bs[12]'(by omega)) <<< 32) <<< 12) =
      (wideLoW64 w0 w1 w2 w3 0#64).l1 := by
  subst hbs
  simp only [le64x4, wideLoW64, Arm64.leBytes64, AsmCore.word32OfBytesLE, List.cons_append,
    List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, Option.getD]
  bv_bits

private theorem v5Unpack32_l2 (bs : List (BitVec 8)) {w0 w1 w2 w3 : BitVec 64}
    (hbs : bs = le64x4 w0 w1 w2 w3) (hlen : bs.length = 32) :
    (((((BitVec.zeroExtend 64 (bs[13]'(by omega)) <<< 40) |||
        BitVec.zeroExtend 64 (bs[14]'(by omega)) <<< 48) |||
        BitVec.zeroExtend 64 (bs[15]'(by omega)) <<< 56) >>> 40) |||
        BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 16) <<< 24) &&& 4503599627370495#64 =
      (wideLoW64 w0 w1 w2 w3 0#64).l2 := by
  subst hbs
  simp only [le64x4, wideLoW64, Arm64.leBytes64, AsmCore.word32OfBytesLE, List.cons_append,
    List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, Option.getD]
  bv_bits

private theorem v5Unpack32_l3 (bs : List (BitVec 8)) {w0 w1 w2 w3 : BitVec 64}
    (hbs : bs = le64x4 w0 w1 w2 w3) :
    (((BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 16) |||
        BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 20) <<< 32) >>> 28) |||
        BitVec.zeroExtend 64 (AsmCore.word16OfBytesLE bs 24) <<< 36) =
      (wideLoW64 w0 w1 w2 w3 0#64).l3 := by
  subst hbs
  simp only [le64x4, wideLoW64, Arm64.leBytes64, AsmCore.word32OfBytesLE, AsmCore.word16OfBytesLE,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  bv_bits

private theorem v5Unpack32_l4 (bs : List (BitVec 8)) {w0 w1 w2 w3 : BitVec 64}
    (hbs : bs = le64x4 w0 w1 w2 w3) (hlen : bs.length = 32) :
    ((BitVec.zeroExtend 64 (AsmCore.word32OfBytesLE bs 26) |||
        BitVec.zeroExtend 64 (bs[30]'(by omega)) <<< 32) |||
        BitVec.zeroExtend 64 (bs[31]'(by omega)) <<< 40) =
      (wideLoW64 w0 w1 w2 w3 0#64).l4 := by
  subst hbs
  simp only [le64x4, wideLoW64, Arm64.leBytes64, AsmCore.word32OfBytesLE, List.cons_append,
    List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, Option.getD]
  bv_bits

private abbrev wpRefBlk (P : MidProg) (ext : ProofLib.Arm64.V4.Arm64EnvCtx)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (Q : SepProp) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext { tlsBase := 0#64 }
      (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } c25519ScalarRefAdd_l2 ab
    (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ => Q)
    (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ => Q)
    (fun o _ => onExit o) blkId args

private theorem wpRefBlk_mono {P : MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {Q1 Q2 : SepProp} {blkId : BlockId} {args : List Val} (hQ : Q1 ⊢ Q2) :
    wpRefBlk P ext onExit ab Q1 blkId args ⊢ wpRefBlk P ext onExit ab Q2 blkId args := by
  refine ProofLib.Arm64.V5.wpBlockTerm_mono_sep ?_ ?_ <;>
    (intro rets; cases rets with
    | nil => exact hQ
    | cons _ _ => exact Entails.rfl)

/-- Blocks 2–3 of `c25519ScalarRefAdd_l2`: finish `s2, s3, s4`, pack via 13-constant AdvSIMD
`ushl.2d` + `uzp1.{4s,8h,16b}`, store 32 bytes to `sretPtr`, and return. -/
private theorem ref_add_pack {P : MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr mask s0 s1 d2m d3m d4 : BitVec 64} {F : SepProp} :
    let s2 := (d2m + (mask &&& 1367801#64)) + (s1 >>> 52)
    let s3 := d3m + (s2 >>> 52)
    let s4 := (d4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
    (ptsToUninit sretPtr 32 ∗ cst16PtsTo2 ext.symAddr ∗ F) ⊢
      wpRefBlk P ext onExit ab
        (ptsTo sretPtr .full (scalar52PackedList ⟨s0, s1, s2, s3, s4⟩) ∗ cst16PtsTo2 ext.symAddr ∗ F) 2
        [.int .w64 mask, .int .w64 s0, .int .w64 s1, .int .w64 (s0 >>> 48 &&& 15#64),
         .int .w64 57081#64, .int .w64 sretPtr, .int .w64 d4, .int .w64 d3m, .int .w64 d2m,
         .v128 0xfffffffffffffffc0000000000000000#128,
         .v128 0xfffffffffffffff0fffffffffffffff8#128,
         .v128 0x0000000000000000ffffffffffffffd4#128] := by
  intro s2 s3 s4
  unfold cst16PtsTo2
  prog_enter
  prog_steps_block 150
  simp only [ushl2d_v5_q, ushl2d_v5_u, ushl2d_v5_es, ushl2d_v5_mask, Bool.true_or, ↓reduceIte,
    ge_iff_le]
  simp only [zext128_eq_append, dup2d_append_zero, ins2d_1_v5_mask, ushl2d_have_eq,
    ushl2d_sym_4_0, ushl2d_sym_0_44, ushl2d_sym_16_8, ushl2d_sym_36_28, ushl2d_sym_20_12,
    ushl2d_sym_24_16, ushl2d_sym_8_0, ushl2d_sym_40_32, ushl2d_sym_0_40, ushl2d_sym_32_24,
    ushl2d_sym_28_20, ushl2d_sym_12_4, ushl2d_sym_44_36,
    AtomSep.evalSimdPermuteVal_uzp1_4s]
  rw [AtomSep.ptsToUninit_add (m := 16) (n := 16) (by decide +kernel)]
  prog_enter
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE]
  simp only [AtomSep.evalSimdPermuteVal_uzp1_16b, AtomSep.evalSimdPermuteVal_uzp1_8h]
  have hlen16 : ∀ v, (Arm64.leBytes128 v).length = 16 := fun _ => by
    simp only [AsmCore.leBytes128, List.length_append, ProofLib.Core.V5.leBytes64_len]
  rw [← wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4,
    AtomSep.ptsTo_append (by rw [hlen16, hlen16]; omega), hlen16]
  sep_perm

/-! ## 5. Contracts -/

/-- Atom-addressed `AbiCallOk` contract for `<&Scalar as Add>::add`. -/
theorem scalar_ref_add_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarRefAddAtom.id)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hc_add : ScalarAddLoadedCtx pl ⊢ CodeAtomLoaded scalarRefAddAtom pl := by unfold ScalarAddLoadedCtx; sep_cancel
  have hc_bb : ScalarAddLoadedCtx pl ⊢
      CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl := by
    unfold ScalarAddLoadedCtx; sep_cancel
  have hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym)
      (ScalarAddLoadedCtx pl) subtleBlackBoxU8Spec := by
    rw [_hpl.sym_black_box]
    exact AbiCallOk.mono_ctx hc_bb (subtle_black_box_u8_atom_ok onExit pl)
  let callees : List (Arm64ExtCallee onExit (ScalarAddLoadedCtx pl) c25519ScalarRefAdd_ccTable .sysv) := [
    Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr subtleBlackBoxU8Sym)
      bbPreFn bbPostFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hbb_ok (by decide +kernel)
  ]
  let ext := Arm64ExtCallee.envCtxOf 14 (pl.atomAddr scalarRefAddAtom.id) callees (scalarAddDataSymAddr pl)
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 14) (entryCcId := 0) (entryAddr := pl.atomAddr scalarRefAddAtom.id)
    (entryStack := 80) (cc := c25519ScalarRefAdd_cc) (fn := c25519ScalarRefAdd_l2)
    (callees := callees) (extraSymAddr := scalarAddDataSymAddr pl)
    (hEntryCc := by decide +kernel)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hLower := fun envCtx hSa _ hCc hEnvCalls =>
      c25519ScalarRefAdd_lowerSoundWith onExit pl (ScalarAddLoadedCtx pl) envCtx 16
        (fun d => Arm64ExtCallee.stackOf 14 80 callees d.sym) hc_add
        (single_veneer_loaded scalarRefAddAtom 0x01a0 _hpl.ven_ref_add)
        (fun d hd => by
          simp only [c25519ScalarRefAdd_hints, List.mem_singleton] at hd; subst hd
          simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, subtleBlackBoxU8Spec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          simp only [c25519ScalarRefAdd_hints, List.mem_singleton] at hd; subst hd
          exact ⟨rfl, rfl, by
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, subtleBlackBoxU8Sym]⟩)
        (fun d hd => by
          rw [hSa]
          simp only [c25519ScalarRefAdd_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, scalarAddDataSymAddr,
              cst16_off6e0Atom, cst16_off6f0Atom, cst16_off700Atom, cst16_off710Atom, cst16_off720Atom,
              cst16_off730Atom, cst16_off740Atom, cst16_off750Atom, cst16_off760Atom, cst16_off770Atom,
              cst16_off780Atom, cst16_off790Atom, cst16_off7a0Atom]))
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 14) (ccId := 0)
    (cc := c25519ScalarRefAdd_cc) (nArgs := 2) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
    (by simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, scalarAddSpec])
    (scalarAddPreFn aPtr bPtr sretPtr dqA dqB a b)
    (scalarAddPostFn aPtr bPtr sretPtr dqA dqB a b)
    scalarAdd_pre_to_fn (fun _ _ => Entails.rfl)
    (fun sret xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
          dsimp only [scalarAddPreFn, scalarAddPostFn]
          refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
          refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, hsret, ha_len, hb_len, haL, hbL, ha_bnd, hb_bnd, hsret_bnd⟩ => ?_
          injection hxs with hx0 htl; injection htl with hx1 _; subst hx0 hx1 hsret
          have hro := add_ro_ptsTo pl ext.symAddr (fun s hs1 hs2 => by
            have h0 : s ≠ 0 := by intro h; subst h; exact absurd hs1 (by decide +kernel)
            have h14 : s ≠ 14 := by intro h; subst h; exact absurd hs2 (by decide +kernel)
            simp [ext, callees, Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf,
              Arm64ExtCallee.ofAbiCallOk, h0, h14])
          refine Entails.trans (AtomSep.sepConj_mono Entails.rfl hro) ?_
          prog_inline; intro ab _
          prog_enter
          prog_steps_block 220
          simp only [ProofLib.Core.V5.val_decodeLE_w16_slice, ProofLib.Core.V5.val_decodeLE_w32_slice,
            ProofLib.Core.V5.evalCorePureOp_zext, ProofLib.Core.V5.evalCorePureOp_bin_add,
            ProofLib.Core.V5.evalCorePureOp_bin_and, ProofLib.Core.V5.evalCorePureOp_bin_or,
            ProofLib.Core.V5.evalCorePureOp_bin_shl, ProofLib.Core.V5.evalCorePureOp_bin_lshr]
          dsimp only [ProofLib.V4.W.bits]
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          obtain ⟨a0, a1, a2, a3, ha_eq⟩ := exists_u64x4_of_len32 ha_len
          obtain ⟨b0, b1, b2, b3, hb_eq⟩ := exists_u64x4_of_len32 hb_len
          let sa := wideLoW64 a0 a1 a2 a3 0#64
          let sb := wideLoW64 b0 b1 b2 b3 0#64
          let t0 := sb.l0 + sa.l0
          let t1 := (sa.l1 + (t0 >>> 52)) + sb.l1
          let t2 := (sa.l2 + (t1 >>> 52)) + sb.l2
          let t3 := (sa.l3 + (t2 >>> 52)) + sb.l3
          let t4 := (sa.l4 + sb.l4) + (t3 >>> 52)
          obtain ⟨hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, ht4_mask⟩ := scalar52_add_limbs_spec
            (wideLoW64_zero_bounded a0 a1 a2 a3) (wideLoW64_zero_bounded b0 b1 b2 b3)
            (by rw [← leBytesToNat_leBytes64_x4_eq, ← ha_eq]; exact haL)
            (by rw [← leBytesToNat_leBytes64_x4_eq, ← hb_eq]; exact hbL)
            (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (BitVec.add_comm _ _)
            (by dsimp only [t1]; rw [BitVec.add_assoc, BitVec.add_comm _ sb.l1, ← BitVec.add_assoc])
            (by dsimp only [t2]; rw [BitVec.add_assoc, BitVec.add_comm _ sb.l2, ← BitVec.add_assoc])
            (by dsimp only [t3]; rw [BitVec.add_assoc, BitVec.add_comm _ sb.l3, ← BitVec.add_assoc]) rfl
          let u : Scalar52 := ⟨t0 &&& mask52, t1 &&& mask52, t2 &&& mask52, t3 &&& mask52, t4 &&& mask52⟩
          let d0 := u.l0 + 0xfffd9ce5a30a2c13#64
          let d1 := (u.l1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
          let d2 := (u.l2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64
          let d3 := u.l3 + d2.sshiftRight 63
          let d4 := (t4 + d3.sshiftRight 63) + 0xfffff00000000000#64
          let d : Scalar52 := ⟨d0, d1, d2, d3, d4⟩
          let mask := 0#64 - (((d4 >>> 63).truncate 8).zeroExtend 64)
          let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d0 &&& mask52)
          let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d1 &&& mask52)) + (s0 >>> 52)
          let s2 := ((d2 &&& mask52) + (mask &&& 1367801#64)) + (s1 >>> 52)
          let s3 := (d3 &&& mask52) + (s2 >>> 52)
          let s4 := (d4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
          let out : Scalar52 := ⟨s0 &&& mask52, s1 &&& mask52, s2 &&& mask52, s3 &&& mask52, s4 &&& mask52⟩
          obtain ⟨hcan, hout_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
            hu0 hu1 hu2 hu3 hu4 hu_lt rfl rfl rfl rfl (by dsimp only [d, d4, u]; rw [ht4_mask])
            rfl rfl rfl rfl rfl (BitVec.add_comm _ _)
            (by dsimp only [s1]; rw [BitVec.add_assoc, BitVec.add_comm _ (s0 >>> 52), ← BitVec.add_assoc]; rfl)
            rfl rfl rfl (out := out) rfl
          have hpack : scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ =
              natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL) := by
            have hp : scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (scalar52Val out) :=
              scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4
            rw [hp, hout_mod, hu_val, ha_eq, hb_eq,
              ← leBytesToNat_leBytes64_x4_eq a0 a1 a2 a3, ← leBytesToNat_leBytes64_x4_eq b0 b1 b2 b3]
          rw [v5Unpack32_l0 a ha_eq ha_len, v5Unpack32_l0 b hb_eq hb_len,
            v5Unpack32_l1 a ha_eq ha_len, v5Unpack32_l1 b hb_eq hb_len,
            v5Unpack32_l2 a ha_eq ha_len, v5Unpack32_l3 a ha_eq]
          have hNone0 : (Arm64ExtCallee.progOf 14 0 c25519ScalarRefAdd_l2
              (ProofLib.Arm64.V4.FrameChunksAbLayout c25519ScalarRefAdd_hints.frameSize
                c25519ScalarRefAdd_hints.chunks)).fns 0 = none := by decide +kernel
          have hExt0 : ext.calls 0 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 bbPreFn bbPostFn) :=
            Or.inl ⟨rfl, rfl, rfl⟩
          prog_enter
          prog_steps_block 110
          prog_ext_call! hExt0 => bb
          unfold cst16PtsTo1
          prog_steps_block 80
          refine AtomSep.pure_sepConj_elim_left fun hbb => ?_
          simp only [ProofLib.Core.V5.val_decodeLE_w16_slice, ↓reduceDIte, sub_14def9_eq] at hbb ⊢
          dsimp only [ProofLib.V4.W.bits] at hbb ⊢
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hbb ⊢
          rw [v5Unpack32_l4 a ha_eq ha_len, v5Unpack32_l2 b hb_eq hb_len,
            v5Unpack32_l3 b hb_eq, v5Unpack32_l4 b hb_eq hb_len] at hbb ⊢
          rw [hbb, uxtb_uxtb_eq, ← hpack]
          refine Entails.trans (by unfold cst16PtsTo1; sep_perm : _ ⊢
            ptsToUninit sret 32 ∗ cst16PtsTo2 ext.symAddr ∗
              (ptsTo x0 dqA a ∗ ptsTo x1 dqB b ∗ cst16PtsTo1 ext.symAddr)) ?_
          exact Entails.trans ref_add_pack (wpRefBlk_mono (by
            dsimp only [s0, s1, s2, s3, s4, mask, d, d0, d1, d2, d3, d4, u, t0, t1, t2, t3, t4, sa, sb]
            sep_cancel)))
    (by simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk]; rfl)
    (by omega)
  simpa [callees, Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf,
    Arm64ExtCallee.ofAbiCallOk] using hRes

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
  have hc_val : ScalarAddLoadedCtx pl ⊢ CodeAtomLoaded scalarValAddAtom pl := by
    unfold ScalarAddLoadedCtx; sep_cancel
  let preFn := scalarAddPreFn aPtr bPtr sretPtr dqA dqB a b
  let postFn := scalarAddPostFn aPtr bPtr sretPtr dqA dqB a b
  refine abiCallOk_of_midFn_ext_sret_first (ccTable := c25519ScalarValAdd_ccTable)
    1 0 2 c25519ScalarValAdd_l2
    [Arm64ExtCallee.ofAbiCallOkSret 0 1 2 (pl.symAddr scalarRefAddSym) preFn postFn
      scalarAdd_fn_to_pre (fun _ _ => Entails.rfl)
      (scalar_ref_add_sym_ok hpl aPtr bPtr sretPtr dqA dqB a b) (by decide +kernel)]
    128 preFn postFn scalarAdd_pre_to_fn (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      c25519ScalarValAdd_lowerSoundWith onExit pl (ScalarAddLoadedCtx pl) envCtx 128
        (fun d => Arm64ExtCallee.stackOf 1 128 _ d.sym) hc_val
        (single_veneer_loaded scalarValAddAtom 0x0000 hpl.ven_val_add)
        (fun d hd => by
          simp only [c25519ScalarValAdd_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOkSret, scalarAddSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          simp only [c25519ScalarValAdd_hints, List.mem_singleton] at hd; subst hd
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOkSret, scalarRefAddSym]⟩))
    (fun sret xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
          prog_inline; intro ab _; prog_enter; prog_term
          refine ProofLib.Arm64.V5.arm64WpProgTerm_tailCall_ext
            (F := ScalarAddLoadedCtx pl) (by decide +kernel) (Or.inl ⟨rfl, rfl, rfl⟩)
            (by change _ ⊢ preFn sret [x0, x1] ∗ _; sep_perm) fun rets => ?_
          cases rets with
          | nil => change (postFn sret [x0, x1] ∗ _) ⊢ postFn sret [x0, x1]; sep_cancel
          | cons _ _ => change (⌜False⌝ ∗ _) ⊢ _; exact AtomSep.pure_sepConj_elim_left False.elim)
    (by decide +kernel) rfl (by dsimp only [scalarAddSpec]; omega)
    (by dsimp only [List.map, Arm64ExtCallee.ofAbiCallOkSret]; decide +kernel)
    (by dsimp only [List.map, Arm64ExtCallee.ofAbiCallOkSret]; decide +kernel)

/-- Symbol-addressed `<Scalar as Add>::add` contract (`0-sorry` wrapper). -/
theorem scalar_val_add_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarValAddSym)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_val_add]
  exact scalar_val_add_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd
