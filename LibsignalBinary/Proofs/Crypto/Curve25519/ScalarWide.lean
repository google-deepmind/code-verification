/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import ProofLib.Arm64.V5
import GeneratedLean.VDec.C25519V5ScalarFromBytesWideDecomp

/-!
# Verification of `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide` (`ScalarWide`)

Proves `0-sorry` `AbiCallOk` specifications (`scalar_from_bytes_mod_order_wide_atom_ok`,
`scalar_from_bytes_mod_order_wide_sym_ok`, and `scalar_from_bytes_mod_order_wide_sym_stack_ok`)
for the 284-instruction wide 512-bit modular reduction
`<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide` via ProofLib V5 (`MidProg`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_right pure_sepConj_intro_left ptsTo_uninit_of_full ptsToUninit_add bupd_sepConj)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open ProofLib.V4 (SymId Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_sret_first matchGprList)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (Scalar52 pow2_260 rInvModL rInvModL_spec
  pow2_260_mod_L pow2_520_mod_L scalar52Val scalar52Bytes scalar52PtsTo
  ptsTo_scalar52Bytes_eq Scalar52Limbs52 Scalar52Canonical scalar52RR scalar52RModL
  scalar52RR_canonical scalar52RModL_canonical mul_lt_pow2_260_edOrderL_of_canonical_right
  uxtb_uxtb_eq condSubL_spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont (scalar52MontgomeryMulSpec
  scalar52_montgomery_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (ro_u128 ro_s52
  exists_u64x8_of_len64 wideLoW64 wideHiW64 wideLoW64_limbs52 wideHiW64_bounded
  leBytesToNat_leBytes64_x8_eq wide_uzp1_trees_eq_packedList
  scalar52PackedList scalar52PackedList_unmasked_eq_natToLeBytes32 scalar52_add_limbs_spec
  dup2d_eq_append zext128_eq_append dup2d_append_zero ins2d_1_append
  ushl2d_sym_4_0 ushl2d_sym_0_44 ushl2d_sym_16_8 ushl2d_sym_36_28 ushl2d_sym_20_12
  ushl2d_sym_24_16 ushl2d_sym_8_0 ushl2d_sym_40_32 ushl2d_sym_0_40 ushl2d_sym_32_24
  ushl2d_sym_28_20 ushl2d_sym_12_4 ushl2d_sym_44_36)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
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
open GeneratedLean.VDec.C25519V5ScalarFromBytesWideDecomp (
  c25519ScalarFromBytesWide_cc c25519ScalarFromBytesWide_ccTable
  c25519ScalarFromBytesWide_hints c25519ScalarFromBytesWide_l2
  c25519ScalarFromBytesWide_lowerSoundWith)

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

/-! ## 2. Local `.rodata`, Alloca Framing, & Wide-Reduction Helpers -/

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

private def wideSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom.id
  | 1  => pl.atomAddr rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id
  | 2  => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom.id
  | 3  => pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek"
  | 4  => pl.atomAddr curve25519_dalek_cst16_off0Atom.id
  | 5  => pl.atomAddr curve25519_dalek_cst16_off10Atom.id
  | 6  => pl.atomAddr curve25519_dalek_cst16_off20Atom.id
  | 7  => pl.atomAddr curve25519_dalek_cst16_off30Atom.id
  | 8  => pl.atomAddr curve25519_dalek_cst16_off40Atom.id
  | 9  => pl.atomAddr curve25519_dalek_cst16_off50Atom.id
  | 10 => pl.atomAddr curve25519_dalek_cst16_off60Atom.id
  | 11 => pl.atomAddr curve25519_dalek_cst16_off90Atom.id
  | 12 => pl.atomAddr curve25519_dalek_cst16_off80Atom.id
  | 13 => pl.atomAddr curve25519_dalek_cst16_off70Atom.id
  | 14 => pl.atomAddr curve25519_dalek_cst16_offa0Atom.id
  | 15 => pl.atomAddr curve25519_dalek_cst16_offc0Atom.id
  | 16 => pl.atomAddr curve25519_dalek_cst16_offb0Atom.id
  | 17 => pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id
  | _  => 0#64

private def wideStackOf : SymId → Nat
  | 1 => 256 | 3 => 16 | 17 => 448 | _ => 0

private structure MontMulArgs where
  outPtr : BitVec 64
  aPtr : BitVec 64
  bPtr : BitVec 64
  dqA : Dfrac
  dqB : Dfrac
  a : Scalar52
  b : Scalar52

private def montMulPre (m : MontMulArgs) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = m.outPtr ∧ x1 = m.aPtr ∧ x2 = m.bPtr ∧ Scalar52Limbs52 m.a ∧ Scalar52Limbs52 m.b ∧
        scalar52Val m.a * scalar52Val m.b < pow2_260 * edOrderL⌝ ∗
      ptsToUninit m.outPtr 40 ∗ ptsTo m.aPtr m.dqA (scalar52Bytes m.a) ∗ ptsTo m.bPtr m.dqB (scalar52Bytes m.b)
  | _ => ⌜False⌝

private def montMulPost (m : MontMulArgs) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    (sepExists fun out : Scalar52 =>
      ⌜Scalar52Canonical out ∧
        scalar52Val out = (scalar52Val m.a * scalar52Val m.b * rInvModL) % edOrderL ∧
        (scalar52Val out * pow2_260) % edOrderL = (scalar52Val m.a * scalar52Val m.b) % edOrderL⌝ ∗
      ptsTo m.outPtr .full (scalar52Bytes out)) ∗
    ptsTo m.aPtr m.dqA (scalar52Bytes m.a) ∗ ptsTo m.bPtr m.dqB (scalar52Bytes m.b)

private def blackBoxPre : List (BitVec 64) → SepProp := fun _ => emp
private def blackBoxPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝
  | _, _ => ⌜False⌝

private def wideExt (pl : LinkPlacement) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (wideSymAddr pl) c25519ScalarFromBytesWide_ccTable).withCallFam 1 1
      (fun m : MontMulArgs => mkV4GprSpec 1 3 0 (montMulPre m) (montMulPost m))).withCall 3 2
    (mkV4GprSpec 2 1 1 blackBoxPre blackBoxPost)

private def wideMidFn : MidFn :=
  { fn := c25519ScalarFromBytesWide_l2, cc := 0,
    abPred := FrameChunksAbLayout c25519ScalarFromBytesWide_hints.frameSize c25519ScalarFromBytesWide_hints.chunks }

private def wideProg : MidProg := MidProg.add MidProg.empty 17 wideMidFn

private def wideRoPtsTo (pl : LinkPlacement) : SepProp :=
  let sa := wideSymAddr pl
  ptsTo (sa 2) .discarded (scalar52Bytes scalar52RR) ∗
  ptsTo (sa 0) .discarded (scalar52Bytes scalar52RModL) ∗
  ptsToU128 (sa 4) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (sa 5) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (sa 6) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (sa 7) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (sa 8) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (sa 9) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (sa 10) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (sa 13) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (sa 12) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (sa 11) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (sa 14) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (sa 16) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (sa 15) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem scalarWideLoadedCtx_roPtsTo (pl : LinkPlacement) :
    ScalarWideLoadedCtx pl ⊢ wideRoPtsTo pl := by
  unfold ScalarWideLoadedCtx wideRoPtsTo; dsimp only [wideSymAddr]
  refine sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans ?_))
  refine sepConj_mono (ro_s52 _ _) (sepConj_mono (ro_s52 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (ro_u128 _ _))))))))))))))

private theorem wideAtom_veneersLoaded {pl : LinkPlacement} (hpl : ScalarWidePlacement pl) :
    emp ⊢ AtomVeneersLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl := by
  have hall : rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.relocs.all
      (fun r => !(r.kind == .call26 || r.kind == .jump26) ||
        r.offset == 0x1f0 || r.offset == 0x218 || r.offset == 0x2dc) = true := by
    decide +kernel
  refine atomVeneersLoaded_of_relocs fun r hmem hkind => ?_
  have hr := List.all_eq_true.mp hall r hmem
  have hcb : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hcb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with (h | h) | h <;> rw [h]
  · exact hpl.ven_wide_1f0
  · exact hpl.ven_wide_218
  · exact hpl.ven_wide_2dc

private theorem wideExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl) :
    Arm64ExtSound onExit ctx (wideExt pl) wideStackOf .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (wideSymAddr pl) c25519ScalarFromBytesWide_ccTable) wideStackOf .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := MontMulArgs)
    (sym := 1) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun m => scalar52MontgomeryMulSpec m.outPtr m.aPtr m.bPtr m.dqA m.dqB m.a m.b)
    (preFn := montMulPre) (postFn := montMulPost) h0 rfl (fun _ => Nat.le_refl 256)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun m => AbiCallOk.mono_ctx (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
      (scalar52_montgomery_mul_atom_ok onExit pl m.outPtr m.aPtr m.bPtr m.dqA m.dqB m.a m.b
        hpl.ven_mont_4a4 hpl.sym_black_box))
  refine arm64ExtSound_withCall_abiCallOk_gpr
    (sym := 3) (ccId := 2) (nArgs := 1) (nRets := 1) (abiSpec := subtleBlackBoxU8Spec)
    (preFn := blackBoxPre) (postFn := blackBoxPost) h1 rfl (Nat.le_refl 16)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  dsimp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, wideSymAddr]
  rw [hpl.sym_black_box]
  exact AbiCallOk.mono_ctx (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
    (subtle_black_box_u8_atom_ok onExit pl)

private theorem wideProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl) :
    Arm64ProgLinked onExit ctx wideProg (wideExt pl) wideStackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (wideExt_sound hpl hctx)) rfl ?_
  intro envCtx hSym hInd hCc hEnvCalls
  refine c25519ScalarFromBytesWide_lowerSoundWith onExit pl ctx envCtx 256
    (fun d => wideStackOf d.sym)
    (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
    ((by sep_cancel : ctx ⊢ emp).trans (wideAtom_veneersLoaded hpl))
    (by intro d hd; simp only [c25519ScalarFromBytesWide_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> decide +kernel)
    ?_ ?_ ?_
  · intro desc calleeCc sig spec hd hLk hSig hCall
    simp only [c25519ScalarFromBytesWide_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine ⟨rfl, ?_⟩
      rw [LinkPlacement.resolveTarget_atom_zero]
      exact hEnvCalls 1 1 calleeCc sig spec hLk hSig hCall
    · refine ⟨rfl, ?_⟩
      rw [LinkPlacement.resolveTarget_sym_zero]
      exact hEnvCalls 3 2 calleeCc sig spec hLk hSig hCall
  · intro desc hd
    simp only [c25519ScalarFromBytesWide_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      · simp only [hSym, wideExt, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
          Arm64EnvCtx.empty, wideSymAddr, LinkPlacement.resolveTarget_atom_zero]
        rfl
  · intro desc hd
    simp only [c25519ScalarFromBytesWide_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [hSym, wideExt, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
          Arm64EnvCtx.empty, wideSymAddr, LinkPlacement.resolveTarget_atom_zero,
          show (BitVec.ofInt 64 0) = 0#64 from rfl, BitVec.add_zero]
        rfl

private theorem ptsToU128_append64 (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 p dq (hi ++ lo) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := by
  dsimp only [ptsToU128, ptsToU64]
  rw [ProofLib.Core.V5.leBytes128_append64, AtomSep.ptsTo_append (by simp),
    show (Arm64.leBytes64 lo).length = 8 from rfl]

private theorem ptsTo_encode128_append64 (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsTo p dq (Val.encodeLE .w128 (.v128 (hi ++ lo))) =
      (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) :=
  ptsToU128_append64 p dq hi lo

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

private theorem ptsTo_s52_q128_uninit (p : BitVec 64) (v0 v1 : BitVec 128) (v2 : BitVec 64) :
    (ptsToU128 p .full v0 ∗ ptsToU128 (p + 16#64) .full v1 ∗ ptsToU64 (p + 32#64) .full v2) ⊢
      |==> ptsToUninit p 40 := by
  have hs : ptsToUninit p 40 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
    change ptsToUninit p (16 + (16 + 8)) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  have hu16 : ∀ (q : BitVec 64) (v : BitVec 128), ptsToU128 q .full v ⊢ |==> ptsToUninit q 16 := fun q v => by
    simpa [ptsToU128, show (Arm64.leBytes128 v).length = 16 from rfl] using ptsTo_uninit_of_full q (Arm64.leBytes128 v)
  have hu8 : ptsToU64 (p + 32#64) .full v2 ⊢ |==> ptsToUninit (p + 32#64) 8 := by
    simpa [ptsToU64, show (Arm64.leBytes64 v2).length = 8 from rfl] using ptsTo_uninit_of_full (p + 32#64) (Arm64.leBytes64 v2)
  rw [hs]
  exact (sepConj_mono (hu16 _ _) (sepConj_mono (hu16 _ _) hu8)).trans
    ((sepConj_mono_right _ (bupd_sepConj _ _)).trans (bupd_sepConj _ _))

private theorem decodeLE_w16_eq (xs : List (BitVec 8)) : Val.decodeLE .w16 xs = .int .w16 (Arm64.word16OfBytesLE xs 0) := rfl
private theorem decodeLE_w32_eq (xs : List (BitVec 8)) : Val.decodeLE .w32 xs = .int .w32 (Arm64.word32OfBytesLE xs 0) := rfl
private theorem encodeLE_w64_eq (x : BitVec 64) : Val.encodeLE .w64 (.int .w64 x) = Arm64.leBytes64 x := rfl
private theorem bvInsertBits_16_8 (dst src : BitVec 64) :
    ProofLib.V4.bvInsertBits 16 8 dst src = (dst &&& ~~~(0xff#64 <<< 16)) ||| ((src &&& 0xff#64) <<< 16) := rfl
private theorem bvInsertBits_40_8 (dst src : BitVec 64) :
    ProofLib.V4.bvInsertBits 40 8 dst src = (dst &&& ~~~(0xff#64 <<< 40)) ||| ((src &&& 0xff#64) <<< 40) := rfl

private theorem getElem_leBytes64_lt (w : BitVec 64) (rest : List (BitVec 8)) (k : Nat)
    (hk : k < 8) (h : k < (Arm64.leBytes64 w ++ rest).length) :
    (Arm64.leBytes64 w ++ rest)[k]'h = BitVec.extractLsb' (8 * k) 8 w := by
  rw [List.getElem_append_left (by simp [Arm64.leBytes64]; exact hk)]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem getElem_leBytes64_nil (w : BitVec 64) (k : Nat) (hk : k < 8) (h : k < (Arm64.leBytes64 w).length) :
    (Arm64.leBytes64 w)[k]'h = BitVec.extractLsb' (8 * k) 8 w := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem getElem_leBytes64_ge (w : BitVec 64) (rest : List (BitVec 8)) (k : Nat)
    (hk : 8 ≤ k) (h : k < (Arm64.leBytes64 w ++ rest).length) :
    (Arm64.leBytes64 w ++ rest)[k]'h = rest[k - 8]'(by simp [Arm64.leBytes64] at h; omega) := by
  rw [List.getElem_append_right (by simp [Arm64.leBytes64]; exact hk)]; rfl

private theorem take2_le64 (w : BitVec 64) (rest : List (BitVec 8)) :
    Arm64.word16OfBytesLE ((Arm64.leBytes64 w ++ rest).take 2) 0 = w.truncate 16 := by
  dsimp only [Arm64.leBytes64, List.cons_append, List.take, Arm64.word16OfBytesLE, List.getD]; bv_bits

private theorem take2_le64_nil (w : BitVec 64) :
    Arm64.word16OfBytesLE ((Arm64.leBytes64 w).take 2) 0 = w.truncate 16 := by simpa using take2_le64 w []

private theorem take4_le64 (w : BitVec 64) (rest : List (BitVec 8)) :
    Arm64.word32OfBytesLE ((Arm64.leBytes64 w ++ rest).take 4) 0 = w.truncate 32 := by
  dsimp only [Arm64.leBytes64, List.cons_append, List.take, Arm64.word32OfBytesLE, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; bv_bits

private theorem drop_le64_ge (w : BitVec 64) (rest : List (BitVec 8)) (k : Nat) (hk : 8 ≤ k) :
    (Arm64.leBytes64 w ++ rest).drop k = rest.drop (k - 8) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [Arm64.leBytes64]; exact hk), List.nil_append]; rfl

private theorem wide_limbs_eq {bs : List (BitVec 8)} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    (hbs_len : bs.length = 64)
    (hbs_eq : bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
      (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))) :
    let b (k : Nat) (hk : k < bs.length := by omega) : BitVec 64 := BitVec.zeroExtend 64 (bs[k]'hk)
    let u32 (k : Nat) : BitVec 64 := BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (List.take 4 (List.drop k bs)) 0)
    let u16_64 (k : Nat) : BitVec 64 := BitVec.zeroExtend 64 (Arm64.word16OfBytesLE (List.take 2 (List.drop k bs)) 0)
    let u16_32 (k : Nat) : BitVec 32 := BitVec.zeroExtend 32 (Arm64.word16OfBytesLE (List.take 2 (List.drop k bs)) 0)
    (((u32 0 ||| b 4 <<< 32 ||| b 5 <<< 40 ||| b 6 <<< 48) &&& 4503599627370495#64) =
      (wideLoW64 w0 w1 w2 w3 w4).l0) ∧
    ((((u32 0 ||| b 4 <<< 32 ||| b 5 <<< 40 ||| b 6 <<< 48 ||| b 7 <<< 56) >>> 52 |||
        (u32 8 ||| b 12 <<< 32) <<< 12) &&& 4503599627370495#64) =
      (wideLoW64 w0 w1 w2 w3 w4).l1) ∧
    ((((b 13 <<< 40 ||| b 14 <<< 48 ||| b 15 <<< 56) >>> 40 ||| u32 16 <<< 24) &&&
        4503599627370495#64) =
      (wideLoW64 w0 w1 w2 w3 w4).l2) ∧
    (((b 21 <<< 40 ||| b 20 <<< 32 ||| b 22 <<< 48 ||| b 23 <<< 56 ||| u32 16) >>> 28 |||
        u16_64 24 <<< 36) =
      (wideLoW64 w0 w1 w2 w3 w4).l3) ∧
    ((((b 26 <<< 16 ||| b 27 <<< 24 ||| b 28 <<< 32 ||| b 29 <<< 40 |||
        b 30 <<< 48 ||| b 31 <<< 56) >>> 16 ||| b 32 <<< 48) &&& 4503599627370495#64) =
      (wideLoW64 w0 w1 w2 w3 w4).l4) ∧
    (((b 38 <<< 48 ||| b 37 <<< 40 ||| b 32 |||
        (b 34 <<< 16 ||| b 33 <<< 8 ||| b 35 <<< 24 ||| b 36 <<< 32)) >>> 4) =
      (wideHiW64 w4 w5 w6 w7).l0) ∧
    (((b 39 <<< 56 >>> 56 ||| ProofLib.V4.bvInsertBits 40 8 (u32 40 ||| b 44 <<< 32) (b 45) <<< 8) &&&
        4503599627370495#64) =
      (wideHiW64 w4 w5 w6 w7).l1) ∧
    (((b 47 <<< 56 ||| b 46 <<< 48 ||| b 45 <<< 40) >>> 44 ||| u32 48 <<< 20) =
      (wideHiW64 w4 w5 w6 w7).l2) ∧
    ((((b 52 <<< 32 ||| b 53 <<< 40 ||| b 54 <<< 48 ||| b 55 <<< 56) >>> 32 |||
        BitVec.zeroExtend 64 (u16_32 56 ||| BitVec.truncate 32 (b 58 <<< 16)) <<< 32) &&&
        4503599627370495#64) =
      (wideHiW64 w4 w5 w6 w7).l3) ∧
    ((ProofLib.V4.bvInsertBits 16 8
        (b 60 <<< 32 ||| b 59 <<< 24 ||| b 61 <<< 40 ||| b 62 <<< 48 ||| b 63 <<< 56) (b 58) >>> 20) =
      (wideHiW64 w4 w5 w6 w7).l4) := by
  subst hbs_eq
  dsimp only [wideLoW64, wideHiW64]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp (discharger := decide) only [getElem_leBytes64_ge, getElem_leBytes64_lt, getElem_leBytes64_nil,
      drop_le64_ge, take2_le64, take2_le64_nil, take4_le64, bvInsertBits_16_8, bvInsertBits_40_8,
      List.drop_zero, Nat.reduceSub, Nat.reduceMul]
    bv_bits

private theorem wide_add_condSubL_pack {bs : List (BitVec 8)} {loS hiS loRed hiRed : Scalar52}
    (hle_split : leBytesToNat bs = scalar52Val loS + scalar52Val hiS * pow2_260)
    (hlo_can : Scalar52Canonical loRed) (hhi_can : Scalar52Canonical hiRed)
    (hlo_rinv : scalar52Val loRed = (scalar52Val loS * scalar52Val scalar52RModL * rInvModL) % edOrderL)
    (hhi_rinv : scalar52Val hiRed = (scalar52Val hiS * scalar52Val scalar52RR * rInvModL) % edOrderL) :
    let t0 := loRed.l0 + hiRed.l0
    let t1 := hiRed.l1 + (t0 >>> 52) + loRed.l1
    let t2 := loRed.l2 + hiRed.l2 + (t1 >>> 52)
    let t3 := loRed.l3 + hiRed.l3 + (t2 >>> 52)
    let t4 := loRed.l4 + hiRed.l4 + (t3 >>> 52)
    let u0 := t0 &&& 0x000f_ffff_ffff_ffff#64
    let u1 := t1 &&& 0x000f_ffff_ffff_ffff#64
    let u2 := t2 &&& 0x000f_ffff_ffff_ffff#64
    let u3 := t3 &&& 0x000f_ffff_ffff_ffff#64
    let u4 := t4 &&& 0x000f_ffff_ffff_ffff#64
    let d0 := u0 + 0xfffd9ce5a30a2c13#64
    let d1 := (u1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
    let d2 := (u2 + d1.sshiftRight 63) - 1367801#64
    let d3 := u3 + d2.sshiftRight 63
    let d4 := (u4 + d3.sshiftRight 63) + 0xfffff00000000000#64
    let mask := 0#64 - ((d4 >>> 63).truncate 8).zeroExtend 64
    let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d0 &&& 0x000f_ffff_ffff_ffff#64)
    let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d1 &&& 0x000f_ffff_ffff_ffff#64)) + (s0 >>> 52)
    let s2 := ((mask &&& 1367801#64) + (d2 &&& 0x000f_ffff_ffff_ffff#64)) + (s1 >>> 52)
    let s3 := (d3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52)
    let s4 := (d4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
    scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (leBytesToNat bs % edOrderL) := by
  intro t0 t1 t2 t3 t4 u0 u1 u2 u3 u4 d0 d1 d2 d3 d4 mask s0 s1 s2 s3 s4
  have ht1 : t1 = loRed.l1 + hiRed.l1 + (t0 >>> 52) := by
    dsimp only [t1]; rw [BitVec.add_comm _ loRed.l1, ← BitVec.add_assoc, BitVec.add_comm loRed.l1]
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, _⟩ :=
    scalar52_add_limbs_spec hlo_can.1 hhi_can.1 hlo_can.2 hhi_can.2 rfl ht1 rfl rfl rfl
  dsimp only [Scalar52Base.mask52] at hu0 hu1 hu2 hu3 hu4 hu_val hu_lt
  have hd2_eq : d2 = (u2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64 := by
    dsimp only [d2]; bv_solve
  let out : Scalar52 := ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
    s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  obtain ⟨hcan, hout_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
    hu0 hu1 hu2 hu3 hu4 hu_lt rfl rfl hd2_eq rfl rfl rfl rfl rfl rfl rfl (BitVec.add_comm _ _)
    (by dsimp only [s1]; rw [BitVec.add_assoc, BitVec.add_comm _ (s0 >>> 52), ← BitVec.add_assoc])
    (by dsimp only [s2]; rw [BitVec.add_comm (mask &&& 1367801#64) _]) rfl rfl (out := out) rfl
  have hout_val := wide_mont_add_mod_eq hle_split hlo_rinv hhi_rinv (by rw [hout_mod, ← hu_val])
  rw [← hout_val]; exact scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4

private theorem wide_block34_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {sret : BitVec 64}
    {mask d4 dm3 dm2 dm0 dm1 : BitVec 64}
    {F : SepProp} {post : List Val → SepProp}
    (hpost :
      let s0 := (mask &&& 0x2631a5cf5d3ed#64) + dm0
      let s1 := ((mask &&& 0xdea2f79cd6581#64) + dm1) + (s0 >>> 52)
      let s2 := ((mask &&& 1367801#64) + dm2) + (s1 >>> 52)
      let s3 := dm3 + (s2 >>> 52)
      let s4 := (d4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
      (ptsTo sret .full (scalar52PackedList ⟨s0, s1, s2, s3, s4⟩) ∗ F) ⊢ post []) :
    (ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 16 ∗ wideRoPtsTo pl ∗ F) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased wideProg (wideExt pl) {} fun o _ => onExit o)
        .erased (wideExt pl) {} c25519ScalarFromBytesWide_l2 ab post post
        (fun o _ => onExit o) 3
        [.int .w64 mask, .int .w64 108964879913965#64, .int .w64 2043504001#64,
         .int .w64 sret, .int .w64 d4, .int .w64 dm3, .int .w64 dm2, .int .w64 dm0, .int .w64 dm1,
         .v128 0xfffffffffffffffc0000000000000000#128] := by
  unfold wideRoPtsTo; dsimp only
  prog_enter; prog_steps_block
  conv =>
    arg 2
    simp +zetaDelta only [show ((1000 - 512) / 256 == 1) = true from rfl,
      show (8 <<< (BitVec.ofNat 2 ((1000 - 512) / 32 % 4)).toNat) = 64 from rfl,
      show ((1000 - 512) / 128 % 2 == 1) = true from rfl, Bool.true_or, ↓reduceIte, ge_iff_le,
      show (1#128 <<< 64 - 1#128 : BitVec 128) = 18446744073709551615#128 from rfl,
      show ~~~(18446744073709551615#128 <<< 64 : BitVec 128) = 0xffffffffffffffff#128 from rfl,
      dup2d_eq_append, zext128_eq_append, dup2d_append_zero, ins2d_1_append,
      ushl2d_sym_4_0, ushl2d_sym_0_44, ushl2d_sym_16_8, ushl2d_sym_36_28, ushl2d_sym_20_12,
      ushl2d_sym_24_16, ushl2d_sym_8_0, ushl2d_sym_40_32, ushl2d_sym_0_40, ushl2d_sym_32_24,
      ushl2d_sym_28_20, ushl2d_sym_12_4, ushl2d_sym_44_36]
  prog_enter; prog_steps_block
  conv =>
    arg 1
    simp +zetaDelta only [show ((1000 - 512) / 256 == 1) = true from rfl,
      show (8 <<< (BitVec.ofNat 2 ((1000 - 512) / 32 % 4)).toNat) = 64 from rfl,
      show ((1000 - 512) / 128 % 2 == 1) = true from rfl, Bool.true_or, ↓reduceIte, ge_iff_le,
      show (1#128 <<< 64 - 1#128 : BitVec 128) = 18446744073709551615#128 from rfl,
      show ~~~(18446744073709551615#128 <<< 64 : BitVec 128) = 0xffffffffffffffff#128 from rfl,
      dup2d_eq_append, zext128_eq_append, dup2d_append_zero, ins2d_1_append,
      ushl2d_sym_4_0, ushl2d_sym_0_44, ushl2d_sym_16_8, ushl2d_sym_36_28, ushl2d_sym_20_12,
      ushl2d_sym_24_16, ushl2d_sym_8_0, ushl2d_sym_40_32, ushl2d_sym_0_40, ushl2d_sym_32_24,
      ushl2d_sym_28_20, ushl2d_sym_12_4, ushl2d_sym_44_36,
      AtomSep.evalSimdPermuteVal_uzp1_16b, AtomSep.evalSimdPermuteVal_uzp1_8h,
      AtomSep.evalSimdPermuteVal_uzp1_4s]
  refine Entails.trans ?_ hpost
  have hmerge : ∀ (v0 v1 : BitVec 128),
      ptsTo sret .full (Val.encodeLE .w128 (.v128 v0)) ∗ ptsTo (sret + 16#64) .full (Val.encodeLE .w128 (.v128 v1)) =
      ptsTo sret .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) := fun v0 v1 => by
    change ptsTo sret .full (Arm64.leBytes128 v0) ∗ ptsTo (sret + 16#64) .full (Arm64.leBytes128 v1) = _
    rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes128 v0).length = 16 from rfl]
  refine (by sep_cancel : _ ⊢ (ptsTo sret .full _ ∗ ptsTo (sret + 16#64) .full _) ∗ F).trans ?_
  rw [hmerge, wide_uzp1_trees_eq_packedList]; exact Entails.rfl

/-! ## 3. Top-Level `AbiCallOk` Theorems (`atom_ok`, `sym_ok`, & `sym_stack_ok`) -/

theorem scalar_from_bytes_mod_order_wide_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id)
      ctx (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs) := by
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [a0] =>
        ⌜a0 = inPtr ∧ sret = sretPtr ∧ bs.length = 64 ∧
          inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))
  refine abiCallOk_of_wpProgCall_sret_first (sym := 17) (ccId := 0) (nArgs := 1) (tp := 0#64)
    (wideProg_linked hpl hctx) rfl (Nat.le_refl 448) preFn postFn
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret xs hLen
  match xs with
  | [a0] =>
    dsimp only [preFn, postFn]
    refine (sepConj_mono_left _ (hctx.trans (scalarWideLoadedCtx_roPtsTo pl))).trans ?_
    refine (by sep_cancel : _ ⊢ ⌜a0 = inPtr ∧ sret = sretPtr ∧ bs.length = 64 ∧
        inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (wideRoPtsTo pl ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32)).trans ?_
    refine AtomSep.pure_sepConj_elim_left ?_
    rintro ⟨rfl, rfl, hbs_len, _, _⟩
    prog_inline
    intro ab _hab
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40]
    prog_steps_block
    prog_steps_block
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hbs_eq⟩ := exists_u64x8_of_len64 hbs_len
    let loS := wideLoW64 w0 w1 w2 w3 w4
    let hiS := wideHiW64 w4 w5 w6 w7
    obtain ⟨hl0, hl1, hl2, hl3, hl4, hh0, hh1, hh2, hh3, hh4⟩ := wide_limbs_eq hbs_len hbs_eq
    dsimp only at hl0 hl1 hl2 hl3 hl4 hh0 hh1 hh2 hh3 hh4
    conv =>
      arg 1
      simp only [decodeLE_w16_eq, decodeLE_w32_eq, encodeLE_w64_eq, ProofLib.V4.MemW.bytes,
        ProofLib.V4.W.bits,
        ProofLib.Core.V5.evalCorePureOp_zext, ProofLib.Core.V5.evalCorePureOp_trunc,
        ProofLib.Core.V5.evalCorePureOp_bin_or, ProofLib.Core.V5.evalCorePureOp_bin_and,
        ProofLib.Core.V5.evalCorePureOp_bin_shl, ProofLib.Core.V5.evalCorePureOp_bin_lshr,
        ProofLib.Core.V5.evalCorePureOp_insertBits,
        BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
    -- Call 1: `Scalar52::montgomery_mul(ab 0 + 88, ab 0, &R_MOD_L)`
    have hlo_limbs := wideLoW64_limbs52 w0 w1 w2 w3 w4
    have hmul1 := mul_lt_pow2_260_edOrderL_of_canonical_right hlo_limbs scalar52RModL_canonical
    let tailF : SepProp :=
      ptsToUninit (ab 0 + 40#64) 8 ∗ ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗
      ptsTo a0 dq bs ∗ ptsToUninit sret 32 ∗ wideRoPtsTo pl
    let m1 : MontMulArgs := ⟨ab 0 + 88#64, ab 0, wideSymAddr pl 0, .full, .discarded, loS, scalar52RModL⟩
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [ab 0 + 88#64, ab 0, wideSymAddr pl 0])
      (F := ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗ tailF) rfl
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 1 1 _ m1))
      rfl rfl ?_ ?_
    · dsimp only [montMulPre, m1]
      refine (by
        rw [ptsTo_scalar52Bytes_split64 (ab 0), ptsTo_scalar52Bytes_split64 (ab 0 + 48#64)]
        dsimp only [loS, hiS, ptsToU64, ProofLib.V4.AllocaSlot.size, tailF]
        rw [hl0, hl1, hl2, hl3, hl4, hh0, hh1, hh2, hh3, hh4]; simp only [BitVec.add_assoc]
        unfold wideRoPtsTo; dsimp only; sep_cancel : _ ⊢
          ptsToUninit (ab 0 + 88#64) 40 ∗ ptsTo (ab 0) .full (scalar52Bytes loS) ∗
          ptsTo (wideSymAddr pl 0) .discarded (scalar52Bytes scalar52RModL) ∗
          (ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗ tailF)).trans ?_
      rw [AtomSep.sepConj_assoc]
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hlo_limbs, scalar52RModL_canonical.1.toLimbs52, hmul1⟩
        (by sep_cancel)
    dsimp only [montMulPost, m1]
    rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun loRed => ?_
    rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left ?_
    rintro ⟨hlo_can, hlo_rinv, _⟩
    refine (by
      rw [ptsTo_scalar52Bytes_q128 (ab 0 + 88#64), ptsTo_scalar52Bytes_q128 (ab 0)]
      simp only [BitVec.add_assoc]; sep_cancel : _ ⊢
        ptsToU128 (ab 0 + 88#64) .full (loRed.l1 ++ loRed.l0) ∗
        ptsToU128 (ab 0 + 104#64) .full (loRed.l3 ++ loRed.l2) ∗ ptsToU64 (ab 0 + 120#64) .full loRed.l4 ∗
        ptsToU128 (ab 0) .full (loS.l1 ++ loS.l0) ∗ ptsToU128 (ab 0 + 16#64) .full (loS.l3 ++ loS.l2) ∗
        ptsToU64 (ab 0 + 32#64) .full loS.l4 ∗ ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗ tailF).trans ?_
    prog_steps_block; prog_enter; prog_steps_block
    -- Call 2: `Scalar52::montgomery_mul(ab 0 + 88, ab 0 + 48, &RR)`
    have hhi_limbs := (wideHiW64_bounded w4 w5 w6 w7).toLimbs52
    have hmul2 := mul_lt_pow2_260_edOrderL_of_canonical_right hhi_limbs scalar52RR_canonical
    let loQ : SepProp :=
      ptsToU128 (ab 0) .full (loRed.l1 ++ loRed.l0) ∗
      ptsToU128 (ab 0 + 16#64) .full (loRed.l3 ++ loRed.l2) ∗ ptsToU64 (ab 0 + 32#64) .full loRed.l4
    let m2 : MontMulArgs := ⟨ab 0 + 88#64, ab 0 + 48#64, wideSymAddr pl 2, .full, .discarded, hiS, scalar52RR⟩
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (xs := [ab 0 + 88#64, ab 0 + 48#64, wideSymAddr pl 2])
      (F := loQ ∗ tailF) rfl
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 1 1 _ m2))
      rfl rfl ?_ ?_
    · dsimp only [montMulPre, m2]
      have hu := ptsTo_s52_q128_uninit (ab 0 + 88#64) (loRed.l1 ++ loRed.l0) (loRed.l3 ++ loRed.l2) loRed.l4
      simp only [BitVec.add_assoc, show (88#64 + 16#64 : BitVec 64) = 104#64 from rfl,
        show (88#64 + 32#64 : BitVec 64) = 120#64 from rfl] at hu
      refine (by
        dsimp only [loQ, tailF]; unfold wideRoPtsTo; dsimp only [ptsToU128, ptsToU64, Val.encodeLE]; sep_cancel : _ ⊢
          (ptsToU128 (ab 0 + 88#64) .full (loRed.l1 ++ loRed.l0) ∗
           ptsToU128 (ab 0 + 104#64) .full (loRed.l3 ++ loRed.l2) ∗ ptsToU64 (ab 0 + 120#64) .full loRed.l4) ∗
          (ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗
           ptsTo (wideSymAddr pl 2) .discarded (scalar52Bytes scalar52RR) ∗ (loQ ∗ tailF))).trans ?_
      refine (sepConj_mono_left _ hu).trans ((AtomSep.bupd_frame_r _ _).trans (AtomSep.bupd_mono ?_))
      conv => arg 2; rw [AtomSep.sepConj_assoc]
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hhi_limbs, scalar52RR_canonical.1.toLimbs52, hmul2⟩
        (by sep_cancel)
    dsimp only [montMulPost, m2]
    rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun hiRed => ?_
    rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left ?_
    rintro ⟨hhi_can, hhi_rinv, _⟩
    refine (by
      dsimp only [loQ, tailF]
      rw [ptsTo_scalar52Bytes_q128 (ab 0 + 88#64), ptsTo_scalar52Bytes_q128 (ab 0 + 48#64),
          ptsToU128_append64 (ab 0), ptsToU128_append64 (ab 0 + 16#64)]
      simp only [BitVec.add_assoc]; sep_cancel : _ ⊢
        ptsToU128 (ab 0 + 88#64) .full (hiRed.l1 ++ hiRed.l0) ∗
        ptsToU128 (ab 0 + 104#64) .full (hiRed.l3 ++ hiRed.l2) ∗ ptsToU64 (ab 0 + 120#64) .full hiRed.l4 ∗
        ptsToU128 (ab 0 + 48#64) .full (hiS.l1 ++ hiS.l0) ∗
        ptsToU128 (ab 0 + 64#64) .full (hiS.l3 ++ hiS.l2) ∗ ptsToU64 (ab 0 + 80#64) .full hiS.l4 ∗
        ptsToU64 (ab 0) .full loRed.l0 ∗ ptsToU64 (ab 0 + 8#64) .full loRed.l1 ∗
        ptsToU64 (ab 0 + 16#64) .full loRed.l2 ∗ ptsToU64 (ab 0 + 24#64) .full loRed.l3 ∗
        ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ tailF).trans ?_
    prog_steps_block
    rw [ptsTo_encode128_append64 (ab 0 + 48#64), BitVec.add_assoc, show (48#64 + 8#64 : BitVec 64) = 56#64 from rfl]
    prog_steps_block
    rw [ptsTo_encode128_append64 (ab 0 + 64#64), BitVec.add_assoc, show (64#64 + 8#64 : BitVec 64) = 72#64 from rfl]
    prog_steps_block
    -- Call 3: `subtle::black_box::<u8>(d4 >>> 63)`
    prog_ext_call! => bbRet
    refine AtomSep.pure_sepConj_elim_left ?_
    intro hbb
    let stackF : SepProp :=
      ptsTo (ab 0 + 80#64) .full (Arm64.leBytes64 hiRed.l4) ∗
      ptsToU64 (ab 0 + 64#64) .full hiRed.l2 ∗ ptsToU64 (ab 0 + 72#64) .full hiRed.l3 ∗
      ptsToU64 (ab 0 + 48#64) .full hiRed.l0 ∗ ptsToU64 (ab 0 + 56#64) .full hiRed.l1 ∗
      ptsToU128 (ab 0 + 88#64) .full (hiRed.l1 ++ hiRed.l0) ∗
      ptsToU128 (ab 0 + 104#64) .full (hiRed.l3 ++ hiRed.l2) ∗ ptsToU64 (ab 0 + 120#64) .full hiRed.l4 ∗
      ptsToU64 (ab 0) .full loRed.l0 ∗ ptsToU64 (ab 0 + 8#64) .full loRed.l1 ∗
      ptsToU64 (ab 0 + 16#64) .full loRed.l2 ∗ ptsToU64 (ab 0 + 24#64) .full loRed.l3 ∗
      ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
      ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dq bs
    have hsret_split : ptsToUninit sret 32 = (ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 16) := by
      change ptsToUninit sret (16 + 16) = _; rw [ptsToUninit_add (by decide)]
    refine (by
      dsimp only [tailF, stackF]; rw [hsret_split]; unfold wideRoPtsTo; dsimp only; sep_cancel : _ ⊢
        ptsToU128 (wideSymAddr pl 4) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
        (ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 16 ∗ wideRoPtsTo pl ∗ stackF)).trans ?_
    prog_steps_block
    refine (by sep_cancel : _ ⊢ ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 16 ∗ wideRoPtsTo pl ∗ stackF).trans ?_
    refine wide_block34_ok ?_
    dsimp only [matchGprList, stackF]
    have hle_split : leBytesToNat bs = scalar52Val loS + scalar52Val hiS * pow2_260 := by
      rw [hbs_eq]; exact leBytesToNat_leBytes64_x8_eq w0 w1 w2 w3 w4 w5 w6 w7
    have hpack := wide_add_condSubL_pack hle_split hlo_can hhi_can hlo_rinv hhi_rinv
    dsimp only at hpack
    have hbb_t8 := (congrArg (fun x => (x.truncate 8).zeroExtend 64) hbb).trans (uxtb_uxtb_eq _)
    rw [hbb_t8, hpack]
    prog_reclaim
    sep_perm
  | [] | _ :: _ :: _ => simp at hLen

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
