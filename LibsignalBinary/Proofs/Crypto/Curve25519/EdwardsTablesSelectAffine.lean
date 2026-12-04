/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffineAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval
meta import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdStep

/-!
# Verification of `LookupTable<AffineNielsPoint>::select` (`EdwardsTablesSelectAffine`)

Proves `affine_lookup_select_atom_ok` (`0-sorry`) for constant-time signed radix-16 lookup over
8 `AffineNiels51` table entries in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffine

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
  pers_dup sepConj_assoc sepConj_mono_left sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edSmul)
open LibsignalBinary.Generated.Crypto (
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  cst16_off1b0Atom cst16_off1c0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51Zero fe51One fe51Sub fe51WeakReduce
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edSignedSmul affineNielsTableBytes fe51AffineNielsZero AffineNielsTable8 affineLookupSelectSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  SimdLow8 lit_bias16_0 lit_bias16_k lit_mask51 zext64_trunc32_19
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath (
  affineNielsNeg selectStep select8 selectAffine8_valid selectOutAffine selectOutAffine_valid
  w22OfByte w23OfByte w24OfByte
  cst16_off1b0_eq cst16_off1c0_eq
  fe51_word64_32 fe51_word128_0 fe51_word128_8 fe51_word128_16 fe51_word128_24
  bv128_lo64 bv128_hi64 bv128_zext64
  bv128_bit_zero bv128_bit_ones bv128_bif_zero bv128_bif_ones
  bv64_and_allOnes_lit bv128_and_allOnes_lit bv128_and_pair bv128_xor_pair
  bv64_xor_cancel_left bv64_xor_cancel_right bv128_ext8
  zipSimdLanes_sub_2d zipSimdLanes_usra51_2d dup_2d_const
  ptsTo_affineNiels51Bytes_3 ptsTo_affineNiels51Bytes_select
  ptsToUninit_120_select
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval (
  zext64_trunc32_w22 zext64_trunc32_w23
  csetLoopW0Fast_byte ubfxSign_fast_byte
  dup_2d_bias16_k dup_2d_mask51 dup_2d_ones dup_2d_zero
  getSimdLane_64_1 truncate64_zext128
  bv128_ext8_zero_l bv128_ext8_zero_r bv128_ext8_zero_both sub_bias2_mask51_eq
  simdLow8_of_csp reaches_bind_regs1
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffineAux (
  with_roData_ptsTo drop_discarded_after_regs branch_k_lt8_absurd
  sxtb_prologue_eq sbfx7_prologue_eq simdUsra64_51_append
  bv128_ext8_any bv128_hi64_128 bv_trunc64_zero bv_shr64_trunc64_zero
  bv128_and_not_zero bv64_xor_self_left word128_4x64_16
  forget_aff_slot16 finish_sret ptsTo_pair128_eq ptsToU128_leBytes64_pair
  ptsToUninit_208_prologue ptsTo_affineTable8_eq affAccSlots affSaved208 AffTail
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdStep (selectBlockTac)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffineAux (
  with_roData_ptsTo drop_discarded_after_regs branch_k_lt8_absurd
  sxtb_prologue_eq sbfx7_prologue_eq
)
export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffineAux (
  simdUsra64_51_append bv128_ext8_any bv128_hi64_128 bv_trunc64_zero bv_shr64_trunc64_zero
)
export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffineAux (
  bv128_and_not_zero bv64_xor_self_left word128_4x64_16 finish_sret ptsTo_pair128_eq
)
export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffineAux (
  ptsToU128_leBytes64_pair
)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

@[expose] def affineSelectCallOffsets : List Nat := [0x74, 0x138]

/-! ## 1. Single-Iteration Loop Step (`+0x060 .. +0x128`) -/

private abbrev affSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom

private def AffIterCont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx rest : SepProp) (post : BitVec 64 → SepProp)
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac) (d : BitVec 8)
    (k : Fin 9) (acc nk : AffineNiels51) (rb0 : MachineRegs) : Prop :=
  ∀ rbNext : MachineRegs,
    rbNext.x19 = outPtr →
    rbNext.x20 = (selectStep d k.val acc nk).y_plus_x.l4 →
    rbNext.x21 = (selectStep d k.val acc nk).y_minus_x.l4 →
    rbNext.x22 = w22OfByte d →
    rbNext.x23 = w23OfByte d →
    rbNext.x24 = w24OfByte d →
    rbNext.x25 = entryPtr + 208#64 →
    rbNext.x26 = BitVec.ofNat 64 (k.val + 1) →
    rbNext.x29 = rb0.sp - 208#64 + 128#64 →
    rbNext.sp = rb0.sp - 208#64 →
    rbNext.simd.v2 = (selectStep d k.val acc nk).xy2d.l1 ++ (selectStep d k.val acc nk).xy2d.l0 →
    AffTail rb0 rbNext →
    Reaches onExit
      (if k.val < 8 then pl.atomAddr affSelAtom.id + 0x60#64 else pl.atomAddr affSelAtom.id + 0x12c#64)
      ((CodeAtomLoaded affSelAtom pl ∗ ctx) ∗
       regsOwn rbNext ∗ StackBelow (rb0.sp - 208#64) 16 ∗
       affAccSlots (rb0.sp - 208#64) (selectStep d k.val acc nk) ∗
       ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ rest)
      post

set_option maxHeartbeats 400000 in
private theorem affine_select_iter_miss {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rest : SepProp} {post : BitVec 64 → SepProp}
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac) (d : BitVec 8)
    (k : Fin 9) (hk1 : 1 ≤ k.val) (acc nk : AffineNiels51) (rb0 rb : MachineRegs)
    (hbb : AbiCallOk onExit
      (pl.callTarget affSelAtom.id 0x74
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hent_bnd : entryPtr.toNat + 120 ≤ 2 ^ 64)
    (heq : (d.toInt.natAbs == k.val) = false)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.y_plus_x.l4)
    (hx21 : rb.x21 = acc.y_minus_x.l4) (hx22 : rb.x22 = w22OfByte d)
    (hx23 : rb.x23 = w23OfByte d) (hx24 : rb.x24 = w24OfByte d)
    (hx25 : rb.x25 = entryPtr + 88#64) (hx26 : rb.x26 = BitVec.ofNat 64 k.val)
    (hx29 : rb.x29 = rb0.sp - 208#64 + 128#64) (hsp : rb.sp = rb0.sp - 208#64)
    (hv2 : rb.simd.v2 = acc.xy2d.l1 ++ acc.xy2d.l0) (htail : AffTail rb0 rb)
    (hcont : AffIterCont onExit pl ctx rest post outPtr entryPtr dqTab d k acc nk rb0) :
    Reaches onExit (pl.atomAddr affSelAtom.id + 0x60#64)
      ((CodeAtomLoaded affSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 208#64) 16 ∗
       affAccSlots (rb0.sp - 208#64) acc ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ rest)
      post := by
  dsimp only [AffIterCont] at hcont; dsimp only [affAccSlots]
  obtain ⟨hx27, hx28, hsimd⟩ := htail
  have hrb : rb = { rb with
      x19 := outPtr, x20 := acc.y_plus_x.l4, x21 := acc.y_minus_x.l4,
      x22 := w22OfByte d, x23 := w23OfByte d, x24 := w24OfByte d,
      x25 := entryPtr + 88#64, x26 := BitVec.ofNat 64 k.val,
      x27 := rb0.x27, x28 := rb0.x28,
      x29 := rb0.sp - 208#64 + 128#64, sp := rb0.sp - 208#64,
      simd := { rb.simd with v2 := acc.xy2d.l1 ++ acc.xy2d.l0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, _, sp, _, _, simd⟩
    rcases simd with ⟨_, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp hv2
    subst hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp hv2; rfl
  rw [hrb]; clear hrb
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hent_lit : entryPtr.toNat ≤ 18446744073709551496 := by omega
  have hent40 : (entryPtr + 40#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hent80 : (entryPtr + 80#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  sym_block; sym_call hbb
  sym_open_inv as ⟨hx0_ret⟩
  have hx0_eq : rb_ret.x0 = 0#64 := by rw [hx0_ret.trans (csetLoopW0Fast_byte k hk1 d), heq]; rfl
  have hsimd_ret : SimdLow8 rb0 rb_ret := flip simdLow8_of_csp hcs hsimd
  have hrb_ret : rb_ret = { rb_ret with x0 := 0#64 } := by
    cases rb_ret; dsimp only at hx0_eq; subst hx0_eq; rfl
  rw [hrb_ret]; clear hrb_ret hx0_eq hx0_ret hcs; dsimp only
  conv in (ptsTo entryPtr dqTab (affineNiels51Bytes nk)) =>
    rw [ptsTo_affineNiels51Bytes_3 entryPtr dqTab nk]; dsimp only [fe51Bytes]
  have hk_add : BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (k.val + 1) := by
    apply BitVec.eq_of_toNat_eq; have := k.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  select_block to 0x128
  conv =>
    arg 3; arg 2
    simp only [dup_2d_const, dup_2d_zero, bv128_bit_zero, bv64_and_allOnes_lit,
      BitVec.and_zero, BitVec.zero_or, BitVec.xor_zero, BitVec.add_assoc, hk_add]
  sep_rw [(ptsTo_affineNiels51Bytes_3 entryPtr dqTab nk).symm]
  have hs_step : selectStep d k.val acc nk = acc := by simp [selectStep, heq]
  rw [hs_step] at hcont
  by_cases hk8 : k.val < 8
  · simp only [hk8, ↓reduceIte] at hcont
    sym_branch hbr
    · apply reaches_bind_regs1; intro rbN hrbN
      have hstep := hcont rbN (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
        (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
        (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; exact ⟨rfl, rfl, hsimd_ret⟩)
      dsimp only [affAccSlots] at hstep
      exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm)
        (forget_aff_slot16 (acc.xy2d.l1 ++ acc.xy2d.l0) hstep)
    · exact False.elim (branch_k_lt8_absurd k hk8 hbr)
  · have hk8_eq : k = ⟨8, by decide⟩ := by ext; simp; have := k.isLt; omega
    subst hk8_eq; simp only [Nat.lt_irrefl, ↓reduceIte] at hcont
    sym_block to 0x12c
    apply reaches_bind_regs1; intro rbN hrbN
    have hstep := hcont rbN (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; exact ⟨rfl, rfl, hsimd_ret⟩)
    dsimp only [affAccSlots] at hstep
    exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm)
      (forget_aff_slot16 (acc.xy2d.l1 ++ acc.xy2d.l0) hstep)

set_option maxHeartbeats 400000 in
private theorem affine_select_iter_hit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rest : SepProp} {post : BitVec 64 → SepProp}
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac) (d : BitVec 8)
    (k : Fin 9) (hk1 : 1 ≤ k.val) (acc nk : AffineNiels51) (rb0 rb : MachineRegs)
    (hbb : AbiCallOk onExit
      (pl.callTarget affSelAtom.id 0x74
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hent_bnd : entryPtr.toNat + 120 ≤ 2 ^ 64)
    (heq : (d.toInt.natAbs == k.val) = true)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.y_plus_x.l4)
    (hx21 : rb.x21 = acc.y_minus_x.l4) (hx22 : rb.x22 = w22OfByte d)
    (hx23 : rb.x23 = w23OfByte d) (hx24 : rb.x24 = w24OfByte d)
    (hx25 : rb.x25 = entryPtr + 88#64) (hx26 : rb.x26 = BitVec.ofNat 64 k.val)
    (hx29 : rb.x29 = rb0.sp - 208#64 + 128#64) (hsp : rb.sp = rb0.sp - 208#64)
    (hv2 : rb.simd.v2 = acc.xy2d.l1 ++ acc.xy2d.l0) (htail : AffTail rb0 rb)
    (hcont : AffIterCont onExit pl ctx rest post outPtr entryPtr dqTab d k acc nk rb0) :
    Reaches onExit (pl.atomAddr affSelAtom.id + 0x60#64)
      ((CodeAtomLoaded affSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 208#64) 16 ∗
       affAccSlots (rb0.sp - 208#64) acc ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ rest)
      post := by
  dsimp only [AffIterCont] at hcont; dsimp only [affAccSlots]
  obtain ⟨hx27, hx28, hsimd⟩ := htail
  have hrb : rb = { rb with
      x19 := outPtr, x20 := acc.y_plus_x.l4, x21 := acc.y_minus_x.l4,
      x22 := w22OfByte d, x23 := w23OfByte d, x24 := w24OfByte d,
      x25 := entryPtr + 88#64, x26 := BitVec.ofNat 64 k.val,
      x27 := rb0.x27, x28 := rb0.x28,
      x29 := rb0.sp - 208#64 + 128#64, sp := rb0.sp - 208#64,
      simd := { rb.simd with v2 := acc.xy2d.l1 ++ acc.xy2d.l0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, _, sp, _, _, simd⟩
    rcases simd with ⟨_, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp hv2
    subst hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp hv2; rfl
  rw [hrb]; clear hrb
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hent_lit : entryPtr.toNat ≤ 18446744073709551496 := by omega
  have hent40 : (entryPtr + 40#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hent80 : (entryPtr + 80#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  sym_block; sym_call hbb
  sym_open_inv as ⟨hx0_ret⟩
  have hx0_eq : rb_ret.x0 = 1#64 := by rw [hx0_ret.trans (csetLoopW0Fast_byte k hk1 d), heq]; rfl
  have hsimd_ret : SimdLow8 rb0 rb_ret := flip simdLow8_of_csp hcs hsimd
  have hrb_ret : rb_ret = { rb_ret with x0 := 1#64 } := by
    cases rb_ret; dsimp only at hx0_eq; subst hx0_eq; rfl
  rw [hrb_ret]; clear hrb_ret hx0_eq hx0_ret hcs; dsimp only
  conv in (ptsTo entryPtr dqTab (affineNiels51Bytes nk)) =>
    rw [ptsTo_affineNiels51Bytes_3 entryPtr dqTab nk]; dsimp only [fe51Bytes]
  have hk_add : BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (k.val + 1) := by
    apply BitVec.eq_of_toNat_eq; have := k.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  select_block to 0x128
  conv =>
    arg 3; arg 2
    simp only [dup_2d_const, dup_2d_ones, bv128_bit_ones, bv64_and_allOnes_lit, BitVec.and_zero, BitVec.or_zero,
      word128_4x64_16, fe51_word64_32, fe51_word128_0, fe51_word128_8, fe51_word128_16, fe51_word128_24,
      BitVec.add_assoc, hk_add]
  sep_rw [(ptsTo_affineNiels51Bytes_3 entryPtr dqTab nk).symm]
  have hs_step : selectStep d k.val acc nk = nk := by simp [selectStep, heq]
  rw [hs_step] at hcont
  by_cases hk8 : k.val < 8
  · simp only [hk8, ↓reduceIte] at hcont
    sym_branch hbr
    · apply reaches_bind_regs1; intro rbN hrbN
      have hstep := hcont rbN (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
        (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
        (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; exact ⟨rfl, rfl, hsimd_ret⟩)
      dsimp only [affAccSlots] at hstep
      exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm)
        (forget_aff_slot16 (acc.xy2d.l1 ++ acc.xy2d.l0) hstep)
    · exact False.elim (branch_k_lt8_absurd k hk8 hbr)
  · have hk8_eq : k = ⟨8, by decide⟩ := by ext; simp; have := k.isLt; omega
    subst hk8_eq; simp only [Nat.lt_irrefl, ↓reduceIte] at hcont
    sym_block to 0x12c
    apply reaches_bind_regs1; intro rbN hrbN
    have hstep := hcont rbN (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; exact ⟨rfl, rfl, hsimd_ret⟩)
    dsimp only [affAccSlots] at hstep
    exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm)
      (forget_aff_slot16 (acc.xy2d.l1 ++ acc.xy2d.l0) hstep)

private theorem affine_select_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {P_all rest : SepProp} {post : BitVec 64 → SepProp}
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac) (d : BitVec 8)
    (k : Fin 9) (hk1 : 1 ≤ k.val) (acc nk : AffineNiels51) (rb0 rb : MachineRegs)
    (hbb : AbiCallOk onExit
      (pl.callTarget affSelAtom.id 0x74
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hent_bnd : entryPtr.toNat + 120 ≤ 2 ^ 64)
    (hp : P_all ⊢ (CodeAtomLoaded affSelAtom pl ∗ ctx) ∗ regsOwn rb ∗
      StackBelow (rb0.sp - 208#64) 16 ∗ affAccSlots (rb0.sp - 208#64) acc ∗
      ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ rest)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.y_plus_x.l4)
    (hx21 : rb.x21 = acc.y_minus_x.l4) (hx22 : rb.x22 = w22OfByte d)
    (hx23 : rb.x23 = w23OfByte d) (hx24 : rb.x24 = w24OfByte d)
    (hx25 : rb.x25 = entryPtr + 88#64) (hx26 : rb.x26 = BitVec.ofNat 64 k.val)
    (hx29 : rb.x29 = rb0.sp - 208#64 + 128#64) (hsp : rb.sp = rb0.sp - 208#64)
    (hv2 : rb.simd.v2 = acc.xy2d.l1 ++ acc.xy2d.l0) (htail : AffTail rb0 rb)
    (hcont : AffIterCont onExit pl ctx rest post outPtr entryPtr dqTab d k acc nk rb0) :
    Reaches onExit (pl.atomAddr affSelAtom.id + 0x60#64) P_all post := by
  refine Reaches.mono_pre hp ?_
  cases heq : (d.toInt.natAbs == k.val)
  · exact affine_select_iter_miss outPtr entryPtr dqTab d k hk1 acc nk rb0 rb hbb hsp_al
      hent_bnd heq hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp hv2 htail hcont
  · exact affine_select_iter_hit outPtr entryPtr dqTab d k hk1 acc nk rb0 rb hbb hsp_al
      hent_bnd heq hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp hv2 htail hcont

/-! ## 3. Post-Loop Conditional Negation & Return (`+0x12c .. +0x248`) -/

set_option maxHeartbeats 400000 in
private theorem affine_select_epilogue_neg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx tabProps : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (d : BitVec 8) (P : EdPoint)
    (acc : AffineNiels51) (rb0 rb : MachineRegs)
    (hro_c0 : (CodeAtomLoaded affSelAtom pl ∗ ctx) ⊢ RODataAtomLoaded cst16_off1c0Atom pl)
    (hbb2 : AbiCallOk onExit
      (pl.callTarget affSelAtom.id 0x138
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hout_bnd : outPtr.toNat + 120 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bnd : 208 ≤ rb0.sp.toNat)
    (hacc : AffineNiels51Valid acc (edSmul d.toInt.natAbs P)) (hneg : d.toInt < 0)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.y_plus_x.l4)
    (hx21 : rb.x21 = acc.y_minus_x.l4) (hx22 : rb.x22 = w22OfByte d)
    (hx29 : rb.x29 = rb0.sp - 208#64 + 128#64) (hsp : rb.sp = rb0.sp - 208#64)
    (hv2 : rb.simd.v2 = acc.xy2d.l1 ++ acc.xy2d.l0) (htail : AffTail rb0 rb) :
    Reaches onExit (pl.atomAddr affSelAtom.id + 0x12c#64)
      ((CodeAtomLoaded affSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 208#64) 16 ∗
       affAccSlots (rb0.sp - 208#64) acc ∗ affSaved208 rb0 ∗ ptsToUninit outPtr 120 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 224 ∗
          (sepExists fun out : AffineNiels51 =>
            ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
            ptsTo outPtr .full (affineNiels51Bytes out)) ∗ tabProps) := by
  dsimp only [affAccSlots, affSaved208]
  obtain ⟨hx27, hx28, hsimd⟩ := htail
  have hrb : rb = { rb with
      x19 := outPtr, x20 := acc.y_plus_x.l4, x21 := acc.y_minus_x.l4,
      x22 := w22OfByte d, x27 := rb0.x27, x28 := rb0.x28,
      x29 := rb0.sp - 208#64 + 128#64, sp := rb0.sp - 208#64,
      simd := { rb.simd with v2 := acc.xy2d.l1 ++ acc.xy2d.l0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      x19, x20, x21, x22, _, _, _, _, x27, x28, x29, _, sp, _, _, simd⟩
    rcases simd with ⟨_, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hx19 hx20 hx21 hx22 hx27 hx28 hx29 hsp hv2
    subst hx19 hx20 hx21 hx22 hx27 hx28 hx29 hsp hv2; rfl
  rw [hrb]; clear hrb
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hout_lit : outPtr.toNat ≤ 18446744073709551496 := by omega
  have hval_out := selectOutAffine_valid hacc; clear hacc
  sym_block; sym_call hbb2
  sym_open_inv as ⟨hx0_ret⟩
  have hx0_eq : rb_ret.x0 = if d.toInt < 0 then 1#64 else 0#64 :=
    hx0_ret.trans (ubfxSign_fast_byte d)
  have hsimd_ret : SimdLow8 rb0 rb_ret := flip simdLow8_of_csp hcs hsimd
  obtain ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd_ret
  have hrb_ret : rb_ret = { rb_ret with x0 := if d.toInt < 0 then 1#64 else 0#64 } := by
    cases rb_ret; dsimp only at hx0_eq; subst hx0_eq; rfl
  rw [hrb_ret]; clear hrb_ret hx0_eq hx0_ret hcs; dsimp only
  refine finish_sret (outVal := selectOutAffine d acc) hval_out ?_
  (conv => arg 3; rw [← sepConj_assoc])
  refine with_roData_ptsTo cst16_off1c0Atom hro_c0 rfl (by decide) fun hal_c0 hbnd_c0 => ?_
  conv in (ptsTo (pl.atomAddr cst16_off1c0Atom.id) .discarded cst16_off1c0Atom.bytes) =>
    rw [cst16_off1c0_eq]
  conv in (ptsToUninit outPtr 120) => rw [ptsToUninit_120_select outPtr]
  simp only [hneg, ↓reduceIte, selectOutAffine]
  select_block
  sym_stack_free
  conv =>
    arg 4; intro pc'
    rw [ptsTo_affineNiels51Bytes_select outPtr .full (affineNielsNeg acc)]
    dsimp only [affineNielsNeg, fe51Sub, fe51WeakReduce, fe51Zero]
    simp only [BitVec.zero_add, lit_bias16_0, lit_bias16_k, lit_mask51,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19]
  conv =>
    arg 3; arg 2; arg 2; arg 2
    dsimp only [ptsToU64]
    simp only [ptsToU128_leBytes64_pair, dup_2d_const, dup_2d_bias16_k, dup_2d_mask51, dup_2d_ones,
      getSimdLane_64_1, truncate64_zext128, sub_bias2_mask51_eq,
      zipSimdLanes_sub_2d, zipSimdLanes_usra51_2d, simdUsra64_51_append,
      bv128_ext8_any, bv128_hi64_128, bv128_lo64, bv128_hi64, bv128_zext64, bv128_bif_ones,
      bv64_and_allOnes_lit, bv128_and_allOnes_lit, bv128_and_pair, bv128_xor_pair,
      bv64_xor_cancel_left, bv64_xor_cancel_right, bv128_ext8,
      bv128_ext8_zero_l, bv128_ext8_zero_r, bv128_ext8_zero_both,
      BitVec.and_zero, BitVec.or_zero, BitVec.zero_or, BitVec.xor_zero, BitVec.zero_xor,
      lit_bias16_0, lit_bias16_k, lit_mask51,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  sym_ret

set_option maxHeartbeats 400000 in
private theorem affine_select_epilogue_pos {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx tabProps : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (d : BitVec 8) (P : EdPoint)
    (acc : AffineNiels51) (rb0 rb : MachineRegs)
    (hro_c0 : (CodeAtomLoaded affSelAtom pl ∗ ctx) ⊢ RODataAtomLoaded cst16_off1c0Atom pl)
    (hbb2 : AbiCallOk onExit
      (pl.callTarget affSelAtom.id 0x138
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hout_bnd : outPtr.toNat + 120 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bnd : 208 ≤ rb0.sp.toNat)
    (hacc : AffineNiels51Valid acc (edSmul d.toInt.natAbs P)) (hneg : ¬ d.toInt < 0)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.y_plus_x.l4)
    (hx21 : rb.x21 = acc.y_minus_x.l4) (hx22 : rb.x22 = w22OfByte d)
    (hx29 : rb.x29 = rb0.sp - 208#64 + 128#64) (hsp : rb.sp = rb0.sp - 208#64)
    (hv2 : rb.simd.v2 = acc.xy2d.l1 ++ acc.xy2d.l0) (htail : AffTail rb0 rb) :
    Reaches onExit (pl.atomAddr affSelAtom.id + 0x12c#64)
      ((CodeAtomLoaded affSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 208#64) 16 ∗
       affAccSlots (rb0.sp - 208#64) acc ∗ affSaved208 rb0 ∗ ptsToUninit outPtr 120 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 224 ∗
          (sepExists fun out : AffineNiels51 =>
            ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
            ptsTo outPtr .full (affineNiels51Bytes out)) ∗ tabProps) := by
  dsimp only [affAccSlots, affSaved208]
  obtain ⟨hx27, hx28, hsimd⟩ := htail
  have hrb : rb = { rb with
      x19 := outPtr, x20 := acc.y_plus_x.l4, x21 := acc.y_minus_x.l4,
      x22 := w22OfByte d, x27 := rb0.x27, x28 := rb0.x28,
      x29 := rb0.sp - 208#64 + 128#64, sp := rb0.sp - 208#64,
      simd := { rb.simd with v2 := acc.xy2d.l1 ++ acc.xy2d.l0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      x19, x20, x21, x22, _, _, _, _, x27, x28, x29, _, sp, _, _, simd⟩
    rcases simd with ⟨_, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hx19 hx20 hx21 hx22 hx27 hx28 hx29 hsp hv2
    subst hx19 hx20 hx21 hx22 hx27 hx28 hx29 hsp hv2; rfl
  rw [hrb]; clear hrb
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hout_lit : outPtr.toNat ≤ 18446744073709551496 := by omega
  have hval_out := selectOutAffine_valid hacc; clear hacc
  sym_block; sym_call hbb2
  sym_open_inv as ⟨hx0_ret⟩
  have hx0_eq : rb_ret.x0 = if d.toInt < 0 then 1#64 else 0#64 :=
    hx0_ret.trans (ubfxSign_fast_byte d)
  have hsimd_ret : SimdLow8 rb0 rb_ret := flip simdLow8_of_csp hcs hsimd
  obtain ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd_ret
  have hrb_ret : rb_ret = { rb_ret with x0 := if d.toInt < 0 then 1#64 else 0#64 } := by
    cases rb_ret; dsimp only at hx0_eq; subst hx0_eq; rfl
  rw [hrb_ret]; clear hrb_ret hx0_eq hx0_ret hcs; dsimp only
  refine finish_sret (outVal := selectOutAffine d acc) hval_out ?_
  (conv => arg 3; rw [← sepConj_assoc])
  refine with_roData_ptsTo cst16_off1c0Atom hro_c0 rfl (by decide) fun hal_c0 hbnd_c0 => ?_
  conv in (ptsTo (pl.atomAddr cst16_off1c0Atom.id) .discarded cst16_off1c0Atom.bytes) =>
    rw [cst16_off1c0_eq]
  conv in (ptsToUninit outPtr 120) => rw [ptsToUninit_120_select outPtr]
  simp only [hneg, ↓reduceIte, selectOutAffine]
  select_block
  sym_stack_free
  conv =>
    arg 4; intro pc'
    rw [ptsTo_affineNiels51Bytes_select outPtr .full acc]
  conv =>
    arg 3; arg 2; arg 2; arg 2
    dsimp only [ptsToU64]
    simp only [ptsToU128_leBytes64_pair, dup_2d_const, dup_2d_bias16_k, dup_2d_mask51, dup_2d_zero,
      getSimdLane_64_1, truncate64_zext128, sub_bias2_mask51_eq,
      zipSimdLanes_sub_2d, zipSimdLanes_usra51_2d, simdUsra64_51_append,
      bv128_ext8_any, bv128_hi64_128, bv_trunc64_zero, bv_shr64_trunc64_zero,
      bv128_lo64, bv128_hi64, bv128_zext64, bv128_bif_zero, bv128_and_not_zero,
      bv64_and_allOnes_lit, bv128_and_allOnes_lit, bv128_and_pair, bv128_xor_pair,
      bv64_xor_cancel_left, bv64_xor_cancel_right, bv64_xor_self_left, bv128_ext8,
      bv128_ext8_zero_l, bv128_ext8_zero_r, bv128_ext8_zero_both,
      BitVec.and_zero, BitVec.or_zero, BitVec.zero_or, BitVec.xor_zero, BitVec.zero_xor,
      lit_bias16_0, lit_bias16_k, lit_mask51,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  sym_ret

private theorem affine_select_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx tabProps : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (d : BitVec 8) (P : EdPoint)
    (acc : AffineNiels51) (rb0 rb : MachineRegs)
    (hro_c0 : (CodeAtomLoaded affSelAtom pl ∗ ctx) ⊢ RODataAtomLoaded cst16_off1c0Atom pl)
    (hbb2 : AbiCallOk onExit
      (pl.callTarget affSelAtom.id 0x138
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hout_bnd : outPtr.toNat + 120 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 208 ≤ rb0.sp.toNat)
    (hacc : AffineNiels51Valid acc (edSmul d.toInt.natAbs P))
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.y_plus_x.l4)
    (hx21 : rb.x21 = acc.y_minus_x.l4) (hx22 : rb.x22 = w22OfByte d)
    (hx29 : rb.x29 = rb0.sp - 208#64 + 128#64) (hsp : rb.sp = rb0.sp - 208#64)
    (hv2 : rb.simd.v2 = acc.xy2d.l1 ++ acc.xy2d.l0) (htail : AffTail rb0 rb) :
    Reaches onExit (pl.atomAddr affSelAtom.id + 0x12c#64)
      ((CodeAtomLoaded affSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 208#64) 16 ∗
       affAccSlots (rb0.sp - 208#64) acc ∗ affSaved208 rb0 ∗ ptsToUninit outPtr 120 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 224 ∗
          (sepExists fun out : AffineNiels51 =>
            ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
            ptsTo outPtr .full (affineNiels51Bytes out)) ∗ tabProps) := by
  by_cases hneg : d.toInt < 0
  · exact affine_select_epilogue_neg outPtr d P acc rb0 rb hro_c0 hbb2 hout_bnd hsp_al hsp_bnd hacc
      hneg hx19 hx20 hx21 hx22 hx29 hsp hv2 htail
  · exact affine_select_epilogue_pos outPtr d P acc rb0 rb hro_c0 hbb2 hout_bnd hsp_al hsp_bnd hacc
      hneg hx19 hx20 hx21 hx22 hx29 hsp hv2 htail

/-! ## 4. Top-Level `AbiCallOk` Contracts for `LookupTable<AffineNielsPoint>::select` -/

set_option maxHeartbeats 400000 in
theorem affine_lookup_select_atom_ok_of_bb (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBB : SepProp} [SepPersistent ctxBB]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hven : ∀ off ∈ affineSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1b0Atom pl ∗ RODataAtomLoaded cst16_off1c0Atom pl ∗ ctxBB))
      (affineLookupSelectSpec outPtr tablePtr dqTab ns P d) := by
  let ctx := RODataAtomLoaded cst16_off1b0Atom pl ∗ RODataAtomLoaded cst16_off1c0Atom pl ∗ ctxBB
  have hbb_call (off : Nat) (hm : off ∈ affineSelectCallOffsets) :
      AbiCallOk onExit
        (pl.callTarget affSelAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec := by
    have hmono : ctx ⊢ ctxBB := by dsimp only [ctx]; sep_cancel
    refine AbiCallOk.mono_ctx hmono ?_
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, subtleBlackBoxU8Sym] using hBB
  have hro_c0 : (CodeAtomLoaded affSelAtom pl ∗ ctx) ⊢ RODataAtomLoaded cst16_off1c0Atom pl := by
    dsimp only [ctx]; sep_cancel
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [affineLookupSelectSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hd_lo, hd_hi, hP, htab, hout_bnd, htab_bnd⟩
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (have := htab.1; simp at this)
  have hacc8_val := selectAffine8_valid hd_lo hd_hi hP htab; clear htab hd_lo hd_hi hP
  have hrb : rb = { rb with x0 := outPtr, x1 := tablePtr } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  rw [hrb] at hx2 ⊢; clear hrb hx0 hx1; dsimp only at hsp hx2 ⊢
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have heb (off : Nat) (ho : off + 120 ≤ 960) :
      (tablePtr + BitVec.ofNat 64 off).toNat + 120 ≤ 2 ^ 64 := by
    have := tablePtr.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have eb0 : tablePtr.toNat + 120 ≤ 2 ^ 64 := by omega
  have eb1 := heb 120 (by decide); have eb2 := heb 240 (by decide); have eb3 := heb 360 (by decide)
  have eb4 := heb 480 (by decide); have eb5 := heb 600 (by decide); have eb6 := heb 720 (by decide)
  have eb7 := heb 840 (by decide)
  (conv => arg 3; rw [← sepConj_assoc])
  refine with_roData_ptsTo cst16_off1b0Atom (by sep_cancel) rfl (by decide) fun hal_b0 hbnd_b0 => ?_
  sym_stack_alloc 208
  conv in (ptsToUninit (rb.sp - 208#64) 208) => rw [ptsToUninit_208_prologue (rb.sp - 208#64)]
  conv in (ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes) => rw [cst16_off1b0_eq]
  sym_block to 0x60
  conv =>
    arg 3
    rw [ptsTo_pair128_eq (rb.sp - 208#64 + 32#64) .full, ptsTo_pair128_eq (rb.sp - 208#64 + 80#64) .full,
        ptsTo_affineTable8_eq tablePtr dqTab n0 n1 n2 n3 n4 n5 n6 n7]
    simp only [sxtb_prologue_eq rb.x2 d hx2, sbfx7_prologue_eq rb.x2 d hx2,
      zext64_trunc32_w22, zext64_trunc32_w23, BitVec.add_assoc]
  (conv => arg 4; intro pc'; rw [ptsTo_affineTable8_eq tablePtr dqTab n0 n1 n2 n3 n4 n5 n6 n7])
  apply reaches_bind_regs1; intro rb1 hrb1
  let rb0 := { rb with x0 := outPtr, x1 := tablePtr }
  have hs1 : AffTail rb0 rb1 := by rw [hrb1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hit := @affine_select_iter onExit pl ctx inferInstance
  refine hit outPtr tablePtr dqTab d ⟨1, by decide⟩ (by decide)
    fe51AffineNielsZero n0 rb0 rb1 (hbb_call 0x74 (by decide)) hsp eb0
    (by dsimp only [affAccSlots, fe51AffineNielsZero, fe51One, fe51Zero, ptsToU128, ctx]; sep_cancel; exact Entails.rfl)
    (by rw [hrb1]) (by rw [hrb1]; rfl) (by rw [hrb1]; rfl) (by rw [hrb1])
    (by rw [hrb1]) (by rw [hrb1]; rfl) (by rw [hrb1]) (by rw [hrb1]; rfl)
    (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]; rfl) hs1 fun rb2 x19_2 x20_2 x21_2 x22_2 x23_2 x24_2 x25_2 x26_2 x29_2 sp_2 v2_2 hs2 => ?_
  dsimp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 120#64) dqTab d ⟨2, by decide⟩ (by decide)
    _ n1 rb0 rb2 (hbb_call 0x74 (by decide)) hsp eb1 (by sep_cancel; exact Entails.rfl) x19_2 x20_2 x21_2 x22_2 x23_2 x24_2
    (by simp [x25_2, BitVec.add_assoc]) x26_2 x29_2 sp_2 v2_2 hs2 fun rb3 x19_3 x20_3 x21_3 x22_3 x23_3 x24_3 x25_3 x26_3 x29_3 sp_3 v2_3 hs3 => ?_
  dsimp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 240#64) dqTab d ⟨3, by decide⟩ (by decide)
    _ n2 rb0 rb3 (hbb_call 0x74 (by decide)) hsp eb2 (by sep_cancel; exact Entails.rfl) x19_3 x20_3 x21_3 x22_3 x23_3 x24_3
    (by simp [x25_3, BitVec.add_assoc]) x26_3 x29_3 sp_3 v2_3 hs3 fun rb4 x19_4 x20_4 x21_4 x22_4 x23_4 x24_4 x25_4 x26_4 x29_4 sp_4 v2_4 hs4 => ?_
  dsimp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 360#64) dqTab d ⟨4, by decide⟩ (by decide)
    _ n3 rb0 rb4 (hbb_call 0x74 (by decide)) hsp eb3 (by sep_cancel; exact Entails.rfl) x19_4 x20_4 x21_4 x22_4 x23_4 x24_4
    (by simp [x25_4, BitVec.add_assoc]) x26_4 x29_4 sp_4 v2_4 hs4 fun rb5 x19_5 x20_5 x21_5 x22_5 x23_5 x24_5 x25_5 x26_5 x29_5 sp_5 v2_5 hs5 => ?_
  dsimp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 480#64) dqTab d ⟨5, by decide⟩ (by decide)
    _ n4 rb0 rb5 (hbb_call 0x74 (by decide)) hsp eb4 (by sep_cancel; exact Entails.rfl) x19_5 x20_5 x21_5 x22_5 x23_5 x24_5
    (by simp [x25_5, BitVec.add_assoc]) x26_5 x29_5 sp_5 v2_5 hs5 fun rb6 x19_6 x20_6 x21_6 x22_6 x23_6 x24_6 x25_6 x26_6 x29_6 sp_6 v2_6 hs6 => ?_
  dsimp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 600#64) dqTab d ⟨6, by decide⟩ (by decide)
    _ n5 rb0 rb6 (hbb_call 0x74 (by decide)) hsp eb5 (by sep_cancel; exact Entails.rfl) x19_6 x20_6 x21_6 x22_6 x23_6 x24_6
    (by simp [x25_6, BitVec.add_assoc]) x26_6 x29_6 sp_6 v2_6 hs6 fun rb7 x19_7 x20_7 x21_7 x22_7 x23_7 x24_7 x25_7 x26_7 x29_7 sp_7 v2_7 hs7 => ?_
  dsimp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 720#64) dqTab d ⟨7, by decide⟩ (by decide)
    _ n6 rb0 rb7 (hbb_call 0x74 (by decide)) hsp eb6 (by sep_cancel; exact Entails.rfl) x19_7 x20_7 x21_7 x22_7 x23_7 x24_7
    (by simp [x25_7, BitVec.add_assoc]) x26_7 x29_7 sp_7 v2_7 hs7 fun rb8 x19_8 x20_8 x21_8 x22_8 x23_8 x24_8 x25_8 x26_8 x29_8 sp_8 v2_8 hs8 => ?_
  dsimp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 840#64) dqTab d ⟨8, by decide⟩ (by decide)
    _ n7 rb0 rb8 (hbb_call 0x74 (by decide)) hsp eb7 (by sep_cancel; exact Entails.rfl) x19_8 x20_8 x21_8 x22_8 x23_8 x24_8
    (by simp [x25_8, BitVec.add_assoc]) x26_8 x29_8 sp_8 v2_8 hs8 fun rb9 x19_9 x20_9 x21_9 x22_9 _ _ _ _ x29_9 sp_9 v2_9 hs9 => ?_
  dsimp only [Nat.lt_irrefl, ↓reduceIte]
  have hep := affine_select_epilogue (onExit := onExit) (pl := pl) (ctx := ctx)
    (tabProps := ptsTo tablePtr dqTab (affineNiels51Bytes n0) ∗ ptsTo (tablePtr + 120#64) dqTab (affineNiels51Bytes n1) ∗
      ptsTo (tablePtr + 240#64) dqTab (affineNiels51Bytes n2) ∗ ptsTo (tablePtr + 360#64) dqTab (affineNiels51Bytes n3) ∗
      ptsTo (tablePtr + 480#64) dqTab (affineNiels51Bytes n4) ∗ ptsTo (tablePtr + 600#64) dqTab (affineNiels51Bytes n5) ∗
      ptsTo (tablePtr + 720#64) dqTab (affineNiels51Bytes n6) ∗ ptsTo (tablePtr + 840#64) dqTab (affineNiels51Bytes n7))
    outPtr d P (select8 d fe51AffineNielsZero n0 n1 n2 n3 n4 n5 n6 n7) rb0 rb9
    hro_c0 (hbb_call 0x138 (by decide)) hout_bnd hsp hsp_bound hacc8_val x19_9 x20_9 x21_9 x22_9 x29_9 sp_9 v2_9 hs9
  dsimp only [affSaved208, select8] at hep
  refine Reaches.conseq ?_ (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_perm)) hep
  dsimp only [ptsToU128, ctx]; sep_cancel

theorem affine_lookup_select_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide)
    (hven : ∀ off ∈ affineSelectCallOffsets, pl.veneerAt
      rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id
      off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom pl ∗
        (RODataAtomLoaded cst16_off1b0Atom pl ∗ RODataAtomLoaded cst16_off1c0Atom pl ∗
          CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl))
      (affineLookupSelectSpec outPtr tablePtr dqTab ns P d) :=
  affine_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d
    (by rw [hsym_bb]; exact subtle_black_box_u8_atom_ok onExit pl) hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffine
