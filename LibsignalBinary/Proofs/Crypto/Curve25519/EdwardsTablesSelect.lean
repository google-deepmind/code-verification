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
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffine -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval
meta import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdStep

/-!
# Verification of `LookupTable<ProjectiveNielsPoint>::select` (`EdwardsTablesSelect`)

Proves `proj_lookup_select_atom_ok` (`0-sorry`) for constant-time signed radix-16 lookup over
8 `ProjNiels51` table entries and re-exports `affine_lookup_select_atom_ok` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs SimdRegs AbiCallOk Reaches CalleeSavedPreserved Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
  sepConj_assoc sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edSmul)
open LibsignalBinary.Generated.Crypto (
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  cst16_off1d0Atom cst16_off1e0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51Zero fe51One fe51Sub fe51WeakReduce
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edSignedSmul projNielsTableBytes fe51ProjNielsZero ProjNielsTable8 projLookupSelectSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  SimdLow8 lit_bias16_0 lit_bias16_k lit_mask51 zext64_trunc32_19
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath (
  projNielsNeg selectStep select8 selectProj8_valid selectOutProj selectOutProj_valid
  w22OfByte w23OfByte w24OfByte
  cst16_off1d0_eq cst16_off1e0_eq
  fe51_word64_32 fe51_word128_0 fe51_word128_8 fe51_word128_16 fe51_word128_24
  bv128_lo64 bv128_hi64 bv128_zext64
  bv128_bit_zero bv128_bit_ones bv128_bif_zero bv128_bif_ones bv128_bsl_zero bv128_bsl_ones
  bv64_and_allOnes_lit bv128_and_allOnes_lit bv128_and_pair bv128_xor_pair
  bv64_xor_cancel_left bv64_xor_cancel_right bv128_ext8
  zipSimdLanes_sub_2d zipSimdLanes_usra51_2d dup_2d_const
  ptsTo_projNiels51Bytes_4 ptsTo_projNiels51Bytes_select
  ptsToUninit_160_select
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval (
  zext64_trunc32_w22 zext64_trunc32_w23
  csetLoopW0Fast_byte ubfxSign_fast_byte
  dup_2d_bias16_k dup_2d_mask51 dup_2d_ones dup_2d_zero
  getSimdLane_64_1 truncate64_zext128
  bv128_ext8_zero_l bv128_ext8_zero_r bv128_ext8_zero_both sub_bias2_mask51_eq
  simdLow8_of_csp reaches_bind_regs1
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdStep (selectBlockTac)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffine (
  with_roData_ptsTo branch_k_lt8_absurd
  sxtb_prologue_eq sbfx7_prologue_eq simdUsra64_51_append
  bv128_ext8_any bv128_hi64_128 bv_trunc64_zero bv_shr64_trunc64_zero
  bv64_xor_self_left word128_4x64_16
  finish_sret ptsTo_pair128_eq ptsToU128_leBytes64_pair
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffine (
  affineSelectCallOffsets affine_lookup_select_atom_ok_of_bb affine_lookup_select_atom_ok
)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

@[expose] def projSelectCallOffsets : List Nat := [0x80, 0x16c]

/-! ## 1. Stack Accumulator & 8-Entry Table Layout -/

private theorem ptsToUninit_256_prologue (ptr : BitVec 64) :
    ptsToUninit ptr 256 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 32 ∗ ptsToUninit (ptr + 48#64) 32 ∗
       ptsToUninit (ptr + 80#64) 16 ∗ ptsToUninit (ptr + 96#64) 32 ∗
       ptsToUninit (ptr + 128#64) 16 ∗ ptsToUninit (ptr + 144#64) 16 ∗
       ptsToUninit (ptr + 160#64) 16 ∗ ptsToUninit (ptr + 176#64) 8 ∗ ptsToUninit (ptr + 184#64) 8 ∗
       ptsToUninit (ptr + 192#64) 16 ∗ ptsToUninit (ptr + 208#64) 16 ∗
       ptsToUninit (ptr + 224#64) 16 ∗ ptsToUninit (ptr + 240#64) 16) := by
  have u := @Carbon.ptsToUninit_add ptr
  rw [u (by decide : 240 + 16 ≤ _), u (by decide : 224 + 16 ≤ _), u (by decide : 208 + 16 ≤ _),
      u (by decide : 192 + 16 ≤ _), u (by decide : 184 + 8 ≤ _), u (by decide : 176 + 8 ≤ _),
      u (by decide : 160 + 16 ≤ _), u (by decide : 144 + 16 ≤ _), u (by decide : 128 + 16 ≤ _),
      u (by decide : 96 + 32 ≤ _), u (by decide : 80 + 16 ≤ _), u (by decide : 48 + 32 ≤ _),
      u (by decide : 16 + 32 ≤ _)]
  simp only [sepConj_assoc]

private theorem ptsTo_projTable8_eq (ptr : BitVec 64) (dq : Dfrac)
    (n0 n1 n2 n3 n4 n5 n6 n7 : ProjNiels51) :
    ptsTo ptr dq (projNielsTableBytes [n0, n1, n2, n3, n4, n5, n6, n7]) =
      (ptsTo ptr dq (projNiels51Bytes n0) ∗
       ptsTo (ptr + 160#64) dq (projNiels51Bytes n1) ∗
       ptsTo (ptr + 320#64) dq (projNiels51Bytes n2) ∗
       ptsTo (ptr + 480#64) dq (projNiels51Bytes n3) ∗
       ptsTo (ptr + 640#64) dq (projNiels51Bytes n4) ∗
       ptsTo (ptr + 800#64) dq (projNiels51Bytes n5) ∗
       ptsTo (ptr + 960#64) dq (projNiels51Bytes n6) ∗
       ptsTo (ptr + 1120#64) dq (projNiels51Bytes n7)) := by
  have hcons (p : BitVec 64) (x : ProjNiels51) (xs : List ProjNiels51)
      (h : xs.length ≤ 7) :
      ptsTo p dq ((x :: xs).flatMap projNiels51Bytes) =
        (ptsTo p dq (projNiels51Bytes x) ∗ ptsTo (p + 160#64) dq (xs.flatMap projNiels51Bytes)) := by
    have hlen : (xs.flatMap projNiels51Bytes).length = 160 * xs.length := by
      induction xs with
      | nil => simp
      | cons y ys ih => simp [List.flatMap_cons, ih (by simp at h; omega)]; omega
    change ptsTo p dq (projNiels51Bytes x ++ xs.flatMap projNiels51Bytes) = _
    rw [Carbon.ptsTo_append (by rw [EdwardsDefs.length_projNiels51Bytes, hlen]; omega),
        EdwardsDefs.length_projNiels51Bytes]
  dsimp only [projNielsTableBytes]
  rw [hcons ptr n0 _ (by simp), hcons _ n1 _ (by simp), hcons _ n2 _ (by simp),
      hcons _ n3 _ (by simp), hcons _ n4 _ (by simp), hcons _ n5 _ (by simp),
      hcons _ n6 _ (by simp)]
  change _ = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, BitVec.add_assoc, BitVec.reduceAdd]

private def projAccSlotsCore (spF : BitVec 64) (acc : ProjNiels51) : SepProp :=
  ptsToU128 spF .full (acc.T2d.l3 ++ acc.T2d.l2) ∗
  ptsToU128 (spF + 16#64) .full (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) ∗
  ptsToU128 (spF + 32#64) .full (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ∗
  ptsToU128 (spF + 48#64) .full (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2) ∗
  ptsToU128 (spF + 64#64) .full (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ∗
  ptsToU128 (spF + 80#64) .full (acc.Z.l1 ++ acc.Z.l0) ∗
  ptsToU128 (spF + 96#64) .full (acc.T2d.l4 ++ acc.T2d.l3) ∗
  ptsToU128 (spF + 112#64) .full (acc.T2d.l2 ++ acc.T2d.l1) ∗
  ptsToU128 (spF + 128#64) .full (acc.Z.l3 ++ acc.Z.l2)

private def projAccSlotsPre (spF : BitVec 64) (acc : ProjNiels51) : SepProp :=
  projAccSlotsCore spF acc ∗ ptsToUninit (spF + 144#64) 16

private def projAccSlotsExit (spF : BitVec 64) (acc : ProjNiels51) : SepProp :=
  projAccSlotsCore spF acc ∗ ptsToU128 (spF + 144#64) .full (acc.T2d.l1 ++ acc.T2d.l0)

private def projSaved256 (rb0 : MachineRegs) : SepProp :=
  let spF := rb0.sp - 256#64
  ptsTo (spF + 160#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsToU64 (spF + 176#64) .full rb0.x27 ∗
  ptsToUninit (spF + 184#64) 8 ∗
  ptsTo (spF + 192#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (spF + 208#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (spF + 224#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (spF + 240#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

private def ProjTail (rb0 rb : MachineRegs) : Prop :=
  rb.x28 = rb0.x28 ∧ SimdLow8 rb0 rb

/-! ## 2. Single-Iteration Loop Step (`+0x06c .. +0x160`) -/

private abbrev projSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom

private theorem forget_proj_slot144 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C S0 D E : SepProp} {addr : BitVec 64} (v : BitVec 128) {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ (S0 ∗ ptsToUninit addr 16) ∗ D ∗ E) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (S0 ∗ ptsToU128 addr .full v) ∗ D ∗ E) post := by
  refine Reaches.bupd_left ?_ h
  dsimp only [ptsToU128]; sep_frame <;> simp [Carbon.length_leBytes128]

private def ProjIterCont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx rest : SepProp) (post : BitVec 64 → SepProp)
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac) (d : BitVec 8)
    (k : Fin 9) (acc nk : ProjNiels51) (rb0 : MachineRegs) : Prop :=
  ∀ rbNext : MachineRegs,
    rbNext.x19 = outPtr →
    rbNext.x20 = (selectStep d k.val acc nk).Z.l4 →
    rbNext.x21 = (selectStep d k.val acc nk).Y_plus_X.l4 →
    rbNext.x22 = (selectStep d k.val acc nk).Y_minus_X.l4 →
    rbNext.x23 = w22OfByte d →
    rbNext.x24 = w23OfByte d →
    rbNext.x25 = w24OfByte d →
    rbNext.x26 = entryPtr + 288#64 →
    rbNext.x27 = BitVec.ofNat 64 (k.val + 1) →
    rbNext.x29 = rb0.sp - 256#64 + 160#64 →
    rbNext.sp = rb0.sp - 256#64 →
    rbNext.simd.v2 = (selectStep d k.val acc nk).T2d.l1 ++ (selectStep d k.val acc nk).T2d.l0 →
    ProjTail rb0 rbNext →
    Reaches onExit
      (if k.val < 8 then pl.atomAddr projSelAtom.id + 0x6c#64 else pl.atomAddr projSelAtom.id + 0x164#64)
      ((CodeAtomLoaded projSelAtom pl ∗ ctx) ∗
       regsOwn rbNext ∗ StackBelow (rb0.sp - 256#64) 16 ∗
       (if k.val < 8 then
          projAccSlotsPre (rb0.sp - 256#64) (selectStep d k.val acc nk)
        else
          projAccSlotsExit (rb0.sp - 256#64) (selectStep d k.val acc nk)) ∗
       ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ rest)
      post

set_option maxHeartbeats 400000 in
private theorem proj_select_iter_miss {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rest : SepProp} {post : BitVec 64 → SepProp}
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac) (d : BitVec 8)
    (k : Fin 9) (hk1 : 1 ≤ k.val) (acc nk : ProjNiels51) (rb0 rb : MachineRegs)
    (hbb : AbiCallOk onExit
      (pl.callTarget projSelAtom.id 0x80
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hent_bnd : entryPtr.toNat + 160 ≤ 2 ^ 64)
    (heq : (d.toInt.natAbs == k.val) = false)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4)
    (hx21 : rb.x21 = acc.Y_plus_X.l4) (hx22 : rb.x22 = acc.Y_minus_X.l4)
    (hx23 : rb.x23 = w22OfByte d) (hx24 : rb.x24 = w23OfByte d) (hx25 : rb.x25 = w24OfByte d)
    (hx26 : rb.x26 = entryPtr + 128#64) (hx27 : rb.x27 = BitVec.ofNat 64 k.val)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv2 : rb.simd.v2 = acc.T2d.l1 ++ acc.T2d.l0) (htail : ProjTail rb0 rb)
    (hcont : ProjIterCont onExit pl ctx rest post outPtr entryPtr dqTab d k acc nk rb0) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x6c#64)
      ((CodeAtomLoaded projSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsPre (rb0.sp - 256#64) acc ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ rest)
      post := by
  dsimp only [ProjIterCont] at hcont; dsimp only [projAccSlotsPre, projAccSlotsCore]
  obtain ⟨hx28, hsimd⟩ := htail
  have hrb : rb = { rb with
      x19 := outPtr, x20 := acc.Z.l4, x21 := acc.Y_plus_X.l4, x22 := acc.Y_minus_X.l4,
      x23 := w22OfByte d, x24 := w23OfByte d, x25 := w24OfByte d,
      x26 := entryPtr + 128#64, x27 := BitVec.ofNat 64 k.val, x28 := rb0.x28,
      x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with v2 := acc.T2d.l1 ++ acc.T2d.l0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, _, sp, _, _, simd⟩
    rcases simd with ⟨_, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp hv2
    subst hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp hv2; rfl
  rw [hrb]; clear hrb
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hent_lit : entryPtr.toNat ≤ 18446744073709551456 := by omega
  have hent40 : (entryPtr + 40#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hent80 : (entryPtr + 80#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hent120 : (entryPtr + 120#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  sym_block; sym_call hbb
  sym_open_inv as ⟨hx0_ret⟩
  have hx0_eq : rb_ret.x0 = 0#64 := by rw [hx0_ret.trans (csetLoopW0Fast_byte k hk1 d), heq]; rfl
  have hsimd_ret : SimdLow8 rb0 rb_ret := flip simdLow8_of_csp hcs hsimd
  have hrb_ret : rb_ret = { rb_ret with x0 := 0#64 } := by
    cases rb_ret; dsimp only at hx0_eq; subst hx0_eq; rfl
  rw [hrb_ret]; clear hrb_ret hx0_eq hx0_ret hcs; dsimp only
  conv in (ptsTo entryPtr dqTab (projNiels51Bytes nk)) =>
    rw [ptsTo_projNiels51Bytes_4 entryPtr dqTab nk]; dsimp only [fe51Bytes]
  have hk_add : BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (k.val + 1) := by
    apply BitVec.eq_of_toNat_eq; have := k.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  select_block to 0x160
  conv =>
    arg 3
    simp only [dup_2d_const, dup_2d_zero, bv128_bit_zero, bv64_and_allOnes_lit,
      BitVec.and_zero, BitVec.zero_or, BitVec.xor_zero, BitVec.add_assoc, hk_add]
  sep_rw [(ptsTo_projNiels51Bytes_4 entryPtr dqTab nk).symm]
  have hs_step : selectStep d k.val acc nk = acc := by simp [selectStep, heq]
  rw [hs_step] at hcont
  by_cases hk8 : k.val < 8
  · simp only [hk8, ↓reduceIte] at hcont
    sym_branch hbr
    · apply reaches_bind_regs1; intro rbN hrbN
      have hstep := hcont rbN (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
        (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
        (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; exact ⟨rfl, hsimd_ret⟩)
      dsimp only [projAccSlotsPre] at hstep
      have hstep' := forget_proj_slot144 (acc.T2d.l1 ++ acc.T2d.l0) hstep
      dsimp only [projAccSlotsCore] at hstep'
      exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm) hstep'
    · exact False.elim (branch_k_lt8_absurd k hk8 hbr)
  · have hk8_eq : k = ⟨8, by decide⟩ := by ext; simp; have := k.isLt; omega
    subst hk8_eq; simp only [Nat.lt_irrefl, ↓reduceIte] at hcont
    sym_block to 0x164
    apply reaches_bind_regs1; intro rbN hrbN
    have hstep := hcont rbN (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; exact ⟨rfl, hsimd_ret⟩)
    dsimp only [projAccSlotsExit, projAccSlotsCore] at hstep
    exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm) hstep

set_option maxHeartbeats 400000 in
private theorem proj_select_iter_hit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rest : SepProp} {post : BitVec 64 → SepProp}
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac) (d : BitVec 8)
    (k : Fin 9) (hk1 : 1 ≤ k.val) (acc nk : ProjNiels51) (rb0 rb : MachineRegs)
    (hbb : AbiCallOk onExit
      (pl.callTarget projSelAtom.id 0x80
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hent_bnd : entryPtr.toNat + 160 ≤ 2 ^ 64)
    (heq : (d.toInt.natAbs == k.val) = true)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4)
    (hx21 : rb.x21 = acc.Y_plus_X.l4) (hx22 : rb.x22 = acc.Y_minus_X.l4)
    (hx23 : rb.x23 = w22OfByte d) (hx24 : rb.x24 = w23OfByte d) (hx25 : rb.x25 = w24OfByte d)
    (hx26 : rb.x26 = entryPtr + 128#64) (hx27 : rb.x27 = BitVec.ofNat 64 k.val)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv2 : rb.simd.v2 = acc.T2d.l1 ++ acc.T2d.l0) (htail : ProjTail rb0 rb)
    (hcont : ProjIterCont onExit pl ctx rest post outPtr entryPtr dqTab d k acc nk rb0) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x6c#64)
      ((CodeAtomLoaded projSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsPre (rb0.sp - 256#64) acc ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ rest)
      post := by
  dsimp only [ProjIterCont] at hcont; dsimp only [projAccSlotsPre, projAccSlotsCore]
  obtain ⟨hx28, hsimd⟩ := htail
  have hrb : rb = { rb with
      x19 := outPtr, x20 := acc.Z.l4, x21 := acc.Y_plus_X.l4, x22 := acc.Y_minus_X.l4,
      x23 := w22OfByte d, x24 := w23OfByte d, x25 := w24OfByte d,
      x26 := entryPtr + 128#64, x27 := BitVec.ofNat 64 k.val, x28 := rb0.x28,
      x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with v2 := acc.T2d.l1 ++ acc.T2d.l0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, _, sp, _, _, simd⟩
    rcases simd with ⟨_, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp hv2
    subst hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp hv2; rfl
  rw [hrb]; clear hrb
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hent_lit : entryPtr.toNat ≤ 18446744073709551456 := by omega
  have hent40 : (entryPtr + 40#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hent80 : (entryPtr + 80#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hent120 : (entryPtr + 120#64).toNat ≤ 18446744073709551576 := by
    have := entryPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  sym_block; sym_call hbb
  sym_open_inv as ⟨hx0_ret⟩
  have hx0_eq : rb_ret.x0 = 1#64 := by rw [hx0_ret.trans (csetLoopW0Fast_byte k hk1 d), heq]; rfl
  have hsimd_ret : SimdLow8 rb0 rb_ret := flip simdLow8_of_csp hcs hsimd
  have hrb_ret : rb_ret = { rb_ret with x0 := 1#64 } := by
    cases rb_ret; dsimp only at hx0_eq; subst hx0_eq; rfl
  rw [hrb_ret]; clear hrb_ret hx0_eq hx0_ret hcs; dsimp only
  conv in (ptsTo entryPtr dqTab (projNiels51Bytes nk)) =>
    rw [ptsTo_projNiels51Bytes_4 entryPtr dqTab nk]; dsimp only [fe51Bytes]
  have hk_add : BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (k.val + 1) := by
    apply BitVec.eq_of_toNat_eq; have := k.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  select_block to 0x160
  conv =>
    arg 3
    simp only [dup_2d_const, dup_2d_ones, bv128_bit_ones, bv64_and_allOnes_lit, BitVec.and_zero, BitVec.or_zero,
      word128_4x64_16, fe51_word64_32, fe51_word128_0, fe51_word128_8, fe51_word128_16, fe51_word128_24,
      BitVec.add_assoc, hk_add]
  sep_rw [(ptsTo_projNiels51Bytes_4 entryPtr dqTab nk).symm]
  have hs_step : selectStep d k.val acc nk = nk := by simp [selectStep, heq]
  rw [hs_step] at hcont
  by_cases hk8 : k.val < 8
  · simp only [hk8, ↓reduceIte] at hcont
    sym_branch hbr
    · apply reaches_bind_regs1; intro rbN hrbN
      have hstep := hcont rbN (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
        (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
        (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; exact ⟨rfl, hsimd_ret⟩)
      dsimp only [projAccSlotsPre] at hstep
      have hstep' := forget_proj_slot144 (nk.T2d.l1 ++ nk.T2d.l0) hstep
      dsimp only [projAccSlotsCore] at hstep'
      exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm) hstep'
    · exact False.elim (branch_k_lt8_absurd k hk8 hbr)
  · have hk8_eq : k = ⟨8, by decide⟩ := by ext; simp; have := k.isLt; omega
    subst hk8_eq; simp only [Nat.lt_irrefl, ↓reduceIte] at hcont
    sym_block to 0x164
    apply reaches_bind_regs1; intro rbN hrbN
    have hstep := hcont rbN (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; exact ⟨rfl, hsimd_ret⟩)
    dsimp only [projAccSlotsExit, projAccSlotsCore] at hstep
    exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm) hstep

private theorem proj_select_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {P_all rest : SepProp} {post : BitVec 64 → SepProp}
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac) (d : BitVec 8)
    (k : Fin 9) (hk1 : 1 ≤ k.val) (acc nk : ProjNiels51) (rb0 rb : MachineRegs)
    (hbb : AbiCallOk onExit
      (pl.callTarget projSelAtom.id 0x80
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hent_bnd : entryPtr.toNat + 160 ≤ 2 ^ 64)
    (hp : P_all ⊢ (CodeAtomLoaded projSelAtom pl ∗ ctx) ∗ regsOwn rb ∗
      StackBelow (rb0.sp - 256#64) 16 ∗ projAccSlotsPre (rb0.sp - 256#64) acc ∗
      ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ rest)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4)
    (hx21 : rb.x21 = acc.Y_plus_X.l4) (hx22 : rb.x22 = acc.Y_minus_X.l4)
    (hx23 : rb.x23 = w22OfByte d) (hx24 : rb.x24 = w23OfByte d) (hx25 : rb.x25 = w24OfByte d)
    (hx26 : rb.x26 = entryPtr + 128#64) (hx27 : rb.x27 = BitVec.ofNat 64 k.val)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv2 : rb.simd.v2 = acc.T2d.l1 ++ acc.T2d.l0) (htail : ProjTail rb0 rb)
    (hcont : ProjIterCont onExit pl ctx rest post outPtr entryPtr dqTab d k acc nk rb0) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x6c#64) P_all post := by
  refine Reaches.mono_pre hp ?_
  cases heq : (d.toInt.natAbs == k.val)
  · exact proj_select_iter_miss outPtr entryPtr dqTab d k hk1 acc nk rb0 rb hbb hsp_al
      hent_bnd heq hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 hsp hv2 htail hcont
  · exact proj_select_iter_hit outPtr entryPtr dqTab d k hk1 acc nk rb0 rb hbb hsp_al
      hent_bnd heq hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 hsp hv2 htail hcont

/-! ## 3. Post-Loop Conditional Negation & Return (`+0x164 .. +0x290`) -/

private theorem proj_select_neg_1bc_rb_eq (outPtr : BitVec 64) (acc : ProjNiels51)
    (rb0 rb : MachineRegs)
    (hx8 : rb.x8 = 1#64) (hx9 : rb.x9 = BitVec.allOnes 64)
    (hx10 : rb.x10 = acc.Y_plus_X.l4 ^^^ acc.Y_minus_X.l4)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx21 : rb.x21 = acc.Y_plus_X.l4)
    (hx23 : rb.x23 = acc.T2d.l0) (hx28 : rb.x28 = rb0.x28)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ^^^ (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2))
    (hv1 : rb.simd.v1 = bias16_k ++ bias16_k)
    (hv2 : rb.simd.v2 = bias16_k ++ bias16_0)
    (hv3 : rb.simd.v3 = BitVec.allOnes 128)
    (hv4 : rb.simd.v4 = (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ^^^ (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0))
    (hv5 : rb.simd.v5 = mask51 ++ mask51)
    (hv6 : rb.simd.v6 = acc.T2d.l1 ++ acc.T2d.l0)
    (hv16 : rb.simd.v16 = BitVec.zeroExtend 128 acc.Y_minus_X.l4)
    (hv17 : rb.simd.v17 = acc.T2d.l3 ++ acc.T2d.l2)
    (hv18 : rb.simd.v18 = acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv20 : rb.simd.v20 = acc.T2d.l2 ++ acc.T2d.l1)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (hv22 : rb.simd.v22 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv23 : rb.simd.v23 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) :
    rb = { rb with
      x8 := 1#64, x9 := BitVec.allOnes 64, x10 := acc.Y_plus_X.l4 ^^^ acc.Y_minus_X.l4,
      x19 := outPtr, x20 := acc.Z.l4, x21 := acc.Y_plus_X.l4, x23 := acc.T2d.l0,
      x28 := rb0.x28, x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with
        v0 := (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ^^^ (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2),
        v1 := bias16_k ++ bias16_k, v2 := bias16_k ++ bias16_0, v3 := BitVec.allOnes 128,
        v4 := (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ^^^ (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0),
        v5 := mask51 ++ mask51, v6 := acc.T2d.l1 ++ acc.T2d.l0,
        v16 := BitVec.zeroExtend 128 acc.Y_minus_X.l4,
        v17 := acc.T2d.l3 ++ acc.T2d.l2,
        v18 := acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2,
        v19 := acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2,
        v20 := acc.T2d.l2 ++ acc.T2d.l1,
        v21 := acc.T2d.l4 ++ acc.T2d.l3,
        v22 := acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0,
        v23 := acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0 } } := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8, x9, x10, _, _, _, _, _, _, _, _,
    x19, x20, x21, _, x23, _, _, _, _, x28, x29, _, sp, _, _, simd⟩
  rcases simd with ⟨v0, v1, v2, v3, v4, v5, v6, _, _, _, _, _, _, _, _, _,
    v16, v17, v18, v19, v20, v21, v22, v23, _, _, _, _, _, _, _, _⟩
  dsimp only at hx8 hx9 hx10 hx19 hx20 hx21 hx23 hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23
  subst hx8 hx9 hx10 hx19 hx20 hx21 hx23 hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23; rfl

private theorem proj_select_neg_220_rb_eq (outPtr : BitVec 64) (acc : ProjNiels51)
    (rb0 rb : MachineRegs)
    (hx8 : rb.x8 = 1#64) (hx9 : rb.x9 = BitVec.allOnes 64)
    (hx10 : rb.x10 = (bias16_k - acc.T2d.l4) >>> 51)
    (hx11 : rb.x11 = acc.Y_minus_X.l4)
    (hx12 : rb.x12 = 2251799813684944#64 - acc.T2d.l0)
    (hx13 : rb.x13 = BitVec.zeroExtend 64 (BitVec.truncate 32 19#64))
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx21 : rb.x21 = acc.Y_plus_X.l4)
    (hx23 : rb.x23 = acc.T2d.l0) (hx28 : rb.x28 = rb0.x28)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = (acc.Y_plus_X.l2 ^^^ acc.Y_minus_X.l2) ++ (acc.Y_plus_X.l1 ^^^ acc.Y_minus_X.l1))
    (hv1 : rb.simd.v1 = acc.Z.l1 ++ acc.Z.l0)
    (hv2 : rb.simd.v2 = acc.Z.l3 ++ acc.Z.l2)
    (hv3 : rb.simd.v3 = BitVec.allOnes 128)
    (hv4 : rb.simd.v4 = (acc.Y_plus_X.l1 ^^^ acc.Y_minus_X.l1) ++ (acc.Y_plus_X.l0 ^^^ acc.Y_minus_X.l0))
    (hv5 : rb.simd.v5 =
      (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
      (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)))
    (hv6 : rb.simd.v6 =
      (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
      (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)))
    (hv7 : rb.simd.v7 = acc.Y_minus_X.l4 ++ acc.Y_minus_X.l3)
    (hv16 : rb.simd.v16 = (acc.Y_plus_X.l4 ^^^ acc.Y_minus_X.l4) ++ (acc.Y_plus_X.l3 ^^^ acc.Y_minus_X.l3))
    (hv17 : rb.simd.v17 = acc.Y_minus_X.l2 ++ acc.Y_minus_X.l1)
    (hv18 : rb.simd.v18 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv20 : rb.simd.v20 = acc.T2d.l2 ++ acc.T2d.l1)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (hv22 : rb.simd.v22 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv23 : rb.simd.v23 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) :
    rb = { rb with
      x8 := 1#64, x9 := BitVec.allOnes 64, x10 := (bias16_k - acc.T2d.l4) >>> 51,
      x11 := acc.Y_minus_X.l4, x12 := 2251799813684944#64 - acc.T2d.l0,
      x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 19#64),
      x19 := outPtr, x20 := acc.Z.l4, x21 := acc.Y_plus_X.l4, x23 := acc.T2d.l0,
      x28 := rb0.x28, x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with
        v0 := (acc.Y_plus_X.l2 ^^^ acc.Y_minus_X.l2) ++ (acc.Y_plus_X.l1 ^^^ acc.Y_minus_X.l1),
        v1 := acc.Z.l1 ++ acc.Z.l0, v2 := acc.Z.l3 ++ acc.Z.l2,
        v3 := BitVec.allOnes 128,
        v4 := (acc.Y_plus_X.l1 ^^^ acc.Y_minus_X.l1) ++ (acc.Y_plus_X.l0 ^^^ acc.Y_minus_X.l0),
        v5 := (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
              (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)),
        v6 := (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
              (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)),
        v7 := acc.Y_minus_X.l4 ++ acc.Y_minus_X.l3,
        v16 := (acc.Y_plus_X.l4 ^^^ acc.Y_minus_X.l4) ++ (acc.Y_plus_X.l3 ^^^ acc.Y_minus_X.l3),
        v17 := acc.Y_minus_X.l2 ++ acc.Y_minus_X.l1,
        v18 := acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2,
        v19 := acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2,
        v20 := acc.T2d.l2 ++ acc.T2d.l1,
        v21 := acc.T2d.l4 ++ acc.T2d.l3,
        v22 := acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0,
        v23 := acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0 } } := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8, x9, x10, x11, x12, x13, _, _, _, _, _,
    x19, x20, x21, _, x23, _, _, _, _, x28, x29, _, sp, _, _, simd⟩
  rcases simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, _, _, _, _, _, _, _,
    v16, v17, v18, v19, v20, v21, v22, v23, _, _, _, _, _, _, _, _⟩
  dsimp only at hx8 hx9 hx10 hx11 hx12 hx13 hx19 hx20 hx21 hx23 hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23
  subst hx8 hx9 hx10 hx11 hx12 hx13 hx19 hx20 hx21 hx23 hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23; rfl

private theorem proj_select_out_lit {outPtr : BitVec 64} (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64) :
    outPtr.toNat ≤ 18446744073709551456 := by omega

private theorem csp_of_mk {rb0 : MachineRegs}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
     x30 pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    (hv8 : v8.truncate 64 = rb0.simd.v8.truncate 64)
    (hv9 : v9.truncate 64 = rb0.simd.v9.truncate 64)
    (hv10 : v10.truncate 64 = rb0.simd.v10.truncate 64)
    (hv11 : v11.truncate 64 = rb0.simd.v11.truncate 64)
    (hv12 : v12.truncate 64 = rb0.simd.v12.truncate 64)
    (hv13 : v13.truncate 64 = rb0.simd.v13.truncate 64)
    (hv14 : v14.truncate 64 = rb0.simd.v14.truncate 64)
    (hv15 : v15.truncate 64 = rb0.simd.v15.truncate 64) :
    CalleeSavedPreserved rb0
      (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
        rb0.x19 rb0.x20 rb0.x21 rb0.x22 rb0.x23 rb0.x24 rb0.x25 rb0.x26 rb0.x27 rb0.x28 rb0.x29
        x30 rb0.sp pstate fpsr
        (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
          v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩

private theorem reaches_ret_of_mk {onExit : ProcessOutcome → Prop} {pc targetPc : BitVec 64}
    {rb0 : MachineRegs} {C1 C2 R : SepProp} {Q : MachineRegs → SepProp}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
     x30 pstate fpsr}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    (hpc : pc = targetPc)
    (hv8 : v8.truncate 64 = rb0.simd.v8.truncate 64)
    (hv9 : v9.truncate 64 = rb0.simd.v9.truncate 64)
    (hv10 : v10.truncate 64 = rb0.simd.v10.truncate 64)
    (hv11 : v11.truncate 64 = rb0.simd.v11.truncate 64)
    (hv12 : v12.truncate 64 = rb0.simd.v12.truncate 64)
    (hv13 : v13.truncate 64 = rb0.simd.v13.truncate 64)
    (hv14 : v14.truncate 64 = rb0.simd.v14.truncate 64)
    (hv15 : v15.truncate 64 = rb0.simd.v15.truncate 64)
    (hframe : ∀ rb : MachineRegs, (C1 ∗ C2 ∗ regsOwn rb ∗ R) ⊢ Carbon.bupd (regsOwn rb ∗ Q rb)) :
    Reaches onExit pc
      (C1 ∗ C2 ∗
        regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
          rb0.x19 rb0.x20 rb0.x21 rb0.x22 rb0.x23 rb0.x24 rb0.x25 rb0.x26 rb0.x27 rb0.x28 rb0.x29
          x30 rb0.sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗ R)
      (fun pc' => ⌜pc' = targetPc⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ Q rb') :=
  Reaches.ret hpc (csp_of_mk hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15) (hframe _)

private theorem projNielsNeg_eq_mk (acc : ProjNiels51) :
    projNielsNeg acc =
      ⟨acc.Y_minus_X, acc.Y_plus_X, acc.Z,
       ⟨((bias16_0 - acc.T2d.l0) &&& mask51) + ((bias16_k - acc.T2d.l4) >>> 51) * 19#64,
        ((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51),
        ((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51),
        ((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51),
        ((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)⟩⟩ := by
  dsimp only [projNielsNeg, fe51Sub, fe51WeakReduce, fe51Zero]
  simp only [BitVec.zero_add]

private def projOutSlots250 (outPtr : BitVec 64) (acc : ProjNiels51) : SepProp :=
  ptsTo (outPtr + 80#64) .full (Arm64.leBytes128 (acc.Z.l1 ++ acc.Z.l0) ++ Arm64.leBytes128 (acc.Z.l3 ++ acc.Z.l2)) ∗
  ptsTo (outPtr + 32#64) .full (Arm64.leBytes64 acc.Y_minus_X.l4) ∗
  ptsToUninit outPtr 32 ∗
  ptsToUninit (outPtr + 40#64) 8 ∗
  ptsToUninit (outPtr + 48#64) 32 ∗
  ptsToUninit (outPtr + 112#64) 16 ∗
  ptsToUninit (outPtr + 128#64) 32

private theorem proj_select_neg_250_rb_eq (outPtr : BitVec 64) (acc : ProjNiels51)
    (rb0 rb : MachineRegs)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = BitVec.allOnes 64)
    (hx10 : rb.x10 = ((bias16_0 - acc.T2d.l0) &&& mask51) + ((bias16_k - acc.T2d.l4) >>> 51) * 19#64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx28 : rb.x28 = rb0.x28)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = acc.Y_plus_X.l2 ++ acc.Y_plus_X.l1)
    (hv1 : rb.simd.v1 =
      (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
      (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)))
    (hv3 : rb.simd.v3 = BitVec.allOnes 128)
    (hv4 : rb.simd.v4 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv5 : rb.simd.v5 =
      (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
      (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)))
    (hv7 : rb.simd.v7 = acc.Y_plus_X.l4 ++ acc.Y_plus_X.l3)
    (hv18 : rb.simd.v18 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3) :
    rb = { rb with
      x8 := 0#64, x9 := BitVec.allOnes 64,
      x10 := ((bias16_0 - acc.T2d.l0) &&& mask51) + ((bias16_k - acc.T2d.l4) >>> 51) * 19#64,
      x19 := outPtr, x20 := acc.Z.l4,
      x28 := rb0.x28, x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with
        v0 := acc.Y_plus_X.l2 ++ acc.Y_plus_X.l1,
        v1 := (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
              (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)),
        v3 := BitVec.allOnes 128,
        v4 := acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0,
        v5 := (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
              (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)),
        v7 := acc.Y_plus_X.l4 ++ acc.Y_plus_X.l3,
        v18 := acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2,
        v19 := acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0,
        v21 := acc.T2d.l4 ++ acc.T2d.l3 } } := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8, x9, x10, _, _, _, _, _, _, _, _,
    x19, x20, _, _, _, _, _, _, _, x28, x29, _, sp, _, _, simd⟩
  rcases simd with ⟨v0, v1, _, v3, v4, v5, _, v7, _, _, _, _, _, _, _, _,
    _, _, v18, v19, _, v21, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx8 hx9 hx10 hx19 hx20 hx28 hx29 hsp hv0 hv1 hv3 hv4 hv5 hv7 hv18 hv19 hv21
  subst hx8 hx9 hx10 hx19 hx20 hx28 hx29 hsp hv0 hv1 hv3 hv4 hv5 hv7 hv18 hv19 hv21; rfl

set_option maxHeartbeats 400000 in
private theorem proj_select_epilogue_neg_250 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tabProps : SepProp}
    (outPtr : BitVec 64) (acc : ProjNiels51) (rb0 rb : MachineRegs)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bnd : 256 ≤ rb0.sp.toNat)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = BitVec.allOnes 64)
    (hx10 : rb.x10 = ((bias16_0 - acc.T2d.l0) &&& mask51) + ((bias16_k - acc.T2d.l4) >>> 51) * 19#64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = acc.Y_plus_X.l2 ++ acc.Y_plus_X.l1)
    (hv1 : rb.simd.v1 =
      (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
      (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)))
    (hv3 : rb.simd.v3 = BitVec.allOnes 128)
    (hv4 : rb.simd.v4 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv5 : rb.simd.v5 =
      (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
      (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)))
    (hv7 : rb.simd.v7 = acc.Y_plus_X.l4 ++ acc.Y_plus_X.l3)
    (hv18 : rb.simd.v18 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (htail : ProjTail rb0 rb) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x250#64)
      (CodeAtomLoaded projSelAtom pl ∗ regsOwn rb ∗
       StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsExit (rb0.sp - 256#64) acc ∗ projSaved256 rb0 ∗
       projOutSlots250 outPtr acc ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 272 ∗
          ptsTo outPtr .full (projNiels51Bytes (projNielsNeg acc)) ∗ tabProps) := by
  dsimp only [projOutSlots250, projAccSlotsExit, projAccSlotsCore, projSaved256]
  obtain ⟨hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := htail
  rw [proj_select_neg_250_rb_eq outPtr acc rb0 rb hx8 hx9 hx10 hx19 hx20 hx28 hx29 hsp
    hv0 hv1 hv3 hv4 hv5 hv7 hv18 hv19 hv21]
  have hout_lit : outPtr.toNat ≤ 18446744073709551456 := proj_select_out_lit hout_bnd
  select_block
  sym_stack_free
  conv in (ptsTo outPtr .full (projNiels51Bytes (projNielsNeg acc))) =>
    rw [projNielsNeg_eq_mk acc, ptsTo_projNiels51Bytes_select]
  conv in (Arm64.leBytes64 (BitVec.truncate 64 (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0))) =>
    rw [bv128_lo64]
  conv in (Arm64.leBytes128
      (((((((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
         (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51))) ^^^
        (acc.T2d.l4 ++ acc.T2d.l3)) &&&
       340282366920938463463374607431768211455#128) ^^^
      (acc.T2d.l4 ++ acc.T2d.l3))) =>
    rw [bv128_bsl_ones]
  refine reaches_ret_of_mk rfl hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 fun _ => ?_
  sep_frame

set_option maxHeartbeats 400000 in
private theorem proj_select_epilogue_neg_220 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tabProps : SepProp}
    (outPtr : BitVec 64) (acc : ProjNiels51) (rb0 rb : MachineRegs)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 256 ≤ rb0.sp.toNat)
    (hx8 : rb.x8 = 1#64) (hx9 : rb.x9 = BitVec.allOnes 64)
    (hx10 : rb.x10 = (bias16_k - acc.T2d.l4) >>> 51)
    (hx11 : rb.x11 = acc.Y_minus_X.l4)
    (hx12 : rb.x12 = 2251799813684944#64 - acc.T2d.l0)
    (hx13 : rb.x13 = BitVec.zeroExtend 64 (BitVec.truncate 32 19#64))
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx21 : rb.x21 = acc.Y_plus_X.l4)
    (hx23 : rb.x23 = acc.T2d.l0)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = (acc.Y_plus_X.l2 ^^^ acc.Y_minus_X.l2) ++ (acc.Y_plus_X.l1 ^^^ acc.Y_minus_X.l1))
    (hv1 : rb.simd.v1 = acc.Z.l1 ++ acc.Z.l0)
    (hv2 : rb.simd.v2 = acc.Z.l3 ++ acc.Z.l2)
    (hv3 : rb.simd.v3 = BitVec.allOnes 128)
    (hv4 : rb.simd.v4 = (acc.Y_plus_X.l1 ^^^ acc.Y_minus_X.l1) ++ (acc.Y_plus_X.l0 ^^^ acc.Y_minus_X.l0))
    (hv5 : rb.simd.v5 =
      (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
      (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)))
    (hv6 : rb.simd.v6 =
      (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
      (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)))
    (hv7 : rb.simd.v7 = acc.Y_minus_X.l4 ++ acc.Y_minus_X.l3)
    (hv16 : rb.simd.v16 = (acc.Y_plus_X.l4 ^^^ acc.Y_minus_X.l4) ++ (acc.Y_plus_X.l3 ^^^ acc.Y_minus_X.l3))
    (hv17 : rb.simd.v17 = acc.Y_minus_X.l2 ++ acc.Y_minus_X.l1)
    (hv18 : rb.simd.v18 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv20 : rb.simd.v20 = acc.T2d.l2 ++ acc.T2d.l1)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (hv22 : rb.simd.v22 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv23 : rb.simd.v23 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0)
    (htail : ProjTail rb0 rb) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x220#64)
      (CodeAtomLoaded projSelAtom pl ∗ regsOwn rb ∗
       StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsExit (rb0.sp - 256#64) acc ∗ projSaved256 rb0 ∗
       ptsToUninit outPtr 160 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 272 ∗
          ptsTo outPtr .full (projNiels51Bytes (projNielsNeg acc)) ∗ tabProps) := by
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256]
  obtain ⟨hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := htail
  rw [proj_select_neg_220_rb_eq outPtr acc rb0 rb hx8 hx9 hx10 hx11 hx12 hx13 hx19 hx20 hx21 hx23
    hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23]
  have hout_lit : outPtr.toNat ≤ 18446744073709551456 := proj_select_out_lit hout_bnd
  conv in (ptsToUninit outPtr 160) => rw [ptsToUninit_160_select outPtr]
  select_block to 0x250
  apply reaches_bind_regs1; intro rbMid hrbMid
  refine Reaches.mono_pre ?_
    (proj_select_epilogue_neg_250 outPtr acc rb0 rbMid hout_bnd hsp_al hsp_bnd
      (by rw [hrbMid]; simp only [BitVec.and_zero])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [lit_mask51, sub_bias2_mask51_eq, bv64_zext32_trunc32_shr51, zext64_trunc32_19])
      (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [bv128_xor_pair, bv64_xor_cancel_right])
      (by rw [hrbMid]; simp only [bv128_and_allOnes_lit, bv128_xor_pair, bv64_xor_cancel_right])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [bv128_xor_pair, bv64_xor_cancel_right])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [bv128_xor_pair, bv64_xor_cancel_right])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [bv128_xor_pair, bv64_xor_cancel_left])
      (by rw [hrbMid])
      (by rw [hrbMid]; exact ⟨rfl, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩))
  dsimp only [projOutSlots250, projAccSlotsExit, projAccSlotsCore, projSaved256, ptsToU128, ptsToU64]; sep_frame

set_option maxHeartbeats 400000 in
private theorem proj_select_epilogue_neg_1bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tabProps : SepProp}
    (outPtr : BitVec 64) (acc : ProjNiels51) (rb0 rb : MachineRegs)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 256 ≤ rb0.sp.toNat)
    (hx8 : rb.x8 = 1#64) (hx9 : rb.x9 = BitVec.allOnes 64)
    (hx10 : rb.x10 = acc.Y_plus_X.l4 ^^^ acc.Y_minus_X.l4)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx21 : rb.x21 = acc.Y_plus_X.l4)
    (hx23 : rb.x23 = acc.T2d.l0)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ^^^ (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2))
    (hv1 : rb.simd.v1 = bias16_k ++ bias16_k)
    (hv2 : rb.simd.v2 = bias16_k ++ bias16_0)
    (hv3 : rb.simd.v3 = BitVec.allOnes 128)
    (hv4 : rb.simd.v4 = (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ^^^ (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0))
    (hv5 : rb.simd.v5 = mask51 ++ mask51)
    (hv6 : rb.simd.v6 = acc.T2d.l1 ++ acc.T2d.l0)
    (hv16 : rb.simd.v16 = BitVec.zeroExtend 128 acc.Y_minus_X.l4)
    (hv17 : rb.simd.v17 = acc.T2d.l3 ++ acc.T2d.l2)
    (hv18 : rb.simd.v18 = acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv20 : rb.simd.v20 = acc.T2d.l2 ++ acc.T2d.l1)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (hv22 : rb.simd.v22 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv23 : rb.simd.v23 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0)
    (htail : ProjTail rb0 rb) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x1bc#64)
      (CodeAtomLoaded projSelAtom pl ∗ regsOwn rb ∗
       StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsExit (rb0.sp - 256#64) acc ∗ projSaved256 rb0 ∗
       ptsToUninit outPtr 160 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 272 ∗
          ptsTo outPtr .full (projNiels51Bytes (projNielsNeg acc)) ∗ tabProps) := by
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256]
  obtain ⟨hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := htail
  rw [proj_select_neg_1bc_rb_eq outPtr acc rb0 rb hx8 hx9 hx10 hx19 hx20 hx21 hx23 hx28 hx29 hsp
    hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23]
  select_block to 0x220
  apply reaches_bind_regs1; intro rbMid hrbMid
  refine Reaches.mono_pre ?_
    (proj_select_epilogue_neg_220 outPtr acc rb0 rbMid hout_bnd hsp_al hsp_bnd
      (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [zipSimdLanes_sub_2d, bv128_hi64])
      (by rw [hrbMid]; simp only [bv64_xor_cancel_left])
      (by rw [hrbMid])
      (by rw [hrbMid])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [bv128_and_allOnes_lit, bv128_xor_pair, bv128_ext8_any, bv128_lo64, bv128_hi64_128])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [bv128_and_allOnes_lit, bv128_xor_pair])
      (by rw [hrbMid]; simp only [zipSimdLanes_sub_2d, bv128_and_pair, simdUsra64_51_append])
      (by rw [hrbMid]; simp only [zipSimdLanes_sub_2d, bv128_and_pair, simdUsra64_51_append])
      (by rw [hrbMid, bv128_zext64]; simp only [bv128_ext8_any, bv128_lo64, bv128_hi64_128])
      (by rw [hrbMid]; simp only [bv128_and_allOnes_lit, bv128_xor_pair, bv128_ext8_any, truncate64_zext128, bv128_hi64_128])
      (by rw [hrbMid]; simp only [bv128_ext8_any, bv128_lo64, bv128_hi64_128])
      (by rw [hrbMid]; simp only [bv128_and_allOnes_lit, bv128_xor_pair, bv64_xor_cancel_left])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; exact ⟨rfl, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩))
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256, ptsToU128, ptsToU64]; sep_frame

private theorem proj_select_pos_1bc_rb_eq (outPtr : BitVec 64) (acc : ProjNiels51)
    (rb0 rb : MachineRegs)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = 0#64) (hx10 : rb.x10 = 0#64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx21 : rb.x21 = acc.Y_plus_X.l4)
    (hx23 : rb.x23 = acc.T2d.l0) (hx28 : rb.x28 = rb0.x28)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ^^^ (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2))
    (hv1 : rb.simd.v1 = bias16_k ++ bias16_k)
    (hv2 : rb.simd.v2 = bias16_k ++ bias16_0)
    (hv3 : rb.simd.v3 = 0#128)
    (hv4 : rb.simd.v4 = (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ^^^ (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0))
    (hv5 : rb.simd.v5 = mask51 ++ mask51)
    (hv6 : rb.simd.v6 = acc.T2d.l1 ++ acc.T2d.l0)
    (hv16 : rb.simd.v16 = BitVec.zeroExtend 128 acc.Y_minus_X.l4)
    (hv17 : rb.simd.v17 = acc.T2d.l3 ++ acc.T2d.l2)
    (hv18 : rb.simd.v18 = acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv20 : rb.simd.v20 = acc.T2d.l2 ++ acc.T2d.l1)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (hv22 : rb.simd.v22 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv23 : rb.simd.v23 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) :
    rb = { rb with
      x8 := 0#64, x9 := 0#64, x10 := 0#64,
      x19 := outPtr, x20 := acc.Z.l4, x21 := acc.Y_plus_X.l4, x23 := acc.T2d.l0,
      x28 := rb0.x28, x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with
        v0 := (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ^^^ (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2),
        v1 := bias16_k ++ bias16_k, v2 := bias16_k ++ bias16_0, v3 := 0#128,
        v4 := (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ^^^ (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0),
        v5 := mask51 ++ mask51, v6 := acc.T2d.l1 ++ acc.T2d.l0,
        v16 := BitVec.zeroExtend 128 acc.Y_minus_X.l4,
        v17 := acc.T2d.l3 ++ acc.T2d.l2,
        v18 := acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2,
        v19 := acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2,
        v20 := acc.T2d.l2 ++ acc.T2d.l1,
        v21 := acc.T2d.l4 ++ acc.T2d.l3,
        v22 := acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0,
        v23 := acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0 } } := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8, x9, x10, _, _, _, _, _, _, _, _,
    x19, x20, x21, _, x23, _, _, _, _, x28, x29, _, sp, _, _, simd⟩
  rcases simd with ⟨v0, v1, v2, v3, v4, v5, v6, _, _, _, _, _, _, _, _, _,
    v16, v17, v18, v19, v20, v21, v22, v23, _, _, _, _, _, _, _, _⟩
  dsimp only at hx8 hx9 hx10 hx19 hx20 hx21 hx23 hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23
  subst hx8 hx9 hx10 hx19 hx20 hx21 hx23 hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23; rfl

private theorem proj_select_pos_220_rb_eq (outPtr : BitVec 64) (acc : ProjNiels51)
    (rb0 rb : MachineRegs)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = 0#64)
    (hx10 : rb.x10 = (bias16_k - acc.T2d.l4) >>> 51)
    (hx11 : rb.x11 = acc.Y_plus_X.l4)
    (hx12 : rb.x12 = 2251799813684944#64 - acc.T2d.l0)
    (hx13 : rb.x13 = BitVec.zeroExtend 64 (BitVec.truncate 32 19#64))
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx21 : rb.x21 = acc.Y_plus_X.l4)
    (hx23 : rb.x23 = acc.T2d.l0) (hx28 : rb.x28 = rb0.x28)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = 0#128)
    (hv1 : rb.simd.v1 = acc.Z.l1 ++ acc.Z.l0)
    (hv2 : rb.simd.v2 = acc.Z.l3 ++ acc.Z.l2)
    (hv3 : rb.simd.v3 = 0#128)
    (hv4 : rb.simd.v4 = 0#128)
    (hv5 : rb.simd.v5 =
      (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
      (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)))
    (hv6 : rb.simd.v6 =
      (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
      (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)))
    (hv7 : rb.simd.v7 = acc.Y_minus_X.l4 ++ acc.Y_minus_X.l3)
    (hv16 : rb.simd.v16 = 0#128)
    (hv17 : rb.simd.v17 = acc.Y_minus_X.l2 ++ acc.Y_minus_X.l1)
    (hv18 : rb.simd.v18 = acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv20 : rb.simd.v20 = acc.T2d.l2 ++ acc.T2d.l1)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (hv22 : rb.simd.v22 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv23 : rb.simd.v23 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) :
    rb = { rb with
      x8 := 0#64, x9 := 0#64, x10 := (bias16_k - acc.T2d.l4) >>> 51,
      x11 := acc.Y_plus_X.l4, x12 := 2251799813684944#64 - acc.T2d.l0,
      x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 19#64),
      x19 := outPtr, x20 := acc.Z.l4, x21 := acc.Y_plus_X.l4, x23 := acc.T2d.l0,
      x28 := rb0.x28, x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with
        v0 := 0#128, v1 := acc.Z.l1 ++ acc.Z.l0, v2 := acc.Z.l3 ++ acc.Z.l2,
        v3 := 0#128, v4 := 0#128,
        v5 := (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
              (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)),
        v6 := (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
              (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)),
        v7 := acc.Y_minus_X.l4 ++ acc.Y_minus_X.l3,
        v16 := 0#128,
        v17 := acc.Y_minus_X.l2 ++ acc.Y_minus_X.l1,
        v18 := acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2,
        v19 := acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2,
        v20 := acc.T2d.l2 ++ acc.T2d.l1,
        v21 := acc.T2d.l4 ++ acc.T2d.l3,
        v22 := acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0,
        v23 := acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0 } } := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8, x9, x10, x11, x12, x13, _, _, _, _, _,
    x19, x20, x21, _, x23, _, _, _, _, x28, x29, _, sp, _, _, simd⟩
  rcases simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, _, _, _, _, _, _, _,
    v16, v17, v18, v19, v20, v21, v22, v23, _, _, _, _, _, _, _, _⟩
  dsimp only at hx8 hx9 hx10 hx11 hx12 hx13 hx19 hx20 hx21 hx23 hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23
  subst hx8 hx9 hx10 hx11 hx12 hx13 hx19 hx20 hx21 hx23 hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23; rfl

set_option maxHeartbeats 400000 in
private theorem proj_select_epilogue_pos_220 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tabProps : SepProp}
    (outPtr : BitVec 64) (acc : ProjNiels51) (rb0 rb : MachineRegs)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bnd : 256 ≤ rb0.sp.toNat)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = 0#64)
    (hx10 : rb.x10 = (bias16_k - acc.T2d.l4) >>> 51)
    (hx11 : rb.x11 = acc.Y_plus_X.l4)
    (hx12 : rb.x12 = 2251799813684944#64 - acc.T2d.l0)
    (hx13 : rb.x13 = BitVec.zeroExtend 64 (BitVec.truncate 32 19#64))
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx21 : rb.x21 = acc.Y_plus_X.l4)
    (hx23 : rb.x23 = acc.T2d.l0)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = 0#128)
    (hv1 : rb.simd.v1 = acc.Z.l1 ++ acc.Z.l0)
    (hv2 : rb.simd.v2 = acc.Z.l3 ++ acc.Z.l2)
    (hv3 : rb.simd.v3 = 0#128)
    (hv4 : rb.simd.v4 = 0#128)
    (hv5 : rb.simd.v5 =
      (((bias16_k - acc.T2d.l4) &&& mask51) + ((bias16_k - acc.T2d.l3) >>> 51)) ++
      (((bias16_k - acc.T2d.l3) &&& mask51) + ((bias16_k - acc.T2d.l2) >>> 51)))
    (hv6 : rb.simd.v6 =
      (((bias16_k - acc.T2d.l2) &&& mask51) + ((bias16_k - acc.T2d.l1) >>> 51)) ++
      (((bias16_k - acc.T2d.l1) &&& mask51) + ((bias16_0 - acc.T2d.l0) >>> 51)))
    (hv7 : rb.simd.v7 = acc.Y_minus_X.l4 ++ acc.Y_minus_X.l3)
    (hv16 : rb.simd.v16 = 0#128)
    (hv17 : rb.simd.v17 = acc.Y_minus_X.l2 ++ acc.Y_minus_X.l1)
    (hv18 : rb.simd.v18 = acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv20 : rb.simd.v20 = acc.T2d.l2 ++ acc.T2d.l1)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (hv22 : rb.simd.v22 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv23 : rb.simd.v23 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0)
    (htail : ProjTail rb0 rb) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x220#64)
      (CodeAtomLoaded projSelAtom pl ∗ regsOwn rb ∗
       StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsExit (rb0.sp - 256#64) acc ∗ projSaved256 rb0 ∗
       ptsToUninit outPtr 160 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 272 ∗
          ptsTo outPtr .full (projNiels51Bytes acc) ∗ tabProps) := by
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256]
  obtain ⟨hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := htail
  rw [proj_select_pos_220_rb_eq outPtr acc rb0 rb hx8 hx9 hx10 hx11 hx12 hx13 hx19 hx20 hx21 hx23
    hx28 hx29 hsp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23]
  have hout_lit : outPtr.toNat ≤ 18446744073709551456 := proj_select_out_lit hout_bnd
  conv in (ptsToUninit outPtr 160) => rw [ptsToUninit_160_select outPtr]
  select_block
  sym_stack_free
  conv =>
    arg 4; intro pc'
    rw [ptsTo_projNiels51Bytes_select outPtr .full acc]
  conv =>
    arg 3; arg 2; arg 2; arg 2
    dsimp only [ptsToU64]
    simp only [ptsToU128_leBytes64_pair, dup_2d_const, dup_2d_bias16_k, dup_2d_mask51, dup_2d_zero,
      getSimdLane_64_1, truncate64_zext128, sub_bias2_mask51_eq,
      zipSimdLanes_sub_2d, zipSimdLanes_usra51_2d, simdUsra64_51_append,
      bv128_ext8_any, bv128_hi64_128, bv_trunc64_zero, bv_shr64_trunc64_zero,
      bv128_lo64, bv128_hi64, bv128_zext64, bv128_bsl_zero,
      bv64_and_allOnes_lit, bv128_and_allOnes_lit, bv128_and_pair, bv128_xor_pair,
      bv64_xor_cancel_left, bv64_xor_cancel_right, bv64_xor_self_left, bv128_ext8,
      bv128_ext8_zero_l, bv128_ext8_zero_r, bv128_ext8_zero_both,
      BitVec.and_zero, BitVec.or_zero, BitVec.zero_or, BitVec.xor_zero, BitVec.zero_xor,
      lit_bias16_0, lit_bias16_k, lit_mask51,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  refine reaches_ret_of_mk rfl hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 fun _ => ?_
  sep_frame

set_option maxHeartbeats 400000 in
private theorem proj_select_epilogue_pos_1bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tabProps : SepProp}
    (outPtr : BitVec 64) (acc : ProjNiels51) (rb0 rb : MachineRegs)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 256 ≤ rb0.sp.toNat)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = 0#64) (hx10 : rb.x10 = 0#64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4) (hx21 : rb.x21 = acc.Y_plus_X.l4)
    (hx23 : rb.x23 = acc.T2d.l0)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv0 : rb.simd.v0 = (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ^^^ (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2))
    (hv1 : rb.simd.v1 = bias16_k ++ bias16_k)
    (hv2 : rb.simd.v2 = bias16_k ++ bias16_0)
    (hv3 : rb.simd.v3 = 0#128)
    (hv4 : rb.simd.v4 = (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ^^^ (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0))
    (hv5 : rb.simd.v5 = mask51 ++ mask51)
    (hv6 : rb.simd.v6 = acc.T2d.l1 ++ acc.T2d.l0)
    (hv16 : rb.simd.v16 = BitVec.zeroExtend 128 acc.Y_minus_X.l4)
    (hv17 : rb.simd.v17 = acc.T2d.l3 ++ acc.T2d.l2)
    (hv18 : rb.simd.v18 = acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)
    (hv19 : rb.simd.v19 = acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
    (hv20 : rb.simd.v20 = acc.T2d.l2 ++ acc.T2d.l1)
    (hv21 : rb.simd.v21 = acc.T2d.l4 ++ acc.T2d.l3)
    (hv22 : rb.simd.v22 = acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
    (hv23 : rb.simd.v23 = acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0)
    (htail : ProjTail rb0 rb) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x1bc#64)
      (CodeAtomLoaded projSelAtom pl ∗ regsOwn rb ∗
       StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsExit (rb0.sp - 256#64) acc ∗ projSaved256 rb0 ∗
       ptsToUninit outPtr 160 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 272 ∗
          ptsTo outPtr .full (projNiels51Bytes acc) ∗ tabProps) := by
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256]
  obtain ⟨hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := htail
  rw [proj_select_pos_1bc_rb_eq outPtr acc rb0 rb hx8 hx9 hx10 hx19 hx20 hx21 hx23 hx28 hx29 hsp
    hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv16 hv17 hv18 hv19 hv20 hv21 hv22 hv23]
  select_block to 0x220
  apply reaches_bind_regs1; intro rbMid hrbMid
  refine Reaches.mono_pre ?_
    (proj_select_epilogue_pos_220 outPtr acc rb0 rbMid hout_bnd hsp_al hsp_bnd
      (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [zipSimdLanes_sub_2d, bv128_hi64])
      (by rw [hrbMid]; simp only [BitVec.zero_xor])
      (by rw [hrbMid])
      (by rw [hrbMid])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [BitVec.and_zero, bv128_ext8_zero_both])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [BitVec.and_zero])
      (by rw [hrbMid]; simp only [zipSimdLanes_sub_2d, bv128_and_pair, simdUsra64_51_append])
      (by rw [hrbMid]; simp only [zipSimdLanes_sub_2d, bv128_and_pair, simdUsra64_51_append])
      (by rw [hrbMid, bv128_zext64]; simp only [bv128_ext8_any, bv128_lo64, bv128_hi64_128])
      (by rw [hrbMid]; simp only [BitVec.and_zero, bv128_ext8_zero_both])
      (by rw [hrbMid]; simp only [bv128_ext8_any, bv128_lo64, bv128_hi64_128])
      (by rw [hrbMid]; simp only [BitVec.and_zero, BitVec.zero_xor])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; exact ⟨rfl, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩))
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256, ptsToU128, ptsToU64]; sep_frame

set_option maxHeartbeats 400000 in
private theorem proj_select_epilogue_neg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx tabProps : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (d : BitVec 8) (P : EdPoint)
    (acc : ProjNiels51) (rb0 rb : MachineRegs)
    (hro_e0 : (CodeAtomLoaded projSelAtom pl ∗ ctx) ⊢ RODataAtomLoaded cst16_off1e0Atom pl)
    (hbb2 : AbiCallOk onExit
      (pl.callTarget projSelAtom.id 0x16c
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 256 ≤ rb0.sp.toNat)
    (hacc : ProjNiels51Valid acc (edSmul d.toInt.natAbs P)) (hneg : d.toInt < 0)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4)
    (hx21 : rb.x21 = acc.Y_plus_X.l4) (hx22 : rb.x22 = acc.Y_minus_X.l4)
    (hx23 : rb.x23 = w22OfByte d)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv2 : rb.simd.v2 = acc.T2d.l1 ++ acc.T2d.l0) (htail : ProjTail rb0 rb) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x164#64)
      ((CodeAtomLoaded projSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsExit (rb0.sp - 256#64) acc ∗ projSaved256 rb0 ∗ ptsToUninit outPtr 160 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 272 ∗
          (sepExists fun out : ProjNiels51 =>
            ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
            ptsTo outPtr .full (projNiels51Bytes out)) ∗ tabProps) := by
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256]
  obtain ⟨hx28, hsimd⟩ := htail
  have hrb : rb = { rb with
      x19 := outPtr, x20 := acc.Z.l4, x21 := acc.Y_plus_X.l4, x22 := acc.Y_minus_X.l4,
      x23 := w22OfByte d, x28 := rb0.x28, x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with v2 := acc.T2d.l1 ++ acc.T2d.l0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      x19, x20, x21, x22, x23, _, _, _, _, x28, x29, _, sp, _, _, simd⟩
    rcases simd with ⟨_, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hx19 hx20 hx21 hx22 hx23 hx28 hx29 hsp hv2
    subst hx19 hx20 hx21 hx22 hx23 hx28 hx29 hsp hv2; rfl
  rw [hrb]; clear hrb
  have hval_out := selectOutProj_valid hacc; clear hacc
  sym_block; sym_call hbb2
  sym_open_inv as ⟨hx0_ret⟩
  have hx0_eq : rb_ret.x0 = if d.toInt < 0 then 1#64 else 0#64 :=
    hx0_ret.trans (ubfxSign_fast_byte d)
  have hsimd_ret : SimdLow8 rb0 rb_ret := flip simdLow8_of_csp hcs hsimd
  have hrb_ret : rb_ret = { rb_ret with x0 := if d.toInt < 0 then 1#64 else 0#64 } := by
    cases rb_ret; dsimp only at hx0_eq; subst hx0_eq; rfl
  rw [hrb_ret]; clear hrb_ret hx0_eq hx0_ret hcs; dsimp only
  refine finish_sret (outVal := selectOutProj d acc) hval_out ?_
  (conv => arg 3; rw [← sepConj_assoc])
  refine with_roData_ptsTo cst16_off1e0Atom hro_e0 rfl (by decide) fun hal_e0 hbnd_e0 => ?_
  conv in (ptsTo (pl.atomAddr cst16_off1e0Atom.id) .discarded cst16_off1e0Atom.bytes) =>
    rw [cst16_off1e0_eq]
  simp only [hneg, ↓reduceIte, selectOutProj]
  select_block to 0x1bc
  apply reaches_bind_regs1; intro rbMid hrbMid
  refine Reaches.mono_pre ?_
    (proj_select_epilogue_neg_1bc outPtr acc rb0 rbMid hout_bnd hsp_al hsp_bnd
      (by rw [hrbMid])
      (by rw [hrbMid]; rfl)
      (by rw [hrbMid])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [bv128_lo64])
      (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [dup_2d_bias16_k])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [dup_2d_ones]; rfl)
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [dup_2d_mask51])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; exact ⟨rfl, hsimd_ret⟩))
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256, ptsToU128, ptsToU64]; sep_frame

set_option maxHeartbeats 400000 in
private theorem proj_select_epilogue_pos {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx tabProps : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (d : BitVec 8) (P : EdPoint)
    (acc : ProjNiels51) (rb0 rb : MachineRegs)
    (hro_e0 : (CodeAtomLoaded projSelAtom pl ∗ ctx) ⊢ RODataAtomLoaded cst16_off1e0Atom pl)
    (hbb2 : AbiCallOk onExit
      (pl.callTarget projSelAtom.id 0x16c
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 256 ≤ rb0.sp.toNat)
    (hacc : ProjNiels51Valid acc (edSmul d.toInt.natAbs P)) (hneg : ¬ d.toInt < 0)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4)
    (hx21 : rb.x21 = acc.Y_plus_X.l4) (hx22 : rb.x22 = acc.Y_minus_X.l4)
    (hx23 : rb.x23 = w22OfByte d)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv2 : rb.simd.v2 = acc.T2d.l1 ++ acc.T2d.l0) (htail : ProjTail rb0 rb) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x164#64)
      ((CodeAtomLoaded projSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsExit (rb0.sp - 256#64) acc ∗ projSaved256 rb0 ∗ ptsToUninit outPtr 160 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 272 ∗
          (sepExists fun out : ProjNiels51 =>
            ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
            ptsTo outPtr .full (projNiels51Bytes out)) ∗ tabProps) := by
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256]
  obtain ⟨hx28, hsimd⟩ := htail
  have hrb : rb = { rb with
      x19 := outPtr, x20 := acc.Z.l4, x21 := acc.Y_plus_X.l4, x22 := acc.Y_minus_X.l4,
      x23 := w22OfByte d, x28 := rb0.x28, x29 := rb0.sp - 256#64 + 160#64, sp := rb0.sp - 256#64,
      simd := { rb.simd with v2 := acc.T2d.l1 ++ acc.T2d.l0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      x19, x20, x21, x22, x23, _, _, _, _, x28, x29, _, sp, _, _, simd⟩
    rcases simd with ⟨_, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hx19 hx20 hx21 hx22 hx23 hx28 hx29 hsp hv2
    subst hx19 hx20 hx21 hx22 hx23 hx28 hx29 hsp hv2; rfl
  rw [hrb]; clear hrb
  have hval_out := selectOutProj_valid hacc; clear hacc
  sym_block; sym_call hbb2
  sym_open_inv as ⟨hx0_ret⟩
  have hx0_eq : rb_ret.x0 = if d.toInt < 0 then 1#64 else 0#64 :=
    hx0_ret.trans (ubfxSign_fast_byte d)
  have hsimd_ret : SimdLow8 rb0 rb_ret := flip simdLow8_of_csp hcs hsimd
  have hrb_ret : rb_ret = { rb_ret with x0 := if d.toInt < 0 then 1#64 else 0#64 } := by
    cases rb_ret; dsimp only at hx0_eq; subst hx0_eq; rfl
  rw [hrb_ret]; clear hrb_ret hx0_eq hx0_ret hcs; dsimp only
  refine finish_sret (outVal := selectOutProj d acc) hval_out ?_
  (conv => arg 3; rw [← sepConj_assoc])
  refine with_roData_ptsTo cst16_off1e0Atom hro_e0 rfl (by decide) fun hal_e0 hbnd_e0 => ?_
  conv in (ptsTo (pl.atomAddr cst16_off1e0Atom.id) .discarded cst16_off1e0Atom.bytes) =>
    rw [cst16_off1e0_eq]
  simp only [hneg, ↓reduceIte, selectOutProj]
  select_block to 0x1bc
  apply reaches_bind_regs1; intro rbMid hrbMid
  refine Reaches.mono_pre ?_
    (proj_select_epilogue_pos_1bc outPtr acc rb0 rbMid hout_bnd hsp_al hsp_bnd
      (by rw [hrbMid])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [BitVec.and_zero])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; simp only [bv128_lo64])
      (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [dup_2d_bias16_k])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [dup_2d_zero])
      (by rw [hrbMid])
      (by rw [hrbMid]; simp only [dup_2d_mask51])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid]) (by rw [hrbMid])
      (by rw [hrbMid]; exact ⟨rfl, hsimd_ret⟩))
  dsimp only [projAccSlotsExit, projAccSlotsCore, projSaved256, ptsToU128, ptsToU64]; sep_frame

private theorem proj_select_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx tabProps : SepProp} [SepPersistent ctx]
    (outPtr : BitVec 64) (d : BitVec 8) (P : EdPoint)
    (acc : ProjNiels51) (rb0 rb : MachineRegs)
    (hro_e0 : (CodeAtomLoaded projSelAtom pl ∗ ctx) ⊢ RODataAtomLoaded cst16_off1e0Atom pl)
    (hbb2 : AbiCallOk onExit
      (pl.callTarget projSelAtom.id 0x16c
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      ctx subtleBlackBoxU8Spec)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 256 ≤ rb0.sp.toNat)
    (hacc : ProjNiels51Valid acc (edSmul d.toInt.natAbs P))
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = acc.Z.l4)
    (hx21 : rb.x21 = acc.Y_plus_X.l4) (hx22 : rb.x22 = acc.Y_minus_X.l4)
    (hx23 : rb.x23 = w22OfByte d)
    (hx29 : rb.x29 = rb0.sp - 256#64 + 160#64) (hsp : rb.sp = rb0.sp - 256#64)
    (hv2 : rb.simd.v2 = acc.T2d.l1 ++ acc.T2d.l0) (htail : ProjTail rb0 rb) :
    Reaches onExit (pl.atomAddr projSelAtom.id + 0x164#64)
      ((CodeAtomLoaded projSelAtom pl ∗ ctx) ∗ regsOwn rb ∗ StackBelow (rb0.sp - 256#64) 16 ∗
       projAccSlotsExit (rb0.sp - 256#64) acc ∗ projSaved256 rb0 ∗ ptsToUninit outPtr 160 ∗ tabProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 272 ∗
          (sepExists fun out : ProjNiels51 =>
            ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
            ptsTo outPtr .full (projNiels51Bytes out)) ∗ tabProps) := by
  by_cases hneg : d.toInt < 0
  · exact proj_select_epilogue_neg outPtr d P acc rb0 rb hro_e0 hbb2 hout_bnd hsp_al hsp_bnd hacc
      hneg hx19 hx20 hx21 hx22 hx23 hx29 hsp hv2 htail
  · exact proj_select_epilogue_pos outPtr d P acc rb0 rb hro_e0 hbb2 hout_bnd hsp_al hsp_bnd hacc
      hneg hx19 hx20 hx21 hx22 hx23 hx29 hsp hv2 htail

/-! ## 4. Top-Level `AbiCallOk` Contracts for `LookupTable<ProjectiveNielsPoint>::select` -/

set_option maxHeartbeats 400000 in
theorem proj_lookup_select_atom_ok_of_bb (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBB : SepProp} [SepPersistent ctxBB]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hven : ∀ off ∈ projSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗ ctxBB))
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d) := by
  let ctx := RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗ ctxBB
  have hbb_call (off : Nat) (hm : off ∈ projSelectCallOffsets) :
      AbiCallOk onExit
        (pl.callTarget
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
          off (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec := by
    have hmono : ctx ⊢ ctxBB := by dsimp only [ctx]; sep_cancel
    refine AbiCallOk.mono_ctx hmono ?_
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, subtleBlackBoxU8Sym] using hBB
  have hro_e0 :
      (CodeAtomLoaded rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom pl ∗ ctx) ⊢
        RODataAtomLoaded cst16_off1e0Atom pl := by dsimp only [ctx]; sep_cancel
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [projLookupSelectSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hd_lo, hd_hi, hP, htab, hout_bnd, htab_bnd⟩
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (have := htab.1; simp at this)
  have hacc8_val := selectProj8_valid hd_lo hd_hi hP htab; clear htab hd_lo hd_hi hP
  have hrb : rb = { rb with x0 := outPtr, x1 := tablePtr } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  rw [hrb] at hx2 ⊢; clear hrb hx0 hx1; dsimp only at hsp hx2 ⊢
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have heb (off : Nat) (ho : off + 160 ≤ 1280) :
      (tablePtr + BitVec.ofNat 64 off).toNat + 160 ≤ 2 ^ 64 := by
    have := tablePtr.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have eb0 : tablePtr.toNat + 160 ≤ 2 ^ 64 := by omega
  have eb1 := heb 160 (by decide); have eb2 := heb 320 (by decide); have eb3 := heb 480 (by decide)
  have eb4 := heb 640 (by decide); have eb5 := heb 800 (by decide); have eb6 := heb 960 (by decide)
  have eb7 := heb 1120 (by decide)
  (conv => arg 3; rw [← sepConj_assoc])
  refine with_roData_ptsTo cst16_off1d0Atom (by sep_cancel) rfl (by decide) fun hal_d0 hbnd_d0 => ?_
  sym_stack_alloc 256
  conv in (ptsToUninit (rb.sp - 256#64) 256) => rw [ptsToUninit_256_prologue (rb.sp - 256#64)]
  conv in (ptsTo (pl.atomAddr cst16_off1d0Atom.id) .discarded cst16_off1d0Atom.bytes) =>
    rw [cst16_off1d0_eq]
  sym_block to 0x6c
  conv =>
    arg 3
    rw [ptsTo_pair128_eq (rb.sp - 256#64 + 16#64) .full,
        ptsTo_pair128_eq (rb.sp - 256#64 + 48#64) .full,
        ptsTo_pair128_eq (rb.sp - 256#64 + 96#64) .full,
        ptsTo_projTable8_eq tablePtr dqTab n0 n1 n2 n3 n4 n5 n6 n7]
    simp only [sxtb_prologue_eq rb.x2 d hx2, sbfx7_prologue_eq rb.x2 d hx2,
      zext64_trunc32_w22, zext64_trunc32_w23, BitVec.add_assoc]
  conv =>
    arg 4; intro pc'
    rw [ptsTo_projTable8_eq tablePtr dqTab n0 n1 n2 n3 n4 n5 n6 n7]
  apply reaches_bind_regs1; intro rb1 hrb1
  let rb0 := { rb with x0 := outPtr, x1 := tablePtr }
  have hs1 : ProjTail rb0 rb1 := by
    rw [hrb1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hit := @proj_select_iter onExit pl ctx inferInstance
  refine hit outPtr tablePtr dqTab d ⟨1, by decide⟩ (by decide)
    fe51ProjNielsZero n0 rb0 rb1 (hbb_call 0x80 (by decide)) hsp eb0
    (by dsimp only [projAccSlotsPre, projAccSlotsCore, fe51ProjNielsZero, fe51One, fe51Zero, ptsToU128, ctx]; sep_cancel; exact Entails.rfl)
    (by rw [hrb1]) (by rw [hrb1]; rfl) (by rw [hrb1]; rfl) (by rw [hrb1]; rfl)
    (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]; rfl) (by rw [hrb1])
    (by rw [hrb1]; rfl) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]; rfl) hs1
    fun rb2 x19_2 x20_2 x21_2 x22_2 x23_2 x24_2 x25_2 x26_2 x27_2 x29_2 sp_2 v2_2 hs2 => ?_
  simp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 160#64) dqTab d ⟨2, by decide⟩ (by decide)
    _ n1 rb0 rb2 (hbb_call 0x80 (by decide)) hsp eb1 (by dsimp only [ctx]; sep_cancel; exact Entails.rfl) x19_2 x20_2 x21_2 x22_2 x23_2 x24_2 x25_2
    (by simp [x26_2, BitVec.add_assoc]) x27_2 x29_2 sp_2 v2_2 hs2
    fun rb3 x19_3 x20_3 x21_3 x22_3 x23_3 x24_3 x25_3 x26_3 x27_3 x29_3 sp_3 v2_3 hs3 => ?_
  simp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 320#64) dqTab d ⟨3, by decide⟩ (by decide)
    _ n2 rb0 rb3 (hbb_call 0x80 (by decide)) hsp eb2 (by dsimp only [ctx]; sep_cancel; exact Entails.rfl) x19_3 x20_3 x21_3 x22_3 x23_3 x24_3 x25_3
    (by simp [x26_3, BitVec.add_assoc]) x27_3 x29_3 sp_3 v2_3 hs3
    fun rb4 x19_4 x20_4 x21_4 x22_4 x23_4 x24_4 x25_4 x26_4 x27_4 x29_4 sp_4 v2_4 hs4 => ?_
  simp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 480#64) dqTab d ⟨4, by decide⟩ (by decide)
    _ n3 rb0 rb4 (hbb_call 0x80 (by decide)) hsp eb3 (by dsimp only [ctx]; sep_cancel; exact Entails.rfl) x19_4 x20_4 x21_4 x22_4 x23_4 x24_4 x25_4
    (by simp [x26_4, BitVec.add_assoc]) x27_4 x29_4 sp_4 v2_4 hs4
    fun rb5 x19_5 x20_5 x21_5 x22_5 x23_5 x24_5 x25_5 x26_5 x27_5 x29_5 sp_5 v2_5 hs5 => ?_
  simp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 640#64) dqTab d ⟨5, by decide⟩ (by decide)
    _ n4 rb0 rb5 (hbb_call 0x80 (by decide)) hsp eb4 (by dsimp only [ctx]; sep_cancel; exact Entails.rfl) x19_5 x20_5 x21_5 x22_5 x23_5 x24_5 x25_5
    (by simp [x26_5, BitVec.add_assoc]) x27_5 x29_5 sp_5 v2_5 hs5
    fun rb6 x19_6 x20_6 x21_6 x22_6 x23_6 x24_6 x25_6 x26_6 x27_6 x29_6 sp_6 v2_6 hs6 => ?_
  simp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 800#64) dqTab d ⟨6, by decide⟩ (by decide)
    _ n5 rb0 rb6 (hbb_call 0x80 (by decide)) hsp eb5 (by dsimp only [ctx]; sep_cancel; exact Entails.rfl) x19_6 x20_6 x21_6 x22_6 x23_6 x24_6 x25_6
    (by simp [x26_6, BitVec.add_assoc]) x27_6 x29_6 sp_6 v2_6 hs6
    fun rb7 x19_7 x20_7 x21_7 x22_7 x23_7 x24_7 x25_7 x26_7 x27_7 x29_7 sp_7 v2_7 hs7 => ?_
  simp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 960#64) dqTab d ⟨7, by decide⟩ (by decide)
    _ n6 rb0 rb7 (hbb_call 0x80 (by decide)) hsp eb6 (by dsimp only [ctx]; sep_cancel; exact Entails.rfl) x19_7 x20_7 x21_7 x22_7 x23_7 x24_7 x25_7
    (by simp [x26_7, BitVec.add_assoc]) x27_7 x29_7 sp_7 v2_7 hs7
    fun rb8 x19_8 x20_8 x21_8 x22_8 x23_8 x24_8 x25_8 x26_8 x27_8 x29_8 sp_8 v2_8 hs8 => ?_
  simp only [Nat.reduceLT, ↓reduceIte]
  refine hit outPtr (tablePtr + 1120#64) dqTab d ⟨8, by decide⟩ (by decide)
    _ n7 rb0 rb8 (hbb_call 0x80 (by decide)) hsp eb7 (by dsimp only [ctx]; sep_cancel; exact Entails.rfl) x19_8 x20_8 x21_8 x22_8 x23_8 x24_8 x25_8
    (by simp [x26_8, BitVec.add_assoc]) x27_8 x29_8 sp_8 v2_8 hs8
    fun rb9 x19_9 x20_9 x21_9 x22_9 x23_9 _ _ _ _ x29_9 sp_9 v2_9 hs9 => ?_
  simp only [Nat.lt_irrefl, ↓reduceIte]
  have hep := proj_select_epilogue (onExit := onExit) (pl := pl) (ctx := ctx)
    (tabProps := ptsTo tablePtr dqTab (projNiels51Bytes n0) ∗
      ptsTo (tablePtr + 160#64) dqTab (projNiels51Bytes n1) ∗
      ptsTo (tablePtr + 320#64) dqTab (projNiels51Bytes n2) ∗
      ptsTo (tablePtr + 480#64) dqTab (projNiels51Bytes n3) ∗
      ptsTo (tablePtr + 640#64) dqTab (projNiels51Bytes n4) ∗
      ptsTo (tablePtr + 800#64) dqTab (projNiels51Bytes n5) ∗
      ptsTo (tablePtr + 960#64) dqTab (projNiels51Bytes n6) ∗
      ptsTo (tablePtr + 1120#64) dqTab (projNiels51Bytes n7))
    outPtr d P (select8 d fe51ProjNielsZero n0 n1 n2 n3 n4 n5 n6 n7) rb0 rb9
    hro_e0 (hbb_call 0x16c (by decide)) hout_bnd hsp hsp_bound hacc8_val
    x19_9 x20_9 x21_9 x22_9 x23_9 x29_9 sp_9 v2_9 hs9
  dsimp only [projSaved256, select8] at hep
  refine Reaches.conseq ?_ (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_perm)) hep
  dsimp only [ptsToU128, ctx]; sep_cancel

theorem proj_lookup_select_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide)
    (hven : ∀ off ∈ projSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗
          CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl))
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d) := by
  have hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym)
      (CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      subtleBlackBoxU8Spec := by
    rw [hsym_bb]; exact subtle_black_box_u8_atom_ok onExit pl
  exact proj_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d hBB hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect
