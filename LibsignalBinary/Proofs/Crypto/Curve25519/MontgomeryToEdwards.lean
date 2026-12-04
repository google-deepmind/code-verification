/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwardsPure

/-!
# Verification of `MontgomeryPoint::to_edwards` (`MontgomeryToEdwards`)

Proves the `0-sorry` `AbiCallOk` contract `montgomery_to_edwards_atom_ok` for
`curve25519_dalek::montgomery::MontgomeryPoint::to_edwards` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128
  sepConj_mono sepConj_mono_right ptsTo_uninit_of_full pers_dup
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (
  p25519 fpSub recoverXEven decodeEdDalek natToLeBytes
  fpPow fpInv
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51ToFp Fe51Tight
  fe51One fe51One_tight
  fe51WeakReduce fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props
  fe51Quot fe51CanonFromWeak
  packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
  fe51FromBytes fe51FromBytes_tight fe51ToFp_fe51FromBytes
  fe51MulSym fe51Pow2kSym fe51ToBytesSym
  subtleCtEq32Spec subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  fe51ToBytesSpec fe51ToBytesSpec_frameX16 fe51ToBytesSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  ptsToBytes32 ptsTo_bytes32_eq
  umaddl_ushr51_19 zext64_trunc32_19
  hwByte0_mask51 hwByte_shift_mask51
  hwByte6_bfi_sym_eq hwByte12_ubfx_sym_eq hwByte19_ubfx_sym_eq hwByte25_ubfx_sym_eq hwByte31_ubfx_sym_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  optEd51PtsTo decompressSpec decompressSpec_frameX16 decompressSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  decodeU255 montToEdwardsPure
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51Pow2kSpec fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30
  fe51Pow22501Spec fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30
  fe51MinusOne fe51MinusOne_tight fe51ToFp_minusOne roData_fe51MinusOne
  edwardsDecompressSym montgomeryToEdwardsCallOffsets
  montgomeryToEdwardsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwardsPure (
  hwByte12_bfi_sym_eq hwByte19_bfi_sym_eq hwByte25_bfi_sym_eq hwByte31_sign_sym_eq
  fe51CanonFromWeak_of_eq_fromBytes
  montToEdwardsPure_of_eq_neg_one
  length_natToLeBytes_32 length_packSigned yVal_exists_of_chain
  word64OfBytesLE_readSlice ptsTo_pair64_split ptsTo_pair128_split fe51Bytes_ptsToU128_eq
  packLimbs51_with_sign ct_eq_minus_one_eq
  bv64_add_add_const bv64_add_sub_const bias16_0_sub_one_add reaches_bind_regs
)
open LibsignalBinary.Generated.Crypto (
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId
  lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
)

attribute [local irreducible] recoverXEven fpInv fpPow

attribute [local simp]
  fe51ToBytesSpec_frameX16 fe51ToBytesSpec_frameX30
  subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30
  fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  decompressSpec_frameX16 decompressSpec_frameX30

/-! ## 1. Extracted Canonicalization Packing & Birational Inversion Blocks -/

set_option maxHeartbeats 400000 in
private theorem pack_u_from_78_reaches
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (rbMid : MachineRegs) (R : SepProp)
    (u0 r1 r2 r3 r4 : BitVec 64) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl)
    (hx8 : rbMid.x8 = u0) (hx21 : rbMid.x21 = r1) (hx23 : rbMid.x23 = r2)
    (hx24 : rbMid.x24 = r3) (hx25 : rbMid.x25 = r4) (hx29 : rbMid.x29 = bufPtr + 128#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.x0 = rbMid.x0 → rb'.x8 = bufPtr + 48#64 →
      rb'.x19 = rbMid.x19 → rb'.x20 = rbMid.x20 → rb'.x21 = r1 →
      rb'.x22 = rbMid.x22 → rb'.x23 = r2 → rb'.x24 = r3 → rb'.x25 = r4 →
      rb'.x26 = rbMid.x26 → rb'.x27 = rbMid.x27 → rb'.x28 = rbMid.x28 →
      rb'.x29 = bufPtr + 128#64 → rb'.x30 = rbMid.x30 → rb'.sp = rbMid.sp →
      rb'.simd = rbMid.simd →
      let u1 := r1 + (u0 >>> 51); let u2 := r2 + (u1 >>> 51)
      let u3 := r3 + (u2 >>> 51); let u4 := r4 + (u3 >>> 51)
      let c : Fe51 := ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩
      Reaches onExit
        (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id + 0x198#64)
        (ctx ∗ regsOwn rb' ∗ R ∗ ptsTo bufPtr .full (packLimbs51ToBytes32 c)) post) :
    Reaches onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id + 0x78#64)
      (ctx ∗ regsOwn rbMid ∗ R ∗ ptsToUninit bufPtr 32) post := by
  let u1 := r1 + (u0 >>> 51); let u2 := r2 + (u1 >>> 51)
  let u3 := r3 + (u2 >>> 51); let u4 := r4 + (u3 >>> 51)
  have hmid : rbMid =
      { rbMid with x8 := u0, x21 := r1, x23 := r2, x24 := r3, x25 := r4, x29 := bufPtr + 128#64 } := by
    cases rbMid; dsimp only at hx8 hx21 hx23 hx24 hx25 hx29
    subst hx8 hx21 hx23 hx24 hx25 hx29; rfl
  rw [hmid]
  stack_frame split bufPtr
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  sym_block to 0x198
  conv =>
    arg 3
    rw [hwByte0_mask51 u0, hwByte_shift_mask51 u0 8 (by decide),
        hwByte_shift_mask51 u0 16 (by decide), hwByte_shift_mask51 u0 24 (by decide),
        hwByte_shift_mask51 u0 32 (by decide), hwByte_shift_mask51 u0 40 (by decide),
        hwByte6_bfi_sym_eq u0 u1, hwByte_shift_mask51 u1 5 (by decide),
        hwByte_shift_mask51 u1 13 (by decide), hwByte_shift_mask51 u1 21 (by decide),
        hwByte_shift_mask51 u1 29 (by decide), hwByte_shift_mask51 u1 37 (by decide),
        hwByte12_bfi_sym_eq u1 u2, hwByte_shift_mask51 u2 2 (by decide),
        hwByte_shift_mask51 u2 10 (by decide), hwByte_shift_mask51 u2 18 (by decide),
        hwByte_shift_mask51 u2 26 (by decide), hwByte_shift_mask51 u2 34 (by decide),
        hwByte_shift_mask51 u2 42 (by decide), hwByte19_bfi_sym_eq u2 u3,
        hwByte_shift_mask51 u3 7 (by decide), hwByte_shift_mask51 u3 15 (by decide),
        hwByte_shift_mask51 u3 23 (by decide), hwByte_shift_mask51 u3 31 (by decide),
        hwByte_shift_mask51 u3 39 (by decide), hwByte25_bfi_sym_eq u3 u4,
        hwByte_shift_mask51 u4 4 (by decide), hwByte_shift_mask51 u4 12 (by decide),
        hwByte_shift_mask51 u4 20 (by decide), hwByte_shift_mask51 u4 28 (by decide),
        hwByte_shift_mask51 u4 36 (by decide), hwByte31_ubfx_sym_eq u4]
  apply reaches_bind_regs; intro rb' hrb'
  have hgoal := hcont rb'
    (by rw [hrb'])
    (by rw [hrb']; dsimp only []; exact bv64_add_sub_const bufPtr 128 80 (by omega))
    (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
  dsimp only [packLimbs51ToBytes32] at hgoal
  rw [ptsTo_bytes32_eq] at hgoal
  dsimp only [ptsToBytes32] at hgoal
  exact Reaches.mono_pre (by sep_perm) hgoal

set_option maxHeartbeats 400000 in
private theorem pack_y_from_2e4_reaches
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bufPtr outPtr : BitVec 64) (rbMid : MachineRegs) (R : SepProp)
    (v0 r1 r2 r3 r4 w20 : BitVec 64) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl)
    (hx0 : rbMid.x0 = bufPtr)
    (hx8 : rbMid.x8 = r4) (hx9 : rbMid.x9 = r3) (hx10 : rbMid.x10 = r2)
    (hx11 : rbMid.x11 = r1) (hx12 : rbMid.x12 = v0)
    (hx19 : rbMid.x19 = outPtr) (hx20 : rbMid.x20 = w20) (hx29 : rbMid.x29 = bufPtr + 128#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.x0 = bufPtr → rb'.x8 = outPtr →
      rb'.x19 = outPtr → rb'.x20 = w20 → rb'.x21 = rbMid.x21 →
      rb'.x22 = rbMid.x22 → rb'.x23 = rbMid.x23 → rb'.x24 = rbMid.x24 → rb'.x25 = rbMid.x25 →
      rb'.x26 = rbMid.x26 → rb'.x27 = rbMid.x27 → rb'.x28 = rbMid.x28 →
      rb'.x29 = bufPtr + 128#64 → rb'.x30 = rbMid.x30 → rb'.sp = rbMid.sp →
      rb'.simd = rbMid.simd →
      let v1 := r1 + (v0 >>> 51); let v2 := r2 + (v1 >>> 51)
      let v3 := r3 + (v2 >>> 51); let v4 := r4 + (v3 >>> 51)
      let c : Fe51 := ⟨v0 &&& mask51, v1 &&& mask51, v2 &&& mask51, v3 &&& mask51, v4 &&& mask51⟩
      let bs := (packLimbs51ToBytes32 c).take 31 ++
        [((packLimbs51ToBytes32 c).getD 31 0#8) ||| (w20.truncate 8 <<< 7)]
      Reaches onExit
        (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id + 0x408#64)
        (ctx ∗ regsOwn rb' ∗ R ∗ ptsTo bufPtr .full bs) post) :
    Reaches onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id + 0x2e4#64)
      (ctx ∗ regsOwn rbMid ∗ R ∗ ptsToUninit bufPtr 32) post := by
  let v1 := r1 + (v0 >>> 51); let v2 := r2 + (v1 >>> 51)
  let v3 := r3 + (v2 >>> 51); let v4 := r4 + (v3 >>> 51)
  have hmid : rbMid = { rbMid with
      x0 := bufPtr, x8 := r4, x9 := r3, x10 := r2, x11 := r1, x12 := v0,
      x19 := outPtr, x20 := w20, x29 := bufPtr + 128#64 } := by
    cases rbMid; dsimp only at hx0 hx8 hx9 hx10 hx11 hx12 hx19 hx20 hx29
    subst hx0 hx8 hx9 hx10 hx11 hx12 hx19 hx20 hx29; rfl
  rw [hmid]
  stack_frame split bufPtr
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  sym_block to 0x408
  conv =>
    arg 3
    rw [hwByte0_mask51 v0, hwByte_shift_mask51 v0 8 (by decide),
        hwByte_shift_mask51 v0 16 (by decide), hwByte_shift_mask51 v0 24 (by decide),
        hwByte_shift_mask51 v0 32 (by decide), hwByte_shift_mask51 v0 40 (by decide),
        hwByte6_bfi_sym_eq v0 v1, hwByte_shift_mask51 v1 5 (by decide),
        hwByte_shift_mask51 v1 13 (by decide), hwByte_shift_mask51 v1 21 (by decide),
        hwByte_shift_mask51 v1 29 (by decide), hwByte_shift_mask51 v1 37 (by decide),
        hwByte12_ubfx_sym_eq v1 v2, hwByte_shift_mask51 v2 2 (by decide),
        hwByte_shift_mask51 v2 10 (by decide), hwByte_shift_mask51 v2 18 (by decide),
        hwByte_shift_mask51 v2 26 (by decide), hwByte_shift_mask51 v2 34 (by decide),
        hwByte_shift_mask51 v2 42 (by decide), hwByte19_ubfx_sym_eq v2 v3,
        hwByte_shift_mask51 v3 7 (by decide), hwByte_shift_mask51 v3 15 (by decide),
        hwByte_shift_mask51 v3 23 (by decide), hwByte_shift_mask51 v3 31 (by decide),
        hwByte_shift_mask51 v3 39 (by decide), hwByte25_ubfx_sym_eq v3 v4,
        hwByte_shift_mask51 v4 4 (by decide), hwByte_shift_mask51 v4 12 (by decide),
        hwByte_shift_mask51 v4 20 (by decide), hwByte_shift_mask51 v4 28 (by decide),
        hwByte_shift_mask51 v4 36 (by decide), hwByte31_sign_sym_eq v4 w20]
  apply reaches_bind_regs; intro rb' hrb'
  have hgoal := hcont rb'
    (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by rw [hrb'])
  dsimp only [] at hgoal
  rw [packLimbs51_with_sign _ (w20.truncate 8), ptsTo_bytes32_eq] at hgoal
  dsimp only [ptsToBytes32] at hgoal
  exact Reaches.mono_pre (by sep_perm) hgoal

set_option maxHeartbeats 400000 in
private theorem birational_inv_from_1b8_reaches
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (sp outPtr w20 : BitVec 64) (uBytes : List (BitVec 8)) (uFe : Fe51)
    (rbMid : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bound : 400 ≤ sp.toNat)
    (huFe_tight : Fe51Tight uFe)
    (hu_dec : fe51ToFp uFe = decodeU255 uBytes % p25519)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl)
    (hcall_p250 : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.callTarget rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id
          0x230 (.atom rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId 0))
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hcall_p2k : ∀ dst src dqIn fe k,
      AbiCallOk onExit
        (pl.callTarget rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id
          0x268 (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hcall_mul : ∀ off, off ∈ montgomeryToEdwardsCallOffsets → ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hx19 : rbMid.x19 = outPtr) (hx20 : rbMid.x20 = w20)
    (hx21 : rbMid.x21 = uFe.l1) (hx22 : rbMid.x22 = uFe.l0) (hx23 : rbMid.x23 = uFe.l2)
    (hx24 : rbMid.x24 = uFe.l3) (hx25 : rbMid.x25 = uFe.l4)
    (hx29 : rbMid.x29 = sp - 400#64 + 304#64) (hsp_mid : rbMid.sp = sp - 400#64)
    (hcont : ∀ (yFe : Fe51) (yVal : Nat) (rb2 : MachineRegs),
      Fe51Tight yFe →
      fe51ToFp yFe = yVal →
      (∀ (ySigned : List (BitVec 8)) (sign : BitVec 8),
        ySigned = (natToLeBytes 32 yVal).take 31 ++ [((natToLeBytes 32 yVal).getD 31 0#8) ||| (sign <<< 7)] →
        (decodeU255 uBytes % p25519 == p25519 - 1) = false →
        decodeEdDalek ySigned = montToEdwardsPure uBytes (sign.toNat &&& 1)) →
      let ry := fe51WeakReduce yFe.l0 yFe.l1 yFe.l2 yFe.l3 yFe.l4
      let v0 := ry.l0 + fe51Quot ry * 19#64
      rb2.x0 = sp - 400#64 + 176#64 →
      rb2.x8 = ry.l4 → rb2.x9 = ry.l3 → rb2.x10 = ry.l2 → rb2.x11 = ry.l1 → rb2.x12 = v0 →
      rb2.x19 = outPtr → rb2.x20 = w20 → rb2.x27 = rbMid.x27 →
      rb2.x29 = sp - 400#64 + 304#64 → rb2.sp = sp - 400#64 →
      Carbon.CalleeSavedPreserved
        { rbMid with x21 := sp - 400#64 + 128#64, x26 := 19#64 } rb2 →
      Reaches onExit
        (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id + 0x2e4#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (sp - 400#64) 2240 ∗ R ∗
         ptsToUninit (sp - 400#64) 8 ∗ ptsToUninit (sp - 400#64 + 8#64) 40 ∗
         ptsToUninit (sp - 400#64 + 48#64) 40 ∗ ptsToUninit (sp - 400#64 + 88#64) 40 ∗
         ptsToUninit (sp - 400#64 + 128#64) 40 ∗ ptsToUninit (sp - 400#64 + 168#64) 8 ∗
         ptsToUninit (sp - 400#64 + 176#64) 32 ∗ ptsToUninit (sp - 400#64 + 208#64) 8 ∗
         ptsToUninit (sp - 400#64 + 216#64) 8 ∗ ptsToUninit (sp - 400#64 + 224#64) 40 ∗
         ptsToUninit (sp - 400#64 + 264#64) 40) post) :
    Reaches onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id + 0x1b8#64)
      (ctx ∗ regsOwn rbMid ∗ StackBelow (sp - 400#64) 2240 ∗ R ∗
       ptsToUninit (sp - 400#64) 176 ∗ ptsToUninit (sp - 400#64 + 176#64) 32 ∗
       ptsToUninit (sp - 400#64 + 208#64) 16 ∗ ptsToUninit (sp - 400#64 + 224#64) 80) post := by
  have hmid : rbMid = { rbMid with
      x19 := outPtr, x20 := w20, x21 := uFe.l1, x22 := uFe.l0, x23 := uFe.l2,
      x24 := uFe.l3, x25 := uFe.l4, x29 := sp - 400#64 + 304#64, sp := sp - 400#64 } := by
    cases rbMid; dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_mid
    subst hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_mid; rfl
  rw [hmid]
  have hsp_slot_bnd (off sz : Nat) (hoff : off + sz ≤ 400) :
      (sp - 400#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
    have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
    have hsub : (sp - 400#64).toNat = sp.toNat - 400 := by
      rw [BitVec.toNat_sub_of_le]; · rfl
      · rw [BitVec.le_def]; exact hsp_bound
    have hoff_val : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, hsub, hoff_val, Nat.mod_eq_of_lt (by omega)]; omega
  have hp176 : (sp - 400#64 + 304#64) - 128#64 = sp - 400#64 + 176#64 :=
    bv64_add_sub_const (sp - 400#64) 304 128 (by omega)
  have hp208 : (sp - 400#64 + 304#64) - 96#64 = sp - 400#64 + 208#64 :=
    bv64_add_sub_const (sp - 400#64) 304 96 (by omega)
  have hp224 : (sp - 400#64 + 304#64) - 80#64 = sp - 400#64 + 224#64 :=
    bv64_add_sub_const (sp - 400#64) 304 80 (by omega)
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  stack_frame split (sp - 400#64) [8, 16, 16, 8, 40, 16, 16, 8, 16, 16, 8, 8]
  stack_frame split (sp - 400#64 + 208#64) [8, 8]
  sym_block
  (conv =>
    arg 3
    simp only [ptsTo_pair64_split, bv64_add_add_const, Nat.reduceAdd, BitVec.ofNat_eq_ofNat,
               zext64_trunc32_19, umaddl_ushr51_19, bias16_0_sub_one_add]
    unfold ptsToU64)
  obtain ⟨uMinus1, huMinus1_def⟩ : ∃ uMinus1, uMinus1 = fe51Sub uFe fe51One := ⟨_, rfl⟩
  obtain ⟨uPlus1, huPlus1_def⟩ : ∃ uPlus1, uPlus1 = fe51Add uFe fe51One := ⟨_, rfl⟩
  have hsub_props : Fe51Tight uMinus1 ∧ fe51ToFp uMinus1 = fpSub (fe51ToFp uFe) (fe51ToFp fe51One) := by
    rw [huMinus1_def]; exact fe51Sub_props huFe_tight.toWide fe51One_tight.toWide
  have hadd_wide : Field51Base.Fe51Wide uPlus1 := by
    rw [huPlus1_def]; exact (fe51Add_wide_of_tight huFe_tight fe51One_tight).1
  have hm1 : (ptsToU64 (sp - 400#64 + 8#64) .full (fe51Sub uFe fe51One).l0 ∗
      ptsToU64 (sp - 400#64 + 16#64) .full (fe51Sub uFe fe51One).l1 ∗
      ptsToU64 (sp - 400#64 + 24#64) .full (fe51Sub uFe fe51One).l2 ∗
      ptsToU64 (sp - 400#64 + 32#64) .full (fe51Sub uFe fe51One).l3 ∗
      ptsToU64 (sp - 400#64 + 40#64) .full (fe51Sub uFe fe51One).l4) =
      ptsTo (sp - 400#64 + 8#64) .full (fe51Bytes uMinus1) := by
    rw [huMinus1_def, ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo]
    simp only [bv64_add_add_const]
  have hp1 : (ptsToU64 (sp - 400#64 + 88#64) .full (fe51Add uFe fe51One).l0 ∗
      ptsToU64 (sp - 400#64 + 96#64) .full (fe51Add uFe fe51One).l1 ∗
      ptsToU64 (sp - 400#64 + 104#64) .full (fe51Add uFe fe51One).l2 ∗
      ptsToU64 (sp - 400#64 + 112#64) .full (fe51Add uFe fe51One).l3 ∗
      ptsToU64 (sp - 400#64 + 120#64) .full (fe51Add uFe fe51One).l4) =
      ptsTo (sp - 400#64 + 88#64) .full (fe51Bytes uPlus1) := by
    rw [huPlus1_def, ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo]
    simp only [bv64_add_add_const]
  unfold ptsToU64 at hm1 hp1
  dsimp only [fe51Sub, fe51Add, fe51One, fe51WeakReduce, Field51Base.bias16_k, mask51] at hm1 hp1
  simp only [BitVec.sub_zero, BitVec.add_zero] at hm1 hp1
  sep_rw [hm1, hp1]
  have hb224_80 := hsp_slot_bnd 224 80 (by decide); have hb88_40 := hsp_slot_bnd 88 40 (by decide)
  have hb224_40 := hsp_slot_bnd 224 40 (by decide); have hb128_40 := hsp_slot_bnd 128 40 (by decide)
  have hb48_40 := hsp_slot_bnd 48 40 (by decide); have hb176_40 := hsp_slot_bnd 176 40 (by decide)
  have hb8_40 := hsp_slot_bnd 8 40 (by decide)
  sym_call (hcall_p250 (sp - 400#64 + 224#64) (sp - 400#64 + 88#64) .full uPlus1)
  sym_open_inv as ⟨t19, t3, ht19_t, ht3_t, ht19_fp, ht3_fp⟩
  have hcs1 := hcs
  rw [fe51Bytes_ptsToU128_eq (sp - 400#64 + 224#64) .full t19,
      fe51Bytes_ptsToU128_eq (sp - 400#64 + 264#64) .full t3]
  simp only [bv64_add_add_const, Nat.reduceAdd]
  sym_block
  (conv =>
    arg 3
    simp only [ptsTo_pair128_split, hp208, bv64_add_add_const, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    unfold ptsToU128 ptsToU64)
  have ht19_224 := (fe51Bytes_ptsToU128_eq (sp - 400#64 + 224#64) .full t19).symm
  have ht3_264 := (fe51Bytes_ptsToU128_eq (sp - 400#64 + 264#64) .full t3).symm
  have ht19_128 := (fe51Bytes_ptsToU128_eq (sp - 400#64 + 128#64) .full t19).symm
  have ht3_176 := (fe51Bytes_ptsToU128_eq (sp - 400#64 + 176#64) .full t3).symm
  simp only [bv64_add_add_const, Nat.reduceAdd] at ht19_224 ht3_264 ht19_128 ht3_176
  unfold ptsToU128 ptsToU64 at ht19_224 ht3_264 ht19_128 ht3_176
  sep_rw [ht19_128, ht3_176, ht19_224, ht3_264, ptsTo_uninit_of_full (sp - 400#64 + 224#64) (fe51Bytes t19)]
  rw [Field51Base.length_fe51Bytes t19]
  have ht19_w := ht19_t.toWide
  sym_call (hcall_p2k (sp - 400#64 + 224#64) (sp - 400#64 + 128#64) .full t19 5)
  sym_open_inv as ⟨sFe, hs_t, hs_fp⟩
  have hcs2 := hcs
  sym_block
  have hs_w := hs_t.toWide; have ht3_w := ht3_t.toWide
  sym_call (hcall_mul 0x278 (by decide) (sp - 400#64 + 48#64)
    (sp - 400#64 + 224#64) (sp - 400#64 + 176#64) .full .full sFe t3)
  sym_open_inv as ⟨invFe, hinv_t, hinv_fp⟩
  have hcs3 := hcs
  sep_rw [ptsTo_uninit_of_full (sp - 400#64 + 224#64) (fe51Bytes sFe)]
  rw [Field51Base.length_fe51Bytes sFe]
  sym_block
  have hum1_w := hsub_props.1.toWide; have hinv_w := hinv_t.toWide
  sym_call (hcall_mul 0x288 (by decide) (sp - 400#64 + 224#64)
    (sp - 400#64 + 8#64) (sp - 400#64 + 48#64) .full .full uMinus1 invFe)
  sym_open_inv as ⟨yFe, hy_t, hy_fp⟩
  have hcs4 := hcs
  rw [ptsTo_fe51Bytes_eq (sp - 400#64 + 224#64) .full yFe]
  dsimp only [fe51PtsTo]; simp only [bv64_add_add_const, Nat.reduceAdd]
  sep_rw [ptsTo_uninit_of_full (sp - 400#64 + 8#64) (fe51Bytes uMinus1),
          ptsTo_uninit_of_full (sp - 400#64 + 48#64) (fe51Bytes invFe),
          ptsTo_uninit_of_full (sp - 400#64 + 88#64) (fe51Bytes uPlus1),
          ptsTo_uninit_of_full (sp - 400#64 + 128#64) (fe51Bytes t19),
          ptsTo_uninit_of_full (sp - 400#64 + 176#64) (fe51Bytes t3),
          ptsTo_uninit_of_full (sp - 400#64 + 264#64) (fe51Bytes t3)]
  rw [Field51Base.length_fe51Bytes uMinus1, Field51Base.length_fe51Bytes invFe,
      Field51Base.length_fe51Bytes uPlus1, Field51Base.length_fe51Bytes t19,
      Field51Base.length_fe51Bytes t3]
  obtain ⟨ry, hry⟩ : ∃ ry, ry = fe51WeakReduce yFe.l0 yFe.l1 yFe.l2 yFe.l3 yFe.l4 := ⟨_, rfl⟩
  have hry0 : (yFe.l0 &&& mask51) + (yFe.l4 >>> 51) * 19#64 = ry.l0 := by rw [hry]; rfl
  have hry1 : (yFe.l1 &&& mask51) + (yFe.l0 >>> 51) = ry.l1 := by rw [hry]; rfl
  have hry2 : (yFe.l2 &&& mask51) + (yFe.l1 >>> 51) = ry.l2 := by rw [hry]; rfl
  have hry3 : (yFe.l3 &&& mask51) + (yFe.l2 >>> 51) = ry.l3 := by rw [hry]; rfl
  have hry4 : (yFe.l4 &&& mask51) + (yFe.l3 >>> 51) = ry.l4 := by rw [hry]; rfl
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 = ry.l0 + fe51Quot ry * 19#64 := ⟨_, rfl⟩
  have hqy : ry.l0 + ((ry.l4 + ((ry.l3 + ((ry.l2 + ((ry.l1 + ((ry.l0 + 19#64) >>> 51)) >>> 51)) >>> 51)) >>> 51)) >>> 51) * 19#64 = v0 := hv0.symm
  sym_block to 0x2e4
  (conv in (regsOwn _) => simp only [zext64_trunc32_19, umaddl_ushr51_19, hm51_lit, hry0, hry1, hry2, hry3, hry4]; rw [hqy])
  apply reaches_bind_regs; intro rb2 hrb2
  have hy_fold : (ptsToU64 (sp - 400#64 + 224#64) .full yFe.l0 ∗
      ptsToU64 (sp - 400#64 + 232#64) .full yFe.l1 ∗
      ptsToU64 (sp - 400#64 + 240#64) .full yFe.l2 ∗
      ptsToU64 (sp - 400#64 + 248#64) .full yFe.l3 ∗
      ptsToU64 (sp - 400#64 + 256#64) .full yFe.l4) =
      ptsTo (sp - 400#64 + 224#64) .full (fe51Bytes yFe) := by
    rw [ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo]; simp only [bv64_add_add_const, Nat.reduceAdd]
  sep_rw [hy_fold, ptsTo_uninit_of_full (sp - 400#64 + 224#64) (fe51Bytes yFe)]
  rw [Field51Base.length_fe51Bytes yFe]
  stack_frame split (sp - 400#64 + 176#64) [32, 8]
  obtain ⟨yVal, hy_val_eq, hy_bridge⟩ :=
    yVal_exists_of_chain uBytes uFe uMinus1 uPlus1 t19 t3 sFe invFe yFe
      huFe_tight hu_dec hsub_props.2 huPlus1_def ht19_fp ht3_fp hs_fp hinv_fp hy_fp
  have hgoal := hcont yFe yVal rb2 hy_t hy_val_eq hy_bridge
    (by rw [hrb2]; dsimp only []; exact hp176)
    (by rw [hrb2, hry])
    (by rw [hrb2, hry])
    (by rw [hrb2, hry])
    (by rw [hrb2, hry])
    (by rw [hrb2, hv0, hry])
    (by rw [hrb2]) (by rw [hrb2])
    (by rw [hrb2])
    (by rw [hrb2]) (by rw [hrb2])
    (by
      rw [hrb2, hmid]
      exact {
        d8_eq := (hcs4.d8_eq.trans hcs3.d8_eq).trans (hcs2.d8_eq.trans hcs1.d8_eq)
        d9_eq := (hcs4.d9_eq.trans hcs3.d9_eq).trans (hcs2.d9_eq.trans hcs1.d9_eq)
        d10_eq := (hcs4.d10_eq.trans hcs3.d10_eq).trans (hcs2.d10_eq.trans hcs1.d10_eq)
        d11_eq := (hcs4.d11_eq.trans hcs3.d11_eq).trans (hcs2.d11_eq.trans hcs1.d11_eq)
        d12_eq := (hcs4.d12_eq.trans hcs3.d12_eq).trans (hcs2.d12_eq.trans hcs1.d12_eq)
        d13_eq := (hcs4.d13_eq.trans hcs3.d13_eq).trans (hcs2.d13_eq.trans hcs1.d13_eq)
        d14_eq := (hcs4.d14_eq.trans hcs3.d14_eq).trans (hcs2.d14_eq.trans hcs1.d14_eq)
        d15_eq := (hcs4.d15_eq.trans hcs3.d15_eq).trans (hcs2.d15_eq.trans hcs1.d15_eq)
      })
  exact Reaches.mono_pre (by sep_perm) hgoal

/-! ## 2. `MontgomeryPoint::to_edwards` (`montgomery_to_edwards_atom_ok`) -/

set_option maxHeartbeats 400000 in
private theorem montgomery_to_edwards_of_mOne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8)
    (mOne : Fe51) (hm1_wide : Field51Base.Fe51Wide mOne) (hmOne_fp : fe51ToFp mOne = p25519 - 1)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl)
    (hdup_ro : ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
       ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id) .discarded (fe51Bytes mOne)))
    (hven : ∀ off ∈ montgomeryToEdwardsCallOffsets,
      pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id off = none)
    (hto_bytes_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dqIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdecomp_ok : ∀ dst src dqIn yBs,
      AbiCallOk onExit (pl.symAddr edwardsDecompressSym) ctx (decompressSpec dst src dqIn yBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id)
      ctx (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign) := by
  let myId := rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id
  have hcall_tb (dst src : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit
        (pl.callTarget myId 0x198 (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes" false))
        ctx (fe51ToBytesSpec dst src dqIn fe) := by
    have hv := hven 0x198 (by decide)
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hto_bytes_ok dst src dqIn fe
  have hcall_ct (pA pB : BitVec 64) (dA dB : Dfrac) (bsA bsB : List (BitVec 8)) :
      AbiCallOk onExit
        (pl.callTarget myId 0x1a4 (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB) := by
    have hv := hven 0x1a4 (by decide)
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; simp only [BitVec.add_zero]
    exact hct_eq_ok pA pB dA dB bsA bsB
  have hcall_p250 (dst src : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit
        (pl.callTarget myId 0x230 (.atom rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId 0))
        ctx (fe51Pow22501Spec dst src dqIn fe) := by
    have hv := hven 0x230 (by decide)
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; simp only [BitVec.add_zero]
    exact hpow22501_ok dst src dqIn fe
  have hcall_p2k (dst src : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
      AbiCallOk onExit
        (pl.callTarget myId 0x268 (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctx (fe51Pow2kSpec dst src dqIn fe k) := by
    have hv := hven 0x268 (by decide)
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hpow2k_ok dst src dqIn fe k
  have hcall_mul (off : Nat) (hm : off ∈ montgomeryToEdwardsCallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit
        (pl.callTarget myId off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven off hm
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hmul_ok dst pA pB dA dB a b
  have hcall_dec (dst src : BitVec 64) (dqIn : Dfrac) (yBs : List (BitVec 8)) :
      AbiCallOk onExit
        (pl.callTarget myId 0x408 (.sym "_RNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompress" false))
        ctx (decompressSpec dst src dqIn yBs) := by
    have hv := hven 0x408 (by decide)
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hdecomp_ok dst src dqIn yBs
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [montgomeryToEdwardsSpec]
  obtain ⟨resOpt, hresOpt⟩ : ∃ resOpt, resOpt = montToEdwardsPure uBytes (sign.toNat &&& 1) := ⟨_, rfl⟩
  rw [← hresOpt]
  refine Reaches.mono_pre (sepConj_mono hdup_ro Entails.rfl) ?_
  have hcode_ro :
      (ctx ∗ ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id) .discarded
        (fe51Bytes mOne)) ⊢
        CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  sym_open_inv as ⟨_hro_al, hro_bnd, hx8, hx0, hx1, hlen, hout_al, hout_bnd, hu_bnd⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hx1 hsp; subst x8 x0
  obtain ⟨uFe, huFe_def, huFe_tight, hu_dec⟩ :
      ∃ uFe : Fe51, uFe = fe51FromBytes uBytes ∧ Fe51Tight uFe ∧
        fe51ToFp uFe = decodeU255 uBytes % p25519 :=
    ⟨fe51FromBytes uBytes, rfl, fe51FromBytes_tight uBytes, by
      rw [fe51ToFp_fe51FromBytes hlen]; unfold decodeU255; rw [List.take_of_length_le (by omega)]⟩
  sym_stack_alloc 400; dsimp only at hsp_bound
  have hsp_slot_bnd (off sz : Nat) (hoff : off + sz ≤ 400) :
      (sp - 400#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
    have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
    have hsub : (sp - 400#64).toNat = sp.toNat - 400 := by
      rw [BitVec.toNat_sub_of_le]; · rfl
      · rw [BitVec.le_def]; exact hsp_bound
    have hoff_val : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, hsub, hoff_val, Nat.mod_eq_of_lt (by omega)]; omega
  stack_frame split (sp - 400#64) [176, 32, 16, 32, 48, 16, 8, 8, 16, 16, 16, 16]
  have hm51_ubfx : BitVec.ofNat 64 (Nat.shiftLeft 1 51 - 1) = mask51 := rfl
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  have hul0 : (Arm64.word64OfBytesLE uBytes 0 &&& mask51) = uFe.l0 := by rw [huFe_def]; rfl
  have hul1 : ((Arm64.word64OfBytesLE uBytes 6 >>> 3) &&& mask51) = uFe.l1 := by rw [huFe_def]; rfl
  have hul2 : ((Arm64.word64OfBytesLE uBytes 12 >>> 6) &&& mask51) = uFe.l2 := by rw [huFe_def]; rfl
  have hul3 : ((Arm64.word64OfBytesLE uBytes 19 >>> 1) &&& mask51) = uFe.l3 := by rw [huFe_def]; rfl
  have hul4 : ((Arm64.word64OfBytesLE uBytes 24 >>> 12) &&& mask51) = uFe.l4 := by rw [huFe_def]; rfl
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = uFe.l0 + fe51Quot uFe * 19#64 := ⟨_, rfl⟩
  have hqu : uFe.l0 + ((uFe.l4 + ((uFe.l3 + ((uFe.l2 + ((uFe.l1 + ((uFe.l0 + 19#64) >>> 51)) >>> 51)) >>> 51)) >>> 51)) >>> 51) * 19#64 = u0 := hu0.symm
  obtain ⟨uBs, huBs_def, huBs_len⟩ :
      ∃ uBs, uBs = natToLeBytes 32 (fe51ToFp uFe) ∧ uBs.length = 32 := ⟨_, rfl, length_natToLeBytes_32 _⟩
  obtain ⟨mBs, hmBs_def, hmBs_len⟩ :
      ∃ mBs, mBs = natToLeBytes 32 (fe51ToFp mOne) ∧ mBs.length = 32 := ⟨_, rfl, length_natToLeBytes_32 _⟩
  obtain ⟨eqM1, heqM1⟩ : ∃ eqM1 : Bool, eqM1 = (decodeU255 uBytes % p25519 == p25519 - 1) := ⟨_, rfl⟩
  sym_block to 0x78
  (conv in (regsOwn _) => simp only [word64OfBytesLE_readSlice, zext64_trunc32_19, umaddl_ushr51_19, hm51_ubfx, hm51_lit, hul0, hul1, hul2, hul3, hul4]; rw [hqu])
  obtain ⟨R_saved, hR_saved⟩ : ∃ R_saved : SepProp, R_saved =
      (ptsTo (sp - 400#64 + 304#64) .full (Arm64.leBytes64 x29 ++ Arm64.leBytes64 x30) ∗
       ptsTo (sp - 400#64 + 320#64) .full (Arm64.leBytes64 x28) ∗
       ptsToUninit (sp - 400#64 + 328#64) 8 ∗
       ptsTo (sp - 400#64 + 336#64) .full (Arm64.leBytes64 x26 ++ Arm64.leBytes64 x25) ∗
       ptsTo (sp - 400#64 + 352#64) .full (Arm64.leBytes64 x24 ++ Arm64.leBytes64 x23) ∗
       ptsTo (sp - 400#64 + 368#64) .full (Arm64.leBytes64 x22 ++ Arm64.leBytes64 x21) ∗
       ptsTo (sp - 400#64 + 384#64) .full (Arm64.leBytes64 x20 ++ Arm64.leBytes64 x19)) := ⟨_, rfl⟩
  apply reaches_bind_regs; intro rb0 hrb0
  let R_u : SepProp :=
    StackBelow (sp - 400#64) 2240 ∗ ptsTo uPtr dqU uBytes ∗ ptsToUninit outPtr 168 ∗
    ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id) .discarded (fe51Bytes mOne) ∗
    ptsToUninit (sp - 400#64) 176 ∗ ptsToUninit (sp - 400#64 + 208#64) 16 ∗
    ptsToUninit (sp - 400#64 + 224#64) 32 ∗ ptsToUninit (sp - 400#64 + 256#64) 48 ∗ R_saved
  refine Reaches.mono_pre ?_
    (pack_u_from_78_reaches (sp - 400#64 + 176#64) rb0 R_u u0 uFe.l1 uFe.l2 uFe.l3 uFe.l4
      hcode (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0])
      (by rw [hrb0]; dsimp only []; exact (bv64_add_add_const (sp - 400#64) 176 128).symm) ?_)
  · dsimp only [R_u]; rw [hR_saved]; sep_perm
  intro rb1 hx0_1 hx8_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 _hx30_1 hsp_1 hsimd_1
  dsimp only []
  have hbytes_u :
      packLimbs51ToBytes32
        ⟨u0 &&& mask51, (uFe.l1 + (u0 >>> 51)) &&& mask51,
         (uFe.l2 + ((uFe.l1 + (u0 >>> 51)) >>> 51)) &&& mask51,
         (uFe.l3 + ((uFe.l2 + ((uFe.l1 + (u0 >>> 51)) >>> 51)) >>> 51)) &&& mask51,
         (uFe.l4 + ((uFe.l3 + ((uFe.l2 + ((uFe.l1 + (u0 >>> 51)) >>> 51)) >>> 51)) >>> 51)) &&& mask51⟩ = uBs := by
    rw [hu0]; change packLimbs51ToBytes32 (fe51CanonFromWeak uFe) = uBs
    rw [fe51CanonFromWeak_of_eq_fromBytes huFe_def, ← fe51ToBytesPure,
        fe51ToBytesPure_eq_natToLeBytes huFe_tight.toWide, huBs_def]
  rw [hbytes_u]
  have hrb1 : rb1 = { rb1 with
      x0 := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id,
      x8 := sp - 400#64 + 224#64, x19 := outPtr, x20 := (x1.truncate 32).zeroExtend 64,
      x21 := uFe.l1, x22 := uFe.l0, x23 := uFe.l2, x24 := uFe.l3, x25 := uFe.l4,
      x26 := x26, x27 := x27, x28 := x28, x29 := sp - 400#64 + 304#64,
      sp := sp - 400#64, simd := simd } := by
    have hx0_1' : rb1.x0 = pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id := by
      rw [hx0_1, hrb0]; dsimp only []
      try rw [Carbon.ObjLink.LinkPlacement.resolveTarget_zero]
      try rw [Carbon.ObjLink.LinkPlacement.targetBase_atom_zero]
      first | rfl | simp [Carbon.ObjLink.LinkPlacement.resolveTarget, Carbon.ObjLink.LinkPlacement.targetBase]
    have hx8_1' : rb1.x8 = sp - 400#64 + 224#64 := by
      rw [hx8_1]; exact bv64_add_add_const (sp - 400#64) 176 48
    have hx19_1' : rb1.x19 = outPtr := by rw [hx19_1, hrb0]
    have hx20_1' : rb1.x20 = (x1.truncate 32).zeroExtend 64 := by
      rw [hx20_1, hrb0]; dsimp only []; simp
    have hx29_1' : rb1.x29 = sp - 400#64 + 304#64 := by
      rw [hx29_1]; exact bv64_add_add_const (sp - 400#64) 176 128
    rw [hrb0] at hx22_1 hx26_1 hx27_1 hx28_1 hsp_1 hsimd_1
    cases rb1
    dsimp only at hx0_1' hx8_1' hx19_1' hx20_1' hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1' hsp_1 hsimd_1 ⊢
    subst hx0_1' hx8_1' hx19_1' hx20_1' hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1' hsp_1 hsimd_1
    rfl
  rw [hrb1]; dsimp only [R_u]
  have hb176_32 := hsp_slot_bnd 176 32 (by decide); have hb224_32 := hsp_slot_bnd 224 32 (by decide)
  have hro_bnd64 : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id).toNat + 40 ≤ 2 ^ 64 := by omega
  have hp176 : (sp - 400#64 + 304#64) - 128#64 = sp - 400#64 + 176#64 :=
    bv64_add_sub_const (sp - 400#64) 304 128 (by omega)
  have hp224 : (sp - 400#64 + 304#64) - 80#64 = sp - 400#64 + 224#64 :=
    bv64_add_sub_const (sp - 400#64) 304 80 (by omega)
  sym_call (hcall_tb (sp - 400#64 + 224#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id) .discarded mOne)
  sym_open_inv
  sep_rw [congrArg (ptsTo (sp - 400#64 + 224#64) .full) hmBs_def.symm]
  sym_block
  sym_call (hcall_ct (sp - 400#64 + 176#64) (sp - 400#64 + 224#64) .full .full uBs mBs)
  sym_open_inv as ⟨hx0_ct⟩
  rw [hx0_ct, ct_eq_minus_one_eq uBytes uBs mBs uFe mOne eqM1 huBs_def hmBs_def hmOne_fp hu_dec heqM1]
  sym_block
  sym_branch hbr
  · -- `tst w0, #0xff; b.eq 0x1b8` taken -> `u != p25519 - 1`
    have hne : (decodeU255 uBytes % p25519 == p25519 - 1) = false := by
      rw [← heqM1]
      cases eqM1
      · rfl
      · exact absurd hbr (by decide)
    apply reaches_bind_regs; intro rb1b8 hrb1b8
    sep_rw [ptsTo_uninit_of_full (sp - 400#64 + 176#64) uBs,
            ptsTo_uninit_of_full (sp - 400#64 + 224#64) mBs]
    rw [huBs_len, hmBs_len]
    have hm224 : (ptsToUninit (sp - 400#64 + 224#64) 32 ∗ ptsToUninit (sp - 400#64 + 256#64) 48) =
        ptsToUninit (sp - 400#64 + 224#64) 80 := by
      rw [Carbon.ptsToUninit_add (addr := sp - 400#64 + 224#64) (m := 32) (n := 48) (by decide),
          bv64_add_add_const (sp - 400#64) 224 32]
    sep_rw [hm224]
    let R_inv : SepProp :=
      ptsTo uPtr dqU uBytes ∗ ptsToUninit outPtr 168 ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id) .discarded (fe51Bytes mOne) ∗
      R_saved
    refine Reaches.mono_pre (by dsimp only [R_inv]; sep_perm)
      (birational_inv_from_1b8_reaches sp outPtr ((x1.truncate 32).zeroExtend 64) uBytes uFe rb1b8 R_inv
        hsp hsp_bound huFe_tight hu_dec hcode
        hcall_p250 hcall_p2k hcall_mul
        (by rw [hrb1b8]) (by rw [hrb1b8]) (by rw [hrb1b8]) (by rw [hrb1b8])
        (by rw [hrb1b8]) (by rw [hrb1b8]) (by rw [hrb1b8]) (by rw [hrb1b8]) (by rw [hrb1b8]) ?_)
    intro yFe yVal rb2 hy_t hy_val_eq hy_bridge
    dsimp only []
    intro hx0_2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2
      hx19_2 hx20_2 hx27_2 hx29_2 hsp_2 hcs_12
    let ry := fe51WeakReduce yFe.l0 yFe.l1 yFe.l2 yFe.l3 yFe.l4
    let v0 := ry.l0 + fe51Quot ry * 19#64
    obtain ⟨ySigned, hySigned_def, hySigned_len⟩ :
        ∃ ySigned : List (BitVec 8),
          ySigned = (natToLeBytes 32 yVal).take 31 ++ [((natToLeBytes 32 yVal).getD 31 0#8) ||| (sign <<< 7)] ∧
          ySigned.length = 32 := ⟨_, rfl, length_packSigned _ _⟩
    let R_y : SepProp :=
      StackBelow (sp - 400#64) 2240 ∗ R_inv ∗
      ptsToUninit (sp - 400#64) 8 ∗ ptsToUninit (sp - 400#64 + 8#64) 40 ∗
      ptsToUninit (sp - 400#64 + 48#64) 40 ∗ ptsToUninit (sp - 400#64 + 88#64) 40 ∗
      ptsToUninit (sp - 400#64 + 128#64) 40 ∗ ptsToUninit (sp - 400#64 + 168#64) 8 ∗
      ptsToUninit (sp - 400#64 + 208#64) 8 ∗ ptsToUninit (sp - 400#64 + 216#64) 8 ∗
      ptsToUninit (sp - 400#64 + 224#64) 40 ∗ ptsToUninit (sp - 400#64 + 264#64) 40
    refine Reaches.mono_pre (by dsimp only [R_y]; sep_perm)
      (pack_y_from_2e4_reaches (sp - 400#64 + 176#64) outPtr rb2 R_y
        v0 ry.l1 ry.l2 ry.l3 ry.l4 ((x1.truncate 32).zeroExtend 64) hcode
        hx0_2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2 hx19_2 hx20_2
        (hx29_2.trans (bv64_add_add_const (sp - 400#64) 176 128).symm) ?_)
    intro rb3 hx0_3 hx8_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hx25_3 hx26_3 hx27_3 hx28_3 hx29_3 _hx30_3 hsp_3 hsimd_3
    dsimp only []
    have hbytes_y :
        (let c : Fe51 :=
          ⟨v0 &&& mask51, (ry.l1 + (v0 >>> 51)) &&& mask51,
           (ry.l2 + ((ry.l1 + (v0 >>> 51)) >>> 51)) &&& mask51,
           (ry.l3 + ((ry.l2 + ((ry.l1 + (v0 >>> 51)) >>> 51)) >>> 51)) &&& mask51,
           (ry.l4 + ((ry.l3 + ((ry.l2 + ((ry.l1 + (v0 >>> 51)) >>> 51)) >>> 51)) >>> 51)) &&& mask51⟩
         (packLimbs51ToBytes32 c).take 31 ++
           [((packLimbs51ToBytes32 c).getD 31 0#8) ||| ((((x1.truncate 32).zeroExtend 64).truncate 8) <<< 7)]) = ySigned := by
      have htrunc8 : ((x1.truncate 32).zeroExtend 64 : BitVec 64).truncate 8 = sign := by
        rw [← hx1]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [htrunc8]
      change (packLimbs51ToBytes32 (fe51CanonFromWeak ry)).take 31 ++
        [((packLimbs51ToBytes32 (fe51CanonFromWeak ry)).getD 31 0#8) ||| (sign <<< 7)] = ySigned
      change (fe51ToBytesPure yFe).take 31 ++ [((fe51ToBytesPure yFe).getD 31 0#8) ||| (sign <<< 7)] = ySigned
      rw [fe51ToBytesPure_eq_natToLeBytes hy_t.toWide, hy_val_eq, hySigned_def]
    rw [hbytes_y]
    rw [hrb1b8] at hcs_12
    have hx27_2' : rb2.x27 = x27 := by rw [hx27_2, hrb1b8]
    have hrb3 : rb3 = { rb3 with
        x0 := sp - 400#64 + 176#64, x8 := outPtr,
        x19 := outPtr, x20 := (x1.truncate 32).zeroExtend 64,
        x27 := x27, x29 := sp - 400#64 + 304#64,
        sp := sp - 400#64 } := by
      have hx29_3' : rb3.x29 = sp - 400#64 + 304#64 :=
        hx29_3.trans (bv64_add_add_const (sp - 400#64) 176 128)
      rw [hx27_2'] at hx27_3; rw [hsp_2] at hsp_3
      cases rb3
      dsimp only at hx0_3 hx8_3 hx19_3 hx20_3 hx27_3 hx29_3' hsp_3 ⊢
      subst hx0_3 hx8_3 hx19_3 hx20_3 hx27_3 hx29_3' hsp_3
      rfl
    have hcs_23 : Carbon.CalleeSavedPreserved rb2 rb3 := {
      x19_eq := hx19_3.trans hx19_2.symm
      x20_eq := hx20_3.trans hx20_2.symm
      x21_eq := hx21_3
      x22_eq := hx22_3
      x23_eq := hx23_3
      x24_eq := hx24_3
      x25_eq := hx25_3
      x26_eq := hx26_3
      x27_eq := hx27_3
      x28_eq := hx28_3
      x29_eq := (hx29_3.trans (bv64_add_add_const (sp - 400#64) 176 128)).trans hx29_2.symm
      sp_eq := hsp_3
      d8_eq := by rw [hsimd_3]
      d9_eq := by rw [hsimd_3]
      d10_eq := by rw [hsimd_3]
      d11_eq := by rw [hsimd_3]
      d12_eq := by rw [hsimd_3]
      d13_eq := by rw [hsimd_3]
      d14_eq := by rw [hsimd_3]
      d15_eq := by rw [hsimd_3]
    }
    rw [hrb3]; dsimp only [R_y, R_inv]; rw [hR_saved]
    sym_call (hcall_dec outPtr (sp - 400#64 + 176#64) .full ySigned)
    sym_open_inv
    have hopt : optEd51PtsTo outPtr (decodeEdDalek ySigned) = optEd51PtsTo outPtr resOpt :=
      congrArg (optEd51PtsTo outPtr) ((hy_bridge ySigned sign hySigned_def hne).trans hresOpt.symm)
    sep_rw [hopt, ptsTo_uninit_of_full (sp - 400#64 + 176#64) ySigned]
    rw [hySigned_len]
    sym_block
    stack_frame join (sp - 400#64)
    sym_stack_free
    sym_ret
  · -- `tst w0, #0xff; b.eq 0x1b8` NOT taken -> `u == p25519 - 1`
    have heq : (decodeU255 uBytes % p25519 == p25519 - 1) = true := by
      rw [← heqM1]
      cases eqM1
      · exact absurd hbr (by decide)
      · rfl
    have hres_none : resOpt = none :=
      hresOpt.trans (montToEdwardsPure_of_eq_neg_one uBytes (sign.toNat &&& 1) heq)
    subst hres_none
    rw [hR_saved]
    sep_rw [ptsTo_uninit_of_full (sp - 400#64 + 176#64) uBs,
            ptsTo_uninit_of_full (sp - 400#64 + 224#64) mBs]
    rw [huBs_len, hmBs_len]
    stack_frame split outPtr [8, 160]
    sym_block
    dsimp only [optEd51PtsTo]
    stack_frame join (sp - 400#64)
    sym_stack_free
    sym_ret

/-- `0-sorry` `AbiCallOk` contract for `MontgomeryPoint::to_edwards`. -/
theorem montgomery_to_edwards_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl)
    (hven : ∀ off ∈ montgomeryToEdwardsCallOffsets,
      pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id off = none)
    (hto_bytes_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dqIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdecomp_ok : ∀ dst src dqIn yBs,
      AbiCallOk onExit (pl.symAddr edwardsDecompressSym) ctx (decompressSpec dst src dqIn yBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id)
      ctx (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign) :=
  montgomery_to_edwards_of_mOne outPtr uPtr dqU uBytes sign
    fe51MinusOne fe51MinusOne_tight.toWide fe51ToFp_minusOne hcode
    (Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans hro (roData_fe51MinusOne pl))))
    hven hto_bytes_ok hct_eq_ok hpow22501_ok hpow2k_ok hmul_ok hdecomp_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards
