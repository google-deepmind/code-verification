/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAuxA
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioStage1b

/-!
# Verification of `FieldElement51::sqrt_ratio_i` (`SqrtRatio`)

Proves `0-sorry` `AbiCallOk` contracts `fe51_sqrt_ratio_i_ctx_ok` and `fe51_sqrt_ratio_i_atom_ok`
for `FieldElement51::sqrt_ratio_i` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128
  ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul fpSq fpPow)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51ToFp
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym fe51ToBytesSym
  sqrtRatioICallOffsets Field51Placement Field51LoadedCtx
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  subtleCtEq32Spec subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  fe51ToBytesSpec fe51ToBytesSpec_frameX16 fe51ToBytesSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  subtle_black_box_u8_atom_ok subtle_ct_eq_32_atom_ok fe51_to_bytes_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  fe51Bytes_ptsToU128_lo p58_chain_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_add_lit
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  fe51SqrtRatioISpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51Pow2kSpec fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30
  fe51Pow22501Spec fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAuxA (
  sqrtAtom sqrtSavedRegs
  sqrt_fp_sub96 sqrt_fp_sub144 sqrt_fp_sub184 sqrt_fp_sub224
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioStage1b (
  sqrt_ratio_from_0f8
)

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30
  fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30
  fe51ToBytesSpec_frameX16 fe51ToBytesSpec_frameX30
  subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

private theorem iterFpSq_one (x : Nat) : iterFpSq 1 x = fpSq x := by
  dsimp only [iterFpSq, fpSq]
  exact Nat.mod_mod _ _

set_option allowUnsafeReducibility true
attribute [local irreducible]
  p25519 VerifiedLibraries.Common.fpNeg fpMul fpSq fpPow
  VerifiedLibraries.Common.sqrtM1 iterFpSq fe51ToFp

/-! ## 1. Prologue & Frame Helpers -/

private theorem sqrt_fp_eq (sp : BitVec 64) : sp - 96#64 = (sp - 720#64) + 624#64 := by
  have h : ((sp - 720#64) + 624#64) + 96#64 = sp := by
    rw [BitVec.add_assoc, show (624#64 : BitVec 64) + 96#64 = 720#64 from rfl, BitVec.sub_add_cancel]
  have h2 := congrArg (· - 96#64) h
  simpa only [BitVec.add_sub_cancel] using h2.symm

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 a ++ Arm64.leBytes128 b) =
      (ptsToU128 ptr dq a ∗ ptsToU128 (ptr + 16#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64])]; rfl

private theorem fe51Bytes_pair128_u64 (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsTo ptr dq (Arm64.leBytes128 (fe.l1 ++ fe.l0) ++ Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [fe51Bytes_ptsToU128_lo, ← Carbon.sepConj_assoc, ← ptsTo_pair128_eq]

/-! ## 2. Public `AbiCallOk` Contracts (`fe51_sqrt_ratio_i_ctx_ok`, `fe51_sqrt_ratio_i_atom_ok`) -/

set_option maxHeartbeats 400000 in
/-- Persistent-context `AbiCallOk` contract for `FieldElement51::sqrt_ratio_i`. -/
theorem fe51_sqrt_ratio_i_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (hven : ∀ off ∈ sqrtRatioICallOffsets, pl.veneerAt
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe))
    (htobytes_ok : ∀ dst src dIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
      ctx
      (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v) := by
  have hmul (off : Nat) (hm : off ∈ sqrtRatioICallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven off hm; unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hmul_ok dst pA pB dA dB a b
  have hpow2k (off : Nat) (hm : off ∈ sqrtRatioICallOffsets)
      (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) (k : Nat) :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctx (fe51Pow2kSpec dst src dIn fe k) := by
    have hv := hven off hm; unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hpow2k_ok dst src dIn fe k
  have hpow22501 (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x94
          (.atom rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId 0))
        ctx (fe51Pow22501Spec dst src dIn fe) := by
    have hv := hven 0x94 (by decide); unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; simp only [BitVec.add_zero]
    exact hpow22501_ok dst src dIn fe
  have htobytes (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x2bc
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes" false))
        ctx (fe51ToBytesSpec dst src dIn fe) := by
    have hv := hven 0x2bc (by decide); unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact htobytes_ok dst src dIn fe
  have hcteq (off : Nat) (hm : off ∈ sqrtRatioICallOffsets)
      (pA pB : BitVec 64) (dA dB : Dfrac) (bsA bsB : List (BitVec 8)) :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB) := by
    have hv := hven off hm; unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; simp only [BitVec.add_zero]
    exact hct_eq_ok pA pB dA dB bsA bsB
  have hbb (off : Nat) (hm : off ∈ sqrtRatioICallOffsets) :
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec := by
    have hv := hven off hm; unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hbb_ok
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [fe51SqrtRatioISpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hu_w, hv_w, hout_bnd, hu_bnd, hv_bnd⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hx2 hsp
  subst x0 x1 x2
  let rbOrig : MachineRegs :=
    ⟨outPtr, uPtr, vPtr, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  sym_stack_alloc 720
  have hslot_bnd (off sz : Nat) (hoff : off + sz ≤ 720) :
      (sp - 720#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
    have := sp.isLt
    have hle : 720#64 ≤ sp := by rw [BitVec.le_def]; change 720 ≤ sp.toNat; omega
    simp only [BitVec.toNat_add, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  have hb240 := hslot_bnd 240 40 (by decide)
  have hb280 := hslot_bnd 280 40 (by decide)
  have hb320 := hslot_bnd 320 40 (by decide)
  have hb360 := hslot_bnd 360 40 (by decide)
  have hb400 := hslot_bnd 400 40 (by decide)
  have hb440 := hslot_bnd 440 40 (by decide)
  have hb480 := hslot_bnd 480 40 (by decide)
  have hb528 := hslot_bnd 528 40 (by decide)
  have hb528_80 := hslot_bnd 528 80 (by decide)
  stack_frame split (sp - 720#64)
    [228, 4, 8, 40, 40, 40, 40, 40, 40, 32, 8, 8, 40, 40, 16, 16, 16, 16, 16, 16, 16]
  sym_block to 0x020
  (conv in (regsOwn _) => simp only [sqrt_fp_eq, BitVec.add_sub_cancel])
  sym_block to 0x038
  have hsaved :
      (ptsTo (sp - 720#64 + 624#64) .full (Arm64.leBytes64 x29 ++ Arm64.leBytes64 x30) ∗
       ptsTo (sp - 720#64 + 640#64) .full (Arm64.leBytes64 x28 ++ Arm64.leBytes64 x27) ∗
       ptsTo (sp - 720#64 + 656#64) .full (Arm64.leBytes64 x26 ++ Arm64.leBytes64 x25) ∗
       ptsTo (sp - 720#64 + 672#64) .full (Arm64.leBytes64 x24 ++ Arm64.leBytes64 x23) ∗
       ptsTo (sp - 720#64 + 688#64) .full (Arm64.leBytes64 x22 ++ Arm64.leBytes64 x21) ∗
       ptsTo (sp - 720#64 + 704#64) .full (Arm64.leBytes64 x20 ++ Arm64.leBytes64 x19)) =
        sqrtSavedRegs (sp - 720#64) rbOrig := rfl
  sep_rw [hsaved]
  (conv in (regsOwn _) => rw [sqrt_fp_sub96])
  sym_call (hpow2k 0x38 (by decide) (sp - 720#64 + 528#64) vPtr dqV v 1)
  sym_open_inv as ⟨v2, hv2_t, hv2_fp⟩
  have hv2_w := hv2_t.toWide
  sym_block to 0x048
  (conv in (regsOwn _) => rw [sqrt_fp_sub96])
  sym_call (hmul 0x48 (by decide) (sp - 720#64 + 240#64) (sp - 720#64 + 528#64) vPtr .full dqV v2 v)
  sym_open_inv as ⟨v3, hv3_t, hv3_fp⟩
  have hv3_w := hv3_t.toWide
  sep_rw [ptsTo_uninit_of_full (sp - 720#64 + 528#64) (fe51Bytes v2)]
  rw [Field51Base.length_fe51Bytes]
  sym_block to 0x058
  (conv in (regsOwn _) => rw [sqrt_fp_sub96])
  sym_call (hpow2k 0x58 (by decide) (sp - 720#64 + 528#64) (sp - 720#64 + 240#64) .full v3 1)
  sym_open_inv as ⟨v6, hv6_t, hv6_fp⟩
  have hv6_w := hv6_t.toWide
  sym_block to 0x068
  (conv in (regsOwn _) => rw [sqrt_fp_sub96])
  sym_call (hmul 0x68 (by decide) (sp - 720#64 + 280#64) (sp - 720#64 + 528#64) vPtr .full dqV v6 v)
  sym_open_inv as ⟨v7, hv7_t, hv7_fp⟩
  have hv7_w := hv7_t.toWide
  sep_rw [ptsTo_uninit_of_full (sp - 720#64 + 528#64) (fe51Bytes v6)]
  rw [Field51Base.length_fe51Bytes]
  sym_block to 0x078
  sym_call (hmul 0x78 (by decide) (sp - 720#64 + 360#64) uPtr (sp - 720#64 + 240#64) dqU .full u v3)
  sym_open_inv as ⟨uv3, huv3_t, huv3_fp⟩
  have huv3_w := huv3_t.toWide
  sym_block to 0x088
  (conv in (regsOwn _) => rw [sqrt_fp_sub184])
  sym_call (hmul 0x88 (by decide) (sp - 720#64 + 440#64) uPtr (sp - 720#64 + 280#64) dqU .full u v7)
  sym_open_inv as ⟨uv7, huv7_t, huv7_fp⟩
  have huv7_w := huv7_t.toWide
  have hm528_80 :
      (ptsToUninit (sp - 720#64 + 528#64) 40 ∗ ptsToUninit (sp - 720#64 + 568#64) 40) =
        ptsToUninit (sp - 720#64 + 528#64) 80 := by
    symm
    rw [ptsToUninit_add (addr := sp - 720#64 + 528#64) (m := 40) (n := 40) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sep_rw [hm528_80]
  sym_block to 0x094
  (conv in (regsOwn _) => rw [sqrt_fp_sub96, sqrt_fp_sub184])
  sym_call (hpow22501 (sp - 720#64 + 528#64) (sp - 720#64 + 440#64) .full uv7)
  sym_open_inv as ⟨t250, t11, ht250_t, _ht11_t, ht250_fp, _ht11_fp⟩
  have ht250_w := ht250_t.toWide
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_lo (sp - 720#64 + 528#64) .full t250]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_block to 0x0b4
  have hcopy480 := (fe51Bytes_pair128_u64 (sp - 720#64 + 480#64) .full t250).symm
  have horig528 := (fe51Bytes_ptsToU128_lo (sp - 720#64 + 528#64) .full t250).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hcopy480 horig528
  sep_rw [hcopy480, horig528]
  sep_rw [ptsTo_uninit_of_full (sp - 720#64 + 528#64) (fe51Bytes t250),
          ptsTo_uninit_of_full (sp - 720#64 + 568#64) (fe51Bytes t11)]
  simp only [Field51Base.length_fe51Bytes]
  (conv in (regsOwn _) => rw [sqrt_fp_sub96, sqrt_fp_sub144])
  sym_call (hpow2k 0xb4 (by decide) (sp - 720#64 + 528#64) (sp - 720#64 + 480#64) .full t250 2)
  sym_open_inv as ⟨t252, ht252_t, ht252_fp⟩
  have ht252_w := ht252_t.toWide
  sym_block to 0x0c4
  (conv in (regsOwn _) => rw [sqrt_fp_sub224, sqrt_fp_sub184, sqrt_fp_sub96])
  sym_call (hmul 0xc4 (by decide) (sp - 720#64 + 400#64) (sp - 720#64 + 440#64)
    (sp - 720#64 + 528#64) .full .full uv7 t252)
  sym_open_inv as ⟨p58, hp58_t, hp58_fp⟩
  have hp58_w := hp58_t.toWide
  sep_rw [ptsTo_uninit_of_full (sp - 720#64 + 440#64) (fe51Bytes uv7),
          ptsTo_uninit_of_full (sp - 720#64 + 480#64) (fe51Bytes t250),
          ptsTo_uninit_of_full (sp - 720#64 + 528#64) (fe51Bytes t252)]
  simp only [Field51Base.length_fe51Bytes]
  sym_block to 0x0d4
  (conv in (regsOwn _) => rw [sqrt_fp_sub224])
  sym_call (hmul 0xd4 (by decide) (sp - 720#64 + 320#64) (sp - 720#64 + 360#64)
    (sp - 720#64 + 400#64) .full .full uv3 p58)
  sym_open_inv as ⟨r0, hr0_t, hr0_fp⟩
  have hr0_w := hr0_t.toWide
  sep_rw [ptsTo_uninit_of_full (sp - 720#64 + 360#64) (fe51Bytes uv3),
          ptsTo_uninit_of_full (sp - 720#64 + 400#64) (fe51Bytes p58)]
  simp only [Field51Base.length_fe51Bytes]
  sym_block to 0x0e4
  (conv in (regsOwn _) => rw [sqrt_fp_sub96])
  sym_call (hpow2k 0xe4 (by decide) (sp - 720#64 + 528#64) (sp - 720#64 + 320#64) .full r0 1)
  sym_open_inv as ⟨r0_sq, hr0_sq_t, hr0_sq_fp⟩
  have hr0_sq_w := hr0_sq_t.toWide
  sym_block to 0x0f4
  (conv in (regsOwn _) => rw [sqrt_fp_sub184, sqrt_fp_sub96])
  sym_call (hmul 0xf4 (by decide) (sp - 720#64 + 440#64) vPtr (sp - 720#64 + 528#64)
    dqV .full v r0_sq)
  sym_open_inv as ⟨check, hchk_t, hchk_fp⟩
  sep_rw [ptsTo_uninit_of_full (sp - 720#64 + 240#64) (fe51Bytes v3),
          ptsTo_uninit_of_full (sp - 720#64 + 280#64) (fe51Bytes v7),
          ptsTo_uninit_of_full (sp - 720#64 + 528#64) (fe51Bytes r0_sq)]
  simp only [Field51Base.length_fe51Bytes]
  have hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)) := by
    have hp := p58_chain_eq (fe51ToFp uv7) (fe51ToFp t250) (fe51ToFp t252) (fe51ToFp p58)
      ht250_fp ht252_fp hp58_fp
    rw [iterFpSq_one] at hv2_fp hv6_fp
    rw [hr0_fp, hp, huv3_fp, huv7_fp, hv7_fp, hv6_fp, hv3_fp, hv2_fp]
  have hchk_eq : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)) := by
    rw [iterFpSq_one] at hr0_sq_fp
    rw [hchk_fp, hr0_sq_fp]
  have h40_32_8 (off : Nat) :
      ptsToUninit (sp - 720#64 + BitVec.ofNat 64 off) 40 =
        (ptsToUninit (sp - 720#64 + BitVec.ofNat 64 off) 32 ∗
         ptsToUninit (sp - 720#64 + BitVec.ofNat 64 (off + 32)) 8) := by
    rw [ptsToUninit_add (m := 32) (n := 8) (by decide)]
    rw [SqrtRatioSimd.bv64_add_ofNat_add (sp - 720#64) off 32]
  have hj240 :
      (ptsToUninit (sp - 720#64 + 240#64) 40 ∗ ptsToUninit (sp - 720#64 + 280#64) 40) =
        ptsToUninit (sp - 720#64 + 240#64) 80 := by
    symm
    rw [ptsToUninit_add (addr := sp - 720#64 + 240#64) (m := 40) (n := 40) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have hj480 :
      (ptsToUninit (sp - 720#64 + 480#64) 40 ∗ ptsToUninit (sp - 720#64 + 520#64) 8) =
        (ptsToUninit (sp - 720#64 + 480#64) 32 ∗ ptsToUninit (sp - 720#64 + 512#64) 16) := by
    have h1 := ptsToUninit_add (addr := sp - 720#64 + 480#64) (m := 40) (n := 8) (by decide)
    have h2 := ptsToUninit_add (addr := sp - 720#64 + 480#64) (m := 32) (n := 16) (by decide)
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at h1 h2
    exact h1.symm.trans h2
  have hj568 :
      (ptsToUninit (sp - 720#64 + 568#64) 40 ∗ ptsToUninit (sp - 720#64 + 608#64) 16) =
        ptsToUninit (sp - 720#64 + 568#64) 56 := by
    symm
    rw [ptsToUninit_add (addr := sp - 720#64 + 568#64) (m := 40) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have hs360 := h40_32_8 360
  have hs400 := h40_32_8 400
  have hs528 := h40_32_8 528
  simp only [Nat.reduceAdd] at hs360 hs400 hs528
  sep_rw [hj240, hs360, hs400, hj480, hs528, hj568]
  let_regs rb0f8
  refine Reaches.mono_pre ?_
    (sqrt_ratio_from_0f8 hcode hro_sqrt hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 check
      rbOrig rb0f8 hout_bnd hu_bnd hsp hsp_bound hu_w hr0_t hchk_t.toWide hr0_eq hchk_eq
      ?_ htobytes hmul hcteq hbb)
  · sep_frame
  · clear hr0_eq hchk_eq hr0_fp hp58_fp ht252_fp ht250_fp huv7_fp huv3_fp hv7_fp hv6_fp hv3_fp hv2_fp hchk_fp hr0_sq_fp
    clear hj240 hs360 hs400 hj480 hs528 hj568 hcopy480 horig528 hm528_80 h40_32_8 hsaved
    repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rbOrig, rb0f8] at *
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    (set_option linter.unusedSimpArgs false in simp only [*])

/-- Concrete `Field51LoadedCtx` `AbiCallOk` contract for `FieldElement51::sqrt_ratio_i`. -/
theorem fe51_sqrt_ratio_i_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51)
    (hpl : Field51Placement pl)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec dst src dIn fe)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
      (Field51LoadedCtx pl)
      (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v) := by
  refine fe51_sqrt_ratio_i_ctx_ok (ctx := Field51LoadedCtx pl) outPtr uPtr vPtr dqU dqV u v
    (by dsimp only [Field51LoadedCtx]; sep_frame)
    (by dsimp only [Field51LoadedCtx]; sep_frame)
    (by dsimp only [Field51LoadedCtx]; sep_frame)
    hpl.ven_sqrt_ratio_i
    (fun dst pA pB dA dB a b =>
      AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (hmul_ok dst pA pB dA dB a b))
    (fun dst src dIn fe k =>
      AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (hpow2k_ok dst src dIn fe k))
    (fun dst src dIn fe =>
      AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (hpow22501_ok dst src dIn fe))
    (fun dst src dIn fe => by
      rw [hpl.sym_to_bytes]
      exact AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (fe51_to_bytes_atom_ok onExit pl dst src dIn fe))
    (fun pA pB dA dB bsA bsB =>
      AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB hpl.ven_ct_eq hpl.sym_black_box))
    (by
      rw [hpl.sym_black_box]
      exact AbiCallOk.mono_ctx (by dsimp only [Field51LoadedCtx]; sep_frame)
        (subtle_black_box_u8_atom_ok onExit pl))

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio
