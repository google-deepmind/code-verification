/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq

/-!
# Top-Level `EdwardsPoint` Decompression, Compression, Birational, Negation, & Equality (`EdwardsDecomp`)

Consolidates the `0-sorry` `AbiCallOk` contracts (`*_ctx_ok`, `*_atom_ok`, `*_sym_ok`)
and call-offset tables for `CompressedEdwardsY::decompress`, `EdwardsPoint::compress`,
`EdwardsPoint::to_montgomery`, `<EdwardsPoint as Neg>::neg`, and
`<EdwardsPoint as ConstantTimeEq>::ct_eq` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecomp

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom
  cst16_off180Atom
  cst16_off190Atom
  cst16_off1a0Atom
  cst16_off9b0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym ctEqCallOffsets
  Field51Placement Field51LoadedCtx subtleBlackBoxU8Spec subtleCtEq32Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio (fe51_sqrt_ratio_i_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point fe51SqrtRatioISpec decompressSpec edwardsCompressSpec
  edwardsToMontgomerySpec edwardsCtEqSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec edwardsNegSpec
  decompressSym edwardsCompressSym edwardsToMontgomerySym edwardsNegSym edwardsCtEqSym
)

/-! ## 1. Call-Site Offset Tables -/

@[expose] def decompressCallOffsets : List Nat := [0x64, 0xe4, 0x110, 0x16c, 0x210]
@[expose] def edwardsToMontgomeryCallOffsets : List Nat := [0xcc, 0x104, 0x114, 0x124]
@[expose] def edwardsCompressCallOffsets : List Nat := [0x34, 0x68, 0x78, 0x88, 0x98, 0x230]
@[expose] def edwardsCtEqCallOffsets : List Nat := [0x28, 0x38, 0x32c, 0x340, 0x350, 0x640, 0x65c]

/-! ## 2. `CompressedEdwardsY::decompress` -/

/-- Persistent loaded `.text` and `.rodata` context for `CompressedEdwardsY::decompress`. -/
@[expose] def DecompressLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom pl ∗
  RODataAtomLoaded cst16_off180Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ∗
  RODataAtomLoaded cst16_off190Atom pl ∗
  RODataAtomLoaded cst16_off1a0Atom pl ∗
  Field51LoadedCtx pl

instance instSepPersistentDecompressLoadedCtx (pl : LinkPlacement) :
    SepPersistent (DecompressLoadedCtx pl) := by
  unfold DecompressLoadedCtx
  infer_instance

theorem decompress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom pl)
    (hro180 : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl)
    (hroEdD : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl)
    (hro190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl)
    (hven : ∀ off ∈ decompressCallOffsets,
      pl.veneerAt rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id off = none)
    (hpow2k_ok : ∀ dst src dqSrc fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqSrc fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hsqrt_ok : ∀ dst uPtr vPtr dqU dqV u v,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId)
        ctx (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id)
      ctx (decompressSpec outPtr inPtr dqIn yBytes) :=
  EdwardsDecompCompress.decompress_ctx_ok outPtr inPtr dqIn yBytes
    hcode hro180 hroEdD hro190 hro1a0 hven hpow2k_ok hmul_ok hsqrt_ok hbb_ok

theorem decompress_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8))
    (hpl : Field51Placement pl)
    (hven : ∀ off ∈ decompressCallOffsets,
      pl.veneerAt rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dqSrc fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec dst src dqSrc fe k))
    (hpow22501_ok : ∀ dst src dqSrc fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec dst src dqSrc fe)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id)
      (DecompressLoadedCtx pl)
      (decompressSpec outPtr inPtr dqIn yBytes) := by
  refine decompress_ctx_ok outPtr inPtr dqIn yBytes
    (by dsimp only [DecompressLoadedCtx]; sep_frame)
    (by dsimp only [DecompressLoadedCtx]; sep_frame)
    (by dsimp only [DecompressLoadedCtx]; sep_frame)
    (by dsimp only [DecompressLoadedCtx]; sep_frame)
    (by dsimp only [DecompressLoadedCtx]; sep_frame)
    hven
    (fun dst src dqSrc fe k =>
      AbiCallOk.mono_ctx (by dsimp only [DecompressLoadedCtx, Field51LoadedCtx]; sep_frame)
        (hpow2k_ok dst src dqSrc fe k))
    (fun dst pA pB dA dB a b =>
      AbiCallOk.mono_ctx (by dsimp only [DecompressLoadedCtx, Field51LoadedCtx]; sep_frame)
        (hmul_ok dst pA pB dA dB a b))
    (fun dst uPtr vPtr dqU dqV u v =>
      AbiCallOk.mono_ctx (by dsimp only [DecompressLoadedCtx]; sep_frame)
        (fe51_sqrt_ratio_i_atom_ok onExit pl dst uPtr vPtr dqU dqV u v
          hpl hmul_ok hpow2k_ok hpow22501_ok))
    (by
      rw [hpl.sym_black_box]
      exact AbiCallOk.mono_ctx (by dsimp only [DecompressLoadedCtx, Field51LoadedCtx]; sep_frame)
        (subtle_black_box_u8_atom_ok onExit pl))

theorem decompress_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8))
    (hsym : pl.symAddr decompressSym =
      pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id)
    (hpl : Field51Placement pl)
    (hven : ∀ off ∈ decompressCallOffsets,
      pl.veneerAt rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dqSrc fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec dst src dqSrc fe k))
    (hpow22501_ok : ∀ dst src dqSrc fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec dst src dqSrc fe)) :
    AbiCallOk onExit (pl.symAddr decompressSym)
      (DecompressLoadedCtx pl)
      (decompressSpec outPtr inPtr dqIn yBytes) := by
  rw [hsym]
  exact decompress_atom_ok onExit pl outPtr inPtr dqIn yBytes hpl hven hmul_ok hpow2k_ok hpow22501_ok

/-! ## 3. `<EdwardsPoint as Neg>::neg`, `to_montgomery`, `compress`, & `ct_eq` -/

theorem edwards_neg_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off9b0Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom.id)
      ctx (edwardsNegSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_neg_ctx_ok outPtr selfPtr dqSelf pt P hcode hro

theorem edwards_neg_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) :
    AbiCallOk onExit
      (pl.atomAddr rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom.id)
      (CodeAtomLoaded rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom pl ∗
        RODataAtomLoaded cst16_off9b0Atom pl)
      (edwardsNegSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_neg_atom_ok onExit pl outPtr selfPtr dqSelf pt P

theorem edwards_neg_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hsym : pl.symAddr edwardsNegSym =
      pl.atomAddr rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom.id) :
    AbiCallOk onExit (pl.symAddr edwardsNegSym)
      (CodeAtomLoaded rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom pl ∗
        RODataAtomLoaded cst16_off9b0Atom pl)
      (edwardsNegSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_neg_sym_ok onExit pl outPtr selfPtr dqSelf pt P hsym

theorem edwards_to_montgomery_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom pl)
    (hven : ∀ off ∈ edwardsToMontgomeryCallOffsets,
      pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
      ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_to_montgomery_ctx_ok outPtr selfPtr dqSelf pt P
    hcode hven hpow22501_ok hpow2k_ok hmul_ok

theorem edwards_to_montgomery_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hven : ∀ off ∈ edwardsToMontgomeryCallOffsets,
      pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
      (CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom pl ∗
        CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
      (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_to_montgomery_atom_ok onExit pl outPtr selfPtr dqSelf pt P
    hven hpow22501_ok hpow2k_ok hmul_ok

theorem edwards_to_montgomery_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hsym : pl.symAddr edwardsToMontgomerySym =
      pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
    (hven : ∀ off ∈ edwardsToMontgomeryCallOffsets,
      pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.symAddr edwardsToMontgomerySym)
      (CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom pl ∗
        CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
      (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_to_montgomery_sym_ok onExit pl outPtr selfPtr dqSelf pt P
    hsym hven hpow22501_ok hpow2k_ok hmul_ok

theorem edwards_compress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom pl)
    (hven : ∀ off ∈ edwardsCompressCallOffsets,
      pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id)
      ctx (edwardsCompressSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_compress_ctx_ok outPtr selfPtr dqSelf pt P
    hcode hven hpow22501_ok hpow2k_ok hmul_ok hbb_ok

theorem edwards_compress_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hven : ∀ off ∈ edwardsCompressCallOffsets,
      pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id)
      (CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom pl ∗
        CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl ∗
        CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_compress_atom_ok onExit pl outPtr selfPtr dqSelf pt P
    hven hsym_bb hpow22501_ok hpow2k_ok hmul_ok

theorem edwards_compress_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hsym : pl.symAddr edwardsCompressSym =
      pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id)
    (hven : ∀ off ∈ edwardsCompressCallOffsets,
      pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.symAddr edwardsCompressSym)
      (CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom pl ∗
        CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl ∗
        CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P) :=
  EdwardsDecompNegMont.edwards_compress_sym_ok onExit pl outPtr selfPtr dqSelf pt P
    hsym hven hsym_bb hpow22501_ok hpow2k_ok hmul_ok

theorem edwards_ct_eq_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom pl)
    (hven_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets,
      pl.veneerAt rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id)
      ctx (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) :=
  EdwardsDecompCtEq.edwards_ct_eq_ctx_ok ptrA ptrB dqA dqB ptA ptB P Q
    hcode hven_ct_eq hmul_ok hct_eq_ok hbb_ok

theorem edwards_ct_eq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hven_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets,
      pl.veneerAt rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id off = none)
    (hven_slice_ct_eq : ∀ off ∈ ctEqCallOffsets,
      pl.veneerAt rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
    (hmul_ok : ∀ outPtr pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec outPtr pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id)
      (CodeAtomLoaded rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
        CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) :=
  EdwardsDecompCtEq.edwards_ct_eq_atom_ok onExit pl ptrA ptrB dqA dqB ptA ptB P Q
    hven_ct_eq hven_slice_ct_eq hsym_bb hmul_ok

theorem edwards_ct_eq_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hsym_ct_eq : pl.symAddr edwardsCtEqSym =
      pl.atomAddr rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id)
    (hven_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets,
      pl.veneerAt rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id off = none)
    (hven_slice_ct_eq : ∀ off ∈ ctEqCallOffsets,
      pl.veneerAt rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
    (hmul_ok : ∀ outPtr pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec outPtr pA pB dA dB a b)) :
    AbiCallOk onExit (pl.symAddr edwardsCtEqSym)
      (CodeAtomLoaded rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
        CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) :=
  EdwardsDecompCtEq.edwards_ct_eq_sym_ok onExit pl ptrA ptrB dqA dqB ptA ptB P Q
    hsym_ct_eq hven_ct_eq hven_slice_ct_eq hsym_bb hmul_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecomp
