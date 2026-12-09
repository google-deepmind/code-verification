/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2a
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `decompress_1(m)` Second Half, `v` Zero-Init, & Composition (`+0x8690 .. +0x8c4c`) (`KyberEncapsUV2`)

Verifies `kyberEncapsNeonAtom` `+0x88ac .. +0x8c4c` (`step_enc_decomp_partB` +
`step_enc_v_zero_init`) and composes with `KyberEncapsUV2a.step_enc_decomp_partA` into
`step_enc_decomp_and_v_init` (`+0x8690 .. +0x8c4c`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2

open Arm64.Process (ProcessOutcome)
open AtomSep (
  Entails MachineRegs Reaches SepProp pers_dup ptsTo ptsToUninit
  regsOwn sepConj_emp sepConj_mono_left
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (Poly16 decodeAndDecompress)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0AtomId
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdSshl8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (decodeAndDecompress_poly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 (byteDecodeRaw_lt_two_pow)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom zetaAtom uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (HybridZeroRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure (
  hwDecompress1ByteVec hwDecompress1ByteVec_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (msgByteWord32 encMsgSpillBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (
  ctx_encNeon bind_regs_at enter_enc_subAtom exit_enc_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1 (
  zeroSlots16 zeroSlots16_eq_ptsTo_replicate
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2a (
  decodeAndDecompress1_bounded1665 readReg64_x9 readReg64_x10
  zext_msgByte_trunc16 sshl_cst2740_eq hd1_eq
  vecSlotsFrom vecSlotsFrom_add polyVecSlots_eq_vecSlotsFrom
  encMsgSlotsA encMsgSlotsB ptsTo_encMsgSpillBytes_split step_enc_decomp_partA
)

/-! ## 1. Sub-Atom `5322` (`+0x88ac .. +0x8b18`) & Zero-Init (`+0x8b18 .. +0x8c4c`) -/

private def encDecompPartBAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5322 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0x88ac 0x26c
    relocs := [
      { offset := 0x228, kind := .adrpHi21,
        target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 134 },
      { offset := 0x22c, kind := .addLo12,
        target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 134 }
    ] }

private theorem encDecompPartBAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encDecompPartBAtom 0x88ac = true := by decide +kernel

private def encVZeroInitBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x8b18 0x134

section DecompPartBAndZero
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx PolyVec128 decodeAndDecompress hwDecompress1ByteVec

private theorem step_enc_decomp_partB {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (e2 : Poly16) (m : List (BitVec 8))
    (rbM : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rbM.sp = spF) (hm : m.length = 32)
    (hv0 : rbM.simd.v0 = 0x00010001000100010001000100010001#128)
    (hv1 : rbM.simd.v1 = 0xfff9fffafffbfffcfffdfffe00ff0000#128)
    (hv2 : rbM.simd.v2 = dup8x16 0x0681#16)
    (hv19 : rbM.simd.v19 =
      (simdSshl8h (dup8x16 ((m.getD 8 0#8).zeroExtend 16))
        0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
        0x00010001000100010001000100010001#128))
    (hv20 : rbM.simd.v20 =
      (simdSshl8h (dup8x16 ((m.getD 9 0#8).zeroExtend 16))
        0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
        0x00010001000100010001000100010001#128))
    (hv21 : rbM.simd.v21 =
      simdSshl8h (dup8x16 ((m.getD 10 0#8).zeroExtend 16))
        0xfff9fffafffbfffcfffdfffeffff0000#128)
    (hv22 : rbM.simd.v22 =
      (simdSshl8h (dup8x16 ((m.getD 11 0#8).zeroExtend 16))
        0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
        0x00010001000100010001000100010001#128))
    (hv23 : rbM.simd.v23 = dup8x16 ((m.getD 12 0#8).zeroExtend 16))
    (hv24 : rbM.simd.v24 = dup8x16 ((m.getD 13 0#8).zeroExtend 16))
    (hcont : ∀ rb1 : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c
      rb1.sp = spF →
      rb1.x8 = rbM.x8 →
      rb1.x9 = pl.atomAddr zetaAtom.id + 134#64 →
      rb1.x10 = 0xf301#64 →
      rb1.x11 = rbM.x11 →
      rb1.x12 = rbM.x12 →
      rb1.x19 = rbM.x19 → rb1.x20 = rbM.x20 → rb1.x29 = rbM.x29 →
      rb1.simd.v0 = 0#128 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8b18#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          encMsgSlotsB spF m ∗
          vecSlotsFrom spF 0x5d0 .full (PolyVec128 e2) 28 4 ∗
          vecSlotsFrom spF 0x60c0 .full (PolyVec128 mPoly16) 8 24 ∗
          vecSlotsFrom spF 0x7ae0 .full (PolyVec128 e2) 28 4 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x88ac#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rbM ∗
        encMsgSlotsB spF m ∗
        vecSlotsFrom spF 0x5d0 .full (PolyVec128 e2) 28 4 ∗
        ptsToUninit (spF + 0x6140#64) 0x180 ∗
        ptsToUninit (spF + 0x7ca0#64) 0x40 ∗ R) post := by
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encDecompPartBAtom.id 0x88ac
  have hpers : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded encDecompPartBAtom plSub ∗ Kyber1024LoadedCtx pl :=
    AtomSep.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encDecompPartBAtom_ok))
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x88ac#64 =
      plSub.atomAddr encDecompPartBAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in,
      ptsToUninit_eq_uninitSlots spF 0x6140 16 24 (by decide),
      ptsToUninit_eq_uninitSlots spF 0x7ca0 16 4 (by decide)]
  dsimp only [encMsgSlotsB, msgByteWord32, vecSlotsFrom, uninitSlots,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_cancel; exact Entails.refl _)) ?_
  cases rbM; rename_i simd; cases simd
  dsimp only at hrsp hv0 hv1 hv2 hv19 hv20 hv21 hv22 hv23 hv24 hcont ⊢
  cases hrsp; subst hv0 hv1 hv2 hv19 hv20 hv21 hv22 hv23 hv24
  ntt768_chunk_steps to 0x26c
  simp +zetaDelta only [readReg64_x9, readReg64_x10, zext_msgByte_trunc16, sshl_cst2740_eq, hd1_eq]
  have hmVec : ∀ (k : Nat) (hk : k < 32),
      hwDecompress1ByteVec (m.getD k 0#8) =
        PolyVec128 ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c) ⟨k, hk⟩ :=
    fun k hk => hwDecompress1ByteVec_eq_polyVec128 hm ⟨k, hk⟩
  refine bind_regs_code fun rb1 hrb1 => ?_
  have hz_ne : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberEncapsNeonAtom.id encDecompPartBAtom.id zetaAtom.id 0x88ac
  have hpc_out : plSub.atomAddr encDecompPartBAtom.id + 0x26c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x8b18#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x88ac 0x26c
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded encDecompPartBAtom plSub) _) ?_
  have hx9_1 : rb1.x9 = pl.atomAddr zetaAtom.id + 134#64 := by
    rw [hrb1]; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [BitVec.add_zero]; change plSub.atomAddr zetaAtom.id + 134#64 = _; rw [hz_ne]
  refine Reaches.mono_pre ?_
    (hcont rb1 (by rw [hrb1]) (by rw [hrb1]) hx9_1 (by rw [hrb1]; rfl)
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]))
  dsimp only [encMsgSlotsB, msgByteWord32, vecSlotsFrom,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  simp only [sepConj_emp,
    hmVec 8 (by decide), hmVec 9 (by decide), hmVec 10 (by decide), hmVec 11 (by decide),
    hmVec 12 (by decide), hmVec 13 (by decide), hmVec 14 (by decide), hmVec 15 (by decide),
    hmVec 16 (by decide), hmVec 17 (by decide), hmVec 18 (by decide), hmVec 19 (by decide),
    hmVec 20 (by decide), hmVec 21 (by decide), hmVec 22 (by decide), hmVec 23 (by decide),
    hmVec 24 (by decide), hmVec 25 (by decide), hmVec 26 (by decide), hmVec 27 (by decide),
    hmVec 28 (by decide), hmVec 29 (by decide), hmVec 30 (by decide), hmVec 31 (by decide)]
  sep_perm

private theorem step_enc_v_zero_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF) (hv0 : rb.simd.v0 = 0#128)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF →
      rbOut.x8 = rb.x8 → rbOut.x9 = rb.x9 → rbOut.x10 = rb.x10 →
      rbOut.x11 = rb.x11 → rbOut.x12 = rb.x12 →
      rbOut.x19 = rb.x19 → rbOut.x20 = rb.x20 → rbOut.x29 = rb.x29 →
      rbOut.simd.v0 = 0#128 →
      HybridZeroRegs rbOut →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8c4c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsTo (spF + 0x8e0#64) .full (List.replicate 208 0#8) ∗
          ptsToUninit (spF + 0x68c0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8b18#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x8e0#64) 208 ∗
        ptsToUninit (spF + 0x68c0#64) 512 ∗ R) post := by
  rw [ptsToUninit_eq_uninitSlots spF 0x8e0 16 13 (by decide),
      ptsToUninit_eq_uninitSlots spF 0x68c0 16 32 (by decide)]
  dsimp only [uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  cases rb; rename_i simd; cases simd
  dsimp only at hrsp hv0 hcont ⊢; cases hrsp; subst hv0
  refine enter_enc_subAtom 5323 0x8b18 0x134 encVZeroInitBytes ?_
  ntt768_chunk_steps to 0x134
  refine exit_enc_subAtom 5323 0x8b18 0x134 0x8c4c encVZeroInitBytes rfl ?_
  have hz13 := zeroSlots16_eq_ptsTo_replicate spF 0x8e0 13
  have hz32 := zeroSlots16_eq_ptsTo_replicate spF 0x68c0 32
  dsimp only [zeroSlots16, Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hz13 hz32
  simp only [sepConj_emp] at hz13 hz32
  refine bind_regs_at fun rbOut hrbOut => ?_
  have hhz : HybridZeroRegs rbOut := by
    rw [hrbOut]; unfold HybridZeroRegs; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x68c0#64) .full (List.replicate 512 0#8) ∗
      (ptsTo (spF + 0x8e0#64) .full (List.replicate 208 0#8) ∗
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ R)))
    (by rw [← hz13, ← hz32]; sep_perm) ?_
  refine forget_ptsTo_at (addr := spF + 0x68c0#64) (bs := List.replicate 512 0#8) ?_
  rw [List.length_replicate]
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut])
      (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut])
      (by rw [hrbOut]) hhz)

end DecompPartBAndZero

/-! ## 2. Composed `decompress_1 + e2 Copy + v Zero-Init` (`+0x8690 .. +0x8c4c`) -/

section StageCompose
attribute [local irreducible]
  BitVec.add
  Kyber1024LoadedCtx PolyVec128 decodeAndDecompress vecSlotsFrom encMsgSlotsA encMsgSlotsB

/-- Steps `kyberEncapsNeonAtom` `+0x8690 .. +0x8c4c`: computes `mPoly16` at `spF + 0x60c0`,
    copies `e2` from `spF + 0x5d0` to `spF + 0x7ae0`, and zero-initializes the `v` dot accumulator. -/
theorem step_enc_decomp_and_v_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (e2 : Poly16) (m : List (BitVec 8))
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF) (hm : m.length = 32)
    (hx19 : rb.x19 = spF + 0x2a30#64) (hx20 : rb.x20 = spF + 0x3250#64)
    (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ rbOut : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c
      PolyBounded16 1665 mPoly16 →
      PolyRepresents mPoly16 (decodeAndDecompress 1 m) →
      rbOut.sp = spF →
      rbOut.x8 = 0#64 →
      rbOut.x9 = pl.atomAddr zetaAtom.id + 134#64 →
      rbOut.x10 = 0xf301#64 →
      rbOut.x11 = 0x0d01#64 →
      rbOut.x12 = spF + 0x70e0#64 →
      rbOut.x19 = spF + 0x2a30#64 →
      rbOut.x20 = spF + 0x3250#64 →
      rbOut.x29 = spF + 0x8120#64 →
      rbOut.simd.v0 = 0#128 →
      HybridZeroRegs rbOut →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8c4c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          polyVecSlots (spF + 0x5d0#64) .full e2 ∗
          polyVecSlots (spF + 0x60c0#64) .full mPoly16 ∗
          polyVecSlots (spF + 0x7ae0#64) .full e2 ∗
          ptsTo (spF + 0x8e0#64) .full (List.replicate 208 0#8) ∗
          ptsToUninit (spF + 0x68c0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8690#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
        polyVecSlots (spF + 0x5d0#64) .full e2 ∗
        ptsToUninit (spF + 0x8e0#64) 208 ∗
        ptsToUninit (spF + 0x60c0#64) 512 ∗
        ptsToUninit (spF + 0x68c0#64) 512 ∗
        ptsToUninit (spF + 0x7ae0#64) 512 ∗ R) post := by
  have hm_b := decodeAndDecompress1_bounded1665 m
  obtain ⟨_, hm_r⟩ := decodeAndDecompress_poly16_spec m (Or.inl rfl)
    (fun i hi => byteDecodeRaw_lt_two_pow 1 (by decide) m i hi)
  have hm_sp := ptsTo_encMsgSpillBytes_split spF m
  have he2_in : polyVecSlots (spF + 0x5d0#64) .full e2 =
      (vecSlotsFrom spF 0x5d0 .full (PolyVec128 e2) 0 28 ∗
       vecSlotsFrom spF 0x5d0 .full (PolyVec128 e2) 28 4) := by
    rw [polyVecSlots_eq_vecSlotsFrom spF 0x5d0 .full e2,
        ← vecSlotsFrom_add spF 0x5d0 .full (PolyVec128 e2) 0 28 4]
  have h60c0 := sp_uninit_split spF 0x60c0 0x80 0x180 (by decide)
  have h7ae0 := sp_uninit_split spF 0x7ae0 0x1c0 0x40 (by decide)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at h60c0 h7ae0
  rw [hm_sp, he2_in, h60c0, h7ae0]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_decomp_partA e2 m rb hsp_al hrsp hm
      fun rbM hspM hx8M hx11M hx12M hx19M hx20M hx29M
          hv0M hv1M hv2M hv19M hv20M hv21M hv22M hv23M hv24M => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_decomp_partB e2 m rbM hsp_al hspM hm
      hv0M hv1M hv2M hv19M hv20M hv21M hv22M hv23M hv24M
      fun rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx19_1 hx20_1 hx29_1 hv0_1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_v_zero_init rb1 hsp_al hsp1 hv0_1
      fun rbOut hspO hx8O hx9O hx10O hx11O hx12O hx19O hx20O hx29O hv0O hhzO => ?_)
  let mPoly16 : Poly16 := (decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c
  have hm_out : polyVecSlots (spF + 0x60c0#64) .full mPoly16 =
      (vecSlotsFrom spF 0x60c0 .full (PolyVec128 mPoly16) 0 8 ∗
       vecSlotsFrom spF 0x60c0 .full (PolyVec128 mPoly16) 8 24) := by
    rw [polyVecSlots_eq_vecSlotsFrom spF 0x60c0 .full mPoly16,
        ← vecSlotsFrom_add spF 0x60c0 .full (PolyVec128 mPoly16) 0 8 24]
  have he2_out : polyVecSlots (spF + 0x7ae0#64) .full e2 =
      (vecSlotsFrom spF 0x7ae0 .full (PolyVec128 e2) 0 28 ∗
       vecSlotsFrom spF 0x7ae0 .full (PolyVec128 e2) 28 4) := by
    rw [polyVecSlots_eq_vecSlotsFrom spF 0x7ae0 .full e2,
        ← vecSlotsFrom_add spF 0x7ae0 .full (PolyVec128 e2) 0 28 4]
  refine Reaches.mono_pre ?_
    (hcont rbOut hm_b hm_r hspO (hx8O.trans (hx8_1.trans hx8M)) (hx9O.trans hx9_1) (hx10O.trans hx10_1)
      (hx11O.trans (hx11_1.trans hx11M)) (hx12O.trans (hx12_1.trans hx12M))
      (hx19O.trans (hx19_1.trans (hx19M.trans hx19)))
      (hx20O.trans (hx20_1.trans (hx20M.trans hx20)))
      (hx29O.trans (hx29_1.trans (hx29M.trans hx29))) hv0O hhzO)
  rw [hm_sp, he2_in, hm_out, he2_out]; sep_perm

end StageCompose

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2
