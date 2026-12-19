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
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser5
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1a
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `v = NTT⁻¹(t̂ᵀ ∘ r̂) + e₂ + mPoly` & `compress_5 + serialize_5` (`+0x8c4c .. +0xabe8`) (`KyberEncapsUV3`)

Verifies `kyberEncapsNeonAtom` `+0x8c4c .. +0xabe8`:
1. `Ntt1024Dot.kyber_encaps_dot_v_ok` (`+0x8c4c .. +0x8ffc`): `t̂ᵀ ∘ r̂` inner product.
2. `Ntt1024InvLoopsV.encVL2_spec` (`+0x9028 .. +0x9098`), `encVL4_spec` (`+0x90c0 .. +0x9118`),
   and `Ntt1024InvV0.encVUnrolled_spec` (`+0x9118 .. +0xa978`): `InvNTT` to `neonInvNttMontgomery16 dot`.
3. `memcpy` (`+0xa978`) + `Ntt1024InvV.encVPost_spec` (`+0xa9b4 .. +0xaa40`): `Mont1441 + e2 + mPoly + Barrett`.
4. `Ntt1024Ser5.enc_ser5_loop_aa88` (`+0xaa88 .. +0xabe8`): writes `c2 = compressAndEncode 5 vSpec`
   (`160` B at `spF + 0x5ff0`) and merges `c1 ++ c2` (`1568` B at `spF + 0x5a70`)
   (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV3

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow pers_dup
  ptsTo ptsTo_append ptsToU128 ptsToUninit ptsTo_uninit_of_full
  bupd_frame_r bupd_sepConj regsOwn sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd polyInvNtt vecDotNtt bytesToPoly16 compressAndEncode
  neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  lanon_20fd3809e27370e8d94213001821c248_0AtomId
  cst8_off150Atom cst8_off150AtomId
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom zetaAtom dup4x32 uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx cst8_off150_word64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes poly16Bytes_length bytesToPoly16_poly16Bytes poly16Bytes_bytesToPoly16
  polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots neonInvNttStage16_size vEncPostPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (HybridZeroRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot (kyber_encaps_dot_v_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (encVL2_spec encVL4_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0 (encVUnrolled_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV (encVPost_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser5 (enc_ser5_loop_aa88)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (
  ctx_encNeon ctx_rodata spF_off_bnd bind_regs_at merge_uninit_sp
  enter_enc_subAtom exit_enc_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1a (step_memcpy_simd_call)

/-! ## 1. Offset Arithmetic & Bridge Sub-Atoms (`5331 .. 5334`) -/

private theorem ctx_zeta (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl :=
  (ctx_rodata pl).trans (by dsimp only [KyberEncapsRodataCtx]; sep_cancel)

private theorem sp_off_add (spF : BitVec 64) (a b c : Nat) (h : a + b = c := by rfl) :
    (spF + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = spF + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem readReg64_x9 (r : MachineRegs) :
    r.readReg64 (Arm64.Reg.fromZRBits 9#5) = r.x9 := rfl

private theorem readReg64_x10 (r : MachineRegs) :
    r.readReg64 (Arm64.Reg.fromZRBits 10#5) = r.x10 := rfl

private theorem readReg64_x11 (r : MachineRegs) :
    r.readReg64 (Arm64.Reg.fromZRBits 11#5) = r.x11 := rfl

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off kyberEncapsNeonAtom.bytes) &&&
        0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberEncapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem polyAdd_size_256 (a b : Poly) : (polyAdd a b).size = 256 := by
  simp [polyAdd]

private def encVL2PrepAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5331 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0x8ffc 0x2c
    relocs := [
      { offset := 0x014, kind := .adrpHi21,
        target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 248 },
      { offset := 0x018, kind := .addLo12,
        target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 248 }
    ] }

private theorem encVL2PrepAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encVL2PrepAtom 0x8ffc = true := by decide +kernel

private def encVL4PrepAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5332 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0x9098 0x28
    relocs := [
      { offset := 0x01c, kind := .adrpHi21,
        target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 124 },
      { offset := 0x020, kind := .addLo12,
        target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 124 }
    ] }

private theorem encVL4PrepAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encVL4PrepAtom 0x9098 = true := by decide +kernel

private def encVPostPrepBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0xa97c 0x38

private theorem encVPostPrepBytes_eq :
    encVPostPrepBytes = (kyberEncapsNeonAtom.bytes.drop 0xa97c).take 0x38 :=
  fast_slice_eq

private theorem hw_a978 :
    Arm64.word32OfBytesLE kyberEncapsNeonAtom.bytes 0xa978 &&& 0xfc000000#32 = 0x94000000#32 :=
  fast_call26_word

private def encSer5PrepAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5334 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0xaa40 0x48
    relocs := [
      { offset := 0x02c, kind := .adrpHi21, target := .atom cst8_off150AtomId 0, addend := 0 },
      { offset := 0x034, kind := .ldst64Lo12, target := .atom cst8_off150AtomId 0, addend := 0 }
    ] }

private theorem encSer5PrepAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encSer5PrepAtom 0xaa40 = true := by decide +kernel

private theorem rodata_cst150_sub (pl : LinkPlacement) :
    KyberEncapsRodataCtx pl ⊢
      RODataAtomLoaded cst8_off150Atom
        (shiftAtomPl pl kyberEncapsNeonAtom.id encSer5PrepAtom.id 0xaa40) := by
  rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst8_off150Atom)]
  unfold KyberEncapsRodataCtx; sep_cancel

/-! ## 2. Leaf Steppers for the Four Short Bridge Blocks -/

section BridgeSteps
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx

private theorem step_enc_vl2_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x29 = rb.x29 →
      rbOut.x8 = 0#64 →
      rbOut.x9 = pl.atomAddr zetaAtom.id + 248#64 →
      rbOut.x10 = spF + 0x68c0#64 →
      rbOut.x11.truncate 16 = 20159#16 →
      rbOut.x12.truncate 16 = 62209#16 →
      rbOut.x13.truncate 16 = 3329#16 →
      rbOut.simd.v0 = dup8x16 1024#16 →
      rbOut.simd.v1 = dup8x16 0xf2ff#16 →
      rbOut.simd.v16 = 0x01000100050405040302030207060706#128 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9028#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8ffc#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗ R) post := by
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encVL2PrepAtom.id 0x8ffc
  have hpers : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded encVL2PrepAtom plSub ∗ Kyber1024LoadedCtx pl :=
    AtomSep.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encVL2PrepAtom_ok))
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x8ffc#64 =
      plSub.atomAddr encVL2PrepAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]; dsimp only [ptsToU128]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_cancel; exact Entails.refl _)) ?_
  cases rb; rename_i simd; cases simd; dsimp only at hrsp hcont ⊢; cases hrsp
  ntt768_chunk_steps to 0x2c
  dsimp +zetaDelta only [MachineRegs.readReg64, MachineRegs.readGpr, Arm64.Reg.fromZRBits]
  refine bind_regs_code fun rbOut hrbOut => ?_
  have hz_ne : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberEncapsNeonAtom.id encVL2PrepAtom.id zetaAtom.id 0x8ffc
  have hpc_out : plSub.atomAddr encVL2PrepAtom.id + 0x2c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x9028#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x8ffc 0x2c
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded encVL2PrepAtom plSub) _) ?_
  have hx9O : rbOut.x9 = pl.atomAddr zetaAtom.id + 248#64 := by
    rw [hrbOut]; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [BitVec.add_zero]; change plSub.atomAddr zetaAtom.id + 248#64 = _; rw [hz_ne]
  have hx10O : rbOut.x10 = spF + 0x68c0#64 := by
    rw [hrbOut]; change (spF + 0x6000#64) + 0x8c0#64 = _; rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm)
    (hcont rbOut (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) hx9O hx10O
      (by rw [hrbOut]; rfl) (by rw [hrbOut]; rfl) (by rw [hrbOut]; rfl)
      (by rw [hrbOut]; rfl) (by rw [hrbOut]; rfl) (by rw [hrbOut]))

private theorem step_enc_vl4_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x29 = rb.x29 →
      rbOut.x8 = 0#64 →
      rbOut.x9 = pl.atomAddr zetaAtom.id + 124#64 →
      rbOut.x10 = spF + 0x68c0#64 →
      rbOut.simd.v0 = dup8x16 62209#16 →
      rbOut.simd.v1 = dup8x16 3329#16 →
      rbOut.simd.v7 = 0x01000100010001000302030203020302#128 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x90c0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsToU128 (spF + 0x7f0#64) .full 0x01000100010001000302030203020302#128 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9098#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToU128 (spF + 0x7f0#64) .full 0x01000100010001000302030203020302#128 ∗ R) post := by
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encVL4PrepAtom.id 0x9098
  have hpers : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded encVL4PrepAtom plSub ∗ Kyber1024LoadedCtx pl :=
    AtomSep.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encVL4PrepAtom_ok))
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x9098#64 =
      plSub.atomAddr encVL4PrepAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]; dsimp only [ptsToU128]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_cancel; exact Entails.refl _)) ?_
  cases rb; rename_i simd; cases simd; dsimp only at hrsp hcont ⊢; cases hrsp
  ntt768_chunk_steps to 0x28
  dsimp +zetaDelta only [MachineRegs.readReg64, MachineRegs.readGpr, Arm64.Reg.fromZRBits]
  refine bind_regs_code fun rbOut hrbOut => ?_
  have hz_ne : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberEncapsNeonAtom.id encVL4PrepAtom.id zetaAtom.id 0x9098
  have hpc_out : plSub.atomAddr encVL4PrepAtom.id + 0x28#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x90c0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x9098 0x28
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded encVL4PrepAtom plSub) _) ?_
  have hx9O : rbOut.x9 = pl.atomAddr zetaAtom.id + 124#64 := by
    rw [hrbOut]; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [BitVec.add_zero]; change plSub.atomAddr zetaAtom.id + 124#64 = _; rw [hz_ne]
  have hx10O : rbOut.x10 = spF + 0x68c0#64 := by
    rw [hrbOut]; change (spF + 0x6000#64) + 0x8c0#64 = _; rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm)
    (hcont rbOut (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) hx9O hx10O
      (by rw [hrbOut]; rfl) (by rw [hrbOut]; rfl) (by rw [hrbOut]))

private theorem step_enc_vpost_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x78e0#64)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x29 = rb.x29 →
      rbOut.x8 = (spF + 0x78e0#64) + 16#64 →
      rbOut.x9 = (spF + 0x60c0#64) + 16#64 →
      rbOut.x10 = (spF + 0x7ae0#64) + 16#64 →
      rbOut.x11 = 16#64 →
      rbOut.x12.truncate 16 = 1441#16 →
      rbOut.x13.truncate 16 = 55457#16 →
      rbOut.simd.v16 = dup8x16 3329#16 →
      rbOut.simd.v17 = dup8x16 20159#16 →
      rbOut.simd.v18 = dup8x16 1024#16 →
      rbOut.simd.v19 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xa9b4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsToU128 (spF + 0x940#64) .full (dup8x16 20159#16) ∗
          ptsToU128 (spF + 0x990#64) .full (dup8x16 3329#16) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xa97c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToU128 (spF + 0x940#64) .full (dup8x16 20159#16) ∗
        ptsToU128 (spF + 0x990#64) .full (dup8x16 3329#16) ∗ R) post := by
  dsimp only [ptsToU128]
  cases rb; rename_i simd; cases simd; dsimp only at hrsp hx19 hcont ⊢; cases hrsp; cases hx19
  refine enter_enc_subAtom 5333 0xa97c 0x38 encVPostPrepBytes ?_ (hbs := encVPostPrepBytes_eq)
  ntt768_chunk_steps to 0x38
  refine exit_enc_subAtom 5333 0xa97c 0x38 0xa9b4 encVPostPrepBytes rfl ?_
  refine bind_regs_at fun rbOut hrbOut => ?_
  have hx9O : rbOut.x9 = (spF + 0x60c0#64) + 16#64 := by
    rw [hrbOut]; change ((spF + 0x6000#64) + 0xc0#64) + 0x10#64 = _
    rw [sp_off_add spF 0x6000 0xc0 0x60c0]
  have hx10O : rbOut.x10 = (spF + 0x7ae0#64) + 16#64 := by
    rw [hrbOut]; change ((spF + 0x7000#64) + 0xae0#64) + 0x10#64 = _
    rw [sp_off_add spF 0x7000 0xae0 0x7ae0]
  exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm)
    (hcont rbOut (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]; rfl) hx9O hx10O
      (by rw [hrbOut]; rfl) (by rw [hrbOut]; rfl) (by rw [hrbOut]; rfl)
      (by rw [hrbOut]) (by rw [hrbOut])
      (by rw [hrbOut]; dsimp only; decide) (by rw [hrbOut]; dsimp only; decide))

private theorem step_enc_ser5_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrsp : rb.sp = spF)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x29 = rb.x29 →
      rbOut.x8 = 0#64 →
      rbOut.x9 = (spF + 0x78e0#64) + 16#64 →
      rbOut.x10 = spF + 0x5a70#64 →
      rbOut.simd.v0 = dup8x16 3329#16 →
      rbOut.simd.v1 = dup4x32 0x001fffe0#32 →
      rbOut.simd.v2 = dup8x16 0x001f#16 →
      rbOut.simd.v3 = dup4x32 1664#32 →
      rbOut.simd.v4 = dup4x32 10321340#32 →
      rbOut.simd.v5 = 0x00000000000000000005000300010004#128 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xaa88#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xaa40#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encSer5PrepAtom.id 0xaa40
  have hc := AtomSep.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encSer5PrepAtom_ok))
  have hr := AtomSep.extract_pers ((ctx_rodata pl).trans (rodata_cst150_sub pl))
  have hpers : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded encSer5PrepAtom plSub ∗
      RODataAtomLoaded cst8_off150Atom plSub ∗ Kyber1024LoadedCtx pl := by
    dsimp only [plSub]; refine Entails.trans hc (Entails.trans (sepConj_mono_right _ hr) ?_); sep_perm
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0xaa40#64 =
      plSub.atomAddr encSer5PrepAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_cancel; exact Entails.refl _)) ?_
  cases rb; rename_i simd; cases simd; dsimp only at hrsp hcont ⊢; cases hrsp
  ntt768_chunk_steps to 0x48
  simp +zetaDelta only [readReg64_x9, readReg64_x10, readReg64_x11, cst8_off150_word64]
  refine bind_regs_code fun rbOut hrbOut => ?_
  have hpc_out : plSub.atomAddr encSer5PrepAtom.id + 0x48#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0xaa88#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0xaa40 0x48
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded encSer5PrepAtom plSub) _) ?_
  refine Reaches.mono_pre (P' := RODataAtomLoaded cst8_off150Atom plSub ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (RODataAtomLoaded cst8_off150Atom plSub) _) ?_
  have hx9O : rbOut.x9 = (spF + 0x78e0#64) + 16#64 := by
    rw [hrbOut]; change ((spF + 0x7000#64) + 0x8e0#64) + 0x10#64 = _
    rw [sp_off_add spF 0x7000 0x8e0 0x78e0]
  have hx10O : rbOut.x10 = spF + 0x5a70#64 := by
    rw [hrbOut]; change (spF + 0x5000#64) + 0xa70#64 = _
    rw [sp_off_add spF 0x5000 0xa70 0x5a70]
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) hx9O hx10O
      (by rw [hrbOut]; dsimp only; decide) (by rw [hrbOut]; dsimp only; decide)
      (by rw [hrbOut]; dsimp only; decide) (by rw [hrbOut]; dsimp only; decide)
      (by rw [hrbOut]; dsimp only; decide) (by rw [hrbOut]; dsimp only; decide))

end BridgeSteps

/-! ## 3. Full `v` Dot + `InvNTT` + `encVPost` + `ser5` Composition (`+0x8c4c .. +0xabe8`) -/

private theorem ptsTo_ct_merge (spF : BitVec 64) {c1 c2 : List (BitVec 8)}
    (hc1 : c1.length = 1408) (hc2 : c2.length = 160) :
    (ptsTo (spF + 0x5a70#64) .full c1 ∗ ptsTo ((spF + 0x5a70#64) + 0x580#64) .full c2) =
      ptsTo (spF + 0x5a70#64) .full (c1 ++ c2) := by
  have hm := (ptsTo_append (addr := spF + 0x5a70#64) (dq := .full)
    (bs1 := c1) (bs2 := c2) (by omega)).symm
  rw [hc1] at hm; exact hm

private theorem leBytes128_len (v : BitVec 128) : (leBytes128 v).length = 16 := by
  simp [leBytes128]

section StageCompose
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  BitVec.add leBytes128 List.replicate dup8x16 dup4x32 bytesToPoly16 zeroPoly uninitSlots
  Kyber1024LoadedCtx polyVecSlots poly16Bytes compressAndEncode
  neonInvNttStage16 neonInvNttMontgomery16 vEncPostPoly16 polyAdd polyInvNtt vecDotNtt

private theorem bupd_ptsTo_cons {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat} {P Q : SepProp}
    (hlen : bs.length = n) (h : P ⊢ |==> Q) :
    (ptsTo addr .full bs ∗ P) ⊢ |==> (ptsToUninit addr n ∗ Q) :=
  (AtomSep.sepConj_mono (hlen ▸ ptsTo_uninit_of_full addr bs) h).trans (bupd_sepConj _ _)

private theorem bupd_ptsTo_frame {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat} {R : SepProp}
    (hlen : bs.length = n) :
    (ptsTo addr .full bs ∗ R) ⊢ |==> (ptsToUninit addr n ∗ R) :=
  (AtomSep.sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)).trans (bupd_frame_r _ _)

private theorem demote_12_slots {onExit : ProcessOutcome → Prop} {pc spF : BitVec 64}
    {v7d0 v7f0 v940 v990 : BitVec 128}
    {r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)} {mPoly16 inv vOut e2 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (h : Reaches onExit pc
      (ptsToUninit (spF + 0x7d0#64) 16 ∗ ptsToUninit (spF + 0x7f0#64) 16 ∗
       ptsToUninit (spF + 0x940#64) 16 ∗ ptsToUninit (spF + 0x990#64) 16 ∗
       ptsToUninit (spF + 0x3250#64) 2048 ∗
       ptsToUninit (spF + 0x60c0#64) 512 ∗ ptsToUninit (spF + 0x68c0#64) 512 ∗
       ptsToUninit (spF + 0x78e0#64) 512 ∗ ptsToUninit (spF + 0x7ae0#64) 512 ∗ R) post) :
    Reaches onExit pc
      (ptsTo (spF + 0x7d0#64) .full (leBytes128 v7d0) ∗
       ptsTo (spF + 0x7f0#64) .full (leBytes128 v7f0) ∗
       ptsTo (spF + 0x940#64) .full (leBytes128 v940) ∗
       ptsTo (spF + 0x990#64) .full (leBytes128 v990) ∗
       ptsTo (spF + 0x3250#64) .full r0Bs ∗ ptsTo (spF + 0x3450#64) .full r1Bs ∗
       ptsTo (spF + 0x3650#64) .full r2Bs ∗ ptsTo (spF + 0x3850#64) .full r3Bs ∗
       ptsTo (spF + 0x60c0#64) .full (poly16Bytes mPoly16) ∗
       ptsTo (spF + 0x68c0#64) .full (poly16Bytes inv) ∗
       ptsTo (spF + 0x78e0#64) .full (poly16Bytes vOut) ∗
       ptsTo (spF + 0x7ae0#64) .full (poly16Bytes e2) ∗ R) post := by
  refine Reaches.bupd_left
    (Q := ptsToUninit (spF + 0x7d0#64) 16 ∗ ptsToUninit (spF + 0x7f0#64) 16 ∗
          ptsToUninit (spF + 0x940#64) 16 ∗ ptsToUninit (spF + 0x990#64) 16 ∗
          ptsToUninit (spF + 0x3250#64) 512 ∗ ptsToUninit (spF + 0x3450#64) 512 ∗
          ptsToUninit (spF + 0x3650#64) 512 ∗ ptsToUninit (spF + 0x3850#64) 512 ∗
          ptsToUninit (spF + 0x60c0#64) 512 ∗ ptsToUninit (spF + 0x68c0#64) 512 ∗
          ptsToUninit (spF + 0x78e0#64) 512 ∗ ptsToUninit (spF + 0x7ae0#64) 512 ∗ R) ?_ ?_
  · refine bupd_ptsTo_cons (leBytes128_len v7d0) ?_
    refine bupd_ptsTo_cons (leBytes128_len v7f0) ?_
    refine bupd_ptsTo_cons (leBytes128_len v940) ?_
    refine bupd_ptsTo_cons (leBytes128_len v990) ?_
    refine bupd_ptsTo_cons hr_len.1 ?_
    refine bupd_ptsTo_cons hr_len.2.1 ?_
    refine bupd_ptsTo_cons hr_len.2.2.1 ?_
    refine bupd_ptsTo_cons hr_len.2.2.2 ?_
    refine bupd_ptsTo_cons (poly16Bytes_length mPoly16) ?_
    refine bupd_ptsTo_cons (poly16Bytes_length inv) ?_
    refine bupd_ptsTo_cons (poly16Bytes_length vOut) ?_
    exact bupd_ptsTo_frame (poly16Bytes_length e2)
  · refine merge_uninit_sp spF 0x3250 512 512 0x3450 1024 rfl rfl (by decide) ?_
    refine merge_uninit_sp spF 0x3250 1024 512 0x3650 1536 rfl rfl (by decide) ?_
    refine merge_uninit_sp spF 0x3250 1536 512 0x3850 2048 rfl rfl (by decide) ?_
    exact Reaches.mono_pre (by sep_perm) h

private theorem step_enc_v_dot_to_inv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} {dT : Dfrac}
    {t0Bs t1Bs t2Bs t3Bs r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)}
    {tHat rHat : Array Poly}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 134#64)
    (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = spF + 0x70e0#64)
    (hx19 : rb.x19 = spF + 0x2a30#64) (hx20 : rb.x20 = spF + 0x3250#64)
    (hx29 : rb.x29 = spF + 0x8120#64)
    (hv0 : rb.simd.v0 = 0#128) (hhz : HybridZeroRegs rb)
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (hr_b : PolyBounded16 4095 (bytesToPoly16 r0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 r2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r3Bs))
    (ht_r : PolyRepresents (bytesToPoly16 t0Bs) (tHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t1Bs) (tHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t2Bs) (tHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t3Bs) (tHat.getD 3 zeroPoly))
    (hr_r : PolyRepresents (bytesToPoly16 r0Bs) (rHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r1Bs) (rHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r2Bs) (rHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r3Bs) (rHat.getD 3 zeroPoly))
    (hcont : ∀ (rb6 : MachineRegs) (dot : Poly16),
      PolyBounded16 8704 dot → PolyRepresentsMontInv dot (vecDotNtt 4 tHat rHat) →
      rb6.sp = spF → rb6.x0 = spF + 0x78e0#64 → rb6.x1 = spF + 0x68c0#64 →
      rb6.x2 = 0x200#64 → rb6.x19 = spF + 0x78e0#64 → rb6.x29 = spF + 0x8120#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xa978#64)
        (Kyber1024LoadedCtx pl ∗ CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
          regsOwn rb6 ∗
          ptsTo (spF + 0x2a30#64) dT t0Bs ∗ ptsTo (spF + 0x2c30#64) dT t1Bs ∗
          ptsTo (spF + 0x2e30#64) dT t2Bs ∗ ptsTo (spF + 0x3030#64) dT t3Bs ∗
          ptsTo (spF + 0x3250#64) .full r0Bs ∗ ptsTo (spF + 0x3450#64) .full r1Bs ∗
          ptsTo (spF + 0x3650#64) .full r2Bs ∗ ptsTo (spF + 0x3850#64) .full r3Bs ∗
          ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗
          ptsToU128 (spF + 0x7f0#64) .full 0x01000100010001000302030203020302#128 ∗
          ptsToUninit (spF + 0x8e0#64) 96 ∗
          ptsToU128 (spF + 0x940#64) .full (dup8x16 20159#16) ∗
          uninitSlots spF 0x950 16 4 ∗
          ptsToU128 (spF + 0x990#64) .full (dup8x16 3329#16) ∗
          ptsToUninit (spF + 0x9a0#64) 16 ∗
          polyVecSlots (spF + 0x68c0#64) .full (neonInvNttMontgomery16 dot) ∗
          ptsToUninit (spF + 0x70e0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8c4c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x2a30#64) dT t0Bs ∗ ptsTo (spF + 0x2c30#64) dT t1Bs ∗
        ptsTo (spF + 0x2e30#64) dT t2Bs ∗ ptsTo (spF + 0x3030#64) dT t3Bs ∗
        ptsTo (spF + 0x3250#64) .full r0Bs ∗ ptsTo (spF + 0x3450#64) .full r1Bs ∗
        ptsTo (spF + 0x3650#64) .full r2Bs ∗ ptsTo (spF + 0x3850#64) .full r3Bs ∗
        ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗
        ptsToU128 (spF + 0x7f0#64) .full 0x01000100010001000302030203020302#128 ∗
        ptsTo (spF + 0x8e0#64) .full (List.replicate 208 0#8) ∗
        ptsToUninit (spF + 0x68c0#64) 512 ∗
        ptsToUninit (spF + 0x70e0#64) 512 ∗ R) post := by
  subst spF
  have ht1 := sp_off_add rb.sp 0x2a30 0x200 0x2c30
  have ht2 := sp_off_add rb.sp 0x2a30 0x400 0x2e30
  have ht3 := sp_off_add rb.sp 0x2a30 0x600 0x3030
  have hr1 := sp_off_add rb.sp 0x3250 0x200 0x3450
  have hr2 := sp_off_add rb.sp 0x3250 0x400 0x3650
  have hr3 := sp_off_add rb.sp 0x3250 0x600 0x3850
  have hcz : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ Kyber1024LoadedCtx pl := by
    have h1 := AtomSep.extract_pers (ctx_encNeon pl)
    have h2 := AtomSep.extract_pers (ctx_zeta pl)
    refine Entails.trans h1 (Entails.trans (sepConj_mono_right _ h2) ?_); sep_perm
  rw [← ht1, ← ht2, ← ht3, ← hr1, ← hr2, ← hr3]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hcz) (by sep_cancel; exact Entails.refl _))
    (kyber_encaps_dot_v_ok hsp_al hx8 hx9 hx10 hx11 hx12 hx19 hx20 hv0 hhz
      ht_len.1 ht_len.2.1 ht_len.2.2.1 ht_len.2.2.2
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2
      ht_b.1 ht_b.2.1 ht_b.2.2.1 ht_b.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2
      ht_r.1 ht_r.2.1 ht_r.2.2.1 ht_r.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2
      fun rb1 outBs hpost1 hout_len _ hout_b hout_r => ?_)
  have hsp1 : rb1.sp = rb.sp := hpost1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx29_1 : rb1.x29 = rb.sp + 0x8120#64 :=
    hpost1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx29
  rw [hsp1, ht1, ht2, ht3, hr1, hr2, hr3]
  let dot := bytesToPoly16 outBs
  have hdot_sz : dot.size = 256 := hout_b.1
  have hout_slots : ptsTo (rb.sp + 0x68c0#64) .full outBs = polyVecSlots (rb.sp + 0x68c0#64) .full dot := by
    rw [← poly16Bytes_bytesToPoly16 hout_len, ← ptsTo_poly16Bytes_eq_polyVecSlots (rb.sp + 0x68c0#64) .full dot]
  rw [hout_slots]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_vl2_prep rb1 hsp_al hsp1
      fun rb2 hsp2 hx29_2 hx8_2 hx9_2 hx10_2 hw11_2 hw12_2 hw13_2 hv0_2 hv1_2 hv16_2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (encVL2_spec onExit pl (rb.sp + 0x68c0#64) dot hdot_sz rb2 _ post
      hx8_2 hx9_2 hx10_2 hw11_2 hw12_2 hw13_2 hv0_2 hv1_2 hv16_2
      fun rb3 hpres23 _ _ _ => ?_)
  have hsp3 : rb3.sp = rb.sp := hpres23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsp2
  have hx29_3 : rb3.x29 = rb.sp + 0x8120#64 :=
    hpres23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx29_2.trans hx29_1)
  let p1 := (neonInvNttStage16 2 127 true dot).1
  have hp1_sz : p1.size = 256 := neonInvNttStage16_size hdot_sz (by decide) (by decide)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_vl4_prep rb3 hsp_al hsp3
      fun rb4 hsp4 hx29_4 hx8_4 hx9_4 hx10_4 hv0_4 hv1_4 hv7_4 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (encVL4_spec onExit pl (rb.sp + 0x68c0#64) p1 hp1_sz rb4 _ post
      hx8_4 hx9_4 hx10_4 hv0_4 hv1_4 hv7_4
      fun rb5 hpres45 _ _ _ => ?_)
  have hsp5 : rb5.sp = rb.sp := hpres45.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsp4
  have hx29_5 : rb5.x29 = rb.sp + 0x8120#64 :=
    hpres45.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx29_4.trans hx29_3)
  have h8e0_sp := sp_uninit_split rb.sp 0x8e0 96 112 (by decide)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at h8e0_sp
  rw [h8e0_sp, ptsToUninit_eq_uninitSlots rb.sp 0x940 16 7 (by decide)]
  conv in (polyVecSlots (rb.sp + 0x68c0#64) .full _) => rw [← hsp5]
  conv in (uninitSlots rb.sp 0x940 16 7) => rw [← hsp5]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (encVUnrolled_spec onExit pl dot hdot_sz rb5 _ post (hsp5 ▸ hsp_al)
      fun rb6 hpres56 hx0_6 hx1_6 hx2_6 hx19_6 => ?_)
  rw [hsp5] at hx0_6 hx1_6 hx19_6 ⊢
  have hsp6 : rb6.sp = rb.sp := hpres56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp5
  have hx29_6 : rb6.x29 = rb.sp + 0x8120#64 :=
    hpres56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx29_5
  exact Reaches.mono_pre (by sep_perm)
    (hcont rb6 dot hout_b hout_r hsp6 hx0_6 hx1_6 hx2_6 hx19_6 hx29_6)

/-- Steps `kyberEncapsNeonAtom` `+0x8c4c .. +0xabe8`: computes `v`, serializes `c2` (`160` B),
    merges `c1 ++ c2` (`1568` B at `spF + 0x5a70`), and demotes all stage-local scratch slots. -/
theorem step_enc_v_and_ser5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) {spF : BitVec 64} {dT : Dfrac}
    {t0Bs t1Bs t2Bs t3Bs r0Bs r1Bs r2Bs r3Bs c1 : List (BitVec 8)}
    {mPoly16 e2 : Poly16} {tHat rHat : Array Poly} {e2Spec mSpec : Poly}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hrsp : rb.sp = spF)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 134#64)
    (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = spF + 0x70e0#64)
    (hx19 : rb.x19 = spF + 0x2a30#64) (hx20 : rb.x20 = spF + 0x3250#64)
    (hx29 : rb.x29 = spF + 0x8120#64)
    (hv0 : rb.simd.v0 = 0#128) (hhz : HybridZeroRegs rb)
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (hr_b : PolyBounded16 4095 (bytesToPoly16 r0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 r2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r3Bs))
    (ht_r : PolyRepresents (bytesToPoly16 t0Bs) (tHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t1Bs) (tHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t2Bs) (tHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t3Bs) (tHat.getD 3 zeroPoly))
    (hr_r : PolyRepresents (bytesToPoly16 r0Bs) (rHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r1Bs) (rHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r2Bs) (rHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r3Bs) (rHat.getD 3 zeroPoly))
    (he2_b : PolyBounded16 2 e2) (he2_r : PolyRepresents e2 e2Spec)
    (hm_b : PolyBounded16 1665 mPoly16) (hm_r : PolyRepresents mPoly16 mSpec)
    (hc1 : c1.length = 1408)
    (hcont : ∀ rbOut : MachineRegs,
      let vSpec := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mSpec
      rbOut.sp = spF → rbOut.x29 = spF + 0x8120#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo (spF + 0x2a30#64) dT t0Bs ∗ ptsTo (spF + 0x2c30#64) dT t1Bs ∗
          ptsTo (spF + 0x2e30#64) dT t2Bs ∗ ptsTo (spF + 0x3030#64) dT t3Bs ∗
          ptsTo (spF + 0x5a70#64) .full (c1 ++ compressAndEncode 5 vSpec) ∗
          ptsToUninit (spF + 0x7d0#64) 16 ∗ ptsToUninit (spF + 0x7f0#64) 16 ∗
          ptsToUninit (spF + 0x8e0#64) 208 ∗
          ptsToUninit (spF + 0x3250#64) 2048 ∗
          ptsToUninit (spF + 0x60c0#64) 512 ∗
          ptsToUninit (spF + 0x68c0#64) 512 ∗
          ptsToUninit (spF + 0x70e0#64) 512 ∗
          ptsToUninit (spF + 0x78e0#64) 512 ∗
          ptsToUninit (spF + 0x7ae0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8c4c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x2a30#64) dT t0Bs ∗ ptsTo (spF + 0x2c30#64) dT t1Bs ∗
        ptsTo (spF + 0x2e30#64) dT t2Bs ∗ ptsTo (spF + 0x3030#64) dT t3Bs ∗
        ptsTo (spF + 0x3250#64) .full r0Bs ∗ ptsTo (spF + 0x3450#64) .full r1Bs ∗
        ptsTo (spF + 0x3650#64) .full r2Bs ∗ ptsTo (spF + 0x3850#64) .full r3Bs ∗
        ptsTo (spF + 0x5a70#64) .full c1 ∗ ptsToUninit (spF + 0x5ff0#64) 160 ∗
        ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗
        ptsToU128 (spF + 0x7f0#64) .full 0x01000100010001000302030203020302#128 ∗
        ptsTo (spF + 0x8e0#64) .full (List.replicate 208 0#8) ∗
        polyVecSlots (spF + 0x60c0#64) .full mPoly16 ∗
        ptsToUninit (spF + 0x68c0#64) 512 ∗
        ptsToUninit (spF + 0x70e0#64) 512 ∗
        ptsToUninit (spF + 0x78e0#64) 512 ∗
        polyVecSlots (spF + 0x7ae0#64) .full e2 ∗ R) post := by
  subst spF
  have hc2_off := sp_off_add rb.sp 0x5a70 0x580 0x5ff0
  rw [← hc2_off]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_v_dot_to_inv rb hsp_al rfl hx8 hx9 hx10 hx11 hx12 hx19 hx20 hx29 hv0 hhz
      ht_len hr_len ht_b hr_b ht_r hr_r
      fun rb6 dot hout_b hout_r hsp6 hx0_6 hx1_6 hx2_6 hx19_6 hx29_6 => ?_)
  let inv := neonInvNttMontgomery16 dot
  rw [← ptsTo_poly16Bytes_eq_polyVecSlots (rb.sp + 0x68c0#64) .full inv]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_memcpy_simd_call hpl 0xa978 0xa97c 512 rb6 hsp_al hsp6 hx0_6 hx1_6 hx2_6
      (by decide) (by decide) (poly16Bytes_length inv)
      (spF_off_bnd hsp_va 0x78e0 512) (spF_off_bnd hsp_va 0x68c0 512)
      (hw0 := hw_a978)
      (hcont := fun rb7 hcs7 _ _ => ?_))
  have hsp7 : rb7.sp = rb.sp := hcs7.sp_eq.trans hsp6
  have hx19_7 : rb7.x19 = rb.sp + 0x78e0#64 := hcs7.x19_eq.trans hx19_6
  have hx29_7 : rb7.x29 = rb.sp + 0x8120#64 := hcs7.x29_eq.trans hx29_6
  rw [ptsTo_poly16Bytes_eq_polyVecSlots (rb.sp + 0x78e0#64) .full inv]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_vpost_prep rb7 hsp_al hsp7 hx19_7
      fun rb8 hsp8 hx29_8 hx8_8 hx9_8 hx10_8 hx11_8 hw12_8 hw13_8 hv16_8 hv17_8 hv18_8 hv19_8 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (encVPost_spec onExit pl (rb.sp + 0x78e0#64) (rb.sp + 0x7ae0#64) (rb.sp + 0x60c0#64) .full .full
      dot e2 mPoly16 tHat rHat e2Spec mSpec hout_b hout_r he2_b he2_r hm_b hm_r rb8 _ post
      hx8_8 hx9_8 hx10_8 hx11_8 hw12_8 hw13_8 hv16_8 hv17_8 hv18_8 hv19_8
      fun rb9 hpres89 _ _ _ _ hvOut_b hvOut_r => ?_)
  have hsp9 : rb9.sp = rb.sp := hpres89.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsp8
  have hx29_9 : rb9.x29 = rb.sp + 0x8120#64 :=
    hpres89.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx29_8.trans hx29_7)
  refine Reaches.mono_pre (P' := CodeAtomLoaded kyberEncapsNeonAtom pl ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded kyberEncapsNeonAtom pl) _) ?_
  refine Reaches.mono_pre (P' := RODataAtomLoaded zetaAtom pl ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (RODataAtomLoaded zetaAtom pl) _) ?_
  let vOut := vEncPostPoly16 inv e2 mPoly16
  let vSpec := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mSpec
  rw [← ptsTo_poly16Bytes_eq_polyVecSlots (rb.sp + 0x78e0#64) .full vOut]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_ser5_prep rb9 hsp9
      fun rb10 hsp10 hx29_10 hx8_10 hx9_10 hx10_10 hv0_10 hv1_10 hv2_10 hv3_10 hv4_10 hv5_10 => ?_)
  have hvBs_eq : bytesToPoly16 (poly16Bytes vOut) = vOut := bytesToPoly16_poly16Bytes hvOut_b.1
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb10 ∗ ptsTo (rb.sp + 0x78e0#64) .full (poly16Bytes vOut) ∗
        ptsToUninit ((rb.sp + 0x5a70#64) + 0x580#64) 160 ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine enc_ser5_loop_aa88 (ctx_encNeon pl)
    (poly16Bytes_length vOut) (polyAdd_size_256 _ _) (B := 1664) (by decide)
    (by rw [hvBs_eq]; exact hvOut_b) (by rw [hvBs_eq]; exact hvOut_r)
    hx8_10 hx9_10 hx10_10 hv0_10 hv1_10 hv2_10 hv3_10 hv4_10 hv5_10
    fun rbOut hclob => ?_
  rcases hclob with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrbOut⟩
  have hspO : rbOut.sp = rb.sp := by rw [hrbOut]; exact hsp10
  have hx29O : rbOut.x29 = rb.sp + 0x8120#64 := by rw [hrbOut]; exact hx29_10.trans hx29_9
  have hct_m := ptsTo_ct_merge rb.sp hc1
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.compressAndEncode_length 5 vSpec)
  -- Demote temporary stack slots back to `ptsToUninit`
  rw [← ptsToUninit_eq_uninitSlots rb.sp 0x950 16 4 (by decide),
      ← ptsTo_poly16Bytes_eq_polyVecSlots (rb.sp + 0x60c0#64) .full mPoly16,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (rb.sp + 0x7ae0#64) .full e2]
  dsimp only [ptsToU128]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (demote_12_slots hr_len ?_)
  refine merge_uninit_sp rb.sp 0x8e0 96 16 0x940 112 rfl rfl (by decide) ?_
  refine merge_uninit_sp rb.sp 0x8e0 112 64 0x950 176 rfl rfl (by decide) ?_
  refine merge_uninit_sp rb.sp 0x8e0 176 16 0x990 192 rfl rfl (by decide) ?_
  refine merge_uninit_sp rb.sp 0x8e0 192 16 0x9a0 208 rfl rfl (by decide) ?_
  refine Reaches.mono_pre
    (P' := (ptsTo (rb.sp + 0x5a70#64) .full c1 ∗
            ptsTo ((rb.sp + 0x5a70#64) + 0x580#64) .full (compressAndEncode 5 vSpec)) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hct_m]
  exact Reaches.mono_pre (by sep_perm) (hcont rbOut hspO hx29O)

end StageCompose

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV3
