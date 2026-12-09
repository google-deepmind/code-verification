/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# `sHat` Forward Binomial NTT Layers 1–5 (`KyberKeyGenNoiseSNtt1`)

Proves `kg_noiseS_ntt1_ok : KgNoiseSNtt1Spec` (`+0x4124 .. +0x4db0` of `kyberKeyGenNeonAtom`,
4 relocation-free slices) via `AutoFastNttStepper.fast_binom_steps`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp emp ptsTo ptsToUninit regsOwn pers_dup
  sepConj_mono sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom vecSlotsFrom vecSlotsFrom_eq_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecBinomAfter8 vecBinomLayer7 vecStage8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSPostCbdOff kgNoiseSMidNttOff KgSLoopInv KgNoiseSNtt1Spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (sub_pc_adv_gen sub_pc_enter_gen)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def bnSlotsFrom (base : BitVec 64) (u : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (bnAt u k)) ∗
    bnSlotsFrom base u (startOff + 16) (k + 1) n

set_option maxRecDepth 262144 in
private theorem ptsTo_poly32_eq_bnSlots (base : BitVec 64) (off : Nat) (u : Fin 32 → BitVec 128)
    (h : off + 512 ≤ 2 ^ 64 := by decide) :
    ptsTo (base + BitVec.ofNat 64 off) .full (poly32Bytes u) = bnSlotsFrom base u off 0 32 := by
  have hv := vecSlotsFrom_eq_ptsTo base .full u off 0 32 h
  change vecSlotsFrom base .full u off 0 32 =
    ptsTo (base + BitVec.ofNat 64 off) .full (poly32Bytes u) at hv
  exact hv.symm

private theorem ptsTo_poly32_out_eq_bnSlots (outPtr : BitVec 64) (u : Fin 32 → BitVec 128) :
    ptsTo outPtr .full (poly32Bytes u) = bnSlotsFrom outPtr u 0 0 32 := by
  have h := ptsTo_poly32_eq_bnSlots outPtr 0 u
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

set_option maxRecDepth 8192 in
private def s0Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x4124 0x26c
set_option maxRecDepth 8192 in
private def s1Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x4390 0x310
set_option maxRecDepth 8192 in
private def s2Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x46a0 0x380
set_option maxRecDepth 8192 in
private def s3Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x4a20 0x390

private theorem cal_s0 (pl : LinkPlacement) : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢ CodeAtomLoaded (subAtom 99511 s0Bytes) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4124#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 99511) (start := 0x4124) (len := 0x26c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_s1 (pl : LinkPlacement) : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢ CodeAtomLoaded (subAtom 99512 s1Bytes) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4390#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 99512) (start := 0x4390) (len := 0x310) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_s2 (pl : LinkPlacement) : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢ CodeAtomLoaded (subAtom 99513 s2Bytes) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x46a0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 99513) (start := 0x46a0) (len := 0x380) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_s3 (pl : LinkPlacement) : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢ CodeAtomLoaded (subAtom 99514 s3Bytes) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4a20#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 99514) (start := 0x4a20) (len := 0x390) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)

attribute [local irreducible] bnAt vecBinomLayer7 vecStage8h

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
/-- Discharges `KgNoiseSNtt1Spec` (`+0x4124 → +0x4db0`). -/
theorem kg_noiseS_ntt1_ok : KgNoiseSNtt1Spec := by
  constructor
  intro onExit pl _hpl sp prfPtr outPtr idx v rb R post hsp16 _hsp_bnd _hout16 _hout_bnd
    hout_shift hinv hx1 hx2 hx4 hx9 hcont
  have ⟨cstRest, hCstEq⟩ :
      ∃ cstRest : SepProp,
        kgCbd2CstSlots sp =
          (ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
           cstRest) :=
    ⟨_, by unfold kgCbd2CstSlots; sep_perm⟩
  have hDup : KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl := by
    conv => lhs; rw [pers_dup (KyberKeyGenLoadedCtx pl)]
    exact sepConj_mono (ctx_kyberKeyGenNeon pl) (Entails.refl _)
  rw [hCstEq,
      show ptsToUninit (sp + 0x0680#64) 0x0170 = ptsToUninit (sp + BitVec.ofNat 64 (16 * 104)) (16 * 23) from rfl,
      show ptsToUninit outPtr 512 = ptsToUninit (outPtr + BitVec.ofNat 64 (16 * 0)) (16 * 32) by simp]
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hDup (Entails.refl _))
    (by invntt_frame : _ ⊢ ptsToUninit (sp + BitVec.ofNat 64 (16 * 104)) (16 * 23) ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 (16 * 0)) (16 * 32) ∗ _)) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 sp 104 23 (by decide) fun fSc => ?_
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ ptsToUninit (outPtr + BitVec.ofNat 64 (16 * 0)) (16 * 32) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 outPtr 0 32 (by decide) fun fOut => ?_
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ _) ?_
  rw [show sp + 0x0950#64 = sp + BitVec.ofNat 64 0x950 from rfl, ptsTo_poly32_eq_bnSlots sp 0x950 v]
  dsimp only [Encaps1SampleBase.rawSlots16, bnSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15,
    hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx29 hx0 hx6 hx7 hx8 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx30 hx1 hx2 hx4 hx9 ⊢
  cases hsp.symm
  subst hx29 hx0 hx6 hx7 hx8 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx30 hx1 hx2 hx4 hx9
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4124#64) _ post
  apply with_sub_front (cal_s0 pl); conv => arg 2; rw [sub_pc_enter_gen kyberKeyGenNeonAtom pl 99511 s0Bytes 0x4124#64]
  fast_binom_steps to 0x26c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberKeyGenNeonAtom pl 99511 s0Bytes 0x4124#64 0x26c#64 0x4390#64 rfl]
  apply with_sub_front (cal_s1 pl); conv => arg 2; rw [sub_pc_enter_gen kyberKeyGenNeonAtom pl 99512 s1Bytes 0x4390#64]
  fast_binom_steps to 0x310
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberKeyGenNeonAtom pl 99512 s1Bytes 0x4390#64 0x310#64 0x46a0#64 rfl]
  rw [show (sp + 0x2000#64) + 0x1d0#64 = sp + 0x21d0#64 by rw [BitVec.add_assoc]; rfl, hout_shift]
  apply with_sub_front (cal_s2 pl); conv => arg 2; rw [sub_pc_enter_gen kyberKeyGenNeonAtom pl 99513 s2Bytes 0x46a0#64]
  fast_binom_steps to 0x380
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberKeyGenNeonAtom pl 99513 s2Bytes 0x46a0#64 0x380#64 0x4a20#64 rfl]
  apply with_sub_front (cal_s3 pl); conv => arg 2; rw [sub_pc_enter_gen kyberKeyGenNeonAtom pl 99514 s3Bytes 0x4a20#64]
  fast_binom_steps to 0x390
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberKeyGenNeonAtom pl 99514 s3Bytes 0x4a20#64 0x390#64 0x4db0#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range sp 0x680 0x7f0
  have hfin_in := ptsTo_poly32_eq_bnSlots sp 0x950 v
  have hfin_out := ptsTo_poly32_out_eq_bnSlots outPtr (vecBinomAfter8 v)
  dsimp only [vecBinomAfter8, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfin_in hfin_out
  simp only [AtomSep.sepConj_emp] at hfin_in hfin_out
  have hinv' : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' := by
    subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hc := hcont rb' hinv' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x4db0#64) _ post at hc
  refine Reaches.mono_pre ?_ hc
  rw [hCstEq, show sp + 0x0950#64 = sp + BitVec.ofNat 64 0x950 from rfl, hfin_in]
  dsimp only [vecBinomAfter8]
  rw [hfin_out]
  refine Entails.trans (by invntt_frame : _ ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ _) (sepConj_elim_right _ _)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt1
