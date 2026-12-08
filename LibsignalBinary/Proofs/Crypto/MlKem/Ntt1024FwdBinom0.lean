/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# Kyber-1024 Binomial Forward NTT Unrolled Layers `128..8` (`Ntt1024FwdBinom0`)

Proves `enc_fwd_binom_layers8_ok` (`neon::kyber_encapsulate` `+0x4748..+0x53b4`) transforming
`poly32Bytes f` at `sp + 0x3250` into `poly32Bytes (vecBinomAfter8 f)` at `outPtr` via
`AutoFastNttStepper` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Reaches regsOwn MachineRegs ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (poly32Bytes vecBinomAfter8)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (polySlot8)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (ptsTo_poly32_slots)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (sub_pc_adv_gen sub_pc_enter_gen)

/-! ## 1. GPR Constants & Preservation -/

@[expose] def EncBinomConsts (rb : MachineRegs) : Prop :=
  rb.x3 = 0xfbb2#64 ∧ rb.x4 = 0xf9be#64 ∧ rb.x5 = 0x53be#64 ∧ rb.x6 = 0x997e#64 ∧
  rb.x7 = 0xfd57#64 ∧ rb.x10 = 0x019b#64 ∧ rb.x11 = 0x229b#64 ∧ rb.x12 = 0x6833#64 ∧
  rb.x13 = 0xf9dd#64 ∧ rb.x14 = 0xc0dd#64 ∧ rb.x15 = 0xf301#64 ∧ rb.x16 = 0x4ebf#64 ∧
  rb.x21 = 0x47fa#64 ∧ rb.x22 = 0x9257#64 ∧ rb.x23 = 0x03f9#64 ∧ rb.x24 = 0x5ef9#64 ∧
  rb.x25 = 0x02dc#64 ∧ rb.x26 = 0xd6dc#64 ∧ rb.x27 = 0x0260#64 ∧ rb.x28 = 0x2260#64 ∧
  rb.x30 = 0xf9fa#64

@[expose] def EncFwdBinomPost (rb : MachineRegs) (x1' x8' x17' : BitVec 64) (rb' : MachineRegs) :
    Prop :=
  rb'.x1 = x1' ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧
  rb'.x7 = rb.x7 ∧ rb'.x8 = x8' ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = x17' ∧
  rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
  rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp

theorem EncFwdBinomPost.trans {rb rb1 rb2 : MachineRegs} {a1 b1 c1 a2 b2 c2 : BitVec 64}
    (h1 : EncFwdBinomPost rb a1 b1 c1 rb1) (h2 : EncFwdBinomPost rb1 a2 b2 c2 rb2) :
    EncFwdBinomPost rb a2 b2 c2 rb2 := by
  unfold EncFwdBinomPost at h1 h2 ⊢
  rcases h1 with ⟨_, p1, p2, p3, p4, p5, _, p7, p8, p9, p10, p11, p12, p13, _, p15, p16, p17,
    p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28⟩
  rcases h2 with ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28⟩
  exact ⟨q0, q1.trans p1, q2.trans p2, q3.trans p3, q4.trans p4, q5.trans p5, q6,
    q7.trans p7, q8.trans p8, q9.trans p9, q10.trans p10, q11.trans p11, q12.trans p12,
    q13.trans p13, q14, q15.trans p15, q16.trans p16, q17.trans p17, q18.trans p18,
    q19.trans p19, q20.trans p20, q21.trans p21, q22.trans p22, q23.trans p23, q24.trans p24,
    q25.trans p25, q26.trans p26, q27.trans p27, q28.trans p28⟩

/-! ## 2. Slot Helpers & 4 Sub-Atom Slices (`+0x4748 .. +0x53b4`) -/

private def bnSlotsFrom (base : BitVec 64) (dq : Dfrac) (u : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) dq (leBytes128 (bnAt u k)) ∗
    bnSlotsFrom base dq u (startOff + 16) (k + 1) n

private theorem ptsTo_poly32_in_eq (sp : BitVec 64) (dq : Dfrac) (u : Fin 32 → BitVec 128) :
    ptsTo (sp + 0x3250#64) dq (poly32Bytes u) = bnSlotsFrom sp dq u 0x3250 0 32 := by
  rw [ptsTo_poly32_slots]
  dsimp only [polySlot8, bnSlotsFrom, bnAt]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd,
    Nat.reduceAdd, Nat.reduceMod]
  rfl

private theorem ptsTo_poly32_out_eq (outPtr : BitVec 64) (u : Fin 32 → BitVec 128) :
    ptsTo outPtr .full (poly32Bytes u) = bnSlotsFrom outPtr .full u 0 0 32 := by
  rw [ptsTo_poly32_slots]
  dsimp only [polySlot8, bnSlotsFrom, bnAt]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp, BitVec.add_assoc, BitVec.add_zero,
    BitVec.reduceAdd, Nat.reduceAdd, Nat.reduceMod]
  rfl

private theorem vecBinomAfter8_eq (f : Fin 32 → BitVec 128) :
    FromSeedPolyBase.vecBinomAfter8 f = vecBinomAfter8 f := rfl

set_option maxRecDepth 8192 in
private def b0s0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x4748 0x2b0
set_option maxRecDepth 8192 in
private def b0s1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x49f8 0x2b0
set_option maxRecDepth 8192 in
private def b0s2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x4ca8 0x388
set_option maxRecDepth 8192 in
private def b0s3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x5030 0x384

private theorem cal_b0s0 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 3100 b0s0) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x4748#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3100) (start := 0x4748) (len := 0x2b0) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) (by decide +kernel)
private theorem cal_b0s1 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 3101 b0s1) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x49f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3101) (start := 0x49f8) (len := 0x2b0) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) (by decide +kernel)
private theorem cal_b0s2 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 3102 b0s2) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x4ca8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3102) (start := 0x4ca8) (len := 0x388) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) (by decide +kernel)
private theorem cal_b0s3 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 3103 b0s3) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x5030#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3103) (start := 0x5030) (len := 0x384) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) (by decide +kernel)

attribute [local irreducible] bnAt FromSeedPolyBase.vecBinomLayer7 FromSeedPolyBase.vecStage8h

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
theorem enc_fwd_binom_layers8_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {dC1 dIn : Dfrac}
    {f outInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hcst : EncBinomConsts rb)
    (hx8 : rb.x8 = outPtr + 0x10#64)
    (hout : (rb.sp + 0x60c0#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb rb.x1 (outPtr + 0x10#64) outPtr rb' →
      rb'.x0 = 0#64 → rb'.x9 = outPtr + 0x10#64 →
      rb'.simd.v15 = 0x03020302030203020100010001000100#128 →
      rb'.simd.v19 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x53b4#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (rb'.sp + 0x3250#64) dIn (poly32Bytes f) ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 f)) ∗
         ptsToUninit (rb'.sp + 0x750#64) 256 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4748#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x3250#64) dIn (poly32Bytes f) ∗
       ptsTo outPtr .full (poly32Bytes outInit) ∗
       ptsToUninit (rb.sp + 0x750#64) 256 ∗ R) post := by
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ ptsToUninit (rb.sp + BitVec.ofNat 64 (16 * 117)) (16 * 16) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 rb.sp 117 16 (by decide) fun fSc => ?_
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ _) ?_
  rw [ptsTo_poly32_in_eq rb.sp dIn f, ptsTo_poly32_out_eq outPtr outInit]
  dsimp only [Encaps1SampleBase.rawSlots16, bnSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  unfold EncBinomConsts at hcst
  rcases hcst with ⟨hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15, hx16,
    hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx8 hout hx3 hx4 hx5 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx30 ⊢
  subst hx8 hx3 hx4 hx5 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx30
  apply with_sub_front (cal_b0s0 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 3100 b0s0 0x4748#64]
  fast_binom_steps to 0x2b0
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 3100 b0s0 0x4748#64 0x2b0#64 0x49f8#64 rfl]
  apply with_sub_front (cal_b0s1 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 3101 b0s1 0x49f8#64]
  fast_binom_steps to 0x2b0
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 3101 b0s1 0x49f8#64 0x2b0#64 0x4ca8#64 rfl]
  rw [show (sp + 24576#64) + 192#64 = sp + 0x60c0#64 by rw [BitVec.add_assoc]; rfl, hout]
  apply with_sub_front (cal_b0s2 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 3102 b0s2 0x4ca8#64]
  fast_binom_steps to 0x388
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 3102 b0s2 0x4ca8#64 0x388#64 0x5030#64 rfl]
  apply with_sub_front (cal_b0s3 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 3103 b0s3 0x5030#64]
  fast_binom_steps to 0x384
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 3103 b0s3 0x5030#64 0x384#64 0x53b4#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range sp 0x750 0x850
  have hfin_in := ptsTo_poly32_in_eq sp dIn f
  have hfin_out := ptsTo_poly32_out_eq outPtr (FromSeedPolyBase.vecBinomAfter8 f)
  dsimp only [FromSeedPolyBase.vecBinomAfter8, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfin_in hfin_out
  simp only [AtomSep.sepConj_emp] at hfin_in hfin_out
  refine Reaches.mono_pre ?_
    (hcont rb'
      (by subst hrb'; dsimp only [EncFwdBinomPost]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  rw [show rb'.sp = sp by subst hrb'; rfl, ← vecBinomAfter8_eq f]
  dsimp only [FromSeedPolyBase.vecBinomAfter8]
  rw [hfin_in, hfin_out]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0
