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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot4 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep

/-!
# Kyber-1024 Decaps Re-Encrypt `v'` NEON Dot Product & Top-Level Dot-Product Exports (`Ntt1024Dot`)

Proves `kyber_decaps_dot_v_ok` (`neon::kyber_decapsulate` `+0xc5a8..+0xc958`) and re-exports all 5
4-iteration NEON dot-product theorems (`enc_u`, `dec_u`, `enc_v`, `dec_stu`, `dec_v`) connected to
`neonVecDotNtt4_spec` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot

open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp Reaches regsOwn MachineRegs ptsTo ptsToUninit subPState
  sepConj_assoc sepConj_comm sepConj_left_comm sepConj_elim_right bv64_aligned16_iff_mod16
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly neonPolyNttMul16 vecDotNtt bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
  polyAdd16 neonVecDotNtt4_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom zetaAtom kyberDecapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length poly32Bytes_polyVec128_bytesToPoly16 polyVec128_polyAdd16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (
  reaches_with_scratch512 reaches_restore_scratch512
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  SubLink reaches_dupl_br_subAtom
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  reaches_enter_named_subAtom_zetaQ reaches_exit_named_subAtom_zetaQ
  polyQ0Bytes polyQ1Bytes polyQ2Bytes polyQ3Bytes ptsTo_poly32Bytes_quarters
  zetaQ0Bytes zetaQ1Bytes zetaQ2Bytes zetaQ3Bytes zetaQuartersSep
  ptsTo_polyQ0_slots ptsTo_polyQ1_slots ptsTo_polyQ2_slots ptsTo_polyQ3_slots
  ptsTo_poly32_slots ptsTo_poly32_slots_tail ptsTo_fold_poly32_tail
  ptsTo_spill13_slots ptsTo_fold_spill13_slots
  ptsTo_zetaQ0_slots ptsTo_zetaQ1_slots ptsTo_zetaQ2_slots ptsTo_zetaQ3_slots finish_mul_q
  nttMulPair_swap_step polyQ0Bytes_eq polyQ1Bytes_eq polyQ2Bytes_eq polyQ3Bytes_eq
  poly32Bytes_add_eq neonDot4Poly16 zeroPoly16 dot4_accum_from_zero bytesToPoly16_poly32Bytes_dot4
  spill13Bytes replicate208_eq_spill13Bytes_zeroPoly16 spill13Bytes_add_eq reaches_restore_spill208
  HybridAccRegs HybridZeroRegs hybridAccRegs_of_zero HybridSimdPres
)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  neonDot4Poly16 HybridAccRegs HybridZeroRegs
)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot1 (DotEncUPost kyber_encaps_dot_u_ok)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot2 (DotDecUPost kyber_decaps_dot_u_ok)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot3 (DotEncVPost kyber_encaps_dot_v_ok)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot4 (DotDecStuPost kyber_decaps_dot_stu_ok)

/-! ## 1. Sub-Atoms (`3018..3021`) & Register Preservation for `dec_v` (`+0xc5a8..+0xc958`) -/

@[expose] def dotDecVZeroAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3018 (slice_atom_bytes% kyberDecapsNeonAtom 0xc5a8 0x8c)
theorem dotDecVZeroAtom_len : dotDecVZeroAtom.bytes.length = 0x8c := by decide +kernel
theorem dotDecVZeroAtom_norel : dotDecVZeroAtom.relocs = [] := rfl
theorem dotDecVZeroAtom_align : Nat.max dotDecVZeroAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecVMulAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3019 (slice_atom_bytes% kyberDecapsNeonAtom 0xc634 0x12c)
theorem dotDecVMulAtom_len : dotDecVMulAtom.bytes.length = 0x12c := by decide +kernel
theorem dotDecVMulAtom_norel : dotDecVMulAtom.relocs = [] := rfl
theorem dotDecVMulAtom_align : Nat.max dotDecVMulAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecVAddAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3020 (slice_atom_bytes% kyberDecapsNeonAtom 0xc760 0x1f4)
theorem dotDecVAddAtom_len : dotDecVAddAtom.bytes.length = 0x1f4 := by decide +kernel
theorem dotDecVAddAtom_norel : dotDecVAddAtom.relocs = [] := rfl
theorem dotDecVAddAtom_align : Nat.max dotDecVAddAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecVBrAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3021 (slice_atom_bytes% kyberDecapsNeonAtom 0xc954 4)

/-- GPR and `v0` preservation across `dot_dec_v` (`+0xc5a8..+0xc958`). -/
@[expose] def DotDecVPost (rb : MachineRegs) (kEnd aEnd bEnd : BitVec 64) (rb' : MachineRegs) : Prop :=
  rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧
  rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = kEnd ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x19 = aEnd ∧ rb'.x20 = bEnd ∧
  rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
  rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
  rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.simd.v0 = rb.simd.v0

theorem DotDecVPost.trans {rb rb1 rb2 : MachineRegs} {k1 a1 b1 k2 a2 b2 : BitVec 64}
    (h1 : DotDecVPost rb k1 a1 b1 rb1) (h2 : DotDecVPost rb1 k2 a2 b2 rb2) :
    DotDecVPost rb k2 a2 b2 rb2 := by
  unfold DotDecVPost at h1 h2 ⊢
  rcases h1 with ⟨p0, p1, p2, p3, p4, p5, _, p7, p8, p9, p10, _, _, p13, p14, p15, p16, p17, p18,
    p19, p20, p21, p22, p23, p24⟩
  rcases h2 with ⟨q0, q1, q2, q3, q4, q5, hk8, q7, q8, q9, q10, ha19, hb20, q13, q14, q15, q16,
    q17, q18, q19, q20, q21, q22, q23, q24⟩
  exact ⟨q0.trans p0, q1.trans p1, q2.trans p2, q3.trans p3, q4.trans p4, q5.trans p5, hk8,
    q7.trans p7, q8.trans p8, q9.trans p9, q10.trans p10, ha19, hb20,
    q13.trans p13, q14.trans p14, q15.trans p15, q16.trans p16, q17.trans p17, q18.trans p18,
    q19.trans p19, q20.trans p20, q21.trans p21, q22.trans p22, q23.trans p23, q24.trans p24⟩

/-! ## 2. Phase Helpers (`+0xc5a8..+0xc634`, 4 Quarters of `+0xc634..+0xc760`, `+0xc760..+0xc954`) -/

private theorem dot_dec_v_zero_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {zetaBase kCur aCur bCur : BitVec 64} {sInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = kCur) (hx9 : rb.x9 = zetaBase + 134#64)
    (hx19 : rb.x19 = aCur) (hx20 : rb.x20 = bCur) (hv0 : rb.simd.v0 = 0#128)
    (hcont : ∀ rb1 : MachineRegs,
      DotDecVPost rb (kCur + 1#64) aCur bCur rb1 → HybridSimdPres rb rb1 →
      rb1.x13 = 0#64 → rb1.x14 = zetaBase + 134#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc634#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb1 ∗
         ptsTo (rb1.sp + 0x7770#64) .full (poly32Bytes (fun _ => 0#128)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x7770#64) .full (poly32Bytes sInit) ∗ R) post := by
  refine reaches_enter_named_subAtom dotDecVZeroAtom rfl (start := 0xc5a8) (len := 0x8c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hsp_al hx8 hx9 hx19 hx20 hv0 ⊢
  subst hx8; subst hx9; subst hx19; subst hx20; subst hv0
  rw [ptsTo_poly32_slots]
  sym_ntt_seg dotDecVZeroAtom dotDecVZeroAtom_len dotDecVZeroAtom_norel dotDecVZeroAtom_align
    to 0x8c
  rw [ptsTo_poly32_slots_tail (f := fun _ => 0#128)]
  refine reaches_exit_named_subAtom dotDecVZeroAtom rfl hlink (endOff := 0xc634) (by decide)
    (hcont _ ?_ ?_ rfl rfl)
  · unfold DotDecVPost; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold HybridSimdPres; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_v_mul_q0_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {zetaBase kCur aCur bCur sBase : BitVec 64} {dA dB : Dfrac} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx8 : rb.x8 = kCur) (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = sBase) (hx13 : rb.x13 = 0#64) (hx14 : rb.x14 = zetaBase + 134#64)
    (hx19 : rb.x19 = aCur) (hx20 : rb.x20 = bCur)
    (hcont : ∀ rb' : MachineRegs,
      DotDecVPost rb kCur aCur bCur rb' → HybridSimdPres rb rb' →
      rb'.x13 = 0x80#64 → rb'.x14 = zetaBase + 166#64 →
      Reaches onExit (pl'.atomAddr dotDecVMulAtom.id + 0#64)
        (CodeAtomLoaded dotDecVMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0x80#64) .discarded zetaQ0Bytes ∗
         ptsTo aCur dA (polyQ0Bytes (PolyVec128 a)) ∗
         ptsTo bCur dB (polyQ0Bytes (PolyVec128 b)) ∗
         ptsTo sBase .full (polyQ0Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr dotDecVMulAtom.id + 0#64)
      (CodeAtomLoaded dotDecVMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0x80#64) .discarded zetaQ0Bytes ∗
       ptsTo aCur dA (polyQ0Bytes (PolyVec128 a)) ∗
       ptsTo bCur dB (polyQ0Bytes (PolyVec128 b)) ∗
       ptsTo sBase .full (polyQ0Bytes (fun _ => 0#128)) ∗ R) post := by
  cases rb; rename_i simd; cases simd
  dsimp only at hx8 hx10 hx11 hx12 hx13 hx14 hx19 hx20 ⊢
  subst hx8; subst hx10; subst hx11; subst hx12; subst hx13; subst hx14; subst hx19; subst hx20
  rw [ptsTo_zetaQ0_slots, ptsTo_polyQ0_slots, ptsTo_polyQ0_slots, ptsTo_polyQ0_slots]
  iterate 4 (
    sym_ntt_seg dotDecVMulAtom dotDecVMulAtom_len dotDecVMulAtom_norel dotDecVMulAtom_align to 0x0
  )
  rw [← ptsTo_zetaQ0_slots, ← ptsTo_polyQ0_slots, ← ptsTo_polyQ0_slots]
  refine finish_mul_q (polyQ0Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
    (nttMulPair_swap_step (c := 0) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 1) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 2) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 3) (by decide) ?_ ?_ a b)) ?_
  any_goals decide +kernel
  refine hcont _ ?_ ?_ rfl rfl
  · unfold DotDecVPost; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold HybridSimdPres; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_v_mul_q1_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {zetaBase kCur aCur bCur sBase : BitVec 64} {dA dB : Dfrac} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx8 : rb.x8 = kCur) (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = sBase) (hx13 : rb.x13 = 0x80#64) (hx14 : rb.x14 = zetaBase + 166#64)
    (hx19 : rb.x19 = aCur) (hx20 : rb.x20 = bCur)
    (hcont : ∀ rb' : MachineRegs,
      DotDecVPost rb kCur aCur bCur rb' → HybridSimdPres rb rb' →
      rb'.x13 = 0x100#64 → rb'.x14 = zetaBase + 198#64 →
      Reaches onExit (pl'.atomAddr dotDecVMulAtom.id + 0#64)
        (CodeAtomLoaded dotDecVMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xa0#64) .discarded zetaQ1Bytes ∗
         ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R)
        post) :
    Reaches onExit (pl'.atomAddr dotDecVMulAtom.id + 0#64)
      (CodeAtomLoaded dotDecVMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xa0#64) .discarded zetaQ1Bytes ∗
       ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b)) ∗
       ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (fun _ => 0#128)) ∗ R) post := by
  cases rb; rename_i simd; cases simd
  dsimp only at hx8 hx10 hx11 hx12 hx13 hx14 hx19 hx20 ⊢
  subst hx8; subst hx10; subst hx11; subst hx12; subst hx13; subst hx14; subst hx19; subst hx20
  rw [ptsTo_zetaQ1_slots, ptsTo_polyQ1_slots, ptsTo_polyQ1_slots, ptsTo_polyQ1_slots]
  iterate 4 (
    sym_ntt_seg dotDecVMulAtom dotDecVMulAtom_len dotDecVMulAtom_norel dotDecVMulAtom_align to 0x0
  )
  rw [← ptsTo_zetaQ1_slots, ← ptsTo_polyQ1_slots, ← ptsTo_polyQ1_slots]
  refine finish_mul_q (polyQ1Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
    (nttMulPair_swap_step (c := 4) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 5) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 6) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 7) (by decide) ?_ ?_ a b)) ?_
  any_goals decide +kernel
  refine hcont _ ?_ ?_ rfl rfl
  · unfold DotDecVPost; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold HybridSimdPres; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_v_mul_q2_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {zetaBase kCur aCur bCur sBase : BitVec 64} {dA dB : Dfrac} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx8 : rb.x8 = kCur) (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = sBase) (hx13 : rb.x13 = 0x100#64) (hx14 : rb.x14 = zetaBase + 198#64)
    (hx19 : rb.x19 = aCur) (hx20 : rb.x20 = bCur)
    (hcont : ∀ rb' : MachineRegs,
      DotDecVPost rb kCur aCur bCur rb' → HybridSimdPres rb rb' →
      rb'.x13 = 0x180#64 → rb'.x14 = zetaBase + 230#64 →
      Reaches onExit (pl'.atomAddr dotDecVMulAtom.id + 0#64)
        (CodeAtomLoaded dotDecVMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xc0#64) .discarded zetaQ2Bytes ∗
         ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R)
        post) :
    Reaches onExit (pl'.atomAddr dotDecVMulAtom.id + 0#64)
      (CodeAtomLoaded dotDecVMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xc0#64) .discarded zetaQ2Bytes ∗
       ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b)) ∗
       ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (fun _ => 0#128)) ∗ R) post := by
  cases rb; rename_i simd; cases simd
  dsimp only at hx8 hx10 hx11 hx12 hx13 hx14 hx19 hx20 ⊢
  subst hx8; subst hx10; subst hx11; subst hx12; subst hx13; subst hx14; subst hx19; subst hx20
  rw [ptsTo_zetaQ2_slots, ptsTo_polyQ2_slots, ptsTo_polyQ2_slots, ptsTo_polyQ2_slots]
  iterate 4 (
    sym_ntt_seg dotDecVMulAtom dotDecVMulAtom_len dotDecVMulAtom_norel dotDecVMulAtom_align to 0x0
  )
  rw [← ptsTo_zetaQ2_slots, ← ptsTo_polyQ2_slots, ← ptsTo_polyQ2_slots]
  refine finish_mul_q (polyQ2Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
    (nttMulPair_swap_step (c := 8) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 9) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 10) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 11) (by decide) ?_ ?_ a b)) ?_
  any_goals decide +kernel
  refine hcont _ ?_ ?_ rfl rfl
  · unfold DotDecVPost; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold HybridSimdPres; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_v_mul_q3_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {zetaBase kCur aCur bCur sBase : BitVec 64} {dA dB : Dfrac} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx8 : rb.x8 = kCur) (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = sBase) (hx13 : rb.x13 = 0x180#64) (hx14 : rb.x14 = zetaBase + 230#64)
    (hx19 : rb.x19 = aCur) (hx20 : rb.x20 = bCur)
    (hcont : ∀ rb' : MachineRegs,
      DotDecVPost rb kCur aCur bCur rb' → HybridSimdPres rb rb' →
      Reaches onExit (pl'.atomAddr dotDecVMulAtom.id + 0x12c#64)
        (CodeAtomLoaded dotDecVMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xe0#64) .discarded zetaQ3Bytes ∗
         ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr dotDecVMulAtom.id + 0#64)
      (CodeAtomLoaded dotDecVMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xe0#64) .discarded zetaQ3Bytes ∗
       ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b)) ∗
       ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (fun _ => 0#128)) ∗ R) post := by
  cases rb; rename_i simd; cases simd
  dsimp only at hx8 hx10 hx11 hx12 hx13 hx14 hx19 hx20 ⊢
  subst hx8; subst hx10; subst hx11; subst hx12; subst hx13; subst hx14; subst hx19; subst hx20
  rw [ptsTo_zetaQ3_slots, ptsTo_polyQ3_slots, ptsTo_polyQ3_slots, ptsTo_polyQ3_slots]
  sym_ntt_seg dotDecVMulAtom dotDecVMulAtom_len dotDecVMulAtom_norel dotDecVMulAtom_align to 0x12c
  rw [← ptsTo_zetaQ3_slots, ← ptsTo_polyQ3_slots, ← ptsTo_polyQ3_slots]
  refine finish_mul_q (polyQ3Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
    (nttMulPair_swap_step (c := 12) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 13) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 14) (by decide) ?_ ?_ a b)
    (nttMulPair_swap_step (c := 15) (by decide) ?_ ?_ a b)) ?_
  any_goals decide +kernel
  refine hcont _ ?_ ?_
  · unfold DotDecVPost; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold HybridSimdPres; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dot_dec_v_add_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kNext aCur bCur : BitVec 64} {prod acc : Poly16}
    {outOld : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = kNext) (hx19 : rb.x19 = aCur) (hx20 : rb.x20 = bCur)
    (hacc : HybridAccRegs acc rb)
    (hcont : ∀ rb' : MachineRegs,
      DotDecVPost rb kNext (aCur + 0x200#64) (bCur + 0x200#64) rb' →
      HybridAccRegs (polyAdd16 prod acc) rb' →
      rb'.pstate = subPState kNext 4#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc954#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x930#64) .full (spill13Bytes (PolyVec128 (polyAdd16 prod acc))) ∗
         ptsTo (rb'.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 (polyAdd16 prod acc))) ∗
         ptsTo (rb'.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc760#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc)) ∗
       ptsTo (rb.sp + 0x6f50#64) .full (poly32Bytes outOld) ∗
       ptsTo (rb.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post := by
  refine reaches_enter_named_subAtom dotDecVAddAtom rfl (start := 0xc760) (len := 0x1f4)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  unfold HybridAccRegs at hacc
  rcases hacc with ⟨hv22, hv23, hv24, hv25, hv26, hv27, hv28, hv29, hv30, hv31,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv1⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hsp_al hx8 hx19 hx20 hv22 hv23 hv24 hv25 hv26 hv27 hv28 hv29 hv30 hv31 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv1 ⊢
  subst hx8; subst hx19; subst hx20
  subst hv22; subst hv23; subst hv24; subst hv25; subst hv26; subst hv27; subst hv28; subst hv29
  subst hv30; subst hv31; subst hv8; subst hv9; subst hv10; subst hv11; subst hv12; subst hv13
  subst hv14; subst hv15; subst hv1
  rw [ptsTo_spill13_slots, ptsTo_poly32_slots, ptsTo_poly32_slots]
  sym_ntt_seg dotDecVAddAtom dotDecVAddAtom_len dotDecVAddAtom_norel dotDecVAddAtom_align to 0x0c
  generalize hpst : Arm64.PState.mk _ _ _ _ = pst
  sym_ntt_seg dotDecVAddAtom dotDecVAddAtom_len dotDecVAddAtom_norel dotDecVAddAtom_align to 0x1f4
  subst hpst
  rw [ptsTo_fold_spill13_slots, ptsTo_fold_poly32_tail, ptsTo_poly32_slots_tail,
      spill13Bytes_add_eq prod acc, poly32Bytes_add_eq prod acc]
  refine reaches_exit_named_subAtom dotDecVAddAtom rfl hlink (endOff := 0xc954) (by decide)
    (hcont _ ?_ ?_ rfl)
  · unfold DotDecVPost; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold HybridAccRegs; dsimp only
    exact ⟨(polyVec128_polyAdd16 prod acc 13).symm, (polyVec128_polyAdd16 prod acc 14).symm,
      (polyVec128_polyAdd16 prod acc 15).symm, (polyVec128_polyAdd16 prod acc 16).symm,
      (polyVec128_polyAdd16 prod acc 17).symm, (polyVec128_polyAdd16 prod acc 18).symm,
      (polyVec128_polyAdd16 prod acc 19).symm, (polyVec128_polyAdd16 prod acc 20).symm,
      (polyVec128_polyAdd16 prod acc 21).symm, (polyVec128_polyAdd16 prod acc 22).symm,
      (polyVec128_polyAdd16 prod acc 23).symm, (polyVec128_polyAdd16 prod acc 24).symm,
      (polyVec128_polyAdd16 prod acc 25).symm, (polyVec128_polyAdd16 prod acc 26).symm,
      (polyVec128_polyAdd16 prod acc 27).symm, (polyVec128_polyAdd16 prod acc 28).symm,
      (polyVec128_polyAdd16 prod acc 29).symm, (polyVec128_polyAdd16 prod acc 30).symm,
      (polyVec128_polyAdd16 prod acc 31).symm⟩

/-! ## 3. Single Outer Iteration & 4-Iteration `kyber_decaps_dot_v_ok` -/

private theorem dot_dec_v_iter_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kCur aCur bCur : BitVec 64}
    {dA dB : Dfrac} {a b acc : Poly16} {outOld sInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = kCur) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 134#64)
    (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = rb.sp + 0x7770#64) (hx19 : rb.x19 = aCur) (hx20 : rb.x20 = bCur)
    (hv0 : rb.simd.v0 = 0#128) (hacc : HybridAccRegs acc rb)
    (hcont : ∀ rb' : MachineRegs,
      DotDecVPost rb (kCur + 1#64) (aCur + 0x200#64) (bCur + 0x200#64) rb' →
      HybridAccRegs (polyAdd16 (neonPolyNttMul16 a b) acc) rb' →
      rb'.pstate = subPState (kCur + 1#64) 4#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc954#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aCur dA (poly32Bytes (PolyVec128 a)) ∗
         ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
         ptsTo (rb'.sp + 0x930#64) .full
           (spill13Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
         ptsTo (rb'.sp + 0x6f50#64) .full
           (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
         ptsTo (rb'.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
         R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aCur dA (poly32Bytes (PolyVec128 a)) ∗
       ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
       ptsTo (rb.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc)) ∗
       ptsTo (rb.sp + 0x6f50#64) .full (poly32Bytes outOld) ∗
       ptsTo (rb.sp + 0x7770#64) .full (poly32Bytes sInit) ∗ R) post := by
  let pA := ptsTo aCur dA (poly32Bytes (PolyVec128 a))
  let pB := ptsTo bCur dB (poly32Bytes (PolyVec128 b))
  let pSp := ptsTo (rb.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc))
  let pOut := ptsTo (rb.sp + 0x6f50#64) .full (poly32Bytes outOld)
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       pA ∗ pB ∗ pSp ∗ pOut ∗ ptsTo (rb.sp + 0x7770#64) .full (poly32Bytes sInit) ∗ R) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x7770#64) .full (poly32Bytes sInit) ∗
       (RODataAtomLoaded zetaAtom pl ∗ pA ∗ pB ∗ pSp ∗ pOut ∗ R)) by sep_perm]
  refine dot_dec_v_zero_ok hsp hx8 hx9 hx19 hx20 hv0 fun rb0 h0 hs0 hx13_0 hx14_0 => ?_
  have hsp0 : rb0.sp = rb.sp := h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let sBase := rb0.sp + 0x7770#64
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb0 ∗
       ptsTo sBase .full (poly32Bytes (fun _ => 0#128)) ∗
       (RODataAtomLoaded zetaAtom pl ∗ pA ∗ pB ∗ pSp ∗ pOut ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb0 ∗
       (pA ∗ pB ∗ ptsTo sBase .full (poly32Bytes (fun _ => 0#128)) ∗ pSp ∗ pOut ∗ R)) by sep_perm]
  refine reaches_enter_named_subAtom_zetaQ dotDecVMulAtom rfl (start := 0xc634) (len := 0x12c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun plMul hlinkMul => ?_
  let cMul := CodeAtomLoaded dotDecVMulAtom plMul; let zb := pl.atomAddr zetaAtom.id
  let z0 := ptsTo (zb + 0x80#64) .discarded zetaQ0Bytes; let z1 := ptsTo (zb + 0xa0#64) .discarded zetaQ1Bytes
  let z2 := ptsTo (zb + 0xc0#64) .discarded zetaQ2Bytes; let z3 := ptsTo (zb + 0xe0#64) .discarded zetaQ3Bytes
  let aQ0 := ptsTo aCur dA (polyQ0Bytes (PolyVec128 a)); let aQ1 := ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a))
  let aQ2 := ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a)); let aQ3 := ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a))
  let bQ0 := ptsTo bCur dB (polyQ0Bytes (PolyVec128 b)); let bQ1 := ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b))
  let bQ2 := ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b)); let bQ3 := ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b))
  let sZ0 := ptsTo sBase .full (polyQ0Bytes (fun _ => 0#128)); let sZ1 := ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (fun _ => 0#128))
  let sZ2 := ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (fun _ => 0#128)); let sZ3 := ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (fun _ => 0#128))
  let prod := neonPolyNttMul16 a b
  let sP0 := ptsTo sBase .full (polyQ0Bytes (PolyVec128 prod)); let sP1 := ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (PolyVec128 prod))
  let sP2 := ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (PolyVec128 prod)); let sP3 := ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (PolyVec128 prod))
  let tail := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ pSp ∗ pOut ∗ R
  dsimp only [zetaQuartersSep, pA, pB]
  rw [ptsTo_poly32Bytes_quarters aCur, ptsTo_poly32Bytes_quarters bCur,
      ptsTo_poly32Bytes_quarters sBase]
  rw [show (cMul ∗ regsOwn rb0 ∗ (z0 ∗ z1 ∗ z2 ∗ z3) ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       ((aQ0 ∗ aQ1 ∗ aQ2 ∗ aQ3) ∗ (bQ0 ∗ bQ1 ∗ bQ2 ∗ bQ3) ∗ (sZ0 ∗ sZ1 ∗ sZ2 ∗ sZ3) ∗
        pSp ∗ pOut ∗ R)) =
      (cMul ∗ regsOwn rb0 ∗ z0 ∗ aQ0 ∗ bQ0 ∗ sZ0 ∗
       (z1 ∗ z2 ∗ z3 ∗ aQ1 ∗ aQ2 ∗ aQ3 ∗ bQ1 ∗ bQ2 ∗ bQ3 ∗ sZ1 ∗ sZ2 ∗ sZ3 ∗ tail)) by
      dsimp only [tail]; sep_perm]
  refine dot_dec_v_mul_q0_ok h0.2.2.2.2.2.2.1 (h0.2.2.2.2.2.2.2.2.1.trans hx10)
    (h0.2.2.2.2.2.2.2.2.2.1.trans hx11)
    ((h0.2.2.2.2.2.2.2.2.2.2.1.trans hx12).trans (by rw [← hsp0])) hx13_0 hx14_0
    h0.2.2.2.2.2.2.2.2.2.2.2.1 h0.2.2.2.2.2.2.2.2.2.2.2.2.1
    fun rb1 h1 hs1 hx13_1 hx14_1 => ?_
  have h01 := h0.trans h1
  rw [show (cMul ∗ regsOwn rb1 ∗ z0 ∗ aQ0 ∗ bQ0 ∗ sP0 ∗
       (z1 ∗ z2 ∗ z3 ∗ aQ1 ∗ aQ2 ∗ aQ3 ∗ bQ1 ∗ bQ2 ∗ bQ3 ∗ sZ1 ∗ sZ2 ∗ sZ3 ∗ tail)) =
      (cMul ∗ regsOwn rb1 ∗ z1 ∗ aQ1 ∗ bQ1 ∗ sZ1 ∗
       (z0 ∗ z2 ∗ z3 ∗ aQ0 ∗ aQ2 ∗ aQ3 ∗ bQ0 ∗ bQ2 ∗ bQ3 ∗ sP0 ∗ sZ2 ∗ sZ3 ∗ tail)) by sep_perm]
  refine dot_dec_v_mul_q1_ok h01.2.2.2.2.2.2.1 (h01.2.2.2.2.2.2.2.2.1.trans hx10)
    (h01.2.2.2.2.2.2.2.2.2.1.trans hx11)
    ((h01.2.2.2.2.2.2.2.2.2.2.1.trans hx12).trans (by rw [← hsp0])) hx13_1 hx14_1
    h01.2.2.2.2.2.2.2.2.2.2.2.1 h01.2.2.2.2.2.2.2.2.2.2.2.2.1
    fun rb2 h2 hs2 hx13_2 hx14_2 => ?_
  have h02 := h01.trans h2
  rw [show (cMul ∗ regsOwn rb2 ∗ z1 ∗ aQ1 ∗ bQ1 ∗ sP1 ∗
       (z0 ∗ z2 ∗ z3 ∗ aQ0 ∗ aQ2 ∗ aQ3 ∗ bQ0 ∗ bQ2 ∗ bQ3 ∗ sP0 ∗ sZ2 ∗ sZ3 ∗ tail)) =
      (cMul ∗ regsOwn rb2 ∗ z2 ∗ aQ2 ∗ bQ2 ∗ sZ2 ∗
       (z0 ∗ z1 ∗ z3 ∗ aQ0 ∗ aQ1 ∗ aQ3 ∗ bQ0 ∗ bQ1 ∗ bQ3 ∗ sP0 ∗ sP1 ∗ sZ3 ∗ tail)) by sep_perm]
  refine dot_dec_v_mul_q2_ok h02.2.2.2.2.2.2.1 (h02.2.2.2.2.2.2.2.2.1.trans hx10)
    (h02.2.2.2.2.2.2.2.2.2.1.trans hx11)
    ((h02.2.2.2.2.2.2.2.2.2.2.1.trans hx12).trans (by rw [← hsp0])) hx13_2 hx14_2
    h02.2.2.2.2.2.2.2.2.2.2.2.1 h02.2.2.2.2.2.2.2.2.2.2.2.2.1
    fun rb3 h3 hs3 hx13_3 hx14_3 => ?_
  have h03 := h02.trans h3
  rw [show (cMul ∗ regsOwn rb3 ∗ z2 ∗ aQ2 ∗ bQ2 ∗ sP2 ∗
       (z0 ∗ z1 ∗ z3 ∗ aQ0 ∗ aQ1 ∗ aQ3 ∗ bQ0 ∗ bQ1 ∗ bQ3 ∗ sP0 ∗ sP1 ∗ sZ3 ∗ tail)) =
      (cMul ∗ regsOwn rb3 ∗ z3 ∗ aQ3 ∗ bQ3 ∗ sZ3 ∗
       (z0 ∗ z1 ∗ z2 ∗ aQ0 ∗ aQ1 ∗ aQ2 ∗ bQ0 ∗ bQ1 ∗ bQ2 ∗ sP0 ∗ sP1 ∗ sP2 ∗ tail)) by sep_perm]
  refine dot_dec_v_mul_q3_ok h03.2.2.2.2.2.2.1 (h03.2.2.2.2.2.2.2.2.1.trans hx10)
    (h03.2.2.2.2.2.2.2.2.2.1.trans hx11)
    ((h03.2.2.2.2.2.2.2.2.2.2.1.trans hx12).trans (by rw [← hsp0])) hx13_3 hx14_3
    h03.2.2.2.2.2.2.2.2.2.2.2.1 h03.2.2.2.2.2.2.2.2.2.2.2.2.1
    fun rb4 h4 hs4 => ?_
  have h04 := h03.trans h4
  have hsp4 : rb4.sp = rb.sp := h04.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (cMul ∗ regsOwn rb4 ∗ z3 ∗ aQ3 ∗ bQ3 ∗ sP3 ∗
       (z0 ∗ z1 ∗ z2 ∗ aQ0 ∗ aQ1 ∗ aQ2 ∗ bQ0 ∗ bQ1 ∗ bQ2 ∗ sP0 ∗ sP1 ∗ sP2 ∗ tail)) =
      (cMul ∗ regsOwn rb4 ∗ zetaQuartersSep zb ∗
       (aQ0 ∗ aQ1 ∗ aQ2 ∗ aQ3) ∗ (bQ0 ∗ bQ1 ∗ bQ2 ∗ bQ3) ∗ (sP0 ∗ sP1 ∗ sP2 ∗ sP3) ∗ tail) by
      unfold zetaQuartersSep; sep_perm]
  dsimp only [aQ0, aQ1, aQ2, aQ3, bQ0, bQ1, bQ2, bQ3, sP0, sP1, sP2, sP3, tail]
  rw [← ptsTo_poly32Bytes_quarters aCur, ← ptsTo_poly32Bytes_quarters bCur,
      ← ptsTo_poly32Bytes_quarters sBase]
  have hsBase4 : sBase = rb4.sp + 0x7770#64 := by dsimp [sBase]; rw [hsp0, hsp4]
  rw [hsBase4]
  let pProd := ptsTo (rb4.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 prod))
  refine reaches_exit_named_subAtom_zetaQ dotDecVMulAtom rfl hlinkMul
    (endOff := 0xc760) (by decide)
    (P' := pSp ∗ pOut ∗ pProd ∗ pA ∗ pB ∗ R) ?_
  dsimp only [pSp, pOut]; rw [← hsp4]
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
       (ptsTo (rb4.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc)) ∗
        ptsTo (rb4.sp + 0x6f50#64) .full (poly32Bytes outOld) ∗ pProd ∗ pA ∗ pB ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb4 ∗
       ptsTo (rb4.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc)) ∗
       ptsTo (rb4.sp + 0x6f50#64) .full (poly32Bytes outOld) ∗ pProd ∗
       (RODataAtomLoaded zetaAtom pl ∗ pA ∗ pB ∗ R)) by sep_perm]
  refine dot_dec_v_add_ok (hsp4 ▸ hsp) h04.2.2.2.2.2.2.1
    h04.2.2.2.2.2.2.2.2.2.2.2.1 h04.2.2.2.2.2.2.2.2.2.2.2.2.1
    (((((hacc.mono hs0).mono hs1).mono hs2).mono hs3).mono hs4) fun rb5 h5 hacc5 hpst => ?_
  let acc' := polyAdd16 prod acc
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb5 ∗
       ptsTo (rb5.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc')) ∗
       ptsTo (rb5.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 acc')) ∗
       ptsTo (rb5.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 prod)) ∗
       (RODataAtomLoaded zetaAtom pl ∗ pA ∗ pB ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb5 ∗
       pA ∗ pB ∗
       ptsTo (rb5.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc')) ∗
       ptsTo (rb5.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 acc')) ∗
       ptsTo (rb5.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) by sep_perm]
  exact hcont rb5 (h04.trans h5) hacc5 hpst

private theorem dot_dec_v_backedge {onExit : ProcessOutcome → Prop}
    {pl plBr : LinkPlacement} {kNext : BitVec 64} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    (hlink : SubLink kyberDecapsNeonAtom pl 0xc954 plBr)
    (hpst : rb.pstate = subPState kNext 4#64)
    (hne : kNext = 1#64 ∨ kNext = 2#64 ∨ kNext = 3#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
      (CodeAtomLoaded dotDecVBrAtom plBr ∗ regsOwn rb ∗ P) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc954#64)
      (CodeAtomLoaded dotDecVBrAtom plBr ∗ regsOwn rb ∗ P) post := by
  rw [hlink.pc_zero dotDecVBrAtom]
  have hstep := hlink.pc_sub dotDecVBrAtom (back := 0x3ac#64) (target := 0xc5a8#64)
  cases rb; rename_i simd; cases simd
  dsimp only at hpst ⊢; subst hpst
  rcases hne with rfl | rfl | rfl <;> (mlkem_step; rw [hstep]; exact hcont)

private theorem dot_dec_v_fallthrough {onExit : ProcessOutcome → Prop}
    {pl plBr : LinkPlacement} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    (hlink : SubLink kyberDecapsNeonAtom pl 0xc954 plBr)
    (hpst : rb.pstate = subPState 4#64 4#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc958#64)
      (regsOwn rb ∗ P) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc954#64)
      (CodeAtomLoaded dotDecVBrAtom plBr ∗ regsOwn rb ∗ P) post := by
  rw [hlink.pc_zero dotDecVBrAtom]
  have hstep := hlink.pc_step dotDecVBrAtom (delta := 4#64) (target := 0xc958#64)
  cases rb; rename_i simd; cases simd
  dsimp only at hpst ⊢; subst hpst
  mlkem_step; rw [hstep]
  exact Reaches.mono_pre (sepConj_elim_right _ _) hcont

/-- 4-iteration hybrid-accumulator NEON dot-product loop in `neon::kyber_decapsulate` (`v'` at
    `+0xc5a8..+0xc958`) connected to `neonVecDotNtt4_spec`. -/
theorem kyber_decaps_dot_v_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {aBase bBase : BitVec 64}
    {dA dB : Dfrac} {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 134#64)
    (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = rb.sp + 0x7770#64) (hx19 : rb.x19 = aBase) (hx20 : rb.x20 = bBase)
    (hv0 : rb.simd.v0 = 0#128) (hzRegs : HybridZeroRegs rb)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512)
    (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512)
    (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs)) (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs)) (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs)) (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs)) (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly))
    (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly))
    (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DotDecVPost rb 4#64 (aBase + 0x800#64) (bBase + 0x800#64) rb' → outBs.length = 512 →
      bytesToPoly16 outBs = neonDot4Poly16 (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs)
        (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs) (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs)
        (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs) →
      PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fa fb) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc958#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
         ptsTo (rb'.sp + 0x6f50#64) .full outBs ∗ ptsToUninit (rb'.sp + 0x930#64) 208 ∗
         ptsToUninit (rb'.sp + 0x7770#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo (rb.sp + 0x930#64) .full (List.replicate 208 0#8) ∗
       ptsToUninit (rb.sp + 0x6f50#64) 512 ∗ ptsToUninit (rb.sp + 0x7770#64) 512 ∗ R) post := by
  refine reaches_dupl_br_subAtom dotDecVBrAtom rfl (brOff := 0xc954)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun plBr hlinkBr => ?_
  let cOuter := CodeAtomLoaded dotDecVBrAtom plBr; let cMain := CodeAtomLoaded kyberDecapsNeonAtom pl
  let rZeta := RODataAtomLoaded zetaAtom pl
  let preBs := ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
    ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
    ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
    ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs
  rw [show (cOuter ∗ cMain ∗ rZeta ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo (rb.sp + 0x930#64) .full (List.replicate 208 0#8) ∗
       ptsToUninit (rb.sp + 0x6f50#64) 512 ∗ ptsToUninit (rb.sp + 0x7770#64) 512 ∗ R) =
      (ptsToUninit (rb.sp + 0x6f50#64) 512 ∗ ptsToUninit (rb.sp + 0x7770#64) 512 ∗
       (cMain ∗ rZeta ∗ regsOwn rb ∗ preBs ∗
        ptsTo (rb.sp + 0x930#64) .full (List.replicate 208 0#8) ∗ cOuter ∗ R)) by
      dsimp only [preBs]; sep_perm]
  refine reaches_with_scratch512 fun outInit => ?_
  rw [show (ptsTo (rb.sp + 0x6f50#64) .full (poly32Bytes outInit) ∗
       ptsToUninit (rb.sp + 0x7770#64) 512 ∗
       (cMain ∗ rZeta ∗ regsOwn rb ∗ preBs ∗
        ptsTo (rb.sp + 0x930#64) .full (List.replicate 208 0#8) ∗ cOuter ∗ R)) =
      (ptsToUninit (rb.sp + 0x7770#64) 512 ∗
       (ptsTo (rb.sp + 0x6f50#64) .full (poly32Bytes outInit) ∗
        cMain ∗ rZeta ∗ regsOwn rb ∗ preBs ∗
        ptsTo (rb.sp + 0x930#64) .full (List.replicate 208 0#8) ∗ cOuter ∗ R)) by sep_perm]
  refine reaches_with_scratch512 fun sInit => ?_
  dsimp only [preBs]
  have ha0_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha0).symm
  have ha1_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha1).symm
  have ha2_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha2).symm
  have ha3_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha3).symm
  have hb0_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb0).symm
  have hb1_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb1).symm
  have hb2_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb2).symm
  have hb3_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb3).symm
  rw [ha0_eq, ha1_eq, ha2_eq, ha3_eq, hb0_eq, hb1_eq, hb2_eq, hb3_eq,
      replicate208_eq_spill13Bytes_zeroPoly16]
  let a0 := bytesToPoly16 a0Bs; let a1 := bytesToPoly16 a1Bs
  let a2 := bytesToPoly16 a2Bs; let a3 := bytesToPoly16 a3Bs
  let b0 := bytesToPoly16 b0Bs; let b1 := bytesToPoly16 b1Bs
  let b2 := bytesToPoly16 b2Bs; let b3 := bytesToPoly16 b3Bs
  let pA0 := ptsTo aBase dA (poly32Bytes (PolyVec128 a0)); let pA1 := ptsTo (aBase + 0x200#64) dA (poly32Bytes (PolyVec128 a1))
  let pA2 := ptsTo (aBase + 0x400#64) dA (poly32Bytes (PolyVec128 a2)); let pA3 := ptsTo (aBase + 0x600#64) dA (poly32Bytes (PolyVec128 a3))
  let pB0 := ptsTo bBase dB (poly32Bytes (PolyVec128 b0)); let pB1 := ptsTo (bBase + 0x200#64) dB (poly32Bytes (PolyVec128 b1))
  let pB2 := ptsTo (bBase + 0x400#64) dB (poly32Bytes (PolyVec128 b2)); let pB3 := ptsTo (bBase + 0x600#64) dB (poly32Bytes (PolyVec128 b3))
  let acc0 := zeroPoly16; let acc1 := polyAdd16 (neonPolyNttMul16 a0 b0) acc0
  let acc2 := polyAdd16 (neonPolyNttMul16 a1 b1) acc1; let acc3 := polyAdd16 (neonPolyNttMul16 a2 b2) acc2
  let acc4 := polyAdd16 (neonPolyNttMul16 a3 b3) acc3
  rw [show (ptsTo (rb.sp + 0x7770#64) .full (poly32Bytes sInit) ∗
       (ptsTo (rb.sp + 0x6f50#64) .full (poly32Bytes outInit) ∗
        cMain ∗ rZeta ∗ regsOwn rb ∗ (pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3) ∗
        ptsTo (rb.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc0)) ∗ cOuter ∗ R)) =
      (cMain ∗ rZeta ∗ regsOwn rb ∗ pA0 ∗ pB0 ∗
       ptsTo (rb.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc0)) ∗
       ptsTo (rb.sp + 0x6f50#64) .full (poly32Bytes outInit) ∗
       ptsTo (rb.sp + 0x7770#64) .full (poly32Bytes sInit) ∗
       (pA1 ∗ pA2 ∗ pA3 ∗ pB1 ∗ pB2 ∗ pB3 ∗ cOuter ∗ R)) by sep_perm]
  refine dot_dec_v_iter_ok hsp hx8 hx9 hx10 hx11 hx12 hx19 hx20 hv0
    (hybridAccRegs_of_zero hzRegs) fun rb1 h1 hacc1 hpst1 => ?_
  have hk1 : (0#64 : BitVec 64) + 1#64 = 1#64 := rfl; rw [hk1] at h1 hpst1
  let pSp1 := ptsTo (rb1.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc1))
  let pOut1 := ptsTo (rb1.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 acc1))
  let pS1 := ptsTo (rb1.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a0 b0)))
  rw [show (cMain ∗ rZeta ∗ regsOwn rb1 ∗ pA0 ∗ pB0 ∗ pSp1 ∗ pOut1 ∗ pS1 ∗
       (pA1 ∗ pA2 ∗ pA3 ∗ pB1 ∗ pB2 ∗ pB3 ∗ cOuter ∗ R)) =
      (cOuter ∗ regsOwn rb1 ∗ (cMain ∗ rZeta ∗ pA1 ∗ pB1 ∗ pSp1 ∗ pOut1 ∗ pS1 ∗
        pA0 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB2 ∗ pB3 ∗ R)) by sep_perm]
  refine dot_dec_v_backedge hlinkBr hpst1 (Or.inl rfl) ?_
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (cOuter ∗ regsOwn rb1 ∗ (cMain ∗ rZeta ∗ pA1 ∗ pB1 ∗ pSp1 ∗ pOut1 ∗ pS1 ∗
        pA0 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB2 ∗ pB3 ∗ R)) =
      (cMain ∗ rZeta ∗ regsOwn rb1 ∗ pA1 ∗ pB1 ∗ pSp1 ∗ pOut1 ∗ pS1 ∗
       (pA0 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB2 ∗ pB3 ∗ cOuter ∗ R)) by sep_perm]
  refine dot_dec_v_iter_ok (hsp1 ▸ hsp) h1.2.2.2.2.2.2.1 (h1.2.2.2.2.2.2.2.1.trans hx9)
    (h1.2.2.2.2.2.2.2.2.1.trans hx10) (h1.2.2.2.2.2.2.2.2.2.1.trans hx11)
    ((h1.2.2.2.2.2.2.2.2.2.2.1.trans hx12).trans (by rw [hsp1]))
    h1.2.2.2.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.2.2.2.1
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv0) hacc1
    fun rb2 h2 hacc2 hpst2 => ?_
  have h12 := h1.trans h2; have hk2 : (1#64 : BitVec 64) + 1#64 = 2#64 := rfl
  have ha2_off : (aBase + 0x200#64) + 0x200#64 = aBase + 0x400#64 := by rw [BitVec.add_assoc]; rfl
  have hb2_off : (bBase + 0x200#64) + 0x200#64 = bBase + 0x400#64 := by rw [BitVec.add_assoc]; rfl
  rw [hk2, ha2_off, hb2_off] at h12; rw [hk2] at hpst2
  let pSp2 := ptsTo (rb2.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc2))
  let pOut2 := ptsTo (rb2.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 acc2))
  let pS2 := ptsTo (rb2.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a1 b1)))
  rw [show (cMain ∗ rZeta ∗ regsOwn rb2 ∗ pA1 ∗ pB1 ∗ pSp2 ∗ pOut2 ∗ pS2 ∗
       (pA0 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB2 ∗ pB3 ∗ cOuter ∗ R)) =
      (cOuter ∗ regsOwn rb2 ∗ (cMain ∗ rZeta ∗ pA2 ∗ pB2 ∗ pSp2 ∗ pOut2 ∗ pS2 ∗
        pA0 ∗ pA1 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB3 ∗ R)) by sep_perm]
  refine dot_dec_v_backedge hlinkBr hpst2 (Or.inr (Or.inl rfl)) ?_
  have hsp2 : rb2.sp = rb.sp := h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (cOuter ∗ regsOwn rb2 ∗ (cMain ∗ rZeta ∗ pA2 ∗ pB2 ∗ pSp2 ∗ pOut2 ∗ pS2 ∗
        pA0 ∗ pA1 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB3 ∗ R)) =
      (cMain ∗ rZeta ∗ regsOwn rb2 ∗ pA2 ∗ pB2 ∗ pSp2 ∗ pOut2 ∗ pS2 ∗
       (pA0 ∗ pA1 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB3 ∗ cOuter ∗ R)) by sep_perm]
  refine dot_dec_v_iter_ok (hsp2 ▸ hsp) h12.2.2.2.2.2.2.1 (h12.2.2.2.2.2.2.2.1.trans hx9)
    (h12.2.2.2.2.2.2.2.2.1.trans hx10) (h12.2.2.2.2.2.2.2.2.2.1.trans hx11)
    ((h12.2.2.2.2.2.2.2.2.2.2.1.trans hx12).trans (by rw [hsp2]))
    h12.2.2.2.2.2.2.2.2.2.2.2.1 h12.2.2.2.2.2.2.2.2.2.2.2.2.1
    (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv0) hacc2
    fun rb3 h3 hacc3 hpst3 => ?_
  have h13 := h12.trans h3; have hk3 : (2#64 : BitVec 64) + 1#64 = 3#64 := rfl
  have ha3_off : (aBase + 0x400#64) + 0x200#64 = aBase + 0x600#64 := by rw [BitVec.add_assoc]; rfl
  have hb3_off : (bBase + 0x400#64) + 0x200#64 = bBase + 0x600#64 := by rw [BitVec.add_assoc]; rfl
  rw [hk3, ha3_off, hb3_off] at h13; rw [hk3] at hpst3
  let pSp3 := ptsTo (rb3.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc3))
  let pOut3 := ptsTo (rb3.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 acc3))
  let pS3 := ptsTo (rb3.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 b2)))
  rw [show (cMain ∗ rZeta ∗ regsOwn rb3 ∗ pA2 ∗ pB2 ∗ pSp3 ∗ pOut3 ∗ pS3 ∗
       (pA0 ∗ pA1 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB3 ∗ cOuter ∗ R)) =
      (cOuter ∗ regsOwn rb3 ∗ (cMain ∗ rZeta ∗ pA3 ∗ pB3 ∗ pSp3 ∗ pOut3 ∗ pS3 ∗
        pA0 ∗ pA1 ∗ pA2 ∗ pB0 ∗ pB1 ∗ pB2 ∗ R)) by sep_perm]
  refine dot_dec_v_backedge hlinkBr hpst3 (Or.inr (Or.inr rfl)) ?_
  have hsp3 : rb3.sp = rb.sp := h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (cOuter ∗ regsOwn rb3 ∗ (cMain ∗ rZeta ∗ pA3 ∗ pB3 ∗ pSp3 ∗ pOut3 ∗ pS3 ∗
        pA0 ∗ pA1 ∗ pA2 ∗ pB0 ∗ pB1 ∗ pB2 ∗ R)) =
      (cMain ∗ rZeta ∗ regsOwn rb3 ∗ pA3 ∗ pB3 ∗ pSp3 ∗ pOut3 ∗ pS3 ∗
       (pA0 ∗ pA1 ∗ pA2 ∗ pB0 ∗ pB1 ∗ pB2 ∗ cOuter ∗ R)) by sep_perm]
  refine dot_dec_v_iter_ok (hsp3 ▸ hsp) h13.2.2.2.2.2.2.1 (h13.2.2.2.2.2.2.2.1.trans hx9)
    (h13.2.2.2.2.2.2.2.2.1.trans hx10) (h13.2.2.2.2.2.2.2.2.2.1.trans hx11)
    ((h13.2.2.2.2.2.2.2.2.2.2.1.trans hx12).trans (by rw [hsp3]))
    h13.2.2.2.2.2.2.2.2.2.2.2.1 h13.2.2.2.2.2.2.2.2.2.2.2.2.1
    (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv0) hacc3
    fun rb4 h4 _hacc4 hpst4 => ?_
  have h14 := h13.trans h4; have hk4 : (3#64 : BitVec 64) + 1#64 = 4#64 := rfl
  have ha4_off : (aBase + 0x600#64) + 0x200#64 = aBase + 0x800#64 := by rw [BitVec.add_assoc]; rfl
  have hb4_off : (bBase + 0x600#64) + 0x200#64 = bBase + 0x800#64 := by rw [BitVec.add_assoc]; rfl
  rw [hk4, ha4_off, hb4_off] at h14; rw [hk4] at hpst4
  let pSp4 := ptsTo (rb4.sp + 0x930#64) .full (spill13Bytes (PolyVec128 acc4))
  let pOut4 := ptsTo (rb4.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 acc4))
  let pS4 := ptsTo (rb4.sp + 0x7770#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a3 b3)))
  rw [show (cMain ∗ rZeta ∗ regsOwn rb4 ∗ pA3 ∗ pB3 ∗ pSp4 ∗ pOut4 ∗ pS4 ∗
       (pA0 ∗ pA1 ∗ pA2 ∗ pB0 ∗ pB1 ∗ pB2 ∗ cOuter ∗ R)) =
      (cOuter ∗ regsOwn rb4 ∗
       (pSp4 ∗ pS4 ∗ cMain ∗ rZeta ∗ pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗ pOut4 ∗ R)) by
      sep_perm]
  refine dot_dec_v_fallthrough hlinkBr hpst4 ?_
  rw [show (regsOwn rb4 ∗
       (pSp4 ∗ pS4 ∗ cMain ∗ rZeta ∗ pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗ pOut4 ∗ R)) =
      (pSp4 ∗ (pS4 ∗ cMain ∗ rZeta ∗ regsOwn rb4 ∗
        pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗ pOut4 ∗ R)) by sep_perm]
  refine reaches_restore_spill208 ?_
  rw [show (ptsToUninit (rb4.sp + 0x930#64) 208 ∗
       (pS4 ∗ cMain ∗ rZeta ∗ regsOwn rb4 ∗
        pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗ pOut4 ∗ R)) =
      (pS4 ∗ (cMain ∗ rZeta ∗ regsOwn rb4 ∗
        pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗ pOut4 ∗
        ptsToUninit (rb4.sp + 0x930#64) 208 ∗ R)) by sep_perm]
  refine reaches_restore_scratch512 ?_
  let dotVal := neonDot4Poly16 a0 a1 a2 a3 b0 b1 b2 b3
  dsimp only [pA0, pA1, pA2, pA3, pB0, pB1, pB2, pB3, pOut4, acc4, acc3, acc2, acc1, acc0]
  rw [dot4_accum_from_zero, show neonDot4Poly16 a0 a1 a2 a3 b0 b1 b2 b3 = dotVal from rfl]
  dsimp only [a0, a1, a2, a3, b0, b1, b2, b3, cMain, rZeta]
  rw [← ha0_eq, ← ha1_eq, ← ha2_eq, ← ha3_eq, ← hb0_eq, ← hb1_eq, ← hb2_eq, ← hb3_eq]
  rw [show (ptsToUninit (rb4.sp + 0x7770#64) 512 ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
        ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
        ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
        ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
        ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
        ptsTo (rb4.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 dotVal)) ∗
        ptsToUninit (rb4.sp + 0x930#64) 208 ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo (rb4.sp + 0x6f50#64) .full (poly32Bytes (PolyVec128 dotVal)) ∗
       ptsToUninit (rb4.sp + 0x930#64) 208 ∗ ptsToUninit (rb4.sp + 0x7770#64) 512 ∗ R) by sep_perm]
  have hspec := neonVecDotNtt4_spec
    ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r
  have hout_eq : bytesToPoly16 (poly32Bytes (PolyVec128 dotVal)) = dotVal :=
    bytesToPoly16_poly32Bytes_dot4 a0 a1 a2 a3 b0 b1 b2 b3
  exact hpost rb4 _ h14 (poly32Bytes_length _) hout_eq
    (hout_eq.symm ▸ hspec.1) (hout_eq.symm ▸ hspec.2)

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot
